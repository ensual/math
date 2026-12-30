/-
Copyright 2026 Heesung Shin
SPDX-License-Identifier: Apache-2.0

Formalization of the paper `Shin26.tex`
=======================================

Lean 4 (see `lean-toolchain`), no Mathlib.  Check with:  lean Shin26.lean
The sections follow the paper, and the main statements are named after its LaTeX labels.

  Paper                                        Lean
  ---------------------------------------------------------------------------------------
  Section 1
    IS(102,0001,0010,0^k)                      Avoider k e
    dist(e), A_{m,k}                           dist e, A m k e
    max(e) + 1   (0 for the empty word)        maxSucc e
    f, τ, p(e), ρ(e)               (1.1)       firstMax e, tau e, p e, rho e
    Theorem 1.1  (thm:intro)                   thm_intro            (proved at the end)
    remarks in the text                        avoider_iff, avoider_three, p_eq_firstDescent,
                                               card_fuss_catalan    (after Section 4)
  Section 2
    deleting all copies of the maximum         delMax, avoider_delMax, avoider_build
    inserting v after the first c_j entries    ins v c e'           (Insertion k e' v c)
    condition                      (2.1)       Admissible e' v c
    Lemma 2.1    (lem:ins)                     lem_ins
  Section 3
    paths, heights, T_{m,k}                    Leads, T m k P
    a, (w_1,…,w_ℓ)                 (3.1)       a e' v, wvec (p e') c
    u, block B                     (3.2)       uvec, block          (block_single/_twin/_other)
    Lemma 3.1    (lem:block)                   lem_block
    B_m ⋯ B_1 D^{k-2}                          lower k e
    Θ, Theorem 3.2     (thm:main)              Theta, thm_main
    W, Θ~, Theorem 3.3 (thm:mult)              W, ThetaTilde, thm_mult
    Example 3.4  (ex)                          the `example`s after thm_mult
  Section 4
    R(n,r), F(n,r), Φ                          R k n r, F k n r, Phi k r
    Theorem 4.1  (thm:cut)                     thm_cut, card_R

Conventions.  Words are lists, so the entry `e_i` of the paper is `e[i-1]`.  To avoid the value
`max(ε) = -1` we work with `maxSucc e = max(e) + 1`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Shin26

/-! # Section 1. Introduction: definitions -/

/-- Inversion sequence: `0 ≤ e_i < i`; with 0-based indices this is `e[i] ≤ i`. -/
def IsInvSeq (e : List Nat) : Prop := ∀ (i : Nat) (h : i < e.length), e[i] ≤ i

/-- *Avoiders*: inversion sequences avoiding `102`, `0001`, `0010`, `0^k`; the empty word is allowed.
`List.Sublist l e` means that `l` is a (not necessarily contiguous) subsequence of `e`. -/
structure Avoider (k : Nat) (e : List Nat) : Prop where
  inv    : IsInvSeq e
  no102  : ∀ a b c, a < b → b < c → ¬ List.Sublist [b, a, c] e
  no0001 : ∀ u v, u < v → ¬ List.Sublist [u, u, u, v] e
  no0010 : ∀ u v, u < v → ¬ List.Sublist [u, u, v, u] e
  no0k   : ∀ u, ¬ List.Sublist (List.replicate k u) e

/-- Number of distinct values. -/
def dist (e : List Nat) : Nat := e.eraseDups.length

/-- The set `A_{m,k}`. -/
def A (m k : Nat) (e : List Nat) : Prop := Avoider k e ∧ dist e = m

/-- `max(e) + 1`, and `0` for the empty word. -/
def maxSucc : List Nat → Nat
  | []     => 0
  | x :: e => max (x + 1) (maxSucc e)

/-- `f`, the position (counted from 1) of the first maximum. -/
def firstMax (e : List Nat) : Nat := e.idxOf (maxSucc e - 1) + 1

/-- `τ = 1` if the maximum occurs exactly twice, in adjacent positions, and `τ = 0` otherwise.
(`e[f]?` with 0-based index `f` is the entry following the first maximum.) -/
def tau (e : List Nat) : Nat :=
  if e.count (maxSucc e - 1) = 2 ∧ e[firstMax e]? = some (maxSucc e - 1) then 1 else 0

/-- Equation (1.1): `p(e) = f + τ`, and `p(ε) = 0`. -/
def p (e : List Nat) : Nat := if e = [] then 0 else firstMax e + tau e

/-- Equation (1.1): the rank `ρ(e) = p(e) - max(e) - 1`.  For avoiders the subtraction is a true
one, see `maxSucc_le_p`. -/
def rho (e : List Nat) : Nat := p e - maxSucc e

/-- The number of copies of `max(e)` in `e`. -/
def maxMult (e : List Nat) : Nat := e.count (maxSucc e - 1)

/-- `f` is a bijection from `{x | P x}` to `{y | Q y}`. -/
def IsBij {α β : Type} (P : α → Prop) (Q : β → Prop) (f : α → β) : Prop :=
  (∀ x, P x → Q (f x)) ∧ (∀ x y, P x → P y → f x = f y → x = y) ∧ ∀ y, Q y → ∃ x, P x ∧ f x = y

/-! # Section 2. Inserting a new maximum -/

/-- Insert a copy of `v` after the first `c` entries, for each `c` in the (weakly increasing) list;
`n` entries of the word have already been passed. -/
def insFrom (v : Nat) : Nat → List Nat → List Nat → List Nat
  | _, [],     f => f
  | n, c :: C, f => f.take (c - n) ++ v :: insFrom v c C (f.drop (c - n))

/-- The word obtained from `e'` by inserting a copy of `v` after the first `c_j` entries of `e'`,
for `j = 1,…,ℓ`. -/
def ins (v : Nat) (c e' : List Nat) : List Nat := insFrom v 0 c e'

/-- The hypotheses of Lemma 2.1: `v > max(e')`, `1 ≤ ℓ ≤ k-1`, `c_1 ≤ ⋯ ≤ c_ℓ ≤ |e'|`. -/
structure Insertion (k : Nat) (e' : List Nat) (v : Nat) (c : List Nat) : Prop where
  gt     : ∀ x ∈ e', x < v
  pos    : 1 ≤ c.length
  le     : c.length ≤ k - 1
  sorted : c.Pairwise (· ≤ ·)
  range  : ∀ x ∈ c, x ≤ e'.length

/-- Equation (2.1): `v ≤ c_1` and `c_ℓ ≤ p(e')`. -/
def Admissible (e' : List Nat) (v : Nat) (c : List Nat) : Prop :=
  v ≤ c.headD 0 ∧ c.getLastD 0 ≤ p e'

/-- Delete all copies of the maximum. -/
def delMax (e : List Nat) : List Nat := e.filter (fun x => x != maxSucc e - 1)

/-! ## The numbers `c_j` of a word -/

/-- `cs v n e` lists, for each occurrence of `v` in `e`, `n` plus the number of entries
smaller than `v` before it.  So `cs vᵢ 0 e = (c_{i,1}, c_{i,2}, …)`. -/
def cs (v : Nat) : Nat → List Nat → List Nat
  | _, []     => []
  | n, x :: e => if x < v then cs v (n + 1) e else if x = v then n :: cs v n e else cs v n e

/-- Exactly two copies with `c₁ = c₂`; for the new maximum this is the *twin* case. -/
def twin : List Nat → Bool
  | [c, d] => c == d
  | _      => false

/-- The entries smaller than `v`. -/
abbrev below (v : Nat) (e : List Nat) : List Nat := e.filter (· < v)

/-- Inversion condition for a word whose first entry has `n` entries before it. -/
def InvFrom : Nat → List Nat → Prop
  | _, []     => True
  | n, x :: e => x ≤ n ∧ InvFrom (n + 1) e

theorem invFrom_iff : ∀ (e : List Nat) (n : Nat),
    InvFrom n e ↔ ∀ (i : Nat) (h : i < e.length), e[i] ≤ n + i
  | [], n => by simp [InvFrom]
  | x :: e, n => by
      rw [InvFrom, invFrom_iff e (n + 1)]
      constructor
      · rintro ⟨h0, h⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i => have := h i (by simpa using hi); simp; omega
      · intro h
        refine ⟨h 0 (Nat.succ_pos _), fun i hi => ?_⟩
        have := h (i + 1) (by simpa using hi)
        simp at this; omega

theorem isInvSeq_iff (e : List Nat) : IsInvSeq e ↔ InvFrom 0 e := by
  rw [invFrom_iff]; simp [IsInvSeq]

/-- The inversion condition for `e` gives the one for the smaller entries, and `v ≤ c_j`.  Here
`n` counts the entries before the current position, `q` those `< v`. -/
theorem inv_down (v : Nat) : ∀ (e : List Nat) (n q : Nat), q ≤ n → (q = n ∨ v ≤ q) →
    (∀ x ∈ e, x ≤ v) → InvFrom n e → InvFrom q (below v e) ∧ ∀ c ∈ cs v q e, v ≤ c
  | [], _, _, _, _, _, _ => by simp [InvFrom, cs]
  | x :: e, n, q, hqn, hq, hv, h => by
      have hx := hv x (by simp)
      have hv' : ∀ y ∈ e, y ≤ v := fun y hy => hv y (by simp [hy])
      obtain ⟨h0, h⟩ := h
      by_cases hxv : x < v
      · have ih := inv_down v e (n + 1) (q + 1) (by omega) (by omega) hv' h
        simp only [below, List.filter_cons, hxv, decide_true, ite_true, InvFrom, cs]
        exact ⟨⟨by omega, ih.1⟩, ih.2⟩
      · have : x = v := by omega
        subst this
        have ih := inv_down x e (n + 1) q (by omega) (by omega) hv' h
        simp only [below, List.filter_cons, cs, Nat.lt_irrefl, decide_false, ite_false, ite_true]
        refine ⟨by simpa using ih.1, fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · omega
        · exact ih.2 c hc

/-- Conversely, `v ≤ c_j` suffices. -/
theorem inv_up (v : Nat) : ∀ (e : List Nat) (n q : Nat), q ≤ n → (∀ x ∈ e, x ≤ v) →
    InvFrom q (below v e) → (∀ c ∈ cs v q e, v ≤ c) → InvFrom n e
  | [], _, _, _, _, _, _ => trivial
  | x :: e, n, q, hqn, hv, h, hc => by
      have hx := hv x (by simp)
      have hv' : ∀ y ∈ e, y ≤ v := fun y hy => hv y (by simp [hy])
      by_cases hxv : x < v
      · simp only [below, List.filter_cons, hxv, decide_true, ite_true, InvFrom, cs] at h hc
        exact ⟨by omega, inv_up v e _ _ (by omega) hv' h.2 hc⟩
      · have : x = v := by omega
        subst this
        simp only [below, List.filter_cons, cs, Nat.lt_irrefl, decide_false, ite_false, ite_true] at h hc
        have := hc q (by simp)
        exact ⟨by omega, inv_up x e _ q (by omega) hv' (by simpa using h)
          (fun c h => hc c (by simp [h]))⟩

/-- `c` is in the list exactly if some occurrence of `v` has `c` smaller entries before it. -/
theorem mem_cs (v c : Nat) : ∀ (e : List Nat) (n : Nat),
    c ∈ cs v n e ↔ ∃ A B, e = A ++ v :: B ∧ c = n + (below v A).length
  | [], n => by simp [cs]
  | x :: e, n => by
      have step : (∃ A B, x :: e = A ++ v :: B ∧ c = n + (below v A).length) ↔
          (x = v ∧ c = n) ∨
          (∃ A B, e = A ++ v :: B ∧ c = n + (below v (x :: A)).length) := by
        constructor
        · rintro ⟨A, B, h, hc⟩
          cases A with
          | nil => simp at h; left; exact ⟨h.1, by simpa using hc⟩
          | cons y A =>
            simp at h; right
            exact ⟨A, B, h.2, by rw [h.1]; exact hc⟩
        · rintro (⟨h, hc⟩ | ⟨A, B, h, hc⟩)
          · exact ⟨[], e, by simp [h], by simpa using hc⟩
          · exact ⟨x :: A, B, by simp [h], hc⟩
      rw [step]
      by_cases hxv : x < v
      · have : x ≠ v := by omega
        simp only [cs, hxv, ite_true, mem_cs v c e (n + 1), this, false_and, false_or]
        simp [below, List.filter_cons, hxv, Nat.add_assoc, Nat.add_comm]
      · by_cases hx : x = v
        · subst hx
          have ih := mem_cs x c e n
          simp only [cs, Nat.lt_irrefl, ite_false, ite_true, List.mem_cons, true_and]
          rw [ih]; simp [below]
        · simp only [cs, hxv, ite_false, hx, mem_cs v c e n, false_and, false_or]
          simp [below, List.filter_cons, hxv]

theorem cs_length (v : Nat) : ∀ (e : List Nat) (n : Nat), (cs v n e).length = e.count v
  | [], n => rfl
  | x :: e, n => by
      by_cases hxv : x < v
      · have : x ≠ v := by omega
        simp [cs, hxv, cs_length v e, List.count_cons, this]
      · by_cases hx : x = v
        · simp [cs, hx, cs_length v e]
        · simp [cs, hxv, hx, cs_length v e, List.count_cons]

theorem cs_ge (v : Nat) (e : List Nat) (n : Nat) : ∀ c ∈ cs v n e, n ≤ c := by
  intro c hc
  obtain ⟨A, B, -, h⟩ := (mem_cs v c e n).1 hc
  omega

theorem cs_sorted (v : Nat) : ∀ (e : List Nat) (n : Nat), (cs v n e).Pairwise (· ≤ ·)
  | [], n => by simp [cs]
  | x :: e, n => by
      by_cases hxv : x < v
      · simpa [cs, hxv] using cs_sorted v e (n + 1)
      · by_cases hx : x = v
        · simp only [cs, hxv, ite_false, hx, ite_true]
          simp only [Nat.lt_irrefl, ite_false]
          exact List.pairwise_cons.2 ⟨cs_ge v e n, cs_sorted v e n⟩
        · simpa [cs, hxv, hx] using cs_sorted v e n

/-- Split `e` at the first occurrence of its maximum `M`. -/
theorem split_first (M : Nat) : ∀ (e : List Nat) (n : Nat), M ∈ e → (∀ x ∈ e, x ≤ M) →
    ∃ X Y, e = X ++ M :: Y ∧ (∀ x ∈ X, x < M) ∧ cs M n e = (n + X.length) :: cs M (n + X.length) Y
  | [], _, h, _ => by simp at h
  | x :: e, n, h, hM => by
      by_cases hx : x = M
      · exact ⟨[], e, by simp [hx], by simp, by simp [cs, hx]⟩
      · have hlt : x < M := by have := hM x (by simp); omega
        have hm : M ∈ e := by
          rcases List.mem_cons.1 h with h | h
          · exact absurd h.symm hx
          · exact h
        obtain ⟨X, Y, h1, h2, h3⟩ := split_first M e (n + 1) hm (fun y hy => hM y (by simp [hy]))
        refine ⟨x :: X, Y, by simp [h1], ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hlt
          · exact h2 y hy
        · simp only [cs, hlt, ite_true, h3, List.length_cons]
          rw [show n + 1 + X.length = n + (X.length + 1) by omega]

/-- A subsequence ending in `v` splits at that `v`. -/
theorem sub_last {l e : List Nat} {v : Nat} (h : List.Sublist (l ++ [v]) e) :
    ∃ A B, e = A ++ v :: B ∧ List.Sublist l A := by
  obtain ⟨r1, r2, rfl, h1, h2⟩ := List.append_sublist_iff.1 h
  obtain ⟨A, B, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 h2)
  exact ⟨r1 ++ A, B, by simp, h1.trans (List.sublist_append_left _ _)⟩

/-- `p` of a word whose maximum has the numbers `c_1 ≤ c_2 ≤ ⋯`, see `p_eq`. -/
def pc (c : List Nat) : Nat := c.headD 0 + 1 + (if twin c then 1 else 0)

/-- `p f`, if `M` is the maximum of `f`. -/
def boundOf (M : Nat) (f : List Nat) : Nat := pc (cs M 0 f)

theorem twin_cs {M : Nat} {X Y : List Nat} (hY : ∀ y ∈ Y, y ≤ M) (hX : ∀ x ∈ X, x < M)
    (h : twin (cs M 0 (X ++ M :: Y)) = true) :
    ∃ Z, Y = M :: Z ∧ ∀ z ∈ Z, z < M := by
  obtain ⟨X', Y', h1, h2, h3⟩ := split_first M (X ++ M :: Y) 0 (by simp) (by
    intro x hx; simp at hx
    rcases hx with hx | hx | hx
    · exact Nat.le_of_lt (hX x hx)
    · omega
    · exact hY x hx)
  have key : ∀ (X X' : List Nat) (Y Y' : List Nat), (∀ x ∈ X, x < M) → (∀ x ∈ X', x < M) →
      X ++ M :: Y = X' ++ M :: Y' → X = X' ∧ Y = Y' := by
    intro X
    induction X with
    | nil =>
      intro X' Y Y' _ h' e
      cases X' with
      | nil => simpa using e
      | cons a X' => simp at e; have := h' a (by simp); omega
    | cons a X ih =>
      intro X' Y Y' h h' e
      cases X' with
      | nil => simp at e; have := h a (by simp); omega
      | cons b X' =>
        simp only [List.cons_append, List.cons.injEq] at e
        have := ih X' Y Y' (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) e.2
        exact ⟨by rw [e.1, this.1], this.2⟩
  obtain ⟨rfl, rfl⟩ := key _ _ _ _ hX h2 h1
  rw [h3] at h
  have hc : cs M (0 + X.length) Y = [0 + X.length] := by
    match hh : cs M (0 + X.length) Y, h with
    | [b], h => simp [twin] at h; simp [h]
  have hl : Y.count M = 1 := by rw [← cs_length M Y (0 + X.length), hc]; rfl
  cases Y with
  | nil => simp at hl
  | cons y Z =>
    by_cases hy : y = M
    · subst hy
      refine ⟨Z, rfl, fun z hz => ?_⟩
      have h0 : Z.count y = 0 := by simpa using hl
      have := hY z (by simp [hz])
      have : z ≠ y := by rintro rfl; exact (List.count_eq_zero.1 h0) hz
      omega
    · exfalso
      have hlt : y < M := by have := hY y (by simp); omega
      simp only [cs, hlt, ite_true] at hc
      have := cs_ge M Z (0 + X.length + 1) (0 + X.length) (by rw [hc]; simp)
      omega

/-- Conditions (a) and (b) in the proof of Lemma 2.1 fail beyond `p`: if they hold for the prefix `A`
of `f`, then `|A| ≤ p(f)`. -/
theorem bound_nec {M v : Nat} {f A B : List Nat} (hM : M ∈ f) (hf : ∀ x ∈ f, x ≤ M) (hMv : M < v)
    (e : f = A ++ B)
    (h102 : ∀ a b, a < b → ¬ List.Sublist [b, a] A)
    (h3 : ∀ u, 2 ≤ A.count u → f.count u ≤ 2) : A.length ≤ boundOf M f := by
  obtain ⟨X, Y, h1, h2, h3'⟩ := split_first M f 0 hM hf
  have hY : ∀ y ∈ Y, y ≤ M := fun y hy => hf y (by simp [h1, hy])
  apply Nat.le_of_not_lt
  intro hlt
  have hlen : X.length + 1 < A.length := by
    simp only [boundOf, pc, h3', List.headD_cons] at hlt; omega
  -- `A = X M y …`
  obtain ⟨T, hT⟩ : ∃ T, A = X ++ T := by
    have hp : X <+: A := List.prefix_of_prefix_length_le (l₃ := f) ⟨M :: Y, h1.symm⟩ ⟨B, e.symm⟩
      (by omega)
    obtain ⟨T, h⟩ := hp
    exact ⟨T, h.symm⟩
  subst hT
  have e' : M :: Y = T ++ B := by
    apply List.append_cancel_left (as := X); rw [← h1, e, List.append_assoc]
  rcases T with _ | ⟨m, _ | ⟨y, T⟩⟩
  · rw [List.append_nil] at hlen; omega
  · simp at hlen
  · simp only [List.cons_append, List.cons.injEq] at e'
    obtain ⟨rfl, e'⟩ := e'
    have hy := hY y (by simp [e'])
    by_cases hyM : y < M
    · exact h102 y M hyM ((List.Sublist.cons_cons M (List.Sublist.cons_cons y
        (List.nil_sublist T))).trans (List.sublist_append_right X _))
    · have hyM : y = M := by omega
      subst hyM
      have hc := h3 y (by simp [List.count_append]; omega)
      -- exactly two copies, adjacent: a twin
      rw [h1, e'] at hc
      simp [List.count_append] at hc
      have hT0 : T.count y = 0 := by omega
      have hB0 : B.count y = 0 := by omega
      have hcs : cs y (0 + X.length) Y = [0 + X.length] := by
        have hl := cs_length y (T ++ B) (0 + X.length)
        rw [List.count_append, hT0, hB0] at hl
        have : cs y (0 + X.length) (T ++ B) = [] := List.eq_nil_of_length_eq_zero hl
        rw [Nat.zero_add] at this ⊢
        rw [e']; simp [cs, this]
      have hT : T ≠ [] := by
        rintro rfl
        rw [Nat.zero_add] at hcs
        simp [boundOf, pc, h3', hcs, twin] at hlt
      rcases T with _ | ⟨t, T⟩
      · exact absurd rfl hT
      · have ht : t ≤ y := hY t (by simp [e'])
        have : t ≠ y := by rintro rfl; simp at hT0
        exact h102 t y (by omega) ((List.Sublist.cons y (List.Sublist.cons_cons y
          (List.Sublist.cons_cons t (List.nil_sublist T)))).trans (List.sublist_append_right X _))

/-- Conditions (a) and (b) in the proof of Lemma 2.1 hold up to `p`: a prefix of length at most `p` is
weakly increasing, and no value occurring twice in it occurs three times in the whole word. -/
theorem bound_suf {k M : Nat} {f A B : List Nat} (hf : Avoider k f) (hM : M ∈ f)
    (hm : ∀ x ∈ f, x ≤ M) (e : f = A ++ B) (hA : A.length ≤ boundOf M f) :
    (∀ a b, a < b → ¬ List.Sublist [b, a] A) ∧ (∀ u, 2 ≤ A.count u → f.count u ≤ 2) := by
  obtain ⟨X, Y, h1, h2, h3⟩ := split_first M f 0 hM hm
  have hY : ∀ y ∈ Y, y ≤ M := fun y hy => hm y (by simp [h1, hy])
  -- `A` is a prefix of `X M` or, for a twin, of `X M M`
  have hpre : (A <+: X ++ [M]) ∨ (A <+: X ++ [M, M] ∧ ∃ Z, Y = M :: Z ∧ ∀ z ∈ Z, z < M) := by
    have hAf : A <+: f := ⟨B, e.symm⟩
    by_cases ht : twin (cs M 0 f) = true
    · right
      rw [h1] at ht
      obtain ⟨Z, rfl, hZ⟩ := twin_cs hY h2 ht
      refine ⟨List.prefix_of_prefix_length_le hAf ⟨Z, by simp [h1]⟩ ?_, Z, rfl, hZ⟩
      rw [← h1] at ht
      simp only [boundOf, pc, ht, ite_true] at hA
      rw [h3] at hA
      simp at hA ⊢; omega
    · left
      refine List.prefix_of_prefix_length_le hAf ⟨Y, by simp [h1]⟩ ?_
      simp only [boundOf, pc, ht] at hA
      rw [h3] at hA
      simp at hA ⊢; omega
  have hX102 : ∀ a b, a < b → ¬ List.Sublist [b, a] X := by
    intro a b hab hs
    have hb := h2 b (hs.subset (by simp))
    apply hf.no102 a b M hab hb
    rw [h1]
    exact List.Sublist.append hs (List.Sublist.cons_cons M (List.nil_sublist Y))
  have hAX : List.Sublist A (X ++ [M, M]) := by
    rcases hpre with h | h
    · exact h.sublist.trans (List.Sublist.append (List.Sublist.refl X)
        (List.Sublist.cons_cons M (List.nil_sublist _)))
    · exact h.1.sublist
  constructor
  · intro a b hab hs
    have hs' := hs.trans hAX
    obtain ⟨l1, l2, hl, s1, s2⟩ := List.sublist_append_iff.1 hs'
    have hbM : b ≤ M := hm b (by rw [e]; simp [hs.subset (show b ∈ [b, a] by simp)])
    match l1, l2, hl with
    | [], [_, _], hl =>
      simp at hl; obtain ⟨rfl, rfl⟩ := hl
      have := s2.subset (show a ∈ [b, a] by simp)
      simp at this; omega
    | [_], [_], hl =>
      simp at hl; obtain ⟨rfl, rfl⟩ := hl
      have := s2.subset (show a ∈ [a] by simp)
      simp at this; omega
    | [_, _], [], hl =>
      simp at hl; obtain ⟨rfl, rfl⟩ := hl
      exact hX102 a b hab s1
  · intro u hu
    by_cases huM : u = M
    · subst huM
      have hX0 : X.count u = 0 := List.count_eq_zero.2 (fun h => by have := h2 u h; omega)
      rcases hpre with h | ⟨h, Z, rfl, hZ⟩
      · have := h.sublist.count_le u
        simp [List.count_append, hX0] at this; omega
      · have hZ0 : Z.count u = 0 := List.count_eq_zero.2 (fun h => by have := hZ u h; omega)
        rw [h1]; simp [List.count_append, hX0, hZ0]
    · have huX : 2 ≤ X.count u := by
        have := hAX.count_le u
        have hMu : M ≠ u := fun h => huM h.symm
        simp [List.count_append, List.count_cons, hMu] at this; omega
      have hul : u < M := h2 u (List.count_pos_iff.1 (by omega))
      apply Nat.le_of_not_lt
      intro h3u
      rw [h1] at h3u
      have hMu : M ≠ u := fun h => huM h.symm
      simp [List.count_append, List.count_cons, hMu] at h3u
      by_cases h : 3 ≤ X.count u
      · apply hf.no0001 u M hul
        rw [h1]
        exact List.Sublist.append (l₁ := [u, u, u]) (List.replicate_sublist_iff.2 h)
          (List.Sublist.cons_cons M (List.nil_sublist Y))
      · apply hf.no0010 u M hul
        rw [h1]
        exact List.Sublist.append (l₁ := [u, u]) (List.replicate_sublist_iff.2 huX)
          (List.Sublist.cons_cons M (List.singleton_sublist.2 (List.count_pos_iff.1 (by omega))))

theorem avoider_below {k v : Nat} {e : List Nat} (he : Avoider k e) (hv : ∀ x ∈ e, x ≤ v) :
    Avoider k (below v e) := by
  have hs : List.Sublist (below v e) e := List.filter_sublist
  refine ⟨?_, fun a b c h1 h2 h => he.no102 a b c h1 h2 (h.trans hs),
    fun a b h1 h => he.no0001 a b h1 (h.trans hs), fun a b h1 h => he.no0010 a b h1 (h.trans hs),
    fun u h => he.no0k u (h.trans hs)⟩
  rw [isInvSeq_iff]
  exact (inv_down v e 0 0 (Nat.le_refl _) (Or.inl rfl) hv ((isInvSeq_iff e).1 he.inv)).1

/-- `b = p(f)`, expressed by the numbers `c_j` of the maximum, see `isBound_p`. -/
def IsBound (f : List Nat) (p : Nat) : Prop :=
  (f = [] ∧ p = 0) ∨ ∃ M, M ∈ f ∧ (∀ x ∈ f, x ≤ M) ∧ p = boundOf M f

/-- The insertion criterion, seen from the new word `e`.  Let `v` be the largest value of `e`.  Then
`e` is an avoider iff the word of its smaller entries is one, `v` occurs fewer than `k` times,
`v ≤ c₁`, and `c_ℓ ≤ p`. -/
theorem insertion {k v p : Nat} {e : List Nat} (hk : 3 ≤ k) (hv : ∀ x ∈ e, x ≤ v)
    (hp : IsBound (below v e) p) :
    Avoider k e ↔ Avoider k (below v e) ∧ e.count v < k ∧
      (∀ c ∈ cs v 0 e, v ≤ c) ∧ ∀ c ∈ cs v 0 e, c ≤ p := by
  constructor
  · intro he
    refine ⟨avoider_below he hv, ?_, (inv_down v e 0 0 (Nat.le_refl _) (Or.inl rfl) hv
      ((isInvSeq_iff e).1 he.inv)).2, ?_⟩
    · apply Nat.lt_of_not_le
      intro h; exact he.no0k v (List.replicate_sublist_iff.2 h)
    · intro c hc
      obtain ⟨A, B, h1, h2⟩ := (mem_cs v c e 0).1 hc
      have e' : below v e = below v A ++ below v B := by
        rw [h1]; simp [below]
      rcases hp with ⟨h0, rfl⟩ | ⟨M, hM, hmax, rfl⟩
      · rw [h0] at e'
        have := congrArg List.length e'
        simp only [List.length_nil, List.length_append] at this; omega
      · have hMv : M < v := by simpa using (List.mem_filter.1 hM).2
        have hsA : List.Sublist (below v A) A := List.filter_sublist
        have hsB : List.Sublist (below v B) B := List.filter_sublist
        rw [h2, Nat.zero_add]
        refine bound_nec hM hmax hMv e' ?_ ?_
        · intro a b hab hs
          have hb : b < v := by simpa using (List.mem_filter.1 (hs.subset (show b ∈ [b, a] by simp))).2
          apply he.no102 a b v hab hb
          rw [h1]
          exact List.Sublist.append (hs.trans hsA) (List.Sublist.cons_cons v (List.nil_sublist B))
        · intro u hu
          have hu' : u < v := by
            simpa using (List.mem_filter.1 (List.count_pos_iff.1 (show 0 < (below v A).count u by omega))).2
          apply Nat.le_of_not_lt
          intro h3
          rw [e', List.count_append] at h3
          have cA := hsA.count_le u
          have cB := hsB.count_le u
          by_cases h : 3 ≤ A.count u
          · apply he.no0001 u v hu'
            rw [h1]
            exact List.Sublist.append (l₁ := [u, u, u]) (List.replicate_sublist_iff.2 h)
              (List.Sublist.cons_cons v (List.nil_sublist B))
          · have h2A : List.Sublist [u, u] A :=
              List.replicate_sublist_iff.2 (show 2 ≤ A.count u by omega)
            apply he.no0010 u v hu'
            rw [h1]
            exact List.Sublist.append h2A
              (List.Sublist.cons_cons v (List.singleton_sublist.2 (List.count_pos_iff.1 (by omega))))
  · rintro ⟨hf, hcount, hlow, hup⟩
    -- the part of `e` before any copy of `v`
    have pre : ∀ A B, e = A ++ v :: B →
        (∀ a b, a < b → ¬ List.Sublist [b, a] (below v A)) ∧
        ∀ u, 2 ≤ (below v A).count u → (below v e).count u ≤ 2 := by
      intro A B h1
      have hc := hup _ ((mem_cs v _ e 0).2 ⟨A, B, h1, rfl⟩)
      have e' : below v e = below v A ++ below v B := by rw [h1]; simp [below]
      rcases hp with ⟨h0, rfl⟩ | ⟨M, hM, hmax, rfl⟩
      · have hA : below v A = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hA]; simp
      · exact bound_suf hf hM hmax e' (by omega)
    -- a list of letters `< v` is a subsequence of `A` iff it is one of `below v A`
    have low : ∀ (l A : List Nat), (∀ x ∈ l, x < v) → List.Sublist l A →
        List.Sublist l (below v A) := by
      intro l A hl hs
      have := hs.filter (fun x => decide (x < v))
      rwa [List.filter_eq_self.2 (by simpa using hl)] at this
    have cnt : ∀ (u : Nat) (A : List Nat), u < v → (below v A).count u = A.count u := by
      intro u A hu
      exact List.count_filter (by simpa using hu)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isInvSeq_iff]
      exact inv_up v e 0 0 (Nat.le_refl _) hv ((isInvSeq_iff _).1 hf.inv) hlow
    · intro a b c hab hbc hs
      have hcv : c ≤ v := hv c (hs.subset (by simp))
      by_cases h : c < v
      · refine hf.no102 a b c hab hbc (low _ _ ?_ hs)
        intro x hx; simp at hx; omega
      · obtain rfl : c = v := by omega
        obtain ⟨A, B, h1, h2⟩ := sub_last (l := [b, a]) hs
        exact (pre A B h1).1 a b hab (low _ _ (by intro x hx; simp at hx; omega) h2)
    · intro u w huw hs
      have hwv : w ≤ v := hv w (hs.subset (by simp))
      by_cases h : w < v
      · refine hf.no0001 u w huw (low _ _ ?_ hs)
        intro x hx; simp at hx; omega
      · obtain rfl : w = v := by omega
        obtain ⟨A, B, h1, h2⟩ := sub_last (l := [u, u, u]) hs
        have h3 : 3 ≤ A.count u := List.replicate_sublist_iff.1 h2
        have := (pre A B h1).2 u (by rw [cnt u A huw]; omega)
        rw [cnt u e huw, h1, List.count_append] at this; omega
    · intro u w huw hs
      have hwv : w ≤ v := hv w (hs.subset (by simp))
      by_cases h : w < v
      · refine hf.no0010 u w huw (low _ _ ?_ hs)
        intro x hx; simp at hx; omega
      · obtain rfl : w = v := by omega
        obtain ⟨r1, r2, h1, h2, h3⟩ := List.append_sublist_iff.1
          (show List.Sublist ([u, u, w] ++ [u]) e from hs)
        obtain ⟨A, B, h4, h5⟩ := sub_last (l := [u, u]) h2
        have h6 : 2 ≤ A.count u := List.replicate_sublist_iff.1 h5
        have h7 : 1 ≤ r2.count u := List.count_pos_iff.2 (List.singleton_sublist.1 h3)
        have := (pre A (B ++ r2) (by rw [h1, h4]; simp)).2 u (by rw [cnt u A huw]; omega)
        rw [cnt u e huw, h1, h4, List.count_append, List.count_append, List.count_cons] at this
        omega
    · intro u hs
      have h1 := List.replicate_sublist_iff.1 hs
      have hu : u ≤ v := hv u (List.count_pos_iff.1 (by omega))
      by_cases h : u < v
      · exact hf.no0k u (List.replicate_sublist_iff.2 (by rw [cnt u e h]; exact h1))
      · obtain rfl : u = v := by omega
        omega

/-! ## The maximum, `p` and `ρ` -/

theorem lt_maxSucc : ∀ (e : List Nat), ∀ x ∈ e, x < maxSucc e
  | [], _, h => by simp at h
  | y :: e, x, h => by
      have ih := lt_maxSucc e x
      simp only [maxSucc]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := ih h; omega

theorem maxSucc_le : ∀ (e : List Nat) (n : Nat), (∀ x ∈ e, x < n) → maxSucc e ≤ n
  | [], _, _ => Nat.zero_le _
  | y :: e, n, h => by
      have h1 := maxSucc_le e n (fun x hx => h x (by simp [hx]))
      have h2 := h y (by simp)
      simp only [maxSucc]; omega

theorem maxSucc_eq {M : Nat} {e : List Nat} (hM : M ∈ e) (h : ∀ x ∈ e, x ≤ M) :
    maxSucc e = M + 1 := by
  have h1 := lt_maxSucc e M hM
  have h2 := maxSucc_le e (M + 1) (fun x hx => by have := h x hx; omega)
  omega

/-- `max(e)` is the largest entry of `e`. -/
theorem max_mem : ∀ e : List Nat, e ≠ [] → maxSucc e - 1 ∈ e ∧ ∀ x ∈ e, x ≤ maxSucc e - 1
  | [], h => absurd rfl h
  | y :: e, _ => by
      refine ⟨?_, fun x hx => by have := lt_maxSucc _ x hx; omega⟩
      by_cases h0 : e = []
      · subst h0; simp [maxSucc]
      · have h1 := (max_mem e h0).1
        have h2 := lt_maxSucc e _ h1
        simp only [maxSucc, List.mem_cons]
        by_cases h : maxSucc e ≤ y + 1
        · left; omega
        · right; rw [show max (y + 1) (maxSucc e) = maxSucc e by omega]; exact h1

/-- `p(e)` in terms of the numbers `c_j` of the maximum. -/
theorem p_eq {M : Nat} {f : List Nat} (hM : M ∈ f) (hm : ∀ x ∈ f, x ≤ M) : p f = boundOf M f := by
  obtain ⟨X, Y, h1, h2, h3⟩ := split_first M f 0 hM hm
  have hne : f ≠ [] := by rintro rfl; simp at hM
  have hX : M ∉ X := fun h => by have := h2 M h; omega
  have hX0 : X.count M = 0 := List.count_eq_zero.2 hX
  have hmax : maxSucc f - 1 = M := by rw [maxSucc_eq hM hm]; omega
  have hf : firstMax f = X.length + 1 := by
    rw [firstMax, hmax, h1, List.idxOf_append, ite_eq_right hX]; simp
  have ht : (f.count M = 2 ∧ f[X.length + 1]? = some M) ↔ twin (cs M 0 f) = true := by
    constructor
    · rintro ⟨hc, hg⟩
      rw [h1] at hc hg
      cases Y with
      | nil => simp at hg
      | cons y Z =>
        have hy : y = M := by simpa [List.getElem?_append] using hg
        subst hy
        simp [List.count_append, hX0] at hc
        have hZ : Z.count y = 0 := by simpa using hc
        have : cs y (0 + X.length) Z = [] :=
          List.eq_nil_of_length_eq_zero (by rw [cs_length, hZ])
        rw [Nat.zero_add] at this
        rw [h3]; simp [cs, this, twin]
    · intro h
      rw [h1] at h
      obtain ⟨Z, rfl, hZ⟩ := twin_cs (fun y hy => hm y (by simp [h1, hy])) h2 h
      have hZ0 : Z.count M = 0 := List.count_eq_zero.2 (fun h => by have := hZ M h; omega)
      rw [h1]
      exact ⟨by simp [List.count_append, hX0, hZ0], by simp [List.getElem?_append]⟩
  rw [p, ite_eq_right hne, tau, hmax, hf, boundOf, pc]
  simp only [ht]
  rw [h3]; simp

theorem isBound_p (f : List Nat) : IsBound f (p f) := by
  by_cases h : f = []
  · left; exact ⟨h, by simp [p, h]⟩
  · right; exact ⟨_, (max_mem f h).1, (max_mem f h).2, p_eq (max_mem f h).1 (max_mem f h).2⟩

theorem bound_le_length {f : List Nat} {p : Nat} (h : IsBound f p) : p ≤ f.length := by
  rcases h with ⟨-, rfl⟩ | ⟨M, hM, hmax, rfl⟩
  · exact Nat.zero_le _
  · obtain ⟨X, Y, h1, h2, h3⟩ := split_first M f 0 hM hmax
    by_cases ht : twin (cs M 0 f) = true
    · have ht' := ht
      rw [h1] at ht'
      obtain ⟨Z, rfl, -⟩ := twin_cs (fun y hy => hmax y (by simp [h1, hy])) h2 ht'
      simp only [boundOf, pc, ht, ite_true]
      rw [h3, h1]; simp; omega
    · simp only [boundOf, pc, ht]
      rw [h3, h1]; simp

theorem p_le_length (f : List Nat) : p f ≤ f.length := bound_le_length (isBound_p f)

/-! ## Properties of the insertion -/

theorem cs_below {u v : Nat} (h : u < v) : ∀ (e : List Nat) (n : Nat),
    cs u n (below v e) = cs u n e
  | [], _ => rfl
  | x :: e, n => by
      have ih := cs_below h e
      simp only [below] at ih
      by_cases hx : x < v
      · simp only [below, List.filter_cons, hx, decide_true, ite_true, cs, ih]
      · have h1 : ¬ x < u := by omega
        have h2 : x ≠ u := by omega
        simp only [below, List.filter_cons, hx, decide_false, cs, h1, h2, ite_false, ih]
        simp [ih]

/-- A word with maximum `≤ v` is determined by its smaller entries and the `c`'s of `v`. -/
theorem word_unique (v : Nat) : ∀ (e f : List Nat) (n : Nat), (∀ x ∈ e, x ≤ v) → (∀ x ∈ f, x ≤ v) →
    below v e = below v f → cs v n e = cs v n f → e = f
  | [], [], _, _, _, _, _ => rfl
  | [], y :: f, n, _, hf, h1, h2 => by
      have := hf y (by simp)
      by_cases hy : y < v
      · simp [below, hy] at h1
      · obtain rfl : y = v := by omega
        simp [cs] at h2
  | x :: e, [], n, he, _, h1, h2 => by
      have := he x (by simp)
      by_cases hx : x < v
      · simp [below, hx] at h1
      · obtain rfl : x = v := by omega
        simp [cs] at h2
  | x :: e, y :: f, n, he, hf, h1, h2 => by
      have hx' := he x (by simp)
      have hy' := hf y (by simp)
      have he' : ∀ z ∈ e, z ≤ v := fun z hz => he z (by simp [hz])
      have hf' : ∀ z ∈ f, z ≤ v := fun z hz => hf z (by simp [hz])
      by_cases hx : x < v <;> by_cases hy : y < v
      · simp only [below, List.filter_cons, hx, hy, decide_true, ite_true, List.cons.injEq] at h1
        simp only [cs, hx, hy, ite_true] at h2
        rw [h1.1, word_unique v e f (n + 1) he' hf' h1.2 h2]
      · obtain rfl : y = v := by omega
        simp only [cs, hx, ite_true, Nat.lt_irrefl, ite_false] at h2
        have := cs_ge y e (n + 1) n (by rw [h2]; simp)
        omega
      · obtain rfl : x = v := by omega
        simp only [cs, hy, ite_true, Nat.lt_irrefl, ite_false] at h2
        have := cs_ge x f (n + 1) n (by rw [← h2]; simp)
        omega
      · obtain rfl : x = v := by omega
        obtain rfl : y = x := by omega
        simp only [cs, Nat.lt_irrefl, ite_true, ite_false, List.cons.injEq, true_and] at h2
        rw [word_unique y e f n he' hf' (by simpa [below] using h1) h2]

theorem cs_all_small (v : Nat) : ∀ (f : List Nat) (n : Nat), (∀ x ∈ f, x < v) → cs v n f = []
  | [], _, _ => rfl
  | x :: f, n, h => by
      simp only [cs, h x (by simp), ite_true]
      exact cs_all_small v f (n + 1) (fun y hy => h y (by simp [hy]))

theorem cs_append_small (v : Nat) : ∀ (X Y : List Nat) (n : Nat), (∀ x ∈ X, x < v) →
    cs v n (X ++ Y) = cs v (n + X.length) Y
  | [], _, _, _ => rfl
  | x :: X, Y, n, h => by
      have ih := cs_append_small v X Y (n + 1) (fun y hy => h y (by simp [hy]))
      simp only [List.cons_append, cs, h x (by simp), ite_true, ih, List.length_cons]
      rw [show n + 1 + X.length = n + (X.length + 1) by omega]

theorem below_self {v : Nat} {f : List Nat} (h : ∀ x ∈ f, x < v) : below v f = f :=
  List.filter_eq_self.2 (by simpa using h)

theorem insFrom_props (v : Nat) : ∀ (C f : List Nat) (n : Nat), (∀ x ∈ f, x < v) →
    C.Pairwise (· ≤ ·) → (∀ c ∈ C, n ≤ c ∧ c ≤ n + f.length) →
    (∀ x ∈ insFrom v n C f, x ≤ v) ∧ below v (insFrom v n C f) = f ∧ cs v n (insFrom v n C f) = C
  | [], f, n, hf, _, _ =>
      ⟨fun x hx => Nat.le_of_lt (hf x hx), below_self hf, cs_all_small v f n hf⟩
  | c :: C, f, n, hf, hC, hb => by
      have hc := hb c (by simp)
      have hC' := List.pairwise_cons.1 hC
      have ht : ∀ x ∈ f.take (c - n), x < v := fun x hx => hf x (List.mem_of_mem_take hx)
      have hd : ∀ x ∈ f.drop (c - n), x < v := fun x hx => hf x (List.mem_of_mem_drop hx)
      obtain ⟨h1, h2, h3⟩ := insFrom_props v C (f.drop (c - n)) c hd hC'.2 (fun d hd => by
        have := hb d (by simp [hd])
        have := hC'.1 d hd
        simp only [List.length_drop]; omega)
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [insFrom, List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact Nat.le_of_lt (ht x hx)
        · exact Nat.le_refl _
        · exact h1 x hx
      · have e1 := below_self ht
        simp only [below] at e1 h2 ⊢
        rw [insFrom, List.filter_append, e1, List.filter_cons]
        simp [h2]
      · rw [insFrom, cs_append_small v _ _ _ ht, List.length_take,
          show n + min (c - n) f.length = c by omega]
        simp [cs, h3]

section ins
variable {k v : Nat} {c e' : List Nat} (h : Insertion k e' v c)
include h

theorem ins_le : ∀ x ∈ ins v c e', x ≤ v :=
  (insFrom_props v c e' 0 h.gt h.sorted (fun x hx => ⟨Nat.zero_le _, by have := h.range x hx; omega⟩)).1

theorem below_ins : below v (ins v c e') = e' :=
  (insFrom_props v c e' 0 h.gt h.sorted (fun x hx => ⟨Nat.zero_le _, by have := h.range x hx; omega⟩)).2.1

theorem cs_ins : cs v 0 (ins v c e') = c :=
  (insFrom_props v c e' 0 h.gt h.sorted (fun x hx => ⟨Nat.zero_le _, by have := h.range x hx; omega⟩)).2.2

theorem count_ins : (ins v c e').count v = c.length := by rw [← cs_length v _ 0, cs_ins h]

theorem mem_ins_self : v ∈ ins v c e' :=
  List.count_pos_iff.1 (by rw [count_ins h]; exact h.pos)

theorem mem_ins (x : Nat) : x ∈ ins v c e' ↔ x = v ∨ x ∈ e' := by
  constructor
  · intro hx
    by_cases hv : x = v
    · exact Or.inl hv
    · right
      have := ins_le h x hx
      rw [← below_ins h]
      exact List.mem_filter.2 ⟨hx, by simp; omega⟩
  · rintro (rfl | hx)
    · exact mem_ins_self h
    · rw [← below_ins h] at hx; exact (List.mem_filter.1 hx).1

theorem maxSucc_ins : maxSucc (ins v c e') = v + 1 := maxSucc_eq (mem_ins_self h) (ins_le h)

theorem p_ins : p (ins v c e') = pc c := by
  rw [p_eq (mem_ins_self h) (ins_le h), boundOf, cs_ins h]

theorem rho_ins : rho (ins v c e') = pc c - (v + 1) := by rw [rho, p_ins h, maxSucc_ins h]

theorem maxMult_ins : maxMult (ins v c e') = c.length := by
  rw [maxMult, maxSucc_ins h]; exact count_ins h

theorem delMax_ins : delMax (ins v c e') = e' := by
  rw [delMax, maxSucc_ins h]
  refine Eq.trans (List.filter_congr (fun x hx => ?_)) (below_ins h)
  have := ins_le h x hx
  rw [Nat.add_sub_cancel, Bool.eq_iff_iff]
  simp; omega

end ins

theorem nodup_eraseDups : ∀ (n : Nat) (e : List Nat), e.length ≤ n → e.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, x :: e, h => by
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], nodup_eraseDups n _ ?_⟩
      have := List.length_filter_le (fun b => !b == x) e
      simp at h; omega

theorem dist_ins {k v : Nat} {c e' : List Nat} (h : Insertion k e' v c) :
    dist (ins v c e') = dist e' + 1 := by
  have h1 : (v :: e'.eraseDups).Nodup := List.nodup_cons.2
    ⟨by rw [List.mem_eraseDups]; intro hv; exact Nat.lt_irrefl _ (h.gt v hv),
      nodup_eraseDups _ e' (Nat.le_refl _)⟩
  have := (List.perm_ext_iff_of_nodup (nodup_eraseDups _ (ins v c e') (Nat.le_refl _)) h1).2
    (fun x => by rw [List.mem_eraseDups, mem_ins h, List.mem_cons, List.mem_eraseDups])
  simpa [dist] using this.length_eq

/-- The conditions of Lemma 2.1 together with (2.1), in terms of `q = max(e') + 1` and `b = p(e')`. -/
def Adm (k q b v : Nat) (c : List Nat) : Prop :=
  q ≤ v ∧ c ≠ [] ∧ c.length < k ∧ c.Pairwise (· ≤ ·) ∧ (∀ x ∈ c, v ≤ x) ∧ (∀ x ∈ c, x ≤ b)

theorem le_getLastD : ∀ (c : List Nat), c.Pairwise (· ≤ ·) → ∀ x ∈ c, x ≤ c.getLastD 0
  | [], _, _, h => by simp at h
  | [a], _, x, h => by simp at h; simp [h]
  | a :: b :: r, hs, x, h => by
      have ih := le_getLastD (b :: r) (List.pairwise_cons.1 hs).2
      have e : (a :: b :: r).getLastD 0 = (b :: r).getLastD 0 := by simp [List.getLastD]
      rw [e]
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_trans ((List.pairwise_cons.1 hs).1 b (by simp)) (ih b (by simp))
      · exact ih x h

theorem getLastD_mem : ∀ (c : List Nat), c ≠ [] → c.getLastD 0 ∈ c
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: r, _ => by
      have ih := getLastD_mem (b :: r) (by simp)
      have e : (a :: b :: r).getLastD 0 = (b :: r).getLastD 0 := by simp [List.getLastD]
      rw [e]; exact List.mem_cons_of_mem _ ih

/-- For a weakly increasing list, (2.1) says that all `c_j` lie between `v` and `p(e')`. -/
theorem admissible_iff {e' : List Nat} {v : Nat} {c : List Nat} (hne : c ≠ [])
    (hs : c.Pairwise (· ≤ ·)) :
    Admissible e' v c ↔ (∀ x ∈ c, v ≤ x) ∧ ∀ x ∈ c, x ≤ p e' := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => Nat.le_trans (le_getLastD c hs x hx) h2⟩
    cases c with
    | nil => simp at hx
    | cons a r =>
      simp at h1
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact Nat.le_trans h1 ((List.pairwise_cons.1 hs).1 x hx)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2 _ (getLastD_mem c hne)⟩
    cases c with
    | nil => exact absurd rfl hne
    | cons a r => exact h1 a (by simp)

theorem adm_iff {k v : Nat} {c e' : List Nat} (hk : 3 ≤ k) :
    Insertion k e' v c ∧ Admissible e' v c ↔ Adm k (maxSucc e') (p e') v c := by
  constructor
  · rintro ⟨h, h'⟩
    have hne : c ≠ [] := List.length_pos_iff.1 h.pos
    have := (admissible_iff hne h.sorted).1 h'
    exact ⟨maxSucc_le _ _ h.gt, hne, by have := h.le; omega, h.sorted, this.1, this.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨fun x hx => ?_, List.length_pos_iff.2 h2, by omega, h4, fun x hx => ?_⟩,
      (admissible_iff h2 h4).2 ⟨h5, h6⟩⟩
    · have := lt_maxSucc e' x hx; omega
    · exact Nat.le_trans (h6 x hx) (p_le_length e')

/-- **Lemma 2.1** (`lem:ins`).  Let `e'` be an avoider, and insert copies of `v > max(e')` after the
first `c_j` entries, `c_1 ≤ ⋯ ≤ c_ℓ ≤ |e'|`, `1 ≤ ℓ ≤ k-1`.  The result is an avoider if and only if
`v ≤ c_1` and `c_ℓ ≤ p(e')`. -/
theorem lem_ins {k v : Nat} {c e' : List Nat} (hk : 3 ≤ k) (he' : Avoider k e')
    (h : Insertion k e' v c) : Avoider k (ins v c e') ↔ Admissible e' v c := by
  have hb : IsBound (below v (ins v c e')) (p e') := by rw [below_ins h]; exact isBound_p e'
  rw [insertion hk (ins_le h) hb, below_ins h, cs_ins h, count_ins h,
    admissible_iff (List.length_pos_iff.1 h.pos) h.sorted]
  have := h.le
  exact ⟨fun a => a.2.2, fun a => ⟨he', by omega, a⟩⟩

/-- A nonempty word is obtained from the word without its maximum by an insertion. -/
theorem ins_delMax {e : List Nat} (hne : e ≠ []) :
    delMax e = below (maxSucc e - 1) e ∧
      ins (maxSucc e - 1) (cs (maxSucc e - 1) 0 e) (delMax e) = e := by
  have hm := (max_mem e hne).2
  have e1 : delMax e = below (maxSucc e - 1) e := by
    refine List.filter_congr (fun x hx => ?_)
    have := hm x hx
    rw [Bool.eq_iff_iff]
    simp; omega
  refine ⟨e1, ?_⟩
  rw [e1]
  have hr : ∀ c ∈ cs (maxSucc e - 1) 0 e, 0 ≤ c ∧ c ≤ 0 + (below (maxSucc e - 1) e).length := by
    intro c hc
    obtain ⟨X, Y, h1, h2⟩ := (mem_cs _ _ _ _).1 hc
    have := congrArg (fun l => (below (maxSucc e - 1) l).length) h1
    simp only [below, List.filter_append, List.length_append] at this h2 ⊢
    omega
  obtain ⟨h1, h2, h3⟩ := insFrom_props (maxSucc e - 1) _ _ 0
    (fun x hx => by simpa using (List.mem_filter.1 hx).2) (cs_sorted _ e 0) hr
  exact word_unique _ _ _ 0 h1 hm h2 h3

/-- Deleting all copies of the maximum from an avoider gives an avoider. -/
theorem avoider_delMax {k : Nat} {e : List Nat} (he : Avoider k e) (hne : e ≠ []) :
    Avoider k (delMax e) := by
  rw [(ins_delMax hne).1]; exact avoider_below he (max_mem e hne).2

/-- Every avoider `e ≠ ε` arises from the avoider `delMax e` by an admissible insertion. -/
theorem avoider_build {k : Nat} (hk : 3 ≤ k) {e : List Nat} (he : Avoider k e) (hne : e ≠ []) :
    ∃ v c, Insertion k (delMax e) v c ∧ Admissible (delMax e) v c ∧ e = ins v c (delMax e) := by
  obtain ⟨h1, h2⟩ := ins_delMax hne
  obtain ⟨hM, hm⟩ := max_mem e hne
  have hb : IsBound (below (maxSucc e - 1) e) (p (delMax e)) := by rw [h1]; exact isBound_p _
  obtain ⟨-, a2, a3, a4⟩ := (insertion hk hm hb).1 he
  have hpos : 1 ≤ e.count (maxSucc e - 1) := List.count_pos_iff.2 hM
  rw [← cs_length _ e 0] at hpos a2
  have hI : Insertion k (delMax e) (maxSucc e - 1) (cs (maxSucc e - 1) 0 e) :=
    ⟨fun x hx => by rw [h1] at hx; simpa using (List.mem_filter.1 hx).2, hpos, by omega,
      cs_sorted _ e 0, fun x hx => Nat.le_trans (a4 x hx) (p_le_length _)⟩
  exact ⟨_, _, hI, (admissible_iff (List.length_pos_iff.1 hpos) hI.sorted).2 ⟨a3, a4⟩, h2.symm⟩

/-- The insertion is determined by its result. -/
theorem ins_unique {k v v' : Nat} {c c' e' f' : List Nat} (h : Insertion k e' v c)
    (h' : Insertion k f' v' c') (e : ins v c e' = ins v' c' f') : e' = f' ∧ v = v' ∧ c = c' := by
  have hv : v = v' := by
    have := maxSucc_ins h
    rw [e, maxSucc_ins h'] at this; omega
  subst hv
  exact ⟨by rw [← below_ins h, e, below_ins h'], rfl, by rw [← cs_ins h, e, cs_ins h']⟩

theorem avoider_nil {k : Nat} (hk : 3 ≤ k) : Avoider k [] := by
  refine ⟨by simp [IsInvSeq], by simp, by simp, by simp, fun u hu => ?_⟩
  have := hu.length_le
  simp at this; omega

/-- "Every avoider is obtained from `ε` by successively inserting copies of a new maximum." -/
theorem avoider_induction {k : Nat} (hk : 3 ≤ k) {P : List Nat → Prop} (h0 : P [])
    (h1 : ∀ e' v c, Avoider k e' → Insertion k e' v c → Admissible e' v c → P e' →
      P (ins v c e')) : ∀ e, Avoider k e → P e := by
  have : ∀ n e, dist e = n → Avoider k e → P e := by
    intro n
    induction n with
    | zero =>
      intro e hd he
      by_cases hne : e = []
      · rw [hne]; exact h0
      · obtain ⟨v, c, hI, -, h⟩ := avoider_build hk he hne
        rw [h, dist_ins hI] at hd; omega
    | succ n ih =>
      intro e hd he
      by_cases hne : e = []
      · rw [hne]; exact h0
      · obtain ⟨v, c, hI, hA, h⟩ := avoider_build hk he hne
        have hd' : dist (delMax e) = n := by rw [h, dist_ins hI] at hd; omega
        rw [h]
        exact h1 _ v c (avoider_delMax he hne) hI hA (ih _ hd' (avoider_delMax he hne))
  exact fun e he => this _ e rfl he

/-- For avoiders `max(e) + 1 ≤ p(e)`, so `ρ(e) = p(e) - max(e) - 1 ≥ 0`. -/
theorem maxSucc_le_p {k : Nat} (hk : 3 ≤ k) {e : List Nat} (he : Avoider k e) :
    maxSucc e ≤ p e := by
  by_cases hne : e = []
  · subst hne; exact Nat.zero_le _
  · obtain ⟨v, c, hI, hA, h⟩ := avoider_build hk he hne
    rw [h, maxSucc_ins hI, p_ins hI, pc]
    have := hA.1
    omega

/-! # Section 3. From sequences to paths -/

/-- Steps `U = (1,k)` and `D = (1,-1)`. -/
inductive Step | U | D
  deriving DecidableEq, Repr
open Step

/-- `Leads k h' h P`: the word `P` leads from height `h` to height `h'` without going below `0`.
(The final height `h'` comes first.) -/
def Leads (k h' : Nat) : Nat → List Step → Prop
  | h, []     => h = h'
  | h, U :: P => Leads k h' (h + k) P
  | h, D :: P => 1 ≤ h ∧ Leads k h' (h - 1) P

/-- The set `T_{m,k}`: paths from height `k-2` to `0`, never below `0`, with `m` steps `U`.
They have `km+k-2` steps `D`, see `T_count_D`. -/
def T (m k : Nat) (P : List Step) : Prop := Leads k 0 (k - 2) P ∧ P.count U = m

/-- Equation (3.1): `a = v - max(e')`. -/
def a (e' : List Nat) (v : Nat) : Nat := v + 1 - maxSucc e'

/-- Equation (3.1): `(w_1,…,w_ℓ)` with `w_j = c_{j+1} - c_j` and `w_ℓ = b - c_ℓ`, where
`b = p(e')`. -/
def wvec (b : Nat) : List Nat → List Nat
  | []          => []
  | [c]         => [b - c]
  | c :: d :: r => (d - c) :: wvec b (d :: r)

/-- `D U^{u_1} D U^{u_2} ⋯`. -/
def runs : List Nat → List Step
  | []     => []
  | u :: r => D :: (List.replicate u U ++ runs r)

/-- Equation (3.2) in terms of `q = max(e') + 1` and `b = p(e')`. -/
def uvec (k q b v : Nat) (c : List Nat) : List Nat :=
  if c.length = 1 then List.replicate (k - 3) 0 ++ (v + 1 - q) :: 0 :: wvec b c
  else if twin c then List.replicate (k - 2) 0 ++ (v + 1 - q - 1) :: (wvec b c).drop 1
  else List.replicate (k - 1 - c.length) 0 ++ (v + 1 - q) :: wvec b c

/-- Equation (3.2): the block `B = D U^{u_1} ⋯ D U^{u_k}` of the insertion `(v;c)` into `e'`. -/
def block (k : Nat) (e' : List Nat) (v : Nat) (c : List Nat) : List Step :=
  runs (uvec k (maxSucc e') (p e') v c)

/-! ## Words and heights -/

theorem runs_append (x y : List Nat) : runs (x ++ y) = runs x ++ runs y := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [runs, ih]

theorem runs_zeros (n : Nat) : runs (List.replicate n 0) = List.replicate n D := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, runs, ih]

theorem count_D_runs (x : List Nat) : (runs x).count D = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [runs, ih, List.count_replicate]

theorem count_U_runs (x : List Nat) : (runs x).count U = x.sum := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [runs, ih, List.count_replicate]

theorem ups_runs_inj : ∀ (a b : Nat) (x y : List Nat),
    List.replicate a U ++ runs x = List.replicate b U ++ runs y → a = b ∧ runs x = runs y
  | 0, 0, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, b + 1, x, _, h => by cases x <;> simp [runs, List.replicate_succ] at h
  | a + 1, 0, _, y, h => by cases y <;> simp [runs, List.replicate_succ] at h
  | a + 1, b + 1, x, y, h => by
      have h' : List.replicate a U ++ runs x = List.replicate b U ++ runs y := by
        simpa [List.replicate_succ] using h
      have := ups_runs_inj a b x y h'
      exact ⟨by omega, this.2⟩

theorem runs_inj : ∀ (x y : List Nat), runs x = runs y → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [runs] at h
  | _ :: _, [], h => by simp [runs] at h
  | a :: x, b :: y, h => by
      have h' : List.replicate a U ++ runs x = List.replicate b U ++ runs y := by
        simpa [runs] using h
      have := ups_runs_inj a b x y h'
      rw [this.1, runs_inj x y this.2]

theorem runs_surj : ∀ P : List Step, ∃ x, D :: P = runs x
  | [] => ⟨[0], rfl⟩
  | D :: P => by
      obtain ⟨x, hx⟩ := runs_surj P
      exact ⟨0 :: x, by simp [runs, hx]⟩
  | U :: P => by
      obtain ⟨x, hx⟩ := runs_surj P
      cases x with
      | nil => simp [runs] at hx
      | cons a x => exact ⟨(a + 1) :: x, by simpa [runs, List.replicate_succ] using hx⟩

theorem path_ups {g : Nat} (k : Nat) : ∀ (n h : Nat) (P : List Step),
    Leads k g h (List.replicate n U ++ P) ↔ Leads k g (h + k * n) P
  | 0, h, P => by simp
  | n + 1, h, P => by
      have e : h + k * (n + 1) = h + k + k * n := by rw [Nat.mul_succ]; omega
      rw [List.replicate_succ, List.cons_append, e]
      exact path_ups k n (h + k) P

theorem path_runs_cons {g : Nat} (k h w : Nat) (r : List Nat) (P : List Step) :
    Leads k g h (runs (w :: r) ++ P) ↔ 1 ≤ h ∧ Leads k g (h - 1 + k * w) (runs r ++ P) := by
  simp only [runs, List.cons_append, List.append_assoc, Leads, path_ups]

/-- As long as there are at most `h` steps `D`, nothing can go wrong. -/
theorem path_walk {g : Nat} (k : Nat) : ∀ (x : List Nat) (h : Nat) (P : List Step), x.length ≤ h →
    (Leads k g h (runs x ++ P) ↔ Leads k g (h - x.length + k * x.sum) P)
  | [], h, P, _ => by simp [runs]
  | w :: r, h, P, hl => by
      simp only [List.length_cons] at hl
      rw [path_runs_cons, path_walk k r _ P (by omega)]
      have e : h - 1 + k * w - r.length + k * r.sum
          = h - (w :: r).length + k * (w :: r).sum := by
        simp only [List.length_cons, List.sum_cons, Nat.mul_add]; omega
      rw [e]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem path_count (k : Nat) : ∀ (P : List Step) (h : Nat), Leads k 0 h P →
    P.count D = h + k * P.count U
  | [], h, hp => by simp [Leads] at hp; simp [hp]
  | U :: P, h, hp => by
      have := path_count k P _ hp
      simp [Nat.mul_succ] at this ⊢; omega
  | D :: P, h, hp => by
      have := path_count k P _ hp.2
      have := hp.1
      simp at *; omega

/-- Effect of a word with `k` steps `D`, starting at height `k-2+ks = k(s+1)-2`. -/
theorem block_walk {g : Nat} (k s : Nat) (hk : 3 ≤ k) (x : List Nat) (hx : x.length = k) (P : List Step) :
    Leads k g (k * (s + 1) - 2) (runs x ++ P) ↔
      (1 ≤ s ∨ 1 ≤ (x.take (k - 2)).sum) ∧ Leads k g (k * (s + x.sum) - 2) P := by
  have e0 : k * (s + 1) = k * s + k := Nat.mul_succ k s
  have e1 : k * (s + x.sum) = k * s + k * x.sum := Nat.mul_add ..
  by_cases hs : 1 ≤ s
  · have : k ≤ k * s := Nat.le_mul_of_pos_right k hs
    rw [path_walk k x _ P (by omega)]
    have e : k * (s + 1) - 2 - x.length + k * x.sum = k * (s + x.sum) - 2 := by omega
    rw [e]; simp [hs]
  · have hs0 : s = 0 := by omega
    subst hs0
    have l1 : (x.take (k - 2)).length = k - 2 := by simp; omega
    have l2 : (x.drop (k - 2)).length = 2 := by simp; omega
    have es : x.sum = (x.take (k - 2)).sum + (x.drop (k - 2)).sum := by
      rw [← List.sum_append, List.take_append_drop]
    have er : runs x ++ P = runs (x.take (k - 2)) ++ (runs (x.drop (k - 2)) ++ P) := by
      rw [← List.append_assoc, ← runs_append, List.take_append_drop]
    rw [er, path_walk k _ _ _ (by omega)]
    generalize ht : (x.take (k - 2)).sum = t at *
    generalize hd : x.drop (k - 2) = y at *
    have e2 : k * x.sum = k * t + k * y.sum := by rw [es, Nat.mul_add]
    by_cases h1 : 1 ≤ t
    · have : k ≤ k * t := Nat.le_mul_of_pos_right k h1
      rw [path_walk k y _ P (by omega)]
      have e : k * (0 + 1) - 2 - (x.take (k - 2)).length + k * t - y.length + k * y.sum
          = k * (0 + x.sum) - 2 := by omega
      rw [e]; simp [h1]
    · have t0 : t = 0 := by omega
      subst t0
      have e : k * (0 + 1) - 2 - (x.take (k - 2)).length + k * 0 = 0 := by omega
      rw [e]
      match y, l2 with
      | a :: r, _ => rw [path_runs_cons]; simp

/-- Words that lead from `h` to `g` and from `g` to `h'` can be concatenated. -/
theorem leads_append {k g h' : Nat} {Q : List Step} : ∀ {P : List Step} {h : Nat},
    Leads k g h P → Leads k h' g Q → Leads k h' h (P ++ Q)
  | [], h, hp, hQ => by obtain rfl : h = g := hp; exact hQ
  | U :: P, h, hp, hQ => leads_append (P := P) hp hQ
  | D :: P, h, hp, hQ => ⟨hp.1, leads_append (P := P) hp.2 hQ⟩

/-! ## The numbers `w_j` determine the `c_j` -/

theorem wvec_length (p : Nat) : ∀ c, (wvec p c).length = c.length
  | [] => rfl
  | [_] => rfl
  | _ :: d :: r => by simp [wvec, wvec_length p (d :: r)]

theorem wvec_sum (p : Nat) : ∀ (a : Nat) (c : List Nat), (a :: c).Pairwise (· ≤ ·) →
    (∀ x ∈ a :: c, x ≤ p) → (wvec p (a :: c)).sum = p - a
  | a, [], _, _ => by simp [wvec]
  | a, d :: r, hs, hp => by
      have h1 := wvec_sum p d r (List.pairwise_cons.1 hs).2 (fun x hx => hp x (by simp [hx]))
      have h2 := (List.pairwise_cons.1 hs).1 d (by simp)
      have h3 := hp d (by simp)
      simp only [wvec, List.sum_cons, h1]; omega

/-- Rebuild the `c`'s from the wvec. -/
def unwvec (p : Nat) : List Nat → List Nat
  | []     => []
  | w :: r => (p - (w + r.sum)) :: unwvec p r

theorem unwvec_wvec (p : Nat) : ∀ (c : List Nat), c.Pairwise (· ≤ ·) →
    (∀ x ∈ c, x ≤ p) → unwvec p (wvec p c) = c
  | [], _, _ => rfl
  | [a], _, h => by have := h a (by simp); simp [wvec, unwvec]; omega
  | a :: d :: r, hs, hp => by
      have h1 := unwvec_wvec p (d :: r) (List.pairwise_cons.1 hs).2
        (fun x hx => hp x (by simp [hx]))
      have h2 := wvec_sum p d r (List.pairwise_cons.1 hs).2 (fun x hx => hp x (by simp [hx]))
      have h3 := (List.pairwise_cons.1 hs).1 d (by simp)
      have h4 := hp d (by simp)
      simp only [wvec, unwvec, h1, h2]
      congr 1; omega

theorem unwvec_props (p : Nat) : ∀ (w : List Nat), w.sum ≤ p →
    wvec p (unwvec p w) = w ∧ (unwvec p w).Pairwise (· ≤ ·) ∧
    (∀ x ∈ unwvec p w, p - w.sum ≤ x ∧ x ≤ p) ∧ (unwvec p w).length = w.length
  | [], _ => by simp [unwvec, wvec]
  | [a], h => by simp [unwvec, wvec] at *; omega
  | a :: b :: r, h => by
      simp only [List.sum_cons] at h
      obtain ⟨h1, h2, h3, h4⟩ := unwvec_props p (b :: r) (by simp; omega)
      simp only [List.sum_cons] at h3
      refine ⟨?_, ?_, ?_, by simp [unwvec] at h4 ⊢; omega⟩
      · simp only [unwvec] at h1 ⊢
        simp only [wvec, h1, List.sum_cons]
        congr 1; omega
      · rw [unwvec, List.pairwise_cons]
        refine ⟨fun x hx => ?_, h2⟩
        have := h3 x hx
        simp only [List.sum_cons]; omega
      · intro x hx
        rw [unwvec, List.mem_cons] at hx
        simp only [List.sum_cons] at hx ⊢
        rcases hx with hx | hx
        · omega
        · have := h3 x hx; omega

/-- Split off the first nonzero entry. -/
theorem first_nonzero : ∀ x : List Nat, 1 ≤ x.sum →
    ∃ r a y, 1 ≤ a ∧ x = List.replicate r 0 ++ a :: y
  | [], h => by simp at h
  | 0 :: x, h => by
      obtain ⟨r, a, y, ha, hx⟩ := first_nonzero x (by simpa using h)
      exact ⟨r + 1, a, y, ha, by simp [List.replicate_succ, hx]⟩
  | (n + 1) :: x, _ => ⟨0, n + 1, x, by omega, by simp⟩

theorem first_nonzero_unique : ∀ (r s a b : Nat) (x y : List Nat), 1 ≤ a → 1 ≤ b →
    List.replicate r 0 ++ a :: x = List.replicate s 0 ++ b :: y → r = s ∧ a = b ∧ x = y
  | 0, 0, _, _, _, _, _, _, h => by simpa using h
  | 0, s + 1, _, _, _, _, ha, _, h => by simp [List.replicate_succ] at h; omega
  | r + 1, 0, _, _, _, _, _, hb, h => by simp [List.replicate_succ] at h; omega
  | r + 1, s + 1, a, b, x, y, ha, hb, h => by
      have := first_nonzero_unique r s a b x y ha hb (by simpa [List.replicate_succ] using h)
      exact ⟨by omega, this.2⟩

theorem zeros_of_sum : ∀ x : List Nat, x.sum = 0 → x = List.replicate x.length 0
  | [], _ => rfl
  | a :: x, h => by
      simp only [List.sum_cons] at h
      have := zeros_of_sum x (by omega)
      rw [List.length_cons, List.replicate_succ, ← this]
      congr 1; omega

/-! ## The vector `u` of an admissible insertion -/

/-- The rank of the new word, see `rho_ins`. -/
def rk (v : Nat) (c : List Nat) : Nat := pc c - (v + 1)

theorem runs_zeros_cons (n a : Nat) (y : List Nat) :
    runs (List.replicate n 0 ++ a :: y) =
      List.replicate (n + 1) D ++ (List.replicate a U ++ runs y) := by
  rw [runs_append, runs_zeros, List.replicate_succ']
  simp [runs]

theorem twin_len {c : List Nat} (h : twin c = true) : ∃ a, c = [a, a] := by
  match c, h with
  | [a, b], h => exact ⟨a, by simp [twin] at h; simp [h]⟩

theorem uvec_length (k q p v : Nat) (c : List Nat) (hk : 3 ≤ k) (hc : c.length < k) :
    (uvec k q p v c).length = k := by
  unfold uvec
  split
  · simp [wvec_length]; omega
  · split
    · rename_i h
      obtain ⟨a, rfl⟩ := twin_len h
      simp [wvec]; omega
    · simp [wvec_length]; omega

/-- Equation (3.3): `u_1 + ⋯ + u_k = s' - s + 1`, where `s' = b - q` and `s = rk v c`. -/
theorem uvec_sum {k q p v : Nat} {c : List Nat} (h : Adm k q p v c) :
    (uvec k q p v c).sum + rk v c = p - q + 1 := by
  obtain ⟨hq, hne, -, hs, hv, hp⟩ := h
  cases c with
  | nil => exact absurd rfl hne
  | cons a r =>
    have g := wvec_sum p a r hs hp
    have h1 := hv a (by simp)
    have h2 := hp a (by simp)
    unfold uvec rk pc
    split
    · rename_i hl
      have : r = [] := by simpa using hl
      subst this
      simp [wvec, twin]; omega
    · split
      · rename_i ht
        obtain ⟨b, hb⟩ := twin_len ht
        obtain ⟨rfl, rfl⟩ : a = b ∧ r = [b] := by simpa using hb
        simp [wvec, twin]; omega
      · rename_i ht
        simp [g, ht]; omega

/-- `v ≤ c_1` gives `s ≥ 1` or `(u_1,…,u_{k-2}) ≠ 0`: the block does not go below `0`. -/
theorem uvec_front {k q p v : Nat} {c : List Nat} (hk : 3 ≤ k) (h : Adm k q p v c)
    : 1 ≤ rk v c ∨ 1 ≤ ((uvec k q p v c).take (k - 2)).sum := by
  obtain ⟨hq, hne, hl, hs, hv, hp⟩ := h
  have key : ∀ n (y : List Nat), n < k - 2 →
      1 ≤ ((List.replicate n 0 ++ (v + 1 - q) :: y).take (k - 2)).sum := by
    intro n y hn
    obtain ⟨j, hj⟩ : ∃ j, k - 2 - n = j + 1 := ⟨k - 2 - n - 1, by omega⟩
    rw [List.take_append, List.length_replicate, hj, List.take_succ_cons]
    simp; omega
  cases c with
  | nil => exact absurd rfl hne
  | cons a r =>
    have h1 := hv a (by simp)
    unfold uvec
    split
    · exact Or.inr (key _ _ (by omega))
    · split
      · rename_i ht
        left; simp only [rk, pc, ht, List.headD_cons, ite_true]; omega
      · rename_i h1 _
        refine Or.inr (key _ _ ?_)
        simp only [List.length_cons] at h1 hl ⊢; omega

/-- Every `u` allowed by the heights has one of the forms in (3.2), for an admissible insertion. -/
theorem uvec_surj {k q p s : Nat} (hk : 3 ≤ k) (hqp : q ≤ p) {u : List Nat} (hu : u.length = k)
    (hsum : u.sum + s = p - q + 1) (hf : 1 ≤ s ∨ 1 ≤ (u.take (k - 2)).sum) :
    ∃ v c, Adm k q p v c ∧ uvec k q p v c = u ∧ rk v c = s := by
  -- twin case
  have twinCase : ∀ a w, u = List.replicate (k - 2) 0 ++ [a, w] → 1 ≤ s →
      ∃ v c, Adm k q p v c ∧ uvec k q p v c = u ∧ rk v c = s := by
    intro a w e hs
    subst e
    simp at hsum
    refine ⟨q + a, [p - w, p - w], ⟨by omega, by simp, by simp; omega, by simp; omega, ?_, ?_⟩, ?_, ?_⟩
    · simp; omega
    · simp
    · simp [uvec, twin, wvec]; omega
    · simp [rk, pc, twin]; omega
  by_cases hz : (u.take (k - 2)).sum = 0
  · have e := zeros_of_sum _ hz
    have l2 : (u.drop (k - 2)).length = 2 := by simp; omega
    have lt : (u.take (k - 2)).length = k - 2 := by simp; omega
    match hd : u.drop (k - 2), l2 with
    | [a, w], _ =>
      refine twinCase a w ?_ (by omega)
      rw [← hd, ← lt, ← e, lt, List.take_append_drop]
  · obtain ⟨r, a, y, ha, e⟩ := first_nonzero (u.take (k - 2)) (by omega)
    have lt : (u.take (k - 2)).length = k - 2 := by simp; omega
    have lr : r + (y.length + 1) = k - 2 := by rw [← lt, e]; simp
    -- `w` is everything after the first nonzero entry
    obtain ⟨w, hw⟩ : ∃ w, w = y ++ u.drop (k - 2) := ⟨_, rfl⟩
    have eu : u = List.replicate r 0 ++ a :: w := by
      conv => lhs; rw [← List.take_append_drop (k - 2) u, e]
      simp [hw]
    have lw : w.length = k - 1 - r := by
      have := congrArg List.length eu
      simp at this; omega
    have hsw : a + w.sum + s = p - q + 1 := by
      have := congrArg List.sum eu
      simp at this; omega
    obtain ⟨g1, g2, g3, g4⟩ := unwvec_props p w (by omega)
    by_cases h1 : w.length = 2 ∧ w.headD 0 = 0
    · -- single occurrence
      match w, h1 with
      | [z, w'], ⟨_, hz⟩ =>
        have hz : z = 0 := by simpa using hz
        subst hz
        simp at hsw lw
        have hr : r = k - 3 := by omega
        refine ⟨q + a - 1, [p - w'], ⟨by omega, by simp, by simp; omega, by simp, ?_, ?_⟩, ?_, ?_⟩
        · simp; omega
        · simp
        · rw [eu, hr]; simp [uvec, wvec]; omega
        · simp [rk, pc, twin]; omega
    · -- general case
      have hlen : 2 ≤ w.length := by omega
      match w, hlen with
      | z :: z' :: t, _ =>
        have hsum' : (z :: z' :: t).sum = z + (z' + t.sum) := by simp
        have nt : twin (unwvec p (z :: z' :: t)) = false := by
          cases t with
          | nil =>
            have : z ≠ 0 := by intro h; exact h1 (by simp [h])
            simp at hsw
            simp [unwvec, twin]; omega
          | cons b t => simp [unwvec, twin]
        refine ⟨q + a - 1, unwvec p (z :: z' :: t),
          ⟨by omega, by simp [unwvec], by omega, g2, ?_, fun x hx => (g3 x hx).2⟩, ?_, ?_⟩
        · intro x hx
          have := (g3 x hx).1; omega
        · have h2 : (unwvec p (z :: z' :: t)).length ≠ 1 := by rw [g4]; simp
          have hr : k - 1 - (z :: z' :: t).length = r := by omega
          have ha' : q + a - 1 + 1 - q = a := by omega
          unfold uvec
          rw [ite_eq_right h2, nt, g1, g4, hr, ha', eu]; simp
        · simp only [rk, pc, nt]
          simp [unwvec]
          simp at hsw
          omega

theorem wvec_inj {p : Nat} {c d : List Nat} (hc : c.Pairwise (· ≤ ·)) (hd : d.Pairwise (· ≤ ·))
    (hc' : ∀ x ∈ c, x ≤ p) (hd' : ∀ x ∈ d, x ≤ p) (h : wvec p c = wvec p d) : c = d := by
  rw [← unwvec_wvec p c hc hc', ← unwvec_wvec p d hd hd', h]

/-- The three forms in (3.2), with `a` and `w_j` written out. -/
theorem uvec_shape {k q p v : Nat} {c : List Nat} (hk : 3 ≤ k) (h : Adm k q p v c) :
    (∃ x, c = [x] ∧ x ≤ p ∧ uvec k q p v c = List.replicate (k - 3) 0 ++ (v + 1 - q) :: [0, p - x]) ∨
    (∃ x, c = [x, x] ∧ x ≤ p ∧ uvec k q p v c = List.replicate (k - 2) 0 ++ [v - q, p - x]) ∨
    (2 ≤ c.length ∧ (∀ y, wvec p c ≠ [0, y]) ∧
      uvec k q p v c = List.replicate (k - 1 - c.length) 0 ++ (v + 1 - q) :: wvec p c) := by
  obtain ⟨hq, hne, hl, hs, hv, hp⟩ := h
  match c, hne with
  | [x], _ => left; exact ⟨x, rfl, hp x (by simp), by simp [uvec, wvec]⟩
  | x :: y :: r, _ =>
    right
    by_cases ht : twin (x :: y :: r) = true
    · obtain ⟨b, hb⟩ := twin_len ht
      left
      refine ⟨b, hb, hp b (by rw [hb]; simp), ?_⟩
      rw [hb]; simp [uvec, twin, wvec]; omega
    · right
      refine ⟨by simp, ?_, by simp [uvec, ht]⟩
      intro z hz
      cases r with
      | nil =>
        have := (List.pairwise_cons.1 hs).1 y (by simp)
        simp [wvec] at hz; simp [twin] at ht; omega
      | cons b r =>
        have := congrArg List.length hz
        simp [wvec_length] at this

theorem uvec_inj {k q p v v' : Nat} {c c' : List Nat} (hk : 3 ≤ k) (h : Adm k q p v c)
    (h' : Adm k q p v' c') (e : uvec k q p v c = uvec k q p v' c') : v = v' ∧ c = c' := by
  have hq := h.1
  have hq' := h'.1
  -- a twin vector vanishes on its first `k-2` entries, the others do not
  have front : ∀ n a (y : List Nat) (b w : Nat), n < k - 2 → 1 ≤ a →
      List.replicate n 0 ++ a :: y ≠ List.replicate (k - 2) 0 ++ [b, w] := by
    intro n a y b w hn ha he
    have := congrArg (fun l => l[n]?) he
    simp [List.getElem?_append, hn] at this
    omega
  rcases uvec_shape hk h with ⟨x, hc, hx, u⟩ | ⟨x, hc, hx, u⟩ | ⟨hl, hn, u⟩ <;>
  rcases uvec_shape hk h' with ⟨x', hc', hx', u'⟩ | ⟨x', hc', hx', u'⟩ | ⟨hl', hn', u'⟩ <;>
  rw [u, u'] at e
  · have := (first_nonzero_unique _ _ _ _ _ _ (by omega) (by omega) e).2
    simp at this
    subst hc hc'
    exact ⟨by omega, by simp; omega⟩
  · exact absurd e (front _ _ _ _ _ (by omega) (by omega))
  · have := (first_nonzero_unique _ _ _ _ _ _ (by omega) (by omega) e).2.2
    exact absurd this.symm (hn' _)
  · exact absurd e.symm (front _ _ _ _ _ (by omega) (by omega))
  · have := List.append_cancel_left e
    simp at this
    subst hc hc'
    exact ⟨by omega, by simp; omega⟩
  · exact absurd e.symm (front _ _ _ _ _ (by omega) (by omega))
  · have := (first_nonzero_unique _ _ _ _ _ _ (by omega) (by omega) e).2.2
    exact absurd this (hn _)
  · exact absurd e (front _ _ _ _ _ (by omega) (by omega))
  · have := (first_nonzero_unique _ _ _ _ _ _ (by omega) (by omega) e).2
    exact ⟨by omega, wvec_inj h.2.2.2.1 h'.2.2.2.1 h.2.2.2.2.2 h'.2.2.2.2.2 this.2⟩

/-! ## Lemma 3.1 -/

/-- The second column of (3.2), one copy: `B = D^{k-2} U^a D D U^{w_1}`. -/
theorem block_single {k : Nat} (hk : 3 ≤ k) (e' : List Nat) (v c₁ : Nat) :
    block k e' v [c₁] = List.replicate (k - 2) D ++ List.replicate (a e' v) U ++ [D, D] ++
      List.replicate (p e' - c₁) U := by
  rw [block, uvec, ite_eq_left (show [c₁].length = 1 from rfl), runs_zeros_cons, show k - 3 + 1 = k - 2 by omega]
  simp [runs, wvec, a]

/-- The second column of (3.2), a twin: `B = D^{k-1} U^{a-1} D U^{w_2}`. -/
theorem block_twin {k : Nat} (hk : 3 ≤ k) (e' : List Nat) (v c₁ : Nat) :
    block k e' v [c₁, c₁] = List.replicate (k - 1) D ++ List.replicate (a e' v - 1) U ++ [D] ++
      List.replicate (p e' - c₁) U := by
  rw [block, uvec, ite_eq_right (by simp), ite_eq_left (by simp [twin]), runs_zeros_cons,
    show k - 2 + 1 = k - 1 by omega]
  simp [runs, wvec, a]

/-- The second column of (3.2), otherwise: `B = D^{k-ℓ} U^a D U^{w_1} ⋯ D U^{w_ℓ}`. -/
theorem block_other {k : Nat} (hk : 3 ≤ k) (e' : List Nat) (v : Nat) {c : List Nat}
    (h1 : c.length ≠ 1) (h2 : twin c = false) (hc : c.length ≤ k - 1) :
    block k e' v c = List.replicate (k - c.length) D ++ List.replicate (a e' v) U ++
      runs (wvec (p e') c) := by
  rw [block, uvec, ite_eq_right h1, ite_eq_right (by simp [h2]), runs_zeros_cons,
    show k - 1 - c.length + 1 = k - c.length by omega]
  simp [a]

theorem ht {k : Nat} (hk : 3 ≤ k) (s : Nat) : k - 2 + k * s = k * (s + 1) - 2 := by
  rw [Nat.mul_succ]; omega

/-- **Lemma 3.1** (`lem:block`).  Let `e'` be an avoider.  The map `(v;c) ↦ B` is a bijection from the
admissible insertions into `e'` to the words `B` that begin with `D`, contain `k` letters `D`, and
lead from height `k-2+ks` to `k-2+kρ(e')` for some `s ≥ 0` without going below `0`; and `s` is the
rank of the new avoider. -/
theorem lem_block {k : Nat} (hk : 3 ≤ k) {e' : List Nat} (he' : Avoider k e') :
    (∀ v c, Insertion k e' v c → Admissible e' v c →
      (∃ B', block k e' v c = D :: B') ∧ (block k e' v c).count D = k ∧
      Leads k (k - 2 + k * rho e') (k - 2 + k * rho (ins v c e')) (block k e' v c)) ∧
    (∀ B s, (∃ B', B = D :: B') → B.count D = k →
      Leads k (k - 2 + k * rho e') (k - 2 + k * s) B →
      ∃ v c, (Insertion k e' v c ∧ Admissible e' v c ∧ block k e' v c = B) ∧
        rho (ins v c e') = s ∧
        ∀ v' c', Insertion k e' v' c' ∧ Admissible e' v' c' ∧ block k e' v' c' = B →
          v' = v ∧ c' = c) := by
  have hq := maxSucc_le_p hk he'
  constructor
  · intro v c hI hA
    have h := (adm_iff hk).1 ⟨hI, hA⟩
    have hl := uvec_length k (maxSucc e') (p e') v c hk h.2.2.1
    have hs := uvec_sum h
    have hf := uvec_front hk h
    refine ⟨?_, by rw [block, count_D_runs, hl], ?_⟩
    · rw [block]
      cases hu : uvec k (maxSucc e') (p e') v c with
      | nil => rw [hu] at hl; simp at hl; omega
      | cons x y => exact ⟨_, rfl⟩
    · have hr : rho (ins v c e') = rk v c := rho_ins hI
      rw [hr, ht hk, ht hk, block, ← List.append_nil (runs _), block_walk k _ hk _ hl]
      refine ⟨hf, ?_⟩
      rw [Leads, show rk v c + (uvec k (maxSucc e') (p e') v c).sum = rho e' + 1 by
        rw [rho]; omega]
  · rintro B s ⟨B', rfl⟩ hc hB
    obtain ⟨x, hx⟩ := runs_surj B'
    rw [hx] at hc hB ⊢
    rw [count_D_runs] at hc
    rw [ht hk, ht hk, ← List.append_nil (runs _), block_walk k s hk x hc] at hB
    obtain ⟨hf, hB⟩ := hB
    rw [Leads] at hB
    have h1 : 1 ≤ s + x.sum := by
      rcases hf with h | h
      · omega
      · have : x.sum = (x.take (k - 2)).sum + (x.drop (k - 2)).sum := by
          rw [← List.sum_append, List.take_append_drop]
        omega
    have h2 : k ≤ k * (s + x.sum) := Nat.le_mul_of_pos_right k h1
    have h3 : k ≤ k * (rho e' + 1) := Nat.le_mul_of_pos_right k (by omega)
    have h4 : s + x.sum = rho e' + 1 := Nat.eq_of_mul_eq_mul_left (show 0 < k by omega) (by omega)
    obtain ⟨v, c, a1, a2, a3⟩ := uvec_surj (s := s) hk hq hc (by rw [rho] at h4; omega) hf
    obtain ⟨hI, hA⟩ := (adm_iff hk).2 a1
    refine ⟨v, c, ⟨hI, hA, by rw [block, a2]⟩, (rho_ins hI).trans a3, ?_⟩
    rintro v' c' ⟨hI', hA', h'⟩
    exact uvec_inj hk ((adm_iff hk).1 ⟨hI', hA'⟩) a1 (by rw [a2]; exact runs_inj _ _ h')

/-! ## The map `Θ` -/

/-- The word `B_i ⋯ B_1 D^{k-2}` of the entries `< N` of `e`: for each value `v`, from the largest to
the smallest, the block of the insertion of `v` into the word `below v e` of the smaller entries. -/
def lowerFrom (k : Nat) : Nat → List Nat → List Step
  | 0,     _ => List.replicate (k - 2) D
  | v + 1, e => if v ∈ e then block k (below v e) v (cs v 0 e) ++ lowerFrom k v (below v e)
                else lowerFrom k v e

/-- `B_m B_{m-1} ⋯ B_1 D^{k-2}`. -/
def lower (k : Nat) (e : List Nat) : List Step := lowerFrom k (maxSucc e) e

/-- `Θ(e) = U^{ρ(e)} B_m B_{m-1} ⋯ B_1 D^{k-2}`. -/
def Theta (k : Nat) (e : List Nat) : List Step := List.replicate (rho e) U ++ lower k e

theorem lowerFrom_mono (k : Nat) (e : List Nat) (N : Nat) (h : ∀ x ∈ e, x < N) :
    ∀ j, lowerFrom k (N + j) e = lowerFrom k N e
  | 0 => rfl
  | j + 1 => by
      have : N + j ∉ e := fun hx => by have := h _ hx; omega
      rw [← Nat.add_assoc, lowerFrom, ite_eq_right this]
      exact lowerFrom_mono k e N h j

theorem lower_nil (k : Nat) : lower k [] = List.replicate (k - 2) D := rfl

/-- The blocks of the new word are the new block followed by the old ones. -/
theorem lower_ins {k v : Nat} {c e' : List Nat} (h : Insertion k e' v c) :
    lower k (ins v c e') = block k e' v c ++ lower k e' := by
  rw [lower, maxSucc_ins h, lowerFrom, ite_eq_left (mem_ins_self h), below_ins h, cs_ins h, lower]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (maxSucc_le e' v h.gt)
  rw [show lowerFrom k v e' = lowerFrom k (maxSucc e' + j) e' by rw [← hj],
    lowerFrom_mono k e' _ (lt_maxSucc e') j]

theorem block_runs {k v : Nat} {c e' : List Nat} (hk : 3 ≤ k) (h : Insertion k e' v c)
    (hA : Admissible e' v c) : ∃ x, x.length = k ∧ block k e' v c = runs x :=
  ⟨_, uvec_length _ _ _ _ _ hk ((adm_iff hk).1 ⟨h, hA⟩).2.2.1, rfl⟩

theorem lower_runs {k : Nat} (hk : 3 ≤ k) : ∀ e, Avoider k e →
    ∃ x, x.length = k * dist e + (k - 2) ∧ lower k e = runs x := by
  refine avoider_induction hk ⟨List.replicate (k - 2) 0, by simp [dist], (runs_zeros _).symm⟩ ?_
  rintro e' v c - hI hA ⟨x, h1, h2⟩
  obtain ⟨y, h3, h4⟩ := block_runs hk hI hA
  refine ⟨y ++ x, ?_, by rw [lower_ins hI, h4, h2, runs_append]⟩
  rw [List.length_append, h1, h3, dist_ins hI, Nat.mul_succ]; omega

/-- The blocks lead from height `k-2+kρ(e)` to `0`. -/
theorem lower_leads {k : Nat} (hk : 3 ≤ k) : ∀ e, Avoider k e →
    Leads k 0 (k - 2 + k * rho e) (lower k e) := by
  refine avoider_induction hk ?_ ?_
  · have h := path_walk (g := 0) k (List.replicate (k - 2) 0) (k - 2 + k * rho []) []
      (by simp)
    rw [lower_nil, ← runs_zeros, ← List.append_nil (runs _), h]
    simp [rho, p, maxSucc, Leads]
  · intro e' v c he' hI hA ih
    rw [lower_ins hI]
    exact leads_append (((lem_block hk he').1 v c hI hA).2.2) ih

theorem dist_zero {k : Nat} (hk : 3 ≤ k) {e : List Nat} (he : Avoider k e) (h : dist e = 0) :
    e = [] := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨v, c, hI, -, h'⟩ := avoider_build hk he hne
  rw [h', dist_ins hI] at h; omega

/-- The blocks determine the avoider (uniqueness in Lemma 3.1, applied successively). -/
theorem lower_inj {k : Nat} (hk : 3 ≤ k) : ∀ e, Avoider k e → ∀ f, Avoider k f →
    dist e = dist f → lower k e = lower k f → e = f := by
  refine avoider_induction hk ?_ ?_
  · intro f hf hd _
    exact (dist_zero hk hf (by rw [← hd]; rfl)).symm
  · intro e' v c he' hI hA ih f hf hd hl
    have hne : f ≠ [] := by
      rintro rfl
      rw [dist_ins hI] at hd; simp [dist] at hd
    obtain ⟨v', c', hI', hA', h'⟩ := avoider_build hk hf hne
    have hf' := avoider_delMax hf hne
    generalize delMax f = f' at *
    subst h'
    rw [dist_ins hI, dist_ins hI'] at hd
    obtain ⟨x, x1, x2⟩ := lower_runs hk e' he'
    obtain ⟨y, y1, y2⟩ := lower_runs hk f' hf'
    have hu := uvec_length k (maxSucc e') (p e') v c hk ((adm_iff hk).1 ⟨hI, hA⟩).2.2.1
    have hu' := uvec_length k (maxSucc f') (p f') v' c' hk ((adm_iff hk).1 ⟨hI', hA'⟩).2.2.1
    rw [lower_ins hI, lower_ins hI', x2, y2, block, block, ← runs_append, ← runs_append] at hl
    obtain ⟨l1, l2⟩ := List.append_inj (runs_inj _ _ hl) (by rw [hu, hu'])
    obtain rfl := ih f' hf' (by omega) (by rw [x2, y2, l2])
    obtain ⟨rfl, rfl⟩ := uvec_inj hk ((adm_iff hk).1 ⟨hI, hA⟩) ((adm_iff hk).1 ⟨hI', hA'⟩) l1
    rfl

/-- Existence: Lemma 3.1, applied successively to `B_1, B_2, …, B_n`. -/
theorem lower_surj {k : Nat} (hk : 3 ≤ k) : ∀ (n s : Nat) (x : List Nat),
    x.length = k * n + (k - 2) → Leads k 0 (k - 2 + k * s) (runs x) →
    ∃ e, Avoider k e ∧ dist e = n ∧ rho e = s ∧ lower k e = runs x
  | 0, s, x, hx, hp => by
      have hx : x.length = k - 2 := by simpa using hx
      rw [← List.append_nil (runs x), path_walk k x _ _ (by omega)] at hp
      simp only [Leads] at hp
      have h1 : k * s = 0 := by omega
      have h2 : k * x.sum = 0 := by omega
      have h1 : s = 0 := by rcases Nat.mul_eq_zero.1 h1 with h | h <;> omega
      have h2 : x.sum = 0 := by rcases Nat.mul_eq_zero.1 h2 with h | h <;> omega
      refine ⟨[], avoider_nil hk, rfl, by rw [h1]; rfl, ?_⟩
      rw [zeros_of_sum x h2, hx, runs_zeros]; rfl
  | n + 1, s, x, hx, hp => by
      have e0 : k * (n + 1) = k * n + k := Nat.mul_succ k n
      have l1 : (x.take k).length = k := by simp; omega
      have l2 : (x.drop k).length = k * n + (k - 2) := by simp; omega
      have hp0 := hp
      rw [ht hk, ← List.take_append_drop k x, runs_append, block_walk k s hk _ l1] at hp
      obtain ⟨hf, hp⟩ := hp
      have hpos : 1 ≤ s + (x.take k).sum := by
        rcases hf with h | h
        · omega
        · have : (x.take k).sum = ((x.take k).take (k - 2)).sum + ((x.take k).drop (k - 2)).sum := by
            rw [← List.sum_append, List.take_append_drop]
          omega
      obtain ⟨t, htt⟩ : ∃ t, s + (x.take k).sum = t + 1 := ⟨s + (x.take k).sum - 1, by omega⟩
      rw [htt, ← ht hk] at hp
      obtain ⟨e', he', hn, hr, hl⟩ := lower_surj hk n t _ l2 hp
      have hB : Leads k (k - 2 + k * rho e') (k - 2 + k * s) (runs (x.take k)) := by
        rw [ht hk s, ← List.append_nil (runs _), block_walk k s hk _ l1]
        exact ⟨hf, by rw [Leads, htt, hr, ht hk]⟩
      have hD : ∃ B', runs (x.take k) = D :: B' := by
        cases hh : x.take k with
        | nil => rw [hh] at l1; simp at l1; omega
        | cons y z => exact ⟨_, rfl⟩
      obtain ⟨v, c, ⟨hI, hA, hb⟩, hs, -⟩ :=
        (lem_block hk he').2 _ s hD (by rw [count_D_runs, l1]) hB
      refine ⟨ins v c e', (lem_ins hk he' hI).2 hA, by rw [dist_ins hI, hn], hs, ?_⟩
      rw [lower_ins hI, hb, hl, ← runs_append, List.take_append_drop]

theorem T_count_D {m k : Nat} (hk : 3 ≤ k) {P : List Step} (h : T m k P) :
    P.count D = k * m + (k - 2) := by
  rw [path_count k P _ h.1, h.2]; omega

theorem T_of_count {m k : Nat} (hk : 3 ≤ k) {P : List Step} (h : Leads k 0 (k - 2) P)
    (hD : P.count D = k * m + (k - 2)) : T m k P := by
  have := path_count k P _ h
  exact ⟨h, Nat.eq_of_mul_eq_mul_left (show 0 < k by omega) (by omega)⟩

theorem Theta_bij {m k : Nat} (hk : 3 ≤ k) : IsBij (A m k) (T m k) (Theta k) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro e ⟨he, hm⟩
    obtain ⟨x, h1, h2⟩ := lower_runs hk e he
    refine T_of_count hk ?_ ?_
    · rw [Theta, path_ups]; exact lower_leads hk e he
    · rw [Theta, List.count_append, h2, count_D_runs, h1, hm]
      simp [List.count_replicate]
  · rintro e f ⟨he, hm⟩ ⟨hf, hm'⟩ h
    obtain ⟨x, h1, h2⟩ := lower_runs hk e he
    obtain ⟨y, h3, h4⟩ := lower_runs hk f hf
    rw [Theta, Theta, h2, h4] at h
    exact lower_inj hk e he f hf (by rw [hm, hm']) (by rw [h2, h4, (ups_runs_inj _ _ _ _ h).2])
  · intro P hP
    have hD := T_count_D hk hP
    obtain ⟨x, hx⟩ := runs_surj P
    match x, hx with
    | [], hx => simp [runs] at hx
    | t :: y, hx =>
      have hx : P = List.replicate t U ++ runs y := by simpa [runs] using hx
      have ly : y.length = k * m + (k - 2) := by
        rw [← count_D_runs, ← hD, hx]; simp [List.count_append, List.count_replicate]
      have hp := hP.1
      rw [hx, path_ups] at hp
      obtain ⟨e, h1, h2, h3, h4⟩ := lower_surj hk m t y ly hp
      exact ⟨e, ⟨h1, h2⟩, by rw [Theta, h3, h4, hx]⟩

theorem lower_begins {k : Nat} (hk : 3 ≤ k) {e : List Nat} (he : Avoider k e) :
    ∃ Q, lower k e = D :: Q := by
  obtain ⟨x, h1, h2⟩ := lower_runs hk e he
  cases x with
  | nil => simp at h1; omega
  | cons y z => exact ⟨_, h2⟩

theorem below_below {u v : Nat} (h : u ≤ v) (e : List Nat) : below u (below v e) = below u e := by
  simp only [below, List.filter_filter]
  refine List.filter_congr (fun x _ => ?_)
  rw [Bool.eq_iff_iff]; simp; omega

/-- The heights inside `B_m ⋯ B_1 D^{k-2}`. -/
theorem lower_heights {k : Nat} (hk : 3 ≤ k) : ∀ e, Avoider k e → ∀ v ∈ e,
    ∃ X, lower k e = X ++ (block k (below v e) v (cs v 0 e) ++ lower k (below v e)) ∧
      Leads k (k - 2 + k * rho (below (v + 1) e)) (k - 2 + k * rho e) X ∧
      Leads k (k - 2 + k * rho (below v e)) (k - 2 + k * rho (below (v + 1) e))
        (block k (below v e) v (cs v 0 e)) := by
  refine avoider_induction hk (by simp) ?_
  intro e' w c he' hI hA ih v hv
  by_cases h : v = w
  · subst h
    have e1 : below (v + 1) (ins v c e') = ins v c e' :=
      below_self (fun x hx => by have := ins_le hI x hx; omega)
    rw [below_ins hI, cs_ins hI, e1]
    exact ⟨[], lower_ins hI, rfl, ((lem_block hk he').1 v c hI hA).2.2⟩
  · have hv' : v ∈ e' := by
      rcases (mem_ins hI v).1 hv with h' | h'
      · exact absurd h' h
      · exact h'
    have hlt := hI.gt v hv'
    have e1 : ∀ u, u ≤ w → below u (ins w c e') = below u e' := fun u hu => by
      rw [← below_below hu, below_ins hI]
    have e2 : cs v 0 (ins w c e') = cs v 0 e' := by rw [← cs_below hlt, below_ins hI]
    obtain ⟨X, h1, h2, h3⟩ := ih v hv'
    rw [e1 v (by omega), e1 (v + 1) (by omega), e2]
    exact ⟨block k e' w c ++ X, by rw [lower_ins hI, h1, List.append_assoc],
      leads_append ((lem_block hk he').1 w c hI hA).2.2 h2, h3⟩

/-- **Theorem 3.2** (`thm:main`).  `Θ : A_{m,k} → T_{m,k}` is a bijection.  The path `Θ(e)` begins with
exactly `ρ(e)` letters `U`.  For each value `v = v_i` of `e`, with `e^{(i-1)} = below v e` (the entries
`< v_i`) and `e^{(i)} = below (v+1) e` (the entries `≤ v_i`), the path is at height `k-2+kρ(e^{(i)})`
before the block `B_i` and at height `k-2+kρ(e^{(i-1)})` after it. -/
theorem thm_main {m k : Nat} (hk : 3 ≤ k) :
    IsBij (A m k) (T m k) (Theta k) ∧
    ∀ e, A m k e →
      (∃ Q, Theta k e = List.replicate (rho e) U ++ D :: Q) ∧
      ∀ v ∈ e, ∃ X, Theta k e = X ++ (block k (below v e) v (cs v 0 e) ++ lower k (below v e)) ∧
        Leads k (k - 2 + k * rho (below (v + 1) e)) (k - 2) X ∧
        Leads k (k - 2 + k * rho (below v e)) (k - 2 + k * rho (below (v + 1) e))
          (block k (below v e) v (cs v 0 e)) := by
  refine ⟨Theta_bij hk, fun e he => ⟨?_, fun v hv => ?_⟩⟩
  · obtain ⟨Q, hQ⟩ := lower_begins hk he.1
    exact ⟨Q, by rw [Theta, hQ]⟩
  · obtain ⟨X, h1, h2, h3⟩ := lower_heights hk e he.1 v hv
    exact ⟨List.replicate (rho e) U ++ X, by rw [Theta, h1, List.append_assoc],
      (path_ups k _ _ _).2 h2, h3⟩

/-! ## The map `Θ~` -/

/-- `W = D^{k-1-ℓ} U^a D U^{c_1-v} D U^{w_1} ⋯ D U^{w_ℓ}`. -/
def W (k : Nat) (e' : List Nat) (v : Nat) (c : List Nat) : List Step :=
  List.replicate (k - 1 - c.length) D ++ (List.replicate (a e' v) U ++
    runs ((c.headD 0 - v) :: wvec (p e') c))

/-- `Θ~(e) = W B_{m-1} ⋯ B_1 D^{k-2}`, where `W` belongs to the insertion of `max(e)` into
`e^{(m-1)} = delMax e`. -/
def ThetaTilde (k : Nat) (e : List Nat) : List Step :=
  W k (delMax e) (maxSucc e - 1) (cs (maxSucc e - 1) 0 e) ++ lower k (delMax e)

theorem ThetaTilde_ins {k v : Nat} {c e' : List Nat} (h : Insertion k e' v c) :
    ThetaTilde k (ins v c e') = W k e' v c ++ lower k e' := by
  rw [ThetaTilde, delMax_ins h, maxSucc_ins h, Nat.add_sub_cancel, cs_ins h]

/-- The vector `u` of the word `D W`. -/
def tvec (k q b v : Nat) (c : List Nat) : List Nat :=
  List.replicate (k - 1 - c.length) 0 ++ (v + 1 - q) :: (c.headD 0 - v) :: wvec b c

theorem cons_W (k : Nat) (e' : List Nat) (v : Nat) (c : List Nat) :
    D :: W k e' v c = runs (tvec k (maxSucc e') (p e') v c) := by
  rw [tvec, runs_zeros_cons, W, List.replicate_succ, a]; rfl

theorem tvec_length (k q b v : Nat) (c : List Nat) (hc : c.length < k) :
    (tvec k q b v c).length = k + 1 := by
  simp [tvec, wvec_length]; omega

theorem path_cons_D {g : Nat} (k h : Nat) (P : List Step) : Leads k g (h + 1) (D :: P) ↔ Leads k g h P := by
  simp [Leads]

/-- Walking through the top vector. -/
theorem top_walk {g : Nat} (k l a : Nat) (y : List Nat) (P : List Step) (hk : 3 ≤ k) (hl : 1 ≤ l)
    (hlk : l < k) (ha : 1 ≤ a) (hy : y.length = l + 1) :
    Leads k g (k - 1) (runs (List.replicate (k - 1 - l) 0 ++ a :: y) ++ P) ↔
      Leads k g (k * (a + y.sum) - 2) P := by
  have : k ≤ k * a := Nat.le_mul_of_pos_right k ha
  rw [runs_append, List.append_assoc, path_walk k _ _ _ (by simp), path_runs_cons,
    path_walk k y _ _ (by simp; omega)]
  have e1 : k * (a + y.sum) = k * a + k * y.sum := Nat.mul_add ..
  have e : k - 1 - (List.replicate (k - 1 - l) 0).length + k * (List.replicate (k - 1 - l) 0).sum
      - 1 + k * a - y.length + k * y.sum = k * (a + y.sum) - 2 := by simp; omega
  rw [e]
  exact ⟨fun h => h.2, fun h => ⟨by simp; omega, h⟩⟩

/-- `W` has `k` letters `D` and leads from height `k-2` to `k-2+kρ(e')`. -/
theorem W_leads {k v : Nat} {c e' : List Nat} (hk : 3 ≤ k) (he' : Avoider k e')
    (hI : Insertion k e' v c) (hA : Admissible e' v c) :
    (W k e' v c).count D = k ∧ Leads k (k - 2 + k * rho e') (k - 2) (W k e' v c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (adm_iff hk).1 ⟨hI, hA⟩
  have hq := maxSucc_le_p hk he'
  constructor
  · have := congrArg (List.count D) (cons_W k e' v c)
    rw [count_D_runs, tvec_length _ _ _ _ _ h3, List.count_cons_self] at this; omega
  · rw [← path_cons_D, cons_W, tvec, show k - 2 + 1 = k - 1 by omega, ← List.append_nil (runs _),
      top_walk k _ _ _ _ hk hI.pos h3 (by omega) (by simp [wvec_length]), Leads, ht hk]
    cases c with
    | nil => exact absurd rfl h2
    | cons x r =>
      have g := wvec_sum (p e') x r h4 h6
      have g1 := h5 x (by simp)
      have g2 := h6 x (by simp)
      rw [show v + 1 - maxSucc e' + (((x :: r).headD 0 - v) :: wvec (p e') (x :: r)).sum
          = rho e' + 1 by simp only [List.sum_cons, g, rho, List.headD_cons]; omega]

theorem ThetaTilde_mem {m k : Nat} (hk : 3 ≤ k) (hm : 1 ≤ m) {e : List Nat} (h : A m k e) :
    T m k (ThetaTilde k e) := by
  obtain ⟨he, hd⟩ := h
  have hne : e ≠ [] := by rintro rfl; simp [dist] at hd; omega
  obtain ⟨v, c, hI, hA, h'⟩ := avoider_build hk he hne
  have he' := avoider_delMax he hne
  generalize delMax e = e' at *
  subst h'
  obtain ⟨w1, w2⟩ := W_leads hk he' hI hA
  obtain ⟨x, x1, x2⟩ := lower_runs hk e' he'
  rw [ThetaTilde_ins hI]
  refine T_of_count hk (leads_append w2 (lower_leads hk e' he')) ?_
  rw [List.count_append, w1, x2, count_D_runs, x1, ← hd, dist_ins hI, Nat.mul_succ]; omega

theorem ThetaTilde_inj {m k : Nat} (hk : 3 ≤ k) (hm : 1 ≤ m) {e f : List Nat} (h : A m k e)
    (h' : A m k f) (heq : ThetaTilde k e = ThetaTilde k f) : e = f := by
  obtain ⟨he, hd⟩ := h
  obtain ⟨hf, hd'⟩ := h'
  have hne : e ≠ [] := by rintro rfl; simp [dist] at hd; omega
  have hne' : f ≠ [] := by rintro rfl; simp [dist] at hd'; omega
  obtain ⟨v, c, hI, hA, h1⟩ := avoider_build hk he hne
  obtain ⟨v', c', hI', hA', h2⟩ := avoider_build hk hf hne'
  have he' := avoider_delMax he hne
  have hf' := avoider_delMax hf hne'
  generalize delMax e = e' at *
  generalize delMax f = f' at *
  subst h1 h2
  rw [dist_ins hI] at hd
  rw [dist_ins hI'] at hd'
  obtain ⟨x, x1, x2⟩ := lower_runs hk e' he'
  obtain ⟨y, y1, y2⟩ := lower_runs hk f' hf'
  have a1 := (adm_iff hk).1 ⟨hI, hA⟩
  have a2 := (adm_iff hk).1 ⟨hI', hA'⟩
  have heq := congrArg (List.cons D) heq
  rw [ThetaTilde_ins hI, ThetaTilde_ins hI', ← List.cons_append, ← List.cons_append, cons_W, cons_W,
    x2, y2, ← runs_append, ← runs_append] at heq
  obtain ⟨l1, l2⟩ := List.append_inj (runs_inj _ _ heq)
    (by rw [tvec_length _ _ _ _ _ a1.2.2.1, tvec_length _ _ _ _ _ a2.2.2.1])
  obtain rfl := lower_inj hk e' he' f' hf' (by omega) (by rw [x2, y2, l2])
  have b1 := a1.1
  have b2 := a2.1
  have t := first_nonzero_unique _ _ _ _ _ _ (by omega) (by omega) l1
  have t2 := t.2.2
  simp only [List.cons.injEq] at t2
  have hc := wvec_inj a1.2.2.2.1 a2.2.2.2.1 a1.2.2.2.2.2 a2.2.2.2.2.2 t2.2
  rw [hc, show v = v' by omega]

theorem ThetaTilde_surj {m k : Nat} (hk : 3 ≤ k) (hm : 1 ≤ m) {P : List Step} (hP : T m k P) :
    ∃ e, A m k e ∧ ThetaTilde k e = P := by
  obtain ⟨hp, hU⟩ := hP
  obtain ⟨x, hx⟩ := runs_surj P
  have hD := path_count k P _ hp
  have lx : x.length = k * m + (k - 1) := by
    rw [← count_D_runs, ← hx, List.count_cons_self, hD, hU]; omega
  have sx : x.sum = m := by
    rw [← count_U_runs, ← hx, ← hU]; simp
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hkn : k * (n + 1) = k * n + k := Nat.mul_succ k n
  rw [← path_cons_D, hx, show k - 2 + 1 = k - 1 by omega] at hp
  obtain ⟨r, a, y, ha, e⟩ := first_nonzero x (by omega)
  -- the first `U` comes early enough
  have hr : r < k - 1 := by
    apply Nat.lt_of_not_le
    intro hr
    obtain ⟨j, rfl⟩ : ∃ j, r = k - 1 + j := ⟨r - (k - 1), by omega⟩
    rw [e, ← List.replicate_append_replicate, List.append_assoc, runs_append,
      path_walk k _ _ _ (by simp)] at hp
    have hz : k - 1 - (List.replicate (k - 1) 0).length + k * (List.replicate (k - 1) 0).sum = 0 := by
      simp
    rw [hz] at hp
    cases j with
    | zero => simp [runs, Leads] at hp
    | succ j => simp [List.replicate_succ, runs, Leads] at hp
  have ly : y.length = k * n + (k - 2) + (k - r) := by
    have := congrArg List.length e
    simp at this; omega
  obtain ⟨l, hl⟩ : ∃ l, l = k - 1 - r := ⟨_, rfl⟩
  have hrl : r = k - 1 - l := by omega
  have l1 : (y.take (l + 1)).length = l + 1 := by simp; omega
  have l2 : (y.drop (l + 1)).length = k * n + (k - 2) := by simp; omega
  have e2 : x = (List.replicate (k - 1 - l) 0 ++ a :: y.take (l + 1)) ++ y.drop (l + 1) := by
    rw [e, hrl]; simp
  rw [e2, runs_append, top_walk k l a _ _ hk (by omega) (by omega) ha l1] at hp
  obtain ⟨t, ht'⟩ : ∃ t, a + (y.take (l + 1)).sum = t + 1 := ⟨a + (y.take (l + 1)).sum - 1, by omega⟩
  rw [ht'] at hp
  rw [← ht hk] at hp
  obtain ⟨e', he', hn, hrk, he⟩ := lower_surj hk n t _ l2 hp
  have hb := maxSucc_le_p hk he'
  match hy : y.take (l + 1), l1 with
  | z :: w, l1 =>
    rw [hy] at ht' e2
    simp only [List.sum_cons, rho] at ht' hrk
    simp only [List.length_cons] at l1
    obtain ⟨g1, g2, g3, g4⟩ := unwvec_props (p e') w (by omega)
    have hh : (unwvec (p e') w).headD 0 = p e' - w.sum := by
      cases w with
      | nil => simp at l1; omega
      | cons b w => simp [unwvec]
    have hA : Adm k (maxSucc e') (p e') (maxSucc e' + a - 1) (unwvec (p e') w) := by
      refine ⟨by omega, ?_, by omega, g2, ?_, fun x hx => (g3 x hx).2⟩
      · intro h0; rw [h0] at g4; simp at g4; omega
      · intro x hx
        have := (g3 x hx).1; omega
    obtain ⟨hI, hA'⟩ := (adm_iff hk).2 hA
    refine ⟨_, ⟨(lem_ins hk he' hI).2 hA', by rw [dist_ins hI, hn]⟩, ?_⟩
    have : D :: ThetaTilde k (ins (maxSucc e' + a - 1) (unwvec (p e') w) e') = D :: P := by
      rw [ThetaTilde_ins hI, ← List.cons_append, cons_W, he, ← runs_append, hx, e2, tvec, g1, g4, hh]
      rw [show w.length = l by omega, show maxSucc e' + a - 1 + 1 - maxSucc e' = a by omega,
        show p e' - w.sum - (maxSucc e' + a - 1) = z by omega]
    exact List.cons.inj this |>.2

theorem prefix_unique : ∀ (a b : Nat) (x y : List Step),
    List.replicate a D ++ U :: x = List.replicate b D ++ U :: y → a = b ∧ x = y
  | 0, 0, _, _, h => by simpa using h
  | 0, b + 1, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, x, y, h => by
      have := prefix_unique a b x y (by simpa [List.replicate_succ] using h)
      exact ⟨by omega, this.2⟩

/-- **Theorem 3.3** (`thm:mult`).  `Θ~ : A_{m,k} → T_{m,k}` is a bijection, and `max(e)` occurs exactly
`ℓ` times in `e` if and only if `Θ~(e)` begins with `D^{k-1-ℓ} U`. -/
theorem thm_mult {m k : Nat} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    IsBij (A m k) (T m k) (ThetaTilde k) ∧
    ∀ e, A m k e → (1 ≤ maxMult e ∧ maxMult e ≤ k - 1) ∧
      ∀ l, 1 ≤ l → l ≤ k - 1 →
        (maxMult e = l ↔ ∃ Q, ThetaTilde k e = List.replicate (k - 1 - l) D ++ U :: Q) := by
  refine ⟨⟨fun e h => ThetaTilde_mem hk hm h, fun e f h h' => ThetaTilde_inj hk hm h h',
    fun P hP => ThetaTilde_surj hk hm hP⟩, ?_⟩
  rintro e ⟨he, hd⟩
  have hne : e ≠ [] := by rintro rfl; simp [dist] at hd; omega
  obtain ⟨v, c, hI, hA, h⟩ := avoider_build hk he hne
  generalize delMax e = e' at *
  subst h
  rw [maxMult_ins hI]
  refine ⟨⟨hI.pos, hI.le⟩, ?_⟩
  have form : ∃ Q, ThetaTilde k (ins v c e') = List.replicate (k - 1 - c.length) D ++ U :: Q := by
    have := ((adm_iff hk).1 ⟨hI, hA⟩).1
    obtain ⟨j, hj⟩ : ∃ j, a e' v = j + 1 := ⟨a e' v - 1, by rw [a]; omega⟩
    rw [ThetaTilde_ins hI, W, hj, List.replicate_succ]
    simp only [List.append_assoc, List.cons_append]
    exact ⟨_, rfl⟩
  intro l h1 h2
  constructor
  · rintro rfl; exact form
  · rintro ⟨Q, hQ⟩
    obtain ⟨Q', hQ'⟩ := form
    rw [hQ'] at hQ
    have := (prefix_unique _ _ _ _ hQ).1
    have := hI.pos
    have := hI.le
    omega

/-! ## Example 3.4 (`ex`): `k = 4`, `e = (0,0,1,2,3,2,1,1)` -/

/-- The word is built by the four insertions of the table. -/
example : ins 3 [4] (ins 2 [3, 3] (ins 1 [2, 2, 2] (ins 0 [0, 0] []))) = [0, 0, 1, 2, 3, 2, 1, 1] := by
  decide

/-- The columns `s_i` and `p(e^{(i-1)})`. -/
example : [1, 2, 3, 4].map (fun N => rho (below N [0, 0, 1, 2, 3, 2, 1, 1])) = [1, 1, 2, 1] ∧
    [0, 1, 2, 3].map (fun N => p (below N [0, 0, 1, 2, 3, 2, 1, 1])) = [0, 2, 3, 5] := by
  decide

example : Theta 4 [0, 0, 1, 2, 3, 2, 1, 1] =
    [U] ++ [D, D, U, D, D, U] ++ [D, D, D, D] ++ [D, U, D, D, D] ++ [D, D, D, D] ++ [D, D] := by
  decide

example : ThetaTilde 4 [0, 0, 1, 2, 3, 2, 1, 1] =
    [D, D, U, D, U, D, U] ++ [D, D, D, D] ++ [D, U, D, D, D] ++ [D, D, D, D] ++ [D, D] := by
  decide

/-- The inverse: the blocks `B_1, B_2, B_3, B_4`, cut from the path, are those of the insertions
`(v;c) = (0;0,0), (1;2,2,2), (2;3,3), (3;4)`. -/
example : block 4 [] 0 [0, 0] = [D, D, D, D] ∧
    block 4 [0, 0] 1 [2, 2, 2] = [D, U, D, D, D] ∧
    block 4 [0, 0, 1, 1, 1] 2 [3, 3] = [D, D, D, D] ∧
    block 4 [0, 0, 1, 2, 2, 1, 1] 3 [4] = [D, D, U, D, D, U] := by
  decide

/-! # Section 4. Counting -/

/-- The set `R(n,r)`: paths from height `r-1` to `0`, never below `0`, with `n` steps `U`. -/
def R (k n r : Nat) (P : List Step) : Prop := Leads k 0 (r - 1) P ∧ P.count U = n

/-- The set `F(n,r)`: all words with `n` letters `U` and `kn+r` letters `D`. -/
def F (k n r : Nat) (f : List Step) : Prop := f.count U = n ∧ f.count D = k * n + r

/-- The lowest height of the path `y` started at height `h`, start included. -/
def lowest (k : Nat) : Nat → List Step → Nat
  | h, []     => h
  | h, U :: y => min h (lowest k (h + k) y)
  | h, D :: y => min h (lowest k (h - 1) y)

/-- `Φ(P,i) = (xy, c)`, where `PD = yx` with `|y| = i`, and `c` is `r-1` minus the lowest height of `P`
in its first `i` steps. -/
def Phi (k r : Nat) (Q : List Step × Nat) : List Step × Nat :=
  ((Q.1 ++ [D]).drop Q.2 ++ (Q.1 ++ [D]).take Q.2, (r - 1) - lowest k (r - 1) (Q.1.take Q.2))

/-- The depth of a word: how far it goes below its starting height. -/
def dip (k : Nat) : List Step → Nat
  | []     => 0
  | U :: w => dip k w - k
  | D :: w => dip k w + 1

/-- `Φ` with the depth of `y` instead of the lowest height, see `Phi_eq`. -/
def phi (k : Nat) (Q : List Step × Nat) : List Step × Nat :=
  ((Q.1 ++ [D]).drop Q.2 ++ (Q.1 ++ [D]).take Q.2, dip k ((Q.1 ++ [D]).take Q.2))

/-- `w` starts at height `h` and reaches `0` for the first time at its end. -/
def FP (k : Nat) : Nat → List Step → Prop
  | h,     []     => h = 0
  | 0,     _ :: _ => False
  | h + 1, U :: w => FP k (h + 1 + k) w
  | h + 1, D :: w => FP k h w

theorem fp_iff (k : Nat) : ∀ (P : List Step) (h : Nat), FP k (h + 1) (P ++ [D]) ↔ Leads k 0 h P
  | [], h => by simp [FP, Leads]
  | U :: P, h => by
      simp only [List.cons_append, FP, Leads]
      rw [show h + 1 + k = h + k + 1 by omega]; exact fp_iff k P (h + k)
  | D :: P, 0 => by
      simp only [List.cons_append, FP, Leads]
      cases P <;> simp [FP]
  | D :: P, h + 1 => by
      simp only [List.cons_append, FP, Leads]
      rw [fp_iff k P h]; simp

theorem fp_last (k : Nat) : ∀ (w : List Step) (h : Nat), FP k (h + 1) w → ∃ P, w = P ++ [D]
  | [], h, hw => by simp [FP] at hw
  | U :: w, h, hw => by
      simp only [FP] at hw
      rw [show h + 1 + k = h + k + 1 by omega] at hw
      obtain ⟨P, rfl⟩ := fp_last k w _ hw
      exact ⟨U :: P, rfl⟩
  | D :: w, 0, hw => by
      cases w with
      | nil => exact ⟨[], rfl⟩
      | cons a w => simp [FP] at hw
  | D :: w, h + 1, hw => by
      obtain ⟨P, rfl⟩ := fp_last k w h hw
      exact ⟨D :: P, rfl⟩

theorem fp_count (k : Nat) : ∀ (w : List Step) (h : Nat), FP k h w →
    w.count D = h + k * w.count U
  | [], h, hw => by simp [FP] at hw; simp [hw]
  | U :: w, h + 1, hw => by
      have := fp_count k w _ hw
      simp [Nat.mul_succ] at this ⊢; omega
  | D :: w, h + 1, hw => by
      have := fp_count k w _ hw
      simp at this ⊢; omega

/-- The final height of `y`, started at `r`. -/
theorem fp_append (k : Nat) : ∀ (y x : List Step) (r h : Nat), x ≠ [] →
    h + y.count D = r + k * y.count U →
    (FP k r (y ++ x) ↔ dip k y < r ∧ FP k h x)
  | [], x, r, h, hx, e => by
      obtain rfl : h = r := by simpa using e
      cases x with
      | nil => exact absurd rfl hx
      | cons a x => cases h <;> simp [FP, dip]
  | s :: y, x, 0, h, hx, e => by simp [FP]
  | U :: y, x, r + 1, h, hx, e => by
      have ih := fp_append k y x (r + 1 + k) h hx (by simp [Nat.mul_succ] at e; omega)
      simp only [List.cons_append, FP, dip, ih]
      constructor <;> (rintro ⟨a, b⟩; exact ⟨by omega, b⟩)
  | D :: y, x, r + 1, h, hx, e => by
      have ih := fp_append k y x r h hx (by simp at e; omega)
      simp only [List.cons_append, FP, dip, ih]
      constructor <;> (rintro ⟨a, b⟩; exact ⟨by omega, b⟩)

theorem dip_append (k : Nat) : ∀ (x y : List Step) (h : Nat), FP k h x →
    dip k (x ++ y) = h + dip k y
  | [], y, h, hx => by simp [FP] at hx; simp [hx]
  | U :: x, y, h + 1, hx => by
      have := dip_append k x y _ hx
      simp only [List.cons_append, dip, this]; omega
  | D :: x, y, h + 1, hx => by
      have := dip_append k x y _ hx
      simp only [List.cons_append, dip, this]; omega

/-- A word is cut in a unique way at the first visit to height `-h`. -/
theorem cut_unique (k : Nat) : ∀ (x x' y y' : List Step) (h : Nat), FP k h x → FP k h x' →
    x ++ y = x' ++ y' → x = x' ∧ y = y'
  | [], [], y, y', h, _, _, e => ⟨rfl, by simpa using e⟩
  | [], a :: x', y, y', h, hx, hx', e => by
      simp only [FP] at hx; subst hx; simp [FP] at hx'
  | a :: x, [], y, y', h, hx, hx', e => by
      simp only [FP] at hx'; subst hx'; simp [FP] at hx
  | a :: x, b :: x', y, y', 0, hx, _, _ => by simp [FP] at hx
  | a :: x, b :: x', y, y', h + 1, hx, hx', e => by
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      cases a with
      | U => have := cut_unique k x x' y y' _ hx hx' e; exact ⟨by rw [this.1], this.2⟩
      | D => have := cut_unique k x x' y y' _ hx hx' e; exact ⟨by rw [this.1], this.2⟩

theorem cut_exists (k : Nat) : ∀ (f : List Step) (h : Nat), h ≤ dip k f →
    ∃ x y, f = x ++ y ∧ FP k h x
  | f, 0, _ => ⟨[], f, rfl, rfl⟩
  | [], h + 1, hd => by simp [dip] at hd
  | U :: f, h + 1, hd => by
      obtain ⟨x, y, e, hx⟩ := cut_exists k f (h + 1 + k) (by simp only [dip] at hd; omega)
      exact ⟨U :: x, y, by rw [e]; rfl, hx⟩
  | D :: f, h + 1, hd => by
      obtain ⟨x, y, e, hx⟩ := cut_exists k f h (by simp only [dip] at hd; omega)
      exact ⟨D :: x, y, by rw [e]; rfl, hx⟩

theorem dip_ge (k : Nat) : ∀ f : List Step, f.count D ≤ k * f.count U + dip k f
  | [] => by simp
  | U :: f => by have := dip_ge k f; simp [dip, Nat.mul_succ]; omega
  | D :: f => by have := dip_ge k f; simp [dip]; omega

theorem length_count : ∀ f : List Step, f.length = f.count U + f.count D
  | [] => rfl
  | U :: f => by have := length_count f; simp; omega
  | D :: f => by have := length_count f; simp; omega

/-- The two parts of `P D` cut after `i` steps. -/
theorem phi_parts {k n r i : Nat} (hr : 1 ≤ r) {P : List Step} (hP : R k n r P)
    (hi : i < (k + 1) * n + r) :
    ∃ x y h, P ++ [D] = y ++ x ∧ y.length = i ∧ phi k (P, i) = (x ++ y, dip k y) ∧
      1 ≤ h ∧ FP k h x ∧ dip k y < r := by
  have hw : FP k r (P ++ [D]) := by
    have := (fp_iff k P (r - 1)).2 hP.1
    rwa [show r - 1 + 1 = r by omega] at this
  have hc := fp_count k _ _ hw
  have hl := length_count (P ++ [D])
  have hu : (P ++ [D]).count U = n := by simp [List.count_append, hP.2]
  have hN : (P ++ [D]).length = (k + 1) * n + r := by
    rw [hl, hc, hu, Nat.add_mul]; omega
  have hx : (P ++ [D]).drop i ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [List.length_drop, List.length_nil] at this; omega
  have e := (List.take_append_drop i (P ++ [D])).symm
  -- the height after `y` is positive: `y` is a proper prefix of a first-passage word
  have key : ∀ (y x : List Step) (r : Nat), x ≠ [] → FP k r (y ++ x) →
      ∃ h, 1 ≤ h ∧ h + y.count D = r + k * y.count U := by
    intro y
    induction y with
    | nil =>
      intro x r hx h
      cases x with
      | nil => exact absurd rfl hx
      | cons a x => cases r with
        | zero => simp [FP] at h
        | succ r => exact ⟨r + 1, by omega, by simp⟩
    | cons s y ih =>
      intro x r hx h
      cases r with
      | zero => simp [FP] at h
      | succ r =>
        cases s with
        | U =>
          obtain ⟨t, h1, h2⟩ := ih x _ hx h
          exact ⟨t, h1, by simp [Nat.mul_succ]; omega⟩
        | D =>
          obtain ⟨t, h1, h2⟩ := ih x _ hx h
          exact ⟨t, h1, by simp; omega⟩
  rw [e] at hw
  obtain ⟨h, h1, h2⟩ := key _ _ _ hx hw
  have h3 := (fp_append k _ _ r h hx h2).1 hw
  exact ⟨_, _, h, e, by simp only [List.length_take]; omega, rfl, h1, h3.2, h3.1⟩

/-- **The cut-and-rotate bijection** `R(n,r) × {0,…,N-1} → F(n,r) × {0,…,r-1}`. -/
theorem phi_bijection {k n r : Nat} (hr : 1 ≤ r) :
    (∀ Q : List Step × Nat, (R k n r Q.1 ∧ Q.2 < (k + 1) * n + r) →
      F k n r (phi k Q).1 ∧ (phi k Q).2 < r) ∧
    (∀ Q Q' : List Step × Nat, (R k n r Q.1 ∧ Q.2 < (k + 1) * n + r) →
      (R k n r Q'.1 ∧ Q'.2 < (k + 1) * n + r) → phi k Q = phi k Q' → Q = Q') ∧
    (∀ G : List Step × Nat, (F k n r G.1 ∧ G.2 < r) →
      ∃ Q : List Step × Nat, (R k n r Q.1 ∧ Q.2 < (k + 1) * n + r) ∧ phi k Q = G) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨P, i⟩ ⟨hP, hi⟩
    obtain ⟨x, y, h, e, -, hphi, -, -, hd⟩ := phi_parts hr hP hi
    rw [hphi]
    refine ⟨?_, hd⟩
    have hw := (fp_iff k P (r - 1)).2 hP.1
    rw [show r - 1 + 1 = r by omega] at hw
    have hc := fp_count k _ _ hw
    have hu : (P ++ [D]).count U = n := by simp [List.count_append, hP.2]
    rw [hu] at hc
    rw [e, List.count_append] at hu hc
    exact ⟨by rw [List.count_append]; omega, by rw [List.count_append]; omega⟩
  · rintro ⟨P, i⟩ ⟨P', i'⟩ ⟨hP, hi⟩ ⟨hP', hi'⟩ heq
    obtain ⟨x, y, h, e, hy, hphi, h1, hx, hd⟩ := phi_parts hr hP hi
    obtain ⟨x', y', h', e', hy', hphi', h1', hx', hd'⟩ := phi_parts hr hP' hi'
    rw [hphi, hphi', Prod.mk.injEq] at heq
    have a := dip_append k x y h hx
    have b := dip_append k x' y' h' hx'
    rw [heq.1, b, heq.2] at a
    obtain rfl : h = h' := by omega
    obtain ⟨rfl, rfl⟩ := cut_unique k x x' y y' h hx hx' heq.1
    have : P ++ [D] = P' ++ [D] := by rw [e, e']
    have hii : i = i' := by simp only at hy hy'; omega
    have hPP : P = P' := List.append_cancel_right this
    rw [hii, hPP]
  · rintro ⟨f, c⟩ ⟨⟨hu, hD⟩, hc⟩
    simp only at hu hD hc
    have hdip := dip_ge k f
    rw [hu, hD] at hdip
    obtain ⟨x, y, e, hx⟩ := cut_exists k f (dip k f - c) (by omega)
    have hdy := dip_append k x y _ hx
    rw [← e] at hdy
    have hdy : dip k y = c := by omega
    have hcx := fp_count k _ _ hx
    have hxne : x ≠ [] := by rintro rfl; simp [FP] at hx; omega
    rw [e, List.count_append] at hu hD
    have hw : FP k r (y ++ x) := by
      refine (fp_append k y x r _ hxne ?_).2 ⟨by omega, hx⟩
      have : k * n = k * x.count U + k * y.count U := by rw [← hu, Nat.mul_add]
      omega
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    obtain ⟨P, hPw⟩ := fp_last k _ s hw
    have hPp : Leads k 0 s P := (fp_iff k P s).1 (hPw ▸ hw)
    have hPu : P.count U = n := by
      have := congrArg (List.count U) hPw
      simp only [List.count_append] at this
      simp at this; omega
    have hlen : y.length < (k + 1) * n + (s + 1) := by
      have h1 := length_count y
      have h2 := List.length_pos_iff.2 hxne
      have h3 := length_count x
      have : (k + 1) * n = k * n + n := by rw [Nat.add_mul]; omega
      omega
    refine ⟨(P, y.length), ⟨⟨hPp, hPu⟩, hlen⟩, ?_⟩
    simp [phi, ← hPw, hdy, e]

theorem lowest_eq (k : Nat) : ∀ (y : List Step) (h : Nat), dip k y ≤ h →
    lowest k h y = h - dip k y
  | [], h, _ => by simp [lowest, dip]
  | U :: y, h, hd => by
      simp only [dip] at hd
      rw [lowest, lowest_eq k y (h + k) (by omega), dip]; omega
  | D :: y, h, hd => by
      simp only [dip] at hd
      rw [lowest, lowest_eq k y (h - 1) (by omega), dip]; omega

theorem Phi_eq {k n r : Nat} (hr : 1 ≤ r) (Q : List Step × Nat)
    (hQ : R k n r Q.1 ∧ Q.2 < (k + 1) * n + r) : Phi k r Q = phi k Q := by
  obtain ⟨P, i⟩ := Q
  obtain ⟨hP, hi⟩ := hQ
  obtain ⟨x, y, h, e, hy, hphi, -, -, hd⟩ := phi_parts hr hP hi
  have hl := length_count P
  have hc := path_count k P _ hP.1
  rw [hP.2] at hl hc
  simp only at hi hy hl hc e hd ⊢
  rw [Nat.add_mul] at hi
  have hyt : P.take i = y := by
    have h1 := congrArg (List.take i) e
    rw [List.take_append_of_le_length (by omega), ← hy, List.take_left] at h1
    rw [← hy]; exact h1
  rw [hphi]
  have h2 : (phi k (P, i)).1 = x ++ y := by rw [hphi]
  simp only [phi] at h2
  simp only [Phi, h2, hyt]
  rw [lowest_eq k y (r - 1) (by omega)]
  congr 1; omega

/-- **Theorem 4.1** (`thm:cut`).  With `N = (k+1)n+r`, the map
`Φ : R(n,r) × {0,…,N-1} → F(n,r) × {0,…,r-1}` is a bijection.
The consequence `|R(n,r)| = (r/N) binom(N,n)` is `card_R`. -/
theorem thm_cut {k n r : Nat} (hr : 1 ≤ r) :
    IsBij (fun Q : List Step × Nat => R k n r Q.1 ∧ Q.2 < (k + 1) * n + r)
      (fun G : List Step × Nat => F k n r G.1 ∧ G.2 < r) (Phi k r) := by
  obtain ⟨h1, h2, h3⟩ := phi_bijection (k := k) (n := n) hr
  refine ⟨fun Q hQ => ?_, fun Q Q' hQ hQ' h => ?_, fun G hG => ?_⟩
  · rw [Phi_eq hr Q hQ]; exact h1 Q hQ
  · rw [Phi_eq hr Q hQ, Phi_eq hr Q' hQ'] at h; exact h2 Q Q' hQ hQ' h
  · obtain ⟨Q, hQ, h⟩ := h3 G hG
    exact ⟨Q, hQ, by rw [Phi_eq hr Q hQ, h]⟩

/-- The example after Theorem 4.1: `k = 3`, `n = r = 2`, `P = DUDDUDDDD`, `i = 4`. -/
example : Phi 3 2 ([D, U, D, D, U, D, D, D, D], 4) = ([U, D, D, D, D, D, D, U, D, D], 1) := by
  decide

/-! ## Cardinalities -/

/-- `p` holds for exactly `a` objects. -/
def HasCard {α : Type} (p : α → Prop) (a : Nat) : Prop :=
  ∃ S : List α, S.Nodup ∧ (∀ x, x ∈ S ↔ p x) ∧ S.length = a

theorem HasCard.unique {α : Type} {p : α → Prop} {a b : Nat} (h : HasCard p a) (h' : HasCard p b) :
    a = b := by
  obtain ⟨S, h1, h2, rfl⟩ := h
  obtain ⟨T, h3, h4, rfl⟩ := h'
  exact ((List.perm_ext_iff_of_nodup h1 h3).2 (fun x => by rw [h2, h4])).length_eq

/-- Transport of a cardinality along a bijection. -/
theorem HasCard.transfer {α β : Type} {p : α → Prop} {q : β → Prop} {f : α → β}
    (hf : IsBij p q f) {a : Nat} (h : HasCard q a) : HasCard p a := by
  obtain ⟨hm, hi, hs⟩ := hf
  obtain ⟨T, h1, h2, h3⟩ := h
  have lift : ∀ T : List β, (∀ y ∈ T, q y) → ∃ S : List α, (∀ x ∈ S, p x) ∧ S.map f = T := by
    intro T
    induction T with
    | nil => intro _; exact ⟨[], by simp, rfl⟩
    | cons y T ih =>
      intro h
      obtain ⟨S, s1, s2⟩ := ih (fun z hz => h z (by simp [hz]))
      obtain ⟨x, x1, x2⟩ := hs y (h y (by simp))
      refine ⟨x :: S, ?_, by simp [x2, s2]⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact x1
      · exact s1 z hz
  obtain ⟨S, s1, s2⟩ := lift T (fun y hy => (h2 y).1 hy)
  refine ⟨S, ?_, fun x => ⟨s1 x, fun hx => ?_⟩, by rw [← h3, ← s2, List.length_map]⟩
  · rw [← s2] at h1
    have := List.pairwise_map.1 h1
    exact this.imp (fun hne he => hne (by rw [he]))
  · have : f x ∈ S.map f := by rw [s2]; exact (h2 _).2 (hm x hx)
    obtain ⟨z, hz, e⟩ := List.mem_map.1 this
    rw [← hi z x (s1 z hz) hx e]; exact hz

theorem HasCard.prod {α : Type} {p : α → Prop} {a : Nat} (h : HasCard p a) (N : Nat) :
    HasCard (fun Q : α × Nat => p Q.1 ∧ Q.2 < N) (a * N) := by
  obtain ⟨S, h1, h2, rfl⟩ := h
  refine ⟨S.flatMap (fun x => (List.range N).map (fun j => (x, j))), ?_, ?_, ?_⟩
  · refine List.pairwise_flatMap.2 ⟨?_, ?_⟩
    · intro x _
      refine List.pairwise_map.2 (List.nodup_range.imp ?_)
      intro i j hij he
      exact hij (Prod.mk.inj he).2
    · refine h1.imp ?_
      intro x y hxy u hu v hv he
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hu
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hv
      exact hxy (Prod.mk.inj he).1
  · rintro ⟨x, j⟩
    simp [List.mem_flatMap, h2]
  · clear h1 h2
    induction S with
    | nil => simp
    | cons x S ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega

/-- Binomial coefficients (Pascal's rule). -/
def binom : Nat → Nat → Nat
  | _,     0     => 1
  | 0,     _ + 1 => 0
  | n + 1, j + 1 => binom n j + binom n (j + 1)

theorem binom_zero_of_lt : ∀ n j, n < j → binom n j = 0
  | 0, j + 1, _ => rfl
  | n + 1, j + 1, h => by
      rw [binom, binom_zero_of_lt n j (by omega), binom_zero_of_lt n (j + 1) (by omega)]

/-- All words with `a` letters `U` and `b` letters `D`; there are `binom (a+b) a` of them. -/
theorem card_words : ∀ (s a b : Nat), a + b = s →
    HasCard (fun f : List Step => f.count U = a ∧ f.count D = b) (binom (a + b) a)
  | 0, a, b, h => by
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      refine ⟨[[]], by simp, ?_, rfl⟩
      intro f
      cases f with
      | nil => simp
      | cons s f => cases s <;> simp
  | s + 1, a, b, h => by
      have get : ∀ (c : Prop) (a' b' : Nat), (c → a' + b' = s) →
          ∃ S : List (List Step), S.Nodup ∧ (∀ f, f ∈ S ↔ c ∧ f.count U = a' ∧ f.count D = b') ∧
            (c → S.length = binom s a') ∧ (¬ c → S.length = 0) := by
        intro c a' b' hc
        by_cases h0 : c
        · obtain ⟨S, h1, h2, h3⟩ := card_words s a' b' (hc h0)
          exact ⟨S, h1, by simp [h2, h0], fun _ => by rw [h3, hc h0], fun h => absurd h0 h⟩
        · exact ⟨[], by simp, by simp [h0], fun h => absurd h h0, fun _ => rfl⟩
      obtain ⟨S, s1, s2, s3, s4⟩ := get (1 ≤ a) (a - 1) b (by omega)
      obtain ⟨T, t1, t2, t3, t4⟩ := get (1 ≤ b) a (b - 1) (by omega)
      have inj : ∀ (z : Step) (S : List (List Step)), S.Nodup → (S.map (List.cons z)).Nodup :=
        fun z S hS => List.pairwise_map.2 (hS.imp (fun hne he => hne (List.cons.inj he).2))
      refine ⟨S.map (List.cons U) ++ T.map (List.cons D), ?_, ?_, ?_⟩
      · refine List.nodup_append.2 ⟨inj _ _ s1, inj _ _ t1, ?_⟩
        intro f hf g hg e
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hg
        simp at e
      · intro f
        cases f with
        | nil => simp; omega
        | cons z f =>
          cases z
          · simp [s2]; omega
          · simp [t2]; omega
      · simp only [List.length_append, List.length_map]
        rw [h]
        cases a with
        | zero =>
          rw [s4 (by omega), t3 (by omega)]
          cases s <;> simp [binom]
        | succ a =>
          rw [s3 (by omega), binom]
          by_cases hb : 1 ≤ b
          · rw [t3 hb]; simp
          · rw [t4 hb, binom_zero_of_lt s (a + 1) (by omega)]; simp

/-- `|R(n,r)| = (r/N) binom(N,n)` with `N = (k+1)n + r`, written without division. -/
theorem card_R (k n r : Nat) (hr : 1 ≤ r) :
    ∃ a, HasCard (R k n r) a ∧ a * ((k + 1) * n + r) = r * binom ((k + 1) * n + r) n := by
  classical
  -- `R(n,r)` is finite
  obtain ⟨W, w1, w2, -⟩ := card_words _ n (r - 1 + k * n) rfl
  have hR : HasCard (R k n r) (W.filter (fun P => decide (R k n r P))).length := by
    refine ⟨_, w1.sublist List.filter_sublist, fun P => ?_, rfl⟩
    simp only [List.mem_filter, w2, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨⟨h.2, ?_⟩, h⟩⟩
    rw [path_count k P _ h.1, h.2]
  refine ⟨_, hR, ?_⟩
  have hF := card_words _ n (k * n + r) rfl
  have eN : n + (k * n + r) = (k + 1) * n + r := by rw [Nat.add_mul]; omega
  rw [eN] at hF
  have h2 := HasCard.transfer (thm_cut (k := k) (n := n) hr) (hF.prod r)
  rw [(hR.prod _).unique h2, Nat.mul_comm]

theorem path_downs (k : Nat) : ∀ (a h : Nat) (P : List Step), a ≤ h →
    (Leads k 0 h (List.replicate a D ++ P) ↔ Leads k 0 (h - a) P)
  | 0, h, P, _ => by simp
  | a + 1, h, P, ha => by
      rw [List.replicate_succ, List.cons_append, Leads, path_downs k a (h - 1) P (by omega),
        show h - 1 - a = h - (a + 1) by omega]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- Removing a fixed prefix `Z`, which leads from height `k-2` to `r-1` and has `j` letters `U`:
if `Θ'` is a bijection onto `T_{m,k}` and the elements with `P` are those whose path begins with `Z`,
then they are counted by `R(m-j,r)`. -/
theorem card_prefix {m k r j : Nat} {f : List Nat → List Step} {P : List Nat → Prop}
    (hr : 1 ≤ r) (hj : j ≤ m) (Z : List Step) (hf : IsBij (A m k) (T m k) f)
    (hP : ∀ e, A m k e → (P e ↔ ∃ Q, f e = Z ++ Q))
    (hZ : ∀ Q, Leads k 0 (k - 2) (Z ++ Q) ↔ Leads k 0 (r - 1) Q) (hZU : Z.count U = j) :
    ∃ x, HasCard (fun e => A m k e ∧ P e) x ∧
      x * ((k + 1) * (m - j) + r) = r * binom ((k + 1) * (m - j) + r) (m - j) := by
  obtain ⟨x, h1, h2⟩ := card_R k (m - j) r hr
  refine ⟨x, ?_, h2⟩
  have mem : ∀ Q, R k (m - j) r Q ↔ T m k (Z ++ Q) := by
    intro Q
    rw [R, T, hZ, List.count_append, hZU]
    exact ⟨fun ⟨u, v⟩ => ⟨u, by omega⟩, fun ⟨u, v⟩ => ⟨u, by omega⟩⟩
  obtain ⟨f1, f2, f3⟩ := hf
  refine HasCard.transfer (f := fun e => (f e).drop Z.length) ⟨?_, ?_, ?_⟩ h1
  · rintro e ⟨he, hp⟩
    obtain ⟨Q, hQ⟩ := (hP e he).1 hp
    have := f1 e he
    rw [hQ] at this
    simp only [hQ, List.drop_left]; exact (mem Q).2 this
  · rintro e e' ⟨he, hp⟩ ⟨he', hp'⟩ h
    obtain ⟨Q, hQ⟩ := (hP e he).1 hp
    obtain ⟨Q', hQ'⟩ := (hP e' he').1 hp'
    simp only [hQ, hQ', List.drop_left] at h
    exact f2 e e' he he' (by rw [hQ, hQ', h])
  · intro Q hQ
    obtain ⟨e, he, h⟩ := f3 _ ((mem Q).1 hQ)
    exact ⟨e, ⟨he, (hP e he).2 ⟨Q, h⟩⟩, by simp only [h, List.drop_left]⟩

/-- **Theorem 1.1** (`thm:intro`).  Let `k ≥ 3` and `m ≥ 1`.  "`x = (r/N) binom(N,n)`" is written as
`x * N = r * binom N n`; here `N > 0`, so this determines `x`.
(1) the number of sequences in `A_{m,k}`;
(2) the number of those of rank `t`, for `0 ≤ t ≤ m`;
(3) the number of those in which the maximum occurs exactly `ℓ` times, for `1 ≤ ℓ ≤ k-1`. -/
theorem thm_intro {m k : Nat} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    (∃ x, HasCard (A m k) x ∧
      x * ((k + 1) * m + k - 1) = (k - 1) * binom ((k + 1) * m + k - 1) m) ∧
    (∀ t, t ≤ m → ∃ x, HasCard (fun e => A m k e ∧ rho e = t) x ∧
      x * ((k + 1) * m - t + k - 2) =
        (k * t + k - 2) * binom ((k + 1) * m - t + k - 2) (m - t)) ∧
    (∀ l, 1 ≤ l → l ≤ k - 1 → ∃ x, HasCard (fun e => A m k e ∧ maxMult e = l) x ∧
      x * ((k + 1) * m + l - 1) = (k + l) * binom ((k + 1) * m + l - 1) (m - 1)) := by
  have hT := thm_main (m := m) hk
  have hT' := thm_mult hk hm
  refine ⟨?_, fun t ht => ?_, fun l h1 h2 => ?_⟩
  · obtain ⟨x, h1, h2⟩ := card_R k m (k - 1) (by omega)
    rw [show (k + 1) * m + k - 1 = (k + 1) * m + (k - 1) by omega]
    exact ⟨x, HasCard.transfer (q := R k m (k - 1)) hT.1 h1, h2⟩
  · have eN : (k + 1) * (m - t) + (k * t + k - 2) = (k + 1) * m - t + k - 2 := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [Nat.add_sub_cancel_left, Nat.mul_add, Nat.add_mul k 1 t]; omega
    have := card_prefix (m := m) (k := k) (r := k * t + k - 2) (j := t) (P := fun e => rho e = t)
      (by omega) ht (List.replicate t U ++ [D]) hT.1 ?_ ?_ (by simp [List.count_append])
    · rwa [eN] at this
    · intro e he
      obtain ⟨Q, hQ⟩ := (hT.2 e he).1
      constructor
      · intro h; exact ⟨Q, by rw [hQ, h]; simp⟩
      · rintro ⟨Q', hQ'⟩
        rw [hQ] at hQ'
        obtain ⟨y, hy⟩ := runs_surj Q
        obtain ⟨y', hy'⟩ := runs_surj Q'
        rw [List.append_assoc, List.singleton_append, hy, hy'] at hQ'
        exact (ups_runs_inj _ _ _ _ hQ').1
    · intro Q
      rw [List.append_assoc, path_ups, List.singleton_append, Leads,
        show k - 2 + k * t - 1 = k * t + k - 2 - 1 by omega]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · have eN : (k + 1) * (m - 1) + (k + l) = (k + 1) * m + l - 1 := by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [Nat.mul_succ]; simp only [Nat.add_sub_cancel]; omega
    have := card_prefix (m := m) (k := k) (r := k + l) (j := 1) (P := fun e => maxMult e = l)
      (by omega) hm (List.replicate (k - 1 - l) D ++ [U]) hT'.1 ?_ ?_
      (by simp [List.count_append, List.count_replicate])
    · rwa [eN] at this
    · intro e he
      rw [(hT'.2 e he).2 l h1 h2]
      simp
    · intro Q
      rw [List.append_assoc, path_downs k _ _ _ (by omega), List.singleton_append, Leads,
        show k - 2 - (k - 1 - l) + k = k + l - 1 by omega]

/-- The numbers in (1) for `k = 3` and `k = 4` listed after Theorem 1.1. -/
example : [1, 2, 3, 4, 5].map (fun m => 2 * binom (4 * m + 2) m / (4 * m + 2)) =
      [2, 9, 52, 340, 2394] ∧
    [1, 2, 3, 4, 5].map (fun m => 3 * binom (5 * m + 3) m / (5 * m + 3)) =
      [3, 18, 136, 1155, 10530] := by
  decide

/-! # Remarks in Section 1

The statements made in the text of the introduction, outside the numbered theorems. -/

/-- "Each value occurs at most `k-1` times, and if a value occurs at least three times, no larger entry
follows its second occurrence."  Together with `102`-avoidance this characterizes avoiders. -/
theorem avoider_iff {k : Nat} (hk : 1 ≤ k) (e : List Nat) :
    Avoider k e ↔ IsInvSeq e ∧ (∀ a b c, a < b → b < c → ¬ List.Sublist [b, a, c] e) ∧
      (∀ u, e.count u ≤ k - 1) ∧
      ∀ u, 3 ≤ e.count u → ∀ X v Y, e = X ++ v :: Y → u < v → X.count u ≤ 1 := by
  constructor
  · intro h
    refine ⟨h.inv, h.no102, fun u => ?_, fun u h3 X v Y he huv => ?_⟩
    · apply Nat.le_of_not_lt
      intro hc
      exact h.no0k u (List.replicate_sublist_iff.2 (by omega))
    · apply Nat.le_of_not_lt
      intro h2
      have hvu : v ≠ u := by omega
      rw [he, List.count_append, List.count_cons_of_ne hvu] at h3
      by_cases hX : 3 ≤ X.count u
      · apply h.no0001 u v huv
        rw [he]
        exact List.Sublist.append (l₁ := [u, u, u]) (List.replicate_sublist_iff.2 hX)
          (List.Sublist.cons_cons v (List.nil_sublist Y))
      · apply h.no0010 u v huv
        rw [he]
        exact List.Sublist.append (l₁ := [u, u]) (List.replicate_sublist_iff.2 h2)
          (List.Sublist.cons_cons v (List.singleton_sublist.2 (List.count_pos_iff.1 (by omega))))
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun u v huv hs => ?_, fun u v huv hs => ?_, fun u hs => ?_⟩
    · obtain ⟨X, Y, he, hX⟩ := sub_last (l := [u, u, u]) hs
      have hX : 3 ≤ X.count u := List.replicate_sublist_iff.1 hX
      have := h4 u (by rw [he, List.count_append]; omega) X v Y he huv
      omega
    · obtain ⟨r1, r2, he, s1, s2⟩ := List.append_sublist_iff.1
        (show List.Sublist ([u, u, v] ++ [u]) e from hs)
      obtain ⟨X, Y, he', hX⟩ := sub_last (l := [u, u]) s1
      have hX : 2 ≤ X.count u := List.replicate_sublist_iff.1 hX
      have hr : 1 ≤ r2.count u := List.count_pos_iff.2 (List.singleton_sublist.1 s2)
      have := h4 u (by rw [he, he', List.count_append, List.count_append]; omega) X v (Y ++ r2)
        (by rw [he, he']; simp) huv
      omega
    · have := List.replicate_sublist_iff.1 hs
      have := h3 u
      omega

/-- For `k = 3` the avoiders are the inversion sequences avoiding `102` and `000`. -/
theorem avoider_three (e : List Nat) :
    Avoider 3 e ↔ IsInvSeq e ∧ (∀ a b c, a < b → b < c → ¬ List.Sublist [b, a, c] e) ∧
      ∀ u, ¬ List.Sublist [u, u, u] e := by
  constructor
  · exact fun h => ⟨h.inv, h.no102, h.no0k⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun u v _ hs => h3 u (List.Sublist.trans ?_ hs),
      fun u v _ hs => h3 u (List.Sublist.trans ?_ hs), h3⟩
    · exact List.Sublist.cons_cons u (List.Sublist.cons_cons u (List.Sublist.cons_cons u
        (List.nil_sublist _)))
    · exact List.Sublist.cons_cons u (List.Sublist.cons_cons u (List.Sublist.cons v
        (List.Sublist.refl _)))

/-- The position (from 1) of the first descent, or the length if there is none. -/
def firstDescent : List Nat → Nat
  | []          => 0
  | [_]         => 1
  | x :: y :: r => if y < x then 1 else firstDescent (y :: r) + 1

theorem firstDescent_append (M : Nat) (Y : List Nat) : ∀ X : List Nat, X.Pairwise (· ≤ ·) →
    (∀ x ∈ X, x ≤ M) → firstDescent (X ++ M :: Y) = X.length + firstDescent (M :: Y)
  | [], _, _ => by simp
  | [x], _, h => by
      have := h x (by simp)
      simp only [List.cons_append, List.nil_append, firstDescent, ite_eq_right (Nat.not_lt.2 this),
        List.length_cons, List.length_nil]
      omega
  | x :: z :: X, hs, h => by
      have h1 := (List.pairwise_cons.1 hs).1 z (by simp)
      have ih := firstDescent_append M Y (z :: X) (List.pairwise_cons.1 hs).2
        (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.cons_append] at ih ⊢
      rw [firstDescent, ite_eq_right (Nat.not_lt.2 h1), ih]
      simp only [List.length_cons]; omega

/-- "If `max(e)` occurs at most twice, then `p(e)` is the position of the first descent of `e` (or the
length of `e` if there is none)." -/
theorem p_eq_firstDescent {k : Nat} {e : List Nat} (he : Avoider k e) (h : maxMult e ≤ 2) :
    p e = firstDescent e := by
  by_cases hne : e = []
  · subst hne; rfl
  obtain ⟨hM, hm⟩ := max_mem e hne
  rw [maxMult] at h
  generalize maxSucc e - 1 = M at *
  obtain ⟨X, Y, h1, h2, h3⟩ := split_first M e 0 hM hm
  have hY : ∀ y ∈ Y, y ≤ M := fun y hy => hm y (by simp [h1, hy])
  have hX : X.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_forall_sublist]
    intro b a hs
    apply Nat.le_of_not_lt
    intro hab
    apply he.no102 a b M hab (h2 b (hs.subset (by simp)))
    rw [h1]
    exact List.Sublist.append hs (List.Sublist.cons_cons M (List.nil_sublist Y))
  have hfd : firstDescent e = X.length + firstDescent (M :: Y) := by
    rw [h1]; exact firstDescent_append M Y X hX (fun x hx => Nat.le_of_lt (h2 x hx))
  rw [p_eq hM hm, boundOf, hfd]
  -- without a second `M` right after the first one, `τ = 0`
  have noTwin : (∀ Z, Y ≠ M :: Z) → pc (cs M 0 e) = X.length + 1 := by
    intro hZ
    have : twin (cs M 0 e) = false := by
      cases ht : twin (cs M 0 e) with
      | false => rfl
      | true =>
        rw [h1] at ht
        obtain ⟨Z, hZ', -⟩ := twin_cs hY h2 ht
        exact absurd hZ' (hZ Z)
    rw [pc, this, h3]; simp
  match Y, hY, h1, h3, noTwin with
  | [], _, _, _, nt => rw [nt (by simp)]; rfl
  | y :: Z, hY, h1, h3, nt =>
    have hy := hY y (by simp)
    by_cases hyM : y < M
    · rw [nt (by intro Z' h; simp at h; omega), firstDescent, ite_eq_left hyM]
    · obtain rfl : y = M := by omega
      have hZ0 : Z.count y = 0 := by
        rw [h1] at h; simp [List.count_append] at h; omega
      have hZ : ∀ z ∈ Z, z < y := by
        intro z hz
        have := hY z (by simp [hz])
        have : z ≠ y := by rintro rfl; exact (List.count_eq_zero.1 hZ0) hz
        omega
      have hc : cs y (0 + X.length) Z = [] :=
        List.eq_nil_of_length_eq_zero (by rw [cs_length, hZ0])
      have hd : firstDescent (y :: y :: Z) = 2 := by
        rw [firstDescent, ite_eq_right (Nat.lt_irrefl y)]
        cases Z with
        | nil => rfl
        | cons z Z => rw [firstDescent, ite_eq_left (hZ z (by simp))]
      rw [h3, hd, cs, ite_eq_right (Nat.lt_irrefl y), ite_eq_left rfl, hc]
      simp [pc, twin]

theorem binom_succ_mul : ∀ n j, binom n (j + 1) * (j + 1) + binom n j * j = binom n j * n
  | 0, 0 => rfl
  | 0, j + 1 => by simp [binom]
  | n + 1, 0 => by
      have := binom_succ_mul n 0
      simp [binom] at this ⊢; omega
  | n + 1, j + 1 => by
      have h1 := binom_succ_mul n j
      have h2 := binom_succ_mul n (j + 1)
      simp only [binom, Nat.add_mul, Nat.mul_add, Nat.mul_one] at h1 h2 ⊢
      omega

/-- "For `ℓ = 1`, (3) is the `k`-Fuss–Catalan number `binom((k+1)m, m) / (km+1)`." -/
theorem card_fuss_catalan {m k : Nat} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    ∃ x, HasCard (fun e => A m k e ∧ maxMult e = 1) x ∧
      x * (k * m + 1) = binom ((k + 1) * m) m := by
  obtain ⟨x, h1, h2⟩ := (thm_intro hk hm).2.2 1 (Nat.le_refl 1) (by omega)
  refine ⟨x, h1, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2
  have h3 : x * (n + 1) = binom ((k + 1) * (n + 1)) n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 1 by omega)
    rw [← h2, Nat.mul_left_comm]
  have h4 := binom_succ_mul ((k + 1) * (n + 1)) n
  have h5 : (k + 1) * (n + 1) = (k * (n + 1) + 1) + n := by rw [Nat.add_mul]; omega
  have h6 : binom ((k + 1) * (n + 1)) n * ((k + 1) * (n + 1)) =
      binom ((k + 1) * (n + 1)) n * (k * (n + 1) + 1) + binom ((k + 1) * (n + 1)) n * n := by
    rw [← Nat.mul_add, ← h5]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < n + 1 by omega)
  rw [Nat.mul_right_comm, h3]
  omega

end Shin26

#print axioms Shin26.lem_ins
#print axioms Shin26.lem_block
#print axioms Shin26.thm_main
#print axioms Shin26.thm_mult
#print axioms Shin26.thm_cut
#print axioms Shin26.card_R
#print axioms Shin26.thm_intro
#print axioms Shin26.avoider_iff
#print axioms Shin26.avoider_three
#print axioms Shin26.p_eq_firstDescent
#print axioms Shin26.card_fuss_catalan
