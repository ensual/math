# A non-recursive bijection for $(102,0001,0010,0^k)$-avoiding inversion sequences

Code accompanying the paper

> Heesung Shin, *A non-recursive bijection for $(102,0001,0010,0^k)$-avoiding inversion sequences*, 2026. [arXiv:2612.48356](https://arxiv.org/abs/2612.48356)

For $k\ge 3$, the paper gives bijections between the inversion sequences that avoid $102$, $0001$, $0010$, $0^k$ and have $m$ distinct values, and the lattice paths from height $k-2$ to height $0$ with $m$ steps $U=(1,k)$ and $km+k-2$ steps $D=(1,-1)$ that never go below height $0$.

This class of inversion sequences was found by Xun-Tuan Su, who also proved, not bijectively, the formula for the total number of these sequences with $m$ distinct values (part (1) of Theorem 1.1) in the manuscript *On $(102,0^{k-1},0001,0010)$-avoiding inversion sequences* (2026, unpublished; the parameter $k$ there is $k+1$ here). The paper gives a bijective proof of this formula and refines it.

## Contents

| File | Content |
|---|---|
| <a href="lean/Shin26.lean" download><code>lean/Shin26.lean</code></a> | Lean 4 formalization of all lemmas and theorems of the paper, and of the remarks in its introduction |
| <a href="lean/lean-toolchain" download><code>lean/lean-toolchain</code></a> | the Lean version used (4.37.1) |
| <a href="python/bijections.py" download><code>python/bijections.py</code></a> | the maps $\Theta$, $\widetilde\Theta$, $\Phi$ and their inverses |
| <a href="python/list_correspondence.py" download><code>python/list_correspondence.py</code></a> | lists $e$, $\Theta(e)$ and $\widetilde\Theta(e)$, one sequence per line |
| <a href="python/correspondence.txt" download><code>python/correspondence.txt</code></a> | its output for small $k$ and $m$ (644 sequences) |

The commands below are run from this folder.

## Lean

The formalization uses only the Lean core library, not Mathlib. With Lean installed through [elan](https://github.com/leanprover/elan):

```
cd lean
lean Shin26.lean
```

There are no errors, and the output lists the axioms used by the main statements: only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`.

| Paper | Lean |
|---|---|
| Theorem 1.1 (three counting formulas) | `thm_intro` |
| Lemma 2.1 (inserting a new maximum) | `lem_ins` |
| Lemma 3.1 (insertions and blocks) | `lem_block` |
| Theorem 3.2 (the bijection $\Theta$) | `Theta`, `thm_main` |
| Theorem 3.3 (the bijection $\widetilde\Theta$) | `ThetaTilde`, `thm_mult` |
| Theorem 4.1 (the bijection $\Phi$) | `Phi`, `thm_cut`, `card_R` |
| Introduction: description of the class by multiplicities | `avoider_iff` |
| Introduction: the case $k=3$, avoiding $102$ and $000$ | `avoider_three` |
| Introduction: $p(e)$ as the position of the first descent | `p_eq_firstDescent` |
| Introduction: the $k$-Fuss–Catalan case $\ell=1$ | `card_fuss_catalan` |

A complete table, including the definitions, is at the beginning of the file.

## Python

Only the standard library is needed (tested with Python 3.10). Example 3.4 of the paper:

```
$ python3 python/bijections.py --k 4 --e 0,0,1,2,3,2,1,1
Theta(e)     = U|DDUDDU|DDDD|DUDDD|DDDD|DD
Theta~(e)    = DDUDUDU|DDDD|DUDDD|DDDD|DD

$ python3 python/bijections.py --k 4 --path "U|DDUDDU|DDDD|DUDDD|DDDD|DD"
Theta^-1(P)  = 0,0,1,2,3,2,1,1
Theta~^-1(P) = 0,0,1,3,2,3,3,2,1,1
```

The bars separate the blocks; they are ignored in the input. The functions can also be imported, and each main function has a short example in its description; `python3 -m doctest python/bijections.py` runs them all.

The file `python/correspondence.txt` lists the correspondence for $k=3$, $m\le4$; $k=4$, $m\le3$; and $k=5,6$, $m\le2$. For example, for $k=3$ and $m=2$:

```
# e        rho  l  Theta(e)      Theta~(e)
  0,0,1    1    1  U|DUDD|DDD|D  DUDUD|DDD|D
  0,0,1,1  2    2  UU|DDD|DDD|D  UDUDD|DDD|D
  0,0,2    0    1  DUUDD|DDD|D   DUUDD|DDD|D
```

Here `rho` is the rank of $e$ and `l` is the number of copies of $\max(e)$. The program also checks that both maps are bijections onto the full set of paths, and that the inverse maps give back $e$. To reproduce the file, or to list another case:

```
python3 python/list_correspondence.py > python/correspondence.txt
python3 python/list_correspondence.py --k 3 --m 5
```

## Use of AI tools

An AI assistant (Claude, Anthropic) was used in developing this code and the formalization.

## License

Copyright 2026 Heesung Shin. Licensed under the Apache License, Version 2.0; see [`LICENSE`](../LICENSE).
