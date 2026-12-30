#!/usr/bin/env python3
# Copyright 2026 Heesung Shin
# SPDX-License-Identifier: Apache-2.0
"""
The bijections Theta, Theta~ and Phi of the paper, and their inverses.

  python3 bijections.py --k 4 --e 0,0,1,2,3,2,1,1            Theta(e) and Theta~(e)
  python3 bijections.py --k 4 --path UDDUDDUDDDDDUDDDDDDDDD  the inverse images
  python3 -m doctest bijections.py                           run the examples below

Sequences are tuples of integers.  Paths are strings of letters U = (1,k) and
D = (1,-1).  Names and equation numbers are those of the paper; e1 stands for
the word e' into which a new maximum v is inserted, and c for (c_1, ..., c_l).
"""
import argparse
from itertools import combinations


# ----------------------------------------------------------------------------
# Section 1.  Avoiders, p and rho
# ----------------------------------------------------------------------------

def pattern(t):
    """The word on 0, 1, ... with the same relative order as t.

    >>> pattern((5, 2, 7))
    (1, 0, 2)
    """
    values = sorted(set(t))
    return tuple(values.index(x) for x in t)


def is_avoider(e, k):
    """Is e an inversion sequence that avoids 102, 0001, 0010 and 0^k?"""
    return (all(0 <= x <= i for i, x in enumerate(e))
            and all(e.count(x) < k for x in e)
            and all(pattern(t) != (1, 0, 2) for t in combinations(e, 3))
            and all(pattern(t) not in ((0, 0, 0, 1), (0, 0, 1, 0))
                    for t in combinations(e, 4)))


def maximum(e):
    """max(e), and -1 for the empty word."""
    return max(e, default=-1)


def p(e):
    """Equation (1.1): p(e) = f + tau, and 0 for the empty word.

    >>> p((0, 0, 1, 2, 2, 1, 1))
    5
    """
    if not e:
        return 0
    M = max(e)
    f = e.index(M) + 1                              # position of the first maximum
    tau = 1 if e.count(M) == 2 and e[f:f + 1] == (M,) else 0
    return f + tau


def rho(e):
    """Equation (1.1): the rank rho(e) = p(e) - max(e) - 1."""
    return p(e) - maximum(e) - 1


# ----------------------------------------------------------------------------
# Section 2.  Inserting a new maximum
# ----------------------------------------------------------------------------

def insert(e1, v, c):
    """Insert a copy of v after the first c_j entries of e1, for each j.

    >>> insert((0, 0, 1, 1, 1), 2, [3, 3])
    (0, 0, 1, 2, 2, 1, 1)
    """
    e, start = [], 0
    for x in c:
        e += [*e1[start:x], v]
        start = x
    return (*e, *e1[start:])


def remove_maximum(e):
    """The triple (e1, v, c) with v = max(e) and insert(e1, v, c) = e.

    >>> remove_maximum((0, 0, 1, 2, 2, 1, 1))
    ((0, 0, 1, 1, 1), 2, [3, 3])
    """
    v, e1, c = max(e), [], []
    for x in e:
        if x == v:
            c.append(len(e1))
        else:
            e1.append(x)
    return tuple(e1), v, c


# ----------------------------------------------------------------------------
# Section 3.  Blocks
# ----------------------------------------------------------------------------

def a_and_w(e1, v, c):
    """Equation (3.1): a and [w_1, ..., w_l]."""
    a = v - maximum(e1)
    w = [c[j + 1] - c[j] for j in range(len(c) - 1)] + [p(e1) - c[-1]]
    return a, w


def v_and_c(e1, a, w):
    """Solve (3.1) for v and [c_1, ..., c_l]."""
    v = maximum(e1) + a
    c = [p(e1) - sum(w[j:]) for j in range(len(w))]
    return v, c


def word(u):
    """The word D U^{u_1} D U^{u_2} ...

    >>> word([0, 1, 0, 1])
    'DDUDDU'
    """
    return "".join("D" + "U" * x for x in u)


def block(e1, v, c, k):
    """Equation (3.2): the block B of the insertion of v into e1.

    >>> block((0, 0, 1, 2, 2, 1, 1), 3, [4], 4)
    'DDUDDU'
    """
    a, w = a_and_w(e1, v, c)
    l = len(w)
    if l == 1:
        u = [0] * (k - 3) + [a, 0, w[0]]
    elif l == 2 and w[0] == 0:                      # v is a twin
        u = [0] * (k - 2) + [a - 1, w[1]]
    else:
        u = [0] * (k - 1 - l) + [a, *w]
    return word(u)


def insertion_of_block(e1, u):
    """Lemma 3.1: v and c of the insertion into e1 whose block is word(u).

    >>> insertion_of_block((0, 0, 1, 2, 2, 1, 1), [0, 1, 0, 1])
    (3, [4])
    """
    k = len(u)
    r = next((i for i in range(k - 2) if u[i]), None)   # first nonzero entry
    if r is None:                                   # v is a twin
        a, w = u[k - 2] + 1, [0, u[k - 1]]
    elif r == k - 3 and u[k - 2] == 0:              # l = 1
        a, w = u[r], [u[k - 1]]
    else:
        a, w = u[r], u[r + 1:]
    return v_and_c(e1, a, w)


# ----------------------------------------------------------------------------
# Section 3.  The bijections Theta and Theta~
# ----------------------------------------------------------------------------

def blocks(e, k):
    """The list [B_m, ..., B_1]."""
    out = []
    while e:
        e1, v, c = remove_maximum(e)
        out.append(block(e1, v, c, k))
        e = e1
    return out


def Theta_factors(e, k):
    """The factors [U^{rho(e)}, B_m, ..., B_1, D^{k-2}] of Theta(e)."""
    return ["U" * rho(e), *blocks(e, k), "D" * (k - 2)]


def Theta(e, k):
    """Theorem 3.2.

    >>> Theta((0, 0, 1, 2, 3, 2, 1, 1), 4)
    'UDDUDDUDDDDDUDDDDDDDDD'
    """
    return "".join(Theta_factors(e, k))


def ThetaTilde_factors(e, k):
    """The factors [W, B_{m-1}, ..., B_1, D^{k-2}] of Theta~(e), for nonempty e."""
    e1, v, c = remove_maximum(e)
    a, w = a_and_w(e1, v, c)
    W = "D" * (k - 1 - len(c)) + "U" * a + word([c[0] - v, *w])
    return [W, *blocks(e1, k), "D" * (k - 2)]


def ThetaTilde(e, k):
    """Theorem 3.3.

    >>> ThetaTilde((0, 0, 1, 2, 3, 2, 1, 1), 4)
    'DDUDUDUDDDDDUDDDDDDDDD'
    """
    return "".join(ThetaTilde_factors(e, k))


def in_T(P, m, k):
    """Does the path P belong to T_{m,k}?"""
    h = k - 2
    for s in P:
        h += k if s == "U" else -1
        if h < 0:
            return False
    return h == 0 and P.count("U") == m


def from_blocks(u, k):
    """The avoider with the blocks B_n ... B_1 = word(u), where len(u) = kn."""
    e = ()
    for i in range(len(u) - k, -1, -k):             # B_1 first
        v, c = insertion_of_block(e, u[i:i + k])
        e = insert(e, v, c)
    return e


def Theta_inverse(P, k):
    """The avoider e with Theta(e) = P.

    >>> Theta_inverse('UDDUDDUDDDDDUDDDDDDDDD', 4)
    (0, 0, 1, 2, 3, 2, 1, 1)
    """
    _, *u = map(len, P.split("D"))                  # P = U^t word(u)
    return from_blocks(u[:k * P.count("U")], k)


def ThetaTilde_inverse(P, k):
    """The avoider e with Theta~(e) = P, for P in T_{m,k} with m >= 1.

    >>> ThetaTilde_inverse('DDUDUDUDDDDDUDDDDDDDDD', 4)
    (0, 0, 1, 2, 3, 2, 1, 1)
    """
    u = [len(run) for run in P.split("D")]          # DP = word(u)
    top, rest = u[:k + 1], u[k + 1:]                # DW = word(top)
    e1 = from_blocks(rest[:k * (P.count("U") - 1)], k)
    r = next(i for i, x in enumerate(top) if x)     # r = k-1-l
    a, w = top[r], top[r + 2:]                      # top[r + 1] = c_1 - v
    v, c = v_and_c(e1, a, w)
    return insert(e1, v, c)


# ----------------------------------------------------------------------------
# Section 4.  The bijection Phi
# ----------------------------------------------------------------------------

def depth(y, k):
    """How far the word y goes below its starting height."""
    h = lowest = 0
    for s in y:
        h += k if s == "U" else -1
        lowest = min(lowest, h)
    return -lowest


def Phi(P, i, k):
    """Theorem 4.1: Phi(P, i) = (xy, c), where PD = yx, |y| = i and c = depth(y).

    >>> Phi('DUDDUDDDD', 4, 3)
    ('UDDDDDDUDD', 1)
    """
    y, x = (P + "D")[:i], (P + "D")[i:]
    return x + y, depth(y, k)


def Phi_inverse(f, c, k):
    """The pair (P, i) with Phi(P, i) = (f, c).

    >>> Phi_inverse('UDDDDDDUDD', 1, 3)
    ('DUDDUDDDD', 4)
    """
    h, target = 0, c - depth(f, k)                  # x ends at the first visit to target
    for j, s in enumerate(f, 1):
        h += k if s == "U" else -1
        if h == target:
            x, y = f[:j], f[j:]
            return (y + x)[:-1], len(y)
    raise ValueError("(f, c) is not in the image of Phi")


# ----------------------------------------------------------------------------
# Command line
# ----------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description="The bijections Theta and Theta~ of the paper.")
    ap.add_argument("--k", type=int, required=True)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--e", help="avoiding inversion sequence, e.g. 0,0,1")
    group.add_argument("--path", help="path in T_{m,k}, e.g. UDUDDDDDD; bars are ignored")
    args = ap.parse_args()
    k = args.k
    if k < 3:
        ap.error("k must be at least 3")

    if args.e is not None:
        try:
            e = tuple(int(x) for x in args.e.split(","))
        except ValueError:
            ap.error("--e must be a comma-separated list of integers")
        if not is_avoider(e, k):
            ap.error("not an inversion sequence avoiding 102, 0001, 0010, 0^k")
        print("Theta(e)     =", "|".join(x for x in Theta_factors(e, k) if x))
        print("Theta~(e)    =", "|".join(ThetaTilde_factors(e, k)))
    else:
        P = args.path.replace("|", "").replace(" ", "")
        if set(P) != {"U", "D"} or not in_T(P, P.count("U"), k):
            ap.error("not a path in T_{m,k} with m >= 1")
        print("Theta^-1(P)  =", ",".join(map(str, Theta_inverse(P, k))))
        print("Theta~^-1(P) =", ",".join(map(str, ThetaTilde_inverse(P, k))))


if __name__ == "__main__":
    main()
