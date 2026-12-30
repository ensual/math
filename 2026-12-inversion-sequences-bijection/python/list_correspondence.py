#!/usr/bin/env python3
# Copyright 2026 Heesung Shin
# SPDX-License-Identifier: Apache-2.0
"""
List the correspondence  e <-> Theta(e) <-> Theta~(e),  one sequence per line.

  python3 list_correspondence.py > correspondence.txt      the file in this folder
  python3 list_correspondence.py --k 3 --m 5               one other case

For each k and m, the sequences in A_{m,k} are generated from the definition of
pattern containment, and the paths in T_{m,k} are generated independently of the
bijections.  The program stops with an error unless both maps are bijections
from A_{m,k} to T_{m,k} and the inverse maps give back e.
"""
import argparse
from itertools import combinations
from bijections import (Theta, Theta_factors, Theta_inverse, ThetaTilde,
                        ThetaTilde_factors, ThetaTilde_inverse, pattern, rho)

RANGES = [(3, 4), (4, 3), (5, 2), (6, 2)]           # (k, largest m)


def last_entry_ok(e, k):
    """If e[:-1] is an avoider, is e one?  Only patterns using e[-1] matter."""
    x, q = e[-1], e[:-1]
    return (q.count(x) < k - 1
            and all(pattern(t + (x,)) != (1, 0, 2) for t in combinations(q, 2))
            and all(pattern(t + (x,)) not in ((0, 0, 0, 1), (0, 0, 1, 0))
                    for t in combinations(q, 3)))


def avoiders(m, k):
    """The set A_{m,k}, in lexicographic order."""
    out, level = [], [(0,)]
    while level:
        out += [e for e in level if len(set(e)) == m]
        level = [f for e in level for v in range(len(e) + 1) for f in [e + (v,)]
                 if len(set(f)) <= m and last_entry_ok(f, k)]
    return sorted(out)


def paths(h, n, k):
    """All paths from height h to 0, never below 0, with n steps U."""
    if h == n == 0:
        yield ""
    if n:
        yield from ("U" + P for P in paths(h + k, n - 1, k))
    if h:
        yield from ("D" + P for P in paths(h - 1, n, k))


def table(m, k):
    A, T = avoiders(m, k), sorted(paths(k - 2, m, k))
    assert sorted(Theta(e, k) for e in A) == T
    assert sorted(ThetaTilde(e, k) for e in A) == T
    rows = [("e", "rho", "l", "Theta(e)", "Theta~(e)")]
    for e in A:
        assert Theta_inverse(Theta(e, k), k) == e
        assert ThetaTilde_inverse(ThetaTilde(e, k), k) == e
        rows.append((",".join(map(str, e)), str(rho(e)), str(e.count(max(e))),
                     "|".join(x for x in Theta_factors(e, k) if x),
                     "|".join(ThetaTilde_factors(e, k))))
    print(f"# k={k}, m={m}: {len(A)} sequences, {len(T)} paths")
    width = [max(map(len, column)) for column in zip(*rows)]
    for i, row in enumerate(rows):
        line = "  ".join(x.ljust(w) for x, w in zip(row, width)).rstrip()
        print(("# " if i == 0 else "  ") + line)
    print()


def main():
    ap = argparse.ArgumentParser(description="List e, Theta(e) and Theta~(e).")
    ap.add_argument("--k", type=int)
    ap.add_argument("--m", type=int)
    a = ap.parse_args()
    if (a.k is None) != (a.m is None):
        ap.error("give both --k and --m, or neither")
    if a.k is not None and (a.k < 3 or a.m < 1):
        ap.error("k must be at least 3 and m at least 1")
    print("# rho = rank of e = length of the initial run of U's in Theta(e)")
    print("# l   = number of copies of max(e); Theta~(e) begins with D^{k-1-l} U")
    print("# The bars separate the blocks:  U^rho | B_m | ... | B_1 | D^{k-2}")
    print("#                          and   W | B_{m-1} | ... | B_1 | D^{k-2}")
    print()
    cases = [(a.k, a.m)] if a.k else [(k, m) for k, M in RANGES for m in range(1, M + 1)]
    for k, m in cases:
        table(m, k)


if __name__ == "__main__":
    main()
