# Erdős Problem 201: G₃(14) = G₃(15) = G₃(16) = 7

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000281.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000281)

G₃(N) is the largest m such that every set of N integers contains m elements with no three-term arithmetic
progression (Riddell's function). Riddell showed G₃(14) ≤ 7 with the set {0,2,3,4,6,7,8,10,11,12,14,15,16,18}
and expected G₃(14) = 7 (Erdős 1973, p. 119). Erdős and Graham (1979, p. 333) later write that Riddell shows
G₃(14) = 7; we have not found that proof in print (see Novelty). This repository proves it in Lean 4:

```lean
theorem Erdos201.G_three_eq_seven : Erdos201.G 3 14 = 7 ∧ Erdos201.G 3 15 = 7 ∧ Erdos201.G 3 16 = 7
```

In words: among any 14 integers there are always 7 with no three-term progression, and some 14 integers have
no 8 such; the same holds for 15 and for 16 integers.

`Challenge.lean` states the theorem with the definitions of `ErdosProblems/201.lean` from
google-deepmind/formal-conjectures. `Solution.lean` proves it. Axioms: `propext`, `Classical.choice`,
`Quot.sound`. No `native_decide`, no `sorry` in the Solution.

## Why it matters

Problem 201 compares G₃(N) with R₃(N), the largest progression-free subset of {1, …, N}. Erdős and Graham (1979)
record that G₃(14) = 7 < R₃(14) = 8, that it is not known whether G₃(N) < R₃(N) for infinitely many N, and ask
whether R₃(N)/G₃(N) → 1. Exact small values of these functions are the subject of Riddell (1969) and
Abbott–Liu–Riddell (1974). The result is for readers working on arithmetic progressions in additive
combinatorics and Ramsey theory, and on the Erdős problems. It settles G₃(14), G₃(15) and G₃(16), each of which
is below R₃ = 8, with a proof anyone can recheck; it does not touch the asymptotic question.

## Scope and limitations

- Only N = 14, 15, 16. Problem 201 itself asks how G₃(N) compares with R₃(N) as N grows; that stays open here.
- Erdős states Riddell's function for real numbers. This repository, like formal-conjectures, uses integers.
  The values agree, because a finite set of reals can be replaced by integers with the same order and the same
  three-term progressions (rational points are dense in the rational subspace cut out by the progression
  equations). That equivalence is not proved in Lean here.
- `Erdos201.G` is defined as the least value of `maxAPFreeCard 3` over all N-element sets of integers. That is
  the largest m in the sense above.

## How the proof works

Lower bound (`G201.fourteen` in `G201/G3.lean`, from `G201.free_subset` in `G201/Final.lean`). Write 14
integers as x₀ < … < x₁₃ and suppose every 7 of them contain a progression. A triple a < b < c is a
progression when x_a + x_c = 2x_b.

1. `search/learn3.c` builds a case tree. It splits on whether a triple is a progression and learns a
   *clause* from each refuted case: a set of triples that cannot all be progressions. It ends with the empty
   clause. A clause can also be used in mirrored form (x_i ↦ −x_{13−i}, `valid_flip`).
2. `search/emit.c` writes the clauses the final argument needs as proof trees: 232,122 clauses and 1,038,231
   certificates. The text sits as string literals in `G201/C00.lean` to `G201/C39.lean`.
3. The steps of a proof tree (`Pf` in `G201/Tree.lean`) are:
   - a certificate for one triple: integer multiples of known progressions x_a + x_c = 2x_b, added to a
     multiple of 2x_b − x_a − x_c, give a non-negative, non-zero combination of the gaps x_{j+1} − x_j. Since
     the gaps are positive, that triple's value has a fixed sign, so it is not a progression. Every triple
     whose value then has the same sign by monotonicity is ruled out too;
   - a split on whether a triple is a progression;
   - a use of an earlier clause;
   - a leaf: the triples of some 7 of the points are all known non-progressions, which contradicts the
     assumption (the 3,432 seven-point subsets are in `G201/Tables.lean`).
4. `chk` in `G201/Tree.lean` checks a tree with plain natural-number arithmetic, and `valid_of_chk` proves it
   correct. `G201/Load.lean` turns each line of certificate text into one theorem whose proof is
   `valid_of_chk … (Eq.refl true)`. The loader only builds terms; the kernel evaluates `chk` for every clause.

Upper bound (`G201.W_le` in `G201/G3.lean`). The 16-element set
W = {0,4,6,8,9,10,11,12,13,14,15,16,18,22,24,26} has no progression-free subset of size 8. The kernel checks
this with a small search (`go`, proved correct in `go_spec`). So any N elements of W, for N = 14, 15, 16, have
at most 7 progression-free elements, while every set of N ≥ 14 integers has at least 7. Hence G₃(N) = 7 for
N = 14, 15, 16 (`G201.G₃_eq`). `Solution.lean` restates this in the formal-conjectures wording.

## Novelty

The value is not claimed as new. Erdős and Graham (1979, p. 333) write that Riddell shows G₃(14) = 7. We have
not found a proof of the lower bound G₃(14) ≥ 7 in print: Erdős (1973) reports Riddell's upper bound and his
expectation of equality, Abbott–Liu–Riddell (1974) give g(14, 3) ≤ 7, and erdosproblems.com/201 lists
G₃(14) ≤ 7. We did not read Riddell 1969, the Erdős–Graham 1980 monograph or Guy's *Unsolved Problems in Number
Theory* (E10). What this repository adds is a complete proof checked in Lean, and the values for N = 15, 16. The
16-element set W used for them came from our own search; we have not seen it in the sources we read.

## Previous formalisations

- google-deepmind/formal-conjectures: the definitions in `Challenge.lean` are copied from there, with
  docstrings added.
- miniminer-droid/lean-formalisations, pull request 4: G₃(N) for N ≤ 13 in Lean, and 6 ≤ G₃(N) ≤ 7 for
  N = 14, 15, 16. This repository settles those three values with its own code.

## Build

```
lake build
```

On one desktop machine the build takes about 25 minutes after Mathlib (v4.36.0) is available. Every Lean file
uses the module system and has at most 10,000 lines.

## How this was made

The search programs, the certificates, the Lean development and this text were produced by an AI agent
(Claude Opus 5.5, by Anthropic, in Claude Code), directed by the maintainer, who chose the problem and
approved each step. No human has reviewed the proof. Before the Lean proof, two SAT runs over the order types
of 14 numbers and a separate case search (`search/tree.c`) found no counterexample. The exported proof was
also replayed by the independent checkers nanoda and con-ron (both the toolchain's and the con-ron build
Palomar pins for Lean 4.36.0), and `lake comparator` accepts the Challenge/Solution pair.

`scripts/` holds the generators: `base.py` writes `G201/Data.lean`, `split.py` splits the certificate text,
and `make_palomar.py` assembles this repository (its paths point to the machine it ran on).

## Licence

Apache-2.0, see `LICENSE`. The definitions copied from formal-conjectures are Apache-2.0, The Formal
Conjectures Authors.

## Sources

- Erdős Problem 201, https://www.erdosproblems.com/201
- P. Erdős, Problems and results on combinatorial number theory, in *A Survey of Combinatorial Theory*
  (North-Holland, 1973), pp. 117–138, p. 119. doi:10.1016/b978-0-7204-2262-7.50017-x
- P. Erdős, R. L. Graham, Old and new problems and results in combinatorial number theory: van der Waerden's
  theorem and related topics, L'Enseignement Math. 25 (1979), 325–344, p. 333.
  https://static.renyi.hu/~p_erdos/1979-07.pdf
- J. Riddell, On sets of integers containing no l terms in arithmetic progression, Nieuw Arch. Wisk. (3) 17
  (1969), 204–209 (not read; cited from Abbott–Liu–Riddell).
- H. L. Abbott, A. C. Liu, J. Riddell, On sets of integers not containing arithmetic progressions of
  prescribed length, J. Austral. Math. Soc. 18 (1974), 188–193. doi:10.1017/s144678870001990x
