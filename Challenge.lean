module

public import Mathlib

/-!
# Erdős Problem 201: small values of `G₃(N)`

`Erdos201.G k N` is the largest `m` such that every set of `N` integers has a subset of size `m` with no
`k`-term arithmetic progression. Riddell showed `G₃(14) ≤ 7` and expected equality (Erdős, *Problems and
results on combinatorial number theory*, 1973, p. 119); Erdős and Graham (1979, p. 333) later write that
Riddell shows `G₃(14) = 7`. The statement below says `G₃(N) = 7` for
`N = 14, 15, 16`.

The definitions are copied from google-deepmind/formal-conjectures (`ErdosProblems/201.lean` and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`), Apache 2.0, The Formal Conjectures Authors.
Only the docstrings were added here.

Erdős states Riddell's function for sets of real numbers; this statement, like formal-conjectures, uses
integers. The two give the same values, because a finite set of reals can be replaced by integers with the
same order and the same three-term progressions. That equivalence is not proved in this repository.
-/

@[expose] public section

section copied
variable {α : Type*} [AddCommMonoid α]

/-- `s` is the arithmetic progression with first term `a`, difference `d` and `l` terms:
it equals `{a + n • d | n < l}` and has exactly `l` elements. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression with `l` distinct terms, for some first term and difference. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- No subset of `s` is an arithmetic progression with `l` distinct terms.
For `l ≤ 1` this holds for every `s`. -/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

/-- The largest size of a subset of `s` that contains no arithmetic progression with `k` distinct terms. -/
noncomputable def Finset.maxAPFreeCard (k : ℕ) (s : Finset α) : ℕ :=
  open scoped Classical in
  (s.powerset.filter fun t : Finset α ↦ (t : Set α).IsAPOfLengthFree k).sup Finset.card

/-- Riddell's function: the largest `m` such that every set of `N` integers has a subset of size `m`
with no `k`-term arithmetic progression. It is written as the least value of `maxAPFreeCard k` over all
`N`-element sets of integers. `G 3 N` is `G₃(N)` of Erdős Problem 201. -/
noncomputable def Erdos201.G (k N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℤ, s.card = N ∧ s.maxAPFreeCard k = m}
end copied

theorem Erdos201.G_three_eq_seven : Erdos201.G 3 14 = 7 ∧ Erdos201.G 3 15 = 7 ∧ Erdos201.G 3 16 = 7 := by
  sorry
