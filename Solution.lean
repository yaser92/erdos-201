module

public import G201.G3

@[expose] public section

/-! The values in the wording of google-deepmind/formal-conjectures, `ErdosProblems/201.lean`.
The definitions up to `Erdos201.G` are copied from that project (Apache 2.0, The Formal Conjectures Authors);
its statement file leaves the general question open, and so do we. -/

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

namespace G201
open Finset

lemma free_iff (S : Set ℤ) : S.IsAPOfLengthFree 3 ↔ ThreeAPFree S := by
  constructor
  · intro h a ha b hb c hc habc
    by_contra hne
    have h3 := h {a, b, c} (by rintro x (rfl | rfl | rfl) <;> assumption) ⟨a, b - a, ?_, ?_⟩
    · exact absurd h3 (by decide)
    · have : ({a, b, c} : Set ℤ) = (({a, b, c} : Finset ℤ) : Set ℤ) := by simp
      rw [this, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
        card_eq_three.2 ⟨a, b, c, hne, by omega, by omega, rfl⟩]
      rfl
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, by simp⟩
        · exact ⟨1, by decide, by simp⟩
        · exact ⟨2, by decide, by rw [two_nsmul]; omega⟩
      · rintro ⟨n, hn, rfl⟩
        have hn' : n < 3 := by exact_mod_cast hn
        interval_cases n
        · simp
        · simp
        · right; right; rw [two_nsmul]; omega
  · rintro h t ht ⟨a, d, hc, rfl⟩
    exfalso
    have m : ∀ n : ℕ, n < 3 → a + n • d ∈ S := fun n hn => ht ⟨n, by exact_mod_cast hn, rfl⟩
    have h0 := h (m 0 (by omega)) (m 1 (by omega)) (m 2 (by omega)) (by rw [two_nsmul]; simp; ring)
    have hd : d = 0 := by simpa using h0
    have e : {x : ℤ | ∃ (n : ℕ) (_ : (n : ℕ∞) < 3), a + n • d = x} = {a} := by
      ext x
      simp only [hd, smul_zero, add_zero, Set.mem_ofPred_eq, exists_prop, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by decide, h.symm⟩⟩
    rw [e, ENat.card_coe_set_eq, Set.encard_singleton] at hc
    exact absurd hc (by decide)

lemma maxAPFreeCard_three (s : Finset ℤ) : s.maxAPFreeCard 3 = addRothNumber s := by
  classical
  unfold Finset.maxAPFreeCard
  refine le_antisymm (Finset.sup_le fun t ht => ?_) ?_
  · rw [mem_filter, mem_powerset] at ht
    exact ((free_iff _).1 ht.2).le_addRothNumber ht.1
  · obtain ⟨t, ht, hc, hf⟩ := addRothNumber_spec s
    rw [← hc]
    exact Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_powerset.2 ht, (free_iff _).2 hf⟩)

/-- the first value not known before, and the next two -/
theorem erdos_201_G_three : Erdos201.G 3 14 = 7 ∧ Erdos201.G 3 15 = 7 ∧ Erdos201.G 3 16 = 7 := by
  have h : ∀ N, Erdos201.G 3 N = G₃ N := fun N => by simp only [Erdos201.G, G₃, maxAPFreeCard_three]
  exact ⟨(h _).trans (G₃_eq (by omega) (by omega)), (h _).trans (G₃_eq (by omega) (by omega)),
    (h _).trans (G₃_eq (by omega) (by omega))⟩

end G201

/-- every 14 integers contain 7 with no 3-term progression, so `G₃(14) = 7`; the same value at 15 and 16 -/
theorem Erdos201.G_three_eq_seven : Erdos201.G 3 14 = 7 ∧ Erdos201.G 3 15 = 7 ∧ Erdos201.G 3 16 = 7 :=
  G201.erdos_201_G_three
