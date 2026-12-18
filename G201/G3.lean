module

public import G201.Final

@[expose] public section

/-! `G₃(14) = G₃(15) = G₃(16) = 7` for Erdős 201. -/
namespace G201
open Finset

/-- the largest `m` such that every set of `N` integers has `m` elements with no 3-term progression -/
noncomputable def G₃ (N : ℕ) : ℕ := sInf {r | ∃ A : Finset ℤ, #A = N ∧ addRothNumber A = r}

/-- every 14 integers contain 7 with no 3-term progression -/
theorem fourteen (A : Finset ℤ) (hA : #A = 14) : ∃ S ⊆ A, #S = 7 ∧ ThreeAPFree (S : Set ℤ) := free_subset A hA

theorem seven_le (A : Finset ℤ) (hA : 14 ≤ #A) : 7 ≤ addRothNumber A := by
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq hA
  obtain ⟨S, hS, hs, hf⟩ := fourteen B hc
  exact hs ▸ hf.le_addRothNumber (hS.trans hB)

/-- 16 integers without 8 free ones; subsets of it work for 14 and 15 -/
def W : Finset ℤ := {0, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 24, 26}

/-- every progression-free set that contains `c` has at most `k` elements of the increasing list `l` -/
def go : List ℤ → List ℤ → ℕ → Bool
  | [], _, _ => true
  | a :: l, c, k => go l c k &&
    ((c.any fun u => c.any fun v => u + a == v + v && u != v) || (Nat.blt 0 k && go l (a :: c) (k - 1)))

lemma go_spec {S : Finset ℤ} (hS : ThreeAPFree (S : Set ℤ)) : ∀ (l c : List ℤ) (k : ℕ), go l c k = true →
    (∀ a ∈ c, a ∈ S) → #(l.toFinset ∩ S) ≤ k
  | [], _, _, _, _ => by simp
  | a :: l, c, k, h, hc => by
    rw [go, Bool.and_eq_true, Bool.or_eq_true] at h
    by_cases ha : a ∈ S
    · rcases h.2 with h2 | h2
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
        obtain ⟨u, hu, v, hv, h3, h4⟩ := h2
        exact absurd (hS (mem_coe.2 (hc u hu)) (mem_coe.2 (hc v hv)) (mem_coe.2 ha) h3) h4
      · rw [Bool.and_eq_true, Nat.blt_eq] at h2
        have := go_spec hS l (a :: c) (k - 1) h2.2 (by simpa [ha] using hc)
        rw [List.toFinset_cons, insert_inter_of_mem ha]
        exact (card_insert_le _ _).trans (by omega)
    · rw [List.toFinset_cons, insert_inter_of_notMem ha]
      exact go_spec hS l c k h.1 hc

lemma W_le : addRothNumber W ≤ 7 := by
  obtain ⟨S, hS, hs, hf⟩ := addRothNumber_spec W
  have h := go_spec hf [0, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 24, 26] [] 7 (by decide +kernel) (by simp)
  rw [← hs]
  refine (card_le_card fun a ha => ?_).trans h
  have := hS ha
  simp only [W] at this
  simp only [List.toFinset_cons, List.toFinset_nil, mem_inter]
  exact ⟨this, ha⟩

theorem G₃_eq {N : ℕ} (h1 : 14 ≤ N) (h2 : N ≤ 16) : G₃ N = 7 := by
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (s := W) (n := N) (by rw [show #W = 16 from by decide]; exact h2)
  have hB7 : addRothNumber B = 7 := le_antisymm ((addRothNumber.mono hB).trans W_le) (seven_le B (by omega))
  refine le_antisymm (Nat.sInf_le ⟨B, hc, hB7⟩) (le_csInf ⟨7, B, hc, hB7⟩ ?_)
  rintro r ⟨A, hA, rfl⟩
  exact seven_le A (by omega)

end G201
#print axioms G201.G₃_eq
