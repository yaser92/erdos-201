module

public import G201.Tables
public import G201.C39

@[expose] public section

namespace G201
open Finset
/-- every set of `pts` integers has `sz` elements with no 3-term progression -/
theorem free_subset (A : Finset ℤ) (hA : #A = pts) : ∃ S ⊆ A, #S = sz ∧ ThreeAPFree (S : Set ℤ) := by
  by_contra hcon
  push Not at hcon
  have h0 : ∃ a ∈ A, True := by
    have : A.Nonempty := card_pos.1 (by rw [hA]; decide)
    exact ⟨_, this.choose_spec, trivial⟩
  let x : ℕ → ℤ := fun i => if h : i < pts then A.orderEmbOfFin hA ⟨i, h⟩ else A.max' ⟨_, h0.choose_spec.1⟩ + (i + 1 - pts)
  have hx : StrictMono x := by
    intro i j hij
    dsimp only [x]
    split_ifs with h1 h2 h2
    · exact (A.orderEmbOfFin hA).strictMono hij
    · have := A.le_max' _ (A.orderEmbOfFin_mem hA ⟨i, h1⟩); omega
    · omega
    · omega
  refine v1113753 x hx ?_ fun e _ h => by simp at h
  intro S hS hs
  have hlt : ∀ i ∈ S, i < pts := fun i hi => mem_range.1 (hS hi)
  have hSA : S.image x ⊆ A := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    simp only [x, dite_eq_left (hlt i hi)]; exact A.orderEmbOfFin_mem hA _
  have hn := hcon _ hSA (by rw [card_image_of_injective _ hx.injective, hs])
  simp only [ThreeAPFree, not_forall] at hn
  obtain ⟨u, hu, v, hv, w, hw, huvw, hne⟩ := hn
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hu)
  obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hv)
  obtain ⟨k, hk, rfl⟩ := mem_image.1 (mem_coe.1 hw)
  have hij : i ≠ j := fun h => hne (by rw [h])
  rcases lt_or_gt_of_ne hij with h | h
  · have := hx h
    exact ⟨i, hi, j, hj, k, hk, h, hx.lt_iff_lt.1 (by omega), by unfold AP; omega⟩
  · have := hx h
    exact ⟨k, hk, j, hj, i, hi, hx.lt_iff_lt.1 (by omega), h, by unfold AP; omega⟩
end G201
#print axioms G201.free_subset
