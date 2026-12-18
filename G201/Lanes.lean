module

public import Mathlib
public import G201.Checker

@[expose] public section

/-! The lane arithmetic of `ev` and `fin`: a combination of gaps that passes `fin` is positive. -/
namespace G201
open Finset

def num (n : ℕ → ℕ) (s : ℕ) : ℕ := ∑ j ∈ range 13, n j * 65536 ^ j + s * 65536 ^ 13

/-- `acc` encodes a combination of the gaps of `x` with value `F` -/
def Enc (x : ℕ → ℤ) (acc : ℕ) (F : ℤ) : Prop :=
  ∃ (n : ℕ → ℕ) (s : ℕ), acc = num n s ∧ (∀ j, n j ≤ 2 * s) ∧
    ∑ j ∈ range 13, ((n j : ℤ) - s) * (x (j + 1) - x j) = F

lemma Enc.zero (x : ℕ → ℤ) : Enc x 0 0 := ⟨fun _ => 0, 0, by simp [num], by simp, by simp⟩

lemma Enc.add {x : ℕ → ℤ} {a b : ℕ} {A B : ℤ} (h : Enc x a A) (k : ℕ) (h' : Enc x b B) :
    Enc x (a + k * b) (A + k * B) := by
  obtain ⟨n, s, rfl, h1, rfl⟩ := h
  obtain ⟨n', s', rfl, h1', rfl⟩ := h'
  refine ⟨fun j => n j + k * n' j, s + k * s', ?_, fun j => ?_, ?_⟩
  · simp only [num, mul_add, mul_sum, add_mul, sum_add_distrib, mul_assoc]; ring
  · nlinarith [h1 j, Nat.mul_le_mul_left k (h1' j)]
  · rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by push_cast; ring

/-- a borrow in some lane would set the top bit of that lane -/
lemma lanes_nonneg : ∀ (k : ℕ) (m : ℕ → ℤ) (r : ℕ), (∀ j, -32768 < m j ∧ m j < 32768) →
    (r : ℤ) = ∑ j ∈ range k, m j * 65536 ^ j → r &&& (∑ j ∈ range k, 32768 * 65536 ^ j) = 0 →
    ∀ j < k, 0 ≤ m j
  | 0, _, _, _, _, _ => by simp
  | k + 1, m, r, hm, hr, h0 => by
    have e1 : (r : ℤ) = m 0 + 65536 * ∑ j ∈ range k, m (j + 1) * 65536 ^ j := by
      rw [hr, sum_range_succ', mul_sum, add_comm]
      simp only [pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ j ∈ range (k + 1), 32768 * 65536 ^ j = 32768 + 2 ^ 16 * ∑ j ∈ range k, 32768 * 65536 ^ j := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp only [pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have b7 : r.testBit 15 = false := by
      have := congrArg (Nat.testBit · 15) h0
      simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at this
      rcases this with h | h
      · exact h
      · rw [e2, Nat.testBit_eq_decide_div_mod_eq] at h
        simp at h
        omega
    have b7' : r / 32768 % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at b7
      simp at b7
      omega
    have h00 : 0 ≤ m 0 := by
      by_contra hc
      have := hm 0
      set S := ∑ j ∈ range k, m (j + 1) * 65536 ^ j
      omega
    have e3 : ((r / 65536 : ℕ) : ℤ) = ∑ j ∈ range k, m (j + 1) * 65536 ^ j := by
      have := hm 0
      set S := ∑ j ∈ range k, m (j + 1) * 65536 ^ j
      omega
    have e4 : r / 65536 &&& (∑ j ∈ range k, 32768 * 65536 ^ j) = 0 := by
      have h1 := congrArg (· / 2 ^ 16) h0
      simp only [Nat.and_div_two_pow, Nat.zero_div] at h1
      rwa [e2, Nat.add_mul_div_left _ _ (by norm_num), show 32768 / 2 ^ 16 = 0 from rfl, Nat.zero_add] at h1
    intro j hj
    cases j with
    | zero => exact h00
    | succ j => exact lanes_nonneg k (fun j => m (j + 1)) _ (fun j => hm _) e3 e4 j (by omega)

lemma fin_spec {x : ℕ → ℤ} (hx : StrictMono x) {acc : ℕ} {F : ℤ} (h : Enc x acc F) (hf : fin acc = true) :
    0 < F := by
  obtain ⟨n, s, rfl, h1, rfl⟩ := h
  have hs : num n s = ∑ j ∈ range 13, n j * 65536 ^ j + s * 65536 ^ 13 := rfl
  have hsh : ∀ a b : ℕ, Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow
  unfold fin at hf
  simp only [Nat.sub_eq, Nat.mul_eq, hsh, Bool.cond_false_right, Bool.and_eq_true,
    Nat.ble_eq, Nat.beq_eq, Nat.blt_eq, Nat.land_eq] at hf
  have hdiv : num n s / 2 ^ 208 = s ∨ 16384 ≤ s := by
    by_cases h64 : 16384 ≤ s
    · exact Or.inr h64
    left
    have : ∑ j ∈ range 13, n j * 65536 ^ j < 65536 ^ 13 := by
      calc ∑ j ∈ range 13, n j * 65536 ^ j ≤ ∑ j ∈ range 13, 65535 * 65536 ^ j :=
            sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by have := h1 j; omega)
        _ < 65536 ^ 13 := by decide
    rw [hs]
    norm_num at this ⊢
    omega
  have hge : s ≤ num n s / 2 ^ 208 := by rw [hs]; norm_num; omega
  have hd : num n s / 2 ^ 208 = s := by omega
  rw [hd] at hf
  obtain ⟨h63, h0, hpos⟩ := hf
  have hr : ((num n s - s * one14 : ℕ) : ℤ) = ∑ j ∈ range 13, ((n j : ℤ) - s) * 65536 ^ j := by
    have e : s * one14 = ∑ j ∈ range 13, s * 65536 ^ j + s * 65536 ^ 13 := by
      rw [← mul_sum, ← mul_add]; congr 1
    rw [Nat.cast_sub (by omega), e, hs]
    push_cast
    simp only [sub_mul, sum_sub_distrib]
    ring
  have hnn := lanes_nonneg 13 (fun j => (n j : ℤ) - s) _ (fun j => by have := h1 j; constructor <;> omega)
    hr (by rw [← h0]; congr 1)
  have hne : ∃ j ∈ range 13, (n j : ℤ) - s ≠ 0 := by
    by_contra hc
    push Not at hc
    have : ((num n s - s * one14 : ℕ) : ℤ) = 0 := by
      rw [hr]; exact sum_eq_zero fun j hj => by rw [hc j hj, zero_mul]
    omega
  obtain ⟨j, hj, hj0⟩ := hne
  refine sum_pos' (fun i hi => mul_nonneg (hnn i (mem_range.1 hi)) (by have := hx (Nat.lt_succ_self i); simp at this ⊢; omega))
    ⟨j, hj, mul_pos (lt_of_le_of_ne (hnn j (mem_range.1 hj)) (Ne.symm hj0)) (by have := hx (Nat.lt_succ_self j); simp at this ⊢; omega)⟩

lemma ev_spec {x : ℕ → ℤ} {F : ℤ} : ∀ (co : Co) (l : List (ℕ × ℕ)) (acc : ℕ),
    (∀ e ∈ l, Enc x e.1 0 ∧ Enc x e.2 0) → Enc x acc F → ev co l acc = 0 ∨ Enc x (ev co l acc) F
  | .nil, _, _, _, h => Or.inr h
  | .z _, [], _, _, _ => Or.inl rfl
  | .p _ _, [], _, _, _ => Or.inl rfl
  | .n _ _, [], _, _, _ => Or.inl rfl
  | .z co, _ :: l, acc, hl, h => ev_spec co l acc (fun e he => hl e (List.mem_cons_of_mem _ he)) h
  | .p y co, e :: l, acc, hl, h => ev_spec co l (acc + y * e.1) (fun e he => hl e (List.mem_cons_of_mem _ he))
      (by simpa using h.add y (hl e List.mem_cons_self).1)
  | .n y co, e :: l, acc, hl, h => ev_spec co l (acc + y * e.2) (fun e he => hl e (List.mem_cons_of_mem _ he))
      (by simpa using h.add y (hl e List.mem_cons_self).2)

/-- the certificate check: the leading triple has positive value -/
lemma cert_spec {x : ℕ → ℤ} (hx : StrictMono x) {w y : ℕ} {f : ℤ} {co : Co} {l : List (ℕ × ℕ)}
    (hl : ∀ e ∈ l, Enc x e.1 0 ∧ Enc x e.2 0) (hw : Enc x w f) (h : fin (ev co l (y * w)) = true) : 0 < f := by
  have h1 : Enc x (y * w) (y * f) := by simpa using (Enc.zero x).add y hw
  rcases ev_spec co l _ hl h1 with h2 | h2
  · rw [h2] at h; exact absurd h (by decide)
  · exact pos_of_mul_pos_right (fin_spec hx h2 h) (by positivity)

end G201
