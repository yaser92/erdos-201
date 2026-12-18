module

public import G201.Lanes
public import G201.Data

@[expose] public section

/-! Proof trees, the checker `run`, and its correctness. -/
namespace G201
open Finset

/-- the middle term condition -/
def AP (x : ℕ → ℤ) (a b c : ℕ) : Prop := x a + x c = 2 * x b

/-- every `sz` of the first `pts` terms contain a progression -/
def Cov (x : ℕ → ℤ) : Prop := ∀ S : Finset ℕ, S ⊆ range pts → #S = sz →
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ AP x a b c

/-- all triples of the mask `M` are progressions -/
def Pos (x : ℕ → ℤ) (M : ℕ) : Prop := ∀ e ∈ tris, M.testBit e.i = true → AP x e.a e.b e.c
/-- no triple of the mask `X` is a progression -/
def Neg (x : ℕ → ℤ) (X : ℕ) : Prop := ∀ e ∈ tris, X.testBit e.i = true → ¬ AP x e.a e.b e.c

/-- the triples of `m` are never all progressions -/
def Valid (m : ℕ) : Prop := ∀ x, StrictMono x → Cov x → ¬ Pos x m
/-- some triple of `s` is always a progression -/
def Hit (s : ℕ) : Prop := ∀ x, StrictMono x → Cov x → ¬ Neg x s

def lane (T : Tr) (j : ℕ) : ℕ := if T.a ≤ j ∧ j < T.b then 2 else if T.b ≤ j ∧ j < T.c then 0 else 1
def lane' (T : Tr) (j : ℕ) : ℕ := if T.a ≤ j ∧ j < T.b then 0 else if T.b ≤ j ∧ j < T.c then 2 else 1

/-- every entry of `T` means what it should -/
def okT (T : Tr) : Bool :=
  (T.a < T.b && T.b < T.c && T.c ≤ 13 && T.w == num (lane T) 1 && T.w' == num (lane' T) 1 &&
    tris.any fun e => T.bit.testBit e.i && e.a == T.a && e.b == T.b && e.c == T.c) &&
  tris.all fun e =>
    (!T.bit.testBit e.i || (e.a == T.a && e.b == T.b && e.c == T.c)) &&
    (!T.up.testBit e.i || (Nat.ble e.a T.a && Nat.ble T.b e.b && Nat.ble e.c T.c)) &&
    (!T.dn.testBit e.i || (Nat.ble T.a e.a && Nat.ble e.b T.b && Nat.ble T.c e.c)) &&
    (!T.sm.testBit e.i || (!(e.a == T.a && e.b == T.b && e.c == T.c) &&
      ((Nat.ble e.a T.a && Nat.ble T.b e.b && Nat.ble e.c T.c) || (Nat.ble T.a e.a && Nat.ble e.b T.b && Nat.ble T.c e.c))))

abbrev GTr := {T : Tr // okT T = true}

/-- a proof tree: `l` a subset without progressions, `p`/`n` a triple of positive/negative value,
`b` a case split, `u` an earlier clause -/
inductive Pf where
  | l (s : ℕ) (h : Hit s) : Pf
  | p (t : GTr) (y : ℕ) (co : Co) (k : Pf) : Pf
  | n (t : GTr) (y : ℕ) (co : Co) (k : Pf) : Pf
  | b (t : GTr) (L R : Pf) : Pf
  | u (t : GTr) (m : ℕ) (h : Valid m) (k : Pf) : Pf

/-- `X` collects triples that are not progressions, `M` those assumed to be -/
noncomputable def run (q : Pf) : List (ℕ × ℕ) → ℕ → ℕ → Bool :=
  Pf.rec (motive := fun _ => List (ℕ × ℕ) → ℕ → ℕ → Bool)
    (fun s _ _ X _ => Nat.beq (Nat.land s X) s)
    (fun t y co _ ih c X M => cond (fin (ev co c (Nat.mul y t.1.w))) (ih c (Nat.lor X t.1.up) M) false)
    (fun t y co _ ih c X M => cond (fin (ev co c (Nat.mul y t.1.w'))) (ih c (Nat.lor X t.1.dn) M) false)
    (fun t _ _ iL iR c X M => cond (iL ((t.1.w, t.1.w') :: c) (Nat.lor X t.1.sm) (Nat.lor M t.1.bit))
      (iR c (Nat.lor X t.1.bit) M) false)
    (fun t m _ _ ih c X M => cond (Nat.beq (Nat.land m (Nat.lor M t.1.bit)) m) (ih c (Nat.lor X t.1.bit) M) false) q

/-- check the clause `m`, whose triples are `L` -/
noncomputable def chk (L : List GTr) (q : Pf) (m : ℕ) : Bool :=
  cond (Nat.beq m (L.foldr (fun t a => Nat.lor a t.1.bit) 0))
    (run q (L.map fun t => (t.1.w, t.1.w')) (L.foldr (fun t a => Nat.lor a t.1.sm) 0) m) false

section
variable {x : ℕ → ℤ}

lemma tele (x : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) (hb : b ≤ 13) :
    ∑ j ∈ range 13, (if a ≤ j ∧ j < b then x (j + 1) - x j else 0) = x b - x a := by
  rw [← sum_filter]
  have : (range 13).filter (fun j => a ≤ j ∧ j < b) = Ico a b := by ext j; simp; omega
  rw [this, sum_Ico_eq_sub _ h, sum_range_sub, sum_range_sub]; ring

lemma okT_spec (t : GTr) : t.1.a < t.1.b ∧ t.1.b < t.1.c ∧ t.1.c ≤ 13 ∧ t.1.w = num (lane t.1) 1 ∧
    t.1.w' = num (lane' t.1) 1 ∧
    (∃ e ∈ tris, t.1.bit.testBit e.i = true ∧ e.a = t.1.a ∧ e.b = t.1.b ∧ e.c = t.1.c) ∧ ∀ e ∈ tris,
      (t.1.bit.testBit e.i = true → e.a = t.1.a ∧ e.b = t.1.b ∧ e.c = t.1.c) ∧
      (t.1.up.testBit e.i = true → e.a ≤ t.1.a ∧ t.1.b ≤ e.b ∧ e.c ≤ t.1.c) ∧
      (t.1.dn.testBit e.i = true → t.1.a ≤ e.a ∧ e.b ≤ t.1.b ∧ t.1.c ≤ e.c) ∧
      (t.1.sm.testBit e.i = true → ¬ (e.a = t.1.a ∧ e.b = t.1.b ∧ e.c = t.1.c) ∧
        ((e.a ≤ t.1.a ∧ t.1.b ≤ e.b ∧ e.c ≤ t.1.c) ∨ (t.1.a ≤ e.a ∧ e.b ≤ t.1.b ∧ t.1.c ≤ e.c))) := by
  obtain ⟨T, h⟩ := t
  simp only [okT, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Nat.ble_eq, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, e0, h0, ⟨⟨h7, h8⟩, h9⟩, h10⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ⟨e0, h0, h7, h8, h9, h10⟩, fun e he => ?_⟩
  obtain ⟨⟨⟨i1, i2⟩, i3⟩, i4⟩ := h6 e he
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [h, Bool.true_eq_false, false_or] at i1; tauto
  · simp only [h, Bool.true_eq_false, false_or] at i2; tauto
  · simp only [h, Bool.true_eq_false, false_or] at i3; tauto
  · simp only [h, Bool.true_eq_false, false_or] at i4; tauto

lemma enc_w (x : ℕ → ℤ) (t : GTr) : Enc x t.1.w (2 * x t.1.b - x t.1.a - x t.1.c) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := okT_spec t
  refine ⟨lane t.1, 1, h4, fun j => by unfold lane; split_ifs <;> omega, ?_⟩
  have e1 := tele x h1.le (by omega)
  have e2 := tele x h2.le h3
  rw [show 2 * x t.1.b - x t.1.a - x t.1.c = (x t.1.b - x t.1.a) - (x t.1.c - x t.1.b) by ring, ← e1, ← e2,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold lane; split_ifs <;> first | omega | (push_cast; ring)

lemma enc_w' (x : ℕ → ℤ) (t : GTr) : Enc x t.1.w' (x t.1.a + x t.1.c - 2 * x t.1.b) := by
  obtain ⟨h1, h2, h3, -, h4, -⟩ := okT_spec t
  refine ⟨lane' t.1, 1, h4, fun j => by unfold lane'; split_ifs <;> omega, ?_⟩
  have e1 := tele x h1.le (by omega)
  have e2 := tele x h2.le h3
  rw [show x t.1.a + x t.1.c - 2 * x t.1.b = (x t.1.c - x t.1.b) - (x t.1.b - x t.1.a) by ring, ← e1, ← e2,
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold lane'; split_ifs <;> first | omega | (push_cast; ring)

lemma Neg.lor {X Y : ℕ} (h : Neg x X) (h' : Neg x Y) : Neg x (X ||| Y) := fun e he hb => by
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  exact hb.elim (h e he) (h' e he)

lemma Pos.lor {X Y : ℕ} (h : Pos x X) (h' : Pos x Y) : Pos x (X ||| Y) := fun e he hb => by
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  exact hb.elim (h e he) (h' e he)

lemma neg_up (hx : StrictMono x) (t : GTr) (h : 0 < 2 * x t.1.b - x t.1.a - x t.1.c) : Neg x t.1.up := fun e he hb => by
  obtain ⟨h1, h2, h3⟩ := ((okT_spec t).2.2.2.2.2.2 e he).2.1 hb
  have := hx.monotone h1; have := hx.monotone h2; have := hx.monotone h3
  unfold AP; omega

lemma neg_dn (hx : StrictMono x) (t : GTr) (h : 0 < x t.1.a + x t.1.c - 2 * x t.1.b) : Neg x t.1.dn := fun e he hb => by
  obtain ⟨h1, h2, h3⟩ := ((okT_spec t).2.2.2.2.2.2 e he).2.2.1 hb
  have := hx.monotone h1; have := hx.monotone h2; have := hx.monotone h3
  unfold AP; omega

lemma pos_bit (t : GTr) (h : AP x t.1.a t.1.b t.1.c) : Pos x t.1.bit := fun e he hb => by
  obtain ⟨h1, h2, h3⟩ := ((okT_spec t).2.2.2.2.2.2 e he).1 hb
  rwa [h1, h2, h3]

lemma neg_bit (t : GTr) (h : ¬ AP x t.1.a t.1.b t.1.c) : Neg x t.1.bit := fun e he hb => by
  obtain ⟨h1, h2, h3⟩ := ((okT_spec t).2.2.2.2.2.2 e he).1 hb
  rwa [h1, h2, h3]

lemma neg_sm (hx : StrictMono x) (t : GTr) (h : AP x t.1.a t.1.b t.1.c) : Neg x t.1.sm := fun e he hb => by
  obtain ⟨h0, h1⟩ := ((okT_spec t).2.2.2.2.2.2 e he).2.2.2 hb
  unfold AP at h ⊢
  have key : ∀ i j, (i ≤ j → x i ≤ x j) ∧ (i < j → x i < x j) := fun i j => ⟨fun h => hx.monotone h, fun h => hx h⟩
  have ka := key e.a t.1.a; have ka' := key t.1.a e.a
  have kb := key e.b t.1.b; have kb' := key t.1.b e.b
  have kc := key e.c t.1.c; have kc' := key t.1.c e.c
  rcases h1 with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩
  · have := ka.1 i1; have := kb'.1 i2; have := kc.1 i3
    rcases lt_or_eq_of_le i1 with h | h
    · have := ka.2 h; omega
    rcases lt_or_eq_of_le i2 with h' | h'
    · have := kb'.2 h'; omega
    rcases lt_or_eq_of_le i3 with h'' | h''
    · have := kc.2 h''; omega
    exact absurd ⟨h, h'.symm, h''⟩ h0
  · have := ka'.1 i1; have := kb.1 i2; have := kc'.1 i3
    rcases lt_or_eq_of_le i1 with h | h
    · have := ka'.2 h; omega
    rcases lt_or_eq_of_le i2 with h' | h'
    · have := kb.2 h'; omega
    rcases lt_or_eq_of_le i3 with h'' | h''
    · have := kc'.2 h''; omega
    exact absurd ⟨h.symm, h', h''.symm⟩ h0

lemma enc_pair (t : GTr) (h : AP x t.1.a t.1.b t.1.c) : Enc x t.1.w 0 ∧ Enc x t.1.w' 0 := by
  unfold AP at h
  exact ⟨by simpa [show 2 * x t.1.b - x t.1.a - x t.1.c = 0 by omega] using enc_w x t,
    by simpa [show x t.1.a + x t.1.c - 2 * x t.1.b = 0 by omega] using enc_w' x t⟩

lemma land_eq {m X : ℕ} (h : Nat.beq (Nat.land m X) m = true) (i : ℕ) (hi : m.testBit i = true) : X.testBit i = true := by
  have e : m &&& X = m := Nat.eq_of_beq_eq_true h
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at hi
  exact hi.2

lemma run_spec (hx : StrictMono x) (hc : Cov x) : ∀ (q : Pf) (c : List (ℕ × ℕ)) (X M : ℕ),
    (∀ e ∈ c, Enc x e.1 0 ∧ Enc x e.2 0) → Neg x X → Pos x M → run q c X M = true → False
  | .l s h, c, X, M, _, hX, _, hr => h x hx hc fun e he hb => hX e he (land_eq hr _ hb)
  | .p t y co k, c, X, M, h1, hX, hM, hr => by
    have hr' : cond (fin (ev co c (y * t.1.w))) (run k c (X ||| t.1.up) M) false = true := hr
    rw [Bool.cond_false_right, Bool.and_eq_true] at hr'
    exact run_spec hx hc k c _ M h1 (hX.lor (neg_up hx t (cert_spec hx h1 (enc_w x t) hr'.1))) hM hr'.2
  | .n t y co k, c, X, M, h1, hX, hM, hr => by
    have hr' : cond (fin (ev co c (y * t.1.w'))) (run k c (X ||| t.1.dn) M) false = true := hr
    rw [Bool.cond_false_right, Bool.and_eq_true] at hr'
    exact run_spec hx hc k c _ M h1 (hX.lor (neg_dn hx t (cert_spec hx h1 (enc_w' x t) hr'.1))) hM hr'.2
  | .b t L R, c, X, M, h1, hX, hM, hr => by
    have hr' : cond (run L ((t.1.w, t.1.w') :: c) (X ||| t.1.sm) (M ||| t.1.bit)) (run R c (X ||| t.1.bit) M) false
      = true := hr
    rw [Bool.cond_false_right, Bool.and_eq_true] at hr'
    by_cases h : AP x t.1.a t.1.b t.1.c
    · refine run_spec hx hc L _ _ _ ?_ (hX.lor (neg_sm hx t h)) (hM.lor (pos_bit t h)) hr'.1
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact enc_pair t h
      · exact h1 e he
    · exact run_spec hx hc R c _ M h1 (hX.lor (neg_bit t h)) hM hr'.2
  | .u t m h k, c, X, M, h1, hX, hM, hr => by
    have hr' : cond (Nat.beq (Nat.land m (M ||| t.1.bit)) m) (run k c (X ||| t.1.bit) M) false = true := hr
    rw [Bool.cond_false_right, Bool.and_eq_true] at hr'
    refine run_spec hx hc k c _ M h1 (hX.lor (neg_bit t fun hap => h x hx hc fun e he hb => ?_)) hM hr'.2
    exact (hM.lor (pos_bit t hap)) e he (land_eq hr'.1 _ hb)

/-- correctness of the checker -/
theorem valid_of_chk (L : List GTr) (q : Pf) (m : ℕ) (h : chk L q m = true) : Valid m := by
  intro x hx hc hm
  unfold chk at h
  rw [Bool.cond_false_right, Bool.and_eq_true] at h
  have hL : ∀ L : List GTr, Pos x (L.foldr (fun t a => Nat.lor a t.1.bit) 0) → ∀ t ∈ L, AP x t.1.a t.1.b t.1.c := by
    intro L
    induction L with
    | nil => simp
    | cons t L ih =>
      intro hp s hs
      have hp' : Pos x ((L.foldr (fun t a => Nat.lor a t.1.bit) 0) ||| t.1.bit) := hp
      rcases List.mem_cons.1 hs with rfl | hs
      · obtain ⟨-, -, -, -, -, ⟨e, he, h1, h2, h3, h4⟩, -⟩ := okT_spec s
        have := hp' e he (by rw [Nat.testBit_or, h1, Bool.or_true])
        rwa [h2, h3, h4] at this
      · exact ih (fun e he hb => hp' e he (by rw [Nat.testBit_or, hb, Bool.true_or])) s hs
  have hL := hL L (Nat.eq_of_beq_eq_true h.1 ▸ hm)
  have hsm : ∀ L : List GTr, (∀ t ∈ L, AP x t.1.a t.1.b t.1.c) → Neg x (L.foldr (fun t a => Nat.lor a t.1.sm) 0) := by
    intro L
    induction L with
    | nil => intro _ e _ hb; simp at hb
    | cons t L ih =>
      intro hp
      exact (ih fun s hs => hp s (List.mem_cons_of_mem _ hs)).lor (neg_sm hx t (hp t List.mem_cons_self))
  refine run_spec hx hc q _ _ m ?_ (hsm L hL) hm h.2
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
  exact enc_pair t (hL t ht)

end
end G201
