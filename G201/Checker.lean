module


@[expose] public section

/-! Checker for Erdős 201: every `N` increasing integers contain `sz` of them with no 3-term progression.
Plain computation on numbers; `Sound` proves that it is right. -/
namespace G201

/-- triple number `i` is `(a, b, c)` -/
structure Ent where
  (i a b c : Nat)
deriving Inhabited

/-- A triple `a < b < c` with the numbers the checker needs. `w` has 14 lanes of 16 bits: lane `j < 13` is one plus the
coefficient of the gap `x (j+1) - x j` in `2 x_b - x_a - x_c`, lane 13 is 1; `w'` is the same for the negative.
`up`, `dn`, `sm` are the triples whose sign follows from `>= 0`, `<= 0`, `= 0` by monotonicity. -/
structure Tr where
  (a b c bit w w' up dn sm : Nat)

/-- multipliers for the known progressions, most recent first -/
inductive Co where
  | nil : Co
  | z : Co → Co
  | p : Nat → Co → Co
  | n : Nat → Co → Co

/-- lanes of the combination, added to `acc` -/
noncomputable def ev : Co → List (Nat × Nat) → Nat → Nat :=
  fun co => Co.rec (motive := fun _ => List (Nat × Nat) → Nat → Nat)
    (fun _ acc => acc)
    (fun _ ih l acc => List.rec (motive := fun _ => Nat) 0 (fun _ l' _ => ih l' acc) l)
    (fun y _ ih l acc => List.rec (motive := fun _ => Nat) 0 (fun e l' _ => ih l' (Nat.add acc (Nat.mul y e.1))) l)
    (fun y _ ih l acc => List.rec (motive := fun _ => Nat) 0 (fun e l' _ => ih l' (Nat.add acc (Nat.mul y e.2))) l) co

def one14 : Nat := 411382416527819330047562601465165646961732576829794346244046849
def hi13 : Nat := 205691208263909665023781300732582823480866288414897173122023424

/-- every lane is at least the lane 13, and not all are equal -/
def fin (acc : Nat) : Bool :=
  (fun s => (fun r => cond (Nat.ble s 16383) (cond (Nat.beq (Nat.land r hi13) 0) (Nat.blt 0 r) false) false)
    (Nat.sub acc (Nat.mul s one14))) (Nat.shiftRight acc 208)

end G201
