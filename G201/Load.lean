module

public import G201.Tree
public meta import Lean.Elab.Command
public meta import G201.Data

@[expose] public section

/-! Subsets, mirror images, and the command that turns the search output into theorems.
The command only builds proof terms: every one of them is checked by the kernel. -/
namespace G201
open Finset

lemma full_ok : ∀ e ∈ tris, full.testBit e.i = true := by decide +kernel
lemma incs_ok : ∀ p ∈ (List.range pts).zip incs, ∀ e ∈ tris, p.2.testBit e.i = true →
    e.a = p.1 ∨ e.b = p.1 ∨ e.c = p.1 := by decide +kernel
lemma tris_all : ∀ c < pts, ∀ b < c, ∀ a < b, ∃ e ∈ tris, e.a = a ∧ e.b = b ∧ e.c = c := by decide +kernel

/-- the points of `P` are `sz` many and `s` contains all their triples -/
def chkS (P s : ℕ) : Bool :=
  Nat.beq ((List.range pts).filter fun i => P.testBit i).length sz &&
  Nat.beq (((List.range pts).zip incs).foldr (fun p a => bif P.testBit p.1 then a else Nat.lor a p.2) s) full

lemma hit_of (P s : ℕ) (h : chkS P s = true) : Hit s := by
  intro x _ hc hn
  rw [chkS, Bool.and_eq_true] at h
  obtain ⟨a, ha, b, hb, c, hcc, hab, hbc, hap⟩ := hc ((range pts).filter fun i => P.testBit i)
    (filter_subset _ _) (Nat.eq_of_beq_eq_true h.1)
  simp only [mem_filter, mem_range] at ha hb hcc
  obtain ⟨e, he, rfl, rfl, rfl⟩ := tris_all c hcc.1 b hbc a hab
  have key : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.2.testBit e.i = true → e.a = p.1 ∨ e.b = p.1 ∨ e.c = p.1) →
      (l.foldr (fun p a => bif P.testBit p.1 then a else Nat.lor a p.2) s).testBit e.i = true →
      s.testBit e.i = true := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons p l ih =>
      intro h1 h2
      have ih := ih fun q hq => h1 q (List.mem_cons_of_mem _ hq)
      rw [List.foldr_cons] at h2
      cases hp : P.testBit p.1
      · rw [hp, Bool.cond_false] at h2
        have h2' : (_ ||| p.2).testBit e.i = true := h2
        rw [Nat.testBit_or, Bool.or_eq_true] at h2'
        rcases h2' with h2' | h2'
        · exact ih h2'
        · rcases h1 p List.mem_cons_self h2' with h | h | h <;> simp_all
      · rw [hp, Bool.cond_true] at h2; exact ih h2
  exact hn e he (key _ (fun p hp => incs_ok p hp e he) (by rw [Nat.eq_of_beq_eq_true h.2]; exact full_ok e he)) hap

/-- `x` read backwards -/
def flip (x : ℕ → ℤ) (i : ℕ) : ℤ := if i < pts then -x (pts - 1 - i) else -x 0 + (i + 1 - pts)

lemma flip_mono {x : ℕ → ℤ} (hx : StrictMono x) : StrictMono (flip x) := by
  intro i j hij
  unfold flip
  split_ifs with h1 h2
  · have := hx (show pts - 1 - j < pts - 1 - i by omega); omega
  · have := hx.monotone (Nat.zero_le (pts - 1 - i)); omega
  · omega
  · omega

lemma flip_AP {x : ℕ → ℤ} {a b c a' b' c' : ℕ} (h1 : a' + c + 1 = pts) (h2 : b' + b + 1 = pts) (h3 : c' + a + 1 = pts)
    (h : AP x a' b' c') : AP (flip x) a b c := by
  unfold AP flip at *
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), show pts - 1 - a = c' by omega,
    show pts - 1 - b = b' by omega, show pts - 1 - c = a' by omega]
  omega

lemma flip_cov {x : ℕ → ℤ} (hc : Cov x) : Cov (flip x) := by
  intro S hS hs
  have hlt : ∀ i ∈ S, i < pts := fun i hi => mem_range.1 (hS hi)
  obtain ⟨a, ha, b, hb, c, hcc, hab, hbc, h⟩ := hc (S.image fun i => pts - 1 - i)
    (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
      have := hlt i hi; rw [mem_range]; omega)
    (by rw [card_image_of_injOn, hs]
        intro i hi j hj hij
        have := hlt i hi; have := hlt j hj; dsimp at hij; omega)
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hb
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hcc
  have := hlt i hi; have := hlt j hj; have := hlt k hk
  exact ⟨k, hk, j, hj, i, hi, by omega, by omega, flip_AP (by omega) (by omega) (by omega) h⟩

def chkM (L : List (GTr × GTr)) (m m' : ℕ) : Bool :=
  Nat.beq m (L.foldr (fun t a => Nat.lor a t.1.1.bit) 0) && (Nat.beq m' (L.foldr (fun t a => Nat.lor a t.2.1.bit) 0) &&
  L.all fun t => Nat.beq (t.2.1.a + t.1.1.c + 1) pts && (Nat.beq (t.2.1.b + t.1.1.b + 1) pts &&
    Nat.beq (t.2.1.c + t.1.1.a + 1) pts))

lemma valid_flip (L : List (GTr × GTr)) (m m' : ℕ) (hv : Valid m) (h : chkM L m m' = true) : Valid m' := by
  intro x hx hc hp
  simp only [chkM, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine hv (flip x) (flip_mono hx) (flip_cov hc) ?_
  rw [Nat.eq_of_beq_eq_true h1]
  rw [Nat.eq_of_beq_eq_true h2] at hp
  clear h1 h2
  induction L with
  | nil => intro _ _ hb; simp at hb
  | cons t L ih =>
    have hp' : Pos x ((L.foldr (fun t a => Nat.lor a t.2.1.bit) 0) ||| t.2.1.bit) := hp
    refine Pos.lor (ih (fun e he hb => hp' e he (by rw [Nat.testBit_or, hb, Bool.true_or]))
      fun s hs => h3 s (List.mem_cons_of_mem _ hs)) (pos_bit _ ?_)
    obtain ⟨-, -, -, -, -, ⟨e, he, i1, i2, i3, i4⟩, -⟩ := okT_spec t.2
    have := hp' e he (by rw [Nat.testBit_or, i1, Bool.or_true])
    rw [i2, i3, i4] at this
    obtain ⟨j1, j2, j3⟩ := h3 t List.mem_cons_self
    exact flip_AP (Nat.eq_of_beq_eq_true j1) (Nat.eq_of_beq_eq_true j2) (Nat.eq_of_beq_eq_true j3) this

end G201

end

public meta section

namespace G201.Load
open Lean Elab Command

def gname (i : Nat) : Name := .str `G201 s!"G{i}"
def hname (i : Nat) : Name := .str `G201 s!"h{i}"
def vname (i : Nat) : Name := .str `G201 s!"v{i}"
def wname (i : Nat) : Name := .str `G201 s!"w{i}"
def gtr : Expr := mkConst ``GTr
def rfl' : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)

def addThm (n : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type, value })

/-- the triples of a clause are read back from its name table -/
initialize clauseExt : SimplePersistentEnvExtension (Nat × List Nat) (Std.HashMap Nat (List Nat)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m p => m.insert p.1 p.2
    addImportedFn := fun a => a.foldl (fun m b => b.foldl (fun m p => m.insert p.1 p.2) m) {} }

def mask (l : List Nat) : Nat := l.foldr (fun i a => a ||| (1 <<< i)) 0

structure St where
  toks : Array String
  pos : Nat := 0
  certs : Std.HashMap String Expr := {}

def lit (n : Nat) : Expr := .lit (.natVal n)

/-- multipliers: `0` skip, `(y)` positive, `[y]` negative -/
def coList : List Char → Nat → Expr
  | [], _ => mkConst ``Co.nil
  | '0' :: l, 0 => mkApp (mkConst ``Co.z) (coList l 0)
  | ')' :: l, n => mkApp2 (mkConst ``Co.p) (lit n) (coList l 0)
  | ']' :: l, n => mkApp2 (mkConst ``Co.n) (lit n) (coList l 0)
  | c :: l, n => coList l (if c.isDigit then 10 * n + (c.toNat - 48) else n)

def mirrorIx (i : Nat) : Nat := 
  let t := tris.toArray[i]!
  let n := pts - 1
  (tris.find? fun e => e.a == n - t.c && e.b == n - t.b && e.c == n - t.a).get!.i

def mirrors : Array Nat := (Array.range tris.length).map mirrorIx

/-- the clause `k`, or its mirror image -/
def clause (k : Nat) (flip : Bool) : CoreM (Nat × Expr) := do
  let some l := (clauseExt.getState (← getEnv)).get? k | throwError "clause {k} unknown"
  let m := mask l
  if !flip then return (m, mkConst (vname k))
  let l' := l.map (mirrors[·]!)
  let m' := mask l'
  unless (← getEnv).contains (wname k) do
    let pr := mkApp2 (mkConst ``Prod [0, 0]) gtr gtr
    let L := (l.zip l').foldr (fun (i, j) e => mkApp3 (mkConst ``List.cons [0]) pr
      (mkApp4 (mkConst ``Prod.mk [0, 0]) gtr gtr (mkConst (gname i)) (mkConst (gname j))) e) (mkApp (mkConst ``List.nil [0]) pr)
    addThm (wname k) (mkApp (mkConst ``Valid) (lit m')) (mkApp5 (mkConst ``valid_flip) L (lit m) (lit m') (mkConst (vname k)) rfl')
  return (m', mkConst (wname k))

partial def build : StateRefT St CoreM Expr := do
  let s ← get
  let some w := s.toks[s.pos]? | throwError "unexpected end"
  set { s with pos := s.pos + 1 }
  let body := (w.drop 1).toString
  let nat (s : String) : CoreM Nat := match s.toNat? with | some n => pure n | none => throwError "bad number {s}"
  match w.front with
  | 'l' =>
    let i ← nat body
    let some c := (← getEnv).find? (hname i) | throwError "subset {i}"
    return mkApp2 (mkConst ``Pf.l) c.type.appArg! (mkConst (hname i))
  | 'b' =>
    let i ← nat body
    let L ← build
    let R ← build
    return mkApp3 (mkConst ``Pf.b) (mkConst (gname i)) L R
  | ch =>
    let x :: y :: more := body.splitOn "." | throwError "bad token {w}"
    let i ← nat x
    let g := mkConst (gname i)
    if ch == 'u' || ch == 'v' then
      let (m, e) ← clause (← nat y) (ch == 'v')
      let k ← build
      return mkApp4 (mkConst ``Pf.u) g (lit m) e k
    let rest := more.headD ""
    let c ← match (← get).certs.get? rest with
      | some c => pure c
      | none => do let c := coList rest.toList 0; modify fun s => { s with certs := s.certs.insert rest c }; pure c
    let k ← build
    return mkApp4 (mkConst (if ch == 'p' then ``Pf.p else ``Pf.n)) g (lit (← nat y)) c k

elab "load_triples" : command => liftCoreM do
  for e in tris do
    let t := mkConst (.str `G201 s!"T{e.i}")
    let pf ← Meta.MetaM.run' do
      let p ← Meta.mkEq (mkApp (mkConst ``okT) t) (mkConst ``true)
      return (p, rfl')
    addThm (.str `G201 s!"okT{e.i}") pf.1 pf.2
    let p := .lam `T (mkConst ``Tr) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst ``okT) (.bvar 0)) (mkConst ``true)) .default
    addDecl (.defnDecl (mkDefinitionValEx (gname e.i) [] gtr
      (mkApp4 (mkConst ``Subtype.mk [1]) (mkConst ``Tr) p t (mkConst (.str `G201 s!"okT{e.i}")))
      (.regular 1) DefinitionSafety.safe [gname e.i])) (forceExpose := true)

elab "load_subsets " f:str : command => liftCoreM do
  let mut i := 0
  for l in f.getString.splitOn "\n" do
    if let [a, b] := (l.trimAscii.toString).splitOn " " then
      let (some a, some b) := (a.toNat?, b.toNat?) | throwError "bad line {l}"
      addThm (hname i) (mkApp (mkConst ``Hit) (lit b)) (mkApp3 (mkConst ``hit_of) (lit a) (lit b) rfl')
      i := i + 1

elab "load_clauses " f:str : command => liftCoreM do
  let mut certs : Std.HashMap String Expr := {}
  for l in f.getString.splitOn "\n" do
    if l.startsWith "C" then
      let toks := ((l.splitOn " ").filter (· ≠ "")).toArray
      let some k := (toks[0]!.drop 1).toString.toNat? | throwError "bad line"
      let mut p := 1
      let mut L := []
      while toks[p]! ≠ ";" do
        let some t := (toks[p]!.drop 1).toString.toNat? | throwError "bad triple"
        L := t :: L
        p := p + 1
      let (q, s) ← build.run { toks, pos := p + 1, certs }
      certs := s.certs
      unless s.pos == toks.size do throwError "clause {k}: {s.pos} of {toks.size} tokens used"
      let m := lit (mask L)
      let LL := L.foldr (fun i e => mkApp3 (mkConst ``List.cons [0]) gtr (mkConst (gname i)) e) (mkApp (mkConst ``List.nil [0]) gtr)
      addThm (vname k) (mkApp (mkConst ``Valid) m) (mkApp4 (mkConst ``valid_of_chk) LL q m rfl')
      modifyEnv (clauseExt.addEntry · (k, L))

end G201.Load
