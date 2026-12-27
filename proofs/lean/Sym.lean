import Bir
import Lean
/-!
# Running straight-line code on symbols

`runs` executes a list of operations on symbolic values and collects the conditions under which
nothing goes wrong. It is an ordinary function on data, so Lean's kernel runs it on real compiled
code. `runs_sound` says its answer is right. Nothing here is trusted: a mistake in `run1` would make
`runs_sound` unprovable.
-/
namespace Sym
open Bir

inductive E where
  | lit (n : Nat) | atom (k : Nat) | len (d : Nat)
  | add (a b : E) | xor (a b : E) | and (a b : E) | shr (a : E) (n : Nat)
  | tab (c r : Nat) (x : E)
  | byte (d : Nat) (x : E) | word (d : Nat) (x : E)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive S where
  | unit | bool (b : Bool) | int (e : E) | lt (a b : E) | le (a b : E)
  | data (d : Nat) | sub (d : Nat) (lo hi : E) | table (c : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Q where
  | lt (a b : E) | le (a b : E)
  /-- Calling `f` returns the number `atom k` stands for. -/
  | returns (f : Nat) (args : List S) (k : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

/-- What the symbols stand for. `rows c` is constant table `c`. -/
structure Ctx where
  atoms : Nat → Nat
  data : Nat → List Nat
  rows : Nat → List (List Nat)

def word (d : List Nat) (i : Nat) : Nat :=
  d.getD i 0 + 256 * (d.getD (i + 1) 0 + 256 * (d.getD (i + 2) 0 + 256 * (d.getD (i + 3) 0 + 256 * 0)))

def E.den (g : Ctx) : E → Nat
  | .lit n => n
  | .atom k => g.atoms k
  | .len d => (g.data d).length
  | .add a b => a.den g + b.den g
  | .xor a b => a.den g ^^^ b.den g
  | .and a b => a.den g &&& b.den g
  | .shr a n => a.den g >>> n
  | .tab c r x => ((g.rows c).getD r []).getD (x.den g) 0
  | .byte d x => (g.data d).getD (x.den g) 0
  | .word d x => Sym.word (g.data d) (x.den g)

def S.den (g : Ctx) : S → Val
  | .unit => .unit
  | .bool b => .bool b
  | .int e => .int (e.den g)
  | .lt a b => .bool (decide (a.den g < b.den g))
  | .le a b => .bool (decide (a.den g ≤ b.den g))
  | .data d => ints (g.data d)
  | .sub d lo hi => ints (((g.data d).drop (lo.den g)).take (hi.den g - lo.den g))
  | .table c => .seq ((g.rows c).map ints)

def Q.den (e : Env) (g : Ctx) : Q → Prop
  | .lt a b => a.den g < b.den g
  | .le a b => a.den g ≤ b.den g
  | .returns f args k => e.call f (args.map (S.den g)) = .ok (.int (g.atoms k))

def all (e : Env) (g : Ctx) : List Q → Prop
  | [] => True
  | q :: qs => q.den e g ∧ all e g qs

abbrev Map := List (Nat × Option S)

def look : Map → Nat → Option S
  | [], _ => none
  | (k, v) :: rest, i => if i = k then v else look rest i

structure F where
  regs : Map
  slots : Map
  deriving Repr, DecidableEq, Lean.ToExpr

def F.reg (s : F) (r : Nat) (v : S) : F := { s with regs := (r, some v) :: s.regs }

def bin (w : Nat) (op : BinOp) (a b : E) : Option (S × List Q) :=
  match op with
  | .xor => some (.int (.xor a b), [])
  | .and => some (.int (.and a b), [])
  | .addNoWrap => some (.int (.add a b), [.lt (.add a b) (.lit (2 ^ w))])
  | .shrInRange => match b with
    | .lit n => if n < w then some (.int (.shr a n), []) else none
    | _ => none
  | .shrWrap => match b with
    | .lit n => some (.int (.shr a (n % w)), [])
    | _ => none
  | .lt => some (.lt a b, [])
  | .le => some (.le a b, [])
  | .ge => some (.le b a, [])
  | _ => none

def args1 (s : F) : List Arg → Option (List S)
  | [] => some []
  | .reg r :: rest =>
    match look s.regs r, args1 s rest with | some v, some vs => some (v :: vs) | _, _ => none
  | .place k [] :: rest =>
    match look s.slots k, args1 s rest with | some v, some vs => some (v :: vs) | _, _ => none
  | .place _ (_ :: _) :: _ => none

/-- The number a call returns is named by the register it goes to. -/
def result (d : Nat) : Nat := 1000 + d

/-- `shape c` is how many 256-entry rows constant `c` has. -/
def run1 (shape : Nat → Nat) (s : F) : Op → Option (F × List Q)
  | .const d .unit => some (s.reg d .unit, [])
  | .const d (.bool b) => some (s.reg d (.bool b), [])
  | .const d (.int n) => some (s.reg d (.int (.lit n)), [])
  | .loadConst d k => if shape k = 0 then none else some (s.reg d (.table k), [])
  | .binary d (.int false w) op a b =>
    match look s.regs a, look s.regs b with
    | some (.int x), some (.int y) =>
      match bin w op x y with
      | some (v, qs) => some (s.reg d v, qs)
      | none => none
    | _, _ => none
  | .cast d (.int false _) (.int _ _) .zext r =>
    match look s.regs r with
    | some (.int x) => some (s.reg d (.int x), [])
    | _ => none
  | .loadPlace d k [] =>
    match look s.slots k with
    | some v => some (s.reg d v, [])
    | _ => none
  | .loadPlace d k [.index r .proved] =>
    match look s.slots k, look s.regs r with
    | some (.data v), some (.int x) => some (s.reg d (.int (.byte v x)), [.lt x (.len v)])
    | _, _ => none
  | .loadPlace d k [.index r .proved, .index r' .proved] =>
    match look s.slots k, look s.regs r, look s.regs r' with
    | some (.table c), some (.int (.lit n)), some (.int x) =>
      if n < shape c then some (s.reg d (.int (.tab c n x)), [.lt x (.lit 256)]) else none
    | _, _, _ => none
  | .storePlace k [] r =>
    match look s.regs r with
    | some v => some ({ s with slots := (k, some v) :: s.slots }, [])
    | _ => none
  | .takeSlot d k =>
    match look s.slots k with
    | some v => some ({ regs := (d, some v) :: s.regs, slots := (k, none) :: s.slots }, [])
    | _ => none
  | .loadLe d 4 r i .proved =>
    match look s.regs r, look s.regs i with
    | some (.data v), some (.int x) => some (s.reg d (.int (.word v x)), [.le (.add x (.lit 4)) (.len v)])
    | _, _ => none
  | .sliceLen d k [] =>
    match look s.slots k with
    | some (.data v) => some (s.reg d (.int (.len v)), [])
    | _ => none
  | .sliceSub d r lo hi .proved =>
    match look s.regs r, look s.regs lo, look s.regs hi with
    | some (.data v), some (.int x), some (.int y) => some (s.reg d (.sub v x y), [.le x y, .le y (.len v)])
    | _, _, _ => none
  | .call d f args =>
    match args1 s args with
    | some vs => some (s.reg d (.int (.atom (result d))), [.returns f vs (result d)])
    | _ => none
  | _ => none

def runs (shape : Nat → Nat) (s : F) : List Op → Option (F × List Q)
  | [] => some (s, [])
  | op :: rest =>
    match run1 shape s op with
    | none => none
    | some (s', qs) =>
      match runs shape s' rest with
      | none => none
      | some (s'', qs') => some (s'', qs ++ qs')

/-- `s` holds at least what `m` says, and may hold more. -/
def Has (g : Ctx) (f : Nat → Option Val) (m : Map) : Prop :=
  ∀ k v, look m k = some v → f k = some (v.den g)

def Fits (g : Ctx) (s : Frame) (m : F) : Prop := Has g s.regs m.regs ∧ Has g s.slots m.slots

/-- The constants are the tables the symbols name. -/
def Tables (e : Env) (g : Ctx) (shape : Nat → Nat) : Prop :=
  ∀ c, shape c ≠ 0 → e.consts[c]? = some (.seq ((g.rows c).map ints)) ∧
    (g.rows c).length = shape c ∧ ∀ r ∈ g.rows c, r.length = 256

theorem Has.set {g f m} (h : Has g f m) (k : Nat) (v : S) :
    Has g (Bir.set f k (some (v.den g))) ((k, some v) :: m) := by
  intro i w
  simp only [look, Bir.set]
  split
  · intro e; cases e; rfl
  · exact h i w

theorem Has.unset {g f m} (h : Has g f m) (k : Nat) : Has g (Bir.set f k none) ((k, none) :: m) := by
  intro i w
  simp only [look, Bir.set]
  split
  · intro e; cases e
  · exact h i w

theorem Fits.reg {g s m} (h : Fits g s m) (r : Nat) (v : S) : Fits g (s.setReg r (v.den g)) (m.reg r v) :=
  ⟨h.1.set r v, h.2⟩

theorem all_append (e : Env) (g : Ctx) (a b : List Q) : all e g (a ++ b) ↔ all e g a ∧ all e g b := by
  induction a with
  | nil => simp [all]
  | cons q qs ih => simp [all, ih, and_assoc]

@[simp] theorem bind_ok (a : α) (f : α → Res β) : ((Res.ok a : Res α) >>= f) = f a := rfl

theorem reg_of {g s m r v} (h : Fits g s m) (e : look m.regs r = some v) : s.reg r = .ok (v.den g) := by
  simp [Frame.reg, h.1 r v e]
theorem slot_of {g s m r v} (h : Fits g s m) (e : look m.slots r = some v) : s.slot r = .ok (v.den g) := by
  simp [Frame.slot, h.2 r v e]

theorem item_ints (ns : List Nat) (i : Nat) (b : Bounds) (h : i < ns.length) :
    item (ns.map .int) i b = .ok (.int (ns.getD i 0)) := by
  simp [item, need, h, List.getD_eq_getElem?_getD]

theorem item_rows (rs : List (List Nat)) (i : Nat) (b : Bounds) (h : i < rs.length) :
    item (rs.map ints) i b = .ok (ints (rs.getD i [])) := by
  simp [item, need, h, List.getD_eq_getElem?_getD]

theorem littleEndian_word (d : List Nat) (i : Nat) (h : i + 4 ≤ d.length) :
    littleEndian (d.map .int) i 4 = .ok (word d i) := by
  simp only [littleEndian, item_ints d i _ (by omega), item_ints d (i + 1) _ (by omega),
    item_ints d (i + 1 + 1) _ (by omega), item_ints d (i + 1 + 1 + 1) _ (by omega), asInt, bind_ok]
  rfl

theorem bin_sound {env g w op a b v qs} (h : bin w op a b = some (v, qs)) (hq : all env g qs) :
    binary (.int false w) op (.int (a.den g)) (.int (b.den g)) = .ok (v.den g) := by
  cases op <;> simp only [bin, reduceCtorEq] at h
  case addNoWrap =>
    cases h; simp only [all, Q.den, E.den, and_true] at hq
    simp [binary, asInt, compare?, arith, guardOr, hq, S.den, E.den]
  case shrInRange =>
    split at h
    · split at h
      · cases h; simp_all [binary, asInt, compare?, arith, guardOr, S.den, E.den]
      · cases h
    · cases h
  case shrWrap =>
    split at h
    · cases h; simp [binary, asInt, compare?, arith, S.den, E.den]
    · cases h
  all_goals (cases h; simp [binary, asInt, compare?, arith, S.den, E.den])

theorem args1_sound {g s m} (hs : Fits g s m) (args : List Arg) : ∀ {vs}, args1 m args = some vs →
    argVals s args = .ok (vs.map (S.den g)) := by
  induction args with
  | nil => intro vs h; cases h; rfl
  | cons a rest ih =>
    intro vs h
    cases a with
    | reg r =>
      simp only [args1] at h
      split at h
      · rename_i e1 e2; cases h; simp only [argVals, argVal, reg_of hs e1, ih e2, bind_ok, List.map_cons]
      · cases h
    | place k path =>
      cases path with
      | nil =>
        simp only [args1] at h
        split at h
        · rename_i e1 e2; cases h
          simp only [argVals, argVal, readPlace, slot_of hs e1, follow, ih e2, bind_ok, List.map_cons]
        · cases h
      | cons _ _ => simp only [args1] at h; cases h

theorem run1_sound {env g shape s m op m' qs} (ht : Tables env g shape) (hs : Fits g s m)
    (h : run1 shape m op = some (m', qs)) (hq : all env g qs) :
    ∃ s', step env s op = .ok s' ∧ Fits g s' m' := by
  unfold run1 at h
  split at h
  case h_1 => cases h; exact ⟨_, rfl, hs.reg _ .unit⟩
  case h_2 b => cases h; exact ⟨_, rfl, hs.reg _ (.bool b)⟩
  case h_3 n => cases h; exact ⟨_, rfl, hs.reg _ (.int (.lit n))⟩
  case h_4 d k =>
    split at h
    · cases h
    · rename_i hk; cases h
      refine ⟨_, ?_, hs.reg _ (.table k)⟩
      simp only [step, (ht k hk).1]; rfl
  case h_5 =>
    split at h
    · rename_i x y e1 e2
      split at h
      · rename_i v qs' e3; cases h
        refine ⟨_, ?_, hs.reg _ v⟩
        simp only [step, reg_of hs e1, reg_of hs e2, bind_ok, S.den, bin_sound e3 hq]
      · cases h
    · cases h
  case h_6 =>
    split at h
    · rename_i x e1; cases h
      refine ⟨_, ?_, hs.reg _ (.int x)⟩
      simp only [step, reg_of hs e1, bind_ok, S.den, castVal, asInt]
    · cases h
  case h_7 =>
    split at h
    · rename_i v e1; cases h
      refine ⟨_, ?_, hs.reg _ v⟩
      simp only [step, readPlace, slot_of hs e1, bind_ok, follow]
    · cases h
  case h_8 =>
    split at h
    · rename_i v x e1 e2; cases h
      simp only [all, Q.den, E.den, and_true] at hq
      refine ⟨_, ?_, hs.reg _ (.int (.byte v x))⟩
      simp only [step, readPlace, slot_of hs e1, reg_of hs e2, bind_ok, follow, S.den, ints, asInt, asSeq, item_ints _ _ _ hq, E.den]
    · cases h
  case h_9 =>
    split at h
    · rename_i c n x e1 e2 e3
      split at h
      · rename_i hn; cases h
        simp only [all, Q.den, E.den, and_true] at hq
        obtain ⟨_, hl, hr⟩ := ht c (by omega)
        refine ⟨_, ?_, hs.reg _ (.int (.tab c n x))⟩
        have hm : (g.rows c).getD n [] ∈ g.rows c := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
        have hx : x.den g < ((g.rows c).getD n []).length := by rw [hr _ hm]; exact hq
        simp only [step, readPlace, slot_of hs e1, reg_of hs e2, reg_of hs e3, bind_ok, follow, S.den, asInt, asSeq, E.den,
          item_rows (g.rows c) n _ (by omega)]
        simp only [ints, bind_ok, item_ints _ _ _ hx]
      · cases h
    · cases h
  case h_10 =>
    split at h
    · rename_i v e1; cases h
      exact ⟨s.setSlot _ (v.den g), by simp only [step, reg_of hs e1, bind_ok], hs.1, hs.2.set _ v⟩
    · cases h
  case h_11 d k =>
    split at h
    · rename_i v e1; cases h
      exact ⟨({ s with slots := Bir.set s.slots k none } : Frame).setReg d (v.den g), by simp only [step, slot_of hs e1, bind_ok], hs.1.set _ v, hs.2.unset _⟩
    · cases h
  case h_12 =>
    split at h
    · rename_i v x e1 e2; cases h
      simp only [all, Q.den, E.den, and_true] at hq
      refine ⟨_, ?_, hs.reg _ (.int (.word v x))⟩
      simp only [step, reg_of hs e1, reg_of hs e2, bind_ok, S.den, ints, asSeq, asInt, need, List.length_map, hq, decide_true, if_true,
        littleEndian_word _ _ hq, E.den]
    · cases h
  case h_13 =>
    split at h
    · rename_i v e1; cases h
      refine ⟨_, ?_, hs.reg _ (.int (.len v))⟩
      simp only [step, readPlace, slot_of hs e1, bind_ok, follow, S.den, ints, asSeq, List.length_map, E.den]
    · cases h
  case h_14 =>
    split at h
    · rename_i v x y e1 e2 e3; cases h
      simp only [all, Q.den, E.den, and_true] at hq
      refine ⟨_, ?_, hs.reg _ (.sub v x y)⟩
      simp only [step, reg_of hs e1, reg_of hs e2, reg_of hs e3, bind_ok, S.den, ints, asSeq, asInt, need, List.length_map, hq,
        decide_true, Bool.and_self, if_true, List.map_drop, List.map_take]
    · cases h
  case h_15 d f args =>
    split at h
    · rename_i vs e1; cases h
      simp only [all, Q.den, and_true] at hq
      refine ⟨_, ?_, hs.reg _ (.int (.atom (result d)))⟩
      simp only [step, args1_sound hs args e1, bind_ok, hq, S.den, E.den]
    · cases h
  case h_16 => cases h

/-- What the symbolic run says, the real run does. -/
theorem runs_sound {env g shape} (ht : Tables env g shape) (ops : List Op) : ∀ {s m m' qs}, Fits g s m →
    runs shape m ops = some (m', qs) → all env g qs → ∃ s', steps env s ops = .ok s' ∧ Fits g s' m' := by
  induction ops with
  | nil => intro s m m' qs hs h _; cases h; exact ⟨s, rfl, hs⟩
  | cons op rest ih =>
    intro s m m' qs hs h hq
    simp only [runs] at h
    split at h
    · cases h
    · rename_i m1 q1 e1
      split at h
      · cases h
      · rename_i m2 q2 e2
        cases h
        rw [all_append] at hq
        obtain ⟨s1, r1, f1⟩ := run1_sound ht hs e1 hq.1
        obtain ⟨s2, r2, f2⟩ := ih f1 e2 hq.2
        exact ⟨s2, by simp only [steps, r1, bind_ok, r2], f2⟩

/-- Two halves of a block, one after the other. -/
theorem steps_append (e : Env) (a b : List Op) (s : Frame) :
    steps e s (a ++ b) = (steps e s a >>= fun s' => steps e s' b) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, steps]
    cases step e s op <;> first | rfl | exact ih _

theorem Has.nil {g f} : Has g f [] := by intro k v h; cases h
theorem Has.cons {g f m k v} (h : f k = some (v.den g)) (hm : Has g f m) : Has g f ((k, some v) :: m) := by
  intro i w
  simp only [look]
  split
  · rename_i e; intro e'; cases e'; subst e; exact h
  · exact hm i w

/-- Everything `m` says under `g'` is what `m'` says under `g`. -/
def Agree (g g' : Ctx) (m' : Map) : Map → Prop
  | [] => True
  | (_, none) :: more => Agree g g' m' more
  | (k, some v) :: more => (∃ w, look m' k = some w ∧ w.den g = v.den g') ∧ Agree g g' m' more

theorem Has.again {g g' f m m'} (h : Has g f m') (a : Agree g g' m' m) : Has g' f m := by
  induction m with
  | nil => exact .nil
  | cons p more ih =>
    obtain ⟨k, v⟩ := p
    cases v with
    | none =>
      intro i w; simp only [look]; split
      · intro e; cases e
      · exact ih a i w
    | some v =>
      obtain ⟨⟨w, e, d⟩, a⟩ := a
      exact .cons (d ▸ h k w e) (ih a)

def opsOf (f : Fn) (b : Nat) : List Op := match f.block? b with | some k => k.ops | none => []

/-- The rest of a run once a block has ended in `s`. -/
def rest (p : Program) (os fuel : Nat) (f : Fn) (s : Frame) (t : Term) : Res Val :=
  (leave s t).bind fun
    | .goto b' => runFrom p os fuel f s b'
    | .done v => .ok v

theorem runFrom_steps {p : Program} {os fuel : Nat} {f : Fn} {b : Nat} {t : Term} {s s' : Frame}
    (hb : f.block? b = some ⟨b, opsOf f b, t⟩)
    (h : steps ⟨p.consts, os, p.run os fuel⟩ s (opsOf f b) = .ok s') :
    runFrom p os (fuel + 1) f s b = rest p os fuel f s' t := by
  rw [runFrom, hb]
  show (steps ⟨p.consts, os, p.run os fuel⟩ s (opsOf f b)).bind _ = _
  rw [h]; rfl

/-- Runs one block on symbols, inside a real run. -/
theorem block {p : Program} {os fuel : Nat} {f : Fn} {b : Nat} {t : Term} {s : Frame} {g : Ctx}
    {shape : Nat → Nat} {m m' : F} {qs : List Q}
    (ht : Tables ⟨p.consts, os, p.run os fuel⟩ g shape)
    (hb : f.block? b = some ⟨b, opsOf f b, t⟩) (hr : runs shape m (opsOf f b) = some (m', qs))
    (hs : Fits g s m) (hq : all ⟨p.consts, os, p.run os fuel⟩ g qs) :
    ∃ s', Fits g s' m' ∧ runFrom p os (fuel + 1) f s b = rest p os fuel f s' t := by
  obtain ⟨s', h, hf⟩ := runs_sound ht _ hs hr hq
  exact ⟨s', hf, runFrom_steps hb h⟩

theorem rest_jump (p : Program) (os fuel : Nat) (f : Fn) (s : Frame) (b : Nat) :
    rest p os fuel f s (.jump b) = runFrom p os fuel f s b := rfl

theorem rest_ret {p : Program} {os fuel : Nat} {f : Fn} {s : Frame} {r : Nat} {v : Val} (h : s.regs r = some v) :
    rest p os fuel f s (.ret r) = .ok v := by
  simp [rest, leave, Frame.reg, h, Res.bind]

theorem rest_yes {p : Program} {os fuel : Nat} {f : Fn} {s : Frame} {c y n : Nat} {q : Prop} [Decidable q]
    (h : s.regs c = some (.bool (decide q))) (hq : q) :
    rest p os fuel f s (.branch c y n) = runFrom p os fuel f s y := by
  simp [rest, leave, Frame.reg, h, asBool, hq, Res.bind]

theorem rest_no {p : Program} {os fuel : Nat} {f : Fn} {s : Frame} {c y n : Nat} {q : Prop} [Decidable q]
    (h : s.regs c = some (.bool (decide q))) (hq : ¬ q) :
    rest p os fuel f s (.branch c y n) = runFrom p os fuel f s n := by
  simp [rest, leave, Frame.reg, h, asBool, hq, Res.bind]

/-- A call's first block. -/
theorem run_enter {p : Program} {os fuel k : Nat} {f : Fn} {args : List Val} {s : Frame} {b : Block} {bs : List Block}
    (hf : p.fn? k = some f) (hr : (f.refused != "") = false) (he : enter .empty f.params args = some s)
    (hb : f.blocks = b :: bs) : p.run os fuel k args = runFrom p os fuel f s b.id := by
  simp only [Program.run, hf, hr, he, hb]; rfl

open Lean Meta Elab Term in
/-- The answer of a symbolic run, worked out while the file is checked and written in its place. It is
a guess that a proof must then confirm. -/
elab "answer% " t:term : term => do
  let ty := toTypeExpr (Option (F × List Q))
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let v ← unsafe evalExpr (Option (F × List Q)) ty (← instantiateMVars e)
  return toExpr v

end Sym
