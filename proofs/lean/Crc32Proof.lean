import Crc32Tables
import Sym
/-! The compiled code itself, block by block, against the maths. -/
namespace Crc32
open Sym Bir Blood.std.hash.crc32

/-- How many rows each constant has. -/
def shape : Nat → Nat | 0 => 8 | 1 => 8 | 2 => 4 | _ => 0

def tables : Nat → List (List Nat)
  | 0 => rowsOf const0 | 1 => rowsOf const1 | 2 => rowsOf const2 | _ => []

def nats (d : List (BitVec 8)) : List Nat := d.map BitVec.toNat

/-- Atoms `as` (a call's result has its own) and byte slices `ds`. -/
def ctx (as : Nat → Nat) (ds : List (List (BitVec 8))) : Ctx :=
  { atoms := as, data := fun k => nats (ds.getD k []), rows := tables }

theorem tables_ok (os : Nat) (call : Nat → List Val → Res Val) (as ds) :
    Tables ⟨program.consts, os, call⟩ (ctx as ds) shape := by
  have len : ∀ n, (row n).length = 256 := by intro n; simp [row]
  intro c hc
  match c with
  | 0 => exact ⟨by rw [consts_eq]; rfl, by simp [ctx, tables, lo_rows, shape], by simp [ctx, tables, lo_rows, len]⟩
  | 1 => exact ⟨by rw [consts_eq]; rfl, by simp [ctx, tables, hi_rows, shape], by simp [ctx, tables, hi_rows, len]⟩
  | 2 => exact ⟨by rw [consts_eq]; rfl, by simp [ctx, tables, shift_rows, shape], by simp [ctx, tables, shift_rows, len]⟩
  | n + 3 => exact absurd rfl hc

/-- The byte at `i`, or 0 past the end. -/
def byteAt (d : List (BitVec 8)) (i : Nat) : BitVec 8 := d.getD i 0#8

theorem nats_at (d : List (BitVec 8)) (i : Nat) : (nats d).getD i 0 = (byteAt d i).toNat := by
  simp only [nats, byteAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases d[i]? <;> rfl

theorem nats_len (d : List (BitVec 8)) : (nats d).length = d.length := by simp [nats]

/-- The four bytes at `i`, as one word. -/
def wordAt (d : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  pack [byteAt d i, byteAt d (i + 1), byteAt d (i + 2), byteAt d (i + 3)]

theorem nats_word (d : List (BitVec 8)) (i : Nat) : word (nats d) i = (wordAt d i).toNat := by
  have p0 := (pack_lt [] (by decide)).2 (byteAt d (i + 3)) (by decide)
  have p1 := (pack_lt [byteAt d (i + 3)] (by simp)).2 (byteAt d (i + 2)) (by simp)
  have p2 := (pack_lt [byteAt d (i + 2), byteAt d (i + 3)] (by simp)).2 (byteAt d (i + 1)) (by simp)
  have p3 := (pack_lt [byteAt d (i + 1), byteAt d (i + 2), byteAt d (i + 3)] (by simp)).2 (byteAt d i) (by simp)
  rw [wordAt, p3, p2, p1, p0]; simp only [word, nats_at]; rfl

/-- The state after the first `i` bytes of `d`, from `c`. -/
def after (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) : BitVec 32 := (d.take i).foldl byteStep c

theorem after_zero (d c) : after d c 0 = c := rfl
theorem after_all (d c) : after d c d.length = d.foldl byteStep c := by simp [after]

theorem after_step (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (h : i < d.length) :
    after d c (i + 1) = byteStep (after d c i) (byteAt d i) := by
  have e : d.take (i + 1) = d.take i ++ [byteAt d i] := by
    rw [List.take_succ_eq_append_getElem h]; simp [byteAt, List.getD_eq_getElem?_getD, h]
  rw [after, e, List.foldl_append]; rfl

theorem after_chunk (d : List (BitVec 8)) (c : BitVec 32) (i n : Nat) (h : i + n ≤ d.length) :
    after d c (i + n) = ((List.range n).map fun k => byteAt d (i + k)).foldl byteStep (after d c i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, after_step _ _ _ (by omega), ih (by omega), List.range_succ, List.map_append, List.foldl_append]; rfl

/-! ## Side conditions -/

theorem and255 (x : Nat) : x &&& 255 < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem byte_lt (d i) : (byteAt d i).toNat < 256 := (byteAt d i).isLt
theorem shr24 (x : BitVec 32) : x.toNat >>> 24 < 256 := by
  have := x.isLt; rw [Nat.shiftRight_eq_div_pow]; omega

/-- A choice of atoms. -/
def pick : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (k, v) :: more, i => if i = k then v else pick more i

/-- Brings a symbolic answer back to numbers and words. -/
macro "back" : tactic => `(tactic|
  simp only [all, Q.den, E.den, S.den, ctx, pick, tables, nats_len, nats_at, nats_word, List.getD_cons_zero, List.getD_cons_succ,
    ← BitVec.toNat_xor, and_true, List.map, Nat.reduceEqDiff,
    Nat.one_ne_zero, Nat.zero_ne_one, if_true, if_false])

macro "side" : tactic => `(tactic|
  (repeat' apply And.intro
   all_goals first | trivial | omega | exact and255 _ | exact byte_lt _ _ | exact shr24 _))

/-- Reads a state that is known under other symbols. -/
macro "same " h:term : tactic => `(tactic|
  (refine ⟨.nil, Has.again ($h).2 ?_⟩
   repeat' first | exact True.intro | refine And.intro (Exists.intro _ (And.intro rfl ?_)) ?_
   all_goals try rfl))

/-- The confirmed answer of a symbolic run. -/
macro "ran " m:term:max f:term:max b:num : term =>
  `((by decide +kernel : runs shape $m (opsOf $f $b) = answer% (runs shape $m (opsOf $f $b))))

/-! ## The two helpers -/

abbrev argsF (n : Nat) (v : Nat → S) : F := ⟨[], (List.range n).reverse.map fun k => (k, some (v k))⟩

theorem step8_code (os fuel : Nat) (lo hi : BitVec 32) :
    program.run os (fuel + 1) 4 [.int lo.toNat, .int hi.toNat] = .ok (.int (zeros 8 lo ^^^ zeros 4 hi).toNat) := by
  have hs : Fits (ctx (pick [(0, lo.toNat), (1, hi.toNat)]) [])
      ((Frame.empty.setSlot 0 (.int lo.toNat)).setSlot 1 (.int hi.toNat)) (argsF 2 fun k => .int (.atom k)) :=
    ⟨.nil, .cons rfl (.cons rfl .nil)⟩
  have hr : runs shape (argsF 2 fun k => .int (.atom k)) (opsOf fn4 0) =
      answer% (runs shape (argsF 2 fun k => .int (.atom k)) (opsOf fn4 0)) := by decide +kernel
  rw [run_enter (f := fn4) rfl rfl rfl rfl]
  show runFrom program os (fuel + 1) fn4 _ 0 = _
  obtain ⟨s', hf, e⟩ := block (p := program) (os := os) (fuel := fuel) (f := fn4) (b := 0) (t := .ret 70)
    (tables_ok _ _ _ _) rfl hr hs (by back; side)
  rw [e, rest_ret (hf.1 70 _ rfl)]
  back
  have a := lookup4_rows 4 lo
  have b := lookup4_rows 0 hi
  simp only [lookup4] at a b
  simp only [lo_rows, List.getD_cons_zero, List.getD_cons_succ]
  rw [BitVec.toNat_xor, ← a, ← b]
  simp only [Nat.xor_assoc]

theorem shift_code (os fuel : Nat) (c : BitVec 32) :
    program.run os (fuel + 1) 6 [.int c.toNat] = .ok (.int (zeros 1024 c).toNat) := by
  have hs : Fits (ctx (pick [(0, c.toNat)]) []) (Frame.empty.setSlot 0 (.int c.toNat)) (argsF 1 fun k => .int (.atom k)) :=
    ⟨.nil, .cons rfl .nil⟩
  have hr : runs shape (argsF 1 fun k => .int (.atom k)) (opsOf fn6 0) =
      answer% (runs shape (argsF 1 fun k => .int (.atom k)) (opsOf fn6 0)) := by decide +kernel
  rw [run_enter (f := fn6) rfl rfl rfl rfl]
  show runFrom program os (fuel + 1) fn6 _ 0 = _
  obtain ⟨s', hf, e⟩ := block (p := program) (os := os) (fuel := fuel) (f := fn6) (b := 0) (t := .ret 34)
    (tables_ok _ _ _ _) rfl hr hs (by back; side)
  rw [e, rest_ret (hf.1 34 _ rfl)]
  back
  have a := lookup4_rows 1020 c
  simp only [lookup4] at a
  simp only [shift_rows, List.getD_cons_zero, List.getD_cons_succ]
  rw [← a]
  simp only [Nat.xor_assoc]

/-! ## Eight bytes at a time -/

theorem sum_word (d i) : zeros 4 (wordAt d i) = sum [byteAt d i, byteAt d (i + 1), byteAt d (i + 2), byteAt d (i + 3)] := by
  have a := zeros_pack [byteAt d i, byteAt d (i + 1), byteAt d (i + 2), byteAt d (i + 3)] (by simp)
  rw [fold_sum, zeros_zero, BitVec.zero_xor] at a
  exact a

theorem after_eight (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (h : i + 8 ≤ d.length) :
    after d c (i + 8) = zeros 8 (wordAt d i ^^^ after d c i) ^^^ zeros 4 (wordAt d (i + 4)) := by
  rw [after_chunk _ _ _ _ h, sum_word]
  exact fold_word (after d c i) [byteAt d i, byteAt d (i + 1), byteAt d (i + 2), byteAt d (i + 3)]
    [byteAt d (i + 4), byteAt d (i + 5), byteAt d (i + 6), byteAt d (i + 7)] rfl

/-! ## 4,096 bytes in four lanes -/

abbrev lanes : F := ⟨[], [(1, some (.data 0)), (2, some (.data 1)), (3, some (.data 2)), (4, some (.data 3)),
  (5, some (.int (.atom 0))), (6, some (.int (.atom 1))), (7, some (.int (.atom 2))), (8, some (.int (.atom 3))),
  (9, some (.int (.atom 4)))]⟩

def laneCtx (c0 c1 c2 c3 : BitVec 32) (k : Nat) (more : List (Nat × Nat)) (ds : List (List (BitVec 8))) : Ctx :=
  ctx (pick ([(0, c0.toNat), (1, c1.toNat), (2, c2.toNat), (3, c3.toNat), (4, k)] ++ more)) ds

/-- Joins the four lanes. -/
def join (c0 c1 c2 c3 : BitVec 32) : BitVec 32 :=
  c3 ^^^ zeros 1024 (c2 ^^^ zeros 1024 (c1 ^^^ zeros 1024 c0))

theorem lanes_end (os fuel : Nat) (s : Frame) (c0 c1 c2 c3 : BitVec 32) (ds)
    (hs : Fits (laneCtx c0 c1 c2 c3 1024 [] ds) s lanes) :
    runFrom program os (fuel + 5) fn5 s 12 = .ok (.int (join c0 c1 c2 c3).toNat) := by
  have hs : Fits (laneCtx c0 c1 c2 c3 1024 [(1091, (zeros 1024 c0).toNat),
      (1095, (zeros 1024 (c1 ^^^ zeros 1024 c0)).toNat),
      (1099, (zeros 1024 (c2 ^^^ zeros 1024 (c1 ^^^ zeros 1024 c0))).toNat)] ds) s lanes := by same hs
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 4) (f := fn5) (b := 12) (t := .branch 27 14 15)
    (tables_ok _ _ _ _) rfl (ran lanes fn5 12) hs trivial
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel + 3) (f := fn5) (b := 15) (t := .jump 13)
    (tables_ok _ _ _ _) rfl (ran lanes fn5 15) (s := s1) (g := laneCtx c0 c1 c2 c3 1024 _ ds) (by same h1) trivial
  obtain ⟨s3, h3, e3⟩ := block (p := program) (os := os) (fuel := fuel + 2) (f := fn5) (b := 13) (t := .jump 16)
    (tables_ok _ _ _ _) rfl (ran lanes fn5 13) h2 trivial
  obtain ⟨s4, h4, e4⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn5) (b := 16) (t := .ret 101)
    (tables_ok _ _ _ _) rfl
    (ran (⟨[], (21, some .unit) :: lanes.slots⟩ : F) fn5 16) ⟨.nil, h3.2⟩ (by
      simp only [List.cons_append, List.nil_append]; back
      exact ⟨shift_code _ _ _, shift_code _ _ _, shift_code _ _ _⟩)
  rw [e1, rest_no (h1.1 27 _ rfl) (Nat.lt_irrefl 1024), e2, rest_jump, e3, rest_jump, e4,
    rest_ret (h4.1 101 _ rfl)]
  simp only [List.cons_append, List.nil_append]; back
  rfl

theorem lanes_loop (os : Nat) (l0 l1 l2 l3 : List (BitVec 8)) (c : BitVec 32)
    (n0 : l0.length = 1024) (n1 : l1.length = 1024) (n2 : l2.length = 1024) (n3 : l3.length = 1024) (left : Nat) :
    ∀ fuel s k, k + 8 * left = 1024 →
      Fits (laneCtx (after l0 c k) (after l1 0#32 k) (after l2 0#32 k) (after l3 0#32 k) k [] [l0, l1, l2, l3]) s lanes →
      runFrom program os (fuel + 2 * left + 5) fn5 s 12 =
        .ok (.int (join (after l0 c 1024) (after l1 0#32 1024) (after l2 0#32 1024) (after l3 0#32 1024)).toNat) := by
  induction left with
  | zero => intro fuel s k hk hs; obtain rfl : k = 1024 := by omega
            exact lanes_end _ _ _ _ _ _ _ _ hs
  | succ left ih =>
    intro fuel s k hk hs
    have hs : Fits (laneCtx (after l0 c k) (after l1 0#32 k) (after l2 0#32 k) (after l3 0#32 k) k
        [(1070, (after l0 c (k + 8)).toNat), (1074, (after l1 0#32 (k + 8)).toNat),
         (1078, (after l2 0#32 (k + 8)).toNat), (1082, (after l3 0#32 (k + 8)).toNat)] [l0, l1, l2, l3]) s lanes := by same hs
    obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 2 * left + 6) (f := fn5) (b := 12) (t := .branch 27 14 15)
      (tables_ok _ _ _ _) rfl (ran lanes fn5 12) hs trivial
    obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel + 2 * left + 5) (f := fn5) (b := 14) (t := .jump 12)
      (tables_ok _ _ _ _) rfl (ran lanes fn5 14) (s := s1) (g := laneCtx _ _ _ _ k _ _) (by same h1) (by
        simp only [laneCtx, List.cons_append, List.nil_append]; back
        have call := fun (d : List (BitVec 8)) c (h : k + 8 ≤ d.length) => after_eight d c k h ▸ step8_code os (fuel + 2 * left + 4) (wordAt d k ^^^ after d c k) (wordAt d (k + 4))
        simp only [n0, n1, n2, n3]
        repeat' apply And.intro
        all_goals first | omega | exact call _ _ (by omega))
    rw [show fuel + 2 * (left + 1) + 5 = fuel + 2 * left + 6 + 1 by omega, e1, rest_yes (h1.1 27 _ rfl) (show k < 1024 by omega), e2, rest_jump]
    exact ih _ _ (k + 8) (by omega) (by same h2)

theorem join_fold (l0 l1 l2 l3 : List (BitVec 8)) (c : BitVec 32)
    (n0 : l0.length = 1024) (n1 : l1.length = 1024) (n2 : l2.length = 1024) (n3 : l3.length = 1024) :
    join (after l0 c 1024) (after l1 0#32 1024) (after l2 0#32 1024) (after l3 0#32 1024) =
      (l0 ++ l1 ++ l2 ++ l3).foldl byteStep c := by
  have a0 := after_all l0 c; rw [n0] at a0
  have a1 := after_all l1 0#32; rw [n1, fold_sum, zeros_zero, BitVec.zero_xor] at a1
  have a2 := after_all l2 0#32; rw [n2, fold_sum, zeros_zero, BitVec.zero_xor] at a2
  have a3 := after_all l3 0#32; rw [n3, fold_sum, zeros_zero, BitVec.zero_xor] at a3
  rw [a0, a1, a2, a3]
  simp only [List.foldl_append]
  rw [fold_sum _ l3, fold_sum _ l2, fold_sum _ l1, n1, n2, n3, join, BitVec.xor_comm (sum l1), BitVec.xor_comm (sum l2), BitVec.xor_comm (sum l3)]

abbrev laneArgs (more : Map) : F := ⟨[], more ++ [(4, some (.data 3)), (3, some (.data 2)), (2, some (.data 1)), (1, some (.data 0)),
  (0, some (.int (.atom 0)))]⟩

theorem lanes_code (os fuel : Nat) (l0 l1 l2 l3 : List (BitVec 8)) (c : BitVec 32)
    (n0 : l0.length = 1024) (n1 : l1.length = 1024) (n2 : l2.length = 1024) (n3 : l3.length = 1024) :
    program.run os (fuel + 300) 5 [.int c.toNat, ints (nats l0), ints (nats l1), ints (nats l2), ints (nats l3)] =
      .ok (.int ((l0 ++ l1 ++ l2 ++ l3).foldl byteStep c).toNat) := by
  rw [← join_fold l0 l1 l2 l3 c n0 n1 n2 n3, run_enter (f := fn5) rfl rfl rfl rfl]
  show runFrom program os (fuel + 38 + 2 * 128 + 5 + 1) fn5 _ 0 = _
  have hs : Fits (ctx (pick [(0, c.toNat)]) [l0, l1, l2, l3])
      ((((Frame.empty.setSlot 0 (.int c.toNat)).setSlot 1 (ints (nats l0))).setSlot 2 (ints (nats l1))).setSlot 3 (ints (nats l2)) |>.setSlot 4 (ints (nats l3)))
      (laneArgs []) :=
    ⟨.nil, .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil))))⟩
  have len : ∀ l : List (BitVec 8), l.length = 1024 → 1024 ≤ (nats l).length := by intro l h; rw [nats_len, h]; exact Nat.le_refl _
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 38 + 2 * 128 + 5) (f := fn5) (b := 0) (t := .branch 3 2 3)
    (tables_ok _ _ _ _) rfl (ran (laneArgs []) fn5 0) hs trivial
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel + 38 + 2 * 128 + 4) (f := fn5) (b := 2) (t := .branch 7 4 5)
    (tables_ok _ _ _ _) rfl (ran (laneArgs []) fn5 2) ⟨.nil, h1.2⟩ trivial
  obtain ⟨s3, h3, e3⟩ := block (p := program) (os := os) (fuel := fuel + 38 + 2 * 128 + 3) (f := fn5) (b := 4) (t := .branch 11 6 7)
    (tables_ok _ _ _ _) rfl (ran (laneArgs []) fn5 4) ⟨.nil, h2.2⟩ trivial
  obtain ⟨s4, h4, e4⟩ := block (p := program) (os := os) (fuel := fuel + 38 + 2 * 128 + 2) (f := fn5) (b := 6) (t := .branch 15 8 9)
    (tables_ok _ _ _ _) rfl (ran (laneArgs []) fn5 6) ⟨.nil, h3.2⟩ trivial
  obtain ⟨s5, h5, e5⟩ := block (p := program) (os := os) (fuel := fuel + 38 + 2 * 128 + 1) (f := fn5) (b := 8) (t := .jump 10)
    (tables_ok _ _ _ _) rfl (ran (laneArgs []) fn5 8) ⟨.nil, h4.2⟩ trivial
  obtain ⟨s6, h6, e6⟩ := block (p := program) (os := os) (fuel := fuel + 38 + 2 * 128) (f := fn5) (b := 10) (t := .branch 18 11 17)
    (tables_ok _ _ _ _) rfl (ran (laneArgs [(20, some (.bool true))]) fn5 10) ⟨.nil, h5.2⟩ trivial
  obtain ⟨s7, h7, e7⟩ := block (p := program) (os := os) (fuel := fuel + 32 + 2 * 128 + 5) (f := fn5) (b := 11) (t := .jump 12)
    (tables_ok _ _ _ _) rfl (ran (laneArgs []) fn5 11) (s := s6) (g := ctx (pick [(0, c.toNat)]) [l0, l1, l2, l3]) (by same h6) trivial
  rw [e1, rest_yes (h1.1 3 _ rfl) (len l0 n0), e2, rest_yes (h2.1 7 _ rfl) (len l1 n1), e3, rest_yes (h3.1 11 _ rfl) (len l2 n2),
    e4, rest_yes (h4.1 15 _ rfl) (len l3 n3), e5, rest_jump, e6, rest_yes (q := True) (h6.1 18 _ rfl) trivial]
  show runFrom program os (fuel + 32 + 2 * 128 + 5 + 1) fn5 s6 11 = _
  rw [e7, rest_jump]
  exact lanes_loop os l0 l1 l2 l3 c n0 n1 n2 n3 128 (fuel + 32) s7 0 rfl (by same h7)

/-! ## The whole software path -/

theorem after_more (d : List (BitVec 8)) (c : BitVec 32) (i n : Nat) :
    after d c (i + n) = ((d.drop i).take n).foldl byteStep (after d c i) := by
  rw [after, List.take_add, List.foldl_append]; rfl

theorem byte_row (n : Nat) (b : BitVec 8) : (row n).getD b.toNat 0 = (zeros n (b.setWidth 32)).toNat := by
  have h := b.isLt
  have e : (b.setWidth 32).toNat = b.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  rw [← e]; exact row_at n _ (by omega)

/-- Sixteen lookups take in sixteen bytes. -/
theorem after_sixteen (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (h : i + 16 ≤ d.length) :
    (after d c (i + 16)).toNat =
      (row 16).getD ((wordAt d i ^^^ after d c i).toNat &&& 255) 0 ^^^ (row 15).getD ((wordAt d i ^^^ after d c i).toNat >>> 8 &&& 255) 0
      ^^^ (row 14).getD ((wordAt d i ^^^ after d c i).toNat >>> 16 &&& 255) 0 ^^^ (row 13).getD ((wordAt d i ^^^ after d c i).toNat >>> 24) 0
      ^^^ (row 12).getD (byteAt d (i + 4)).toNat 0 ^^^ (row 11).getD (byteAt d (i + 5)).toNat 0
      ^^^ (row 10).getD (byteAt d (i + 6)).toNat 0 ^^^ (row 9).getD (byteAt d (i + 7)).toNat 0
      ^^^ (row 8).getD (byteAt d (i + 8)).toNat 0 ^^^ (row 7).getD (byteAt d (i + 9)).toNat 0
      ^^^ (row 6).getD (byteAt d (i + 10)).toNat 0 ^^^ (row 5).getD (byteAt d (i + 11)).toNat 0
      ^^^ (row 4).getD (byteAt d (i + 12)).toNat 0 ^^^ (row 3).getD (byteAt d (i + 13)).toNat 0
      ^^^ (row 2).getD (byteAt d (i + 14)).toNat 0 ^^^ (row 1).getD (byteAt d (i + 15)).toNat 0 := by
  have a := lookup4_rows 12 (wordAt d i ^^^ after d c i)
  simp only [lookup4] at a
  have e := fold_word (after d c i) [byteAt d i, byteAt d (i + 1), byteAt d (i + 2), byteAt d (i + 3)]
    [byteAt d (i + 4), byteAt d (i + 5), byteAt d (i + 6), byteAt d (i + 7), byteAt d (i + 8), byteAt d (i + 9),
     byteAt d (i + 10), byteAt d (i + 11), byteAt d (i + 12), byteAt d (i + 13), byteAt d (i + 14), byteAt d (i + 15)] rfl
  rw [a, after_chunk _ _ _ _ h]
  refine (congrArg BitVec.toNat e).trans ?_
  simp only [byte_row, ← BitVec.toNat_xor, sum, List.length_cons, List.length_nil, BitVec.xor_zero, BitVec.xor_assoc]
  rfl

/-- One lookup takes in one byte. -/
theorem after_one (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (h : i < d.length) :
    (after d c (i + 1)).toNat =
      (row 1).getD (((after d c i).toNat ^^^ (byteAt d i).toNat) &&& 255) 0 ^^^ (after d c i).toNat >>> 8 := by
  have hb := (byteAt d i).isLt
  have w : (after d c i ^^^ (byteAt d i).setWidth 32).toNat = (after d c i).toNat ^^^ (byteAt d i).toNat := by
    rw [BitVec.toNat_xor, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have k := row_at 1 ((after d c i ^^^ (byteAt d i).setWidth 32) &&& 255#32) (low_lt _)
  rw [BitVec.toNat_and, w] at k
  rw [after_step _ _ _ h, byteStep, zeroByte_split, BitVec.toNat_xor]
  refine congr (congrArg _ k.symm) ?_
  rw [BitVec.toNat_ushiftRight, w, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow (byteAt d i).toNat,
    Nat.div_eq_of_lt (by omega), Nat.xor_zero]

abbrev head (more : Map) : F := ⟨[], more ++ [(1, some (.data 0)), (2, some (.int (.atom 0))), (3, some (.int (.len 0))),
  (4, some (.int (.atom 1)))]⟩

/-- At a loop's head: `i` bytes are done. -/
def At (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) : Prop :=
  Fits (ctx (pick [(0, (after d c i).toNat), (1, i)]) [d]) s (head [])

theorem exit4096 (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s) (hi : i ≤ d.length)
    (cap : d.length + 4096 < 2 ^ 64) (small : ¬ i + 4096 ≤ d.length) :
    ∃ s', At d c i s' ∧ runFrom program os (fuel + 4) fn2 s 1 = runFrom program os fuel fn2 s' 6 := by
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 3) (f := fn2) (b := 1) (t := .branch 10 3 4)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 1) hs (by back; omega)
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel + 2) (f := fn2) (b := 4) (t := .jump 2)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 4) ⟨.nil, h1.2⟩ trivial
  obtain ⟨s3, h3, e3⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn2) (b := 2) (t := .jump 5)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 2) h2 trivial
  obtain ⟨s4, h4, e4⟩ := block (p := program) (os := os) (fuel := fuel) (f := fn2) (b := 5) (t := .jump 6)
    (tables_ok _ _ _ _) rfl (ran (head [(10, some .unit)]) fn2 5) ⟨.nil, h3.2⟩ trivial
  refine ⟨s4, by unfold At; same h4, ?_⟩
  rw [e1, rest_no (h1.1 10 _ rfl) (by back; exact small), e2, rest_jump, e3, rest_jump, e4, rest_jump]

theorem exit64 (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s) (hi : i ≤ d.length)
    (cap : d.length + 4096 < 2 ^ 64) (small : ¬ i + 64 ≤ d.length) :
    ∃ s', At d c i s' ∧ runFrom program os (fuel + 4) fn2 s 6 = runFrom program os fuel fn2 s' 11 := by
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 3) (f := fn2) (b := 6) (t := .branch 54 8 9)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 6) hs (by back; omega)
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel + 2) (f := fn2) (b := 9) (t := .jump 7)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 9) ⟨.nil, h1.2⟩ trivial
  obtain ⟨s3, h3, e3⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn2) (b := 7) (t := .jump 10)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 7) h2 trivial
  obtain ⟨s4, h4, e4⟩ := block (p := program) (os := os) (fuel := fuel) (f := fn2) (b := 10) (t := .jump 11)
    (tables_ok _ _ _ _) rfl (ran (head [(11, some .unit)]) fn2 10) ⟨.nil, h3.2⟩ trivial
  refine ⟨s4, by unfold At; same h4, ?_⟩
  rw [e1, rest_no (h1.1 54 _ rfl) (by back; exact small), e2, rest_jump, e3, rest_jump, e4, rest_jump]

theorem exit16 (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s) (hi : i ≤ d.length)
    (cap : d.length + 4096 < 2 ^ 64) (small : ¬ i + 16 ≤ d.length) :
    ∃ s', At d c i s' ∧ runFrom program os (fuel + 4) fn2 s 11 = runFrom program os fuel fn2 s' 16 := by
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 3) (f := fn2) (b := 11) (t := .branch 667 13 14)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 11) hs (by back; omega)
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel + 2) (f := fn2) (b := 14) (t := .jump 12)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 14) ⟨.nil, h1.2⟩ trivial
  obtain ⟨s3, h3, e3⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn2) (b := 12) (t := .jump 15)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 12) h2 trivial
  obtain ⟨s4, h4, e4⟩ := block (p := program) (os := os) (fuel := fuel) (f := fn2) (b := 15) (t := .jump 16)
    (tables_ok _ _ _ _) rfl (ran (head [(12, some .unit)]) fn2 15) ⟨.nil, h3.2⟩ trivial
  refine ⟨s4, by unfold At; same h4, ?_⟩
  rw [e1, rest_no (h1.1 667 _ rfl) (by back; exact small), e2, rest_jump, e3, rest_jump, e4, rest_jump]

theorem exit1 (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s) (small : ¬ i < d.length) :
    runFrom program os (fuel + 4) fn2 s 16 = .ok (.int (~~~ (after d c i)).toNat) := by
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 3) (f := fn2) (b := 16) (t := .branch 825 18 19)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 16) hs (by back)
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel + 2) (f := fn2) (b := 19) (t := .jump 17)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 19) ⟨.nil, h1.2⟩ trivial
  obtain ⟨s3, h3, e3⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn2) (b := 17) (t := .jump 20)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 17) h2 trivial
  obtain ⟨s4, h4, e4⟩ := block (p := program) (os := os) (fuel := fuel) (f := fn2) (b := 20) (t := .ret 850)
    (tables_ok _ _ _ _) rfl (ran (head [(13, some .unit)]) fn2 20) ⟨.nil, h3.2⟩ trivial
  rw [e1, rest_no (h1.1 825 _ rfl) (by back; exact small), e2, rest_jump, e3, rest_jump, e4, rest_ret (h4.1 850 _ rfl)]
  back
  rw [← BitVec.xor_allOnes]; rfl


theorem turn1 (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s)
    (cap : d.length + 4096 < 2 ^ 64) (h : i < d.length) :
    ∃ s', At d c (i + 1) s' ∧ runFrom program os (fuel + 2) fn2 s 16 = runFrom program os fuel fn2 s' 16 := by
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn2) (b := 16) (t := .branch 825 18 19)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 16) hs trivial
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel) (f := fn2) (b := 18) (t := .jump 16)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 18) ⟨.nil, h1.2⟩ (by back; side)
  refine ⟨s2, ?_, by rw [e1, rest_yes (h1.1 825 _ rfl) (by back; exact h), e2, rest_jump]⟩
  unfold At
  same h2
  back
  simp only [lo_rows, List.getD_cons_zero]
  exact congrArg Val.int (after_one d c i h).symm

theorem turn16 (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s)
    (cap : d.length + 4096 < 2 ^ 64) (h : i + 16 ≤ d.length) :
    ∃ s', At d c (i + 16) s' ∧ runFrom program os (fuel + 2) fn2 s 11 = runFrom program os fuel fn2 s' 11 := by
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn2) (b := 11) (t := .branch 667 13 14)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 11) hs (by back; omega)
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel) (f := fn2) (b := 13) (t := .jump 11)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 13) ⟨.nil, h1.2⟩ (by back; side)
  refine ⟨s2, ?_, by rw [e1, rest_yes (h1.1 667 _ rfl) (by back; exact h), e2, rest_jump]⟩
  unfold At
  same h2
  back
  simp only [lo_rows, hi_rows, List.getD_cons_zero, List.getD_cons_succ]
  exact congrArg Val.int (after_sixteen d c i h).symm

/-- A quarter of the 64-byte loop's body, and what follows the last one. -/
def part (a n : Nat) : List Op := ((opsOf fn2 8).drop a).take n

set_option maxRecDepth 100000 in
theorem parts : opsOf fn2 8 = part 0 166 ++ (part 166 169 ++ (part 335 169 ++ (part 504 169 ++ part 673 6))) := by rfl

macro "ran' " m:term:max ops:term:max : term =>
  `((by decide +kernel : runs shape $m $ops = answer% (runs shape $m $ops)))

/-- The state inside the 64-byte loop: `j` bytes past `i`. -/
def Mid (d : List (BitVec 8)) (c : BitVec 32) (i j : Nat) (s : Frame) : Prop :=
  Fits (ctx (pick [(0, (after d c (i + j)).toNat), (1, i)]) [d]) s (head [])

theorem quarter0 (os : Nat) (call) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : Mid d c i 0 s)
    (cap : d.length + 4096 < 2 ^ 64) (h : i + 64 ≤ d.length) :
    ∃ s', steps ⟨program.consts, os, call⟩ s (part 0 166) = .ok s' ∧ Mid d c i 16 s' := by
  obtain ⟨s1, e1, h1⟩ := runs_sound (tables_ok os call _ _) (part 0 166) hs (ran' (head []) (part 0 166)) (by back; side)
  refine ⟨s1, e1, ?_⟩
  unfold Mid
  same h1
  back
  simp only [lo_rows, hi_rows, List.getD_cons_zero, List.getD_cons_succ]
  have a := after_sixteen d c (i + 0) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at a
  exact congrArg Val.int a.symm

theorem quarter1 (os : Nat) (call) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : Mid d c i 16 s)
    (cap : d.length + 4096 < 2 ^ 64) (h : i + 64 ≤ d.length) :
    ∃ s', steps ⟨program.consts, os, call⟩ s (part 166 169) = .ok s' ∧ Mid d c i 32 s' := by
  obtain ⟨s1, e1, h1⟩ := runs_sound (tables_ok os call _ _) (part 166 169) hs (ran' (head []) (part 166 169)) (by back; side)
  refine ⟨s1, e1, ?_⟩
  unfold Mid
  same h1
  back
  simp only [lo_rows, hi_rows, List.getD_cons_zero, List.getD_cons_succ]
  have a := after_sixteen d c (i + 16) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at a
  exact congrArg Val.int a.symm

theorem quarter2 (os : Nat) (call) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : Mid d c i 32 s)
    (cap : d.length + 4096 < 2 ^ 64) (h : i + 64 ≤ d.length) :
    ∃ s', steps ⟨program.consts, os, call⟩ s (part 335 169) = .ok s' ∧ Mid d c i 48 s' := by
  obtain ⟨s1, e1, h1⟩ := runs_sound (tables_ok os call _ _) (part 335 169) hs (ran' (head []) (part 335 169)) (by back; side)
  refine ⟨s1, e1, ?_⟩
  unfold Mid
  same h1
  back
  simp only [lo_rows, hi_rows, List.getD_cons_zero, List.getD_cons_succ]
  have a := after_sixteen d c (i + 32) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at a
  exact congrArg Val.int a.symm

theorem quarter3 (os : Nat) (call) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : Mid d c i 48 s)
    (cap : d.length + 4096 < 2 ^ 64) (h : i + 64 ≤ d.length) :
    ∃ s', steps ⟨program.consts, os, call⟩ s (part 504 169) = .ok s' ∧ Mid d c i 64 s' := by
  obtain ⟨s1, e1, h1⟩ := runs_sound (tables_ok os call _ _) (part 504 169) hs (ran' (head []) (part 504 169)) (by back; side)
  refine ⟨s1, e1, ?_⟩
  unfold Mid
  same h1
  back
  simp only [lo_rows, hi_rows, List.getD_cons_zero, List.getD_cons_succ]
  have a := after_sixteen d c (i + 48) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at a
  exact congrArg Val.int a.symm

theorem turn64 (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s)
    (cap : d.length + 4096 < 2 ^ 64) (h : i + 64 ≤ d.length) :
    ∃ s', At d c (i + 64) s' ∧ runFrom program os (fuel + 2) fn2 s 6 = runFrom program os fuel fn2 s' 6 := by
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn2) (b := 6) (t := .branch 54 8 9)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 6) hs (by back; omega)
  obtain ⟨t0, q0, m0⟩ := quarter0 os (program.run os fuel) d c i s1 ⟨.nil, h1.2⟩ cap h
  obtain ⟨t1, q1, m1⟩ := quarter1 os (program.run os fuel) d c i t0 m0 cap h
  obtain ⟨t2, q2, m2⟩ := quarter2 os (program.run os fuel) d c i t1 m1 cap h
  obtain ⟨t3, q3, m3⟩ := quarter3 os (program.run os fuel) d c i t2 m2 cap h
  obtain ⟨t4, q4, m4⟩ := runs_sound (tables_ok os (program.run os fuel) _ _) (part 673 6) m3 (ran' (head []) (part 673 6)) (by back; omega)
  have e2 := runFrom_steps (p := program) (os := os) (fuel := fuel) (f := fn2) (b := 8) (t := .jump 6) (s := s1) (s' := t4) rfl (by
    rw [parts]; simp only [steps_append, q0, q1, q2, q3, q4, bind_ok])
  refine ⟨t4, ?_, by rw [e1, rest_yes (h1.1 54 _ rfl) (by back; exact h), e2, rest_jump]⟩
  unfold At
  same m4

theorem nats_sub (d : List (BitVec 8)) (a n : Nat) : ((nats d).drop a).take n = nats ((d.drop a).take n) := by
  simp [nats, List.map_drop, List.map_take]

theorem turn4096 (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s)
    (cap : d.length + 4096 < 2 ^ 64) (h : i + 4096 ≤ d.length) :
    ∃ s', At d c (i + 4096) s' ∧ runFrom program os (fuel + 302) fn2 s 1 = runFrom program os (fuel + 300) fn2 s' 1 := by
  have hs : Fits (ctx (pick [(0, (after d c i).toNat), (1, i), (1042, (after d c (i + 4096)).toNat)]) [d]) s (head []) := by
    same hs
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 301) (f := fn2) (b := 1) (t := .branch 10 3 4)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 1) hs (by back; omega)
  have call := lanes_code os fuel ((d.drop i).take 1024) ((d.drop (i + 1024)).take 1024) ((d.drop (i + 2048)).take 1024)
    ((d.drop (i + 3072)).take 1024) (after d c i) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  have all4 : (((d.drop i).take 1024) ++ ((d.drop (i + 1024)).take 1024) ++ ((d.drop (i + 2048)).take 1024) ++
      ((d.drop (i + 3072)).take 1024)).foldl byteStep (after d c i) = after d c (i + 4096) := by
    simp only [List.foldl_append, ← after_more, Nat.add_assoc, Nat.reduceAdd]
  rw [all4] at call
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel + 300) (f := fn2) (b := 3) (t := .jump 1)
    (tables_ok _ _ _ _) rfl (ran (head []) fn2 3) ⟨.nil, h1.2⟩ (by
      back
      rw [show i + 1024 - i = 1024 by omega, show i + 2048 - (i + 1024) = 1024 by omega,
        show i + 3072 - (i + 2048) = 1024 by omega, show i + 4096 - (i + 3072) = 1024 by omega]
      simp only [nats_sub]
      repeat' apply And.intro
      all_goals first | omega | exact call)
  refine ⟨s2, ?_, by rw [e1, rest_yes (h1.1 10 _ rfl) (by back; exact h), e2, rest_jump]⟩
  unfold At
  same h2

/-! ## Joining the loops -/

/-- From here the run ends with the right answer. -/
def Ends (os : Nat) (d : List (BitVec 8)) (c : BitVec 32) (fuel : Nat) (f : Fn) (s : Frame) (b : Nat) : Prop :=
  runFrom program os fuel f s b = .ok (.int (~~~ (d.foldl byteStep c)).toNat)

theorem loop1 (os : Nat) (d : List (BitVec 8)) (c : BitVec 32) (cap : d.length + 4096 < 2 ^ 64) (left : Nat) :
    ∀ fuel s i, d.length - i = left → i ≤ d.length → 2 * left + 4 ≤ fuel → At d c i s → Ends os d c fuel fn2 s 16 := by
  induction left using Nat.strongRecOn with
  | _ left ih =>
    intro fuel s i hl hi hf hs
    by_cases h : i < d.length
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      obtain ⟨s', hs', e⟩ := turn1 os f d c i s hs cap h
      rw [Ends, e]; exact ih _ (by omega) f s' (i + 1) rfl (by omega) (by omega) hs'
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
      obtain rfl : i = d.length := by omega
      rw [Ends, exit1 os f d c _ s hs h, after_all]

theorem loop16 (os : Nat) (d : List (BitVec 8)) (c : BitVec 32) (cap : d.length + 4096 < 2 ^ 64) (left : Nat) :
    ∀ fuel s i, d.length - i = left → i ≤ d.length → 2 * left + 8 ≤ fuel → At d c i s → Ends os d c fuel fn2 s 11 := by
  induction left using Nat.strongRecOn with
  | _ left ih =>
    intro fuel s i hl hi hf hs
    by_cases h : i + 16 ≤ d.length
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      obtain ⟨s', hs', e⟩ := turn16 os f d c i s hs cap h
      rw [Ends, e]; exact ih _ (by omega) f s' (i + 16) rfl (by omega) (by omega) hs'
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
      obtain ⟨s', hs', e⟩ := exit16 os f d c i s hs hi cap h
      rw [Ends, e]; exact loop1 os d c cap _ f s' i rfl hi (by omega) hs'

theorem loop64 (os : Nat) (d : List (BitVec 8)) (c : BitVec 32) (cap : d.length + 4096 < 2 ^ 64) (left : Nat) :
    ∀ fuel s i, d.length - i = left → i ≤ d.length → 2 * left + 12 ≤ fuel → At d c i s → Ends os d c fuel fn2 s 6 := by
  induction left using Nat.strongRecOn with
  | _ left ih =>
    intro fuel s i hl hi hf hs
    by_cases h : i + 64 ≤ d.length
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      obtain ⟨s', hs', e⟩ := turn64 os f d c i s hs cap h
      rw [Ends, e]; exact ih _ (by omega) f s' (i + 64) rfl (by omega) (by omega) hs'
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
      obtain ⟨s', hs', e⟩ := exit64 os f d c i s hs hi cap h
      rw [Ends, e]; exact loop16 os d c cap _ f s' i rfl hi (by omega) hs'

theorem loop4096 (os : Nat) (d : List (BitVec 8)) (c : BitVec 32) (cap : d.length + 4096 < 2 ^ 64) (left : Nat) :
    ∀ fuel s i, d.length - i = left → i ≤ d.length → 2 * left + 302 ≤ fuel → At d c i s → Ends os d c fuel fn2 s 1 := by
  induction left using Nat.strongRecOn with
  | _ left ih =>
    intro fuel s i hl hi hf hs
    by_cases h : i + 4096 ≤ d.length
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 302 := ⟨fuel - 302, by omega⟩
      obtain ⟨s', hs', e⟩ := turn4096 os f d c i s hs cap h
      rw [Ends, e]; exact ih _ (by omega) (f + 300) s' (i + 4096) rfl (by omega) (by omega) hs'
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
      obtain ⟨s', hs', e⟩ := exit4096 os f d c i s hs hi cap h
      rw [Ends, e]; exact loop64 os d c cap _ f s' i rfl hi (by omega) hs'

abbrev two : F := argsF 2 fun k => if k = 0 then .int (.atom 0) else .data 0

/-- `std.hash.crc32_tables_from`. -/
theorem tables_from_code (os fuel : Nat) (crc : BitVec 32) (d : List (BitVec 8)) (cap : d.length + 4096 < 2 ^ 64)
    (hf : 2 * d.length + 303 ≤ fuel) :
    program.run os fuel 2 [.int crc.toNat, ints (nats d)] = .ok (.int (update crc d).toNat) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hs : Fits (ctx (pick [(0, crc.toNat)]) [d]) ((Frame.empty.setSlot 0 (.int crc.toNat)).setSlot 1 (ints (nats d))) two :=
    ⟨.nil, .cons rfl (.cons rfl .nil)⟩
  rw [run_enter (f := fn2) rfl rfl rfl rfl]
  show runFrom program os (f + 1) fn2 _ 0 = _
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := f) (f := fn2) (b := 0) (t := .jump 1)
    (tables_ok _ _ _ _) rfl (ran two fn2 0) hs trivial
  rw [e1, rest_jump]
  refine loop4096 os d (~~~ crc) cap _ f s1 0 rfl (Nat.zero_le _) (by omega) ?_
  unfold At
  same h1
  back
  rw [after_zero, ← BitVec.xor_allOnes, BitVec.toNat_xor]; rfl

/-- WebAssembly, in Blood's numbering of targets. -/
def wasm : Nat := 3

theorem from_code (fuel : Nat) (crc : BitVec 32) (d : List (BitVec 8)) (cap : d.length + 4096 < 2 ^ 64)
    (hf : 2 * d.length + 306 ≤ fuel) :
    program.run wasm fuel 1 [.int crc.toNat, ints (nats d)] = .ok (.int (update crc d).toNat) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
  have hs : Fits (ctx (pick [(0, crc.toNat), (1005, (update crc d).toNat)]) [d])
      ((Frame.empty.setSlot 0 (.int crc.toNat)).setSlot 1 (ints (nats d))) two := ⟨.nil, .cons rfl (.cons rfl .nil)⟩
  rw [run_enter (f := fn1) rfl rfl rfl rfl]
  show runFrom program wasm (f + 2 + 1) fn1 _ 0 = _
  obtain ⟨s0, h0, e0⟩ : ∃ s0, Fits (ctx (pick [(0, crc.toNat), (1005, (update crc d).toNat)]) [d]) s0 two ∧
      runFrom program wasm (f + 2 + 1) fn1 ((Frame.empty.setSlot 0 (.int crc.toNat)).setSlot 1 (ints (nats d))) 0 =
        runFrom program wasm (f + 2) fn1 s0 2 :=
    ⟨((((Frame.empty.setSlot 0 (.int crc.toNat)).setSlot 1 (ints (nats d))).setReg 0 (.int 3)).setReg 1 (.int 3)).setReg 2 (.bool true),
      ⟨.nil, hs.2⟩, rfl⟩
  rw [e0]
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := wasm) (fuel := f + 1) (f := fn1) (b := 2) (t := .jump 8)
    (tables_ok _ _ _ _) rfl (ran two fn1 2) h0 (by
      back; exact tables_from_code _ _ _ _ cap (by omega))
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := wasm) (fuel := f) (f := fn1) (b := 8) (t := .ret 17)
    (tables_ok _ _ _ _) rfl (ran (⟨[], (3, some (.int (.atom 1005))) :: two.slots⟩ : F) fn1 8) ⟨.nil, h1.2⟩ trivial
  rw [e1, rest_jump, e2, rest_ret (h2.1 17 _ rfl)]
  back

theorem crc32_code (fuel : Nat) (d : List (BitVec 8)) (cap : d.length + 4096 < 2 ^ 64) (hf : 2 * d.length + 307 ≤ fuel) :
    program.run wasm fuel 0 [ints (nats d)] = .ok (.int (crc32 d).toNat) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hs : Fits (ctx (pick [(1002, (crc32 d).toNat)]) [d]) (Frame.empty.setSlot 0 (ints (nats d))) (argsF 1 fun _ => .data 0) :=
    ⟨.nil, .cons rfl .nil⟩
  rw [run_enter (f := fn0) rfl rfl rfl rfl]
  show runFrom program wasm (f + 1) fn0 _ 0 = _
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := wasm) (fuel := f) (f := fn0) (b := 0) (t := .ret 2)
    (tables_ok _ _ _ _) rfl (ran (argsF 1 fun _ => .data 0) fn0 0) hs (by
      back; exact from_code f 0#32 d cap (by omega))
  rw [e1, rest_ret (h1.1 2 _ rfl)]
  back

end Crc32
