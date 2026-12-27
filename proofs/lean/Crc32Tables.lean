import Crc32Code
import Crc32Math
/-! Blood's 20 lookup tables (5,120 numbers) hold what they should. Lean's kernel checks each one. -/
namespace Crc32
open Bir Blood.std.hash.crc32

def natBit (c : Nat) : Nat := if c &&& 1 = 1 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1
def natZero (c : Nat) : Nat := natBit (natBit (natBit (natBit (natBit (natBit (natBit (natBit c)))))))

theorem bitStep_nat (c : BitVec 32) : (bitStep c).toNat = natBit c.toNat := by
  have h : (c.getLsbD 0 = true) ↔ c.toNat &&& 1 = 1 := by
    simp [BitVec.getLsbD, Nat.testBit, Nat.and_one_is_mod]
  unfold bitStep natBit
  by_cases g : c.getLsbD 0 = true
  · rw [if_pos g, if_pos (h.mp g)]; simp
  · have g' : ¬ c.toNat &&& 1 = 1 := fun x => g (h.mpr x)
    rw [if_neg g, if_neg g']; simp

theorem zeroByte_nat (c : BitVec 32) : (zeroByte c).toNat = natZero c.toNat := by
  simp only [zeroByte, natZero, bitStep_nat]

theorem zeros_succ (n : Nat) (c : BitVec 32) : zeros (n + 1) c = zeroByte (zeros n c) := by
  rw [zeros_add]; rfl

/-- The row that says where each byte goes after `n` zero bytes. -/
def row (n : Nat) : List Nat := (List.range 256).map fun x => (zeros n (BitVec.ofNat 32 x)).toNat

theorem row_succ (n : Nat) : row (n + 1) = (row n).map natZero := by
  simp [row, zeros_succ, zeroByte_nat]

theorem row_zero : row 0 = List.range 256 := by
  have : (List.range 256).map (fun x => (BitVec.ofNat 32 x).toNat) = List.range 256 := by decide +kernel
  exact this

def advance (n : Nat) (r : List Nat) : List Nat := Nat.rec r (fun _ s => s.map natZero) n

theorem row_advance (m n : Nat) : row (m + n) = advance n (row m) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, row_succ, ih]; rfl

def natsOf : Val → List Nat
  | .seq vs => vs.map (fun | .int n => n | _ => 0)
  | _ => []

def rowsOf : Val → List (List Nat)
  | .seq vs => vs.map natsOf
  | _ => []

set_option maxRecDepth 100000

theorem lo_rows : rowsOf const0 = [row 1, row 2, row 3, row 4, row 5, row 6, row 7, row 8] := by
  have h : rowsOf const0 = (List.range 8).map (fun k => advance (k + 1) (List.range 256)) := by decide +kernel
  rw [h, ← row_zero]; simp only [← row_advance]; rfl

theorem hi_rows : rowsOf const1 = [row 9, row 10, row 11, row 12, row 13, row 14, row 15, row 16] := by
  have h : rowsOf const1 = (List.range 8).map (fun k => advance (k + 9) (List.range 256)) := by decide +kernel
  rw [h, ← row_zero]; simp only [← row_advance]; rfl

theorem consts_eq : program.consts = [.seq ((rowsOf const0).map ints), .seq ((rowsOf const1).map ints), .seq ((rowsOf const2).map ints)] := by
  rfl

/-- One table lookup. -/
def at' (r : List Nat) (x : Nat) : Nat := r.getD x 0

theorem row_at (n : Nat) (x : BitVec 32) (h : x.toNat < 256) : (row n).getD x.toNat 0 = (zeros n x).toNat := by
  simp [row, List.getD_eq_getElem?_getD, h]

theorem low_lt (c : BitVec 32) : (c &&& 255#32).toNat < 256 := by
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem top_lt (c : BitVec 32) : (c >>> 24).toNat < 256 := by
  have := c.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

/-- Four lookups, in rows for `n + 4`, `n + 3`, `n + 2` and `n + 1` zero bytes. -/
def lookup4 (r4 r3 r2 r1 : List Nat) (c : Nat) : Nat :=
  r4.getD (c &&& 255) 0 ^^^ r3.getD ((c >>> 8) &&& 255) 0 ^^^ r2.getD ((c >>> 16) &&& 255) 0 ^^^ r1.getD (c >>> 24) 0

theorem lookup4_rows (n : Nat) (c : BitVec 32) :
    lookup4 (row (n + 4)) (row (n + 3)) (row (n + 2)) (row (n + 1)) c.toNat = (zeros (n + 4) c).toNat := by
  rw [zeros_word]
  have e0 := row_at (n + 4) (c &&& 255#32) (low_lt _)
  have e1 := row_at (n + 3) ((c >>> 8) &&& 255#32) (low_lt _)
  have e2 := row_at (n + 2) ((c >>> 16) &&& 255#32) (low_lt _)
  have e3 := row_at (n + 1) (c >>> 24) (top_lt _)
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_xor, BitVec.toNat_ofNat] at *
  simp only [lookup4]
  rw [← e0, ← e1, ← e2, ← e3]

/-- Makes the kernel work `n` out before it goes on. -/
def force (n : Nat) (k : Nat → α) : α := match n with | 0 => k 0 | m + 1 => k (m + 1)
theorem force_eq (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl

def far : Nat → Nat → Nat
  | 0, c => c
  | n + 1, c => force (natZero c) (far n)

theorem far_eq (n : Nat) (c : BitVec 32) : far n c.toNat = (zeros n c).toNat := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [far, force_eq, ← zeroByte_nat, ih]; rfl

/-- Whether `r` starts at 0, has the right entries at the powers of two, and is linear. -/
def linear (n : Nat) (r : List Nat) : Bool :=
  r.length == 256 && r.getD 0 0 == 0
    && (List.range 8).all (fun b => r.getD (2 ^ b) 0 == far n (2 ^ b))
    && (List.range 256).all (fun x => x == 0 || r.getD x 0 == r.getD (x - 2 ^ x.log2) 0 ^^^ r.getD (2 ^ x.log2) 0)

theorem top_bit : ∀ x, x < 256 → x ≠ 0 → 2 ^ x.log2 ≤ x ∧ x.log2 < 8 ∧
    BitVec.ofNat 32 x = BitVec.ofNat 32 (x - 2 ^ x.log2) ^^^ BitVec.ofNat 32 (2 ^ x.log2) := by
  have h : (List.range 256).all (fun x => x == 0 || (decide (2 ^ x.log2 ≤ x) && decide (x.log2 < 8) &&
      decide (BitVec.ofNat 32 x = BitVec.ofNat 32 (x - 2 ^ x.log2) ^^^ BitVec.ofNat 32 (2 ^ x.log2)))) = true := by
    decide +kernel
  intro x hx h0
  have := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  simp only [Bool.or_eq_true, beq_iff_eq, h0, false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem linear_row (n : Nat) (r : List Nat) (h : linear n r = true) : r = row n := by
  simp only [linear, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hl, h0⟩, hb⟩, hx⟩ := h
  have all : ∀ x, x < 256 → r.getD x 0 = (zeros n (BitVec.ofNat 32 x)).toNat := by
    intro x
    induction x using Nat.strongRecOn with
    | _ x ih =>
      intro lt
      by_cases z : x = 0
      · subst z; rw [h0, zeros_zero]; rfl
      · obtain ⟨le, l8, e⟩ := top_bit x lt z
        have pos : 0 < 2 ^ x.log2 := Nat.two_pow_pos _
        have p := hb _ l8
        have small : 2 ^ x.log2 < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
        have q := far_eq n (BitVec.ofNat 32 (2 ^ x.log2))
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at q
        rw [(hx x lt).resolve_left z, ih _ (by omega) (by omega), p, q, e, zeros_xor, BitVec.toNat_xor]
  apply List.ext_getElem
  · simp [row, hl]
  · intro i h1 h2
    have := all i (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
    simp [row, this]

theorem shift_rows : rowsOf const2 = [row 1024, row 1023, row 1022, row 1021] := by
  have h : (match rowsOf const2 with
      | [a, b, c, d] => linear 1024 a && linear 1023 b && linear 1022 c && linear 1021 d
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i a b c d e
    simp only [Bool.and_eq_true] at h
    rw [e, linear_row _ a h.1.1.1, linear_row _ b h.1.1.2, linear_row _ c h.1.2, linear_row _ d h.2]
  · cases h

end Crc32
