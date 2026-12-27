import Crc32Spec
/-! Facts about the CRC itself, with no Blood code in sight: a step is linear, so tables work. -/
namespace Crc32

theorem bitStep_xor (a b : BitVec 32) : bitStep (a ^^^ b) = bitStep a ^^^ bitStep b := by
  unfold bitStep
  rw [BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> simp
  · ac_rfl
  · ac_rfl
  · rw [show ∀ x y p : BitVec 32, x ^^^ p ^^^ (y ^^^ p) = (x ^^^ y) ^^^ (p ^^^ p) by intros; ac_rfl]
    simp

theorem zeroByte_xor (a b : BitVec 32) : zeroByte (a ^^^ b) = zeroByte a ^^^ zeroByte b := by
  simp only [zeroByte, bitStep_xor]

/-- `n` zero bytes. -/
def zeros : Nat → BitVec 32 → BitVec 32
  | 0, c => c
  | n + 1, c => zeros n (zeroByte c)

theorem zeros_xor (n : Nat) (a b : BitVec 32) : zeros n (a ^^^ b) = zeros n a ^^^ zeros n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [zeros, zeroByte_xor, ih]

theorem zeros_add (m n : Nat) (c : BitVec 32) : zeros (m + n) c = zeros n (zeros m c) := by
  induction m generalizing c with
  | zero => simp [zeros]
  | succ m ih => rw [Nat.succ_add]; simp only [zeros, ih]

theorem zeros_zero (n : Nat) : zeros n 0#32 = 0#32 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeros]; rw [show zeroByte 0#32 = 0#32 by decide, ih]

/-- A bit step with a clear low bit only shifts, so eight on a value with a clear low byte. -/
theorem bitStep_even (c : BitVec 32) (h : c.getLsbD 0 = false) : bitStep c = c >>> 1 := by
  unfold bitStep; rw [h]; rfl

theorem zeroByte_high (c : BitVec 32) (h : ∀ i, i < 8 → c.getLsbD i = false) : zeroByte c = c >>> 8 := by
  unfold zeroByte
  have g : ∀ k, k < 8 → bitStep (c >>> k) = c >>> (k + 1) := by
    intro k hk
    rw [bitStep_even _ (by simp [h k hk]), BitVec.shiftRight_add]
  have g0 := g 0 (by omega)
  simp only [BitVec.ushiftRight_zero, Nat.zero_add] at g0
  rw [g0, g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega), g 5 (by omega), g 6 (by omega), g 7 (by omega)]

/-- The table step: look up the low byte, shift the rest. -/
theorem zeroByte_split (c : BitVec 32) : zeroByte c = zeroByte (c &&& 255#32) ^^^ (c >>> 8) := by
  have e : c = (c &&& 255#32) ^^^ (c &&& 0xFFFFFF00#32) := by
    ext i hi
    have : (255#32)[i] = !(0xFFFFFF00#32)[i] := by
      revert i; decide
    simp only [BitVec.getElem_xor, BitVec.getElem_and, this]
    cases c[i] <;> cases (0xFFFFFF00#32)[i] <;> rfl
  conv => lhs; rw [e, zeroByte_xor]
  congr 1
  rw [zeroByte_high]
  · ext i hi
    simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_and]
    by_cases h : 8 + i < 32
    · have : (0xFFFFFF00#32).getLsbD (8 + i) = true := by
        have : ∀ j, j < 32 → 8 ≤ j → (0xFFFFFF00#32).getLsbD j = true := by decide
        exact this _ h (by omega)
      simp [this]
    · simp [BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ 8 + i)]
  · intro i hi
    have : ∀ j, j < 8 → (0xFFFFFF00#32).getLsbD j = false := by decide
    simp [this i hi]

theorem zeros_split (n : Nat) (c : BitVec 32) :
    zeros (n + 1) c = zeros (n + 1) (c &&& 255#32) ^^^ zeros n (c >>> 8) := by
  simp only [zeros]; rw [zeroByte_split c, zeros_xor]

/-- Four byte lookups move a whole word: the byte that came first has the furthest to go. -/
theorem zeros_word (n : Nat) (c : BitVec 32) :
    zeros (n + 4) c = zeros (n + 4) (c &&& 255#32) ^^^ zeros (n + 3) ((c >>> 8) &&& 255#32)
      ^^^ zeros (n + 2) ((c >>> 16) &&& 255#32) ^^^ zeros (n + 1) (c >>> 24) := by
  rw [zeros_split (n + 3) c, zeros_split (n + 2) (c >>> 8), zeros_split (n + 1) (c >>> 8 >>> 8)]
  simp only [← BitVec.shiftRight_add]
  ac_rfl

/-- Taking in data is linear too: a different start only adds what that start turns into. -/
theorem fold_xor (a b : BitVec 32) (d : List (BitVec 8)) :
    d.foldl byteStep (a ^^^ b) = zeros d.length a ^^^ d.foldl byteStep b := by
  induction d generalizing a b with
  | nil => simp [zeros]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, zeros]
    rw [show byteStep (a ^^^ b) x = zeroByte a ^^^ byteStep b x by
      simp only [byteStep, BitVec.xor_assoc, zeroByte_xor], ih]

/-- Up to four bytes as one word, the first byte lowest. -/
def pack : List (BitVec 8) → BitVec 32
  | [] => 0#32
  | b :: bs => b.setWidth 32 ^^^ (pack bs <<< 8)

theorem xor_shift (b p : Nat) (h : b < 256) : b ^^^ (p <<< 8) = b + 256 * p := by
  have e : b ^^^ (p <<< 8) = p <<< 8 ||| b := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : 8 ≤ i
    · have : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hi; omega))
      simp [this]
    · simp [hi]
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b < 2 ^ 8), Nat.shiftLeft_eq]; omega

theorem pack_lt (bs : List (BitVec 8)) (h : bs.length ≤ 4) :
    (pack bs).toNat < 256 ^ bs.length ∧
      ∀ b, bs.length ≤ 3 → (pack (b :: bs)).toNat = b.toNat + 256 * (pack bs).toNat := by
  induction bs with
  | nil => refine ⟨by decide, fun b _ => ?_⟩; simp [pack]; have := b.isLt; omega
  | cons x xs ih =>
    simp only [List.length_cons] at h
    obtain ⟨lt, eq⟩ := ih (by omega)
    have e := eq x (by omega)
    have l : (pack (x :: xs)).toNat < 256 ^ (xs.length + 1) := by
      rw [e, Nat.pow_succ]; have := x.isLt; omega
    refine ⟨l, fun b hb => ?_⟩
    simp only [List.length_cons] at hb
    have small : (pack (x :: xs)).toNat < 2 ^ 24 :=
      Nat.lt_of_lt_of_le l (by
        have := Nat.pow_le_pow_right (n := 256) (by decide) (by omega : xs.length + 1 ≤ 3); omega)
    rw [show pack (b :: x :: xs) = b.setWidth 32 ^^^ (pack (x :: xs) <<< 8) from rfl]
    have := b.isLt
    rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), xor_shift _ _ (by omega)]

theorem zeroByte_shift (p : BitVec 32) (h : p.toNat < 2 ^ 24) : zeroByte (p <<< 8) = p := by
  rw [zeroByte_high]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  · intro i hi; simp [BitVec.getLsbD_shiftLeft, hi]

/-- Taking in up to four bytes one by one is the same as taking them in as one word. -/
theorem zeros_pack (bs : List (BitVec 8)) (h : bs.length ≤ 4) : zeros bs.length (pack bs) = bs.foldl byteStep 0#32 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    have small : (pack bs).toNat < 2 ^ 24 := by
      have := (pack_lt bs (by omega)).1
      exact Nat.lt_of_lt_of_le this (by
        have := Nat.pow_le_pow_right (n := 256) (by decide) (by omega : bs.length ≤ 3); omega)
    simp only [pack, List.length_cons, zeros, List.foldl_cons, zeroByte_xor, zeroByte_shift _ small]
    rw [zeros_xor, ih (by omega), ← fold_xor, BitVec.xor_zero]
    simp [byteStep]

/-- What `d` alone adds, one byte at a time. -/
def sum : List (BitVec 8) → BitVec 32
  | [] => 0#32
  | b :: bs => zeros (bs.length + 1) (b.setWidth 32) ^^^ sum bs

theorem fold_sum (c : BitVec 32) (d : List (BitVec 8)) : d.foldl byteStep c = zeros d.length c ^^^ sum d := by
  induction d generalizing c with
  | nil => simp [zeros, sum]
  | cons b bs ih =>
    rw [List.foldl_cons, ih, byteStep, zeroByte_xor, zeros_xor]
    simp only [List.length_cons, zeros, sum, BitVec.xor_assoc]

/-- The heart of slicing: a word mixed into the state, then bytes. -/
theorem fold_word (c : BitVec 32) (a b : List (BitVec 8)) (h : a.length = 4) :
    (a ++ b).foldl byteStep c = zeros (b.length + 4) (pack a ^^^ c) ^^^ sum b := by
  rw [List.foldl_append, fold_sum _ b, show b.length + 4 = 4 + b.length by omega, zeros_add, zeros_xor 4]
  congr 2
  have e := zeros_pack a (by omega)
  rw [h] at e
  rw [e, BitVec.xor_comm, ← h, ← fold_xor, BitVec.xor_zero]

end Crc32
