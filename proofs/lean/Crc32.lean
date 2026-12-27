import Crc32Short
/-!
# Blood's CRC-32 is right

The statements to read. `Crc32Spec.lean` says what a CRC-32 is, `Bir.lean` says what compiled Blood
code does, and `Crc32Code.lean` is the compiled code of `std.hash.crc32` and all it calls.
-/
namespace Crc32
open Bir Blood.std.hash.crc32

/-- A Blood `[u8]` holding `data`. -/
def bytes (data : List (BitVec 8)) : Val := ints (data.map BitVec.toNat)
/-- A Blood `u32`. -/
def u32 (x : BitVec 32) : Val := .int x.toNat

/-- On WebAssembly, `std.hash.crc32(data)` returns the CRC-32 of `data`, whatever `data` holds and
however long it is. It always finishes, never traps, and no check the compiler removed was needed.
(`2 ^ 64 - 4096` bytes is more than any machine can hold.) -/
theorem crc32_correct (data : List (BitVec 8)) (real : data.length + 4096 < 2 ^ 64) :
    program.Returns wasm 0 [bytes data] (u32 (crc32 data)) :=
  ⟨2 * data.length + 307, fun fuel h => crc32_code fuel data real h⟩

/-- On WebAssembly, `std.hash.crc32_from(crc, data)` continues any CRC over any data. -/
theorem crc32_from_correct (crc : BitVec 32) (data : List (BitVec 8)) (real : data.length + 4096 < 2 ^ 64) :
    program.Returns wasm 1 [u32 crc, bytes data] (u32 (update crc data)) :=
  ⟨2 * data.length + 306, fun fuel h => from_code fuel crc data real h⟩

/-- On every other target, the same for data shorter than 32 bytes. Longer data goes to a
processor instruction there, which this proof does not cover. -/
theorem crc32_from_correct_native (os : Nat) (native : os ≠ wasm) (crc : BitVec 32) (data : List (BitVec 8))
    (short : data.length < 32) : program.Returns os 1 [u32 crc, bytes data] (u32 (update crc data)) :=
  ⟨100, fun fuel h => from_code_short os native fuel crc data short h⟩

/-- The table code itself, `std.hash.crc32_tables_from`, on any target. -/
theorem crc32_tables_from_correct (os : Nat) (crc : BitVec 32) (data : List (BitVec 8)) (real : data.length + 4096 < 2 ^ 64) :
    program.Returns os 2 [u32 crc, bytes data] (u32 (update crc data)) :=
  ⟨2 * data.length + 303, fun fuel h => tables_from_code os fuel crc data real h⟩

/-- The short-input code itself, `crc32_short_from`, on any target. -/
theorem crc32_short_from_correct (os : Nat) (crc : BitVec 32) (data : List (BitVec 8)) (real : data.length + 4096 < 2 ^ 64) :
    program.Returns os 3 [u32 crc, bytes data] (u32 (update crc data)) :=
  ⟨2 * data.length + 12, fun fuel h => short_code os fuel crc data real h⟩

/-- `crc32_from(crc32(a), b)` is `crc32` of `a` followed by `b`, as its documentation promises. -/
theorem update_append (crc : BitVec 32) (a b : List (BitVec 8)) : update (update crc a) b = update crc (a ++ b) := by
  simp [update, List.foldl_append]

end Crc32

#print axioms Crc32.crc32_correct
#print axioms Crc32.crc32_from_correct
#print axioms Crc32.crc32_from_correct_native
#print axioms Crc32.crc32_tables_from_correct
#print axioms Crc32.crc32_short_from_correct
#print axioms Crc32.update_append
