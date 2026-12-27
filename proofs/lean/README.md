# Proofs about compiled Blood code

`Crc32.lean` states and proves that `std.hash.crc32` is right:

```lean
theorem crc32_correct (data : List (BitVec 8)) (real : data.length + 4096 < 2 ^ 64) :
    program.Returns wasm 0 [bytes data] (u32 (crc32 data))
```

For data of any content and any length a machine can hold, the compiled function returns the CRC-32 of
that data. It finishes, never traps, and never relies on a check that the compiler was wrong to remove.

`program` is not a rewrite of the function. It is the compiler's own output, printed by
`blood proof --lean std.hash.crc32`: 7 functions and 20 lookup tables.

## Checking it

```sh
proofs/lean/check.sh BLOOD             # export the code again, compare, check every proof
proofs/lean/test/run.sh BLOOD          # compare the model with real compiled code
```

`BLOOD` is a compiler built from this branch. Lean 4.27.0 is the only other thing needed (set `LEAN` if
it is not on `PATH`). There is no `sorry`, no `native_decide` and no solver: Lean's kernel checks every
step, and `check.sh` fails if a proof rests on anything but Lean's three standard axioms.

## What is proved

| Function | Where | Input |
|---|---|---|
| `std.hash.crc32`, `std.hash.crc32_from` | WebAssembly | every length |
| `std.hash.crc32_from` | every other target | shorter than 32 bytes |
| `std.hash.crc32_tables_from`, `crc32_short_from` | every target | every length |

Native builds hand 32 bytes or more to a processor instruction (`crc32_ieee_update`). That is **not**
covered.

## What you still have to trust

- **`Crc32Spec.lean`**, 30 lines: that this is what a CRC-32 is. It is the bit-by-bit definition, and it
  gives the published check value.
- **`Bir.lean`**: that this is what compiled Blood code means. `test/run.sh` compares it with real runs.
- **The printer**, `compiler/smt/lean.blood`: that it prints the code the compiler really uses.
- **The compiler before and after this point**: from source to this form, and from this form through LLVM
  to machine code or WebAssembly. A bug there is not ruled out.
- **Lean's kernel.**

`Sym.lean`, which runs compiled code on symbols, is not on the list. It is proved correct too.

## Files

| File | What |
|---|---|
| `Bir.lean` | The model: what each operation does, and when it traps or is undefined |
| `Crc32Spec.lean` | The definition of CRC-32 |
| `Crc32Code.lean` | Generated: the compiled code |
| `Sym.lean` | A proved symbolic executor for straight-line code, reusable for other functions |
| `Crc32Math.lean`, `Crc32Tables.lean` | Why table lookups work, and that the 20 tables are right |
| `Crc32Proof.lean`, `Crc32Short.lean` | The code, loop by loop |
| `Crc32.lean` | The results |
