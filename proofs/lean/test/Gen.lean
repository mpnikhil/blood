/-
Runs the model on many inputs and writes a Blood test that expects the same answers and the same
traps from real compiled code. See `run.sh`.
-/
import Ops
import Crc32Code
open Bir

def showVal : Res Val → String
  | .ok (.int n) => s!"{n}"
  | .trap w => s!"trap:{w}"
  | .stuck w => s!"STUCK {w}"
  | _ => "OTHER"

def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)

def bytes (ns : List Nat) : Val := ints ns
def go (p : Program) (args : List Val) : String := showVal (p.run 0 100000 0 args)

def table (name sig : String) (rows : List String) (check : String) : String :=
  s!"test \"{name}\" \{\n    let cases: [{sig}; {rows.length}] = [\n" ++
  String.join (rows.map (fun r => s!"        ({r}),\n")) ++ s!"    ]\n    for c in cases \{ {check} }\n}\n\n"

def data (n off : Nat) : List Nat := (List.range n).map fun i => ((i + off) * 97 + ((i + off) >>> 3) * 53 + 11) &&& 255

open Blood.std.zzops in
def main (args : List String) : IO Unit := do
  let mut s : UInt64 := 88172645463325252
  let mut mixes := []; let mut wr := []; let mut two := []; let mut idx := []; let mut cuts := []; let mut traps := []
  let mut nums : List (Nat × Nat × Nat × List Nat) := [(0,0,0,[0,0,0,0,0]), (4294967295,4294967295,31,[255,255,255,255,255]), (4294967295,1,32,[1,2,3,4,5]), (1,4294967295,33,[0,0,0,0,1]), (65536,65536,0,[9,9,9,9,9])]
  for i in [0:200] do
    s := next s; let a := (s >>> (if i % 3 == 0 then 50 else 32)).toNat
    s := next s; let b := (s >>> (if i % 2 == 0 then 50 else 32)).toNat
    s := next s; let k := (s >>> 40).toNat % 64
    s := next s
    let d := (List.range 5).map fun j => (s.toNat >>> (8 * j)) &&& 255
    nums := (a, b, k, d) :: nums
    if i % 10 == 0 then nums := (a, a, k, d) :: nums
  for (a, b, k, d) in nums do
    mixes := s!"{a}, {b}, {k}, {d}, {go mix.program [.int a, .int b, .int k, bytes d]}" :: mixes
    wr := s!"{a}, {b}, {k}, {go wraps.program [.int a, .int b, .int k]}, {go byte.program [.int a]}" :: wr
    for (nm, p, x, y) in [("adds", adds.program, a, b), ("subs", subs.program, a, b), ("muls", muls.program, a, b), ("shls", shls.program, a, k), ("shrs", shrs.program, a, k)] do
      let r := go p [.int x, .int y]
      if r.startsWith "trap:" then
        if traps.length < 60 then traps := s!"    std.test.expect_trap_msg(\"{r.drop 5}\", || -> () \{ assert std.zzops.{nm}({x}u32, {y}u32) == 0 })\n" :: traps
      else two := s!"\"{nm}\", {x}, {y}, {r}" :: two
  let d8 := [7, 11, 13, 17, 19, 23, 29, 250]
  for i in [0:11] do
    for (nm, p) in [("at", Blood.std.zzops.at.program), ("word", word.program)] do
      let r := go p [bytes d8, .int i]
      if r.startsWith "trap:" then traps := s!"    std.test.expect_trap_msg(\"{r.drop 5}\", || -> () \{ assert std.zzops.{nm}(D8, {i}u64) == 0 })\n" :: traps
      else idx := s!"\"{nm}\", {i}, {r}" :: idx
    for j in [0:11] do
      let r := go cut.program [bytes d8, .int i, .int j]
      if r.startsWith "trap:" then traps := s!"    std.test.expect_trap_msg(\"{r.drop 5}\", || -> () \{ assert std.zzops.cut(D8, {i}u64, {j}u64) == 0 })\n" :: traps
      else cuts := s!"{i}, {j}, {r}" :: cuts
  let mut tab := []; let mut short := []
  let p := Blood.std.hash.crc32.program
  let lens := List.range 150 ++ [255, 256, 300, 1023, 1024, 4095, 4096, 4097, 4160, 4175, 5000, 8191, 8192, 8193, 8300]
  for n in lens do
    s := next s; let c := (s >>> 32).toNat; let off := n * 7 % 31
    let d := bytes (data n off)
    let r := showVal (p.run 3 100000 1 [.int c, d])
    tab := s!"{c}, {n}, {off}, {r}" :: tab
    short := s!"{c}, {n}, {off}, {showVal (p.run 0 100000 3 [.int c, d])}" :: short
  let out := "namespace std;\n\nconst D8: [u8; 8] = [7, 11, 13, 17, 19, 23, 29, 250]\n\n" ++
    table "zz mix" "(u32, u32, u32, [u8; 5], u64)" mixes "assert std.zzops.mix(c.0, c.1, c.2, c.3) == c.4" ++
    table "zz wraps" "(u32, u32, u32, u32, u8)" wr "assert std.zzops.wraps(c.0, c.1, c.2) == c.3; assert std.zzops.byte(c.0) == c.4" ++
    table "zz two" "(str, u32, u32, u32)" two "let r = match c.0 { \"adds\" => std.zzops.adds(c.1, c.2), \"subs\" => std.zzops.subs(c.1, c.2), \"muls\" => std.zzops.muls(c.1, c.2), \"shls\" => std.zzops.shls(c.1, c.2), _ => std.zzops.shrs(c.1, c.2) }; assert r == c.3" ++
    table "zz at" "(str, u64, u32)" idx "assert (if c.0 == \"at\" { std.zzops.at(D8, c.1).to_u32() } else { std.zzops.word(D8, c.1) }) == c.2" ++
    table "zz cut" "(u64, u64, u64)" cuts "assert std.zzops.cut(D8, c.0, c.1) == c.2" ++
    table "zz crc tables" "(u32, u64, u64, u32)" tab "assert std.hash.crc32_tables_from(c.0, zz_data(c.1, c.2)) == c.3" ++
    table "zz crc short" "(u32, u64, u64, u32)" short "assert crc32_short_from(c.0, zz_data(c.1, c.2)) == c.3" ++
    "priv fn zz_data(n: u64, off: u64) -> Vec<u8> { [((((i + off) * 97) + ((i + off) >> 3) * 53 + 11) & 255).to_u8() for i in 0..n] }\n\ntest \"zz traps\" {\n    provide { std.test.TrapChild } {\n" ++ String.join traps ++ "    }\n}\n"
  IO.FS.writeFile (args.headD "zz_ops_tests.blood") out
  IO.println s!"mix {mixes.length} wraps {wr.length} two {two.length} idx {idx.length} cut {cuts.length} crc {tab.length}+{short.length} traps {traps.length}"
