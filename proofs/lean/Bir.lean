/-!
# What Blood's compiled code means

`blood proof --lean` prints a function's compiled body (BIR, the form the compiler hands to its
backend) as a `Program`. This file says what running one does. It is part of what a proof trusts,
so it is written to be read, and it is executable, so it is tested against real Blood programs.

A run ends in one of four ways:

* `ok v`: the function returned `v`.
* `trap why`: Blood stopped the program on purpose, such as an out-of-range index.
* `stuck why`: the code did something this model gives no meaning to. That covers operations the
  model does not know, and, importantly, a check the compiler removed because it had *proved* it
  could not fail, when it does fail. In a real program that would be undefined behaviour.
* `timeout`: the model ran out of fuel.

A theorem that ends in `ok` therefore rules out traps, undefined behaviour and endless loops.
-/
namespace Bir

inductive Ty where
  | unit | bool
  | int (signed : Bool) (bits : Nat)
  | array (elem : Ty) (len : Nat)
  | slice (elem : Ty)
  | view (elem : Ty)
  | other (what : String)

/-- A value. An integer is its bits, as a plain number below `2 ^ width`. An array or a read-only
slice is the list of its items. -/
inductive Val where
  | unit
  | bool (b : Bool)
  | int (bits : Nat)
  | seq (items : List Val)
  | other (what : String)
  deriving Inhabited

/-- An array of integers. -/
def ints (ns : List Nat) : Val := .seq (ns.map .int)

/-- How a bounds check is compiled. `proved` means the compiler removed it. -/
inductive Bounds where
  | checked | proved | indexMax (max : Nat)

inductive Proj where
  | index (reg : Nat) (bounds : Bounds)
  | deref

inductive BinOp where
  | addChecked | subChecked | mulChecked
  | addWrap | subWrap | mulWrap
  | addNoWrap | subNoWrap | mulNoWrap
  | and | or | xor
  | shlChecked | shrChecked | shlInRange | shrInRange | shlWrap | shrWrap
  | eq | ne | lt | le | gt | ge

inductive UnOp where | boolNot | bitNot
inductive CastOp where | zext | trunc | bitcast

inductive Arg where
  | reg (r : Nat)
  | place (slot : Nat) (path : List Proj)

inductive Op where
  | nop
  | const (dst : Nat) (v : Val)
  | loadConst (dst : Nat) (const : Nat)
  | copy (dst src : Nat)
  | unary (dst : Nat) (ty : Ty) (op : UnOp) (src : Nat)
  | binary (dst : Nat) (ty : Ty) (op : BinOp) (lhs rhs : Nat)
  | cast (dst : Nat) (src dstTy : Ty) (op : CastOp) (reg : Nat)
  | loadPlace (dst slot : Nat) (path : List Proj)
  | storePlace (slot : Nat) (path : List Proj) (src : Nat)
  | takeSlot (dst slot : Nat)
  | checkBounds (slot : Nat) (path : List Proj) (index : Nat)
  | loadLe (dst width src index : Nat) (bounds : Bounds)
  | sliceSub (dst src start stop : Nat) (bounds : Bounds)
  | sliceLen (dst slot : Nat) (path : List Proj)
  | targetOs (dst : Nat)
  | call (dst fn : Nat) (args : List Arg)
  | unsupported (what : String)

inductive Term where
  | jump (block : Nat)
  | branch (cond yes no : Nat)
  | ret (reg : Nat)
  | trap (why : String)
  | unsupported (what : String)

structure Block where
  id : Nat
  ops : List Op
  term : Term

structure Fn where
  name : String
  /-- Why the model must not run this function at all; empty when it may. -/
  refused : String
  /-- The slot each argument arrives in. -/
  params : List Nat
  /-- The first one is where a call starts. -/
  blocks : List Block

structure Program where
  funs : List (Nat × Fn)
  consts : List Val

inductive Res (α : Type) where
  | ok (a : α)
  | trap (why : String)
  | stuck (why : String)
  | timeout

@[inline] def Res.bind (r : Res α) (f : α → Res β) : Res β :=
  match r with
  | .ok a => f a
  | .trap w => .trap w
  | .stuck w => .stuck w
  | .timeout => .timeout

instance : Monad Res where
  pure := .ok
  bind := Res.bind

/-- One call's registers and stack slots. `none` has never been written, or was moved out. -/
structure Frame where
  regs : Nat → Option Val
  slots : Nat → Option Val

def set (f : Nat → Option Val) (k : Nat) (v : Option Val) : Nat → Option Val :=
  fun i => if i = k then v else f i

def Frame.empty : Frame := ⟨fun _ => none, fun _ => none⟩
def Frame.setReg (s : Frame) (r : Nat) (v : Val) : Frame := { s with regs := set s.regs r (some v) }
def Frame.setSlot (s : Frame) (k : Nat) (v : Val) : Frame := { s with slots := set s.slots k (some v) }

def Frame.reg (s : Frame) (r : Nat) : Res Val :=
  match s.regs r with | some v => .ok v | none => .stuck "a register read before it is written"

def Frame.slot (s : Frame) (k : Nat) : Res Val :=
  match s.slots k with | some v => .ok v | none => .stuck "a slot read before it is written"

def asInt : Val → Res Nat
  | .int n => .ok n | _ => .stuck "not an integer"
def asBool : Val → Res Bool
  | .bool b => .ok b | _ => .stuck "not a bool"
def asSeq : Val → Res (List Val)
  | .seq vs => .ok vs | _ => .stuck "not a slice or array"

/-- Passes when `ok`. A failure traps where the compiler kept the check, and is undefined
behaviour where it removed the check. -/
def need (b : Bounds) (ok : Bool) : Res Unit :=
  if ok then .ok () else
    match b with
    | .checked => .trap "bounds_check"
    | _ => .stuck "undefined behaviour: a removed bounds check fails"

def item (vs : List Val) (i : Nat) (b : Bounds) : Res Val := do
  need b (decide (i < vs.length))
  match vs[i]? with | some v => .ok v | none => .stuck "unreachable"

def follow (s : Frame) (v : Val) : List Proj → Res Val
  | [] => .ok v
  | .deref :: rest => follow s v rest
  | .index r b :: rest => do
    let i ← asInt (← s.reg r)
    follow s (← item (← asSeq v) i b) rest

def readPlace (s : Frame) (slot : Nat) (path : List Proj) : Res Val := do
  follow s (← s.slot slot) path

def guardOr (ok : Bool) (bad : Res Nat) (v : Nat) : Res Nat := if ok then .ok v else bad

/-- Integer arithmetic at width `w`, on bits. -/
def arith (w : Nat) (op : BinOp) (a b : Nat) : Res Nat :=
  let over : Res Nat := .trap "integer_overflow"
  let far : Res Nat := .trap "shift_out_of_bounds"
  let ub : Res Nat := .stuck "undefined behaviour: a removed arithmetic check fails"
  match op with
  | .addChecked => guardOr (decide (a + b < 2 ^ w)) over (a + b)
  | .subChecked => guardOr (decide (b ≤ a)) over (a - b)
  | .mulChecked => guardOr (decide (a * b < 2 ^ w)) over (a * b)
  | .addNoWrap => guardOr (decide (a + b < 2 ^ w)) ub (a + b)
  | .subNoWrap => guardOr (decide (b ≤ a)) ub (a - b)
  | .mulNoWrap => guardOr (decide (a * b < 2 ^ w)) ub (a * b)
  | .addWrap => .ok ((a + b) % 2 ^ w)
  | .subWrap => .ok ((a + 2 ^ w - b) % 2 ^ w)
  | .mulWrap => .ok ((a * b) % 2 ^ w)
  | .and => .ok (a &&& b)
  | .or => .ok (a ||| b)
  | .xor => .ok (a ^^^ b)
  | .shlChecked => guardOr (decide (b < w)) far ((a <<< b) % 2 ^ w)
  | .shrChecked => guardOr (decide (b < w)) far (a >>> b)
  | .shlInRange => guardOr (decide (b < w)) ub ((a <<< b) % 2 ^ w)
  | .shrInRange => guardOr (decide (b < w)) ub (a >>> b)
  | .shlWrap => .ok ((a <<< (b % w)) % 2 ^ w)
  | .shrWrap => .ok (a >>> (b % w))
  | _ => .stuck "not arithmetic"

def compare? (op : BinOp) (a b : Nat) : Option Bool :=
  match op with
  | .eq => some (decide (a = b))
  | .ne => some (decide (a ≠ b))
  | .lt => some (decide (a < b))
  | .le => some (decide (a ≤ b))
  | .gt => some (decide (b < a))
  | .ge => some (decide (b ≤ a))
  | _ => none

/-- Only unsigned integers: a signed operand is outside the model. -/
def binary (ty : Ty) (op : BinOp) (x y : Val) : Res Val :=
  match ty with
  | .int false w => do
    let a ← asInt x
    let b ← asInt y
    match compare? op a b with
    | some r => .ok (.bool r)
    | none => do .ok (.int (← arith w op a b))
  | _ => .stuck "an operand type outside the model"

def unary (ty : Ty) (op : UnOp) (x : Val) : Res Val :=
  match ty, op with
  | .bool, .boolNot => do .ok (.bool (!(← asBool x)))
  | .int false w, .bitNot => do .ok (.int (2 ^ w - 1 - (← asInt x)))
  | _, _ => .stuck "an operand type outside the model"

def castVal (src dst : Ty) (op : CastOp) (x : Val) : Res Val :=
  match src, dst, op with
  | .int false _, .int _ _, .zext => do .ok (.int (← asInt x))
  | .int _ _, .int _ w, .trunc => do .ok (.int ((← asInt x) % 2 ^ w))
  | _, _, _ => .stuck "a cast outside the model"

/-- The `n` bytes at `i`, the lowest first, as one number. -/
def littleEndian (vs : List Val) (i : Nat) : Nat → Res Nat
  | 0 => .ok 0
  | n + 1 => do
    let lo ← asInt (← item vs i .proved)
    let hi ← littleEndian vs (i + 1) n
    .ok (lo + 256 * hi)

def argVal (s : Frame) : Arg → Res Val
  | .reg r => s.reg r
  | .place k path => readPlace s k path

def argVals (s : Frame) : List Arg → Res (List Val)
  | [] => .ok []
  | a :: rest => do
    let v ← argVal s a
    let vs ← argVals s rest
    .ok (v :: vs)

/-- What a run knows from outside: the constants, the target system and how to make a call. -/
structure Env where
  consts : List Val
  os : Nat
  call : Nat → List Val → Res Val

def step (e : Env) (s : Frame) : Op → Res Frame
  | .nop => .ok s
  | .const d v => .ok (s.setReg d v)
  | .loadConst d k =>
    match e.consts[k]? with | some v => .ok (s.setReg d v) | none => .stuck "no such constant"
  | .copy d r => do .ok (s.setReg d (← s.reg r))
  | .unary d ty op r => do .ok (s.setReg d (← unary ty op (← s.reg r)))
  | .binary d ty op a b => do .ok (s.setReg d (← binary ty op (← s.reg a) (← s.reg b)))
  | .cast d src dst op r => do .ok (s.setReg d (← castVal src dst op (← s.reg r)))
  | .loadPlace d k path => do .ok (s.setReg d (← readPlace s k path))
  | .storePlace k [] r => do .ok (s.setSlot k (← s.reg r))
  | .storePlace _ (_ :: _) _ => .stuck "a store into part of a value"
  | .takeSlot d k => do
    let v ← s.slot k
    .ok ({ s with slots := set s.slots k none }.setReg d v)
  | .checkBounds k path r => do
    let vs ← asSeq (← readPlace s k path)
    need .checked (decide ((← asInt (← s.reg r)) < vs.length))
    .ok s
  | .loadLe d n src idx b => do
    let vs ← asSeq (← s.reg src)
    let i ← asInt (← s.reg idx)
    need b (decide (i + n ≤ vs.length))
    .ok (s.setReg d (.int (← littleEndian vs i n)))
  | .sliceSub d src lo hi b => do
    let vs ← asSeq (← s.reg src)
    let i ← asInt (← s.reg lo)
    let j ← asInt (← s.reg hi)
    need b (decide (i ≤ j) && decide (j ≤ vs.length))
    .ok (s.setReg d (.seq ((vs.drop i).take (j - i))))
  | .sliceLen d k path => do .ok (s.setReg d (.int (← asSeq (← readPlace s k path)).length))
  | .targetOs d => .ok (s.setReg d (.int e.os))
  | .call d f args => do .ok (s.setReg d (← e.call f (← argVals s args)))
  | .unsupported what => .stuck what

def steps (e : Env) (s : Frame) : List Op → Res Frame
  | [] => .ok s
  | op :: rest => do steps e (← step e s op) rest

/-- Where a finished block goes: on to another block, or back to the caller. -/
inductive Next where
  | goto (block : Nat)
  | done (v : Val)

def leave (s : Frame) : Term → Res Next
  | .jump b => .ok (.goto b)
  | .branch c yes no => do if (← asBool (← s.reg c)) then .ok (.goto yes) else .ok (.goto no)
  | .ret r => do .ok (.done (← s.reg r))
  | .trap why => .trap why
  | .unsupported what => .stuck what

def Fn.block? (f : Fn) (id : Nat) : Option Block := f.blocks.find? (fun b => b.id == id)

def Program.fn? (p : Program) (k : Nat) : Option Fn :=
  (p.funs.find? (fun q => q.1 == k)).map (·.2)

def enter : Frame → List Nat → List Val → Option Frame
  | s, [], [] => some s
  | s, k :: ks, v :: vs => enter (s.setSlot k v) ks vs
  | _, _, _ => none

/-- Runs `f` from block `b`. Each block costs one unit of fuel, and so does each call. -/
def runFrom (p : Program) (os : Nat) : Nat → Fn → Frame → Nat → Res Val
  | 0, _, _, _ => .timeout
  | fuel + 1, f, s, b =>
    let call := fun k args =>
      match p.fn? k with
      | none => .stuck "no such function"
      | some g =>
        if g.refused != "" then .stuck g.refused else
        match enter .empty g.params args, g.blocks with
        | some s', b' :: _ => runFrom p os fuel g s' b'.id
        | _, _ => .stuck "a call that does not fit"
    match f.block? b with
    | none => .stuck "no such block"
    | some blk =>
      (steps ⟨p.consts, os, call⟩ s blk.ops).bind fun s' =>
        (leave s' blk.term).bind fun
          | .goto b' => runFrom p os fuel f s' b'
          | .done v => .ok v

/-- Calls function `k` of `p` on target `os` (Blood's numbering: 0 Linux, 1 macOS, 2 Windows,
3 WebAssembly). -/
def Program.run (p : Program) (os fuel k : Nat) (args : List Val) : Res Val :=
  match p.fn? k with
  | none => .stuck "no such function"
  | some g =>
    if g.refused != "" then .stuck g.refused else
    match enter .empty g.params args, g.blocks with
    | some s', b' :: _ => runFrom p os fuel g s' b'.id
    | _, _ => .stuck "a call that does not fit"

/-- `p`'s function `k`, given `args`, returns `v`: it finishes, without a trap and without
undefined behaviour, and adding fuel changes nothing. -/
def Program.Returns (p : Program) (os k : Nat) (args : List Val) (v : Val) : Prop :=
  ∃ enough, ∀ fuel, enough ≤ fuel → p.run os fuel k args = .ok v

end Bir
