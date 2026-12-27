import Crc32Proof
/-! The short-input path, which native builds use below 32 bytes. -/
namespace Crc32
open Sym Bir Blood.std.hash.crc32

theorem after_four (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (h : i + 4 ≤ d.length) :
    after d c (i + 4) = zeros 4 (wordAt d i ^^^ after d c i) := by
  rw [after_chunk _ _ _ _ h]
  refine (fold_word (after d c i) [byteAt d i, byteAt d (i + 1), byteAt d (i + 2), byteAt d (i + 3)] [] rfl).trans ?_
  simp only [sum, BitVec.xor_zero]; rfl

theorem short8 (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s)
    (cap : d.length + 4096 < 2 ^ 64) (h : i + 8 ≤ d.length) :
    ∃ s', At d c (i + 8) s' ∧ runFrom program os (fuel + 3) fn3 s 1 = runFrom program os (fuel + 1) fn3 s' 1 := by
  have hs : Fits (ctx (pick [(0, (after d c i).toNat), (1, i), (1023, (after d c (i + 8)).toNat)]) [d]) s (head []) := by
    same hs
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 2) (f := fn3) (b := 1) (t := .branch 10 3 4)
    (tables_ok _ _ _ _) rfl (ran (head []) fn3 1) hs (by back; omega)
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn3) (b := 3) (t := .jump 1)
    (tables_ok _ _ _ _) rfl (ran (head []) fn3 3) ⟨.nil, h1.2⟩ (by
      back
      have call := step8_code os fuel (wordAt d i ^^^ after d c i) (wordAt d (i + 4))
      rw [← after_eight d c i h] at call
      repeat' apply And.intro
      all_goals first | omega | exact call)
  refine ⟨s2, ?_, by rw [e1, rest_yes (h1.1 10 _ rfl) (by back; exact h), e2, rest_jump]⟩
  unfold At
  same h2

theorem short1 (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s)
    (cap : d.length + 4096 < 2 ^ 64) (h : i < d.length) :
    ∃ s', At d c (i + 1) s' ∧ runFrom program os (fuel + 2) fn3 s 10 = runFrom program os fuel fn3 s' 10 := by
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn3) (b := 10) (t := .branch 85 12 13)
    (tables_ok _ _ _ _) rfl (ran (head []) fn3 10) hs trivial
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel) (f := fn3) (b := 12) (t := .jump 10)
    (tables_ok _ _ _ _) rfl (ran (head []) fn3 12) ⟨.nil, h1.2⟩ (by back; side)
  refine ⟨s2, ?_, by rw [e1, rest_yes (h1.1 85 _ rfl) (by back; exact h), e2, rest_jump]⟩
  unfold At
  same h2
  back
  simp only [lo_rows, List.getD_cons_zero]
  exact congrArg Val.int (after_one d c i h).symm

theorem short_end (os fuel : Nat) (d : List (BitVec 8)) (c : BitVec 32) (i : Nat) (s : Frame) (hs : At d c i s) (small : ¬ i < d.length) :
    runFrom program os (fuel + 4) fn3 s 10 = .ok (.int (~~~ (after d c i)).toNat) := by
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := fuel + 3) (f := fn3) (b := 10) (t := .branch 85 12 13)
    (tables_ok _ _ _ _) rfl (ran (head []) fn3 10) hs trivial
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := fuel + 2) (f := fn3) (b := 13) (t := .jump 11)
    (tables_ok _ _ _ _) rfl (ran (head []) fn3 13) ⟨.nil, h1.2⟩ trivial
  obtain ⟨s3, h3, e3⟩ := block (p := program) (os := os) (fuel := fuel + 1) (f := fn3) (b := 11) (t := .jump 14)
    (tables_ok _ _ _ _) rfl (ran (head []) fn3 11) h2 trivial
  obtain ⟨s4, h4, e4⟩ := block (p := program) (os := os) (fuel := fuel) (f := fn3) (b := 14) (t := .ret 110)
    (tables_ok _ _ _ _) rfl (ran (head [(10, some .unit)]) fn3 14) ⟨.nil, h3.2⟩ trivial
  rw [e1, rest_no (h1.1 85 _ rfl) (by back; exact small), e2, rest_jump, e3, rest_jump, e4, rest_ret (h4.1 110 _ rfl)]
  back
  rw [← BitVec.xor_allOnes]; rfl

theorem short_loop1 (os : Nat) (d : List (BitVec 8)) (c : BitVec 32) (cap : d.length + 4096 < 2 ^ 64) (left : Nat) :
    ∀ fuel s i, d.length - i = left → i ≤ d.length → 2 * left + 4 ≤ fuel → At d c i s → Ends os d c fuel fn3 s 10 := by
  induction left using Nat.strongRecOn with
  | _ left ih =>
    intro fuel s i hl hi hf hs
    by_cases h : i < d.length
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      obtain ⟨s', hs', e⟩ := short1 os f d c i s hs cap h
      rw [Ends, e]; exact ih _ (by omega) f s' (i + 1) rfl (by omega) (by omega) hs'
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
      obtain rfl : i = d.length := by omega
      rw [Ends, short_end os f d c _ s hs h, after_all]

/-- After the 8-byte loop: at most one 4-byte step, then single bytes. -/
theorem short_mid (os : Nat) (d : List (BitVec 8)) (c : BitVec 32) (cap : d.length + 4096 < 2 ^ 64) (fuel i : Nat) (s : Frame)
    (hi : i ≤ d.length) (small : ¬ i + 8 ≤ d.length) (hf : 2 * (d.length - i) + 11 ≤ fuel) (hs : At d c i s) :
    Ends os d c fuel fn3 s 1 := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 7 := ⟨fuel - 7, by omega⟩
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := f + 6) (f := fn3) (b := 1) (t := .branch 10 3 4)
    (tables_ok _ _ _ _) rfl (ran (head []) fn3 1) hs (by back; omega)
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := f + 5) (f := fn3) (b := 4) (t := .jump 2)
    (tables_ok _ _ _ _) rfl (ran (head []) fn3 4) ⟨.nil, h1.2⟩ trivial
  obtain ⟨s3, h3, e3⟩ := block (p := program) (os := os) (fuel := f + 4) (f := fn3) (b := 2) (t := .jump 5)
    (tables_ok _ _ _ _) rfl (ran (head []) fn3 2) h2 trivial
  obtain ⟨s4, h4, e4⟩ := block (p := program) (os := os) (fuel := f + 3) (f := fn3) (b := 5) (t := .branch 35 7 8)
    (tables_ok _ _ _ _) rfl (ran (head [(8, some .unit)]) fn3 5) ⟨.nil, h3.2⟩ (by back; omega)
  have m4 : At d c i s4 := by unfold At; same h4
  rw [Ends, e1, rest_no (h1.1 10 _ rfl) (by back; exact small), e2, rest_jump, e3, rest_jump, e4]
  by_cases h : i + 4 ≤ d.length
  · rw [rest_yes (h4.1 35 _ rfl) (by back; exact h)]
    obtain ⟨s5, h5, e5⟩ := block (p := program) (os := os) (fuel := f + 2) (f := fn3) (b := 7) (t := .jump 9)
      (tables_ok _ _ _ _) rfl (ran (head []) fn3 7) m4 (by back; side)
    obtain ⟨s6, h6, e6⟩ := block (p := program) (os := os) (fuel := f + 1) (f := fn3) (b := 9) (t := .jump 10)
      (g := ctx (pick [(0, (after d c (i + 4)).toNat), (1, i + 4)]) [d])
      (tables_ok _ _ _ _) rfl (ran (head [(9, some .unit)]) fn3 9) (s := s5) (by
        same h5
        back
        have a := lookup4_rows 0 (wordAt d i ^^^ after d c i)
        rw [Nat.zero_add, ← after_four d c i h] at a
        simp only [lookup4, Nat.zero_add, Nat.xor_assoc] at a
        simp only [lo_rows, List.getD_cons_zero, List.getD_cons_succ, Nat.xor_assoc]
        exact congrArg Val.int a) trivial
    rw [e5, rest_jump, e6, rest_jump]
    exact short_loop1 os d c cap _ (f + 1) s6 (i + 4) rfl h (by omega) (by unfold At; same h6)
  · rw [rest_no (h4.1 35 _ rfl) (by back; exact h)]
    obtain ⟨s5, h5, e5⟩ := block (p := program) (os := os) (fuel := f + 2) (f := fn3) (b := 8) (t := .jump 6)
      (tables_ok _ _ _ _) rfl (ran (head []) fn3 8) m4 trivial
    obtain ⟨s6, h6, e6⟩ := block (p := program) (os := os) (fuel := f + 1) (f := fn3) (b := 6) (t := .jump 9)
      (tables_ok _ _ _ _) rfl (ran (head []) fn3 6) h5 trivial
    obtain ⟨s7, h7, e7⟩ := block (p := program) (os := os) (fuel := f) (f := fn3) (b := 9) (t := .jump 10)
      (tables_ok _ _ _ _) rfl (ran (head [(9, some .unit)]) fn3 9) ⟨.nil, h6.2⟩ trivial
    rw [e5, rest_jump, e6, rest_jump, e7, rest_jump]
    exact short_loop1 os d c cap _ f s7 i rfl hi (by omega) (by unfold At; same h7)

theorem short_loop8 (os : Nat) (d : List (BitVec 8)) (c : BitVec 32) (cap : d.length + 4096 < 2 ^ 64) (left : Nat) :
    ∀ fuel s i, d.length - i = left → i ≤ d.length → 2 * left + 11 ≤ fuel → At d c i s → Ends os d c fuel fn3 s 1 := by
  induction left using Nat.strongRecOn with
  | _ left ih =>
    intro fuel s i hl hi hf hs
    by_cases h : i + 8 ≤ d.length
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
      obtain ⟨s', hs', e⟩ := short8 os f d c i s hs cap h
      rw [Ends, e]; exact ih _ (by omega) (f + 1) s' (i + 8) rfl (by omega) (by omega) hs'
    · exact short_mid os d c cap fuel i s hi h (by omega) hs

/-- `crc32_short_from`. -/
theorem short_code (os fuel : Nat) (crc : BitVec 32) (d : List (BitVec 8)) (cap : d.length + 4096 < 2 ^ 64)
    (hf : 2 * d.length + 12 ≤ fuel) :
    program.run os fuel 3 [.int crc.toNat, ints (nats d)] = .ok (.int (update crc d).toNat) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hs : Fits (ctx (pick [(0, crc.toNat)]) [d]) ((Frame.empty.setSlot 0 (.int crc.toNat)).setSlot 1 (ints (nats d))) two :=
    ⟨.nil, .cons rfl (.cons rfl .nil)⟩
  rw [run_enter (f := fn3) rfl rfl rfl rfl]
  show runFrom program os (f + 1) fn3 _ 0 = _
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := f) (f := fn3) (b := 0) (t := .jump 1)
    (tables_ok _ _ _ _) rfl (ran two fn3 0) hs trivial
  rw [e1, rest_jump]
  refine short_loop8 os d (~~~ crc) cap _ f s1 0 rfl (Nat.zero_le _) (by omega) ?_
  unfold At
  same h1
  back
  rw [after_zero, ← BitVec.xor_allOnes, BitVec.toNat_xor]; rfl

/-- `std.hash.crc32_from` on any other target, below 32 bytes. -/
theorem from_code_short (os : Nat) (native : os ≠ wasm) (fuel : Nat) (crc : BitVec 32) (d : List (BitVec 8)) (short : d.length < 32)
    (hf : 100 ≤ fuel) :
    program.run os fuel 1 [.int crc.toNat, ints (nats d)] = .ok (.int (update crc d).toNat) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 6 := ⟨fuel - 6, by omega⟩
  have hs : Fits (ctx (pick [(0, crc.toNat), (1012, (update crc d).toNat)]) [d])
      ((Frame.empty.setSlot 0 (.int crc.toNat)).setSlot 1 (ints (nats d))) two := ⟨.nil, .cons rfl (.cons rfl .nil)⟩
  rw [run_enter (f := fn1) rfl rfl rfl rfl]
  show runFrom program os (f + 5 + 1) fn1 _ 0 = _
  obtain ⟨s0, h0, e0⟩ : ∃ s0, Fits (ctx (pick [(0, crc.toNat), (1012, (update crc d).toNat)]) [d]) s0 two ∧
      runFrom program os (f + 5 + 1) fn1 ((Frame.empty.setSlot 0 (.int crc.toNat)).setSlot 1 (ints (nats d))) 0 =
        runFrom program os (f + 5) fn1 s0 3 := by
    refine ⟨((((Frame.empty.setSlot 0 (.int crc.toNat)).setSlot 1 (ints (nats d))).setReg 0 (.int os)).setReg 1 (.int 3)).setReg 2
      (.bool (decide (os = 3))), ⟨.nil, hs.2⟩, ?_⟩
    rw [runFrom_steps (t := .branch 2 2 3) rfl rfl, rest_no rfl native]
  obtain ⟨s1, h1, e1⟩ := block (p := program) (os := os) (fuel := f + 4) (f := fn1) (b := 3) (t := .jump 1)
    (tables_ok _ _ _ _) rfl (ran two fn1 3) h0 trivial
  obtain ⟨s2, h2, e2⟩ := block (p := program) (os := os) (fuel := f + 3) (f := fn1) (b := 1) (t := .branch 9 5 6)
    (tables_ok _ _ _ _) rfl (ran two fn1 1) h1 trivial
  obtain ⟨s3, h3, e3⟩ := block (p := program) (os := os) (fuel := f + 2) (f := fn1) (b := 5) (t := .jump 7)
    (tables_ok _ _ _ _) rfl (ran two fn1 5) ⟨.nil, h2.2⟩ (by
      back; exact short_code _ _ _ _ (by omega) (by omega))
  obtain ⟨s4, h4, e4⟩ := block (p := program) (os := os) (fuel := f + 1) (f := fn1) (b := 7) (t := .jump 8)
    (tables_ok _ _ _ _) rfl (ran (⟨[], (2, some (.int (.atom 1012))) :: two.slots⟩ : F) fn1 7) ⟨.nil, h3.2⟩ trivial
  obtain ⟨s5, h5, e5⟩ := block (p := program) (os := os) (fuel := f) (f := fn1) (b := 8) (t := .ret 17)
    (tables_ok _ _ _ _) rfl (ran (⟨[], [(3, some (.int (.atom 1012)))]⟩ : F) fn1 8) (s := s4)
    (g := ctx (pick [(0, crc.toNat), (1012, (update crc d).toNat)]) [d]) (by same h4) trivial
  rw [e0, e1, rest_jump, e2, rest_yes (h2.1 9 _ rfl) (by back; exact short), e3, rest_jump, e4, rest_jump, e5,
    rest_ret (h5.1 17 _ rfl)]
  back

end Crc32
