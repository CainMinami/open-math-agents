import OMAReductions.R_e_pm_nc_R1

-- Step e-pm-nc.R1.H3: hypothesis H3 of reduction e-pm-nc.R1
-- Credit: @csjune

namespace EPMNC_H3

open OMA.S_e_pm_nc
open OMA.R_e_pm_nc_R1


/-! ## Section A: Hoisted Definitions -/

/-! ### Part 1 Definitions: Selector Circuit Layout and Construction -/

private def pow2CeilLog (m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else Nat.log2 (m - 1) + 1

private def pow2Ceil (m : ℕ) : ℕ :=
  2 ^ pow2CeilLog m

private def flatTreeGates (isOr : Bool) (base P : ℕ) : List Gate :=
  (List.range (P - 1)).map fun r =>
    if isOr then Gate.or (base + 2 * r) (base + 2 * r + 1)
    else Gate.and (base + 2 * r) (base + 2 * r + 1)

private def bs (n : ℕ) : ℕ := 1 + n * n
private def numBlocks (o0 n : ℕ) : ℕ := o0 / bs n
private def N2 (n : ℕ) : ℕ := pow2Ceil n
private def K2 (o0 n : ℕ) : ℕ := pow2Ceil (numBlocks o0 n)

private def cF (g0 : ℕ) : ℕ := g0
private def cT (g0 : ℕ) : ℕ := g0 + 1
private def outBase (g0 : ℕ) : ℕ := g0 + 2
private def blocksBase (g0 o0 : ℕ) : ℕ := g0 + 2 + o0

private def rowHas1Len (n : ℕ) : ℕ := 2 * N2 n - 1
private def rowHas2Len (n : ℕ) : ℕ := 2 * (N2 n * N2 n) - 1
private def rowStride (n : ℕ) : ℕ := rowHas1Len n + rowHas2Len n + 2
private def blockStride (n : ℕ) : ℕ := n * rowStride n + (2 * N2 n - 1)

private def bitGate (g0 n m i j : ℕ) : ℕ :=
  outBase g0 + m * bs n + 1 + i * n + j

private def rowBase (g0 o0 n m i : ℕ) : ℕ :=
  blocksBase g0 o0 + m * blockStride n + i * rowStride n

private def rowHas1Root (g0 o0 n m i : ℕ) : ℕ :=
  rowBase g0 o0 n m i + (2 * N2 n - 2)

private def rowHas2Base (g0 o0 n m i : ℕ) : ℕ :=
  rowBase g0 o0 n m i + rowHas1Len n

private def rowHas2Root (g0 o0 n m i : ℕ) : ℕ :=
  rowHas2Base g0 o0 n m i + (2 * (N2 n * N2 n) - 2)

private def rowNotHas2Gate (g0 o0 n m i : ℕ) : ℕ :=
  rowHas2Base g0 o0 n m i + rowHas2Len n

private def rowExact1Gate (g0 o0 n m i : ℕ) : ℕ :=
  rowHas2Base g0 o0 n m i + rowHas2Len n + 1

private def blockAndBase (g0 o0 n m : ℕ) : ℕ :=
  blocksBase g0 o0 + m * blockStride n + n * rowStride n

private def blockValidGate (g0 o0 n m : ℕ) : ℕ :=
  blockAndBase g0 o0 n m + (2 * N2 n - 2)

private def notValidBase (g0 o0 n : ℕ) : ℕ :=
  blocksBase g0 o0 + numBlocks o0 n * blockStride n

private def anyBase (g0 o0 n : ℕ) : ℕ :=
  notValidBase g0 o0 n + numBlocks o0 n

private def anyGate (g0 o0 n : ℕ) : ℕ :=
  anyBase g0 o0 n + (2 * K2 o0 n - 2)

private def firstBase (g0 o0 n : ℕ) : ℕ :=
  anyBase g0 o0 n + (2 * K2 o0 n - 1)

private def firstStride (o0 n : ℕ) : ℕ := 2 * K2 o0 n

private def firstNoEarlierRoot (g0 o0 n m : ℕ) : ℕ :=
  firstBase g0 o0 n + m * firstStride o0 n + (2 * K2 o0 n - 2)

private def firstValidGate (g0 o0 n m : ℕ) : ℕ :=
  firstBase g0 o0 n + m * firstStride o0 n + (2 * K2 o0 n - 1)

private def muxBase (g0 o0 n : ℕ) : ℕ :=
  firstBase g0 o0 n + numBlocks o0 n * firstStride o0 n

private def muxStride (o0 n : ℕ) : ℕ := 2 * K2 o0 n - 1

private def muxOutGate (g0 o0 n p : ℕ) : ℕ :=
  muxBase g0 o0 n + p * muxStride o0 n + (2 * K2 o0 n - 2)

private def totalGates (g0 o0 n : ℕ) : ℕ :=
  muxBase g0 o0 n + (n * n) * muxStride o0 n

private def rowGates (g0 o0 n m i : ℕ) : List Gate :=
  ((List.range (N2 n)).map fun j =>
    if j < n then Gate.or (bitGate g0 n m i j) (cF g0) else Gate.const false) ++
  flatTreeGates true (rowBase g0 o0 n m i) (N2 n) ++
  ((List.range (N2 n)).flatMap fun j1 =>
    (List.range (N2 n)).map fun j2 =>
      if j1 < n ∧ j2 < n ∧ j1 ≠ j2 then Gate.and (bitGate g0 n m i j1) (bitGate g0 n m i j2)
      else Gate.const false) ++
  flatTreeGates true (rowHas2Base g0 o0 n m i) (N2 n * N2 n) ++
  [Gate.not (rowHas2Root g0 o0 n m i),
   Gate.and (rowHas1Root g0 o0 n m i) (rowNotHas2Gate g0 o0 n m i)]

private def blockGates (g0 o0 n m : ℕ) : List Gate :=
  ((List.range n).flatMap fun i => rowGates g0 o0 n m i) ++
  ((List.range (N2 n)).map fun i =>
    if i < n then Gate.or (rowExact1Gate g0 o0 n m i) (cF g0) else Gate.const true) ++
  flatTreeGates false (blockAndBase g0 o0 n m) (N2 n)

private def notValidGates (g0 o0 n : ℕ) : List Gate :=
  (List.range (numBlocks o0 n)).map fun m => Gate.not (blockValidGate g0 o0 n m)

private def anyGates (g0 o0 n : ℕ) : List Gate :=
  ((List.range (K2 o0 n)).map fun m =>
    if m < numBlocks o0 n then Gate.or (blockValidGate g0 o0 n m) (cF g0) else Gate.const false) ++
  flatTreeGates true (anyBase g0 o0 n) (K2 o0 n)

private def firstBlockGates (g0 o0 n m : ℕ) : List Gate :=
  ((List.range (K2 o0 n)).map fun m' =>
    if m' < m then Gate.or (notValidBase g0 o0 n + m') (cF g0) else Gate.const true) ++
  flatTreeGates false (firstBase g0 o0 n + m * firstStride o0 n) (K2 o0 n) ++
  [Gate.and (blockValidGate g0 o0 n m) (firstNoEarlierRoot g0 o0 n m)]

private def muxBitGates (g0 o0 n p : ℕ) : List Gate :=
  ((List.range (K2 o0 n)).map fun m =>
    if m < numBlocks o0 n then
      Gate.and (firstValidGate g0 o0 n m) (outBase g0 + m * bs n + 1 + p)
    else Gate.const false) ++
  flatTreeGates true (muxBase g0 o0 n + p * muxStride o0 n) (K2 o0 n)

private def selectorExtraGates (g0 o0 n : ℕ) : List Gate :=
  ((List.range (numBlocks o0 n)).flatMap fun m => blockGates g0 o0 n m) ++
  notValidGates g0 o0 n ++
  anyGates g0 o0 n ++
  ((List.range (numBlocks o0 n)).flatMap fun m => firstBlockGates g0 o0 n m) ++
  ((List.range (n * n)).flatMap fun p => muxBitGates g0 o0 n p)

private def selectorCircuit (D : Circuit) (n : ℕ) : Circuit :=
  { gates := D.gates ++ [Gate.const false, Gate.const true] ++
      (D.outs.map fun o => Gate.or o (cF D.gates.length)) ++
      selectorExtraGates D.gates.length D.outs.length n
    outs := anyGate D.gates.length D.outs.length n ::
      (List.range (n * n)).map (muxOutGate D.gates.length D.outs.length n) }



/-! ## Hoisted Definitions for Parts 2 and 3 -/

/-! ### Part 2 Definitions: Input-Position Pigeonhole Snapshot -/

private abbrev WorkSnap (N : Machine) (V : Finset (Fin N.workTapes × ℕ)) :=
  Fin N.stateCount × (Fin N.workTapes → V) × (V → Fin N.symbolCount)

/-! ### Part 3 Definitions: Structured Binary Register Machine & TM Compiler -/

private def bitLen (v : ℕ) : ℕ :=
  if v = 0 then 0 else Nat.log2 v + 1

private def symBlank (N : Machine) : Fin (N.symbolCount + 3) :=
  ⟨N.blankSymbol.1, by omega⟩

private def symStart (N : Machine) : Fin (N.symbolCount + 3) :=
  ⟨N.symbolCount, by omega⟩

private def sym0 (N : Machine) : Fin (N.symbolCount + 3) :=
  ⟨N.symbolCount + 1, by omega⟩

private def sym1 (N : Machine) : Fin (N.symbolCount + 3) :=
  ⟨N.symbolCount + 2, by omega⟩

private def embSym (N : Machine) (s : Fin N.symbolCount) : Fin (N.symbolCount + 3) :=
  ⟨s.1, by omega⟩

private def projSym (N : Machine) (s : Fin (N.symbolCount + 3)) : Fin N.symbolCount :=
  if h : s.1 < N.symbolCount then ⟨s.1, h⟩ else N.blankSymbol

private def regTape {R : ℕ} {N : Machine} (r : Fin R) : Fin (R + 2 * N.workTapes) :=
  ⟨r.1, by omega⟩

private def bankTapeIdx {R : ℕ} {N : Machine} (b : Fin 2) (i : Fin N.workTapes) :
    Fin (R + 2 * N.workTapes) :=
  ⟨R + b.1 * N.workTapes + i.1, by
    have hb : b.1 ≤ 1 := by omega
    have hi : i.1 < N.workTapes := i.2
    nlinarith⟩

private def encRegTape (N : Machine) (v : ℕ) (p : ℕ) : Fin (N.symbolCount + 3) :=
  if p = 0 then symStart N
  else if p - 1 < bitLen v then
    if Nat.testBit v (p - 1) then sym1 N else sym0 N
  else symBlank N

private inductive Stmt (R : ℕ) where
  | nop : Stmt R
  | seq : Stmt R → Stmt R → Stmt R
  | inc : Fin R → Stmt R
  | dec : Fin R → Stmt R
  | emit : Bool → Stmt R
  | ifZero : Fin R → Stmt R → Stmt R → Stmt R
  | whilePos : Fin R → Stmt R → Stmt R
  | readUnaryN : Fin R → Stmt R
  | resetQ : Stmt R
  | stepN : Fin 2 → Fin R → Fin R → Fin R → Fin R → Stmt R

private structure AbsState (R : ℕ) (N : Machine) where
  regs : Fin R → ℕ
  inPosM : ℕ
  qN : Fin N.stateCount
  bankPos : Fin 2 → Fin N.workTapes → ℕ
  bankTape : Fin 2 → Fin N.workTapes → ℕ → Fin N.symbolCount
  bankVis : Fin 2 → Finset (Fin N.workTapes × ℕ)
  out : List Bool
  maxReg : ℕ

private def absInit (R : ℕ) (N : Machine) : AbsState R N where
  regs := fun _ => 0
  inPosM := 0
  qN := N.startState
  bankPos := fun _ _ => 0
  bankTape := fun _ _ _ => N.blankSymbol
  bankVis := fun _ => Finset.univ.image fun i => (i, 0)
  out := []
  maxReg := 0

private def optBoolCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private def stepNPost {R : ℕ} (rInPos rOut rHalt : Fin R)
    (mv : Move) (ob : Option Bool) (h : Bool) : Stmt R :=
  let s1 : Stmt R := match mv with
    | .left => .dec rInPos
    | .stay => .nop
    | .right => .inc rInPos
  let s2 : Stmt R := match ob with
    | none => .nop
    | some false => .inc rOut
    | some true => .seq (.inc rOut) (.inc rOut)
  let s3 : Stmt R := if h then .inc rHalt else .nop
  .seq s1 (.seq s2 s3)

private def absApplyStepN {R : ℕ} {N : Machine} (s : AbsState R N)
    (bank : Fin 2) (rInLt rInPos rOut rHalt : Fin R) : AbsState R N :=
  let inSym : Option Bool := if s.regs rInLt = 0 then none else some true
  let act := N.transition s.qN inSym (fun i => s.bankTape bank i (s.bankPos bank i))
  let newPos : Fin N.workTapes → ℕ := fun i => (act.workMove i).apply (s.bankPos bank i)
  let newTape : Fin N.workTapes → ℕ → Fin N.symbolCount := fun i p =>
    if p = s.bankPos bank i then act.write i else s.bankTape bank i p
  let newVis : Finset (Fin N.workTapes × ℕ) :=
    s.bankVis bank ∪ Finset.univ.image (fun i => (i, newPos i))
  let newInPos := act.inputMove.apply (s.regs rInPos)
  let r1 := Function.update s.regs rInPos newInPos
  let r2 := Function.update r1 rOut (r1 rOut + optBoolCode act.output)
  let r3 := Function.update r2 rHalt (r2 rHalt + if act.halt.isSome then 1 else 0)
  { regs := r3
    inPosM := s.inPosM
    qN := act.nextState
    bankPos := Function.update s.bankPos bank newPos
    bankTape := Function.update s.bankTape bank newTape
    bankVis := Function.update s.bankVis bank newVis
    out := s.out
    maxReg := max (max (max s.maxReg newInPos) (r1 rOut + optBoolCode act.output))
                  (r2 rHalt + if act.halt.isSome then 1 else 0) }

private inductive Exec {R : ℕ} (N : Machine) (n : ℕ) :
    Stmt R → AbsState R N → AbsState R N → Prop where
  | nop (s : AbsState R N) : Exec N n .nop s s
  | seq {a b : Stmt R} {s1 s2 s3 : AbsState R N} :
      Exec N n a s1 s2 → Exec N n b s2 s3 → Exec N n (.seq a b) s1 s3
  | inc (r : Fin R) (s : AbsState R N) :
      Exec N n (.inc r) s
        { s with
          regs := Function.update s.regs r (s.regs r + 1)
          maxReg := max s.maxReg (s.regs r + 1) }
  | dec (r : Fin R) (s : AbsState R N) :
      Exec N n (.dec r) s
        { s with
          regs := Function.update s.regs r (s.regs r - 1) }
  | emit (b : Bool) (s : AbsState R N) :
      Exec N n (.emit b) s { s with out := s.out ++ [b] }
  | ifZero_true {r : Fin R} {t f : Stmt R} {s s' : AbsState R N} :
      s.regs r = 0 → Exec N n t s s' → Exec N n (.ifZero r t f) s s'
  | ifZero_false {r : Fin R} {t f : Stmt R} {s s' : AbsState R N} :
      s.regs r ≠ 0 → Exec N n f s s' → Exec N n (.ifZero r t f) s s'
  | whilePos_zero {r : Fin R} {body : Stmt R} {s : AbsState R N} :
      s.regs r = 0 → Exec N n (.whilePos r body) s s
  | whilePos_pos {r : Fin R} {body : Stmt R} {s s1 s2 : AbsState R N} :
      s.regs r ≠ 0 → Exec N n body s s1 → Exec N n (.whilePos r body) s1 s2 →
      Exec N n (.whilePos r body) s s2
  | readUnaryN (r : Fin R) (s : AbsState R N) :
      s.inPosM = 0 →
      Exec N n (.readUnaryN r) s
        { s with
          regs := Function.update s.regs r (s.regs r + n)
          inPosM := n
          maxReg := max s.maxReg (s.regs r + n) }
  | resetQ (s : AbsState R N) :
      Exec N n .resetQ s { s with qN := N.startState }
  | stepN (bank : Fin 2) (rInLt rInPos rOut rHalt : Fin R) (s : AbsState R N)
      (hdisj1 : rInPos ≠ rOut) (hdisj2 : rInPos ≠ rHalt) (hdisj3 : rOut ≠ rHalt) :
      Exec N n (.stepN bank rInLt rInPos rOut rHalt) s
        (absApplyStepN s bank rInLt rInPos rOut rHalt)

private structure BlockAction (R : ℕ) (N : Machine) (S : ℕ) where
  nextPC : Fin (S + 1)
  nextQ : Fin N.stateCount
  write : Fin (R + 2 * N.workTapes) → Fin (N.symbolCount + 3)
  workMove : Fin (R + 2 * N.workTapes) → Move
  inputMove : Move
  output : Option Bool

private structure Block (R : ℕ) (N : Machine) where
  states : ℕ
  trans : Fin states → Fin N.stateCount → Option Bool →
    (Fin (R + 2 * N.workTapes) → Fin (N.symbolCount + 3)) →
    BlockAction R N states

private structure BlockConfig (R : ℕ) (N : Machine) (S : ℕ) where
  pc : Fin (S + 1)
  qN : Fin N.stateCount
  inputPos : ℕ
  workPos : Fin (R + 2 * N.workTapes) → ℕ
  workTape : Fin (R + 2 * N.workTapes) → ℕ → Fin (N.symbolCount + 3)
  output : List Bool
  visited : Finset (Fin (R + 2 * N.workTapes) × ℕ)

private def blockStep {R : ℕ} {N : Machine} (B : Block R N) (x : List Bool)
    (cfg : BlockConfig R N B.states) : BlockConfig R N B.states :=
  if h : cfg.pc.1 < B.states then
    let a := B.trans ⟨cfg.pc.1, h⟩ cfg.qN x[cfg.inputPos]?
      (fun t => cfg.workTape t (cfg.workPos t))
    let newPos := fun t => (a.workMove t).apply (cfg.workPos t)
    { pc := a.nextPC
      qN := a.nextQ
      inputPos := a.inputMove.apply cfg.inputPos
      workPos := newPos
      workTape := fun t p => if p = cfg.workPos t then a.write t else cfg.workTape t p
      output := cfg.output ++ a.output.toList
      visited := cfg.visited ∪ Finset.univ.image fun t => (t, newPos t) }
  else cfg

private def blockRun {R : ℕ} {N : Machine} (B : Block R N) (x : List Bool)
    (cfg : BlockConfig R N B.states) : ℕ → BlockConfig R N B.states
  | 0 => cfg
  | t + 1 => blockStep B x (blockRun B x cfg t)

private def shiftAction {R : ℕ} {N : Machine} {S1 S2 : ℕ}
    (off : ℕ) (exitPC : Fin (S2 + 1)) (hoff : off + S1 ≤ S2)
    (a : BlockAction R N S1) : BlockAction R N S2 :=
  { nextPC := if h : a.nextPC.1 < S1 then ⟨off + a.nextPC.1, by omega⟩ else exitPC
    nextQ := a.nextQ
    write := a.write
    workMove := a.workMove
    inputMove := a.inputMove
    output := a.output }

private def stayAction {R : ℕ} {N : Machine} {S : ℕ}
    (nextPC : Fin (S + 1)) (qN : Fin N.stateCount)
    (syms : Fin (R + 2 * N.workTapes) → Fin (N.symbolCount + 3))
    (iMove : Move := .stay) (out : Option Bool := none) : BlockAction R N S :=
  { nextPC := nextPC
    nextQ := qN
    write := syms
    workMove := fun _ => .stay
    inputMove := iMove
    output := out }

private def singleTapeAction {R : ℕ} {N : Machine} {S : ℕ}
    (nextPC : Fin (S + 1)) (qN : Fin N.stateCount)
    (syms : Fin (R + 2 * N.workTapes) → Fin (N.symbolCount + 3))
    (t : Fin (R + 2 * N.workTapes)) (w : Fin (N.symbolCount + 3)) (m : Move) :
    BlockAction R N S :=
  { nextPC := nextPC
    nextQ := qN
    write := Function.update syms t w
    workMove := Function.update (fun _ => .stay) t m
    inputMove := .stay
    output := none }

private def compileNop (R : ℕ) (N : Machine) : Block R N where
  states := 0
  trans := fun s => Fin.elim0 s

private def compileSeq {R : ℕ} {N : Machine} (B1 B2 : Block R N) : Block R N where
  states := B1.states + B2.states
  trans := fun s qN inSym syms =>
    if h : s.1 < B1.states then
      shiftAction 0 ⟨B1.states, by omega⟩ (by omega) (B1.trans ⟨s.1, h⟩ qN inSym syms)
    else
      shiftAction B1.states ⟨B1.states + B2.states, by omega⟩ (by omega)
        (B2.trans ⟨s.1 - B1.states, by omega⟩ qN inSym syms)

private def compileInc {R : ℕ} (N : Machine) (r : Fin R) : Block R N where
  states := 3
  trans := fun s qN _ syms =>
    let t := regTape (N := N) r
    let c := syms t
    match s.1 with
    | 0 => singleTapeAction ⟨1, by omega⟩ qN syms t c .right
    | 1 =>
      if c = sym1 N then singleTapeAction ⟨1, by omega⟩ qN syms t (sym0 N) .right
      else singleTapeAction ⟨2, by omega⟩ qN syms t (sym1 N) .left
    | _ =>
      if c = symStart N then singleTapeAction ⟨3, by omega⟩ qN syms t c .stay
      else singleTapeAction ⟨2, by omega⟩ qN syms t c .left

private def compileDec {R : ℕ} (N : Machine) (r : Fin R) : Block R N where
  states := 5
  trans := fun s qN _ syms =>
    let t := regTape (N := N) r
    let c := syms t
    match s.1 with
    | 0 => singleTapeAction ⟨1, by omega⟩ qN syms t c .right
    | 1 =>
      if c = symBlank N then singleTapeAction ⟨5, by omega⟩ qN syms t c .left
      else if c = sym0 N then singleTapeAction ⟨1, by omega⟩ qN syms t (sym1 N) .right
      else singleTapeAction ⟨2, by omega⟩ qN syms t (sym0 N) .right
    | 2 =>
      if c = symBlank N then singleTapeAction ⟨3, by omega⟩ qN syms t c .left
      else singleTapeAction ⟨4, by omega⟩ qN syms t c .left
    | 3 => singleTapeAction ⟨4, by omega⟩ qN syms t (symBlank N) .left
    | _ =>
      if c = symStart N then singleTapeAction ⟨5, by omega⟩ qN syms t c .stay
      else singleTapeAction ⟨4, by omega⟩ qN syms t c .left

private def compileEmit (R : ℕ) (N : Machine) (b : Bool) : Block R N where
  states := 1
  trans := fun _ qN _ syms => stayAction ⟨1, by omega⟩ qN syms .stay (some b)

private def compileIfZero {R : ℕ} {N : Machine} (r : Fin R) (Bt Bf : Block R N) : Block R N where
  states := 2 + Bt.states + Bf.states
  trans := fun s qN inSym syms =>
    let t := regTape (N := N) r
    let c := syms t
    if h0 : s.1 = 0 then
      singleTapeAction ⟨1, by omega⟩ qN syms t c .right
    else if h1 : s.1 = 1 then
      if c = symBlank N then
        singleTapeAction
          (if hpos : 0 < Bt.states then ⟨2, by omega⟩ else ⟨2 + Bt.states + Bf.states, by omega⟩)
          qN syms t c .left
      else
        singleTapeAction
          (if hpos : 0 < Bf.states then ⟨2 + Bt.states, by omega⟩ else ⟨2 + Bt.states + Bf.states, by omega⟩)
          qN syms t c .left
    else if h2 : s.1 < 2 + Bt.states then
      shiftAction 2 ⟨2 + Bt.states + Bf.states, by omega⟩ (by omega)
        (Bt.trans ⟨s.1 - 2, by omega⟩ qN inSym syms)
    else
      shiftAction (2 + Bt.states) ⟨2 + Bt.states + Bf.states, by omega⟩ (by omega)
        (Bf.trans ⟨s.1 - (2 + Bt.states), by omega⟩ qN inSym syms)

private def compileWhilePos {R : ℕ} {N : Machine} (r : Fin R) (Bb : Block R N) : Block R N where
  states := 2 + Bb.states
  trans := fun s qN inSym syms =>
    let t := regTape (N := N) r
    let c := syms t
    if h0 : s.1 = 0 then
      singleTapeAction ⟨1, by omega⟩ qN syms t c .right
    else if h1 : s.1 = 1 then
      if c = symBlank N then
        singleTapeAction ⟨2 + Bb.states, by omega⟩ qN syms t c .left
      else
        singleTapeAction
          (if hpos : 0 < Bb.states then ⟨2, by omega⟩ else ⟨0, by omega⟩)
          qN syms t c .left
    else
      shiftAction 2 ⟨0, by omega⟩ (by omega)
        (Bb.trans ⟨s.1 - 2, by omega⟩ qN inSym syms)

private def compileReadUnaryN {R : ℕ} (N : Machine) (r : Fin R) : Block R N :=
  let Bi := compileInc N r
  { states := 1 + Bi.states
    trans := fun s qN inSym syms =>
      if h0 : s.1 = 0 then
        match inSym with
        | none => stayAction ⟨1 + Bi.states, by omega⟩ qN syms .stay none
        | some _ => stayAction ⟨1, by omega⟩ qN syms .right none
      else
        shiftAction 1 ⟨0, by omega⟩ (by omega)
          (Bi.trans ⟨s.1 - 1, by omega⟩ qN inSym syms) }

private def compileResetQ (R : ℕ) (N : Machine) : Block R N where
  states := 1
  trans := fun _ _ _ syms => stayAction ⟨1, by omega⟩ N.startState syms .stay none

private def branchCode (mv : Move) (ob : Option Bool) (h : Bool) : Fin 18 :=
  let m : ℕ := match mv with | .left => 0 | .stay => 1 | .right => 2
  let o : ℕ := optBoolCode ob
  let b : ℕ := if h then 1 else 0
  ⟨(m * 3 + o) * 2 + b, by
    cases mv <;> (cases ob with | none => cases h <;> decide | some bb => cases bb <;> cases h <;> decide)⟩

private def decodeBranch (k : Fin 18) : Move × Option Bool × Bool :=
  let b : Bool := k.1 % 2 = 1
  let mo : ℕ := k.1 / 2
  let o : Option Bool := match mo % 3 with | 0 => none | 1 => some false | _ => some true
  let mv : Move := match mo / 3 with | 0 => .left | 1 => .stay | _ => .right
  (mv, o, b)

private def compileStepNPost {R : ℕ} (N : Machine) (rInPos rOut rHalt : Fin R)
    (mv : Move) (ob : Option Bool) (h : Bool) : Block R N :=
  let B1 := match mv with
    | .left => compileDec N rInPos
    | .stay => compileNop R N
    | .right => compileInc N rInPos
  let B2 := match ob with
    | none => compileNop R N
    | some false => compileInc N rOut
    | some true => compileSeq (compileInc N rOut) (compileInc N rOut)
  let B3 := if h then compileInc N rHalt else compileNop R N
  compileSeq B1 (compileSeq B2 B3)

private def branchBlock {R : ℕ} (N : Machine) (rInPos rOut rHalt : Fin R) (k : Fin 18) : Block R N :=
  let p := decodeBranch k
  compileStepNPost N rInPos rOut rHalt p.1 p.2.1 p.2.2

private def branchOffset {R : ℕ} (N : Machine) (rInPos rOut rHalt : Fin R) : ℕ → ℕ
  | 0 => 0
  | k + 1 => branchOffset N rInPos rOut rHalt k +
      if h : k < 18 then (branchBlock N rInPos rOut rHalt ⟨k, h⟩).states else 0

private def dispatchBranches {R : ℕ} (N : Machine) (rInPos rOut rHalt : Fin R)
    (total : ℕ) (htot : total = branchOffset N rInPos rOut rHalt 18)
    (k : ℕ) (s : Fin total) (qN : Fin N.stateCount) (inSym : Option Bool)
    (syms : Fin (R + 2 * N.workTapes) → Fin (N.symbolCount + 3)) :
    BlockAction R N total :=
  match k with
  | 0 => stayAction ⟨total, by omega⟩ qN syms
  | k' + 1 =>
    if hlt : s.1 < branchOffset N rInPos rOut rHalt k' then
      dispatchBranches N rInPos rOut rHalt total htot k' s qN inSym syms
    else if hk : k' < 18 then
      let off := branchOffset N rInPos rOut rHalt k'
      let Bk := branchBlock N rInPos rOut rHalt ⟨k', hk⟩
      if hs : s.1 - off < Bk.states then
        have hoff : off + Bk.states ≤ total := by
          rw [htot]
          have hstep : branchOffset N rInPos rOut rHalt (k' + 1) = off + Bk.states := by
            simp [branchOffset, hk, off, Bk]
          rw [← hstep]
          have hmono : ∀ a b, a ≤ b → branchOffset N rInPos rOut rHalt a ≤ branchOffset N rInPos rOut rHalt b := by
            intro a b hab
            induction hab with
            | refl => exact le_refl _
            | step _ ih => simp only [branchOffset]; omega
          exact hmono (k' + 1) 18 (by omega)
        shiftAction off ⟨total, by omega⟩ hoff (Bk.trans ⟨s.1 - off, hs⟩ qN inSym syms)
      else stayAction ⟨total, by omega⟩ qN syms
    else stayAction ⟨total, by omega⟩ qN syms

private def compileStepN {R : ℕ} (N : Machine) (bank : Fin 2)
    (rInLt rInPos rOut rHalt : Fin R) : Block R N :=
  let tot := branchOffset N rInPos rOut rHalt 18
  { states := 4 + tot
    trans := fun s qN inSym syms =>
      let tLt := regTape (N := N) rInLt
      if h0 : s.1 = 0 then
        singleTapeAction ⟨1, by omega⟩ qN syms tLt (syms tLt) .right
      else if h1 : s.1 = 1 then
        if syms tLt = symBlank N then
          singleTapeAction ⟨2, by omega⟩ qN syms tLt (syms tLt) .left
        else
          singleTapeAction ⟨3, by omega⟩ qN syms tLt (syms tLt) .left
      else if h2 : s.1 = 2 ∨ s.1 = 3 then
        let nIn : Option Bool := if s.1 = 2 then none else some true
        let act := N.transition qN nIn (fun i => projSym N (syms (bankTapeIdx bank i)))
        let k := branchCode act.inputMove act.output act.halt.isSome
        let off := branchOffset N rInPos rOut rHalt k.1
        let Bk := branchBlock N rInPos rOut rHalt k
        let target : Fin (4 + tot + 1) :=
          if hpos : 0 < Bk.states then
            ⟨4 + off, by
              have hle : off + Bk.states ≤ tot := by
                have hstep : branchOffset N rInPos rOut rHalt (k.1 + 1) = off + Bk.states := by
                  simp [branchOffset, k.2, off, Bk]
                have hmono : ∀ a b, a ≤ b →
                    branchOffset N rInPos rOut rHalt a ≤ branchOffset N rInPos rOut rHalt b := by
                  intro a b hab
                  induction hab with
                  | refl => exact le_refl _
                  | step _ ih => simp only [branchOffset]; omega
                exact hstep ▸ hmono (k.1 + 1) 18 (by omega)
              omega⟩
          else ⟨4 + tot, by omega⟩
        { nextPC := target
          nextQ := act.nextState
          write := fun t =>
            if h : R + bank.1 * N.workTapes ≤ t.1 ∧ t.1 < R + (bank.1 + 1) * N.workTapes then
              embSym N (act.write ⟨t.1 - (R + bank.1 * N.workTapes), by
                have := Nat.add_mul bank.1 1 N.workTapes; omega⟩)
            else syms t
          workMove := fun t =>
            if h : R + bank.1 * N.workTapes ≤ t.1 ∧ t.1 < R + (bank.1 + 1) * N.workTapes then
              act.workMove ⟨t.1 - (R + bank.1 * N.workTapes), by
                have := Nat.add_mul bank.1 1 N.workTapes; omega⟩
            else .stay
          inputMove := .stay
          output := none }
      else
        shiftAction 4 ⟨4 + tot, by omega⟩ (by omega)
          (dispatchBranches N rInPos rOut rHalt tot rfl 18 ⟨s.1 - 4, by omega⟩ qN inSym syms) }

private def compileStmt {R : ℕ} (N : Machine) : Stmt R → Block R N
  | .nop => compileNop R N
  | .seq a b => compileSeq (compileStmt N a) (compileStmt N b)
  | .inc r => compileInc N r
  | .dec r => compileDec N r
  | .emit b => compileEmit R N b
  | .ifZero r t f => compileIfZero r (compileStmt N t) (compileStmt N f)
  | .whilePos r body => compileWhilePos r (compileStmt N body)
  | .readUnaryN r => compileReadUnaryN N r
  | .resetQ => compileResetQ R N
  | .stepN bank rInLt rInPos rOut rHalt => compileStepN N bank rInLt rInPos rOut rHalt

private def toMachine {R : ℕ} {N : Machine} (B : Block R N) : Machine where
  workTapes := R + 2 * N.workTapes
  stateCount := (B.states + 2) * N.stateCount
  symbolCount := N.symbolCount + 3
  startState := ⟨N.startState.1, by
    have h1 : N.startState.1 < N.stateCount := N.startState.2
    have h2 : 1 ≤ B.states + 2 := by omega
    nlinarith⟩
  blankSymbol := symBlank N
  transition := fun st inSym syms =>
    have hq_pos : 0 < N.stateCount := Nat.pos_of_ne_zero (by intro h; exact Fin.elim0 (h ▸ N.startState))
    let pc := st.1 / N.stateCount
    let qN : Fin N.stateCount := ⟨st.1 % N.stateCount, Nat.mod_lt _ hq_pos⟩
    if h0 : pc = 0 then
      { nextState := ⟨1 * N.stateCount + N.startState.1, by
          have : N.startState.1 < N.stateCount := N.startState.2
          have : 2 ≤ B.states + 2 := by omega
          nlinarith⟩
        write := fun t => if t.1 < R then symStart N else syms t
        workMove := fun _ => .stay
        inputMove := .stay
        output := none
        halt := none }
    else if h1 : pc - 1 < B.states then
      let a := B.trans ⟨pc - 1, h1⟩ qN inSym syms
      { nextState := ⟨(a.nextPC.1 + 1) * N.stateCount + a.nextQ.1, by
          have hna : a.nextPC.1 + 1 < B.states + 2 := by have := a.nextPC.2; omega
          have hnq : a.nextQ.1 < N.stateCount := a.nextQ.2
          have hmul : (a.nextPC.1 + 1 + 1) * N.stateCount ≤ (B.states + 2) * N.stateCount :=
            Nat.mul_le_mul_right _ hna
          rw [Nat.succ_mul] at hmul; omega⟩
        write := a.write
        workMove := a.workMove
        inputMove := a.inputMove
        output := a.output
        halt := none }
    else
      { nextState := st
        write := syms
        workMove := fun _ => .stay
        inputMove := .stay
        output := none
        halt := some true }

private def regCells (R : ℕ) (N : Machine) (M : ℕ) : Finset (Fin (R + 2 * N.workTapes) × ℕ) :=
  (Finset.univ : Finset (Fin R)).biUnion fun r =>
    (Finset.range (M + 1)).image fun p => (regTape (N := N) r, p)

private def embBankVis {R : ℕ} {N : Machine} (b : Fin 2)
    (V : Finset (Fin N.workTapes × ℕ)) : Finset (Fin (R + 2 * N.workTapes) × ℕ) :=
  V.image fun c => (bankTapeIdx b c.1, c.2)

private def RegOk {R : ℕ} {N : Machine} {S : ℕ}
    (cfg : BlockConfig R N S) (s : AbsState R N) : Prop :=
  cfg.qN = s.qN ∧
  cfg.inputPos = s.inPosM ∧
  cfg.output = s.out ∧
  (∀ r : Fin R, cfg.workPos (regTape r) = 0 ∧ cfg.workTape (regTape r) = encRegTape N (s.regs r)) ∧
  (∀ b : Fin 2, ∀ i : Fin N.workTapes,
    cfg.workPos (bankTapeIdx b i) = s.bankPos b i ∧
    (i, s.bankPos b i) ∈ s.bankVis b ∧
    ∀ p, cfg.workTape (bankTapeIdx b i) p = embSym N (s.bankTape b i p)) ∧
  (∀ r : Fin R, s.regs r ≤ s.maxReg) ∧
  cfg.visited ⊆ regCells R N (bitLen s.maxReg + 2) ∪ embBankVis 0 (s.bankVis 0) ∪ embBankVis 1 (s.bankVis 1)


/-! ## Part 4 Hoisted Definitions: Register Bank, Macros, and `selectorProg` -/

private abbrev RegIdx := Fin 40

private def rN : RegIdx := ⟨0, by decide⟩
private def rG0 : RegIdx := ⟨1, by decide⟩
private def rO0 : RegIdx := ⟨2, by decide⟩
private def rN2 : RegIdx := ⟨3, by decide⟩
private def rN2Sq : RegIdx := ⟨4, by decide⟩
private def rBS : RegIdx := ⟨5, by decide⟩
private def rK : RegIdx := ⟨6, by decide⟩
private def rK2 : RegIdx := ⟨7, by decide⟩
private def rRowStr : RegIdx := ⟨8, by decide⟩
private def rBlkStr : RegIdx := ⟨9, by decide⟩
private def rBlocksB : RegIdx := ⟨10, by decide⟩
private def rNotValB : RegIdx := ⟨11, by decide⟩
private def rAnyB : RegIdx := ⟨12, by decide⟩
private def rFstB : RegIdx := ⟨13, by decide⟩
private def rMuxB : RegIdx := ⟨14, by decide⟩
private def rTotal : RegIdx := ⟨15, by decide⟩
private def rNSq : RegIdx := ⟨16, by decide⟩

private def rInPos : RegIdx := ⟨17, by decide⟩
private def rInLt : RegIdx := ⟨18, by decide⟩
private def rOut : RegIdx := ⟨19, by decide⟩
private def rHalt : RegIdx := ⟨20, by decide⟩
private def rWait : RegIdx := ⟨21, by decide⟩
private def rTag : RegIdx := ⟨22, by decide⟩

private def rLoop1 : RegIdx := ⟨23, by decide⟩
private def rRem1 : RegIdx := ⟨24, by decide⟩
private def rLoop2 : RegIdx := ⟨25, by decide⟩
private def rRem2 : RegIdx := ⟨26, by decide⟩
private def rLoop3 : RegIdx := ⟨27, by decide⟩
private def rRem3 : RegIdx := ⟨28, by decide⟩
private def rLoop4 : RegIdx := ⟨29, by decide⟩
private def rRem4 : RegIdx := ⟨30, by decide⟩

private def rArgA : RegIdx := ⟨31, by decide⟩
private def rArgB : RegIdx := ⟨32, by decide⟩
private def rCond : RegIdx := ⟨33, by decide⟩
private def rTreeIdx : RegIdx := ⟨34, by decide⟩
private def rTreeRem : RegIdx := ⟨35, by decide⟩
private def rT0 : RegIdx := ⟨36, by decide⟩
private def rT1 : RegIdx := ⟨37, by decide⟩
private def rT2 : RegIdx := ⟨38, by decide⟩
private def rT3 : RegIdx := ⟨39, by decide⟩

private def stSeqs {R : ℕ} : List (Stmt R) → Stmt R
  | [] => .nop
  | [s] => s
  | s :: ss => .seq s (stSeqs ss)

private def stClear {R : ℕ} (r : Fin R) : Stmt R :=
  .whilePos r (.dec r)

private def stAddConst {R : ℕ} (r : Fin R) : ℕ → Stmt R
  | 0 => .nop
  | c + 1 => .seq (stAddConst r c) (.inc r)

private def stSetConst {R : ℕ} (r : Fin R) (c : ℕ) : Stmt R :=
  .seq (stClear r) (stAddConst r c)

private def stMoveAdd {R : ℕ} (dst src : Fin R) : Stmt R :=
  .whilePos src (.seq (.dec src) (.inc dst))

private def stCopy {R : ℕ} (dst src tmp : Fin R) : Stmt R :=
  stSeqs [stClear dst, stClear tmp,
    .whilePos src (stSeqs [.dec src, .inc dst, .inc tmp]),
    stMoveAdd src tmp]

private def stAddTo {R : ℕ} (dst src tmp : Fin R) : Stmt R :=
  stSeqs [stClear tmp,
    .whilePos src (stSeqs [.dec src, .inc dst, .inc tmp]),
    stMoveAdd src tmp]

private def stSubTo {R : ℕ} (dst src tmp : Fin R) : Stmt R :=
  stSeqs [stClear tmp,
    .whilePos src (stSeqs [.dec src, .dec dst, .inc tmp]),
    stMoveAdd src tmp]

private def stMul {R : ℕ} (dst a b t0 t1 : Fin R) : Stmt R :=
  stSeqs [stClear dst, stCopy t0 a t1,
    .whilePos t0 (.seq (.dec t0) (stAddTo dst b t1))]

private def stCmpLt {R : ℕ} (dst a b t0 t1 : Fin R) : Stmt R :=
  stSeqs [stCopy t0 b t1, stSubTo t0 a t1, stClear dst,
    .ifZero t0 .nop (.inc dst), stClear t0]

private def stCmpNe {R : ℕ} (dst a b t0 t1 : Fin R) : Stmt R :=
  stSeqs [stCmpLt dst a b t0 t1, .ifZero dst (stCmpLt dst b a t0 t1) .nop]

private def stDiv {R : ℕ} (dst a b t0 t1 t2 t3 : Fin R) : Stmt R :=
  let setContinue : Stmt R :=
    stSeqs [stCmpLt t1 t0 b t2 t3, stSetConst t2 1, .ifZero t1 .nop (.dec t2)]
  stSeqs [stClear dst, stCopy t0 a t1, setContinue,
    .whilePos t2 (stSeqs [stSubTo t0 b t3, .inc dst, setContinue]),
    stClear t0, stClear t1]

private def stPow2Ceil {R : ℕ} (dst a t0 t1 t2 : Fin R) : Stmt R :=
  stSeqs [stSetConst dst 1, stCmpLt t0 dst a t1 t2,
    .whilePos t0 (stSeqs [stCopy t1 dst t2, stAddTo dst t1 t2, stCmpLt t0 dst a t1 t2])]

private def stEmitBits {R : ℕ} : List Bool → Stmt R
  | [] => .nop
  | b :: bs => .seq (.emit b) (stEmitBits bs)

private def stEmitCodeNat {R : ℕ} (r tmp : Fin R) : Stmt R :=
  stSeqs [stClear tmp,
    .whilePos r (stSeqs [.dec r, .inc tmp, .emit true]),
    .emit false, stMoveAdd r tmp]

private def stEmitConst {R : ℕ} (b : Bool) : Stmt R :=
  stEmitBits (encodeGate (.const b))

private def stEmitNot {R : ℕ} (a tmp : Fin R) : Stmt R :=
  stSeqs [stEmitBits (codeNat 4), stEmitCodeNat a tmp]

private def stEmitAnd {R : ℕ} (a b tmp : Fin R) : Stmt R :=
  stSeqs [stEmitBits (codeNat 2), stEmitCodeNat a tmp, stEmitCodeNat b tmp]

private def stEmitOr {R : ℕ} (a b tmp : Fin R) : Stmt R :=
  stSeqs [stEmitBits (codeNat 3), stEmitCodeNat a tmp, stEmitCodeNat b tmp]

private def stForRange {R : ℕ} (idx lim rem tmp : Fin R) (body : Stmt R) : Stmt R :=
  stSeqs [stClear idx, stCopy rem lim tmp,
    .whilePos rem (stSeqs [body, .inc idx, .dec rem])]

private def stEmitFlatTree (isOr : Bool) (rBase rP : RegIdx) : Stmt 40 :=
  stSeqs [
    stClear rTreeIdx,
    stCopy rTreeRem rP rT0,
    .dec rTreeRem,
    .whilePos rTreeRem (stSeqs [
      stCopy rT2 rBase rT0,
      stAddTo rT2 rTreeIdx rT0,
      stAddTo rT2 rTreeIdx rT0,
      stCopy rT3 rT2 rT0,
      .inc rT3,
      if isOr then stEmitOr rT2 rT3 rT0 else stEmitAnd rT2 rT3 rT0,
      .inc rTreeIdx,
      .dec rTreeRem
    ])
  ]

/-! ### Stream Pullers, Pass 1, Layout Computation, Pass 2, Phase 3, `selectorProg` -/

private def stPullBit (bank : Fin 2) : Stmt 40 :=
  stSeqs [
    stSetConst rWait 1,
    stClear rOut,
    .whilePos rWait (stSeqs [
      stCmpLt rInLt rInPos rN rT0 rT1,
      .stepN bank rInLt rInPos rOut rHalt,
      .ifZero rOut .nop (.dec rWait)
    ])
  ]

private def stReadCodeNat (bank : Fin 2) (dst : RegIdx) : Stmt 40 :=
  stSeqs [
    stClear dst,
    stPullBit bank,
    .dec rOut,
    .whilePos rOut (stSeqs [.inc dst, stPullBit bank, .dec rOut])
  ]

private def stSkipCodeNat (bank : Fin 2) : Stmt 40 :=
  stSeqs [
    stPullBit bank,
    .dec rOut,
    .whilePos rOut (stSeqs [stPullBit bank, .dec rOut])
  ]

private def stSkipGate (bank : Fin 2) : Stmt 40 :=
  stSeqs [
    stReadCodeNat bank rTag,
    .ifZero rTag (stSkipCodeNat bank) (
      stSeqs [.dec rTag,
        .ifZero rTag (stPullBit bank) (
          stSeqs [.dec rTag,
            .ifZero rTag (stSeqs [stSkipCodeNat bank, stSkipCodeNat bank]) (
              stSeqs [.dec rTag,
                .ifZero rTag (stSeqs [stSkipCodeNat bank, stSkipCodeNat bank])
                  (stSkipCodeNat bank)])])])
  ]

private def stFwdBit (bank : Fin 2) : Stmt 40 :=
  stSeqs [
    stPullBit bank,
    .dec rOut,
    .ifZero rOut (.emit false) (.emit true)
  ]

private def stFwdCodeNat (bank : Fin 2) : Stmt 40 :=
  stSeqs [
    stPullBit bank,
    .dec rOut,
    .whilePos rOut (stSeqs [.emit true, stPullBit bank, .dec rOut]),
    .emit false
  ]

private def stFwdCodeNatRead (bank : Fin 2) (dst : RegIdx) : Stmt 40 :=
  stSeqs [
    stClear dst,
    stPullBit bank,
    .dec rOut,
    .whilePos rOut (stSeqs [.emit true, .inc dst, stPullBit bank, .dec rOut]),
    .emit false
  ]

private def stFwdGate (bank : Fin 2) : Stmt 40 :=
  stSeqs [
    stFwdCodeNatRead bank rTag,
    .ifZero rTag (stFwdCodeNat bank) (
      stSeqs [.dec rTag,
        .ifZero rTag (stFwdBit bank) (
          stSeqs [.dec rTag,
            .ifZero rTag (stSeqs [stFwdCodeNat bank, stFwdCodeNat bank]) (
              stSeqs [.dec rTag,
                .ifZero rTag (stSeqs [stFwdCodeNat bank, stFwdCodeNat bank])
                  (stFwdCodeNat bank)])])])
  ]

private def pass1Prog : Stmt 40 :=
  stSeqs [
    .readUnaryN rN,
    stReadCodeNat 0 rG0,
    stCopy rRem1 rG0 rT0,
    .whilePos rRem1 (stSeqs [stSkipGate 0, .dec rRem1]),
    stReadCodeNat 0 rO0,
    stClear rInPos,
    stClear rHalt,
    .resetQ
  ]

private def computeLayoutPart1 : Stmt 40 :=
  stSeqs [
    stPow2Ceil rN2 rN rT0 rT1 rT2,
    stMul rN2Sq rN2 rN2 rT0 rT1,
    stMul rNSq rN rN rT0 rT1,
    stCopy rBS rNSq rT0,
    .inc rBS,
    stDiv rK rO0 rBS rT0 rT1 rT2 rT3,
    stPow2Ceil rK2 rK rT0 rT1 rT2,
    -- rRowStr = (2 * rN2 - 1) + (2 * rN2Sq - 1) + 2 = 2 * rN2 + 2 * rN2Sq
    stCopy rRowStr rN2 rT0,
    stAddTo rRowStr rN2 rT0,
    stAddTo rRowStr rN2Sq rT0,
    stAddTo rRowStr rN2Sq rT0,
    -- rBlkStr = rN * rRowStr + (2 * rN2 - 1)
    stMul rBlkStr rN rRowStr rT0 rT1,
    stAddTo rBlkStr rN2 rT0,
    stAddTo rBlkStr rN2 rT0,
    .dec rBlkStr
  ]

private def computeLayoutPart2 : Stmt 40 :=
  stSeqs [
    -- rBlocksB = rG0 + 2 + rO0
    stCopy rBlocksB rG0 rT0,
    .inc rBlocksB, .inc rBlocksB,
    stAddTo rBlocksB rO0 rT0,
    -- rNotValB = rBlocksB + rK * rBlkStr
    stMul rT2 rK rBlkStr rT0 rT1,
    stCopy rNotValB rBlocksB rT0,
    stAddTo rNotValB rT2 rT0,
    -- rAnyB = rNotValB + rK
    stCopy rAnyB rNotValB rT0,
    stAddTo rAnyB rK rT0,
    -- rFstB = rAnyB + (2 * rK2 - 1)
    stCopy rFstB rAnyB rT0,
    stAddTo rFstB rK2 rT0,
    stAddTo rFstB rK2 rT0,
    .dec rFstB,
    -- rMuxB = rFstB + rK * (2 * rK2)
    stCopy rArgA rK2 rT0,
    stAddTo rArgA rK2 rT0,
    stMul rT2 rK rArgA rT0 rT1,
    stCopy rMuxB rFstB rT0,
    stAddTo rMuxB rT2 rT0,
    -- rTotal = rMuxB + rNSq * (2 * rK2 - 1)
    .dec rArgA,
    stMul rT2 rNSq rArgA rT0 rT1,
    stCopy rTotal rMuxB rT0,
    stAddTo rTotal rT2 rT0
  ]

private def computeLayoutProg : Stmt 40 :=
  .seq computeLayoutPart1 computeLayoutPart2

private def pass2Prog : Stmt 40 :=
  stSeqs [
    stEmitCodeNat rTotal rT0,
    stSkipCodeNat 1,
    stCopy rRem1 rG0 rT0,
    .whilePos rRem1 (stSeqs [stFwdGate 1, .dec rRem1]),
    stEmitConst false,
    stEmitConst true,
    stSkipCodeNat 1,
    stCopy rRem1 rO0 rT0,
    .whilePos rRem1 (stSeqs [
      stEmitBits (codeNat 3),
      stFwdCodeNat 1,
      stEmitCodeNat rG0 rT0,
      .dec rRem1
    ])
  ]

-- Compute bitGate(g0, n, m, i, j) = g0 + 2 + m * bs + 1 + i * n + j into dst
private def stComputeBitGate (dst rM rI rJ : RegIdx) : Stmt 40 :=
  stSeqs [
    stCopy dst rG0 rT0,
    .inc dst, .inc dst, .inc dst,
    stMul rT2 rM rBS rT0 rT1,
    stAddTo dst rT2 rT0,
    stMul rT2 rI rN rT0 rT1,
    stAddTo dst rT2 rT0,
    stAddTo dst rJ rT0
  ]

-- Compute rowBase(g0, o0, n, m, i) = blocksBase + m * blkStr + i * rowStr into dst
private def stComputeRowBase (dst rM rI : RegIdx) : Stmt 40 :=
  stSeqs [
    stCopy dst rBlocksB rT0,
    stMul rT2 rM rBlkStr rT0 rT1,
    stAddTo dst rT2 rT0,
    stMul rT2 rI rRowStr rT0 rT1,
    stAddTo dst rT2 rT0
  ]

-- Compute blockAndBase(g0, o0, n, m) = blocksBase + m * blkStr + n * rowStr into dst
private def stComputeBlockAndBase (dst rM : RegIdx) : Stmt 40 :=
  stComputeRowBase dst rM rN

-- Compute blockValidGate(g0, o0, n, m) = blockAndBase + 2 * N2 - 2 into dst
private def stComputeBlockValid (dst rM : RegIdx) : Stmt 40 :=
  stSeqs [
    stComputeBlockAndBase dst rM,
    stAddTo dst rN2 rT0,
    stAddTo dst rN2 rT0,
    .dec dst, .dec dst
  ]

private def stEmitRowGates : Stmt 40 :=
  stSeqs [
    -- 1. N2 leaves for rowHas1
    stForRange rLoop3 rN2 rRem3 rT0 (stSeqs [
      stCmpLt rCond rLoop3 rN rT0 rT1,
      .ifZero rCond (stEmitConst false) (stSeqs [
        stComputeBitGate rArgA rLoop1 rLoop2 rLoop3,
        stEmitOr rArgA rG0 rT0
      ])
    ]),
    -- 2. flatTree OR for rowHas1
    stComputeRowBase rArgA rLoop1 rLoop2,
    stEmitFlatTree true rArgA rN2,
    -- 3. N2 * N2 leaves for rowHas2
    stForRange rLoop3 rN2 rRem3 rT0 (
      stForRange rLoop4 rN2 rRem4 rT0 (stSeqs [
        stCmpLt rCond rLoop3 rN rT0 rT1,
        .ifZero rCond (stEmitConst false) (stSeqs [
          stCmpLt rCond rLoop4 rN rT0 rT1,
          .ifZero rCond (stEmitConst false) (stSeqs [
            stCmpNe rCond rLoop3 rLoop4 rT0 rT1,
            .ifZero rCond (stEmitConst false) (stSeqs [
              stComputeBitGate rArgA rLoop1 rLoop2 rLoop3,
              stComputeBitGate rArgB rLoop1 rLoop2 rLoop4,
              stEmitAnd rArgA rArgB rT0
            ])
          ])
        ])
      ])
    ),
    -- 4. flatTree OR for rowHas2 (base = rowBase + (2*N2 - 1), P = N2Sq)
    stComputeRowBase rArgA rLoop1 rLoop2,
    stAddTo rArgA rN2 rT0,
    stAddTo rArgA rN2 rT0,
    .dec rArgA,
    stEmitFlatTree true rArgA rN2Sq,
    -- 5. not (rowHas2Root) where rowHas2Root = rowHas2Base + 2*N2Sq - 2
    stCopy rArgB rArgA rT0,
    stAddTo rArgB rN2Sq rT0,
    stAddTo rArgB rN2Sq rT0,
    .dec rArgB, .dec rArgB,
    stEmitNot rArgB rT0,
    -- 6. and (rowHas1Root) (rowNotHas2Gate)
    -- rowHas1Root = rowHas2Base - 1 (since rowHas1Len = 2*N2 - 1 and rowHas1Root = rowBase + 2*N2 - 2)
    -- rowNotHas2Gate = rowHas2Root + 1
    .dec rArgA,
    .inc rArgB,
    stEmitAnd rArgA rArgB rT0
  ]

private def stEmitBlockGates : Stmt 40 :=
  stSeqs [
    stForRange rLoop2 rN rRem2 rT0 stEmitRowGates,
    stForRange rLoop2 rN2 rRem2 rT0 (stSeqs [
      stCmpLt rCond rLoop2 rN rT0 rT1,
      .ifZero rCond (stEmitConst true) (stSeqs [
        -- rowExact1Gate = rowBase + rowStride - 1
        stComputeRowBase rArgA rLoop1 rLoop2,
        stAddTo rArgA rRowStr rT0,
        .dec rArgA,
        stEmitOr rArgA rG0 rT0
      ])
    ]),
    stComputeBlockAndBase rArgA rLoop1,
    stEmitFlatTree false rArgA rN2
  ]

private def phase3Prog : Stmt 40 :=
  stSeqs [
    -- 1. All K blocks
    stForRange rLoop1 rK rRem1 rT0 stEmitBlockGates,
    -- 2. notValidGates
    stForRange rLoop1 rK rRem1 rT0 (stSeqs [
      stComputeBlockValid rArgA rLoop1,
      stEmitNot rArgA rT0
    ]),
    -- 3. anyGates
    stForRange rLoop1 rK2 rRem1 rT0 (stSeqs [
      stCmpLt rCond rLoop1 rK rT0 rT1,
      .ifZero rCond (stEmitConst false) (stSeqs [
        stComputeBlockValid rArgA rLoop1,
        stEmitOr rArgA rG0 rT0
      ])
    ]),
    stEmitFlatTree true rAnyB rK2,
    -- 4. firstBlockGates
    stForRange rLoop1 rK rRem1 rT0 (stSeqs [
      stForRange rLoop2 rK2 rRem2 rT0 (stSeqs [
        stCmpLt rCond rLoop2 rLoop1 rT0 rT1,
        .ifZero rCond (stEmitConst true) (stSeqs [
          stCopy rArgA rNotValB rT0,
          stAddTo rArgA rLoop2 rT0,
          stEmitOr rArgA rG0 rT0
        ])
      ]),
      -- base = firstBase + m * (2 * K2)
      stCopy rArgB rK2 rT0,
      stAddTo rArgB rK2 rT0,
      stMul rT2 rLoop1 rArgB rT0 rT1,
      stCopy rArgA rFstB rT0,
      stAddTo rArgA rT2 rT0,
      stEmitFlatTree false rArgA rK2,
      -- and (blockValidGate m) (firstNoEarlierRoot m)
      -- firstNoEarlierRoot = base + (2 * K2 - 2)
      stAddTo rArgA rArgB rT0,
      .dec rArgA, .dec rArgA,
      stComputeBlockValid rArgB rLoop1,
      stEmitAnd rArgB rArgA rT0
    ]),
    -- 5. muxBitGates
    stForRange rLoop1 rNSq rRem1 rT0 (stSeqs [
      stForRange rLoop2 rK2 rRem2 rT0 (stSeqs [
        stCmpLt rCond rLoop2 rK rT0 rT1,
        .ifZero rCond (stEmitConst false) (stSeqs [
          -- firstValidGate m = firstBase + m * (2*K2) + (2*K2 - 1)
          stCopy rArgB rK2 rT0,
          stAddTo rArgB rK2 rT0,
          stMul rT2 rLoop2 rArgB rT0 rT1,
          stCopy rArgA rFstB rT0,
          stAddTo rArgA rT2 rT0,
          stAddTo rArgA rArgB rT0,
          .dec rArgA,
          -- outBase + m * bs + 1 + p = g0 + 3 + m * bs + p
          stCopy rArgB rG0 rT0,
          .inc rArgB, .inc rArgB, .inc rArgB,
          stMul rT2 rLoop2 rBS rT0 rT1,
          stAddTo rArgB rT2 rT0,
          stAddTo rArgB rLoop1 rT0,
          stEmitAnd rArgA rArgB rT0
        ])
      ]),
      -- base = muxBase + p * (2*K2 - 1)
      stCopy rArgB rK2 rT0,
      stAddTo rArgB rK2 rT0,
      .dec rArgB,
      stMul rT2 rLoop1 rArgB rT0 rT1,
      stCopy rArgA rMuxB rT0,
      stAddTo rArgA rT2 rT0,
      stEmitFlatTree true rArgA rK2
    ]),
    -- 6. Outputs: codeNat (1 + n*n), codeNat (anyGate), codeNat (muxOutGate p)
    stEmitCodeNat rBS rT0,
    stCopy rArgA rAnyB rT0,
    stAddTo rArgA rK2 rT0,
    stAddTo rArgA rK2 rT0,
    .dec rArgA, .dec rArgA,
    stEmitCodeNat rArgA rT0,
    stForRange rLoop1 rNSq rRem1 rT0 (stSeqs [
      stCopy rArgB rK2 rT0,
      stAddTo rArgB rK2 rT0,
      .dec rArgB,
      stMul rT2 rLoop1 rArgB rT0 rT1,
      stCopy rArgA rMuxB rT0,
      stAddTo rArgA rT2 rT0,
      stAddTo rArgA rArgB rT0,
      .dec rArgA,
      stEmitCodeNat rArgA rT0
    ])
  ]

private def selectorProg : Stmt 40 :=
  stSeqs [pass1Prog, computeLayoutProg, pass2Prog, phase3Prog]

private def SameSim {R : ℕ} {N : Machine} (s1 s2 : AbsState R N) : Prop :=
  s2.inPosM = s1.inPosM ∧ s2.qN = s1.qN ∧
  s2.bankPos = s1.bankPos ∧ s2.bankTape = s1.bankTape ∧ s2.bankVis = s1.bankVis

private def RegsEqBelow (k : ℕ) {N : Machine} (s1 s2 : AbsState 40 N) : Prop :=
  ∀ r : RegIdx, r.1 < k → s2.regs r = s1.regs r

private def LayoutOk {N : Machine} (g0 o0 n : ℕ) (s : AbsState 40 N) : Prop :=
  s.regs rN = n ∧
  s.regs rG0 = g0 ∧
  s.regs rO0 = o0 ∧
  s.regs rN2 = N2 n ∧
  s.regs rN2Sq = N2 n * N2 n ∧
  s.regs rNSq = n * n ∧
  s.regs rBS = bs n ∧
  s.regs rK = numBlocks o0 n ∧
  s.regs rK2 = K2 o0 n ∧
  s.regs rRowStr = rowStride n ∧
  s.regs rBlkStr = blockStride n ∧
  s.regs rBlocksB = blocksBase g0 o0 ∧
  s.regs rNotValB = notValidBase g0 o0 n ∧
  s.regs rAnyB = anyBase g0 o0 n ∧
  s.regs rFstB = firstBase g0 o0 n ∧
  s.regs rMuxB = muxBase g0 o0 n ∧
  s.regs rTotal = totalGates g0 o0 n

private def MPoly (g0 o0 n : ℕ) : ℕ :=
  totalGates g0 o0 n + blockStride n + 2 * (N2 n * N2 n) + 2 * K2 o0 n +
    2 * (n * n) + 2 * g0 + 2 * o0 + 2 * n + 20

private def StreamAt (N : Machine) (n t_min : ℕ) (bank : Fin 2) (k : ℕ) (rem : List Bool)
    (s : AbsState 40 N) : Prop :=
  k ≤ t_min ∧
  s.qN = (run N (List.replicate n true) k).state ∧
  s.regs rInPos = (run N (List.replicate n true) k).inputPos ∧
  s.bankPos bank = (run N (List.replicate n true) k).workPos ∧
  s.bankTape bank = (run N (List.replicate n true) k).workTape ∧
  s.bankVis bank = (run N (List.replicate n true) k).visited ∧
  (run N (List.replicate n true) t_min).output = (run N (List.replicate n true) k).output ++ rem


/-! ## Section B: Proofs -/

/-! ### Part 1 Lemmas: Power-of-2, Indexing, Circuit Evaluation & Depth -/

private lemma pow2Ceil_pos (m : ℕ) : 1 ≤ pow2Ceil m := by
  unfold pow2Ceil; exact Nat.one_le_two_pow

private lemma le_pow2Ceil (m : ℕ) : m ≤ pow2Ceil m := by
  unfold pow2Ceil pow2CeilLog
  split_ifs with h
  · omega
  · have hlt : m - 1 < 2 ^ (Nat.log2 (m - 1) + 1) := by
      have := Nat.lt_log2_self (n := m - 1)
      simpa [Nat.pow_succ, Nat.mul_comm] using this
    omega

private lemma pow2Ceil_le (m : ℕ) : pow2Ceil m ≤ 2 * m + 1 := by
  unfold pow2Ceil pow2CeilLog
  split_ifs with h
  · omega
  · have hle : 2 ^ Nat.log2 (m - 1) ≤ m - 1 := Nat.log2_self_le (by omega)
    rw [Nat.pow_succ]
    omega

private lemma log2_mono_le {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr ((Nat.log2_self_le ha).trans h)

private lemma pow2CeilLog_le (m : ℕ) : pow2CeilLog m ≤ Nat.log2 (m + 2) + 1 := by
  unfold pow2CeilLog
  split_ifs with h
  · omega
  · have := log2_mono_le (show m - 1 ≤ m + 2 by omega)
    omega

private lemma flatMap_range_length {α : Type*} (M S : ℕ) (f : ℕ → List α)
    (hlen : ∀ i < M, (f i).length = S) :
    ((List.range M).flatMap f).length = M * S := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
    rw [ih (fun i hi => hlen i (by omega)), hlen M (by omega), Nat.succ_mul]

private lemma flatMap_range_getElem? {α : Type*} (M S : ℕ) (f : ℕ → List α)
    (hlen : ∀ i < M, (f i).length = S) (i k : ℕ) (hi : i < M) (hk : k < S) :
    ((List.range M).flatMap f)[i * S + k]? = (f i)[k]? := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlenM : ((List.range M).flatMap f).length = M * S :=
      flatMap_range_length M S f (fun j hj => hlen j (by omega))
    by_cases hlt : i < M
    · have hidx : i * S + k < ((List.range M).flatMap f).length := by
        rw [hlenM]
        have : (i + 1) * S ≤ M * S := Nat.mul_le_mul_right S hlt
        rw [Nat.succ_mul] at this; omega
      rw [List.getElem?_append_left hidx]
      exact ih (fun j hj => hlen j (by omega)) hlt
    · have heq : i = M := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [hlenM]; omega), hlenM]
      simp

private lemma evalAux_append (x : List Bool) (gs1 gs2 : List Gate) (acc : List Bool) :
    evalAux x (gs1 ++ gs2) acc = evalAux x gs2 (evalAux x gs1 acc) := by
  induction gs1 generalizing acc with
  | nil => rfl
  | cons g gs ih => exact ih (acc ++ [gateVal x acc g])

private lemma evalAux_length (x : List Bool) (gs : List Gate) (acc : List Bool) :
    (evalAux x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalAux]
  | cons g gs ih =>
    simp only [evalAux, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma evalAux_getElem?_lt (x : List Bool) (gs : List Gate) (acc : List Bool)
    (i : ℕ) (hi : i < acc.length) :
    (evalAux x gs acc)[i]? = acc[i]? := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    have h1 : i < (acc ++ [gateVal x acc g]).length := by simp; omega
    rw [evalAux, ih _ h1, List.getElem?_append_left hi]

private lemma evalAux_getD_lt (x : List Bool) (gs : List Gate) (acc : List Bool)
    (i : ℕ) (hi : i < acc.length) :
    (evalAux x gs acc).getD i false = acc.getD i false := by
  simp only [List.getD_eq_getElem?_getD, evalAux_getElem?_lt x gs acc i hi]

private lemma evalAux_getD_at (x : List Bool) (gs : List Gate) (i : ℕ) (g : Gate)
    (hg : gs[i]? = some g) :
    (evalAux x gs []).getD i false = gateVal x (evalAux x (gs.take i) []) g := by
  have hi : i < gs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  have hsplit : gs = gs.take i ++ g :: gs.drop (i + 1) := by
    have h1 := (List.take_append_drop i gs).symm
    have hdrop : gs.drop i = g :: gs.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi]
      have : gs[i] = g := Option.some.inj (by rw [← List.getElem?_eq_getElem hi, hg])
      rw [this]
    rw [hdrop] at h1; exact h1
  conv_lhs => rw [hsplit]
  rw [evalAux_append, evalAux]
  have hlen : (evalAux x (gs.take i) []).length = i := by
    rw [evalAux_length]; simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have hi' : i < (evalAux x (gs.take i) [] ++ [gateVal x (evalAux x (gs.take i) []) g]).length := by
    simp [hlen]
  rw [evalAux_getD_lt x _ _ i hi']
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : hlen ▸ le_refl i)]
  simp [hlen]

private lemma evalAux_take_getD (x : List Bool) (gs : List Gate) (i a : ℕ)
    (hi : i < gs.length) (ha : a < i) :
    (evalAux x (gs.take i) []).getD a false = (evalAux x gs []).getD a false := by
  have hlen : (evalAux x (gs.take i) []).length = i := by
    rw [evalAux_length]; simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have hha : a < (evalAux x (gs.take i) []).length := by omega
  conv_rhs => rw [← List.take_append_drop i gs, evalAux_append, evalAux_getD_lt x _ _ a hha]

private lemma evalAux_const (x : List Bool) (gs : List Gate) (i : ℕ) (b : Bool)
    (hg : gs[i]? = some (.const b)) :
    (evalAux x gs []).getD i false = b := by
  rw [evalAux_getD_at x gs i _ hg]; rfl

private lemma evalAux_not (x : List Bool) (gs : List Gate) (i a : ℕ)
    (ha : a < i) (hg : gs[i]? = some (.not a)) :
    (evalAux x gs []).getD i false = !((evalAux x gs []).getD a false) := by
  have hi : i < gs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  rw [evalAux_getD_at x gs i _ hg]; simp only [gateVal]
  rw [evalAux_take_getD x gs i a hi ha]

private lemma evalAux_and (x : List Bool) (gs : List Gate) (i a b : ℕ)
    (ha : a < i) (hb : b < i) (hg : gs[i]? = some (.and a b)) :
    (evalAux x gs []).getD i false =
      ((evalAux x gs []).getD a false && (evalAux x gs []).getD b false) := by
  have hi : i < gs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  rw [evalAux_getD_at x gs i _ hg]; simp only [gateVal]
  rw [evalAux_take_getD x gs i a hi ha, evalAux_take_getD x gs i b hi hb]

private lemma evalAux_or (x : List Bool) (gs : List Gate) (i a b : ℕ)
    (ha : a < i) (hb : b < i) (hg : gs[i]? = some (.or a b)) :
    (evalAux x gs []).getD i false =
      ((evalAux x gs []).getD a false || (evalAux x gs []).getD b false) := by
  have hi : i < gs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  rw [evalAux_getD_at x gs i _ hg]; simp only [gateVal]
  rw [evalAux_take_getD x gs i a hi ha, evalAux_take_getD x gs i b hi hb]

private lemma depthAux_append (gs1 gs2 : List Gate) (acc : List ℕ) :
    depthAux (gs1 ++ gs2) acc = depthAux gs2 (depthAux gs1 acc) := by
  induction gs1 generalizing acc with
  | nil => rfl
  | cons g gs ih => exact ih (acc ++ [gateDepth acc g])

private lemma depthAux_length (gs : List Gate) (acc : List ℕ) :
    (depthAux gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [depthAux]
  | cons g gs ih =>
    simp only [depthAux, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma depthAux_getElem?_lt (gs : List Gate) (acc : List ℕ)
    (i : ℕ) (hi : i < acc.length) :
    (depthAux gs acc)[i]? = acc[i]? := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    have h1 : i < (acc ++ [gateDepth acc g]).length := by simp; omega
    rw [depthAux, ih _ h1, List.getElem?_append_left hi]

private lemma depthAux_getD_lt (gs : List Gate) (acc : List ℕ)
    (i : ℕ) (hi : i < acc.length) :
    (depthAux gs acc).getD i 0 = acc.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, depthAux_getElem?_lt gs acc i hi]

private lemma depthAux_getD_at (gs : List Gate) (i : ℕ) (g : Gate)
    (hg : gs[i]? = some g) :
    (depthAux gs []).getD i 0 = gateDepth (depthAux (gs.take i) []) g := by
  have hi : i < gs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  have hsplit : gs = gs.take i ++ g :: gs.drop (i + 1) := by
    have h1 := (List.take_append_drop i gs).symm
    have hdrop : gs.drop i = g :: gs.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi]
      have : gs[i] = g := Option.some.inj (by rw [← List.getElem?_eq_getElem hi, hg])
      rw [this]
    rw [hdrop] at h1; exact h1
  conv_lhs => rw [hsplit]
  rw [depthAux_append, depthAux]
  have hlen : (depthAux (gs.take i) []).length = i := by
    rw [depthAux_length]; simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have hi' : i < (depthAux (gs.take i) [] ++ [gateDepth (depthAux (gs.take i) []) g]).length := by
    simp [hlen]
  rw [depthAux_getD_lt _ _ i hi']
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : hlen ▸ le_refl i)]
  simp [hlen]

private lemma depthAux_take_getD (gs : List Gate) (i a : ℕ)
    (hi : i < gs.length) (ha : a < i) :
    (depthAux (gs.take i) []).getD a 0 = (depthAux gs []).getD a 0 := by
  have hlen : (depthAux (gs.take i) []).length = i := by
    rw [depthAux_length]; simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have hha : a < (depthAux (gs.take i) []).length := by omega
  conv_rhs => rw [← List.take_append_drop i gs, depthAux_append, depthAux_getD_lt _ _ a hha]

private lemma depthAux_const (gs : List Gate) (i : ℕ) (b : Bool)
    (hg : gs[i]? = some (.const b)) :
    (depthAux gs []).getD i 0 = 0 := by
  rw [depthAux_getD_at gs i _ hg]; rfl

private lemma depthAux_not (gs : List Gate) (i a : ℕ)
    (ha : a < i) (hg : gs[i]? = some (.not a)) :
    (depthAux gs []).getD i 0 = (depthAux gs []).getD a 0 + 1 := by
  have hi : i < gs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  rw [depthAux_getD_at gs i _ hg]; simp only [gateDepth]
  rw [depthAux_take_getD gs i a hi ha]

private lemma depthAux_and (gs : List Gate) (i a b : ℕ)
    (ha : a < i) (hb : b < i) (hg : gs[i]? = some (.and a b)) :
    (depthAux gs []).getD i 0 = max ((depthAux gs []).getD a 0) ((depthAux gs []).getD b 0) + 1 := by
  have hi : i < gs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  rw [depthAux_getD_at gs i _ hg]; simp only [gateDepth]
  rw [depthAux_take_getD gs i a hi ha, depthAux_take_getD gs i b hi hb]

private lemma depthAux_or (gs : List Gate) (i a b : ℕ)
    (ha : a < i) (hb : b < i) (hg : gs[i]? = some (.or a b)) :
    (depthAux gs []).getD i 0 = max ((depthAux gs []).getD a 0) ((depthAux gs []).getD b 0) + 1 := by
  have hi : i < gs.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  rw [depthAux_getD_at gs i _ hg]; simp only [gateDepth]
  rw [depthAux_take_getD gs i a hi ha, depthAux_take_getD gs i b hi hb]

private lemma foldr_max_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma le_foldr_max (l : List ℕ) (a : ℕ) (ha : a ∈ l) :
    a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private lemma flatTree_or_eval (x : List Bool) (gs : List Gate) :
    ∀ (h base : ℕ),
      (∀ r < 2 ^ h - 1, gs[base + 2 ^ h + r]? = some (.or (base + 2 * r) (base + 2 * r + 1))) →
      ((evalAux x gs []).getD (base + (2 * 2 ^ h - 2)) false = true ↔
        ∃ j < 2 ^ h, (evalAux x gs []).getD (base + j) false = true)
  | 0, base, _ => by
    simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
    exact ⟨fun h => ⟨0, by omega, by simpa using h⟩, fun ⟨j, hj, h⟩ => by
      have : j = 0 := by omega
      subst this; simpa using h⟩
  | h + 1, base, htree => by
    set Q := 2 ^ h
    have hQ : 1 ≤ Q := Nat.one_le_two_pow
    have hpow : 2 ^ (h + 1) = 2 * Q := by rw [Nat.pow_succ, Nat.mul_comm]
    have hstep : ∀ j < Q, (evalAux x gs []).getD (base + 2 * Q + j) false =
        ((evalAux x gs []).getD (base + 2 * j) false ||
         (evalAux x gs []).getD (base + 2 * j + 1) false) := by
      intro j hj
      have hg := htree j (by rw [hpow]; omega)
      rw [hpow] at hg
      exact evalAux_or x gs _ _ _ (by omega) (by omega) hg
    have hsub : ∀ r < Q - 1,
        gs[(base + 2 * Q) + Q + r]? = some (.or ((base + 2 * Q) + 2 * r) ((base + 2 * Q) + 2 * r + 1)) := by
      intro r hr
      have hg := htree (Q + r) (by rw [hpow]; omega)
      rw [hpow] at hg
      have h1 : (base + 2 * Q) + Q + r = base + 2 * Q + (Q + r) := by omega
      have h2 : (base + 2 * Q) + 2 * r = base + 2 * (Q + r) := by omega
      rw [h1, h2]; exact hg
    have ih := flatTree_or_eval x gs h (base + 2 * Q) hsub
    have hidx : base + (2 * 2 ^ (h + 1) - 2) = (base + 2 * Q) + (2 * 2 ^ h - 2) := by
      rw [hpow]; dsimp only [Q]; omega
    rw [hidx, ih]
    constructor
    · rintro ⟨j, hj, htrue⟩
      rw [hstep j hj, Bool.or_eq_true] at htrue
      rcases htrue with h1 | h2
      · exact ⟨2 * j, by rw [hpow]; omega, h1⟩
      · exact ⟨2 * j + 1, by rw [hpow]; omega, by rwa [Nat.add_assoc] at h2⟩
    · rintro ⟨j, hj, htrue⟩
      refine ⟨j / 2, by rw [hpow] at hj; omega, ?_⟩
      rw [hstep (j / 2) (by rw [hpow] at hj; omega), Bool.or_eq_true]
      by_cases hmod : j % 2 = 0
      · left; have : 2 * (j / 2) = j := by omega
        rwa [this]
      · right; have : 2 * (j / 2) + 1 = j := by omega
        rwa [Nat.add_assoc, this]

private lemma flatTree_and_eval (x : List Bool) (gs : List Gate) :
    ∀ (h base : ℕ),
      (∀ r < 2 ^ h - 1, gs[base + 2 ^ h + r]? = some (.and (base + 2 * r) (base + 2 * r + 1))) →
      ((evalAux x gs []).getD (base + (2 * 2 ^ h - 2)) false = true ↔
        ∀ j < 2 ^ h, (evalAux x gs []).getD (base + j) false = true)
  | 0, base, _ => by
    simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
    refine ⟨fun h j hj => ?_, fun h => by simpa using h 0 (by omega)⟩
    have hj0 : j = 0 := by omega
    subst hj0; simpa using h
  | h + 1, base, htree => by
    set Q := 2 ^ h
    have hQ : 1 ≤ Q := Nat.one_le_two_pow
    have hpow : 2 ^ (h + 1) = 2 * Q := by rw [Nat.pow_succ, Nat.mul_comm]
    have hstep : ∀ j < Q, (evalAux x gs []).getD (base + 2 * Q + j) false =
        ((evalAux x gs []).getD (base + 2 * j) false &&
         (evalAux x gs []).getD (base + 2 * j + 1) false) := by
      intro j hj
      have hg := htree j (by rw [hpow]; omega)
      rw [hpow] at hg
      exact evalAux_and x gs _ _ _ (by omega) (by omega) hg
    have hsub : ∀ r < Q - 1,
        gs[(base + 2 * Q) + Q + r]? = some (.and ((base + 2 * Q) + 2 * r) ((base + 2 * Q) + 2 * r + 1)) := by
      intro r hr
      have hg := htree (Q + r) (by rw [hpow]; omega)
      rw [hpow] at hg
      have h1 : (base + 2 * Q) + Q + r = base + 2 * Q + (Q + r) := by omega
      have h2 : (base + 2 * Q) + 2 * r = base + 2 * (Q + r) := by omega
      rw [h1, h2]; exact hg
    have ih := flatTree_and_eval x gs h (base + 2 * Q) hsub
    have hidx : base + (2 * 2 ^ (h + 1) - 2) = (base + 2 * Q) + (2 * 2 ^ h - 2) := by
      rw [hpow]; dsimp only [Q]; omega
    rw [hidx, ih]
    constructor
    · intro hall j hj
      have h1 := hall (j / 2) (by rw [hpow] at hj; omega)
      rw [hstep (j / 2) (by rw [hpow] at hj; omega), Bool.and_eq_true] at h1
      by_cases hmod : j % 2 = 0
      · have heq : 2 * (j / 2) = j := by omega
        rw [heq] at h1; exact h1.1
      · have heq : 2 * (j / 2) + 1 = j := by omega
        rw [Nat.add_assoc, heq] at h1; exact h1.2
    · intro hall j hj
      rw [hstep j hj, Bool.and_eq_true]
      refine ⟨hall (2 * j) (by rw [hpow]; omega), ?_⟩
      have h2 := hall (2 * j + 1) (by rw [hpow]; omega)
      rwa [← Nat.add_assoc] at h2

private lemma flatTree_depth (isOr : Bool) (gs : List Gate) :
    ∀ (h base d0 : ℕ),
      (∀ r < 2 ^ h - 1, gs[base + 2 ^ h + r]? =
        some (if isOr then .or (base + 2 * r) (base + 2 * r + 1)
              else .and (base + 2 * r) (base + 2 * r + 1))) →
      (∀ j < 2 ^ h, (depthAux gs []).getD (base + j) 0 ≤ d0) →
      (depthAux gs []).getD (base + (2 * 2 ^ h - 2)) 0 ≤ d0 + h
  | 0, base, d0, _, hleaf => by
    simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_self, Nat.add_zero]
    simpa using hleaf 0 (by omega)
  | h + 1, base, d0, htree, hleaf => by
    set Q := 2 ^ h
    have hQ : 1 ≤ Q := Nat.one_le_two_pow
    have hpow : 2 ^ (h + 1) = 2 * Q := by rw [Nat.pow_succ, Nat.mul_comm]
    have hstep : ∀ j < Q, (depthAux gs []).getD (base + 2 * Q + j) 0 ≤ d0 + 1 := by
      intro j hj
      have hg := htree j (by rw [hpow]; omega)
      rw [hpow] at hg
      have hd1 := hleaf (2 * j) (by rw [hpow]; omega)
      have hd2 := hleaf (2 * j + 1) (by rw [hpow]; omega)
      rw [← Nat.add_assoc] at hd2
      cases isOr
      · simp only [Bool.false_eq_true, ↓reduceIte] at hg
        rw [depthAux_and gs _ _ _ (by omega) (by omega) hg]
        omega
      · simp only [↓reduceIte] at hg
        rw [depthAux_or gs _ _ _ (by omega) (by omega) hg]
        omega
    have hsub : ∀ r < Q - 1,
        gs[(base + 2 * Q) + Q + r]? =
          some (if isOr then .or ((base + 2 * Q) + 2 * r) ((base + 2 * Q) + 2 * r + 1)
                else .and ((base + 2 * Q) + 2 * r) ((base + 2 * Q) + 2 * r + 1)) := by
      intro r hr
      have hg := htree (Q + r) (by rw [hpow]; omega)
      rw [hpow] at hg
      have h1 : (base + 2 * Q) + Q + r = base + 2 * Q + (Q + r) := by omega
      have h2 : (base + 2 * Q) + 2 * r = base + 2 * (Q + r) := by omega
      rw [h1, h2]; exact hg
    have ih := flatTree_depth isOr gs h (base + 2 * Q) (d0 + 1) hsub hstep
    have hidx : base + (2 * 2 ^ (h + 1) - 2) = (base + 2 * Q) + (2 * 2 ^ h - 2) := by
      rw [hpow]; dsimp only [Q]; omega
    rw [hidx]
    omega

/-! ### Factored Length, Order, and Gate-Lookup Lemmas -/

private lemma rowGates_length (g0 o0 n m i : ℕ) :
    (rowGates g0 o0 n m i).length = rowStride n := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  have hN2 : 1 ≤ N2 n * N2 n := Nat.mul_pos hN hN
  unfold rowGates rowStride rowHas1Len rowHas2Len flatTreeGates
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
  rw [flatMap_range_length (N2 n) (N2 n) _ (fun _ _ => by simp)]
  omega

private lemma blockGates_length (g0 o0 n m : ℕ) :
    (blockGates g0 o0 n m).length = blockStride n := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  unfold blockGates blockStride flatTreeGates
  simp only [List.length_append, List.length_map, List.length_range]
  rw [flatMap_range_length n (rowStride n) _ (fun _ _ => rowGates_length g0 o0 n m _)]
  omega

private lemma notValidGates_length (g0 o0 n : ℕ) :
    (notValidGates g0 o0 n).length = numBlocks o0 n := by
  simp [notValidGates]

private lemma anyGates_length (g0 o0 n : ℕ) :
    (anyGates g0 o0 n).length = 2 * K2 o0 n - 1 := by
  have hK : 1 ≤ K2 o0 n := pow2Ceil_pos _
  unfold anyGates flatTreeGates
  simp only [List.length_append, List.length_map, List.length_range]
  omega

private lemma firstBlockGates_length (g0 o0 n m : ℕ) :
    (firstBlockGates g0 o0 n m).length = firstStride o0 n := by
  have hK : 1 ≤ K2 o0 n := pow2Ceil_pos _
  unfold firstBlockGates firstStride flatTreeGates
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
  omega

private lemma muxBitGates_length (g0 o0 n p : ℕ) :
    (muxBitGates g0 o0 n p).length = muxStride o0 n := by
  have hK : 1 ≤ K2 o0 n := pow2Ceil_pos _
  unfold muxBitGates muxStride flatTreeGates
  simp only [List.length_append, List.length_map, List.length_range]
  omega

private lemma selectorCircuit_gates_length (D : Circuit) (n : ℕ) :
    (selectorCircuit D n).gates.length = totalGates D.gates.length D.outs.length n := by
  unfold selectorCircuit selectorExtraGates totalGates muxBase firstBase anyBase notValidBase blocksBase
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  rw [flatMap_range_length _ _ _ (fun _ _ => blockGates_length D.gates.length D.outs.length n _)]
  rw [notValidGates_length, anyGates_length]
  rw [flatMap_range_length _ _ _ (fun _ _ => firstBlockGates_length D.gates.length D.outs.length n _)]
  rw [flatMap_range_length _ _ _ (fun _ _ => muxBitGates_length D.gates.length D.outs.length n _)]
  omega

private lemma selectorCircuit_outs_length (D : Circuit) (n : ℕ) :
    (selectorCircuit D n).outs.length = 1 + n * n := by
  simp [selectorCircuit, Nat.add_comm]

private lemma bitGate_lt_blocksBase (g0 o0 n m i j : ℕ)
    (hm : m < numBlocks o0 n) (hi : i < n) (hj : j < n) :
    bitGate g0 n m i j < blocksBase g0 o0 := by
  unfold bitGate blocksBase outBase
  have h1 : m * bs n + 1 + i * n + j < (m + 1) * bs n := by
    unfold bs; rw [Nat.succ_mul]
    have h2 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at h2; omega
  have h2 : (m + 1) * bs n ≤ numBlocks o0 n * bs n := Nat.mul_le_mul_right _ hm
  have h3 : numBlocks o0 n * bs n ≤ o0 := Nat.div_mul_le_self o0 (bs n)
  omega

private lemma muxBit_lt_blocksBase (g0 o0 n m p : ℕ)
    (hm : m < numBlocks o0 n) (hp : p < n * n) :
    outBase g0 + m * bs n + 1 + p < blocksBase g0 o0 := by
  unfold blocksBase outBase
  have h1 : m * bs n + 1 + p < (m + 1) * bs n := by
    unfold bs; rw [Nat.succ_mul]; omega
  have h2 : (m + 1) * bs n ≤ numBlocks o0 n * bs n := Nat.mul_le_mul_right _ hm
  have h3 : numBlocks o0 n * bs n ≤ o0 := Nat.div_mul_le_self o0 (bs n)
  omega

private lemma rowExact1Gate_lt_blockAndBase (g0 o0 n m i : ℕ) (hi : i < n) :
    rowExact1Gate g0 o0 n m i < blockAndBase g0 o0 n m := by
  unfold rowExact1Gate rowHas2Base rowBase blockAndBase
  have h1 : (i + 1) * rowStride n ≤ n * rowStride n := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at h1
  have h2 : rowStride n = rowHas1Len n + rowHas2Len n + 2 := rfl
  omega

private lemma blockValidGate_lt_notValidBase (g0 o0 n m : ℕ) (hm : m < numBlocks o0 n) :
    blockValidGate g0 o0 n m < notValidBase g0 o0 n := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  unfold blockValidGate blockAndBase notValidBase
  have h1 : (m + 1) * blockStride n ≤ numBlocks o0 n * blockStride n := Nat.mul_le_mul_right _ hm
  rw [Nat.succ_mul] at h1
  have h2 : blockStride n = n * rowStride n + (2 * N2 n - 1) := rfl
  omega

private lemma firstValidGate_lt_muxBase (g0 o0 n m : ℕ) (hm : m < numBlocks o0 n) :
    firstValidGate g0 o0 n m < muxBase g0 o0 n := by
  have hK : 1 ≤ K2 o0 n := pow2Ceil_pos _
  unfold firstValidGate muxBase
  have h1 : (m + 1) * firstStride o0 n ≤ numBlocks o0 n * firstStride o0 n := Nat.mul_le_mul_right _ hm
  rw [Nat.succ_mul] at h1
  have h2 : firstStride o0 n = 2 * K2 o0 n := rfl
  omega

private lemma selectorCircuit_gate_prefix (D : Circuit) (n i : ℕ) (hi : i < D.gates.length) :
    (selectorCircuit D n).gates[i]? = D.gates[i]? := by
  unfold selectorCircuit; simp only [List.append_assoc]; exact List.getElem?_append_left hi

private lemma selectorCircuit_gate_cF (D : Circuit) (n : ℕ) :
    (selectorCircuit D n).gates[cF D.gates.length]? = some (.const false) := by
  unfold selectorCircuit cF; simp only [List.append_assoc]
  rw [List.getElem?_append_right (le_refl _)]; simp

private lemma selectorCircuit_gate_cT (D : Circuit) (n : ℕ) :
    (selectorCircuit D n).gates[cT D.gates.length]? = some (.const true) := by
  unfold selectorCircuit cT; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega : D.gates.length ≤ D.gates.length + 1)]; simp

private lemma selectorCircuit_gate_out (D : Circuit) (n idx : ℕ) (hidx : idx < D.outs.length) :
    (selectorCircuit D n).gates[outBase D.gates.length + idx]? =
      some (.or D.outs[idx] (cF D.gates.length)) := by
  unfold selectorCircuit outBase
  dsimp only
  have h1 : (D.gates ++ [Gate.const false, Gate.const true]).length = D.gates.length + 2 := by simp
  rw [List.append_assoc, List.getElem?_append_right (by rw [h1]; omega), h1]
  have hsub : D.gates.length + 2 + idx - (D.gates.length + 2) = idx := by omega
  rw [hsub, List.getElem?_append_left (by simp [hidx])]
  simp [hidx]

private lemma selectorCircuit_gate_extra (D : Circuit) (n idx : ℕ) :
    (selectorCircuit D n).gates[blocksBase D.gates.length D.outs.length + idx]? =
      (selectorExtraGates D.gates.length D.outs.length n)[idx]? := by
  unfold selectorCircuit blocksBase
  dsimp only
  have hlen : (D.gates ++ [Gate.const false, Gate.const true] ++
      (D.outs.map fun o => Gate.or o (cF D.gates.length))).length = D.gates.length + 2 + D.outs.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]; simp

private lemma selectorExtra_gate_block (g0 o0 n m k : ℕ)
    (hm : m < numBlocks o0 n) (hk : k < blockStride n) :
    (selectorExtraGates g0 o0 n)[m * blockStride n + k]? = (blockGates g0 o0 n m)[k]? := by
  unfold selectorExtraGates
  have hlen : ((List.range (numBlocks o0 n)).flatMap fun m => blockGates g0 o0 n m).length =
      numBlocks o0 n * blockStride n :=
    flatMap_range_length _ _ _ (fun _ _ => blockGates_length g0 o0 n _)
  have hlt : m * blockStride n + k < numBlocks o0 n * blockStride n := by
    have : (m + 1) * blockStride n ≤ numBlocks o0 n * blockStride n := Nat.mul_le_mul_right _ hm
    rw [Nat.succ_mul] at this; omega
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]
  exact flatMap_range_getElem? _ _ _ (fun _ _ => blockGates_length g0 o0 n _) m k hm hk

private lemma selectorCircuit_gate_row (D : Circuit) (n m i k : ℕ)
    (hm : m < numBlocks D.outs.length n) (hi : i < n) (hk : k < rowStride n) :
    (selectorCircuit D n).gates[rowBase D.gates.length D.outs.length n m i + k]? =
      (rowGates D.gates.length D.outs.length n m i)[k]? := by
  have hpos : rowBase D.gates.length D.outs.length n m i + k =
      blocksBase D.gates.length D.outs.length + (m * blockStride n + (i * rowStride n + k)) := by
    unfold rowBase; omega
  have hlt_blk : i * rowStride n + k < blockStride n := by
    unfold blockStride
    have : (i + 1) * rowStride n ≤ n * rowStride n := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this; omega
  rw [hpos, selectorCircuit_gate_extra, selectorExtra_gate_block D.gates.length D.outs.length n m _ hm hlt_blk]
  unfold blockGates
  have hlen : ((List.range n).flatMap fun i => rowGates D.gates.length D.outs.length n m i).length =
      n * rowStride n :=
    flatMap_range_length _ _ _ (fun _ _ => rowGates_length D.gates.length D.outs.length n m _)
  have hlt_r : i * rowStride n + k < n * rowStride n := by
    have : (i + 1) * rowStride n ≤ n * rowStride n := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this; omega
  rw [List.append_assoc, List.getElem?_append_left (by rw [hlen]; exact hlt_r)]
  exact flatMap_range_getElem? _ _ _ (fun _ _ => rowGates_length D.gates.length D.outs.length n m _) i k hi hk

private lemma rowGates_getElem?_leaf1 (g0 o0 n m i j : ℕ) (hj : j < N2 n) :
    (rowGates g0 o0 n m i)[j]? =
      some (if j < n then Gate.or (bitGate g0 n m i j) (cF g0) else Gate.const false) := by
  unfold rowGates; simp only [List.append_assoc]
  rw [List.getElem?_append_left (by simp [hj])]; simp [hj]

private lemma rowGates_getElem?_tree1 (g0 o0 n m i r : ℕ) (hr : r < N2 n - 1) :
    (rowGates g0 o0 n m i)[N2 n + r]? =
      some (.or (rowBase g0 o0 n m i + 2 * r) (rowBase g0 o0 n m i + 2 * r + 1)) := by
  unfold rowGates; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_range]
  have hsub : N2 n + r - N2 n = r := by omega
  rw [hsub, List.getElem?_append_left (by simp [flatTreeGates, hr])]
  simp [flatTreeGates, hr]

private lemma rowGates_getElem?_leaf2 (g0 o0 n m i q : ℕ) (hq : q < N2 n * N2 n) :
    (rowGates g0 o0 n m i)[rowHas1Len n + q]? =
      some (if q / N2 n < n ∧ q % N2 n < n ∧ q / N2 n ≠ q % N2 n then
              Gate.and (bitGate g0 n m i (q / N2 n)) (bitGate g0 n m i (q % N2 n))
            else Gate.const false) := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  unfold rowGates
  have hlen12 : ((List.range (N2 n)).map (fun j =>
      if j < n then Gate.or (bitGate g0 n m i j) (cF g0) else Gate.const false) ++
      flatTreeGates true (rowBase g0 o0 n m i) (N2 n)).length = rowHas1Len n := by
    unfold rowHas1Len flatTreeGates; simp; omega
  rw [List.append_assoc _ ((List.range (N2 n)).flatMap _),
      List.append_assoc _ (((List.range (N2 n)).flatMap _) ++ _)]
  rw [List.getElem?_append_right (by rw [hlen12]; omega), hlen12]
  have hsub : rowHas1Len n + q - rowHas1Len n = q := by omega
  rw [hsub, List.append_assoc]
  have hlen_l2 : ((List.range (N2 n)).flatMap fun j1 =>
      (List.range (N2 n)).map fun j2 =>
        if j1 < n ∧ j2 < n ∧ j1 ≠ j2 then Gate.and (bitGate g0 n m i j1) (bitGate g0 n m i j2)
        else Gate.const false).length = N2 n * N2 n :=
    flatMap_range_length (N2 n) (N2 n) _ (fun _ _ => by simp)
  rw [List.getElem?_append_left (by rw [hlen_l2]; exact hq)]
  have hq_eq : q = (q / N2 n) * N2 n + q % N2 n := (Nat.div_add_mod' q (N2 n)).symm
  have hj1 : q / N2 n < N2 n := Nat.div_lt_of_lt_mul (by omega)
  have hj2 : q % N2 n < N2 n := Nat.mod_lt q (by omega)
  conv_lhs => rw [hq_eq]
  rw [flatMap_range_getElem? (N2 n) (N2 n) _ (fun _ _ => by simp) _ _ hj1 hj2]
  simp [hj2]

private lemma rowGates_getElem?_tree2 (g0 o0 n m i r : ℕ) (hr : r < N2 n * N2 n - 1) :
    (rowGates g0 o0 n m i)[rowHas1Len n + N2 n * N2 n + r]? =
      some (.or (rowHas2Base g0 o0 n m i + 2 * r) (rowHas2Base g0 o0 n m i + 2 * r + 1)) := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  unfold rowGates
  have hlen123 : ((List.range (N2 n)).map (fun j =>
      if j < n then Gate.or (bitGate g0 n m i j) (cF g0) else Gate.const false) ++
      flatTreeGates true (rowBase g0 o0 n m i) (N2 n) ++
      ((List.range (N2 n)).flatMap fun j1 =>
        (List.range (N2 n)).map fun j2 =>
          if j1 < n ∧ j2 < n ∧ j1 ≠ j2 then Gate.and (bitGate g0 n m i j1) (bitGate g0 n m i j2)
          else Gate.const false)).length = rowHas1Len n + N2 n * N2 n := by
    rw [List.length_append, List.length_append,
      flatMap_range_length (N2 n) (N2 n) _ (fun _ _ => by simp)]
    unfold rowHas1Len flatTreeGates; simp; omega
  rw [List.append_assoc _ (flatTreeGates true (rowHas2Base g0 o0 n m i) _)]
  rw [List.getElem?_append_right (by rw [hlen123]; omega), hlen123]
  have hsub : rowHas1Len n + N2 n * N2 n + r - (rowHas1Len n + N2 n * N2 n) = r := by omega
  rw [hsub, List.getElem?_append_left (by simp [flatTreeGates, hr])]
  simp [flatTreeGates, hr]

private lemma rowGates_getElem?_not (g0 o0 n m i : ℕ) :
    (rowGates g0 o0 n m i)[rowHas1Len n + rowHas2Len n]? =
      some (.not (rowHas2Root g0 o0 n m i)) := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  have hN2 : 1 ≤ N2 n * N2 n := Nat.mul_pos hN hN
  unfold rowGates
  have hlen1234 : ((List.range (N2 n)).map (fun j =>
      if j < n then Gate.or (bitGate g0 n m i j) (cF g0) else Gate.const false) ++
      flatTreeGates true (rowBase g0 o0 n m i) (N2 n) ++
      ((List.range (N2 n)).flatMap fun j1 =>
        (List.range (N2 n)).map fun j2 =>
          if j1 < n ∧ j2 < n ∧ j1 ≠ j2 then Gate.and (bitGate g0 n m i j1) (bitGate g0 n m i j2)
          else Gate.const false) ++
      flatTreeGates true (rowHas2Base g0 o0 n m i) (N2 n * N2 n)).length =
      rowHas1Len n + rowHas2Len n := by
    rw [List.length_append, List.length_append, List.length_append,
      flatMap_range_length (N2 n) (N2 n) _ (fun _ _ => by simp)]
    unfold rowHas1Len rowHas2Len flatTreeGates; simp; omega
  rw [List.getElem?_append_right (by rw [hlen1234]), hlen1234]; simp

private lemma rowGates_getElem?_exact1 (g0 o0 n m i : ℕ) :
    (rowGates g0 o0 n m i)[rowHas1Len n + rowHas2Len n + 1]? =
      some (.and (rowHas1Root g0 o0 n m i) (rowNotHas2Gate g0 o0 n m i)) := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  have hN2 : 1 ≤ N2 n * N2 n := Nat.mul_pos hN hN
  unfold rowGates
  have hlen1234 : ((List.range (N2 n)).map (fun j =>
      if j < n then Gate.or (bitGate g0 n m i j) (cF g0) else Gate.const false) ++
      flatTreeGates true (rowBase g0 o0 n m i) (N2 n) ++
      ((List.range (N2 n)).flatMap fun j1 =>
        (List.range (N2 n)).map fun j2 =>
          if j1 < n ∧ j2 < n ∧ j1 ≠ j2 then Gate.and (bitGate g0 n m i j1) (bitGate g0 n m i j2)
          else Gate.const false) ++
      flatTreeGates true (rowHas2Base g0 o0 n m i) (N2 n * N2 n)).length =
      rowHas1Len n + rowHas2Len n := by
    rw [List.length_append, List.length_append, List.length_append,
      flatMap_range_length (N2 n) (N2 n) _ (fun _ _ => by simp)]
    unfold rowHas1Len rowHas2Len flatTreeGates; simp; omega
  rw [List.getElem?_append_right (by rw [hlen1234]; omega), hlen1234]
  have hsub : rowHas1Len n + rowHas2Len n + 1 - (rowHas1Len n + rowHas2Len n) = 1 := by omega
  rw [hsub]; simp

private lemma selectorCircuit_gate_blockAnd_leaf (D : Circuit) (n m i : ℕ)
    (hm : m < numBlocks D.outs.length n) (hi : i < N2 n) :
    (selectorCircuit D n).gates[blockAndBase D.gates.length D.outs.length n m + i]? =
      some (if i < n then Gate.or (rowExact1Gate D.gates.length D.outs.length n m i) (cF D.gates.length)
            else Gate.const true) := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  have hpos : blockAndBase D.gates.length D.outs.length n m + i =
      blocksBase D.gates.length D.outs.length + (m * blockStride n + (n * rowStride n + i)) := by
    unfold blockAndBase; omega
  have hlt : n * rowStride n + i < blockStride n := by unfold blockStride; omega
  rw [hpos, selectorCircuit_gate_extra, selectorExtra_gate_block D.gates.length D.outs.length n m _ hm hlt]
  unfold blockGates
  have hlen : ((List.range n).flatMap fun i => rowGates D.gates.length D.outs.length n m i).length =
      n * rowStride n :=
    flatMap_range_length _ _ _ (fun _ _ => rowGates_length D.gates.length D.outs.length n m _)
  rw [List.append_assoc, List.getElem?_append_right (by rw [hlen]; omega), hlen]
  have hsub : n * rowStride n + i - n * rowStride n = i := by omega
  rw [hsub, List.getElem?_append_left (by simp [hi])]; simp [hi]

private lemma selectorCircuit_gate_blockAnd_tree (D : Circuit) (n m r : ℕ)
    (hm : m < numBlocks D.outs.length n) (hr : r < N2 n - 1) :
    (selectorCircuit D n).gates[blockAndBase D.gates.length D.outs.length n m + N2 n + r]? =
      some (.and (blockAndBase D.gates.length D.outs.length n m + 2 * r)
                 (blockAndBase D.gates.length D.outs.length n m + 2 * r + 1)) := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  have hpos : blockAndBase D.gates.length D.outs.length n m + N2 n + r =
      blocksBase D.gates.length D.outs.length + (m * blockStride n + (n * rowStride n + (N2 n + r))) := by
    unfold blockAndBase; omega
  have hlt : n * rowStride n + (N2 n + r) < blockStride n := by unfold blockStride; omega
  rw [hpos, selectorCircuit_gate_extra, selectorExtra_gate_block D.gates.length D.outs.length n m _ hm hlt]
  unfold blockGates
  have hlen : ((List.range n).flatMap fun i => rowGates D.gates.length D.outs.length n m i).length =
      n * rowStride n :=
    flatMap_range_length _ _ _ (fun _ _ => rowGates_length D.gates.length D.outs.length n m _)
  rw [List.append_assoc, List.getElem?_append_right (by rw [hlen]; omega), hlen]
  have hsub1 : n * rowStride n + (N2 n + r) - n * rowStride n = N2 n + r := by omega
  rw [hsub1, List.getElem?_append_right (by simp)]
  simp [flatTreeGates, hr]

private lemma selectorCircuit_gate_notValid (D : Circuit) (n m : ℕ)
    (hm : m < numBlocks D.outs.length n) :
    (selectorCircuit D n).gates[notValidBase D.gates.length D.outs.length n + m]? =
      some (.not (blockValidGate D.gates.length D.outs.length n m)) := by
  have hpos : notValidBase D.gates.length D.outs.length n + m =
      blocksBase D.gates.length D.outs.length + (numBlocks D.outs.length n * blockStride n + m) := by
    unfold notValidBase; omega
  rw [hpos, selectorCircuit_gate_extra]
  unfold selectorExtraGates
  have hlen1 : ((List.range (numBlocks D.outs.length n)).flatMap fun m =>
      blockGates D.gates.length D.outs.length n m).length = numBlocks D.outs.length n * blockStride n :=
    flatMap_range_length _ _ _ (fun _ _ => blockGates_length D.gates.length D.outs.length n _)
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1]
  have hsub : numBlocks D.outs.length n * blockStride n + m - numBlocks D.outs.length n * blockStride n = m := by
    omega
  rw [hsub, List.getElem?_append_left (by rw [notValidGates_length]; exact hm)]
  simp [notValidGates, hm]

private lemma selectorCircuit_gate_any (D : Circuit) (n k : ℕ)
    (hk : k < 2 * K2 D.outs.length n - 1) :
    (selectorCircuit D n).gates[anyBase D.gates.length D.outs.length n + k]? =
      (anyGates D.gates.length D.outs.length n)[k]? := by
  have hpos : anyBase D.gates.length D.outs.length n + k =
      blocksBase D.gates.length D.outs.length +
        ((numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n) + k) := by
    unfold anyBase notValidBase; omega
  rw [hpos, selectorCircuit_gate_extra]
  unfold selectorExtraGates
  have hlen1 : (((List.range (numBlocks D.outs.length n)).flatMap fun m =>
      blockGates D.gates.length D.outs.length n m) ++
      notValidGates D.gates.length D.outs.length n).length =
      numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n := by
    rw [List.length_append,
      flatMap_range_length _ _ _ (fun _ _ => blockGates_length D.gates.length D.outs.length n _),
      notValidGates_length]
  rw [List.append_assoc _ (anyGates D.gates.length D.outs.length n),
      List.append_assoc _ (anyGates D.gates.length D.outs.length n ++ _)]
  rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1]
  have hsub : numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n + k -
      (numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n) = k := by omega
  rw [hsub, List.append_assoc, List.getElem?_append_left (by rw [anyGates_length]; exact hk)]

private lemma anyGates_getElem?_leaf (g0 o0 n m : ℕ) (hm : m < K2 o0 n) :
    (anyGates g0 o0 n)[m]? =
      some (if m < numBlocks o0 n then Gate.or (blockValidGate g0 o0 n m) (cF g0) else Gate.const false) := by
  unfold anyGates; rw [List.getElem?_append_left (by simp [hm])]; simp [hm]

private lemma anyGates_getElem?_tree (g0 o0 n r : ℕ) (hr : r < K2 o0 n - 1) :
    (anyGates g0 o0 n)[K2 o0 n + r]? =
      some (.or (anyBase g0 o0 n + 2 * r) (anyBase g0 o0 n + 2 * r + 1)) := by
  unfold anyGates; rw [List.getElem?_append_right (by simp), List.length_map, List.length_range]
  simp [flatTreeGates, hr]

private lemma selectorCircuit_gate_first (D : Circuit) (n m k : ℕ)
    (hm : m < numBlocks D.outs.length n) (hk : k < firstStride D.outs.length n) :
    (selectorCircuit D n).gates[firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n + k]? =
      (firstBlockGates D.gates.length D.outs.length n m)[k]? := by
  have hpos : firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n + k =
      blocksBase D.gates.length D.outs.length +
        ((numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n + (2 * K2 D.outs.length n - 1)) +
        (m * firstStride D.outs.length n + k)) := by
    unfold firstBase anyBase notValidBase; omega
  rw [hpos, selectorCircuit_gate_extra]
  unfold selectorExtraGates
  have hlen1 : (((List.range (numBlocks D.outs.length n)).flatMap fun m =>
      blockGates D.gates.length D.outs.length n m) ++
      notValidGates D.gates.length D.outs.length n ++ anyGates D.gates.length D.outs.length n).length =
      numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n + (2 * K2 D.outs.length n - 1) := by
    rw [List.length_append, List.length_append,
      flatMap_range_length _ _ _ (fun _ _ => blockGates_length D.gates.length D.outs.length n _),
      notValidGates_length, anyGates_length]
  rw [List.append_assoc _ ((List.range (numBlocks D.outs.length n)).flatMap _)]
  rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1]
  have hsub : numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n + (2 * K2 D.outs.length n - 1) +
      (m * firstStride D.outs.length n + k) -
      (numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n + (2 * K2 D.outs.length n - 1)) =
      m * firstStride D.outs.length n + k := by omega
  have hlen2 : ((List.range (numBlocks D.outs.length n)).flatMap fun m =>
      firstBlockGates D.gates.length D.outs.length n m).length =
      numBlocks D.outs.length n * firstStride D.outs.length n :=
    flatMap_range_length _ _ _ (fun _ _ => firstBlockGates_length D.gates.length D.outs.length n _)
  have hlt : m * firstStride D.outs.length n + k < numBlocks D.outs.length n * firstStride D.outs.length n := by
    have : (m + 1) * firstStride D.outs.length n ≤ numBlocks D.outs.length n * firstStride D.outs.length n :=
      Nat.mul_le_mul_right _ hm
    rw [Nat.succ_mul] at this; omega
  rw [hsub, List.getElem?_append_left (by rw [hlen2]; exact hlt)]
  exact flatMap_range_getElem? _ _ _ (fun _ _ => firstBlockGates_length D.gates.length D.outs.length n _) m k hm hk

private lemma firstBlockGates_getElem?_leaf (g0 o0 n m m' : ℕ) (hm' : m' < K2 o0 n) :
    (firstBlockGates g0 o0 n m)[m']? =
      some (if m' < m then Gate.or (notValidBase g0 o0 n + m') (cF g0) else Gate.const true) := by
  unfold firstBlockGates
  rw [List.append_assoc, List.getElem?_append_left (by simp [hm'])]; simp [hm']

private lemma firstBlockGates_getElem?_tree (g0 o0 n m r : ℕ) (hr : r < K2 o0 n - 1) :
    (firstBlockGates g0 o0 n m)[K2 o0 n + r]? =
      some (.and (firstBase g0 o0 n + m * firstStride o0 n + 2 * r)
                 (firstBase g0 o0 n + m * firstStride o0 n + 2 * r + 1)) := by
  unfold firstBlockGates
  rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_map, List.length_range]
  have hsub : K2 o0 n + r - K2 o0 n = r := by omega
  rw [hsub, List.getElem?_append_left (by simp [flatTreeGates, hr])]
  simp [flatTreeGates, hr]

private lemma firstBlockGates_getElem?_and (g0 o0 n m : ℕ) :
    (firstBlockGates g0 o0 n m)[2 * K2 o0 n - 1]? =
      some (.and (blockValidGate g0 o0 n m) (firstNoEarlierRoot g0 o0 n m)) := by
  have hK : 1 ≤ K2 o0 n := pow2Ceil_pos _
  unfold firstBlockGates
  have hlen12 : ((List.range (K2 o0 n)).map (fun m' =>
      if m' < m then Gate.or (notValidBase g0 o0 n + m') (cF g0) else Gate.const true) ++
      flatTreeGates false (firstBase g0 o0 n + m * firstStride o0 n) (K2 o0 n)).length =
      2 * K2 o0 n - 1 := by unfold flatTreeGates; simp; omega
  rw [List.getElem?_append_right (by rw [hlen12]), hlen12]; simp

private lemma selectorCircuit_gate_mux (D : Circuit) (n p k : ℕ)
    (hp : p < n * n) (hk : k < muxStride D.outs.length n) :
    (selectorCircuit D n).gates[muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n + k]? =
      (muxBitGates D.gates.length D.outs.length n p)[k]? := by
  have hpos : muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n + k =
      blocksBase D.gates.length D.outs.length +
        ((numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n + (2 * K2 D.outs.length n - 1) +
        numBlocks D.outs.length n * firstStride D.outs.length n) + (p * muxStride D.outs.length n + k)) := by
    unfold muxBase firstBase anyBase notValidBase; omega
  rw [hpos, selectorCircuit_gate_extra]
  unfold selectorExtraGates
  have hlen1 : (((List.range (numBlocks D.outs.length n)).flatMap fun m =>
      blockGates D.gates.length D.outs.length n m) ++
      notValidGates D.gates.length D.outs.length n ++ anyGates D.gates.length D.outs.length n ++
      ((List.range (numBlocks D.outs.length n)).flatMap fun m =>
        firstBlockGates D.gates.length D.outs.length n m)).length =
      numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n + (2 * K2 D.outs.length n - 1) +
        numBlocks D.outs.length n * firstStride D.outs.length n := by
    rw [List.length_append, List.length_append, List.length_append,
      flatMap_range_length _ _ _ (fun _ _ => blockGates_length D.gates.length D.outs.length n _),
      notValidGates_length, anyGates_length,
      flatMap_range_length _ _ _ (fun _ _ => firstBlockGates_length D.gates.length D.outs.length n _)]
  rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1]
  have hsub : numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n +
      (2 * K2 D.outs.length n - 1) + numBlocks D.outs.length n * firstStride D.outs.length n +
      (p * muxStride D.outs.length n + k) -
      (numBlocks D.outs.length n * blockStride n + numBlocks D.outs.length n +
      (2 * K2 D.outs.length n - 1) + numBlocks D.outs.length n * firstStride D.outs.length n) =
      p * muxStride D.outs.length n + k := by omega
  rw [hsub]
  exact flatMap_range_getElem? _ _ _ (fun _ _ => muxBitGates_length D.gates.length D.outs.length n _) p k hp hk

private lemma muxBitGates_getElem?_leaf (g0 o0 n p m : ℕ) (hm : m < K2 o0 n) :
    (muxBitGates g0 o0 n p)[m]? =
      some (if m < numBlocks o0 n then
              Gate.and (firstValidGate g0 o0 n m) (outBase g0 + m * bs n + 1 + p)
            else Gate.const false) := by
  unfold muxBitGates; rw [List.getElem?_append_left (by simp [hm])]; simp [hm]

private lemma muxBitGates_getElem?_tree (g0 o0 n p r : ℕ) (hr : r < K2 o0 n - 1) :
    (muxBitGates g0 o0 n p)[K2 o0 n + r]? =
      some (.or (muxBase g0 o0 n + p * muxStride o0 n + 2 * r)
                (muxBase g0 o0 n + p * muxStride o0 n + 2 * r + 1)) := by
  unfold muxBitGates; rw [List.getElem?_append_right (by simp), List.length_map, List.length_range]
  simp [flatTreeGates, hr]

/-! ### Validity of `selectorCircuit` -/

private lemma rowGates_valid (g0 o0 n m i k : ℕ) (g : Gate)
    (hm : m < numBlocks o0 n) (hi : i < n)
    (hg : (rowGates g0 o0 n m i)[k]? = some g) :
    Gate.Valid (n * n) (rowBase g0 o0 n m i + k) g := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  have hN2 : 1 ≤ N2 n * N2 n := Nat.mul_pos hN hN
  have hbase_ge : blocksBase g0 o0 ≤ rowBase g0 o0 n m i := by unfold rowBase; omega
  have hcF_lt : cF g0 < rowBase g0 o0 n m i := by unfold cF rowBase blocksBase; omega
  by_cases h1 : k < N2 n
  · rw [rowGates_getElem?_leaf1 g0 o0 n m i k h1] at hg
    cases Option.some.inj hg
    split_ifs with hj
    · exact ⟨(bitGate_lt_blocksBase g0 o0 n m i k hm hi hj).trans_le (by omega), by omega⟩
    · trivial
  · by_cases h2 : k < rowHas1Len n
    · have hr : k - N2 n < N2 n - 1 := by unfold rowHas1Len at h2; omega
      have hkeq : k = N2 n + (k - N2 n) := by omega
      rw [hkeq, rowGates_getElem?_tree1 g0 o0 n m i _ hr] at hg
      cases Option.some.inj hg; simp only [Gate.Valid]; omega
    · by_cases h3 : k < rowHas1Len n + N2 n * N2 n
      · have hq : k - rowHas1Len n < N2 n * N2 n := by omega
        have hkeq : k = rowHas1Len n + (k - rowHas1Len n) := by omega
        rw [hkeq, rowGates_getElem?_leaf2 g0 o0 n m i _ hq] at hg
        cases Option.some.inj hg
        split_ifs with hc
        · exact ⟨(bitGate_lt_blocksBase g0 o0 n m i _ hm hi hc.1).trans_le (by omega),
                 (bitGate_lt_blocksBase g0 o0 n m i _ hm hi hc.2.1).trans_le (by omega)⟩
        · trivial
      · by_cases h4 : k < rowHas1Len n + rowHas2Len n
        · have hr : k - (rowHas1Len n + N2 n * N2 n) < N2 n * N2 n - 1 := by
            unfold rowHas2Len at h4; omega
          have hkeq : k = rowHas1Len n + N2 n * N2 n + (k - (rowHas1Len n + N2 n * N2 n)) := by omega
          rw [hkeq, rowGates_getElem?_tree2 g0 o0 n m i _ hr] at hg
          cases Option.some.inj hg; simp only [Gate.Valid, rowHas2Base]; omega
        · by_cases h5 : k = rowHas1Len n + rowHas2Len n
          · subst h5
            rw [rowGates_getElem?_not] at hg
            cases Option.some.inj hg
            simp only [Gate.Valid, rowHas2Root, rowHas2Base, rowHas2Len]; omega
          · by_cases h6 : k = rowHas1Len n + rowHas2Len n + 1
            · subst h6
              rw [rowGates_getElem?_exact1] at hg
              cases Option.some.inj hg
              simp only [Gate.Valid, rowHas1Root, rowNotHas2Gate, rowHas2Base, rowHas1Len]; omega
            · have hk_ge : (rowGates g0 o0 n m i).length ≤ k := by
                rw [rowGates_length]; unfold rowStride; omega
              rw [List.getElem?_eq_none hk_ge] at hg; cases hg

private lemma selectorCircuit_valid (D : Circuit) (n : ℕ) (hD : D.Valid (n * n)) :
    (selectorCircuit D n).Valid (n * n) := by
  have hN : 1 ≤ N2 n := pow2Ceil_pos n
  have hK : 1 ≤ K2 D.outs.length n := pow2Ceil_pos _
  refine ⟨?_, ?_⟩
  · intro idx g hg
    by_cases h1 : idx < D.gates.length
    · rw [selectorCircuit_gate_prefix D n idx h1] at hg; exact hD.1 idx g hg
    · by_cases h2 : idx = D.gates.length
      · subst h2; rw [show D.gates.length = cF D.gates.length from rfl, selectorCircuit_gate_cF] at hg
        cases Option.some.inj hg; trivial
      · by_cases h3 : idx = D.gates.length + 1
        · subst h3; rw [show D.gates.length + 1 = cT D.gates.length from rfl, selectorCircuit_gate_cT] at hg
          cases Option.some.inj hg; trivial
        · by_cases h4 : idx < blocksBase D.gates.length D.outs.length
          · have hidx_eq : idx = outBase D.gates.length + (idx - outBase D.gates.length) := by
              unfold outBase; omega
            have hlt : idx - outBase D.gates.length < D.outs.length := by
              unfold blocksBase at h4; unfold outBase; omega
            rw [hidx_eq, selectorCircuit_gate_out D n _ hlt] at hg
            cases Option.some.inj hg
            have ho := hD.2 D.outs[idx - outBase D.gates.length] (List.getElem_mem hlt)
            simp only [Gate.Valid, cF]; unfold outBase at *; omega
          · by_cases h5 : idx < notValidBase D.gates.length D.outs.length n
            · let off := idx - blocksBase D.gates.length D.outs.length
              have hoff_lt : off < numBlocks D.outs.length n * blockStride n := by
                unfold notValidBase at h5; omega
              have hbs_pos : 0 < blockStride n := by unfold blockStride; omega
              let m := off / blockStride n
              let blkOff := off % blockStride n
              have hm : m < numBlocks D.outs.length n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              have hblk : blkOff < blockStride n := Nat.mod_lt off hbs_pos
              have hdiv_blk : m * blockStride n + blkOff = off := Nat.div_add_mod' off (blockStride n)
              by_cases hrow : blkOff < n * rowStride n
              · have hrs_pos : 0 < rowStride n := by unfold rowStride; omega
                let i := blkOff / rowStride n
                let k := blkOff % rowStride n
                have hi : i < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                have hk : k < rowStride n := Nat.mod_lt blkOff hrs_pos
                have hdiv_r : i * rowStride n + k = blkOff := Nat.div_add_mod' blkOff (rowStride n)
                have hidx_r : idx = rowBase D.gates.length D.outs.length n m i + k := by
                  unfold rowBase; omega
                rw [hidx_r, selectorCircuit_gate_row D n m i k hm hi hk] at hg
                rw [hidx_r]; exact rowGates_valid D.gates.length D.outs.length n m i k g hm hi hg
              · by_cases hleaf : blkOff < n * rowStride n + N2 n
                · let i := blkOff - n * rowStride n
                  have hi : i < N2 n := by omega
                  have hidx_b : idx = blockAndBase D.gates.length D.outs.length n m + i := by
                    unfold blockAndBase; omega
                  rw [hidx_b, selectorCircuit_gate_blockAnd_leaf D n m i hm hi] at hg
                  cases Option.some.inj hg
                  rw [hidx_b]
                  split_ifs with hin
                  · exact ⟨(rowExact1Gate_lt_blockAndBase D.gates.length D.outs.length n m i hin).trans_le (by omega),
                           by unfold cF blockAndBase blocksBase; omega⟩
                  · trivial
                · let r := blkOff - (n * rowStride n + N2 n)
                  have hr : r < N2 n - 1 := by unfold blockStride at hblk; omega
                  have hidx_t : idx = blockAndBase D.gates.length D.outs.length n m + N2 n + r := by
                    unfold blockAndBase; omega
                  rw [hidx_t, selectorCircuit_gate_blockAnd_tree D n m r hm hr] at hg
                  cases Option.some.inj hg; rw [hidx_t]; simp only [Gate.Valid]; omega
            · by_cases h6 : idx < anyBase D.gates.length D.outs.length n
              · let m := idx - notValidBase D.gates.length D.outs.length n
                have hm : m < numBlocks D.outs.length n := by unfold anyBase at h6; omega
                have hidx_eq : idx = notValidBase D.gates.length D.outs.length n + m := by omega
                rw [hidx_eq, selectorCircuit_gate_notValid D n m hm] at hg
                cases Option.some.inj hg; rw [hidx_eq]
                exact (blockValidGate_lt_notValidBase D.gates.length D.outs.length n m hm).trans_le (by omega)
              · by_cases h7 : idx < firstBase D.gates.length D.outs.length n
                · let k := idx - anyBase D.gates.length D.outs.length n
                  have hk : k < 2 * K2 D.outs.length n - 1 := by unfold firstBase at h7; omega
                  have hidx_eq : idx = anyBase D.gates.length D.outs.length n + k := by omega
                  rw [hidx_eq, selectorCircuit_gate_any D n k hk] at hg
                  rw [hidx_eq]
                  by_cases hl : k < K2 D.outs.length n
                  · rw [anyGates_getElem?_leaf D.gates.length D.outs.length n k hl] at hg
                    cases Option.some.inj hg
                    split_ifs with hmk
                    · exact ⟨(blockValidGate_lt_notValidBase D.gates.length D.outs.length n k hmk).trans_le
                          (by unfold anyBase; omega),
                        by unfold cF anyBase notValidBase blocksBase; omega⟩
                    · trivial
                  · have hr : k - K2 D.outs.length n < K2 D.outs.length n - 1 := by omega
                    have hkeq : k = K2 D.outs.length n + (k - K2 D.outs.length n) := by omega
                    rw [hkeq, anyGates_getElem?_tree D.gates.length D.outs.length n _ hr] at hg
                    cases Option.some.inj hg; simp only [Gate.Valid]; omega
                · by_cases h8 : idx < muxBase D.gates.length D.outs.length n
                  · let off := idx - firstBase D.gates.length D.outs.length n
                    have hoff : off < numBlocks D.outs.length n * firstStride D.outs.length n := by
                      unfold muxBase at h8; omega
                    have hfs_pos : 0 < firstStride D.outs.length n := by unfold firstStride; omega
                    let m := off / firstStride D.outs.length n
                    let k := off % firstStride D.outs.length n
                    have hm : m < numBlocks D.outs.length n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                    have hk : k < firstStride D.outs.length n := Nat.mod_lt off hfs_pos
                    have hdiv_f : m * firstStride D.outs.length n + k = off :=
                      Nat.div_add_mod' off (firstStride D.outs.length n)
                    have hidx_eq : idx = firstBase D.gates.length D.outs.length n +
                        m * firstStride D.outs.length n + k := by omega
                    rw [hidx_eq, selectorCircuit_gate_first D n m k hm hk] at hg
                    rw [hidx_eq]
                    by_cases hl : k < K2 D.outs.length n
                    · rw [firstBlockGates_getElem?_leaf D.gates.length D.outs.length n m k hl] at hg
                      cases Option.some.inj hg
                      split_ifs with hkm
                      · simp only [Gate.Valid, firstBase, anyBase, cF, blocksBase, notValidBase]; omega
                      · trivial
                    · by_cases ht : k < 2 * K2 D.outs.length n - 1
                      · have hr : k - K2 D.outs.length n < K2 D.outs.length n - 1 := by omega
                        have hkeq : k = K2 D.outs.length n + (k - K2 D.outs.length n) := by omega
                        rw [hkeq, firstBlockGates_getElem?_tree D.gates.length D.outs.length n m _ hr] at hg
                        cases Option.some.inj hg; simp only [Gate.Valid]; omega
                      · have hkeq : k = 2 * K2 D.outs.length n - 1 := by unfold firstStride at hk; omega
                        rw [hkeq, firstBlockGates_getElem?_and D.gates.length D.outs.length n m] at hg
                        cases Option.some.inj hg
                        refine ⟨(blockValidGate_lt_notValidBase D.gates.length D.outs.length n m hm).trans_le
                            (by unfold firstBase anyBase; omega), ?_⟩
                        unfold firstNoEarlierRoot; omega
                  · have hlt_tot : idx < totalGates D.gates.length D.outs.length n := by
                      rw [← selectorCircuit_gates_length D n]
                      by_contra h; rw [List.getElem?_eq_none (by omega)] at hg; cases hg
                    let off := idx - muxBase D.gates.length D.outs.length n
                    have hoff : off < (n * n) * muxStride D.outs.length n := by
                      unfold totalGates at hlt_tot; omega
                    have hms_pos : 0 < muxStride D.outs.length n := by unfold muxStride; omega
                    let p := off / muxStride D.outs.length n
                    let k := off % muxStride D.outs.length n
                    have hp : p < n * n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                    have hk : k < muxStride D.outs.length n := Nat.mod_lt off hms_pos
                    have hdiv_m : p * muxStride D.outs.length n + k = off :=
                      Nat.div_add_mod' off (muxStride D.outs.length n)
                    have hidx_eq : idx = muxBase D.gates.length D.outs.length n +
                        p * muxStride D.outs.length n + k := by omega
                    rw [hidx_eq, selectorCircuit_gate_mux D n p k hp hk] at hg
                    rw [hidx_eq]
                    by_cases hl : k < K2 D.outs.length n
                    · rw [muxBitGates_getElem?_leaf D.gates.length D.outs.length n p k hl] at hg
                      cases Option.some.inj hg
                      split_ifs with hmk
                      · exact ⟨(firstValidGate_lt_muxBase D.gates.length D.outs.length n k hmk).trans_le (by omega),
                               (muxBit_lt_blocksBase D.gates.length D.outs.length n k p hmk hp).trans_le
                                 (by unfold muxBase firstBase anyBase notValidBase; omega)⟩
                      · trivial
                    · have hr : k - K2 D.outs.length n < K2 D.outs.length n - 1 := by unfold muxStride at hk; omega
                      have hkeq : k = K2 D.outs.length n + (k - K2 D.outs.length n) := by omega
                      rw [hkeq, muxBitGates_getElem?_tree D.gates.length D.outs.length n p _ hr] at hg
                      cases Option.some.inj hg; simp only [Gate.Valid]; omega
  · intro o ho
    rw [selectorCircuit_gates_length]
    unfold selectorCircuit at ho
    simp only [List.mem_cons, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨p, hp, rfl⟩
    · simp only [anyGate, totalGates, muxBase, firstBase]; omega
    · simp only [muxOutGate, totalGates]
      have h1 : (p + 1) * muxStride D.outs.length n ≤ (n * n) * muxStride D.outs.length n :=
        Nat.mul_le_mul_right _ hp
      rw [Nat.succ_mul] at h1
      have h2 : muxStride D.outs.length n = 2 * K2 D.outs.length n - 1 := rfl
      omega

/-! ### Depth and Size Bounds of `selectorCircuit` -/

private lemma selectorCircuit_depth_le (D : Circuit) (n : ℕ) (hD : D.Valid (n * n)) :
    circuitDepth (selectorCircuit D n) ≤
      circuitDepth D + 9 + 3 * pow2CeilLog n + 2 * pow2CeilLog (numBlocks D.outs.length n) := by
  have hN_pos : 1 ≤ N2 n := pow2Ceil_pos n
  have hN2_pos : 1 ≤ N2 n * N2 n := Nat.mul_pos hN_pos hN_pos
  have hK_pos : 1 ≤ K2 D.outs.length n := pow2Ceil_pos _
  have hN_eq : N2 n = 2 ^ pow2CeilLog n := rfl
  have hN2_eq : N2 n * N2 n = 2 ^ (2 * pow2CeilLog n) := by rw [hN_eq, two_mul, Nat.pow_add]
  have hK_eq : K2 D.outs.length n = 2 ^ pow2CeilLog (numBlocks D.outs.length n) := rfl
  have hd_cF : (depthAux (selectorCircuit D n).gates []).getD (cF D.gates.length) 0 = 0 :=
    depthAux_const (selectorCircuit D n).gates (cF D.gates.length) false (selectorCircuit_gate_cF D n)
  have hd_out : ∀ idx < D.outs.length,
      (depthAux (selectorCircuit D n).gates []).getD (outBase D.gates.length + idx) 0 ≤ circuitDepth D + 1 := by
    intro idx hidx
    have hg := selectorCircuit_gate_out D n idx hidx
    have ho : D.outs[idx] < D.gates.length := hD.2 _ (List.getElem_mem hidx)
    rw [depthAux_or (selectorCircuit D n).gates _ _ _ (by unfold outBase; omega)
        (by unfold outBase cF; omega) hg, hd_cF]
    have hpref : (depthAux (selectorCircuit D n).gates []).getD D.outs[idx] 0 =
        (depthAux D.gates []).getD D.outs[idx] 0 := by
      show (depthAux (D.gates ++ [Gate.const false, Gate.const true] ++
        (D.outs.map fun o => Gate.or o (cF D.gates.length)) ++
        selectorExtraGates D.gates.length D.outs.length n) []).getD _ 0 = _
      rw [List.append_assoc, List.append_assoc, depthAux_append,
        depthAux_getD_lt _ _ _ (by rw [depthAux_length]; simpa using ho)]
    rw [hpref]
    have hle : (depthAux D.gates []).getD D.outs[idx] 0 ≤ circuitDepth D :=
      le_foldr_max _ _ (List.mem_map.mpr ⟨D.outs[idx], List.getElem_mem hidx, rfl⟩)
    omega
  have hd_bit : ∀ m < numBlocks D.outs.length n, ∀ i < n, ∀ j < n,
      (depthAux (selectorCircuit D n).gates []).getD (bitGate D.gates.length n m i j) 0 ≤ circuitDepth D + 1 := by
    intro m hm i hi j hj
    have hidx : m * bs n + 1 + i * n + j < D.outs.length := by
      have h1 := bitGate_lt_blocksBase D.gates.length D.outs.length n m i j hm hi hj
      unfold bitGate blocksBase outBase at h1; omega
    have heq : bitGate D.gates.length n m i j = outBase D.gates.length + (m * bs n + 1 + i * n + j) := by
      unfold bitGate; omega
    rw [heq]; exact hd_out _ hidx
  have hd_rowExact1 : ∀ m < numBlocks D.outs.length n, ∀ i < n,
      (depthAux (selectorCircuit D n).gates []).getD (rowExact1Gate D.gates.length D.outs.length n m i) 0 ≤
        circuitDepth D + 4 + 2 * pow2CeilLog n := by
    intro m hm i hi
    have h1_leaf : ∀ j < 2 ^ pow2CeilLog n,
        (depthAux (selectorCircuit D n).gates []).getD (rowBase D.gates.length D.outs.length n m i + j) 0 ≤
          circuitDepth D + 2 := by
      intro j hj
      have hg := selectorCircuit_gate_row D n m i j hm hi (by unfold rowStride rowHas1Len; rw [hN_eq]; omega)
      rw [rowGates_getElem?_leaf1 D.gates.length D.outs.length n m i j hj] at hg
      split_ifs at hg with hjn
      · rw [depthAux_or (selectorCircuit D n).gates _ _ _
            ((bitGate_lt_blocksBase D.gates.length D.outs.length n m i j hm hi hjn).trans_le
              (by unfold rowBase; omega))
            (by unfold cF rowBase blocksBase; omega) hg, hd_cF]
        have := hd_bit m hm i hi j hjn; omega
      · rw [depthAux_const (selectorCircuit D n).gates _ false hg]; omega
    have h1_tree : ∀ r < 2 ^ pow2CeilLog n - 1,
        (selectorCircuit D n).gates[rowBase D.gates.length D.outs.length n m i + 2 ^ pow2CeilLog n + r]? =
          some (.or (rowBase D.gates.length D.outs.length n m i + 2 * r)
                    (rowBase D.gates.length D.outs.length n m i + 2 * r + 1)) := by
      intro r hr
      have hidx : rowBase D.gates.length D.outs.length n m i + 2 ^ pow2CeilLog n + r =
          rowBase D.gates.length D.outs.length n m i + (N2 n + r) := by rw [hN_eq]; omega
      rw [hidx, selectorCircuit_gate_row D n m i (N2 n + r) hm hi
        (by unfold rowStride rowHas1Len; rw [hN_eq]; omega)]
      exact rowGates_getElem?_tree1 D.gates.length D.outs.length n m i r hr
    have hd_r1 : (depthAux (selectorCircuit D n).gates []).getD (rowHas1Root D.gates.length D.outs.length n m i) 0 ≤
        circuitDepth D + 2 + pow2CeilLog n :=
      flatTree_depth true (selectorCircuit D n).gates (pow2CeilLog n)
        (rowBase D.gates.length D.outs.length n m i) (circuitDepth D + 2) (by simpa using h1_tree) h1_leaf
    have h2_leaf : ∀ q < 2 ^ (2 * pow2CeilLog n),
        (depthAux (selectorCircuit D n).gates []).getD (rowHas2Base D.gates.length D.outs.length n m i + q) 0 ≤
          circuitDepth D + 2 := by
      intro q hq
      have hq' : q < N2 n * N2 n := by rwa [hN2_eq]
      have hidx : rowHas2Base D.gates.length D.outs.length n m i + q =
          rowBase D.gates.length D.outs.length n m i + (rowHas1Len n + q) := by
        unfold rowHas2Base; omega
      rw [hidx]
      have hg := selectorCircuit_gate_row D n m i (rowHas1Len n + q) hm hi
        (by unfold rowStride rowHas2Len; omega)
      rw [rowGates_getElem?_leaf2 D.gates.length D.outs.length n m i q hq'] at hg
      split_ifs at hg with hc
      · rw [depthAux_and (selectorCircuit D n).gates _ _ _
            ((bitGate_lt_blocksBase D.gates.length D.outs.length n m i _ hm hi hc.1).trans_le
              (by unfold rowBase; omega))
            ((bitGate_lt_blocksBase D.gates.length D.outs.length n m i _ hm hi hc.2.1).trans_le
              (by unfold rowBase; omega)) hg]
        have := hd_bit m hm i hi _ hc.1; have := hd_bit m hm i hi _ hc.2.1; omega
      · rw [depthAux_const (selectorCircuit D n).gates _ false hg]; omega
    have h2_tree : ∀ r < 2 ^ (2 * pow2CeilLog n) - 1,
        (selectorCircuit D n).gates[rowHas2Base D.gates.length D.outs.length n m i + 2 ^ (2 * pow2CeilLog n) + r]? =
          some (.or (rowHas2Base D.gates.length D.outs.length n m i + 2 * r)
                    (rowHas2Base D.gates.length D.outs.length n m i + 2 * r + 1)) := by
      intro r hr
      have hr' : r < N2 n * N2 n - 1 := by rwa [hN2_eq]
      have hidx : rowHas2Base D.gates.length D.outs.length n m i + 2 ^ (2 * pow2CeilLog n) + r =
          rowBase D.gates.length D.outs.length n m i + (rowHas1Len n + N2 n * N2 n + r) := by
        unfold rowHas2Base; rw [hN2_eq]; omega
      rw [hidx, selectorCircuit_gate_row D n m i _ hm hi (by unfold rowStride rowHas2Len; omega)]
      exact rowGates_getElem?_tree2 D.gates.length D.outs.length n m i r hr'
    have hd_r2 : (depthAux (selectorCircuit D n).gates []).getD (rowHas2Root D.gates.length D.outs.length n m i) 0 ≤
        circuitDepth D + 2 + 2 * pow2CeilLog n := by
      have h := flatTree_depth true (selectorCircuit D n).gates (2 * pow2CeilLog n)
        (rowHas2Base D.gates.length D.outs.length n m i) (circuitDepth D + 2)
        (by simpa using h2_tree) h2_leaf
      have heq : rowHas2Root D.gates.length D.outs.length n m i =
          rowHas2Base D.gates.length D.outs.length n m i + (2 * 2 ^ (2 * pow2CeilLog n) - 2) := by
        unfold rowHas2Root; rw [hN2_eq]
      rwa [heq]
    have hg_not : (selectorCircuit D n).gates[rowNotHas2Gate D.gates.length D.outs.length n m i]? =
        some (.not (rowHas2Root D.gates.length D.outs.length n m i)) := by
      have hidx : rowNotHas2Gate D.gates.length D.outs.length n m i =
          rowBase D.gates.length D.outs.length n m i + (rowHas1Len n + rowHas2Len n) := by
        unfold rowNotHas2Gate rowHas2Base; omega
      rw [hidx, selectorCircuit_gate_row D n m i _ hm hi (by unfold rowStride; omega)]
      exact rowGates_getElem?_not D.gates.length D.outs.length n m i
    have hg_ex1 : (selectorCircuit D n).gates[rowExact1Gate D.gates.length D.outs.length n m i]? =
        some (.and (rowHas1Root D.gates.length D.outs.length n m i)
                   (rowNotHas2Gate D.gates.length D.outs.length n m i)) := by
      have hidx : rowExact1Gate D.gates.length D.outs.length n m i =
          rowBase D.gates.length D.outs.length n m i + (rowHas1Len n + rowHas2Len n + 1) := by
        unfold rowExact1Gate rowHas2Base; omega
      rw [hidx, selectorCircuit_gate_row D n m i _ hm hi (by unfold rowStride; omega)]
      exact rowGates_getElem?_exact1 D.gates.length D.outs.length n m i
    have hd_not : (depthAux (selectorCircuit D n).gates []).getD (rowNotHas2Gate D.gates.length D.outs.length n m i) 0 ≤
        circuitDepth D + 3 + 2 * pow2CeilLog n := by
      rw [depthAux_not (selectorCircuit D n).gates _ _
        (by unfold rowHas2Root rowNotHas2Gate rowHas2Len; omega) hg_not]; omega
    rw [depthAux_and (selectorCircuit D n).gates _ _ _
        (by unfold rowHas1Root rowExact1Gate rowHas2Base rowHas1Len; omega)
        (by unfold rowNotHas2Gate rowExact1Gate; omega) hg_ex1]
    omega
  have hd_blk : ∀ m < numBlocks D.outs.length n,
      (depthAux (selectorCircuit D n).gates []).getD (blockValidGate D.gates.length D.outs.length n m) 0 ≤
        circuitDepth D + 5 + 3 * pow2CeilLog n := by
    intro m hm
    have hleaf : ∀ i < 2 ^ pow2CeilLog n,
        (depthAux (selectorCircuit D n).gates []).getD (blockAndBase D.gates.length D.outs.length n m + i) 0 ≤
          circuitDepth D + 5 + 2 * pow2CeilLog n := by
      intro i hi
      have hg := selectorCircuit_gate_blockAnd_leaf D n m i hm hi
      split_ifs at hg with hin
      · rw [depthAux_or (selectorCircuit D n).gates _ _ _
            ((rowExact1Gate_lt_blockAndBase D.gates.length D.outs.length n m i hin).trans_le (by omega))
            (by unfold cF blockAndBase blocksBase; omega) hg, hd_cF]
        have := hd_rowExact1 m hm i hin; omega
      · rw [depthAux_const (selectorCircuit D n).gates _ true hg]; omega
    have htree : ∀ r < 2 ^ pow2CeilLog n - 1,
        (selectorCircuit D n).gates[blockAndBase D.gates.length D.outs.length n m + 2 ^ pow2CeilLog n + r]? =
          some (.and (blockAndBase D.gates.length D.outs.length n m + 2 * r)
                     (blockAndBase D.gates.length D.outs.length n m + 2 * r + 1)) :=
      fun r hr => selectorCircuit_gate_blockAnd_tree D n m r hm hr
    have h := flatTree_depth false (selectorCircuit D n).gates (pow2CeilLog n)
      (blockAndBase D.gates.length D.outs.length n m) (circuitDepth D + 5 + 2 * pow2CeilLog n)
      (by simpa using htree) hleaf
    have heq : blockValidGate D.gates.length D.outs.length n m =
        blockAndBase D.gates.length D.outs.length n m + (2 * 2 ^ pow2CeilLog n - 2) := rfl
    rw [heq]; omega
  have hd_notBlk : ∀ m < numBlocks D.outs.length n,
      (depthAux (selectorCircuit D n).gates []).getD (notValidBase D.gates.length D.outs.length n + m) 0 ≤
        circuitDepth D + 6 + 3 * pow2CeilLog n := by
    intro m hm
    have hg := selectorCircuit_gate_notValid D n m hm
    rw [depthAux_not (selectorCircuit D n).gates _ _
      ((blockValidGate_lt_notValidBase D.gates.length D.outs.length n m hm).trans_le (by omega)) hg]
    have := hd_blk m hm; omega
  have hd_any : (depthAux (selectorCircuit D n).gates []).getD (anyGate D.gates.length D.outs.length n) 0 ≤
      circuitDepth D + 6 + 3 * pow2CeilLog n + pow2CeilLog (numBlocks D.outs.length n) := by
    have hleaf : ∀ m < 2 ^ pow2CeilLog (numBlocks D.outs.length n),
        (depthAux (selectorCircuit D n).gates []).getD (anyBase D.gates.length D.outs.length n + m) 0 ≤
          circuitDepth D + 6 + 3 * pow2CeilLog n := by
      intro m hm
      have hg := selectorCircuit_gate_any D n m (by rw [hK_eq]; omega)
      rw [anyGates_getElem?_leaf D.gates.length D.outs.length n m hm] at hg
      split_ifs at hg with hmk
      · rw [depthAux_or (selectorCircuit D n).gates _ _ _
            ((blockValidGate_lt_notValidBase D.gates.length D.outs.length n m hmk).trans_le
              (by unfold anyBase; omega))
            (by unfold cF anyBase notValidBase blocksBase; omega) hg, hd_cF]
        have := hd_blk m hmk; omega
      · rw [depthAux_const (selectorCircuit D n).gates _ false hg]; omega
    have htree : ∀ r < 2 ^ pow2CeilLog (numBlocks D.outs.length n) - 1,
        (selectorCircuit D n).gates[anyBase D.gates.length D.outs.length n +
          2 ^ pow2CeilLog (numBlocks D.outs.length n) + r]? =
          some (.or (anyBase D.gates.length D.outs.length n + 2 * r)
                    (anyBase D.gates.length D.outs.length n + 2 * r + 1)) := by
      intro r hr
      have hidx : anyBase D.gates.length D.outs.length n + 2 ^ pow2CeilLog (numBlocks D.outs.length n) + r =
          anyBase D.gates.length D.outs.length n + (K2 D.outs.length n + r) := by rw [hK_eq]; omega
      rw [hidx, selectorCircuit_gate_any D n (K2 D.outs.length n + r) (by rw [hK_eq]; omega)]
      exact anyGates_getElem?_tree D.gates.length D.outs.length n r hr
    exact flatTree_depth true (selectorCircuit D n).gates (pow2CeilLog (numBlocks D.outs.length n))
      (anyBase D.gates.length D.outs.length n) (circuitDepth D + 6 + 3 * pow2CeilLog n)
      (by simpa using htree) hleaf
  have hd_first : ∀ m < numBlocks D.outs.length n,
      (depthAux (selectorCircuit D n).gates []).getD (firstValidGate D.gates.length D.outs.length n m) 0 ≤
        circuitDepth D + 8 + 3 * pow2CeilLog n + pow2CeilLog (numBlocks D.outs.length n) := by
    intro m hm
    have hleaf : ∀ m' < 2 ^ pow2CeilLog (numBlocks D.outs.length n),
        (depthAux (selectorCircuit D n).gates []).getD
          (firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n + m') 0 ≤
          circuitDepth D + 7 + 3 * pow2CeilLog n := by
      intro m' hm'
      have hg := selectorCircuit_gate_first D n m m' hm (by unfold firstStride; rw [hK_eq]; omega)
      rw [firstBlockGates_getElem?_leaf D.gates.length D.outs.length n m m' hm'] at hg
      split_ifs at hg with hltm
      · rw [depthAux_or (selectorCircuit D n).gates _ _ _
            (by unfold firstBase anyBase; omega)
            (by unfold cF firstBase anyBase notValidBase blocksBase; omega) hg, hd_cF]
        have := hd_notBlk m' (hltm.trans hm); omega
      · rw [depthAux_const (selectorCircuit D n).gates _ true hg]; omega
    have htree : ∀ r < 2 ^ pow2CeilLog (numBlocks D.outs.length n) - 1,
        (selectorCircuit D n).gates[firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n +
          2 ^ pow2CeilLog (numBlocks D.outs.length n) + r]? =
          some (.and (firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n + 2 * r)
                     (firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n + 2 * r + 1)) := by
      intro r hr
      have hidx : firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n +
          2 ^ pow2CeilLog (numBlocks D.outs.length n) + r =
          firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n +
            (K2 D.outs.length n + r) := by rw [hK_eq]; omega
      rw [hidx, selectorCircuit_gate_first D n m (K2 D.outs.length n + r) hm (by unfold firstStride; rw [hK_eq]; omega)]
      exact firstBlockGates_getElem?_tree D.gates.length D.outs.length n m r hr
    have hd_noE : (depthAux (selectorCircuit D n).gates []).getD
        (firstNoEarlierRoot D.gates.length D.outs.length n m) 0 ≤
        circuitDepth D + 7 + 3 * pow2CeilLog n + pow2CeilLog (numBlocks D.outs.length n) :=
      flatTree_depth false (selectorCircuit D n).gates (pow2CeilLog (numBlocks D.outs.length n))
        (firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n)
        (circuitDepth D + 7 + 3 * pow2CeilLog n) (by simpa using htree) hleaf
    have hg_fv : (selectorCircuit D n).gates[firstValidGate D.gates.length D.outs.length n m]? =
        some (.and (blockValidGate D.gates.length D.outs.length n m)
                   (firstNoEarlierRoot D.gates.length D.outs.length n m)) := by
      have hg := selectorCircuit_gate_first D n m (2 * K2 D.outs.length n - 1) hm (by unfold firstStride; omega)
      rw [firstBlockGates_getElem?_and D.gates.length D.outs.length n m] at hg; exact hg
    rw [depthAux_and (selectorCircuit D n).gates _ _ _
        ((blockValidGate_lt_notValidBase D.gates.length D.outs.length n m hm).trans_le
          (by unfold firstValidGate firstBase anyBase; omega))
        (by unfold firstNoEarlierRoot firstValidGate; omega) hg_fv]
    have := hd_blk m hm; omega
  have hd_mux : ∀ p < n * n,
      (depthAux (selectorCircuit D n).gates []).getD (muxOutGate D.gates.length D.outs.length n p) 0 ≤
        circuitDepth D + 9 + 3 * pow2CeilLog n + 2 * pow2CeilLog (numBlocks D.outs.length n) := by
    intro p hp
    have hleaf : ∀ m < 2 ^ pow2CeilLog (numBlocks D.outs.length n),
        (depthAux (selectorCircuit D n).gates []).getD
          (muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n + m) 0 ≤
          circuitDepth D + 9 + 3 * pow2CeilLog n + pow2CeilLog (numBlocks D.outs.length n) := by
      intro m hm
      have hg := selectorCircuit_gate_mux D n p m hp (by unfold muxStride; rw [hK_eq]; omega)
      rw [muxBitGates_getElem?_leaf D.gates.length D.outs.length n p m hm] at hg
      split_ifs at hg with hmk
      · rw [depthAux_and (selectorCircuit D n).gates _ _ _
            ((firstValidGate_lt_muxBase D.gates.length D.outs.length n m hmk).trans_le (by omega))
            ((muxBit_lt_blocksBase D.gates.length D.outs.length n m p hmk hp).trans_le
              (by unfold muxBase firstBase anyBase notValidBase; omega)) hg]
        have h1 := hd_first m hmk
        have h2 : (depthAux (selectorCircuit D n).gates []).getD (outBase D.gates.length + m * bs n + 1 + p) 0 ≤
            circuitDepth D + 1 := by
          have hidx : m * bs n + 1 + p < D.outs.length := by
            have := muxBit_lt_blocksBase D.gates.length D.outs.length n m p hmk hp
            unfold blocksBase outBase at this; omega
          have heq : outBase D.gates.length + m * bs n + 1 + p =
              outBase D.gates.length + (m * bs n + 1 + p) := by omega
          rw [heq]; exact hd_out _ hidx
        omega
      · rw [depthAux_const (selectorCircuit D n).gates _ false hg]; omega
    have htree : ∀ r < 2 ^ pow2CeilLog (numBlocks D.outs.length n) - 1,
        (selectorCircuit D n).gates[muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n +
          2 ^ pow2CeilLog (numBlocks D.outs.length n) + r]? =
          some (.or (muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n + 2 * r)
                    (muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n + 2 * r + 1)) := by
      intro r hr
      have hidx : muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n +
          2 ^ pow2CeilLog (numBlocks D.outs.length n) + r =
          muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n +
            (K2 D.outs.length n + r) := by rw [hK_eq]; omega
      rw [hidx, selectorCircuit_gate_mux D n p (K2 D.outs.length n + r) hp (by unfold muxStride; rw [hK_eq]; omega)]
      exact muxBitGates_getElem?_tree D.gates.length D.outs.length n p r hr
    have h := flatTree_depth true (selectorCircuit D n).gates (pow2CeilLog (numBlocks D.outs.length n))
      (muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n)
      (circuitDepth D + 9 + 3 * pow2CeilLog n + pow2CeilLog (numBlocks D.outs.length n))
      (by simpa using htree) hleaf
    have heq : muxOutGate D.gates.length D.outs.length n p =
        muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n +
          (2 * 2 ^ pow2CeilLog (numBlocks D.outs.length n) - 2) := rfl
    rw [heq]; omega
  conv_lhs => unfold circuitDepth
  apply foldr_max_le
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨o, ho, rfl⟩ := hy
  unfold selectorCircuit at ho
  simp only [List.mem_cons, List.mem_map, List.mem_range] at ho
  rcases ho with rfl | ⟨p, hp, rfl⟩
  · omega
  · exact hd_mux p hp

/-! ### Functional Correctness of `selectorCircuit` -/

private lemma adjBits_length {n : ℕ} (H : SimpleGraph (Fin n)) :
    (adjBits H).length = n * n := by
  classical
  unfold adjBits
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun i => ((List.finRange n).map fun j => decide (H.Adj i j)).length) =
      List.replicate n n := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

private lemma finRange_flatMap_eq_range {α : Type} (n : ℕ) (f : Fin n → List α) :
    (List.finRange n).flatMap f =
      (List.range n).flatMap fun a => if h : a < n then f ⟨a, h⟩ else [] := by
  have hfm : ∀ {β : Type} (l : List β) (g : β → List α), l.flatMap g = (l.map g).flatten := by
    intro β l g
    induction l with
    | nil => rfl
    | cons x tl ih => simp [List.flatMap_cons, ih]
  rw [hfm (List.finRange n) f, hfm (List.range n)]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.length_map, List.length_finRange] at hi1
  simp [hi1]

open Classical in
private lemma adjBits_getElem? {n : ℕ} (H : SimpleGraph (Fin n)) (i j : Fin n) :
    (adjBits H)[i.1 * n + j.1]? = some (decide (H.Adj i j)) := by
  unfold adjBits
  rw [finRange_flatMap_eq_range]
  have hlen : ∀ a < n, (if h : a < n then (List.finRange n).map fun b => decide (H.Adj ⟨a, h⟩ b) else []).length = n := by
    intro a ha; simp [ha]
  rw [flatMap_range_getElem? n n _ hlen i.1 j.1 i.2 j.2]
  simp [i.2, j.2]

private lemma selectorCircuit_correct (D : Circuit) (n : ℕ) (hD : D.Valid (n * n))
    (G : SimpleGraph (Fin n)) (L : List (SimpleGraph (Fin n)))
    (hevalD : evalCircuit D (adjBits G) = L.flatMap fun H => true :: adjBits H) :
    (∃ H ∈ L, (∀ i, ∃! j, H.Adj i j) ∧ evalCircuit (selectorCircuit D n) (adjBits G) = true :: adjBits H) ∨
    ((evalCircuit (selectorCircuit D n) (adjBits G)).head? = some false ∧
      ¬ ∃ H ∈ L, ∀ i, ∃! j, H.Adj i j) := by
  classical
  have hN_pos : 1 ≤ N2 n := pow2Ceil_pos n
  have hN_ge : n ≤ N2 n := le_pow2Ceil n
  have hK_pos : 1 ≤ K2 D.outs.length n := pow2Ceil_pos _
  have ho0_eq : D.outs.length = L.length * bs n := by
    have h1 : D.outs.length = (evalCircuit D (adjBits G)).length := by simp [evalCircuit]
    rw [h1, hevalD]
    have hlen : ∀ H ∈ L, (true :: adjBits H).length = bs n := by
      intro H _; simp [bs, adjBits_length, Nat.add_comm]
    have haux : ∀ (M : List (SimpleGraph (Fin n))),
        (∀ H ∈ M, (true :: adjBits H).length = bs n) →
        (M.flatMap fun H => true :: adjBits H).length = M.length * bs n := by
      intro M hM
      induction M with
      | nil => simp
      | cons H tl ih =>
        rw [List.flatMap_cons, List.length_append, hM H (List.mem_cons_self ..),
          ih (fun H' h' => hM H' (List.mem_cons_of_mem _ h')), List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact haux L hlen
  have hnumB : numBlocks D.outs.length n = L.length := by
    unfold numBlocks
    rw [ho0_eq, Nat.mul_div_cancel _ (by unfold bs; omega)]
  have hK_ge : L.length ≤ K2 D.outs.length n := by rw [← hnumB]; exact le_pow2Ceil _
  have hv_cF : (evalAux (adjBits G) (selectorCircuit D n).gates []).getD (cF D.gates.length) false = false :=
    evalAux_const (adjBits G) (selectorCircuit D n).gates (cF D.gates.length) false (selectorCircuit_gate_cF D n)
  have hv_out : ∀ idx (hidx : idx < D.outs.length),
      (evalAux (adjBits G) (selectorCircuit D n).gates []).getD (outBase D.gates.length + idx) false =
        (evalCircuit D (adjBits G))[idx]?.getD false := by
    intro idx hidx
    have hg := selectorCircuit_gate_out D n idx hidx
    have ho : D.outs[idx] < D.gates.length := hD.2 _ (List.getElem_mem hidx)
    rw [evalAux_or (adjBits G) (selectorCircuit D n).gates _ _ _
        (by unfold outBase; omega) (by unfold outBase cF; omega) hg, hv_cF, Bool.or_false]
    have hpref : (evalAux (adjBits G) (selectorCircuit D n).gates []).getD D.outs[idx] false =
        (evalAux (adjBits G) D.gates []).getD D.outs[idx] false := by
      show (evalAux (adjBits G) (D.gates ++ [Gate.const false, Gate.const true] ++
        (D.outs.map fun o => Gate.or o (cF D.gates.length)) ++
        selectorExtraGates D.gates.length D.outs.length n) []).getD _ false = _
      rw [List.append_assoc, List.append_assoc, evalAux_append,
        evalAux_getD_lt (adjBits G) _ _ _ (by rw [evalAux_length]; simpa using ho)]
    rw [hpref]
    simp [evalCircuit, List.getElem?_eq_getElem hidx]
  have hv_block_bit : ∀ m (hm : m < L.length) (p : ℕ) (hp : p < n * n),
      (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
        (outBase D.gates.length + m * bs n + 1 + p) false = (adjBits L[m])[p]?.getD false := by
    intro m hm p hp
    have hidx : m * bs n + 1 + p < D.outs.length := by
      rw [ho0_eq]
      have h1 : (m + 1) * bs n ≤ L.length * bs n := Nat.mul_le_mul_right _ hm
      rw [Nat.succ_mul] at h1
      have hbs : bs n = 1 + n * n := rfl
      omega
    have heq : outBase D.gates.length + m * bs n + 1 + p =
        outBase D.gates.length + (m * bs n + 1 + p) := by omega
    rw [heq, hv_out _ hidx, hevalD]
    have hL_flat : (L.flatMap fun H => true :: adjBits H) =
        (List.range L.length).flatMap fun a => if h : a < L.length then true :: adjBits L[a] else [] := by
      have hL_eq : L = (List.finRange L.length).map fun a => L[a.1] :=
        List.ext_getElem (by simp) fun i hi1 hi2 => by simp
      conv_lhs => rw [hL_eq, List.flatMap_map, finRange_flatMap_eq_range]
    rw [hL_flat]
    have hblen : ∀ a < L.length, (if h : a < L.length then true :: adjBits L[a] else []).length = bs n := by
      intro a ha; simp [ha, bs, adjBits_length, Nat.add_comm]
    have hget := flatMap_range_getElem? L.length (bs n) _ hblen m (p + 1) hm (by unfold bs; omega)
    rw [show m * bs n + 1 + p = m * bs n + (p + 1) by omega, hget]
    simp [hm]
  have hv_bit : ∀ m (hm : m < L.length) (i : Fin n) (j : Fin n),
      (evalAux (adjBits G) (selectorCircuit D n).gates []).getD (bitGate D.gates.length n m i.1 j.1) false =
        decide (L[m].Adj i j) := by
    intro m hm i j
    have hp : i.1 * n + j.1 < n * n := by
      have h1 : (i.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.2
      rw [Nat.succ_mul] at h1; omega
    have heq : bitGate D.gates.length n m i.1 j.1 =
        outBase D.gates.length + m * bs n + 1 + (i.1 * n + j.1) := by unfold bitGate; omega
    rw [heq, hv_block_bit m hm _ hp, adjBits_getElem? L[m] i j]; rfl
  have hN_eq : N2 n = 2 ^ pow2CeilLog n := rfl
  have hN2_eq : N2 n * N2 n = 2 ^ (2 * pow2CeilLog n) := by rw [hN_eq, two_mul, Nat.pow_add]
  have hK_eq : K2 D.outs.length n = 2 ^ pow2CeilLog (numBlocks D.outs.length n) := rfl
  have hv_rowExact1 : ∀ m (hm : m < L.length) (i : Fin n),
      (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
        (rowExact1Gate D.gates.length D.outs.length n m i.1) false = true ↔
        ∃! j : Fin n, L[m].Adj i j := by
    intro m hm i
    have hmB : m < numBlocks D.outs.length n := by rwa [hnumB]
    have h1_leaf : ∀ j < 2 ^ pow2CeilLog n,
        (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
          (rowBase D.gates.length D.outs.length n m i.1 + j) false = true ↔
          ∃ hj : j < n, L[m].Adj i ⟨j, hj⟩ := by
      intro j hj
      have hg := selectorCircuit_gate_row D n m i.1 j hmB i.2 (by unfold rowStride rowHas1Len; rw [hN_eq]; omega)
      rw [rowGates_getElem?_leaf1 D.gates.length D.outs.length n m i.1 j hj] at hg
      split_ifs at hg with hjn
      · rw [evalAux_or (adjBits G) (selectorCircuit D n).gates _ _ _
            ((bitGate_lt_blocksBase D.gates.length D.outs.length n m i.1 j hmB i.2 hjn).trans_le
              (by unfold rowBase; omega))
            (by unfold cF rowBase blocksBase; omega) hg, hv_cF, Bool.or_false, hv_bit m hm i ⟨j, hjn⟩]
        simp [hjn]
      · rw [evalAux_const (adjBits G) (selectorCircuit D n).gates _ false hg]; simp [hjn]
    have h1_tree : ∀ r < 2 ^ pow2CeilLog n - 1,
        (selectorCircuit D n).gates[rowBase D.gates.length D.outs.length n m i.1 + 2 ^ pow2CeilLog n + r]? =
          some (.or (rowBase D.gates.length D.outs.length n m i.1 + 2 * r)
                    (rowBase D.gates.length D.outs.length n m i.1 + 2 * r + 1)) := by
      intro r hr
      have hidx : rowBase D.gates.length D.outs.length n m i.1 + 2 ^ pow2CeilLog n + r =
          rowBase D.gates.length D.outs.length n m i.1 + (N2 n + r) := by rw [hN_eq]; omega
      rw [hidx, selectorCircuit_gate_row D n m i.1 (N2 n + r) hmB i.2
        (by unfold rowStride rowHas1Len; rw [hN_eq]; omega)]
      exact rowGates_getElem?_tree1 D.gates.length D.outs.length n m i.1 r hr
    have hv_r1 : (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
        (rowHas1Root D.gates.length D.outs.length n m i.1) false = true ↔ ∃ j : Fin n, L[m].Adj i j := by
      change (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
        (rowBase D.gates.length D.outs.length n m i.1 + (2 * 2 ^ pow2CeilLog n - 2)) false = true ↔ _
      rw [flatTree_or_eval (adjBits G) (selectorCircuit D n).gates (pow2CeilLog n)
        (rowBase D.gates.length D.outs.length n m i.1) h1_tree]
      constructor
      · rintro ⟨j, hj, htrue⟩; obtain ⟨hjn, hadj⟩ := (h1_leaf j hj).mp htrue; exact ⟨⟨j, hjn⟩, hadj⟩
      · rintro ⟨j, hadj⟩; exact ⟨j.1, j.2.trans_le hN_ge, (h1_leaf j.1 (j.2.trans_le hN_ge)).mpr ⟨j.2, hadj⟩⟩
    have h2_leaf : ∀ q < 2 ^ (2 * pow2CeilLog n),
        (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
          (rowHas2Base D.gates.length D.outs.length n m i.1 + q) false = true ↔
          ∃ (h1 : q / N2 n < n) (h2 : q % N2 n < n), q / N2 n ≠ q % N2 n ∧
            L[m].Adj i ⟨q / N2 n, h1⟩ ∧ L[m].Adj i ⟨q % N2 n, h2⟩ := by
      intro q hq
      have hq' : q < N2 n * N2 n := by rwa [hN2_eq]
      have hidx : rowHas2Base D.gates.length D.outs.length n m i.1 + q =
          rowBase D.gates.length D.outs.length n m i.1 + (rowHas1Len n + q) := by
        unfold rowHas2Base; omega
      have hg := selectorCircuit_gate_row D n m i.1 (rowHas1Len n + q) hmB i.2
        (by unfold rowStride rowHas2Len; omega)
      rw [rowGates_getElem?_leaf2 D.gates.length D.outs.length n m i.1 q hq', ← hidx] at hg
      split_ifs at hg with hc
      · rw [evalAux_and (adjBits G) (selectorCircuit D n).gates _ _ _
            ((bitGate_lt_blocksBase D.gates.length D.outs.length n m i.1 _ hmB i.2 hc.1).trans_le
              (by unfold rowHas2Base rowBase; omega))
            ((bitGate_lt_blocksBase D.gates.length D.outs.length n m i.1 _ hmB i.2 hc.2.1).trans_le
              (by unfold rowHas2Base rowBase; omega)) hg,
            hv_bit m hm i ⟨q / N2 n, hc.1⟩, hv_bit m hm i ⟨q % N2 n, hc.2.1⟩, Bool.and_eq_true]
        simp [hc.1, hc.2.1, hc.2.2]
      · rw [evalAux_const (adjBits G) (selectorCircuit D n).gates _ false hg]
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨h1, h2, hne, _, _⟩; exact hc ⟨h1, h2, hne⟩
    have h2_tree : ∀ r < 2 ^ (2 * pow2CeilLog n) - 1,
        (selectorCircuit D n).gates[rowHas2Base D.gates.length D.outs.length n m i.1 +
          2 ^ (2 * pow2CeilLog n) + r]? =
          some (.or (rowHas2Base D.gates.length D.outs.length n m i.1 + 2 * r)
                    (rowHas2Base D.gates.length D.outs.length n m i.1 + 2 * r + 1)) := by
      intro r hr
      have hr' : r < N2 n * N2 n - 1 := by rwa [hN2_eq]
      have hidx : rowHas2Base D.gates.length D.outs.length n m i.1 + 2 ^ (2 * pow2CeilLog n) + r =
          rowBase D.gates.length D.outs.length n m i.1 + (rowHas1Len n + N2 n * N2 n + r) := by
        unfold rowHas2Base; rw [hN2_eq]; omega
      rw [hidx, selectorCircuit_gate_row D n m i.1 _ hmB i.2 (by unfold rowStride rowHas2Len; omega)]
      exact rowGates_getElem?_tree2 D.gates.length D.outs.length n m i.1 r hr'
    have hv_r2 : (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
        (rowHas2Root D.gates.length D.outs.length n m i.1) false = true ↔
        ∃ j1 j2 : Fin n, j1 ≠ j2 ∧ L[m].Adj i j1 ∧ L[m].Adj i j2 := by
      have heq : rowHas2Root D.gates.length D.outs.length n m i.1 =
          rowHas2Base D.gates.length D.outs.length n m i.1 + (2 * 2 ^ (2 * pow2CeilLog n) - 2) := by
        unfold rowHas2Root; rw [hN2_eq]
      rw [heq, flatTree_or_eval (adjBits G) (selectorCircuit D n).gates (2 * pow2CeilLog n)
        (rowHas2Base D.gates.length D.outs.length n m i.1) h2_tree]
      constructor
      · rintro ⟨q, hq, htrue⟩
        obtain ⟨h1, h2, hne, ha1, ha2⟩ := (h2_leaf q hq).mp htrue
        exact ⟨⟨q / N2 n, h1⟩, ⟨q % N2 n, h2⟩, fun h => hne (congrArg Fin.val h), ha1, ha2⟩
      · rintro ⟨j1, j2, hne, ha1, ha2⟩
        let q := j1.1 * N2 n + j2.1
        have hj1 : j1.1 < N2 n := j1.2.trans_le hN_ge
        have hj2 : j2.1 < N2 n := j2.2.trans_le hN_ge
        have hq : q < 2 ^ (2 * pow2CeilLog n) := by
          rw [← hN2_eq]
          have h1 : (j1.1 + 1) * N2 n ≤ N2 n * N2 n := Nat.mul_le_mul_right _ hj1
          rw [Nat.succ_mul] at h1; omega
        have hdiv : q / N2 n = j1.1 := by
          have : q = j2.1 + N2 n * j1.1 := by dsimp [q]; rw [Nat.mul_comm, Nat.add_comm]
          rw [this, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt hj2, zero_add]
        have hmod : q % N2 n = j2.1 := by
          have : q = j2.1 + N2 n * j1.1 := by dsimp [q]; rw [Nat.mul_comm, Nat.add_comm]
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj2]
        refine ⟨q, hq, (h2_leaf q hq).mpr ?_⟩
        refine ⟨by rw [hdiv]; exact j1.2, by rw [hmod]; exact j2.2,
          by rw [hdiv, hmod]; exact fun h => hne (Fin.ext h), ?_, ?_⟩
        · convert ha1 using 1; exact Fin.ext hdiv
        · convert ha2 using 1; exact Fin.ext hmod
    have hg_not : (selectorCircuit D n).gates[rowNotHas2Gate D.gates.length D.outs.length n m i.1]? =
        some (.not (rowHas2Root D.gates.length D.outs.length n m i.1)) := by
      have hidx : rowNotHas2Gate D.gates.length D.outs.length n m i.1 =
          rowBase D.gates.length D.outs.length n m i.1 + (rowHas1Len n + rowHas2Len n) := by
        unfold rowNotHas2Gate rowHas2Base; omega
      rw [hidx, selectorCircuit_gate_row D n m i.1 _ hmB i.2 (by unfold rowStride; omega)]
      exact rowGates_getElem?_not D.gates.length D.outs.length n m i.1
    have hg_ex1 : (selectorCircuit D n).gates[rowExact1Gate D.gates.length D.outs.length n m i.1]? =
        some (.and (rowHas1Root D.gates.length D.outs.length n m i.1)
                   (rowNotHas2Gate D.gates.length D.outs.length n m i.1)) := by
      have hidx : rowExact1Gate D.gates.length D.outs.length n m i.1 =
          rowBase D.gates.length D.outs.length n m i.1 + (rowHas1Len n + rowHas2Len n + 1) := by
        unfold rowExact1Gate rowHas2Base; omega
      rw [hidx, selectorCircuit_gate_row D n m i.1 _ hmB i.2 (by unfold rowStride; omega)]
      exact rowGates_getElem?_exact1 D.gates.length D.outs.length n m i.1
    have hN2_pos : 1 ≤ N2 n * N2 n := Nat.mul_pos hN_pos hN_pos
    have hv_not := evalAux_not (adjBits G) (selectorCircuit D n).gates _ _
      (by unfold rowHas2Root rowNotHas2Gate rowHas2Len; omega) hg_not
    have hv_ex1 := evalAux_and (adjBits G) (selectorCircuit D n).gates _ _ _
      (by unfold rowHas1Root rowExact1Gate rowHas2Base rowHas1Len; omega)
      (by unfold rowNotHas2Gate rowExact1Gate; omega) hg_ex1
    rw [hv_ex1, hv_not, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hv_r1, hv_r2]
    constructor
    · rintro ⟨⟨j, hj⟩, hno2⟩
      refine ⟨j, hj, fun j' hj' => ?_⟩
      by_contra hne; exact hno2 ⟨j', j, hne, hj', hj⟩
    · rintro ⟨j, hj, huniq⟩
      refine ⟨⟨j, hj⟩, ?_⟩
      rintro ⟨j1, j2, hne, h1, h2⟩
      exact hne ((huniq j1 h1).trans (huniq j2 h2).symm)
  have hv_blk : ∀ m (hm : m < L.length),
      (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
        (blockValidGate D.gates.length D.outs.length n m) false = true ↔
        ∀ i : Fin n, ∃! j : Fin n, L[m].Adj i j := by
    intro m hm
    have hmB : m < numBlocks D.outs.length n := by rwa [hnumB]
    have hleaf : ∀ i < 2 ^ pow2CeilLog n,
        (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
          (blockAndBase D.gates.length D.outs.length n m + i) false = true ↔
          ∀ hi : i < n, ∃! j : Fin n, L[m].Adj ⟨i, hi⟩ j := by
      intro i hi
      have hg := selectorCircuit_gate_blockAnd_leaf D n m i hmB hi
      split_ifs at hg with hin
      · rw [evalAux_or (adjBits G) (selectorCircuit D n).gates _ _ _
            ((rowExact1Gate_lt_blockAndBase D.gates.length D.outs.length n m i hin).trans_le (by omega))
            (by unfold cF blockAndBase blocksBase; omega) hg, hv_cF, Bool.or_false,
            hv_rowExact1 m hm ⟨i, hin⟩]
        exact ⟨fun h _ => h, fun h => h hin⟩
      · rw [evalAux_const (adjBits G) (selectorCircuit D n).gates _ true hg]; simp [hin]
    have htree : ∀ r < 2 ^ pow2CeilLog n - 1,
        (selectorCircuit D n).gates[blockAndBase D.gates.length D.outs.length n m + 2 ^ pow2CeilLog n + r]? =
          some (.and (blockAndBase D.gates.length D.outs.length n m + 2 * r)
                     (blockAndBase D.gates.length D.outs.length n m + 2 * r + 1)) :=
      fun r hr => selectorCircuit_gate_blockAnd_tree D n m r hmB hr
    change (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
      (blockAndBase D.gates.length D.outs.length n m + (2 * 2 ^ pow2CeilLog n - 2)) false = true ↔ _
    rw [flatTree_and_eval (adjBits G) (selectorCircuit D n).gates (pow2CeilLog n)
      (blockAndBase D.gates.length D.outs.length n m) htree]
    constructor
    · intro hall i; exact (hleaf i.1 (i.2.trans_le hN_ge)).mp (hall i.1 (i.2.trans_le hN_ge)) i.2
    · intro hall i hi; exact (hleaf i hi).mpr (fun hin => hall ⟨i, hin⟩)
  have hv_notBlk : ∀ m (hm : m < L.length),
      (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
        (notValidBase D.gates.length D.outs.length n + m) false =
        !(evalAux (adjBits G) (selectorCircuit D n).gates []).getD
          (blockValidGate D.gates.length D.outs.length n m) false := by
    intro m hm
    have hmB : m < numBlocks D.outs.length n := by rwa [hnumB]
    exact evalAux_not (adjBits G) (selectorCircuit D n).gates _ _
      ((blockValidGate_lt_notValidBase D.gates.length D.outs.length n m hmB).trans_le (by omega))
      (selectorCircuit_gate_notValid D n m hmB)
  have hv_any : (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
      (anyGate D.gates.length D.outs.length n) false = true ↔
      ∃ m, ∃ hm : m < L.length, ∀ i : Fin n, ∃! j : Fin n, L[m].Adj i j := by
    have hleaf : ∀ m < 2 ^ pow2CeilLog (numBlocks D.outs.length n),
        (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
          (anyBase D.gates.length D.outs.length n + m) false = true ↔
          ∃ hm : m < L.length, ∀ i : Fin n, ∃! j : Fin n, L[m].Adj i j := by
      intro m hm
      have hg := selectorCircuit_gate_any D n m (by rw [hK_eq]; omega)
      rw [anyGates_getElem?_leaf D.gates.length D.outs.length n m hm] at hg
      split_ifs at hg with hmk
      · have hmL : m < L.length := by rwa [← hnumB]
        rw [evalAux_or (adjBits G) (selectorCircuit D n).gates _ _ _
            ((blockValidGate_lt_notValidBase D.gates.length D.outs.length n m hmk).trans_le
              (by unfold anyBase; omega))
            (by unfold cF anyBase notValidBase blocksBase; omega) hg, hv_cF, Bool.or_false, hv_blk m hmL]
        exact ⟨fun h => ⟨hmL, h⟩, fun ⟨_, h⟩ => h⟩
      · have hmL : ¬ m < L.length := by rwa [← hnumB]
        rw [evalAux_const (adjBits G) (selectorCircuit D n).gates _ false hg]; simp [hmL]
    have htree : ∀ r < 2 ^ pow2CeilLog (numBlocks D.outs.length n) - 1,
        (selectorCircuit D n).gates[anyBase D.gates.length D.outs.length n +
          2 ^ pow2CeilLog (numBlocks D.outs.length n) + r]? =
          some (.or (anyBase D.gates.length D.outs.length n + 2 * r)
                    (anyBase D.gates.length D.outs.length n + 2 * r + 1)) := by
      intro r hr
      have hidx : anyBase D.gates.length D.outs.length n + 2 ^ pow2CeilLog (numBlocks D.outs.length n) + r =
          anyBase D.gates.length D.outs.length n + (K2 D.outs.length n + r) := by rw [hK_eq]; omega
      rw [hidx, selectorCircuit_gate_any D n (K2 D.outs.length n + r) (by rw [hK_eq]; omega)]
      exact anyGates_getElem?_tree D.gates.length D.outs.length n r hr
    change (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
      (anyBase D.gates.length D.outs.length n + (2 * 2 ^ pow2CeilLog (numBlocks D.outs.length n) - 2)) false = true ↔ _
    rw [flatTree_or_eval (adjBits G) (selectorCircuit D n).gates (pow2CeilLog (numBlocks D.outs.length n))
      (anyBase D.gates.length D.outs.length n) htree]
    constructor
    · rintro ⟨m, hm, htrue⟩; obtain ⟨hmL, h⟩ := (hleaf m hm).mp htrue; exact ⟨m, hmL, h⟩
    · rintro ⟨m, hmL, h⟩; exact ⟨m, hmL.trans_le hK_ge, (hleaf m (hmL.trans_le hK_ge)).mpr ⟨hmL, h⟩⟩
  have hv_first : ∀ m (hm : m < L.length),
      (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
        (firstValidGate D.gates.length D.outs.length n m) false = true ↔
        (∀ i : Fin n, ∃! j : Fin n, L[m].Adj i j) ∧
        ∀ m' (hm' : m' < m), ¬ (∀ i : Fin n, ∃! j : Fin n, (L[m']'(hm'.trans hm)).Adj i j) := by
    intro m hm
    have hmB : m < numBlocks D.outs.length n := by rwa [hnumB]
    have hleaf : ∀ m' < 2 ^ pow2CeilLog (numBlocks D.outs.length n),
        (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
          (firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n + m') false = true ↔
          ∀ hm' : m' < m, ¬ (∀ i : Fin n, ∃! j : Fin n, (L[m']'(hm'.trans hm)).Adj i j) := by
      intro m' hm'
      have hg := selectorCircuit_gate_first D n m m' hmB (by unfold firstStride; rw [hK_eq]; omega)
      rw [firstBlockGates_getElem?_leaf D.gates.length D.outs.length n m m' hm'] at hg
      split_ifs at hg with hltm
      · rw [evalAux_or (adjBits G) (selectorCircuit D n).gates _ _ _
            (by unfold firstBase anyBase; omega)
            (by unfold cF firstBase anyBase notValidBase blocksBase; omega) hg, hv_cF, Bool.or_false,
            hv_notBlk m' (hltm.trans hm), Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            hv_blk m' (hltm.trans hm)]
        exact ⟨fun h _ => h, fun h => h hltm⟩
      · rw [evalAux_const (adjBits G) (selectorCircuit D n).gates _ true hg]; simp [hltm]
    have htree : ∀ r < 2 ^ pow2CeilLog (numBlocks D.outs.length n) - 1,
        (selectorCircuit D n).gates[firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n +
          2 ^ pow2CeilLog (numBlocks D.outs.length n) + r]? =
          some (.and (firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n + 2 * r)
                     (firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n + 2 * r + 1)) := by
      intro r hr
      have hidx : firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n +
          2 ^ pow2CeilLog (numBlocks D.outs.length n) + r =
          firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n +
            (K2 D.outs.length n + r) := by rw [hK_eq]; omega
      rw [hidx, selectorCircuit_gate_first D n m (K2 D.outs.length n + r) hmB (by unfold firstStride; rw [hK_eq]; omega)]
      exact firstBlockGates_getElem?_tree D.gates.length D.outs.length n m r hr
    have hv_noE : (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
        (firstNoEarlierRoot D.gates.length D.outs.length n m) false = true ↔
        ∀ m' (hm' : m' < m), ¬ (∀ i : Fin n, ∃! j : Fin n, (L[m']'(hm'.trans hm)).Adj i j) := by
      change (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
        (firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n +
          (2 * 2 ^ pow2CeilLog (numBlocks D.outs.length n) - 2)) false = true ↔ _
      rw [flatTree_and_eval (adjBits G) (selectorCircuit D n).gates (pow2CeilLog (numBlocks D.outs.length n))
        (firstBase D.gates.length D.outs.length n + m * firstStride D.outs.length n) htree]
      constructor
      · intro hall m' hm'
        have hm'K : m' < 2 ^ pow2CeilLog (numBlocks D.outs.length n) := (hm'.trans hm).trans_le hK_ge
        exact (hleaf m' hm'K).mp (hall m' hm'K) hm'
      · intro hall m' hm'K
        exact (hleaf m' hm'K).mpr (fun hm' => hall m' hm')
    have hg_fv : (selectorCircuit D n).gates[firstValidGate D.gates.length D.outs.length n m]? =
        some (.and (blockValidGate D.gates.length D.outs.length n m)
                   (firstNoEarlierRoot D.gates.length D.outs.length n m)) := by
      have hg := selectorCircuit_gate_first D n m (2 * K2 D.outs.length n - 1) hmB (by unfold firstStride; omega)
      rw [firstBlockGates_getElem?_and D.gates.length D.outs.length n m] at hg; exact hg
    have hv_and := evalAux_and (adjBits G) (selectorCircuit D n).gates _ _ _
      ((blockValidGate_lt_notValidBase D.gates.length D.outs.length n m hmB).trans_le
        (by unfold firstValidGate firstBase anyBase; omega))
      (by unfold firstNoEarlierRoot firstValidGate; omega) hg_fv
    rw [hv_and, Bool.and_eq_true, hv_blk m hm, hv_noE]
  by_cases hex : ∃ m, ∃ hm : m < L.length, ∀ i : Fin n, ∃! j : Fin n, L[m].Adj i j
  · left
    let m₀ := Nat.find hex
    obtain ⟨hm₀L, hm₀_pm⟩ := Nat.find_spec hex
    have hm₀_min : ∀ m' < m₀, ∀ hm' : m' < L.length, ¬ (∀ i : Fin n, ∃! j : Fin n, L[m'].Adj i j) :=
      fun m' hm' hm'L hpm' => Nat.find_min hex hm' ⟨hm'L, hpm'⟩
    have hfv_iff : ∀ m (hm : m < L.length),
        (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
          (firstValidGate D.gates.length D.outs.length n m) false = true ↔ m = m₀ := by
      intro m hm
      rw [hv_first m hm]
      constructor
      · rintro ⟨hpm, hno⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hm₀_min m hlt hm hpm
        · exact hno m₀ hgt hm₀_pm
      · rintro rfl
        exact ⟨hm₀_pm, fun m' hm' => hm₀_min m' hm' (hm'.trans hm₀L)⟩
    refine ⟨L[m₀], List.getElem_mem hm₀L, hm₀_pm, ?_⟩
    unfold evalCircuit
    simp only [selectorCircuit, List.map_cons, List.map_map, Function.comp_def]
    congr 1
    · exact hv_any.mpr hex
    · refine List.ext_getElem (by simp [adjBits_length]) fun p hp1 hp2 => ?_
      simp only [List.length_map, List.length_range] at hp1
      simp only [List.getElem_map, List.getElem_range]
      have hleaf : ∀ m < 2 ^ pow2CeilLog (numBlocks D.outs.length n),
          (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
            (muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n + m) false = true ↔
            m = m₀ ∧ (adjBits L[m₀])[p]?.getD false = true := by
        intro m hm
        have hg := selectorCircuit_gate_mux D n p m hp1 (by unfold muxStride; rw [hK_eq]; omega)
        rw [muxBitGates_getElem?_leaf D.gates.length D.outs.length n p m hm] at hg
        split_ifs at hg with hmk
        · have hmL : m < L.length := by rwa [← hnumB]
          rw [evalAux_and (adjBits G) (selectorCircuit D n).gates _ _ _
              ((firstValidGate_lt_muxBase D.gates.length D.outs.length n m hmk).trans_le (by omega))
              ((muxBit_lt_blocksBase D.gates.length D.outs.length n m p hmk hp1).trans_le
                (by unfold muxBase firstBase anyBase notValidBase; omega)) hg,
              Bool.and_eq_true, hfv_iff m hmL, hv_block_bit m hmL p hp1]
          exact ⟨fun ⟨heq, hb⟩ => ⟨heq, by subst heq; exact hb⟩,
                 fun ⟨heq, hb⟩ => ⟨heq, by subst heq; exact hb⟩⟩
        · have hmL : ¬ m < L.length := by rwa [← hnumB]
          rw [evalAux_const (adjBits G) (selectorCircuit D n).gates _ false hg]
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨rfl, _⟩; exact hmL hm₀L
      have htree : ∀ r < 2 ^ pow2CeilLog (numBlocks D.outs.length n) - 1,
          (selectorCircuit D n).gates[muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n +
            2 ^ pow2CeilLog (numBlocks D.outs.length n) + r]? =
            some (.or (muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n + 2 * r)
                      (muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n + 2 * r + 1)) := by
        intro r hr
        have hidx : muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n +
            2 ^ pow2CeilLog (numBlocks D.outs.length n) + r =
            muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n +
              (K2 D.outs.length n + r) := by rw [hK_eq]; omega
        rw [hidx, selectorCircuit_gate_mux D n p (K2 D.outs.length n + r) hp1 (by unfold muxStride; rw [hK_eq]; omega)]
        exact muxBitGates_getElem?_tree D.gates.length D.outs.length n p r hr
      have hv_mux : (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
          (muxOutGate D.gates.length D.outs.length n p) false = true ↔ (adjBits L[m₀])[p] = true := by
        change (evalAux (adjBits G) (selectorCircuit D n).gates []).getD
          (muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n +
            (2 * 2 ^ pow2CeilLog (numBlocks D.outs.length n) - 2)) false = true ↔ _
        rw [flatTree_or_eval (adjBits G) (selectorCircuit D n).gates (pow2CeilLog (numBlocks D.outs.length n))
          (muxBase D.gates.length D.outs.length n + p * muxStride D.outs.length n) htree]
        have hgetD : (adjBits L[m₀])[p]?.getD false = (adjBits L[m₀])[p] := by simp [hp2]
        constructor
        · rintro ⟨m, hm, htrue⟩; obtain ⟨rfl, hb⟩ := (hleaf m hm).mp htrue; rwa [hgetD] at hb
        · intro hb
          have hm₀K : m₀ < 2 ^ pow2CeilLog (numBlocks D.outs.length n) := hm₀L.trans_le hK_ge
          refine ⟨m₀, hm₀K, (hleaf m₀ hm₀K).mpr ⟨rfl, ?_⟩⟩; rwa [hgetD]
      exact Bool.eq_iff_iff.mpr hv_mux
  · right
    refine ⟨?_, ?_⟩
    · unfold evalCircuit
      simp only [selectorCircuit, List.map_cons, List.head?_cons, Option.some.injEq]
      rw [Bool.eq_false_iff]
      intro ht; exact hex (hv_any.mp ht)
    · rintro ⟨H, hH, hpm⟩
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hH
      exact hex ⟨m, hm, hpm⟩

private lemma totalGates_le_poly (g0 o0 n B e : ℕ)
    (hg0 : g0 ≤ (B + 1) * (n + 2) ^ e) (ho0 : o0 ≤ (B + 1) * (n + 2) ^ e) :
    totalGates g0 o0 n ≤ 100 * (B + 1) ^ 2 * (n + 2) ^ (2 * e + 3) := by
  have hN : N2 n ≤ 2 * (n + 2) := by have := pow2Ceil_le n; unfold N2; omega
  have hKnum : numBlocks o0 n ≤ o0 := Nat.div_le_self o0 (bs n)
  have hK2 : K2 o0 n ≤ 3 * ((B + 1) * (n + 2) ^ e) := by
    have h1 : K2 o0 n ≤ 2 * numBlocks o0 n + 1 := pow2Ceil_le _
    have hpow : 1 ≤ (B + 1) * (n + 2) ^ e := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  have hrowS : rowStride n ≤ 12 * (n + 2) ^ 2 := by
    unfold rowStride rowHas1Len rowHas2Len
    have hN2 : N2 n * N2 n ≤ 4 * (n + 2) ^ 2 := by nlinarith
    have h1 : 2 * N2 n - 1 ≤ 2 * N2 n := Nat.sub_le _ _
    have h2 : 2 * (N2 n * N2 n) - 1 ≤ 2 * (N2 n * N2 n) := Nat.sub_le _ _
    have h3 : 2 * N2 n ≤ 4 * (n + 2) ^ 2 := by nlinarith
    have h4 : 2 ≤ 4 * (n + 2) ^ 2 := by nlinarith
    omega
  have hblkS : blockStride n ≤ 16 * (n + 2) ^ 3 := by
    unfold blockStride
    have h1 : n * rowStride n ≤ (n + 2) * (12 * (n + 2) ^ 2) := Nat.mul_le_mul (by omega) hrowS
    have h2 : 12 * (n + 2) ^ 3 = (n + 2) * (12 * (n + 2) ^ 2) := by ring
    have h3 : 2 * N2 n - 1 ≤ 2 * N2 n := Nat.sub_le _ _
    have h4 : 2 * N2 n ≤ 4 * (n + 2) ^ 3 := by nlinarith
    omega
  have hK_blk : numBlocks o0 n * blockStride n ≤ 16 * (B + 1) * (n + 2) ^ (e + 3) := by
    calc numBlocks o0 n * blockStride n
        ≤ ((B + 1) * (n + 2) ^ e) * (16 * (n + 2) ^ 3) := Nat.mul_le_mul (hKnum.trans ho0) hblkS
      _ = 16 * (B + 1) * (n + 2) ^ (e + 3) := by rw [pow_add]; ring
  have hK_fst : numBlocks o0 n * firstStride o0 n ≤ 6 * (B + 1) ^ 2 * (n + 2) ^ (2 * e) := by
    unfold firstStride
    calc numBlocks o0 n * (2 * K2 o0 n)
        ≤ ((B + 1) * (n + 2) ^ e) * (2 * (3 * ((B + 1) * (n + 2) ^ e))) :=
          Nat.mul_le_mul (hKnum.trans ho0) (Nat.mul_le_mul_left 2 hK2)
      _ = 6 * (B + 1) ^ 2 * ((n + 2) ^ e * (n + 2) ^ e) := by ring
      _ = 6 * (B + 1) ^ 2 * (n + 2) ^ (2 * e) := by rw [← pow_add, ← two_mul]
  have hnn_mux : (n * n) * muxStride o0 n ≤ 6 * (B + 1) * (n + 2) ^ (e + 2) := by
    unfold muxStride
    have hnn : n * n ≤ (n + 2) ^ 2 := by nlinarith
    calc (n * n) * (2 * K2 o0 n - 1)
        ≤ (n + 2) ^ 2 * (2 * (3 * ((B + 1) * (n + 2) ^ e))) := Nat.mul_le_mul hnn (by omega)
      _ = 6 * (B + 1) * (n + 2) ^ (e + 2) := by rw [pow_add]; ring
  set P := (B + 1) ^ 2 * (n + 2) ^ (2 * e + 3)
  have hpow_mono1 : (n + 2) ^ e ≤ (n + 2) ^ (2 * e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_mono2 : (n + 2) ^ (e + 3) ≤ (n + 2) ^ (2 * e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_mono3 : (n + 2) ^ (2 * e) ≤ (n + 2) ^ (2 * e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_mono4 : (n + 2) ^ (e + 2) ≤ (n + 2) ^ (2 * e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB1 : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
  have h1_le : 1 ≤ P := Nat.mul_pos (by positivity) (Nat.pow_pos (by omega))
  have hA : (B + 1) * (n + 2) ^ e ≤ P := Nat.mul_le_mul hB1 hpow_mono1
  have hB' : (B + 1) * (n + 2) ^ (e + 3) ≤ P := Nat.mul_le_mul hB1 hpow_mono2
  have hC : (B + 1) ^ 2 * (n + 2) ^ (2 * e) ≤ P := Nat.mul_le_mul_left _ hpow_mono3
  have hD' : (B + 1) * (n + 2) ^ (e + 2) ≤ P := Nat.mul_le_mul hB1 hpow_mono4
  have hK2_le : K2 o0 n ≤ 3 * P := by omega
  have hK_blk' : numBlocks o0 n * blockStride n ≤ 16 * P := by
    have : 16 * (B + 1) * (n + 2) ^ (e + 3) = 16 * ((B + 1) * (n + 2) ^ (e + 3)) := by ring
    omega
  have hK_fst' : numBlocks o0 n * firstStride o0 n ≤ 6 * P := by
    have : 6 * (B + 1) ^ 2 * (n + 2) ^ (2 * e) = 6 * ((B + 1) ^ 2 * (n + 2) ^ (2 * e)) := by ring
    omega
  have hnn_mux' : (n * n) * muxStride o0 n ≤ 6 * P := by
    have : 6 * (B + 1) * (n + 2) ^ (e + 2) = 6 * ((B + 1) * (n + 2) ^ (e + 2)) := by ring
    omega
  have h100 : 100 * (B + 1) ^ 2 * (n + 2) ^ (2 * e + 3) = 100 * P := by ring
  rw [h100]
  unfold totalGates muxBase firstBase anyBase notValidBase blocksBase
  omega


/-! ## Section B: Proofs for Parts 2 and 3 -/

/-! ### Part 2 Proofs: Input-Position Bound for Halting Logspace Machines -/

private lemma run_add (M : Machine) (x : List Bool) (a b : ℕ) :
    run M x (a + b) = Nat.iterate (step M x) b (run M x a) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, run, ih, Function.iterate_succ_apply']

private lemma run_halted_eq_of_le (M : Machine) (x : List Bool) {k m : ℕ} {b : Bool}
    (hk : (run M x k).halted = some b) (hkm : k ≤ m) :
    run M x m = run M x k := by
  induction hkm with
  | refl => rfl
  | @step m' _ ih =>
    rw [run, ih]
    simp [OMA.S_e_pm_nc.step, hk]

private lemma run_visited_mono (M : Machine) (x : List Bool) {k m : ℕ} (h : k ≤ m) :
    (run M x k).visited ⊆ (run M x m).visited := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step m' _ ih =>
    refine ih.trans ?_
    rw [run]; unfold OMA.S_e_pm_nc.step
    cases (run M x m').halted
    · exact Finset.subset_union_left
    · exact Finset.Subset.rfl

private lemma run_workPos_mem_visited (M : Machine) (x : List Bool) (k : ℕ) (i : Fin M.workTapes) :
    (i, (run M x k).workPos i) ∈ (run M x k).visited := by
  induction k with
  | zero =>
    simp [run, initialConfig]
  | succ k ih =>
    rw [run]; unfold OMA.S_e_pm_nc.step
    cases h : (run M x k).halted
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact ih

private lemma run_workTape_blank_of_not_mem (M : Machine) (x : List Bool) (k : ℕ)
    (i : Fin M.workTapes) (p : ℕ) (h : (i, p) ∉ (run M x k).visited) :
    (run M x k).workTape i p = M.blankSymbol := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev : (i, p) ∉ (run M x k).visited := fun hm =>
      h (run_visited_mono M x (Nat.le_succ k) hm)
    rw [run]; unfold OMA.S_e_pm_nc.step
    cases hh : (run M x k).halted
    · dsimp only
      have hne : p ≠ (run M x k).workPos i := fun heq =>
        hprev (heq ▸ run_workPos_mem_visited M x k i)
      simp only [hne, ↓reduceIte]
      exact ih hprev
    · exact ih hprev

private lemma run_inputPos_step_le (M : Machine) (x : List Bool) (k : ℕ) :
    (run M x (k + 1)).inputPos ≤ (run M x k).inputPos + 1 := by
  rw [run]; unfold OMA.S_e_pm_nc.step
  cases (run M x k).halted
  · dsimp only
    cases (M.transition (run M x k).state x[(run M x k).inputPos]?
      (fun i => (run M x k).workTape i ((run M x k).workPos i))).inputMove <;>
      (simp [Move.apply]; try omega)
  · dsimp only; omega

private lemma run_inputPos_diff_le (M : Machine) (x : List Bool) {a b : ℕ} (h : a ≤ b) :
    (run M x b).inputPos ≤ (run M x a).inputPos + (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := run_inputPos_step_le M x (a + d)
    rw [← Nat.add_assoc]; omega

private lemma step_same_work_of_ge (N : Machine) (n : ℕ) (c1 c2 : Config N)
    (hh1 : c1.halted = none) (hh2 : c2.halted = none)
    (hst : c1.state = c2.state) (hp : c1.workPos = c2.workPos) (ht : c1.workTape = c2.workTape)
    (hi1 : max n 1 ≤ c1.inputPos) (hi2 : max n 1 ≤ c2.inputPos) :
    (step N (List.replicate n true) c1).halted = (step N (List.replicate n true) c2).halted ∧
    (step N (List.replicate n true) c1).state = (step N (List.replicate n true) c2).state ∧
    (step N (List.replicate n true) c1).workPos = (step N (List.replicate n true) c2).workPos ∧
    (step N (List.replicate n true) c1).workTape = (step N (List.replicate n true) c2).workTape ∧
    (step N (List.replicate n true) c1).inputPos + c2.inputPos =
      (step N (List.replicate n true) c2).inputPos + c1.inputPos := by
  have hx1 : (List.replicate n true)[c1.inputPos]? = none := List.getElem?_eq_none (by simp; omega)
  have hx2 : (List.replicate n true)[c2.inputPos]? = none := List.getElem?_eq_none (by simp; omega)
  unfold OMA.S_e_pm_nc.step
  rw [hh1, hh2, hx1, hx2, hst, hp, ht]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have h1 : 1 ≤ max n 1 := le_max_right n 1
  dsimp only
  generalize (N.transition c2.state none (fun i => c2.workTape i (c2.workPos i))).inputMove = mv
  cases mv <;> simp [Move.apply] <;> omega

private lemma inputPos_le_bound (N : Machine) (n t0 : ℕ)
    (hhalt : (run N (List.replicate n true) t0).halted = some true) :
    ∃ t_min ≤ t0,
      run N (List.replicate n true) t0 = run N (List.replicate n true) t_min ∧
      (run N (List.replicate n true) t_min).halted = some true ∧
      (∀ k < t_min, (run N (List.replicate n true) k).halted = none) ∧
      ∀ k ≤ t_min,
        (run N (List.replicate n true) k).inputPos ≤
          max n 1 + N.stateCount * (run N (List.replicate n true) t_min).visited.card ^ N.workTapes *
            N.symbolCount ^ (run N (List.replicate n true) t_min).visited.card := by
  classical
  let x := List.replicate n true
  have hex : ∃ t, (run N x t).halted = some true := ⟨t0, hhalt⟩
  obtain ⟨t_min, ht_le, ht_halt, ht_min⟩ :
      ∃ t_min ≤ t0, (run N x t_min).halted = some true ∧ ∀ k < t_min, (run N x k).halted ≠ some true :=
    ⟨Nat.find hex, Nat.find_min' hex hhalt, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have ht_eq : run N x t0 = run N x t_min := run_halted_eq_of_le N x ht_halt ht_le
  have ht_none : ∀ k < t_min, (run N x k).halted = none := by
    intro k hk
    cases hh : (run N x k).halted with
    | none => rfl
    | some b =>
      have heq := run_halted_eq_of_le N x hh (le_of_lt hk)
      rw [heq, hh] at ht_halt
      cases Option.some.inj ht_halt
      exact False.elim (ht_min k hk hh)
  refine ⟨t_min, ht_le, ht_eq, ht_halt, ht_none, ?_⟩
  set V := (run N x t_min).visited
  obtain ⟨W, hW_def, hW_eq⟩ : ∃ W, W = Fintype.card (WorkSnap N V) ∧
      W = N.stateCount * V.card ^ N.workTapes * N.symbolCount ^ V.card :=
    ⟨Fintype.card (WorkSnap N V), rfl, by simp [WorkSnap, Fintype.card_prod, mul_assoc]⟩
  rw [← hW_eq]
  by_contra hnot
  push Not at hnot
  obtain ⟨k0, hk0_le, hk0_gt⟩ := hnot
  obtain ⟨P, hP_ge, hP_ex⟩ : ∃ P, (∀ k ≤ t_min, (run N x k).inputPos ≤ P) ∧ ∃ k ≤ t_min, (run N x k).inputPos = P := by
    let S := (Finset.range (t_min + 1)).image fun k => (run N x k).inputPos
    have hS_ne : S.Nonempty := ⟨(run N x 0).inputPos, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    obtain ⟨kP_w, hkP_w, hkP_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S hS_ne)
    exact ⟨S.max' hS_ne, fun k hk => Finset.le_max' S _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩),
      ⟨kP_w, by simp at hkP_w; omega, hkP_eq⟩⟩
  have hP_gt : max n 1 + W < P := lt_of_lt_of_le hk0_gt (hP_ge k0 hk0_le)
  obtain ⟨k_peak, hk_peak_le, hk_peak_eq, hk_peak_lt⟩ :
      ∃ k_peak ≤ t_min, (run N x k_peak).inputPos = P ∧ ∀ k < k_peak, (run N x k).inputPos < P := by
    refine ⟨Nat.find hP_ex, (Nat.find_spec hP_ex).1, (Nat.find_spec hP_ex).2, fun k hk => ?_⟩
    have hle := hP_ge k (by have := (Nat.find_spec hP_ex).1; omega)
    have hne : (run N x k).inputPos ≠ P := fun heq => Nat.find_min hP_ex hk ⟨by have := (Nat.find_spec hP_ex).1; omega, heq⟩
    omega
  have hk_peak_pos : 0 < k_peak := by
    by_contra h0
    have heq : k_peak = 0 := by omega
    rw [heq] at hk_peak_eq
    simp [run, initialConfig] at hk_peak_eq
    omega
  obtain ⟨a, ha_lt, ha_le_M, ha_ge_M⟩ :
      ∃ a < k_peak, (run N x a).inputPos ≤ max n 1 ∧ ∀ k, a < k → k ≤ k_peak → max n 1 < (run N x k).inputPos := by
    let A := (Finset.range k_peak).filter fun k => (run N x k).inputPos ≤ max n 1
    have hA_ne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_peak_pos, by simp [run, initialConfig]⟩⟩
    have ha_mem : A.max' hA_ne ∈ A := Finset.max'_mem A hA_ne
    refine ⟨A.max' hA_ne, Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1,
      (Finset.mem_filter.mp ha_mem).2, fun k hak hkp => ?_⟩
    by_cases hlt : k < k_peak
    · by_contra hle
      have hm : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega⟩
      have := Finset.le_max' A k hm
      omega
    · have : k = k_peak := by omega
      subst this; omega
  have ha_eq_M : (run N x a).inputPos = max n 1 := by
    have h1 := run_inputPos_step_le N x a
    have h2 := ha_ge_M (a + 1) (by omega) (by omega)
    omega
  have ha_all_ge : ∀ k, a ≤ k → k ≤ k_peak → max n 1 ≤ (run N x k).inputPos := by
    intro k hak hkp
    rcases eq_or_lt_of_le hak with rfl | hlt
    · omega
    · exact le_of_lt (ha_ge_M k hlt hkp)
  have hdiff_gt : a + W < k_peak := by
    have h1 := run_inputPos_diff_le N x (le_of_lt ha_lt)
    omega
  let snapOf : Fin (W + 1) → WorkSnap N V := fun u =>
    let k := a + u.1
    have hk : k ≤ t_min := by omega
    ((run N x k).state,
     fun i => ⟨(i, (run N x k).workPos i), run_visited_mono N x hk (run_workPos_mem_visited N x k i)⟩,
     fun c => (run N x k).workTape c.1.1 c.1.2)
  have hcard_lt : Fintype.card (WorkSnap N V) < Fintype.card (Fin (W + 1)) := by
    rw [Fintype.card_fin, ← hW_def]; omega
  obtain ⟨u1, u2, hne, hsnap_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt snapOf hcard_lt
  have hpair : ∃ i j, a ≤ i ∧ i < j ∧ j < k_peak ∧
      (run N x i).state = (run N x j).state ∧
      (run N x i).workPos = (run N x j).workPos ∧
      (run N x i).workTape = (run N x j).workTape := by
    have hsame : ∀ (v1 v2 : Fin (W + 1)), snapOf v1 = snapOf v2 →
        (run N x (a + v1.1)).state = (run N x (a + v2.1)).state ∧
        (run N x (a + v1.1)).workPos = (run N x (a + v2.1)).workPos ∧
        (run N x (a + v1.1)).workTape = (run N x (a + v2.1)).workTape := by
      intro v1 v2 h
      have hs : (run N x (a + v1.1)).state = (run N x (a + v2.1)).state := congrArg Prod.fst h
      have hp_raw := congrArg (fun z => z.2.1) h
      have ht_raw := congrArg (fun z => z.2.2) h
      refine ⟨hs, ?_, ?_⟩
      · funext idx
        have h1 := congrArg Subtype.val (congrFun hp_raw idx)
        exact congrArg Prod.snd h1
      · funext idx pos
        by_cases hmem : (idx, pos) ∈ V
        · exact congrFun ht_raw ⟨(idx, pos), hmem⟩
        · have h1 : (idx, pos) ∉ (run N x (a + v1.1)).visited := fun hm =>
            hmem (run_visited_mono N x (by omega) hm)
          have h2 : (idx, pos) ∉ (run N x (a + v2.1)).visited := fun hm =>
            hmem (run_visited_mono N x (by omega) hm)
          rw [run_workTape_blank_of_not_mem N x _ idx pos h1,
              run_workTape_blank_of_not_mem N x _ idx pos h2]
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨a + u1.1, a + u2.1, by omega, by omega, by omega, hsame u1 u2 hsnap_eq⟩
    · exact ⟨a + u2.1, a + u1.1, by omega, by omega, by omega, hsame u2 u1 hsnap_eq.symm⟩
  obtain ⟨i, j, hai, hij, hjk, hst_ij, hp_ij, ht_ij⟩ := hpair
  set d := j - i
  have hd_pos : 0 < d := by omega
  by_cases hdir : (run N x i).inputPos ≤ (run N x j).inputPos
  · set Δ := (run N x j).inputPos - (run N x i).inputPos
    have hloop : ∀ s : ℕ,
        (run N x (j + s)).halted = none ∧
        (run N x (j + s)).state = (run N x (i + s % d)).state ∧
        (run N x (j + s)).workPos = (run N x (i + s % d)).workPos ∧
        (run N x (j + s)).workTape = (run N x (i + s % d)).workTape ∧
        (run N x (j + s)).inputPos = (run N x (i + s % d)).inputPos + (s / d + 1) * Δ := by
      intro s
      induction s with
      | zero =>
        simp only [Nat.add_zero, Nat.zero_mod, Nat.zero_div, zero_add, one_mul]
        exact ⟨ht_none j (by omega), hst_ij.symm, hp_ij.symm, ht_ij.symm, by omega⟩
      | succ s ih =>
        obtain ⟨hh_js, hst_js, hp_js, ht_js, hin_js⟩ := ih
        have hmod_lt : s % d < d := Nat.mod_lt s hd_pos
        have hi_lt : i + s % d < t_min := by omega
        have hi_ge : max n 1 ≤ (run N x (i + s % d)).inputPos := ha_all_ge _ (by omega) (by omega)
        have hstep := step_same_work_of_ge N n (run N x (j + s)) (run N x (i + s % d))
          hh_js (ht_none _ hi_lt) hst_js hp_js ht_js (by omega) hi_ge
        have hr1 : run N x (j + (s + 1)) = step N (List.replicate n true) (run N x (j + s)) := by
          rw [show j + (s + 1) = (j + s) + 1 by omega]; rfl
        have hr2 : run N x (i + s % d + 1) = step N x (run N x (i + s % d)) := rfl
        rw [hr1]
        rw [← hr2] at hstep
        by_cases hwrap : s % d + 1 < d
        · have hq : s + 1 = d * (s / d) + (s % d + 1) := by have := Nat.div_add_mod s d; omega
          have hmod_eq : (s + 1) % d = s % d + 1 := by
            rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
          have hdiv' : (s + 1) / d = s / d := by
            rw [hq, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hwrap, Nat.add_zero]
          rw [hmod_eq, hdiv', ← Nat.add_assoc]
          have hstep_in := hstep.2.2.2.2
          exact ⟨hstep.1.trans (ht_none _ (by omega)), hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, by omega⟩
        · have hmod_eq : (s + 1) % d = 0 := by
            have hq : s + 1 = d * (s / d + 1) := by
              have := Nat.div_add_mod s d; rw [Nat.mul_add, Nat.mul_one]; omega
            rw [hq, Nat.mul_mod_right]
          have hdiv' : (s + 1) / d = s / d + 1 := by
            have hq : s + 1 = d * (s / d + 1) := by
              have := Nat.div_add_mod s d; rw [Nat.mul_add, Nat.mul_one]; omega
            rw [hq, Nat.mul_div_cancel_left _ hd_pos]
          have hij_eq : i + s % d + 1 = j := by omega
          rw [hij_eq] at hstep
          rw [hmod_eq, Nat.add_zero, hdiv']
          refine ⟨hstep.1.trans (ht_none j (by omega)), hstep.2.1.trans hst_ij.symm,
            hstep.2.2.1.trans hp_ij.symm, hstep.2.2.2.1.trans ht_ij.symm, ?_⟩
          have hstep_in := hstep.2.2.2.2
          have hmul : (s / d + 1 + 1) * Δ = (s / d + 1) * Δ + Δ := by ring
          omega
    have hcontra := (hloop (t_min - j)).1
    rw [show j + (t_min - j) = t_min by omega, ht_halt] at hcontra
    cases hcontra
  · set Δ := (run N x i).inputPos - (run N x j).inputPos
    have hΔ_pos : 0 < Δ := by omega
    have hloop : ∀ s, s ≤ k_peak - j →
        (run N x (j + s)).state = (run N x (i + s % d)).state ∧
        (run N x (j + s)).workPos = (run N x (i + s % d)).workPos ∧
        (run N x (j + s)).workTape = (run N x (i + s % d)).workTape ∧
        (run N x (j + s)).inputPos + (s / d + 1) * Δ = (run N x (i + s % d)).inputPos := by
      intro s hs
      induction s with
      | zero =>
        simp only [Nat.add_zero, Nat.zero_mod, Nat.zero_div, zero_add, one_mul]
        exact ⟨hst_ij.symm, hp_ij.symm, ht_ij.symm, by omega⟩
      | succ s ih =>
        obtain ⟨hst_js, hp_js, ht_js, hin_js⟩ := ih (by omega)
        have hmod_lt : s % d < d := Nat.mod_lt s hd_pos
        have hi_lt : i + s % d < t_min := by omega
        have hj_lt : j + s < t_min := by omega
        have hstep := step_same_work_of_ge N n (run N x (j + s)) (run N x (i + s % d))
          (ht_none _ hj_lt) (ht_none _ hi_lt) hst_js hp_js ht_js
          (ha_all_ge _ (by omega) (by omega)) (ha_all_ge _ (by omega) (by omega))
        have hr1 : run N x (j + (s + 1)) = step N (List.replicate n true) (run N x (j + s)) := by
          rw [show j + (s + 1) = (j + s) + 1 by omega]; rfl
        have hr2 : run N x (i + s % d + 1) = step N x (run N x (i + s % d)) := rfl
        rw [hr1]; rw [← hr2] at hstep
        by_cases hwrap : s % d + 1 < d
        · have hq : s + 1 = d * (s / d) + (s % d + 1) := by have := Nat.div_add_mod s d; omega
          have hmod_eq : (s + 1) % d = s % d + 1 := by
            rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
          have hdiv' : (s + 1) / d = s / d := by
            rw [hq, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hwrap, Nat.add_zero]
          rw [hmod_eq, hdiv', ← Nat.add_assoc]
          have hstep_in := hstep.2.2.2.2
          exact ⟨hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, by omega⟩
        · have hmod_eq : (s + 1) % d = 0 := by
            have hq : s + 1 = d * (s / d + 1) := by
              have := Nat.div_add_mod s d; rw [Nat.mul_add, Nat.mul_one]; omega
            rw [hq, Nat.mul_mod_right]
          have hdiv' : (s + 1) / d = s / d + 1 := by
            have hq : s + 1 = d * (s / d + 1) := by
              have := Nat.div_add_mod s d; rw [Nat.mul_add, Nat.mul_one]; omega
            rw [hq, Nat.mul_div_cancel_left _ hd_pos]
          have hij_eq : i + s % d + 1 = j := by omega
          rw [hij_eq] at hstep
          rw [hmod_eq, Nat.add_zero, hdiv']
          refine ⟨hstep.2.1.trans hst_ij.symm, hstep.2.2.1.trans hp_ij.symm,
            hstep.2.2.2.1.trans ht_ij.symm, ?_⟩
          have hstep_in := hstep.2.2.2.2
          have hmul : (s / d + 1 + 1) * Δ = (s / d + 1) * Δ + Δ := by ring
          omega
    have hfin := (hloop (k_peak - j) (le_refl _)).2.2.2
    rw [show j + (k_peak - j) = k_peak by omega, hk_peak_eq] at hfin
    have hltP := hk_peak_lt (i + (k_peak - j) % d) (by have := Nat.mod_lt (k_peak - j) hd_pos; omega)
    omega

/-! ### Part 3 Proofs: Binary-Tape Arithmetic & Compiler Soundness -/

private lemma sym_ne (N : Machine) :
    symBlank N ≠ symStart N ∧ symBlank N ≠ sym0 N ∧ symBlank N ≠ sym1 N ∧
    symStart N ≠ sym0 N ∧ symStart N ≠ sym1 N ∧ sym0 N ≠ sym1 N := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Fin.val h; simp [symBlank, symStart, sym0, sym1] at this; try omega)

private lemma regTape_ne_bank {R : ℕ} {N : Machine} (r : Fin R) (b : Fin 2) (i : Fin N.workTapes) :
    regTape (N := N) r ≠ bankTapeIdx b i := by
  intro h; have := congrArg Fin.val h; simp [regTape, bankTapeIdx] at this; omega

private lemma regTape_inj {R : ℕ} {N : Machine} {r1 r2 : Fin R}
    (h : regTape (N := N) r1 = regTape r2) : r1 = r2 :=
  Fin.ext (congrArg (fun x : Fin (R + 2 * N.workTapes) => x.1) h)

private lemma bankTapeIdx_inj {R : ℕ} {N : Machine} {b1 b2 : Fin 2} {i1 i2 : Fin N.workTapes}
    (h : bankTapeIdx (R := R) b1 i1 = bankTapeIdx b2 i2) : b1 = b2 ∧ i1 = i2 := by
  have hv := congrArg Fin.val h
  simp only [bankTapeIdx] at hv
  have hb : b1.1 = b2.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : b1.1 = 0 ∧ b2.1 = 1 := by omega
      have := i1.2; have := i2.2; nlinarith
    · have : b2.1 = 0 ∧ b1.1 = 1 := by omega
      have := i1.2; have := i2.2; nlinarith
  exact ⟨Fin.ext hb, Fin.ext (by rw [hb] at hv; omega)⟩

private lemma projSym_embSym (N : Machine) (s : Fin N.symbolCount) :
    projSym N (embSym N s) = s := by
  simp [projSym, embSym, s.2]

private lemma bitLen_mono {a b : ℕ} (h : a ≤ b) : bitLen a ≤ bitLen b := by
  by_cases ha : a = 0
  · simp [bitLen, ha]
  · have hb : b ≠ 0 := by omega
    simp only [bitLen, ha, hb, ↓reduceIte]
    have : 2 ^ Nat.log2 a ≤ b := (Nat.log2_self_le ha).trans h
    have := (Nat.le_log2 hb).mpr this
    omega

private lemma lt_two_pow_bitLen (v : ℕ) : v < 2 ^ bitLen v := by
  unfold bitLen
  split_ifs with hv
  · subst hv; simp
  · have := Nat.lt_log2_self (n := v)
    simpa [Nat.pow_succ, Nat.mul_comm] using this

private lemma testBit_eq_false_of_ge_bitLen {v k : ℕ} (hk : bitLen v ≤ k) :
    v.testBit k = false := by
  apply Nat.testBit_eq_false_of_lt
  exact (lt_two_pow_bitLen v).trans_le (Nat.pow_le_pow_right (by omega) hk)

private lemma testBit_bitLen_sub_one {v : ℕ} (hv : v ≠ 0) :
    v.testBit (bitLen v - 1) = true := by
  have hbl : bitLen v - 1 = Nat.log2 v := by simp [bitLen, hv]
  rw [hbl, Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 2 ^ Nat.log2 v ≤ v := Nat.log2_self_le hv
  have h2 : v < 2 * 2 ^ Nat.log2 v := by
    have := Nat.lt_log2_self (n := v); rwa [Nat.pow_succ, Nat.mul_comm] at this
  have hdiv : v / 2 ^ Nat.log2 v = 1 := by
    have hpos : 0 < 2 ^ Nat.log2 v := Nat.pow_pos (by omega)
    have hlo : 1 ≤ v / 2 ^ Nat.log2 v := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h1)
    have hhi : v / 2 ^ Nat.log2 v < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    omega
  simp [hdiv]

private lemma testBit_succ_of_tz1 (v k : ℕ)
    (hlo : ∀ j < k, v.testBit j = true) (hk : v.testBit k = false) :
    (∀ j < k, (v + 1).testBit j = false) ∧
    (v + 1).testBit k = true ∧
    (∀ j > k, (v + 1).testBit j = v.testBit j) := by
  have hmod : v % 2 ^ k = 2 ^ k - 1 := by
    have hlt : v % 2 ^ k < 2 ^ k := Nat.mod_lt v (Nat.pow_pos (by omega))
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < k
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, hlo j hj,
        Nat.testBit_two_pow_sub_one, decide_eq_true hj]
    · rw [Nat.testBit_mod_two_pow, decide_eq_false hj, Bool.false_and,
        Nat.testBit_two_pow_sub_one, decide_eq_false hj]
  have hdiv_even : (v / 2 ^ k) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hk
    omega
  have hv_eq : v + 1 = (v / 2 ^ k + 1) * 2 ^ k := by
    have h1 := Nat.div_add_mod v (2 ^ k)
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hmod] at h1
    rw [Nat.succ_mul, Nat.mul_comm (v / 2 ^ k)]
    omega
  have hlt_pow : ∀ j < k, (v + 1).testBit j = false := by
    intro j hj
    rw [hv_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : ((v / 2 ^ k + 1) * 2 ^ k) / 2 ^ j = (v / 2 ^ k + 1) * 2 ^ (k - j) := by
      have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← Nat.pow_add, Nat.sub_add_cancel (le_of_lt hj)]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
    rw [hdiv]
    have heven : 2 ∣ 2 ^ (k - j) := by
      have : k - j = (k - j - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact dvd_mul_left 2 _
    have hmod0 : ((v / 2 ^ k + 1) * 2 ^ (k - j)) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right heven _)
    simp [hmod0]
  have hat_k : (v + 1).testBit k = true := by
    rw [hv_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
    simp [Nat.add_mod, hdiv_even]
  have hgt_k : ∀ j > k, (v + 1).testBit j = v.testBit j := by
    intro j hj
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ j = 2 ^ k * 2 * 2 ^ (j - k - 1) := by
      rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    have hdiv_eq : (v + 1) / 2 ^ j = v / 2 ^ j := by
      simp only [hpow, ← Nat.div_div_eq_div_mul]
      congr 1
      rw [hv_eq, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
      omega
    rw [hdiv_eq]
  exact ⟨hlt_pow, hat_k, hgt_k⟩

private lemma bitLen_succ_of_tz1 (v k : ℕ)
    (hlo : ∀ j < k, v.testBit j = true) (hk : v.testBit k = false) :
    bitLen (v + 1) = max (bitLen v) (k + 1) := by
  have ⟨hlt, hat, hgt⟩ := testBit_succ_of_tz1 v k hlo hk
  have hge : k + 1 ≤ bitLen (v + 1) := by
    by_contra hlt'
    have := testBit_eq_false_of_ge_bitLen (v := v + 1) (k := k) (by omega)
    rw [hat] at this; cases this
  have hge2 : bitLen v ≤ bitLen (v + 1) := bitLen_mono (Nat.le_succ v)
  have hle : bitLen (v + 1) ≤ max (bitLen v) (k + 1) := by
    by_contra hgt'
    have htop := testBit_bitLen_sub_one (v := v + 1) (by omega)
    have hidx_gt : bitLen (v + 1) - 1 > k := by omega
    rw [hgt _ hidx_gt] at htop
    have hf := testBit_eq_false_of_ge_bitLen (v := v) (k := bitLen (v + 1) - 1) (by omega)
    rw [hf] at htop; cases htop
  omega

private lemma regCells_mono (R : ℕ) (N : Machine) {M1 M2 : ℕ} (h : M1 ≤ M2) :
    regCells R N M1 ⊆ regCells R N M2 := by
  intro c hc
  simp only [regCells, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range] at hc ⊢
  obtain ⟨r, p, hp, rfl⟩ := hc
  exact ⟨r, p, by omega, rfl⟩

private lemma mem_regCells {R : ℕ} {N : Machine} (r : Fin R) {p M : ℕ} (hp : p ≤ M) :
    (regTape (N := N) r, p) ∈ regCells R N M := by
  simp only [regCells, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  exact ⟨r, p, by omega, rfl⟩

private lemma regCells_card_le (R : ℕ) (N : Machine) (M : ℕ) :
    (regCells R N M).card ≤ R * (M + 1) := by
  calc (regCells R N M).card
      ≤ ∑ _r : Fin R, ((Finset.range (M + 1)).image fun p => (regTape (N := N) _r, p)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin R, (M + 1) := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
    _ = R * (M + 1) := by simp

private lemma blockRun_add {R : ℕ} {N : Machine} (B : Block R N) (x : List Bool)
    (cfg : BlockConfig R N B.states) (a b : ℕ) :
    blockRun B x cfg (a + b) = blockRun B x (blockRun B x cfg a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, blockRun, blockRun, ih]

private lemma blockRun_embed {R : ℕ} {N : Machine} (Bs Bb : Block R N) (x : List Bool)
    (off : ℕ) (exitPC : Fin (Bb.states + 1)) (hoff : off + Bs.states ≤ Bb.states)
    (hmatch : ∀ (s : Fin Bs.states) qN inSym syms,
      Bb.trans ⟨off + s.1, by omega⟩ qN inSym syms = shiftAction off exitPC hoff (Bs.trans s qN inSym syms))
    (cfgS : BlockConfig R N Bs.states) (t : ℕ)
    (hrun : (blockRun Bs x cfgS t).pc.1 = Bs.states)
    (hstrict : ∀ k < t, (blockRun Bs x cfgS k).pc.1 < Bs.states)
    (cfgB : BlockConfig R N Bb.states)
    (hpc : cfgB.pc = if h : cfgS.pc.1 < Bs.states then ⟨off + cfgS.pc.1, by omega⟩ else exitPC)
    (hq : cfgB.qN = cfgS.qN) (hin : cfgB.inputPos = cfgS.inputPos)
    (hwp : cfgB.workPos = cfgS.workPos) (hwt : cfgB.workTape = cfgS.workTape)
    (hout : cfgB.output = cfgS.output) (hvis : cfgB.visited = cfgS.visited) :
    let eS := blockRun Bs x cfgS t
    let eB := blockRun Bb x cfgB t
    eB.pc = exitPC ∧ eB.qN = eS.qN ∧ eB.inputPos = eS.inputPos ∧
    eB.workPos = eS.workPos ∧ eB.workTape = eS.workTape ∧
    eB.output = eS.output ∧ eB.visited = eS.visited := by
  have hinv : ∀ k ≤ t,
      let rS := blockRun Bs x cfgS k
      let rB := blockRun Bb x cfgB k
      rB.pc = (if h : rS.pc.1 < Bs.states then ⟨off + rS.pc.1, by omega⟩ else exitPC) ∧
      rB.qN = rS.qN ∧ rB.inputPos = rS.inputPos ∧ rB.workPos = rS.workPos ∧
      rB.workTape = rS.workTape ∧ rB.output = rS.output ∧ rB.visited = rS.visited := by
    intro k hk
    induction k with
    | zero => exact ⟨hpc, hq, hin, hwp, hwt, hout, hvis⟩
    | succ k ih =>
      obtain ⟨ihpc, ihq, ihin, ihwp, ihwt, ihout, ihvis⟩ := ih (by omega)
      have hltS : (blockRun Bs x cfgS k).pc.1 < Bs.states := hstrict k (by omega)
      have hltB : (blockRun Bb x cfgB k).pc.1 < Bb.states := by
        rw [ihpc, dif_pos hltS]; dsimp only; omega
      simp only [blockRun, blockStep, dif_pos hltS, dif_pos hltB]
      have hidxB : (⟨(blockRun Bb x cfgB k).pc.1, hltB⟩ : Fin Bb.states) =
          ⟨off + (blockRun Bs x cfgS k).pc.1, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [ihpc, dif_pos hltS]
      have htr := hmatch ⟨(blockRun Bs x cfgS k).pc.1, hltS⟩ (blockRun Bs x cfgS k).qN
        x[(blockRun Bs x cfgS k).inputPos]?
        (fun t => (blockRun Bs x cfgS k).workTape t ((blockRun Bs x cfgS k).workPos t))
      rw [hidxB, ihq, ihin, ihwp, ihwt, ihout, ihvis, htr]
      simp [shiftAction]
  have hfinal := hinv t (le_refl t)
  simp only [hrun, lt_irrefl, ↓reduceDIte] at hfinal
  exact hfinal

private lemma blockRun_first_exit {R : ℕ} {N : Machine} (B : Block R N) (x : List Bool)
    (cfg : BlockConfig R N B.states) (t : ℕ)
    (hdone : (blockRun B x cfg t).pc.1 = B.states) :
    ∃ t' ≤ t, (blockRun B x cfg t').pc.1 = B.states ∧
      (∀ k < t', (blockRun B x cfg k).pc.1 < B.states) ∧
      blockRun B x cfg t' = blockRun B x cfg t := by
  classical
  have hex : ∃ k, (blockRun B x cfg k).pc.1 = B.states := ⟨t, hdone⟩
  let t' := Nat.find hex
  have ht'_eq : (blockRun B x cfg t').pc.1 = B.states := Nat.find_spec hex
  have ht'_le : t' ≤ t := Nat.find_min' hex hdone
  have ht'_strict : ∀ k < t', (blockRun B x cfg k).pc.1 < B.states := by
    intro k hk
    have hle := (blockRun B x cfg k).pc.2
    have hne : (blockRun B x cfg k).pc.1 ≠ B.states := Nat.find_min hex hk
    omega
  have hfreeze : ∀ m, t' ≤ m → blockRun B x cfg m = blockRun B x cfg t' := by
    intro m hm
    induction hm with
    | refl => rfl
    | @step m' _ ih =>
      rw [blockRun, ih]; unfold blockStep; simp [ht'_eq]
  exact ⟨t', ht'_le, ht'_eq, ht'_strict, (hfreeze t ht'_le).symm⟩

private lemma stay_image_subset {R : ℕ} {N : Machine} {S : ℕ}
    (cfg : BlockConfig R N S) (s : AbsState R N) (hok : RegOk cfg s)
    (r : Fin R) (p M : ℕ) (hp : p ≤ M) :
    (Finset.univ.image fun t => (t, Function.update cfg.workPos (regTape (N := N) r) p t)) ⊆
      regCells R N M ∪ embBankVis 0 (s.bankVis 0) ∪ embBankVis 1 (s.bankVis 1) := by
  obtain ⟨_, _, _, hreg, hbank, _, _⟩ := hok
  intro c hc
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
  by_cases ht : t = regTape r
  · subst ht; simp only [Function.update_self]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_regCells r hp))
  · simp only [Function.update_of_ne ht]
    by_cases hrt : t.1 < R
    · have ht_eq : t = regTape ⟨t.1, hrt⟩ := Fin.ext rfl
      rw [ht_eq, (hreg ⟨t.1, hrt⟩).1]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_regCells ⟨t.1, hrt⟩ (Nat.zero_le M)))
    · by_cases hb0 : t.1 < R + N.workTapes
      · let i : Fin N.workTapes := ⟨t.1 - R, by omega⟩
        have ht_eq : t = bankTapeIdx (R := R) 0 i := Fin.ext (by simp [bankTapeIdx, i]; omega)
        rw [ht_eq, (hbank 0 i).1]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, s.bankPos 0 i), (hbank 0 i).2.1, rfl⟩))
      · let i : Fin N.workTapes := ⟨t.1 - (R + N.workTapes), by have := t.2; omega⟩
        have ht_eq : t = bankTapeIdx (R := R) 1 i := Fin.ext (by simp [bankTapeIdx, i]; omega)
        rw [ht_eq, (hbank 1 i).1]
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, s.bankPos 1 i), (hbank 1 i).2.1, rfl⟩)

private lemma stay_image_subset_id {R : ℕ} {N : Machine} {S : ℕ}
    (cfg : BlockConfig R N S) (s : AbsState R N) (hok : RegOk cfg s) (M : ℕ) :
    (Finset.univ.image fun t => (t, cfg.workPos t)) ⊆
      regCells R N M ∪ embBankVis 0 (s.bankVis 0) ∪ embBankVis 1 (s.bankVis 1) := by
  by_cases hR : 0 < R
  · let r0 : Fin R := ⟨0, hR⟩
    have h := stay_image_subset cfg s hok r0 0 M (Nat.zero_le M)
    have hupd : Function.update cfg.workPos (regTape (N := N) r0) 0 = cfg.workPos := by
      funext t; by_cases ht : t = regTape r0
      · subst ht; simp [(hok.2.2.2.1 r0).1]
      · simp [ht]
    rwa [hupd] at h
  · obtain ⟨_, _, _, _, hbank, _, _⟩ := hok
    intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
    by_cases hb0 : t.1 < R + N.workTapes
    · let i : Fin N.workTapes := ⟨t.1 - R, by omega⟩
      have ht_eq : t = bankTapeIdx (R := R) 0 i := Fin.ext (by simp [bankTapeIdx, i]; omega)
      rw [ht_eq, (hbank 0 i).1]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, s.bankPos 0 i), (hbank 0 i).2.1, rfl⟩))
    · let i : Fin N.workTapes := ⟨t.1 - (R + N.workTapes), by have := t.2; omega⟩
      have ht_eq : t = bankTapeIdx (R := R) 1 i := Fin.ext (by simp [bankTapeIdx, i]; omega)
      rw [ht_eq, (hbank 1 i).1]
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, s.bankPos 1 i), (hbank 1 i).2.1, rfl⟩)

private lemma singleTapeStep_eq {R : ℕ} {N : Machine} (B : Block R N) (x : List Bool)
    (cfg : BlockConfig R N B.states) (hlt : cfg.pc.1 < B.states)
    (npc : Fin (B.states + 1)) (t : Fin (R + 2 * N.workTapes)) (w : Fin (N.symbolCount + 3)) (m : Move)
    (htr : B.trans ⟨cfg.pc.1, hlt⟩ cfg.qN x[cfg.inputPos]? (fun i => cfg.workTape i (cfg.workPos i)) =
      singleTapeAction npc cfg.qN (fun i => cfg.workTape i (cfg.workPos i)) t w m) :
    let np := Function.update cfg.workPos t (m.apply (cfg.workPos t))
    let nt := Function.update cfg.workTape t (Function.update (cfg.workTape t) (cfg.workPos t) w)
    blockStep B x cfg =
      { pc := npc
        qN := cfg.qN
        inputPos := cfg.inputPos
        workPos := np
        workTape := nt
        output := cfg.output
        visited := cfg.visited ∪ Finset.univ.image fun i => (i, np i) } := by
  dsimp only
  unfold blockStep
  rw [dif_pos hlt, htr]
  dsimp only [singleTapeAction]
  have hwp : (fun i => (Function.update (fun _ => Move.stay) t m i).apply (cfg.workPos i)) =
      Function.update cfg.workPos t (m.apply (cfg.workPos t)) := by
    funext i; by_cases hi : i = t <;> simp [hi, Move.apply]
  have hwt : (fun i p => if p = cfg.workPos i then
        Function.update (fun j => cfg.workTape j (cfg.workPos j)) t w i else cfg.workTape i p) =
      Function.update cfg.workTape t (Function.update (cfg.workTape t) (cfg.workPos t) w) := by
    funext i p; by_cases hi : i = t
    · subst hi; by_cases hp : p = cfg.workPos i <;> simp [hp]
    · by_cases hp : p = cfg.workPos i <;> simp [hi, hp]
  have hwp_app : ∀ i, (Function.update (fun _ => Move.stay) t m i).apply (cfg.workPos i) =
      Function.update cfg.workPos t (m.apply (cfg.workPos t)) i := fun i => congrFun hwp i
  simp only [Option.toList, List.append_nil, hwt, hwp_app]
  rfl

private lemma compileInc_sound {R : ℕ} (N : Machine) (x : List Bool) (r : Fin R)
    (s : AbsState R N) (cfg : BlockConfig R N (compileInc N r).states)
    (hpc : cfg.pc = ⟨0, by simp [compileInc]⟩) (hok : RegOk cfg s) :
    ∃ t, (blockRun (compileInc N r) x cfg t).pc.1 = (compileInc N r).states ∧
      RegOk (blockRun (compileInc N r) x cfg t)
        { s with
          regs := Function.update s.regs r (s.regs r + 1)
          maxReg := max s.maxReg (s.regs r + 1) } := by
  classical
  let B := compileInc (R := R) N r
  have hBs : B.states = 3 := rfl
  have hpc_v : cfg.pc.1 = 0 := congrArg Fin.val hpc
  set v := s.regs r
  have hex0 : ∃ k, v.testBit k = false := ⟨bitLen v, testBit_eq_false_of_ge_bitLen (le_refl _)⟩
  let k := Nat.find hex0
  have hk_false : v.testBit k = false := Nat.find_spec hex0
  have hk_lo : ∀ j < k, v.testBit j = true := by
    intro j hj; cases h : v.testBit j
    · exact False.elim (Nat.find_min hex0 hj h)
    · rfl
  have hk_le : k ≤ bitLen v := Nat.find_min' hex0 (testBit_eq_false_of_ge_bitLen (le_refl _))
  have hbl_succ : bitLen (v + 1) = max (bitLen v) (k + 1) := bitLen_succ_of_tz1 v k hk_lo hk_false
  have hbits := testBit_succ_of_tz1 v k hk_lo hk_false
  obtain ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ := hok
  have hne := sym_ne N
  set tr := regTape (N := N) r
  set M := bitLen (max s.maxReg (v + 1)) + 2
  set VisBound := regCells R N M ∪ embBankVis 0 (s.bankVis 0) ∪ embBankVis 1 (s.bankVis 1)
  have hM_ge : bitLen s.maxReg + 2 ≤ M := by
    have := bitLen_mono (le_max_left s.maxReg (v + 1)); omega
  have hM_v1 : bitLen (v + 1) ≤ M := by
    have := bitLen_mono (le_max_right s.maxReg (v + 1)); omega
  have hk1_le_M : 1 + k ≤ M := by omega
  have hvis0 : cfg.visited ⊆ VisBound :=
    hvis.trans (Finset.union_subset_union_left (Finset.union_subset_union_left (regCells_mono R N hM_ge)))
  have hstep0 : blockStep B x cfg =
      { cfg with
        pc := ⟨1, by omega⟩
        workPos := Function.update cfg.workPos tr 1
        visited := cfg.visited ∪ Finset.univ.image fun i => (i, Function.update cfg.workPos tr 1 i) } := by
    have htr0 : B.trans ⟨cfg.pc.1, by omega⟩ cfg.qN x[cfg.inputPos]?
        (fun i => cfg.workTape i (cfg.workPos i)) =
        singleTapeAction ⟨1, by omega⟩ cfg.qN (fun i => cfg.workTape i (cfg.workPos i))
          tr (cfg.workTape tr (cfg.workPos tr)) .right := by
      simp [B, compileInc, hpc_v, tr]
    have h1 := singleTapeStep_eq B x cfg (by omega) ⟨1, by omega⟩ tr (cfg.workTape tr (cfg.workPos tr)) .right htr0
    rw [h1, (hreg r).1]
    simp only [Move.apply, zero_add]
    simp
  let tapeAt (j : ℕ) (p : ℕ) : Fin (N.symbolCount + 3) :=
    if 1 ≤ p ∧ p ≤ j then sym0 N else encRegTape N v p
  have hcarry : ∀ j ≤ k,
      (blockRun B x cfg (1 + j)).pc = ⟨1, by omega⟩ ∧
      (blockRun B x cfg (1 + j)).qN = cfg.qN ∧
      (blockRun B x cfg (1 + j)).inputPos = cfg.inputPos ∧
      (blockRun B x cfg (1 + j)).output = cfg.output ∧
      (blockRun B x cfg (1 + j)).workPos = Function.update cfg.workPos tr (1 + j) ∧
      (blockRun B x cfg (1 + j)).workTape = Function.update cfg.workTape tr (tapeAt j) ∧
      (blockRun B x cfg (1 + j)).visited ⊆ VisBound := by
    intro j hj
    induction j with
    | zero =>
      have h10 : blockRun B x cfg (1 + 0) = blockStep B x cfg := rfl
      rw [h10, hstep0]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · funext t p; by_cases ht : t = tr
        · subst ht; simp [tapeAt, tr, (hreg r).2, v]; intro h1 h2; omega
        · simp [ht]
      · exact Finset.union_subset hvis0 (stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r 1 M (by omega))
    | succ j ih =>
      obtain ⟨ihpc, ihq, ihin, ihout, ihwp, ihwt, ihvis⟩ := ih (by omega)
      have ihpc_v : (blockRun B x cfg (1 + j)).pc.1 = 1 := congrArg Fin.val ihpc
      have hcur_sym : (blockRun B x cfg (1 + j)).workTape tr ((blockRun B x cfg (1 + j)).workPos tr) = sym1 N := by
        rw [ihwp, ihwt, Function.update_self, Function.update_self]
        have h2 : j < bitLen v := by omega
        simp [tapeAt, encRegTape, h2, hk_lo j (by omega)]
      have htr : B.trans ⟨(blockRun B x cfg (1 + j)).pc.1, by omega⟩ (blockRun B x cfg (1 + j)).qN
          x[(blockRun B x cfg (1 + j)).inputPos]?
          (fun i => (blockRun B x cfg (1 + j)).workTape i ((blockRun B x cfg (1 + j)).workPos i)) =
          singleTapeAction ⟨1, by omega⟩ (blockRun B x cfg (1 + j)).qN
            (fun i => (blockRun B x cfg (1 + j)).workTape i ((blockRun B x cfg (1 + j)).workPos i))
            tr (sym0 N) .right := by
        rw [show (⟨(blockRun B x cfg (1 + j)).pc.1, by omega⟩ : Fin B.states) = ⟨1, by omega⟩ from Fin.ext ihpc_v]
        dsimp only [B, compileInc]
        change (if (blockRun B x cfg (1 + j)).workTape tr ((blockRun B x cfg (1 + j)).workPos tr) = sym1 N then _ else _) = _
        rw [if_pos hcur_sym]
      have hst := singleTapeStep_eq B x (blockRun B x cfg (1 + j)) (by omega) ⟨1, by omega⟩ tr (sym0 N) .right htr
      rw [show 1 + (j + 1) = (1 + j) + 1 by omega, blockRun, hst, ihq, ihin, ihout,
        ihwp, ihwt, Function.update_self, Function.update_self, Function.update_idem, Function.update_idem]
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, Finset.union_subset ihvis ?_⟩
      · simp [Move.apply, Nat.add_assoc]
      · apply congrArg (Function.update cfg.workTape tr); funext p
        by_cases hp : p = 1 + j
        · subst hp; simp [tapeAt, show 1 ≤ 1 + j ∧ 1 + j ≤ j + 1 by omega]
        · simp only [Function.update_of_ne hp, tapeAt]
          by_cases hle : 1 ≤ p ∧ p ≤ j
          · have : 1 ≤ p ∧ p ≤ j + 1 := by omega
            simp [hle, this]
          · have : ¬ (1 ≤ p ∧ p ≤ j + 1) := by omega
            simp [hle, this]
      · simp only [Move.apply, Nat.add_assoc]
        exact stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r (1 + (j + 1)) M (by omega)
  obtain ⟨hck_pc, hck_q, hck_in, hck_out, hck_wp, hck_wt, hck_vis⟩ := hcarry k (le_refl k)
  have hck_pc_v : (blockRun B x cfg (1 + k)).pc.1 = 1 := congrArg Fin.val hck_pc
  have hcur_not1 : (blockRun B x cfg (1 + k)).workTape tr ((blockRun B x cfg (1 + k)).workPos tr) ≠ sym1 N := by
    rw [hck_wp, hck_wt, Function.update_self, Function.update_self]
    have h1 : ¬ (1 ≤ 1 + k ∧ 1 + k ≤ k) := by omega
    simp only [tapeAt, h1, ↓reduceIte, encRegTape, show 1 + k ≠ 0 by omega, Nat.add_sub_cancel_left]
    split_ifs with hlt htb
    · rw [hk_false] at htb; cases htb
    · exact hne.2.2.2.2.2
    · exact hne.2.2.1
  have hfinal_tape : Function.update (tapeAt k) (1 + k) (sym1 N) = encRegTape N (v + 1) := by
    funext p
    by_cases hp0 : p = 0
    · subst hp0
      simp [tapeAt, encRegTape, show (0 : ℕ) ≠ 1 + k by omega]
    · by_cases hpk : p = 1 + k
      · subst hpk
        simp only [Function.update_self, encRegTape, hp0, ↓reduceIte, Nat.add_sub_cancel_left,
          show k < bitLen (v + 1) by omega, hbits.2.1]
      · simp only [Function.update_of_ne hpk, tapeAt]
        by_cases hlt : p - 1 < k
        · have h1 : 1 ≤ p ∧ p ≤ k := by omega
          have h2 : p - 1 < bitLen (v + 1) := by omega
          simp [h1, encRegTape, hp0, h2, hbits.1 (p - 1) hlt]
        · have h1 : ¬ (1 ≤ p ∧ p ≤ k) := by omega
          have hgt : p - 1 > k := by omega
          simp only [h1, ↓reduceIte, encRegTape, hp0]
          by_cases hbl : p - 1 < bitLen v
          · have hbl' : p - 1 < bitLen (v + 1) := by omega
            simp [hbl, hbl', hbits.2.2 (p - 1) hgt]
          · have hbl' : ¬ (p - 1 < bitLen (v + 1)) := by omega
            simp [hbl, hbl']
  have hstep_flip : blockRun B x cfg (1 + k + 1) =
      { pc := ⟨2, by omega⟩
        qN := cfg.qN
        inputPos := cfg.inputPos
        workPos := Function.update cfg.workPos tr k
        workTape := Function.update cfg.workTape tr (encRegTape N (v + 1))
        output := cfg.output
        visited := (blockRun B x cfg (1 + k)).visited ∪
          Finset.univ.image fun i => (i, Function.update cfg.workPos tr k i) } := by
    rw [blockRun]
    have htr : B.trans ⟨(blockRun B x cfg (1 + k)).pc.1, by omega⟩ (blockRun B x cfg (1 + k)).qN
        x[(blockRun B x cfg (1 + k)).inputPos]?
        (fun i => (blockRun B x cfg (1 + k)).workTape i ((blockRun B x cfg (1 + k)).workPos i)) =
        singleTapeAction ⟨2, by omega⟩ (blockRun B x cfg (1 + k)).qN
          (fun i => (blockRun B x cfg (1 + k)).workTape i ((blockRun B x cfg (1 + k)).workPos i))
          tr (sym1 N) .left := by
      rw [show (⟨(blockRun B x cfg (1 + k)).pc.1, by omega⟩ : Fin B.states) = ⟨1, by omega⟩ from Fin.ext hck_pc_v]
      dsimp only [B, compileInc]
      change (if (blockRun B x cfg (1 + k)).workTape tr ((blockRun B x cfg (1 + k)).workPos tr) = sym1 N then _ else _) = _
      rw [if_neg hcur_not1]
    have h1 := singleTapeStep_eq B x (blockRun B x cfg (1 + k)) (by omega) _ tr (sym1 N) .left htr
    rw [h1, hck_q, hck_in, hck_out, hck_wp, hck_wt, Function.update_self, Function.update_self,
      Function.update_idem, Function.update_idem, hfinal_tape]
    simp [Move.apply]
  have hrewind : ∀ j ≤ k,
      (blockRun B x cfg (1 + k + 1 + j)).pc = ⟨2, by omega⟩ ∧
      (blockRun B x cfg (1 + k + 1 + j)).qN = cfg.qN ∧
      (blockRun B x cfg (1 + k + 1 + j)).inputPos = cfg.inputPos ∧
      (blockRun B x cfg (1 + k + 1 + j)).output = cfg.output ∧
      (blockRun B x cfg (1 + k + 1 + j)).workPos = Function.update cfg.workPos tr (k - j) ∧
      (blockRun B x cfg (1 + k + 1 + j)).workTape = Function.update cfg.workTape tr (encRegTape N (v + 1)) ∧
      (blockRun B x cfg (1 + k + 1 + j)).visited ⊆ VisBound := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.add_zero, Nat.sub_zero]
      rw [hstep_flip]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Finset.union_subset hck_vis ?_⟩
      exact stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r k M (by omega)
    | succ j ih =>
      obtain ⟨ihpc, ihq, ihin, ihout, ihwp, ihwt, ihvis⟩ := ih (by omega)
      have ihpc_v : (blockRun B x cfg (1 + k + 1 + j)).pc.1 = 2 := congrArg Fin.val ihpc
      have hpos_ne0 : k - j ≠ 0 := by omega
      have hnot_start : (blockRun B x cfg (1 + k + 1 + j)).workTape tr
          ((blockRun B x cfg (1 + k + 1 + j)).workPos tr) ≠ symStart N := by
        rw [ihwp, ihwt, Function.update_self, Function.update_self]
        simp only [encRegTape, hpos_ne0, ↓reduceIte]
        split_ifs
        · exact hne.2.2.2.2.1.symm
        · exact hne.2.2.2.1.symm
        · exact hne.1
      have htr : B.trans ⟨(blockRun B x cfg (1 + k + 1 + j)).pc.1, by omega⟩
          (blockRun B x cfg (1 + k + 1 + j)).qN x[(blockRun B x cfg (1 + k + 1 + j)).inputPos]?
          (fun i => (blockRun B x cfg (1 + k + 1 + j)).workTape i ((blockRun B x cfg (1 + k + 1 + j)).workPos i)) =
          singleTapeAction ⟨2, by omega⟩ (blockRun B x cfg (1 + k + 1 + j)).qN
            (fun i => (blockRun B x cfg (1 + k + 1 + j)).workTape i ((blockRun B x cfg (1 + k + 1 + j)).workPos i))
            tr ((blockRun B x cfg (1 + k + 1 + j)).workTape tr ((blockRun B x cfg (1 + k + 1 + j)).workPos tr)) .left := by
        rw [show (⟨(blockRun B x cfg (1 + k + 1 + j)).pc.1, by omega⟩ : Fin B.states) = ⟨2, by omega⟩ from Fin.ext ihpc_v]
        dsimp only [B, compileInc]
        change (if (blockRun B x cfg (1 + k + 1 + j)).workTape tr ((blockRun B x cfg (1 + k + 1 + j)).workPos tr) = symStart N then _ else _) = _
        rw [if_neg hnot_start]
      have h1 := singleTapeStep_eq B x (blockRun B x cfg (1 + k + 1 + j)) (by omega) _ tr _ .left htr
      rw [show 1 + k + 1 + (j + 1) = (1 + k + 1 + j) + 1 by omega, blockRun, h1, ihq, ihin, ihout,
        ihwp, ihwt, Function.update_self, Function.update_idem]
      have htu : Function.update (encRegTape N (v + 1)) (k - j) (encRegTape N (v + 1) (k - j)) =
          encRegTape N (v + 1) := by
        funext p; by_cases hp : p = k - j <;> simp [hp]
      rw [Function.update_self, htu, Function.update_idem]
      refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, Finset.union_subset ihvis ?_⟩
      · simp [Move.apply, Nat.sub_sub]
      · simp only [Move.apply, Nat.sub_sub]
        exact stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r (k - (j + 1)) M (by omega)
  obtain ⟨hr_pc, hr_q, hr_in, hr_out, hr_wp, hr_wt, hr_vis⟩ := hrewind k (le_refl k)
  have hr_pc_v : (blockRun B x cfg (1 + k + 1 + k)).pc.1 = 2 := congrArg Fin.val hr_pc
  rw [Nat.sub_self] at hr_wp
  have hwp0 : Function.update cfg.workPos tr 0 = cfg.workPos := by
    funext t; by_cases ht : t = tr
    · subst ht; simp [tr, (hreg r).1]
    · simp [ht]
  rw [hwp0] at hr_wp
  have hat0 : (blockRun B x cfg (1 + k + 1 + k)).workTape tr ((blockRun B x cfg (1 + k + 1 + k)).workPos tr) = symStart N := by
    rw [hr_wp, hr_wt, (hreg r).1, Function.update_self]; simp [encRegTape]
  have htr_fin : B.trans ⟨(blockRun B x cfg (1 + k + 1 + k)).pc.1, by omega⟩
      (blockRun B x cfg (1 + k + 1 + k)).qN x[(blockRun B x cfg (1 + k + 1 + k)).inputPos]?
      (fun i => (blockRun B x cfg (1 + k + 1 + k)).workTape i ((blockRun B x cfg (1 + k + 1 + k)).workPos i)) =
      singleTapeAction ⟨3, by omega⟩ (blockRun B x cfg (1 + k + 1 + k)).qN
        (fun i => (blockRun B x cfg (1 + k + 1 + k)).workTape i ((blockRun B x cfg (1 + k + 1 + k)).workPos i))
        tr (symStart N) .stay := by
    rw [show (⟨(blockRun B x cfg (1 + k + 1 + k)).pc.1, by omega⟩ : Fin B.states) = ⟨2, by omega⟩ from Fin.ext hr_pc_v]
    have hcur := hat0
    change (if (blockRun B x cfg (1 + k + 1 + k)).workTape tr ((blockRun B x cfg (1 + k + 1 + k)).workPos tr) = symStart N then
      singleTapeAction ⟨3, by omega⟩ (blockRun B x cfg (1 + k + 1 + k)).qN
        (fun i => (blockRun B x cfg (1 + k + 1 + k)).workTape i ((blockRun B x cfg (1 + k + 1 + k)).workPos i))
        tr ((blockRun B x cfg (1 + k + 1 + k)).workTape tr ((blockRun B x cfg (1 + k + 1 + k)).workPos tr)) .stay else _) = _
    rw [if_pos hcur, hcur]; rfl
  have h1_fin := singleTapeStep_eq B x (blockRun B x cfg (1 + k + 1 + k)) (by omega) _ tr _ .stay htr_fin
  refine ⟨1 + k + 1 + k + 1, by rw [blockRun, h1_fin]; rfl, ?_⟩
  rw [blockRun, h1_fin, hr_q, hr_in, hr_out, hr_wp, hr_wt]
  have htu : Function.update (encRegTape N (v + 1)) 0 (symStart N) = encRegTape N (v + 1) := by
    funext p; by_cases hp : p = 0 <;> simp [hp, encRegTape]
  simp only [Move.apply, Function.update_self, Function.update_idem, Function.update_eq_self]
  refine ⟨hq, hin, hout, ?_, ?_, ?_, Finset.union_subset hr_vis (stay_image_subset_id cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ M)⟩
  · intro r'
    by_cases hr' : r' = r
    · subst hr'; simp [tr, (hreg r').1, htu, v]
    · have hne_t : regTape (N := N) r' ≠ tr := fun h => hr' (regTape_inj h)
      simp [hr', hne_t, hreg r']
  · intro b i
    have hne_t : bankTapeIdx (R := R) b i ≠ tr := (regTape_ne_bank r b i).symm
    simp [hne_t, hbank b i]
  · intro r'
    by_cases hr' : r' = r
    · subst hr'; simp [v]
    · simp [hr']; exact Or.inl (hmax r')

private lemma compileDec_sound {R : ℕ} (N : Machine) (x : List Bool) (r : Fin R)
    (s : AbsState R N) (cfg : BlockConfig R N (compileDec N r).states)
    (hpc : cfg.pc = ⟨0, by simp [compileDec]⟩) (hok : RegOk cfg s) :
    ∃ t, (blockRun (compileDec N r) x cfg t).pc.1 = (compileDec N r).states ∧
      RegOk (blockRun (compileDec N r) x cfg t)
        { s with regs := Function.update s.regs r (s.regs r - 1) } := by
  classical
  let B := compileDec (R := R) N r
  have hBs : B.states = 5 := rfl
  have hpc_v : cfg.pc.1 = 0 := congrArg Fin.val hpc
  set v := s.regs r
  obtain ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ := hok
  have hne := sym_ne N
  set tr := regTape (N := N) r
  set M := bitLen s.maxReg + 2
  set VisBound := regCells R N M ∪ embBankVis 0 (s.bankVis 0) ∪ embBankVis 1 (s.bankVis 1)
  have hwp0 : Function.update cfg.workPos tr 0 = cfg.workPos := by
    funext t; by_cases ht : t = tr
    · subst ht; simp [tr, (hreg r).1]
    · simp [ht]
  have hstep0 : blockStep B x cfg =
      { cfg with
        pc := ⟨1, by omega⟩
        workPos := Function.update cfg.workPos tr 1
        visited := cfg.visited ∪ Finset.univ.image fun i => (i, Function.update cfg.workPos tr 1 i) } := by
    have htr0 : B.trans ⟨cfg.pc.1, by omega⟩ cfg.qN x[cfg.inputPos]?
        (fun i => cfg.workTape i (cfg.workPos i)) =
        singleTapeAction ⟨1, by omega⟩ cfg.qN (fun i => cfg.workTape i (cfg.workPos i))
          tr (cfg.workTape tr (cfg.workPos tr)) .right := by
      simp [B, compileDec, hpc_v, tr]
    have h1 := singleTapeStep_eq B x cfg (by omega) ⟨1, by omega⟩ tr (cfg.workTape tr (cfg.workPos tr)) .right htr0
    rw [h1, (hreg r).1]
    simp only [Move.apply, zero_add]
    simp
  by_cases hv0 : v = 0
  · have hsr0 : s.regs r = 0 := hv0
    have hc1_sym : (blockRun B x cfg 1).workTape tr ((blockRun B x cfg 1).workPos tr) = symBlank N := by
      rw [blockRun, blockRun, hstep0]
      simp [tr, (hreg r).2, encRegTape, hsr0, bitLen]
    have hstep1 : blockStep B x (blockRun B x cfg 1) =
        { pc := ⟨5, by omega⟩
          qN := cfg.qN
          inputPos := cfg.inputPos
          workPos := cfg.workPos
          workTape := cfg.workTape
          output := cfg.output
          visited := (blockRun B x cfg 1).visited ∪ Finset.univ.image fun i => (i, cfg.workPos i) } := by
      have hpc1 : (blockRun B x cfg 1).pc.1 = 1 := by rw [blockRun, blockRun, hstep0]
      have htr : B.trans ⟨(blockRun B x cfg 1).pc.1, by omega⟩ (blockRun B x cfg 1).qN
          x[(blockRun B x cfg 1).inputPos]?
          (fun i => (blockRun B x cfg 1).workTape i ((blockRun B x cfg 1).workPos i)) =
          singleTapeAction ⟨5, by omega⟩ (blockRun B x cfg 1).qN
            (fun i => (blockRun B x cfg 1).workTape i ((blockRun B x cfg 1).workPos i))
            tr (symBlank N) .left := by
        rw [show (⟨(blockRun B x cfg 1).pc.1, by omega⟩ : Fin B.states) = ⟨1, by omega⟩ from Fin.ext hpc1]
        have hcur := hc1_sym
        change (if (blockRun B x cfg 1).workTape tr ((blockRun B x cfg 1).workPos tr) = symBlank N then
          singleTapeAction ⟨5, by omega⟩ (blockRun B x cfg 1).qN
            (fun i => (blockRun B x cfg 1).workTape i ((blockRun B x cfg 1).workPos i))
            tr ((blockRun B x cfg 1).workTape tr ((blockRun B x cfg 1).workPos tr)) .left else _) = _
        rw [if_pos hcur, hcur]; rfl
      have h1 := singleTapeStep_eq B x (blockRun B x cfg 1) (by omega) _ tr (symBlank N) .left htr
      rw [h1]
      have hwp1 : (blockRun B x cfg 1).workPos = Function.update cfg.workPos tr 1 := by
        rw [blockRun, blockRun, hstep0]
      have hwt1 : (blockRun B x cfg 1).workTape = cfg.workTape := by rw [blockRun, blockRun, hstep0]
      have hq1 : (blockRun B x cfg 1).qN = cfg.qN := by rw [blockRun, blockRun, hstep0]
      have hin1 : (blockRun B x cfg 1).inputPos = cfg.inputPos := by rw [blockRun, blockRun, hstep0]
      have hout1 : (blockRun B x cfg 1).output = cfg.output := by rw [blockRun, blockRun, hstep0]
      rw [hq1, hin1, hout1, hwp1, hwt1, Function.update_self, Function.update_idem]
      have htu : Function.update cfg.workTape tr (Function.update (cfg.workTape tr) 1 (symBlank N)) = cfg.workTape := by
        funext t p; by_cases ht : t = tr
        · subst ht; by_cases hp : p = 1
          · subst hp; simp [tr, (hreg r).2, encRegTape, hsr0, bitLen]
          · simp [hp]
        · simp [ht]
      simp [Move.apply, hwp0, htu]
    refine ⟨2, by rw [blockRun, hstep1]; rfl, ?_⟩
    rw [blockRun, hstep1]
    have hupd_v : Function.update s.regs r (v - 1) = s.regs := by
      funext r'; by_cases hr' : r' = r
      · subst hr'; simp [v, hv0]
      · simp [hr']
    rw [hupd_v]
    refine ⟨hq, hin, hout, hreg, hbank, hmax, Finset.union_subset ?_
      (stay_image_subset_id cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ M)⟩
    rw [blockRun, blockRun, hstep0]
    exact Finset.union_subset hvis (stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r 1 M (by omega))
  · set w := v - 1
    have hv_eq : w + 1 = v := by omega
    have hex0 : ∃ k, w.testBit k = false := ⟨bitLen w, testBit_eq_false_of_ge_bitLen (le_refl _)⟩
    let k := Nat.find hex0
    have hk_false : w.testBit k = false := Nat.find_spec hex0
    have hk_lo : ∀ j < k, w.testBit j = true := by
      intro j hj; cases h : w.testBit j
      · exact False.elim (Nat.find_min hex0 hj h)
      · rfl
    have hk_le_w : k ≤ bitLen w := Nat.find_min' hex0 (testBit_eq_false_of_ge_bitLen (le_refl _))
    have hbl_v : bitLen v = max (bitLen w) (k + 1) := by
      rw [← hv_eq]; exact bitLen_succ_of_tz1 w k hk_lo hk_false
    have hbits : (∀ j < k, v.testBit j = false) ∧ v.testBit k = true ∧ (∀ j > k, v.testBit j = w.testBit j) := by
      rw [← hv_eq]; exact testBit_succ_of_tz1 w k hk_lo hk_false
    have hk_lt_v : k < bitLen v := by omega
    have hbl_v_le : bitLen v ≤ bitLen s.maxReg := bitLen_mono (hmax r)
    let tapeAt (j : ℕ) (p : ℕ) : Fin (N.symbolCount + 3) :=
      if 1 ≤ p ∧ p ≤ j then sym1 N else encRegTape N v p
    have hborrow : ∀ j ≤ k,
        (blockRun B x cfg (1 + j)).pc = ⟨1, by omega⟩ ∧
        (blockRun B x cfg (1 + j)).qN = cfg.qN ∧
        (blockRun B x cfg (1 + j)).inputPos = cfg.inputPos ∧
        (blockRun B x cfg (1 + j)).output = cfg.output ∧
        (blockRun B x cfg (1 + j)).workPos = Function.update cfg.workPos tr (1 + j) ∧
        (blockRun B x cfg (1 + j)).workTape = Function.update cfg.workTape tr (tapeAt j) ∧
        (blockRun B x cfg (1 + j)).visited ⊆ VisBound := by
      intro j hj
      induction j with
      | zero =>
        have h10 : blockRun B x cfg (1 + 0) = blockStep B x cfg := rfl
        rw [h10, hstep0]
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · funext t p; by_cases ht : t = tr
          · subst ht; simp [tapeAt, tr, (hreg r).2, v]; intro h1 h2; omega
          · simp [ht]
        · exact Finset.union_subset hvis (stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r 1 M (by omega))
      | succ j ih =>
        obtain ⟨ihpc, ihq, ihin, ihout, ihwp, ihwt, ihvis⟩ := ih (by omega)
        have ihpc_v : (blockRun B x cfg (1 + j)).pc.1 = 1 := congrArg Fin.val ihpc
        have hcur_sym : (blockRun B x cfg (1 + j)).workTape tr ((blockRun B x cfg (1 + j)).workPos tr) = sym0 N := by
          rw [ihwp, ihwt, Function.update_self, Function.update_self]
          have h2 : j < bitLen v := by omega
          simp [tapeAt, encRegTape, h2, hbits.1 j (by omega)]
        have htr : B.trans ⟨(blockRun B x cfg (1 + j)).pc.1, by omega⟩ (blockRun B x cfg (1 + j)).qN
            x[(blockRun B x cfg (1 + j)).inputPos]?
            (fun i => (blockRun B x cfg (1 + j)).workTape i ((blockRun B x cfg (1 + j)).workPos i)) =
            singleTapeAction ⟨1, by omega⟩ (blockRun B x cfg (1 + j)).qN
              (fun i => (blockRun B x cfg (1 + j)).workTape i ((blockRun B x cfg (1 + j)).workPos i))
              tr (sym1 N) .right := by
          rw [show (⟨(blockRun B x cfg (1 + j)).pc.1, by omega⟩ : Fin B.states) = ⟨1, by omega⟩ from Fin.ext ihpc_v]
          dsimp only [B, compileDec]
          change (if (blockRun B x cfg (1 + j)).workTape tr ((blockRun B x cfg (1 + j)).workPos tr) = symBlank N then _
            else if (blockRun B x cfg (1 + j)).workTape tr ((blockRun B x cfg (1 + j)).workPos tr) = sym0 N then _ else _) = _
          rw [if_neg (hcur_sym ▸ hne.2.1.symm), if_pos hcur_sym]
        have h1 := singleTapeStep_eq B x (blockRun B x cfg (1 + j)) (by omega) _ tr (sym1 N) .right htr
        rw [show 1 + (j + 1) = (1 + j) + 1 by omega, blockRun, h1, ihq, ihin, ihout,
          ihwp, ihwt, Function.update_self, Function.update_self, Function.update_idem, Function.update_idem]
        refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, Finset.union_subset ihvis ?_⟩
        · simp [Move.apply, Nat.add_assoc]
        · apply congrArg (Function.update cfg.workTape tr); funext p
          by_cases hp : p = 1 + j
          · subst hp; simp [tapeAt, show 1 ≤ 1 + j ∧ 1 + j ≤ j + 1 by omega]
          · simp only [Function.update_of_ne hp, tapeAt]
            by_cases hle : 1 ≤ p ∧ p ≤ j
            · have : 1 ≤ p ∧ p ≤ j + 1 := by omega
              simp [hle, this]
            · have : ¬ (1 ≤ p ∧ p ≤ j + 1) := by omega
              simp [hle, this]
        · simp only [Move.apply, Nat.add_assoc]
          exact stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r (1 + (j + 1)) M (by omega)
    obtain ⟨hck_pc, hck_q, hck_in, hck_out, hck_wp, hck_wt, hck_vis⟩ := hborrow k (le_refl k)
    have hck_pc_v : (blockRun B x cfg (1 + k)).pc.1 = 1 := congrArg Fin.val hck_pc
    have hcur_1 : (blockRun B x cfg (1 + k)).workTape tr ((blockRun B x cfg (1 + k)).workPos tr) = sym1 N := by
      rw [hck_wp, hck_wt, Function.update_self, Function.update_self]
      have h2 : k < bitLen v := by omega
      simp [tapeAt, encRegTape, h2, hbits.2.1]
    let tapeMid := Function.update (tapeAt k) (1 + k) (sym0 N)
    have hstep_mid : blockRun B x cfg (1 + k + 1) =
        { pc := ⟨2, by omega⟩
          qN := cfg.qN
          inputPos := cfg.inputPos
          workPos := Function.update cfg.workPos tr (k + 2)
          workTape := Function.update cfg.workTape tr tapeMid
          output := cfg.output
          visited := (blockRun B x cfg (1 + k)).visited ∪
            Finset.univ.image fun i => (i, Function.update cfg.workPos tr (k + 2) i) } := by
      rw [blockRun]
      have htr : B.trans ⟨(blockRun B x cfg (1 + k)).pc.1, by omega⟩ (blockRun B x cfg (1 + k)).qN
          x[(blockRun B x cfg (1 + k)).inputPos]?
          (fun i => (blockRun B x cfg (1 + k)).workTape i ((blockRun B x cfg (1 + k)).workPos i)) =
          singleTapeAction ⟨2, by omega⟩ (blockRun B x cfg (1 + k)).qN
            (fun i => (blockRun B x cfg (1 + k)).workTape i ((blockRun B x cfg (1 + k)).workPos i))
            tr (sym0 N) .right := by
        rw [show (⟨(blockRun B x cfg (1 + k)).pc.1, by omega⟩ : Fin B.states) = ⟨1, by omega⟩ from Fin.ext hck_pc_v]
        dsimp only [B, compileDec]
        change (if (blockRun B x cfg (1 + k)).workTape tr ((blockRun B x cfg (1 + k)).workPos tr) = symBlank N then _
          else if (blockRun B x cfg (1 + k)).workTape tr ((blockRun B x cfg (1 + k)).workPos tr) = sym0 N then _ else _) = _
        rw [if_neg (hcur_1 ▸ hne.2.2.1.symm), if_neg (hcur_1 ▸ hne.2.2.2.2.2.symm)]
      have h1 := singleTapeStep_eq B x (blockRun B x cfg (1 + k)) (by omega) _ tr (sym0 N) .right htr
      rw [h1, hck_q, hck_in, hck_out, hck_wp, hck_wt, Function.update_self, Function.update_self,
        Function.update_idem, Function.update_idem]
      simp [Move.apply, tapeMid, show 1 + k + 1 = k + 2 by omega]
    have hvis_mid : (blockRun B x cfg (1 + k + 1)).visited ⊆ VisBound := by
      rw [hstep_mid]
      exact Finset.union_subset hck_vis
        (stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r (k + 2) M (by omega))
    have hrewind_all : ∀ (t0 pos0 : ℕ), pos0 ≤ k + 1 →
        (blockRun B x cfg t0).pc = ⟨4, by omega⟩ →
        (blockRun B x cfg t0).qN = cfg.qN →
        (blockRun B x cfg t0).inputPos = cfg.inputPos →
        (blockRun B x cfg t0).output = cfg.output →
        (blockRun B x cfg t0).workPos = Function.update cfg.workPos tr pos0 →
        (blockRun B x cfg t0).workTape = Function.update cfg.workTape tr (encRegTape N w) →
        (blockRun B x cfg t0).visited ⊆ VisBound →
        ∃ t, (blockRun B x cfg t).pc.1 = B.states ∧
          RegOk (blockRun B x cfg t) { s with regs := Function.update s.regs r w } := by
      intro t0 pos0 hpos0 h4pc h4q h4in h4out h4wp h4wt h4vis
      have hrw : ∀ j ≤ pos0,
          (blockRun B x cfg (t0 + j)).pc = ⟨4, by omega⟩ ∧
          (blockRun B x cfg (t0 + j)).qN = cfg.qN ∧
          (blockRun B x cfg (t0 + j)).inputPos = cfg.inputPos ∧
          (blockRun B x cfg (t0 + j)).output = cfg.output ∧
          (blockRun B x cfg (t0 + j)).workPos = Function.update cfg.workPos tr (pos0 - j) ∧
          (blockRun B x cfg (t0 + j)).workTape = Function.update cfg.workTape tr (encRegTape N w) ∧
          (blockRun B x cfg (t0 + j)).visited ⊆ VisBound := by
        intro j hj
        induction j with
        | zero => simp only [Nat.add_zero, Nat.sub_zero]; exact ⟨h4pc, h4q, h4in, h4out, h4wp, h4wt, h4vis⟩
        | succ j ih =>
          obtain ⟨ihpc, ihq, ihin, ihout, ihwp, ihwt, ihvis⟩ := ih (by omega)
          have ihpc_v : (blockRun B x cfg (t0 + j)).pc.1 = 4 := congrArg Fin.val ihpc
          have hne0 : pos0 - j ≠ 0 := by omega
          have hns : (blockRun B x cfg (t0 + j)).workTape tr ((blockRun B x cfg (t0 + j)).workPos tr) ≠ symStart N := by
            rw [ihwp, ihwt, Function.update_self, Function.update_self]
            simp only [encRegTape, hne0, ↓reduceIte]
            split_ifs
            · exact hne.2.2.2.2.1.symm
            · exact hne.2.2.2.1.symm
            · exact hne.1
          have htr : B.trans ⟨(blockRun B x cfg (t0 + j)).pc.1, by omega⟩ (blockRun B x cfg (t0 + j)).qN
              x[(blockRun B x cfg (t0 + j)).inputPos]?
              (fun i => (blockRun B x cfg (t0 + j)).workTape i ((blockRun B x cfg (t0 + j)).workPos i)) =
              singleTapeAction ⟨4, by omega⟩ (blockRun B x cfg (t0 + j)).qN
                (fun i => (blockRun B x cfg (t0 + j)).workTape i ((blockRun B x cfg (t0 + j)).workPos i))
                tr ((blockRun B x cfg (t0 + j)).workTape tr ((blockRun B x cfg (t0 + j)).workPos tr)) .left := by
            rw [show (⟨(blockRun B x cfg (t0 + j)).pc.1, by omega⟩ : Fin B.states) = ⟨4, by omega⟩ from Fin.ext ihpc_v]
            dsimp only [B, compileDec]
            change (if (blockRun B x cfg (t0 + j)).workTape tr ((blockRun B x cfg (t0 + j)).workPos tr) = symStart N then _ else _) = _
            rw [if_neg hns]
          have h1 := singleTapeStep_eq B x (blockRun B x cfg (t0 + j)) (by omega) _ tr _ .left htr
          rw [show t0 + (j + 1) = (t0 + j) + 1 by omega, blockRun, h1, ihq, ihin, ihout, ihwp, ihwt,
            Function.update_self, Function.update_self, Function.update_idem]
          have htu : Function.update (encRegTape N w) (pos0 - j) (encRegTape N w (pos0 - j)) = encRegTape N w := by
            funext p; by_cases hp : p = pos0 - j <;> simp [hp]
          rw [htu, Function.update_idem]
          refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, Finset.union_subset ihvis ?_⟩
          · simp [Move.apply, Nat.sub_sub]
          · simp only [Move.apply, Nat.sub_sub]
            exact stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r (pos0 - (j + 1)) M (by omega)
      obtain ⟨h0pc, h0q, h0in, h0out, h0wp, h0wt, h0vis⟩ := hrw pos0 (le_refl pos0)
      have h0pc_v : (blockRun B x cfg (t0 + pos0)).pc.1 = 4 := congrArg Fin.val h0pc
      rw [Nat.sub_self, hwp0] at h0wp
      have hat0 : (blockRun B x cfg (t0 + pos0)).workTape tr ((blockRun B x cfg (t0 + pos0)).workPos tr) = symStart N := by
        rw [h0wp, h0wt, (hreg r).1, Function.update_self]; simp [encRegTape]
      have htr : B.trans ⟨(blockRun B x cfg (t0 + pos0)).pc.1, by omega⟩ (blockRun B x cfg (t0 + pos0)).qN
          x[(blockRun B x cfg (t0 + pos0)).inputPos]?
          (fun i => (blockRun B x cfg (t0 + pos0)).workTape i ((blockRun B x cfg (t0 + pos0)).workPos i)) =
          singleTapeAction ⟨5, by omega⟩ (blockRun B x cfg (t0 + pos0)).qN
            (fun i => (blockRun B x cfg (t0 + pos0)).workTape i ((blockRun B x cfg (t0 + pos0)).workPos i))
            tr (symStart N) .stay := by
        rw [show (⟨(blockRun B x cfg (t0 + pos0)).pc.1, by omega⟩ : Fin B.states) = ⟨4, by omega⟩ from Fin.ext h0pc_v]
        have hcur := hat0
        change (if (blockRun B x cfg (t0 + pos0)).workTape tr ((blockRun B x cfg (t0 + pos0)).workPos tr) = symStart N then
          singleTapeAction ⟨5, by omega⟩ (blockRun B x cfg (t0 + pos0)).qN
            (fun i => (blockRun B x cfg (t0 + pos0)).workTape i ((blockRun B x cfg (t0 + pos0)).workPos i))
            tr ((blockRun B x cfg (t0 + pos0)).workTape tr ((blockRun B x cfg (t0 + pos0)).workPos tr)) .stay else _) = _
        rw [if_pos hcur, hcur]; rfl
      have h1 := singleTapeStep_eq B x (blockRun B x cfg (t0 + pos0)) (by omega) _ tr (symStart N) .stay htr
      refine ⟨t0 + pos0 + 1, by rw [blockRun, h1]; rfl, ?_⟩
      rw [blockRun, h1, h0q, h0in, h0out, h0wp, h0wt]
      have htu : Function.update (encRegTape N w) 0 (symStart N) = encRegTape N w := by
        funext p; by_cases hp : p = 0 <;> simp [hp, encRegTape]
      simp only [Move.apply, Function.update_self, Function.update_idem, Function.update_eq_self]
      refine ⟨hq, hin, hout, ?_, ?_, ?_, Finset.union_subset h0vis
        (stay_image_subset_id cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ M)⟩
      · intro r'
        by_cases hr' : r' = r
        · subst hr'; simp [tr, (hreg r').1, htu]
        · have hne_t : regTape (N := N) r' ≠ tr := fun h => hr' (regTape_inj h)
          simp [hr', hne_t, hreg r']
      · intro b i
        have hne_t : bankTapeIdx (R := R) b i ≠ tr := (regTape_ne_bank r b i).symm
        simp [hne_t, hbank b i]
      · intro r'
        by_cases hr' : r' = r
        · subst hr'; simp only [Function.update_self]; have := hmax r'; omega
        · simp [hr', hmax r']
    by_cases htop : k + 1 = bitLen v
    · have hbl_w : bitLen w = k := by
        have hle_k : bitLen w ≤ k := by
          by_contra hgt
          have heq_w : bitLen w = k + 1 := by omega
          have hw_ne0 : w ≠ 0 := by intro h0; simp [bitLen, h0] at heq_w
          have hlog_w : Nat.log2 w = k := by simp [bitLen, hw_ne0] at heq_w; omega
          have hlo : 2 ^ k ≤ w := hlog_w ▸ Nat.log2_self_le hw_ne0
          have hhi : w < 2 ^ (k + 1) := by
            have := Nat.lt_log2_self (n := w); rw [hlog_w] at this; exact this
          have hdiv1 : w / 2 ^ k = 1 := by
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            have hp : 0 < 2 ^ k := Nat.two_pow_pos k
            exact Nat.div_eq_of_lt_le (by omega) (by omega)
          have htb : w.testBit k = true := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1]; rfl
          rw [hk_false] at htb; cases htb
        omega
      have hsym_top : tapeMid (k + 2) = symBlank N := by
        have h1 : k + 2 ≠ 1 + k := by omega
        have h3 : ¬ (k + 1 < bitLen v) := by omega
        simp [tapeMid, h1, tapeAt, encRegTape, h3]
      have hstep2 : blockRun B x cfg (1 + k + 1 + 1) =
          { pc := ⟨3, by omega⟩
            qN := cfg.qN
            inputPos := cfg.inputPos
            workPos := Function.update cfg.workPos tr (k + 1)
            workTape := Function.update cfg.workTape tr tapeMid
            output := cfg.output
            visited := (blockRun B x cfg (1 + k + 1)).visited ∪
              Finset.univ.image fun i => (i, Function.update cfg.workPos tr (k + 1) i) } := by
        rw [blockRun]
        have hpc2 : (blockRun B x cfg (1 + k + 1)).pc.1 = 2 := by rw [hstep_mid]
        have htr : B.trans ⟨(blockRun B x cfg (1 + k + 1)).pc.1, by omega⟩
            (blockRun B x cfg (1 + k + 1)).qN x[(blockRun B x cfg (1 + k + 1)).inputPos]?
            (fun i => (blockRun B x cfg (1 + k + 1)).workTape i ((blockRun B x cfg (1 + k + 1)).workPos i)) =
            singleTapeAction ⟨3, by omega⟩ (blockRun B x cfg (1 + k + 1)).qN
              (fun i => (blockRun B x cfg (1 + k + 1)).workTape i ((blockRun B x cfg (1 + k + 1)).workPos i))
              tr (symBlank N) .left := by
          rw [show (⟨(blockRun B x cfg (1 + k + 1)).pc.1, by omega⟩ : Fin B.states) = ⟨2, by omega⟩ from Fin.ext hpc2]
          have hcur2 : (blockRun B x cfg (1 + k + 1)).workTape tr ((blockRun B x cfg (1 + k + 1)).workPos tr) = symBlank N := by
            rw [hstep_mid]; simp [Function.update_self, hsym_top]
          change (if (blockRun B x cfg (1 + k + 1)).workTape tr ((blockRun B x cfg (1 + k + 1)).workPos tr) = symBlank N then
            singleTapeAction ⟨3, by omega⟩ (blockRun B x cfg (1 + k + 1)).qN
              (fun i => (blockRun B x cfg (1 + k + 1)).workTape i ((blockRun B x cfg (1 + k + 1)).workPos i))
              tr ((blockRun B x cfg (1 + k + 1)).workTape tr ((blockRun B x cfg (1 + k + 1)).workPos tr)) .left else _) = _
          rw [if_pos hcur2, hcur2]; rfl
        have h1 := singleTapeStep_eq B x (blockRun B x cfg (1 + k + 1)) (by omega) _ tr (symBlank N) .left htr
        rw [h1, hstep_mid]
        have htu : Function.update tapeMid (k + 2) (symBlank N) = tapeMid := by
          funext p; by_cases hp : p = k + 2 <;> simp [hp, hsym_top]
        simp [Move.apply, htu, Function.update_idem]
      have hfinal_tape : Function.update tapeMid (k + 1) (symBlank N) = encRegTape N w := by
        funext p
        by_cases hp0 : p = 0
        · subst hp0
          have h2 : (0 : ℕ) ≠ 1 + k := by omega
          simp [tapeMid, h2, tapeAt, encRegTape]
        · by_cases hpk : p = k + 1
          · subst hpk
            have hge : ¬ (k < bitLen w) := by omega
            simp [Function.update_self, encRegTape, hge]
          · simp only [Function.update_of_ne hpk, tapeMid, Function.update_of_ne (show p ≠ 1 + k by omega), tapeAt]
            by_cases hlt : p - 1 < k
            · have h1 : 1 ≤ p ∧ p ≤ k := by omega
              have h2 : p - 1 < bitLen w := by omega
              simp [h1, encRegTape, hp0, h2, hk_lo (p - 1) hlt]
            · have h1 : ¬ (1 ≤ p ∧ p ≤ k) := by omega
              have h2 : ¬ (p - 1 < bitLen v) := by omega
              have h3 : ¬ (p - 1 < bitLen w) := by omega
              simp [h1, encRegTape, hp0, h2, h3]
      have hstep3 : blockRun B x cfg (1 + k + 1 + 1 + 1) =
          { pc := ⟨4, by omega⟩
            qN := cfg.qN
            inputPos := cfg.inputPos
            workPos := Function.update cfg.workPos tr k
            workTape := Function.update cfg.workTape tr (encRegTape N w)
            output := cfg.output
            visited := (blockRun B x cfg (1 + k + 1 + 1)).visited ∪
              Finset.univ.image fun i => (i, Function.update cfg.workPos tr k i) } := by
        rw [blockRun]
        have hpc3 : (blockRun B x cfg (1 + k + 1 + 1)).pc.1 = 3 := by rw [hstep2]
        have htr : B.trans ⟨(blockRun B x cfg (1 + k + 1 + 1)).pc.1, by omega⟩
            (blockRun B x cfg (1 + k + 1 + 1)).qN x[(blockRun B x cfg (1 + k + 1 + 1)).inputPos]?
            (fun i => (blockRun B x cfg (1 + k + 1 + 1)).workTape i ((blockRun B x cfg (1 + k + 1 + 1)).workPos i)) =
            singleTapeAction ⟨4, by omega⟩ (blockRun B x cfg (1 + k + 1 + 1)).qN
              (fun i => (blockRun B x cfg (1 + k + 1 + 1)).workTape i ((blockRun B x cfg (1 + k + 1 + 1)).workPos i))
              tr (symBlank N) .left := by
          rw [show (⟨(blockRun B x cfg (1 + k + 1 + 1)).pc.1, by omega⟩ : Fin B.states) = ⟨3, by omega⟩ from Fin.ext hpc3]
          rfl
        have h1 := singleTapeStep_eq B x (blockRun B x cfg (1 + k + 1 + 1)) (by omega) _ tr (symBlank N) .left htr
        rw [h1, hstep2]
        simp [Move.apply, hfinal_tape, Function.update_idem]
      have hvis2 : (blockRun B x cfg (1 + k + 1 + 1)).visited ⊆ VisBound := by
        rw [hstep2]
        exact Finset.union_subset hvis_mid
          (stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r (k + 1) M (by omega))
      have hvis3 : (blockRun B x cfg (1 + k + 1 + 1 + 1)).visited ⊆ VisBound := by
        rw [hstep3]
        exact Finset.union_subset hvis2
          (stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r k M (by omega))
      exact hrewind_all (1 + k + 1 + 1 + 1) k (by omega)
        (by rw [hstep3]) (by rw [hstep3]) (by rw [hstep3]) (by rw [hstep3])
        (by rw [hstep3]) (by rw [hstep3]) hvis3
    · have hbl_w : bitLen w = bitLen v := by omega
      have hsym_ne : tapeMid (k + 2) ≠ symBlank N := by
        have h1 : k + 2 ≠ 1 + k := by omega
        have h2 : ¬ (1 ≤ k + 2 ∧ k + 2 ≤ k) := by omega
        have h3 : k + 2 - 1 < bitLen v := by omega
        simp only [tapeMid, Function.update_of_ne h1, tapeAt, h2, ↓reduceIte, encRegTape,
          show k + 2 ≠ 0 by omega, h3]
        split_ifs
        · exact hne.2.2.1.symm
        · exact hne.2.1.symm
      have hfinal_tape : tapeMid = encRegTape N w := by
        funext p
        by_cases hp0 : p = 0
        · subst hp0
          have h2 : (0 : ℕ) ≠ 1 + k := by omega
          simp [tapeMid, h2, tapeAt, encRegTape]
        · by_cases hpk : p = 1 + k
          · subst hpk
            have hlt : k < bitLen w := by omega
            simp [tapeMid, Function.update_self, encRegTape, hlt, hk_false]
          · simp only [tapeMid, Function.update_of_ne hpk, tapeAt]
            by_cases hlt : p - 1 < k
            · have h1 : 1 ≤ p ∧ p ≤ k := by omega
              have h2 : p - 1 < bitLen w := by omega
              simp [h1, encRegTape, hp0, h2, hk_lo (p - 1) hlt]
            · have h1 : ¬ (1 ≤ p ∧ p ≤ k) := by omega
              have hgt : p - 1 > k := by omega
              simp only [h1, ↓reduceIte, encRegTape, hp0, hbl_w, hbits.2.2 (p - 1) hgt]
      have hstep2 : blockRun B x cfg (1 + k + 1 + 1) =
          { pc := ⟨4, by omega⟩
            qN := cfg.qN
            inputPos := cfg.inputPos
            workPos := Function.update cfg.workPos tr (k + 1)
            workTape := Function.update cfg.workTape tr (encRegTape N w)
            output := cfg.output
            visited := (blockRun B x cfg (1 + k + 1)).visited ∪
              Finset.univ.image fun i => (i, Function.update cfg.workPos tr (k + 1) i) } := by
        rw [blockRun]
        have hpc2 : (blockRun B x cfg (1 + k + 1)).pc.1 = 2 := by rw [hstep_mid]
        have htr : B.trans ⟨(blockRun B x cfg (1 + k + 1)).pc.1, by omega⟩
            (blockRun B x cfg (1 + k + 1)).qN x[(blockRun B x cfg (1 + k + 1)).inputPos]?
            (fun i => (blockRun B x cfg (1 + k + 1)).workTape i ((blockRun B x cfg (1 + k + 1)).workPos i)) =
            singleTapeAction ⟨4, by omega⟩ (blockRun B x cfg (1 + k + 1)).qN
              (fun i => (blockRun B x cfg (1 + k + 1)).workTape i ((blockRun B x cfg (1 + k + 1)).workPos i))
              tr (tapeMid (k + 2)) .left := by
          rw [show (⟨(blockRun B x cfg (1 + k + 1)).pc.1, by omega⟩ : Fin B.states) = ⟨2, by omega⟩ from Fin.ext hpc2]
          have hcur2 : (blockRun B x cfg (1 + k + 1)).workTape tr ((blockRun B x cfg (1 + k + 1)).workPos tr) = tapeMid (k + 2) := by
            rw [hstep_mid]; simp [Function.update_self]
          change (if (blockRun B x cfg (1 + k + 1)).workTape tr ((blockRun B x cfg (1 + k + 1)).workPos tr) = symBlank N then _ else
            singleTapeAction ⟨4, by omega⟩ (blockRun B x cfg (1 + k + 1)).qN
              (fun i => (blockRun B x cfg (1 + k + 1)).workTape i ((blockRun B x cfg (1 + k + 1)).workPos i))
              tr ((blockRun B x cfg (1 + k + 1)).workTape tr ((blockRun B x cfg (1 + k + 1)).workPos tr)) .left) = _
          rw [if_neg (hcur2 ▸ hsym_ne), hcur2]; rfl
        have h1 := singleTapeStep_eq B x (blockRun B x cfg (1 + k + 1)) (by omega) _ tr _ .left htr
        rw [h1, hstep_mid]
        simp [Move.apply, hfinal_tape, Function.update_idem]
      have hvis2 : (blockRun B x cfg (1 + k + 1 + 1)).visited ⊆ VisBound := by
        rw [hstep2]
        exact Finset.union_subset hvis_mid
          (stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r (k + 1) M (by omega))
      exact hrewind_all (1 + k + 1 + 1) (k + 1) (le_refl _)
        (by rw [hstep2]) (by rw [hstep2]) (by rw [hstep2]) (by rw [hstep2])
        (by rw [hstep2]) (by rw [hstep2]) hvis2

private lemma decodeBranch_branchCode (mv : Move) (ob : Option Bool) (h : Bool) :
    decodeBranch (branchCode mv ob h) = (mv, ob, h) := by
  cases mv <;> (cases ob with | none => cases h <;> rfl | some bb => cases bb <;> cases h <;> rfl)

private lemma branchOffset_mono {R : ℕ} (N : Machine) (rInPos rOut rHalt : Fin R) {a b : ℕ} (hab : a ≤ b) :
    branchOffset N rInPos rOut rHalt a ≤ branchOffset N rInPos rOut rHalt b := by
  induction hab with
  | refl => exact le_refl _
  | step _ ih => simp only [branchOffset]; omega

private lemma dispatchBranches_eq {R : ℕ} (N : Machine) (rInPos rOut rHalt : Fin R)
    (total : ℕ) (htot : total = branchOffset N rInPos rOut rHalt 18)
    (m : ℕ) (hm : m ≤ 18) (k : Fin 18) (hkm : k.1 < m)
    (s : Fin (branchBlock N rInPos rOut rHalt k).states) (qN : Fin N.stateCount)
    (inSym : Option Bool) (syms : Fin (R + 2 * N.workTapes) → Fin (N.symbolCount + 3))
    (hoff : branchOffset N rInPos rOut rHalt k.1 + (branchBlock N rInPos rOut rHalt k).states ≤ total) :
    dispatchBranches N rInPos rOut rHalt total htot m
      ⟨branchOffset N rInPos rOut rHalt k.1 + s.1, by omega⟩ qN inSym syms =
    shiftAction (branchOffset N rInPos rOut rHalt k.1) ⟨total, by omega⟩ hoff
      ((branchBlock N rInPos rOut rHalt k).trans s qN inSym syms) := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold dispatchBranches
    by_cases hlt : k.1 < m
    · have hlt_off : branchOffset N rInPos rOut rHalt k.1 + s.1 < branchOffset N rInPos rOut rHalt m := by
        have hstep : branchOffset N rInPos rOut rHalt (k.1 + 1) =
            branchOffset N rInPos rOut rHalt k.1 + (branchBlock N rInPos rOut rHalt k).states := by
          simp [branchOffset, k.2]
        have hle := branchOffset_mono N rInPos rOut rHalt (show k.1 + 1 ≤ m by omega)
        have := s.2; omega
      rw [dif_pos hlt_off]
      exact ih (by omega) hlt
    · have heq : k.1 = m := by omega
      have hnotlt : ¬ (branchOffset N rInPos rOut rHalt k.1 + s.1 < branchOffset N rInPos rOut rHalt m) := by
        rw [heq]; omega
      rw [dif_neg hnotlt, dif_pos (by omega : m < 18)]
      have hmk : m = k.1 := heq.symm
      subst hmk
      simp only [Nat.add_sub_cancel_left, dif_pos s.2]

private lemma compileSeq_sound {R : ℕ} {N : Machine} (B1 B2 : Block R N) (x : List Bool)
    (s1 s2 s3 : AbsState R N)
    (h1 : ∀ cfg : BlockConfig R N B1.states, cfg.pc = ⟨0, by omega⟩ → RegOk cfg s1 →
      ∃ t, (blockRun B1 x cfg t).pc.1 = B1.states ∧ RegOk (blockRun B1 x cfg t) s2)
    (h2 : ∀ cfg : BlockConfig R N B2.states, cfg.pc = ⟨0, by omega⟩ → RegOk cfg s2 →
      ∃ t, (blockRun B2 x cfg t).pc.1 = B2.states ∧ RegOk (blockRun B2 x cfg t) s3) :
    ∀ cfg : BlockConfig R N (compileSeq B1 B2).states, cfg.pc = ⟨0, by omega⟩ → RegOk cfg s1 →
      ∃ t, (blockRun (compileSeq B1 B2) x cfg t).pc.1 = (compileSeq B1 B2).states ∧
        RegOk (blockRun (compileSeq B1 B2) x cfg t) s3 := by
  intro cfg hpc hok1
  let cfg1 : BlockConfig R N B1.states :=
    { pc := ⟨0, by omega⟩, qN := cfg.qN, inputPos := cfg.inputPos, workPos := cfg.workPos,
      workTape := cfg.workTape, output := cfg.output, visited := cfg.visited }
  obtain ⟨t1_raw, ht1_done, hok2_raw⟩ := h1 cfg1 rfl hok1
  obtain ⟨t1, _, ht1_eq, ht1_str, ht1_cfg⟩ := blockRun_first_exit B1 x cfg1 t1_raw ht1_done
  have hemb1 := blockRun_embed B1 (compileSeq B1 B2) x 0 ⟨B1.states, by simp [compileSeq]⟩
    (by simp [compileSeq])
    (fun s qN inSym syms => by simp only [compileSeq, Nat.zero_add, dif_pos s.2])
    cfg1 t1 ht1_eq ht1_str cfg
    (by by_cases h : 0 < B1.states
        · rw [dif_pos h]; exact hpc
        · rw [dif_neg h]; apply Fin.ext; rw [hpc]; dsimp only; omega)
    rfl rfl rfl rfl rfl rfl
  obtain ⟨e1pc, e1q, e1in, e1wp, e1wt, e1out, e1vis⟩ := hemb1
  let mid := blockRun (compileSeq B1 B2) x cfg t1
  let cfg2 : BlockConfig R N B2.states :=
    { pc := ⟨0, by omega⟩, qN := mid.qN, inputPos := mid.inputPos, workPos := mid.workPos,
      workTape := mid.workTape, output := mid.output, visited := mid.visited }
  have hok2 : RegOk cfg2 s2 := by
    rw [← ht1_cfg] at hok2_raw
    rcases hok2_raw with ⟨a, b, c, d, e, f, g⟩
    exact ⟨e1q.trans a, e1in.trans b, e1out.trans c, by rw [e1wp, e1wt]; exact d,
      by rw [e1wp, e1wt]; exact e, f, by rw [e1vis]; exact g⟩
  obtain ⟨t2_raw, ht2_done, hok3_raw⟩ := h2 cfg2 rfl hok2
  obtain ⟨t2, _, ht2_eq, ht2_str, ht2_cfg⟩ := blockRun_first_exit B2 x cfg2 t2_raw ht2_done
  have hemb2 := blockRun_embed B2 (compileSeq B1 B2) x B1.states
    ⟨B1.states + B2.states, by simp [compileSeq]⟩ (by simp [compileSeq])
    (fun s qN inSym syms => by
      simp only [compileSeq, dif_neg (by omega : ¬ (B1.states + s.1 < B1.states)), Nat.add_sub_cancel_left])
    cfg2 t2 ht2_eq ht2_str mid
    (by by_cases h : 0 < B2.states
        · rw [dif_pos h]; exact e1pc
        · rw [dif_neg h]; apply Fin.ext; rw [e1pc]; dsimp only; omega)
    rfl rfl rfl rfl rfl rfl
  obtain ⟨e2pc, e2q, e2in, e2wp, e2wt, e2out, e2vis⟩ := hemb2
  refine ⟨t1 + t2, ?_, ?_⟩
  · rw [blockRun_add, e2pc]; rfl
  · rw [blockRun_add]
    rw [← ht2_cfg] at hok3_raw
    rcases hok3_raw with ⟨a, b, c, d, e, f, g⟩
    exact ⟨e2q.trans a, e2in.trans b, e2out.trans c, by rw [e2wp, e2wt]; exact d,
      by rw [e2wp, e2wt]; exact e, f, by rw [e2vis]; exact g⟩

private lemma compileStepNPost_sound {R : ℕ} (N : Machine) (x : List Bool)
    (rInPos rOut rHalt : Fin R) (mv : Move) (ob : Option Bool) (h : Bool)
    (s : AbsState R N) (cfg : BlockConfig R N (compileStepNPost N rInPos rOut rHalt mv ob h).states)
    (hpc : cfg.pc = ⟨0, by omega⟩) (hok : RegOk cfg s) :
    let newInPos := mv.apply (s.regs rInPos)
    let r1 := Function.update s.regs rInPos newInPos
    let r2 := Function.update r1 rOut (r1 rOut + optBoolCode ob)
    let r3 := Function.update r2 rHalt (r2 rHalt + if h then 1 else 0)
    ∃ t, (blockRun (compileStepNPost N rInPos rOut rHalt mv ob h) x cfg t).pc.1 =
        (compileStepNPost N rInPos rOut rHalt mv ob h).states ∧
      RegOk (blockRun (compileStepNPost N rInPos rOut rHalt mv ob h) x cfg t)
        { s with
          regs := r3
          maxReg := max (max (max s.maxReg newInPos) (r1 rOut + optBoolCode ob))
                        (r2 rHalt + if h then 1 else 0) } := by
  let newInPos := mv.apply (s.regs rInPos)
  let r1 := Function.update s.regs rInPos newInPos
  let s1 : AbsState R N := { s with regs := r1, maxReg := max s.maxReg newInPos }
  let r2 := Function.update r1 rOut (r1 rOut + optBoolCode ob)
  let s2 : AbsState R N := { s1 with regs := r2, maxReg := max s1.maxReg (r1 rOut + optBoolCode ob) }
  let r3 := Function.update r2 rHalt (r2 rHalt + if h then 1 else 0)
  let s3 : AbsState R N := { s2 with regs := r3, maxReg := max s2.maxReg (r2 rHalt + if h then 1 else 0) }
  dsimp only [compileStepNPost] at cfg hpc ⊢
  refine compileSeq_sound _ _ x s s1 s3 ?_ (compileSeq_sound _ _ x s1 s2 s3 ?_ ?_) cfg hpc hok
  · cases mv with
    | left =>
      intro c hc hokc
      obtain ⟨t, ht, hr⟩ := compileDec_sound N x rInPos s c hc hokc
      refine ⟨t, ht, ?_⟩
      have hmx : max s.maxReg (s.regs rInPos - 1) = s.maxReg :=
        max_eq_left ((Nat.sub_le _ _).trans (hokc.2.2.2.2.2.1 rInPos))
      simpa [s1, r1, newInPos, Move.apply, hmx] using hr
    | stay =>
      intro c hc hokc
      refine ⟨0, by rw [blockRun, hc]; rfl, ?_⟩
      have hmx : max s.maxReg (s.regs rInPos) = s.maxReg := max_eq_left (hokc.2.2.2.2.2.1 rInPos)
      have hupd : Function.update s.regs rInPos (s.regs rInPos) = s.regs := Function.update_eq_self rInPos s.regs
      simpa [blockRun, s1, r1, newInPos, Move.apply, hmx, hupd] using hokc
    | right =>
      intro c hc hokc
      exact compileInc_sound N x rInPos s c hc hokc
  · cases ob with
    | none =>
      intro c hc hokc
      refine ⟨0, by rw [blockRun, hc]; rfl, ?_⟩
      have hmx : max s1.maxReg (r1 rOut) = s1.maxReg := max_eq_left (hokc.2.2.2.2.2.1 rOut)
      have hupd : Function.update r1 rOut (r1 rOut) = r1 := Function.update_eq_self rOut r1
      have hs2eq : s2 = s1 := by
        change { s1 with regs := Function.update r1 rOut (r1 rOut + 0), maxReg := max s1.maxReg (r1 rOut + 0) } = s1
        simp only [Nat.add_zero, hupd, hmx]; rfl
      rw [blockRun, hs2eq]; exact hokc
    | some b =>
      cases b with
      | false =>
        intro c hc hokc
        simpa [s2, r2, optBoolCode] using compileInc_sound N x rOut s1 c hc hokc
      | true =>
        intro c hc hokc
        let s1a : AbsState R N :=
          { s1 with regs := Function.update r1 rOut (r1 rOut + 1), maxReg := max s1.maxReg (r1 rOut + 1) }
        have hstep := compileSeq_sound (compileInc N rOut) (compileInc N rOut) x s1 s1a s2
          (fun c1 hc1 hok1 => compileInc_sound N x rOut s1 c1 hc1 hok1)
          (fun c2 hc2 hok2 => by
            obtain ⟨t, ht, hr⟩ := compileInc_sound N x rOut s1a c2 hc2 hok2
            refine ⟨t, ht, ?_⟩
            have heq : ({ s1a with
                regs := Function.update s1a.regs rOut (s1a.regs rOut + 1)
                maxReg := max s1a.maxReg (s1a.regs rOut + 1) } : AbsState R N) = s2 := by
              simp only [s1a, s2, r2, optBoolCode, Function.update_self, Function.update_idem, Nat.add_assoc]
              congr 1; omega
            rwa [heq] at hr)
        exact hstep c hc hokc
  · cases h with
    | false =>
      intro c hc hokc
      refine ⟨0, by rw [blockRun, hc]; rfl, ?_⟩
      have hmx : max s2.maxReg (r2 rHalt) = s2.maxReg := max_eq_left (hokc.2.2.2.2.2.1 rHalt)
      have hupd : Function.update r2 rHalt (r2 rHalt) = r2 := Function.update_eq_self rHalt r2
      have hs3eq : s3 = s2 := by
        change { s2 with regs := Function.update r2 rHalt (r2 rHalt + 0), maxReg := max s2.maxReg (r2 rHalt + 0) } = s2
        simp only [Nat.add_zero, hupd, hmx]; rfl
      rw [blockRun, hs3eq]; exact hokc
    | true =>
      intro c hc hokc
      simpa [s3, r3] using compileInc_sound N x rHalt s2 c hc hokc

private lemma twoStepZeroTest {R : ℕ} {N : Machine} (B : Block R N) (x : List Bool)
    (r : Fin R) (pcZero pcPos : Fin (B.states + 1)) (hS : 2 ≤ B.states)
    (h0 : ∀ qN inSym syms, B.trans ⟨0, by omega⟩ qN inSym syms =
      singleTapeAction ⟨1, by omega⟩ qN syms (regTape r) (syms (regTape r)) .right)
    (h1 : ∀ qN inSym syms, B.trans ⟨1, by omega⟩ qN inSym syms =
      if syms (regTape r) = symBlank N then
        singleTapeAction pcZero qN syms (regTape r) (syms (regTape r)) .left
      else
        singleTapeAction pcPos qN syms (regTape r) (syms (regTape r)) .left)
    (s : AbsState R N) (cfg : BlockConfig R N B.states)
    (hpc : cfg.pc = ⟨0, by omega⟩) (hok : RegOk cfg s) :
    let c2 := blockRun B x cfg 2
    c2.pc = (if s.regs r = 0 then pcZero else pcPos) ∧
    c2.qN = cfg.qN ∧ c2.inputPos = cfg.inputPos ∧
    c2.workPos = cfg.workPos ∧ c2.workTape = cfg.workTape ∧ c2.output = cfg.output ∧
    RegOk c2 s := by
  obtain ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ := hok
  set tr := regTape (N := N) r
  have hpc_v : cfg.pc.1 = 0 := congrArg Fin.val hpc
  have hwp0 : Function.update cfg.workPos tr 0 = cfg.workPos := by
    funext i; by_cases hi : i = tr
    · subst hi; simp [tr, (hreg r).1]
    · simp [hi]
  have hst0 : blockRun B x cfg 1 =
      { cfg with
        pc := ⟨1, by omega⟩
        workPos := Function.update cfg.workPos tr 1
        visited := cfg.visited ∪ Finset.univ.image fun i => (i, Function.update cfg.workPos tr 1 i) } := by
    rw [blockRun, blockRun]
    have htr0 : B.trans ⟨cfg.pc.1, by omega⟩ cfg.qN x[cfg.inputPos]?
        (fun i => cfg.workTape i (cfg.workPos i)) =
        singleTapeAction ⟨1, by omega⟩ cfg.qN (fun i => cfg.workTape i (cfg.workPos i))
          tr (cfg.workTape tr (cfg.workPos tr)) .right := by
      have : (⟨cfg.pc.1, by omega⟩ : Fin B.states) = ⟨0, by omega⟩ := Fin.ext hpc_v
      rw [this]; exact h0 _ _ _
    have hstep1 := singleTapeStep_eq B x cfg (by omega) _ tr _ .right htr0
    rw [hstep1, (hreg r).1]
    simp [Move.apply]
  have hsym_iff : cfg.workTape tr 1 = symBlank N ↔ s.regs r = 0 := by
    rw [(hreg r).2]
    constructor
    · intro hb
      by_contra hne0
      have hbl : 0 < bitLen (s.regs r) := by simp [bitLen, hne0]
      simp only [encRegTape, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show 1 - 1 < bitLen (s.regs r) by omega] at hb
      have hne := sym_ne N
      split_ifs at hb
      · exact hne.2.2.1 hb.symm
      · exact hne.2.1 hb.symm
    · intro hz; simp [encRegTape, hz, bitLen]
  have hst1 : blockRun B x cfg 2 =
      { cfg with
        pc := if s.regs r = 0 then pcZero else pcPos
        visited := (blockRun B x cfg 1).visited ∪ Finset.univ.image fun i => (i, cfg.workPos i) } := by
    rw [blockRun]
    have hpc1_v : (blockRun B x cfg 1).pc.1 = 1 := by rw [hst0]
    have htr1 : B.trans ⟨(blockRun B x cfg 1).pc.1, by omega⟩
        (blockRun B x cfg 1).qN x[(blockRun B x cfg 1).inputPos]?
        (fun i => (blockRun B x cfg 1).workTape i ((blockRun B x cfg 1).workPos i)) =
        singleTapeAction (if s.regs r = 0 then pcZero else pcPos) (blockRun B x cfg 1).qN
          (fun i => (blockRun B x cfg 1).workTape i ((blockRun B x cfg 1).workPos i))
          tr ((blockRun B x cfg 1).workTape tr ((blockRun B x cfg 1).workPos tr)) .left := by
      have hfin : (⟨(blockRun B x cfg 1).pc.1, by omega⟩ : Fin B.states) = ⟨1, by omega⟩ := Fin.ext hpc1_v
      rw [hfin, h1]
      have hcur : (blockRun B x cfg 1).workTape tr ((blockRun B x cfg 1).workPos tr) = cfg.workTape tr 1 := by
        rw [hst0]; simp [Function.update_self]
      rw [hcur]
      by_cases hz : s.regs r = 0
      · rw [if_pos (hsym_iff.mpr hz), if_pos hz]
      · rw [if_neg (mt hsym_iff.mp hz), if_neg hz]
    have hstep2 := singleTapeStep_eq B x (blockRun B x cfg 1) (by omega) _ tr _ .left htr1
    rw [hstep2, hst0]
    simp [Move.apply, hwp0, Function.update_idem]
  have hvis2 : (blockRun B x cfg 2).visited ⊆
      regCells R N (bitLen s.maxReg + 2) ∪ embBankVis 0 (s.bankVis 0) ∪ embBankVis 1 (s.bankVis 1) := by
    rw [hst1, hst0]
    exact Finset.union_subset
      (Finset.union_subset hvis (stay_image_subset cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ r 1 _ (by omega)))
      (stay_image_subset_id cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ _)
  refine ⟨by rw [hst1], by rw [hst1], by rw [hst1], by rw [hst1], by rw [hst1], by rw [hst1], ?_⟩
  exact ⟨by rw [hst1]; exact hq, by rw [hst1]; exact hin, by rw [hst1]; exact hout,
    by rw [hst1]; exact hreg, by rw [hst1]; exact hbank, hmax, hvis2⟩

private lemma shiftAction_shiftAction {R : ℕ} {N : Machine} {k m n : ℕ}
    (off1 : ℕ) (exit1 : Fin (m + 1)) (h1 : off1 + k ≤ m)
    (off2 : ℕ) (exit2 : Fin (n + 1)) (h2 : off2 + m ≤ n)
    (h12 : off2 + off1 + k ≤ n) (heq : exit1.1 = m)
    (a : BlockAction R N k) :
    shiftAction off2 exit2 h2 (shiftAction off1 exit1 h1 a) =
      shiftAction (off2 + off1) exit2 h12 a := by
  unfold shiftAction
  congr 1
  by_cases hlt : a.nextPC.1 < k
  · simp only [hlt, ↓reduceDIte]
    rw [dif_pos (by omega)]
    apply Fin.ext; dsimp only; omega
  · simp only [hlt, ↓reduceDIte]
    rw [dif_neg (by rw [heq]; omega)]

private lemma compileStepN_trans_branch {R : ℕ} (N : Machine) (bank : Fin 2)
    (rInLt rInPos rOut rHalt : Fin R) (k : Fin 18)
    (st : Fin (branchBlock N rInPos rOut rHalt k).states)
    (qN : Fin N.stateCount) (inSym : Option Bool)
    (syms : Fin (R + 2 * N.workTapes) → Fin (N.symbolCount + 3))
    (hoff_le : branchOffset N rInPos rOut rHalt k.1 + (branchBlock N rInPos rOut rHalt k).states ≤
      branchOffset N rInPos rOut rHalt 18) :
    (compileStepN N bank rInLt rInPos rOut rHalt).trans
        ⟨4 + branchOffset N rInPos rOut rHalt k.1 + st.1, by have := st.2; simp only [compileStepN]; omega⟩ qN inSym syms =
      shiftAction (4 + branchOffset N rInPos rOut rHalt k.1)
        ⟨4 + branchOffset N rInPos rOut rHalt 18, by simp only [compileStepN]; omega⟩
        (by simp only [compileStepN]; omega)
        ((branchBlock N rInPos rOut rHalt k).trans st qN inSym syms) := by
  have htr : (compileStepN N bank rInLt rInPos rOut rHalt).trans
        ⟨4 + branchOffset N rInPos rOut rHalt k.1 + st.1, by have := st.2; simp only [compileStepN]; omega⟩ qN inSym syms =
      shiftAction 4 ⟨4 + branchOffset N rInPos rOut rHalt 18, by simp only [compileStepN]; omega⟩
        (by simp only [compileStepN]; omega)
        (dispatchBranches N rInPos rOut rHalt (branchOffset N rInPos rOut rHalt 18) rfl 18
          ⟨branchOffset N rInPos rOut rHalt k.1 + st.1, by have := st.2; omega⟩ qN inSym syms) := by
    unfold compileStepN
    dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    have hidx : (⟨4 + branchOffset N rInPos rOut rHalt k.1 + st.1 - 4, by have := st.2; omega⟩ :
          Fin (branchOffset N rInPos rOut rHalt 18)) =
        ⟨branchOffset N rInPos rOut rHalt k.1 + st.1, by have := st.2; omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
  rw [htr]
  rw [dispatchBranches_eq N rInPos rOut rHalt (branchOffset N rInPos rOut rHalt 18) rfl 18 (le_refl 18) k k.2 st qN inSym syms hoff_le]
  exact shiftAction_shiftAction (branchOffset N rInPos rOut rHalt k.1)
    ⟨branchOffset N rInPos rOut rHalt 18, by omega⟩ hoff_le 4
    ⟨4 + branchOffset N rInPos rOut rHalt 18, by simp only [compileStepN]; omega⟩
    (by simp only [compileStepN]; omega)
    (by simp only [compileStepN]; omega) rfl _

private lemma exec_sound {R : ℕ} (N : Machine) (n : ℕ) {stmt : Stmt R} {s1 s2 : AbsState R N}
    (hex : Exec N n stmt s1 s2) :
    ∀ cfg : BlockConfig R N (compileStmt N stmt).states,
      cfg.pc = ⟨0, by omega⟩ → RegOk cfg s1 →
      ∃ t, (blockRun (compileStmt N stmt) (List.replicate n true) cfg t).pc.1 = (compileStmt N stmt).states ∧
        RegOk (blockRun (compileStmt N stmt) (List.replicate n true) cfg t) s2 := by
  set x := List.replicate n true
  induction hex with
  | nop s =>
    intro cfg hpc hok
    exact ⟨0, by rw [blockRun, hpc]; rfl, hok⟩
  | seq _ _ ih1 ih2 =>
    exact compileSeq_sound _ _ x _ _ _ ih1 ih2
  | inc r s =>
    intro cfg hpc hok
    exact compileInc_sound N x r s cfg hpc hok
  | dec r s =>
    intro cfg hpc hok
    exact compileDec_sound N x r s cfg hpc hok
  | emit b s =>
    intro cfg hpc hok
    obtain ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ := hok
    have hpc_v : cfg.pc.1 = 0 := congrArg Fin.val hpc
    refine ⟨1, ?_, ?_⟩
    · simp [blockRun, blockStep, compileStmt, compileEmit, hpc_v, stayAction]
    · simp only [blockRun, blockStep, compileStmt, compileEmit, hpc_v, Nat.zero_lt_one, ↓reduceDIte, stayAction, Option.toList]
      have hwp : (fun t => Move.stay.apply (cfg.workPos t)) = cfg.workPos := by funext t; rfl
      have hwt : (fun t p => if p = cfg.workPos t then cfg.workTape t (cfg.workPos t) else cfg.workTape t p) = cfg.workTape := by
        funext t p; by_cases hp : p = cfg.workPos t <;> simp [hp]
      rw [hwp, hwt]
      exact ⟨hq, hin, by simp [hout], hreg, hbank, hmax,
        Finset.union_subset hvis (stay_image_subset_id cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ _)⟩
  | @ifZero_true r t f s s' hzero _ ih =>
    intro cfg hpc hok
    dsimp only [compileStmt] at cfg hpc ⊢
    let Bt := compileStmt N t
    let Bf := compileStmt N f
    let B := compileIfZero r Bt Bf
    have htest := twoStepZeroTest B x r
      (if hpos : 0 < Bt.states then ⟨2, by simp [B, compileIfZero]; omega⟩ else ⟨2 + Bt.states + Bf.states, by simp [B, compileIfZero]⟩)
      (if hpos : 0 < Bf.states then ⟨2 + Bt.states, by simp [B, compileIfZero]⟩ else ⟨2 + Bt.states + Bf.states, by simp [B, compileIfZero]⟩)
      (by simp [B, compileIfZero]; omega)
      (fun qN inSym syms => by simp [B, compileIfZero])
      (fun qN inSym syms => by dsimp only [B, compileIfZero]; simp only [Nat.one_ne_zero, ↓reduceDIte])
      s cfg hpc hok
    obtain ⟨h2pc, _, _, _, _, _, h2ok⟩ := htest
    rw [if_pos hzero] at h2pc
    let c2 := blockRun B x cfg 2
    let cfgT : BlockConfig R N Bt.states :=
      { pc := ⟨0, by omega⟩, qN := c2.qN, inputPos := c2.inputPos, workPos := c2.workPos,
        workTape := c2.workTape, output := c2.output, visited := c2.visited }
    obtain ⟨tt_raw, htt_done, hok_end⟩ := ih cfgT rfl h2ok
    obtain ⟨tt, _, htt_eq, htt_str, htt_cfg⟩ := blockRun_first_exit Bt x cfgT tt_raw htt_done
    have hemb := blockRun_embed Bt B x 2 ⟨2 + Bt.states + Bf.states, by simp [B, compileIfZero]⟩
      (by simp [B, compileIfZero])
      (fun st qN inSym syms => by
        simp only [B, compileIfZero, show ¬ (2 + st.1 = 0) by omega, show ¬ (2 + st.1 = 1) by omega,
          show 2 + st.1 < 2 + Bt.states by omega, ↓reduceDIte, Nat.add_sub_cancel_left])
      cfgT tt htt_eq htt_str c2
      (by dsimp only [cfgT]; rw [h2pc])
      rfl rfl rfl rfl rfl rfl
    obtain ⟨epc, eq, ein, ewp, ewt, eout, evis⟩ := hemb
    change ∃ t, (blockRun B x cfg t).pc.1 = B.states ∧ RegOk (blockRun B x cfg t) s'
    refine ⟨2 + tt, ?_, ?_⟩
    · rw [blockRun_add, epc]; rfl
    · rw [blockRun_add]; rw [← htt_cfg] at hok_end
      rcases hok_end with ⟨a, b, c, d, e, f, g⟩
      exact ⟨eq.trans a, ein.trans b, eout.trans c, by rw [ewp, ewt]; exact d,
        by rw [ewp, ewt]; exact e, f, by rw [evis]; exact g⟩
  | @ifZero_false r t f s s' hnz _ ih =>
    intro cfg hpc hok
    dsimp only [compileStmt] at cfg hpc ⊢
    let Bt := compileStmt N t
    let Bf := compileStmt N f
    let B := compileIfZero r Bt Bf
    have htest := twoStepZeroTest B x r
      (if hpos : 0 < Bt.states then ⟨2, by simp [B, compileIfZero]; omega⟩ else ⟨2 + Bt.states + Bf.states, by simp [B, compileIfZero]⟩)
      (if hpos : 0 < Bf.states then ⟨2 + Bt.states, by simp [B, compileIfZero]⟩ else ⟨2 + Bt.states + Bf.states, by simp [B, compileIfZero]⟩)
      (by simp [B, compileIfZero]; omega)
      (fun qN inSym syms => by simp [B, compileIfZero])
      (fun qN inSym syms => by dsimp only [B, compileIfZero]; simp only [Nat.one_ne_zero, ↓reduceDIte])
      s cfg hpc hok
    obtain ⟨h2pc, _, _, _, _, _, h2ok⟩ := htest
    rw [if_neg hnz] at h2pc
    let c2 := blockRun B x cfg 2
    let cfgF : BlockConfig R N Bf.states :=
      { pc := ⟨0, by omega⟩, qN := c2.qN, inputPos := c2.inputPos, workPos := c2.workPos,
        workTape := c2.workTape, output := c2.output, visited := c2.visited }
    obtain ⟨tf_raw, htf_done, hok_end⟩ := ih cfgF rfl h2ok
    obtain ⟨tf, _, htf_eq, htf_str, htf_cfg⟩ := blockRun_first_exit Bf x cfgF tf_raw htf_done
    have hemb := blockRun_embed Bf B x (2 + Bt.states) ⟨2 + Bt.states + Bf.states, by simp [B, compileIfZero]⟩
      (by simp [B, compileIfZero])
      (fun st qN inSym syms => by
        simp only [B, compileIfZero, show ¬ (2 + Bt.states + st.1 = 0) by omega,
          show ¬ (2 + Bt.states + st.1 = 1) by omega,
          show ¬ (2 + Bt.states + st.1 < 2 + Bt.states) by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left])
      cfgF tf htf_eq htf_str c2
      (by dsimp only [cfgF]; rw [h2pc]; by_cases h : 0 < Bf.states <;> simp [h])
      rfl rfl rfl rfl rfl rfl
    obtain ⟨epc, eq, ein, ewp, ewt, eout, evis⟩ := hemb
    change ∃ t, (blockRun B x cfg t).pc.1 = B.states ∧ RegOk (blockRun B x cfg t) s'
    refine ⟨2 + tf, ?_, ?_⟩
    · rw [blockRun_add, epc]; rfl
    · rw [blockRun_add]; rw [← htf_cfg] at hok_end
      rcases hok_end with ⟨a, b, c, d, e, f, g⟩
      exact ⟨eq.trans a, ein.trans b, eout.trans c, by rw [ewp, ewt]; exact d,
        by rw [ewp, ewt]; exact e, f, by rw [evis]; exact g⟩
  | @whilePos_zero r body s hzero =>
    intro cfg hpc hok
    dsimp only [compileStmt] at cfg hpc ⊢
    let Bb := compileStmt N body
    let B := compileWhilePos r Bb
    have htest := twoStepZeroTest B x r
      ⟨2 + Bb.states, by simp [B, compileWhilePos]⟩
      (if hpos : 0 < Bb.states then ⟨2, by simp [B, compileWhilePos]⟩ else ⟨0, by simp [B, compileWhilePos]⟩)
      (by simp [B, compileWhilePos])
      (fun qN inSym syms => by simp [B, compileWhilePos])
      (fun qN inSym syms => by dsimp only [B, compileWhilePos]; simp only [Nat.one_ne_zero, ↓reduceDIte])
      s cfg hpc hok
    obtain ⟨h2pc, _, _, _, _, _, h2ok⟩ := htest
    rw [if_pos hzero] at h2pc
    change ∃ t, (blockRun B x cfg t).pc.1 = B.states ∧ RegOk (blockRun B x cfg t) s
    exact ⟨2, by rw [h2pc]; rfl, h2ok⟩
  | @whilePos_pos r body s s1 s2 hnz _ _ ihBody ihLoop =>
    intro cfg hpc hok
    dsimp only [compileStmt] at cfg hpc ⊢
    let Bb := compileStmt N body
    let B := compileWhilePos r Bb
    have htest := twoStepZeroTest B x r
      ⟨2 + Bb.states, by simp [B, compileWhilePos]⟩
      (if hpos : 0 < Bb.states then ⟨2, by simp [B, compileWhilePos]⟩ else ⟨0, by simp [B, compileWhilePos]⟩)
      (by simp [B, compileWhilePos])
      (fun qN inSym syms => by simp [B, compileWhilePos])
      (fun qN inSym syms => by dsimp only [B, compileWhilePos]; simp only [Nat.one_ne_zero, ↓reduceDIte])
      s cfg hpc hok
    obtain ⟨h2pc, _, _, _, _, _, h2ok⟩ := htest
    rw [if_neg hnz] at h2pc
    let c2 := blockRun B x cfg 2
    let cfgB : BlockConfig R N Bb.states :=
      { pc := ⟨0, by omega⟩, qN := c2.qN, inputPos := c2.inputPos, workPos := c2.workPos,
        workTape := c2.workTape, output := c2.output, visited := c2.visited }
    obtain ⟨tb_raw, htb_done, hok1⟩ := ihBody cfgB rfl h2ok
    obtain ⟨tb, _, htb_eq, htb_str, htb_cfg⟩ := blockRun_first_exit Bb x cfgB tb_raw htb_done
    have hemb := blockRun_embed Bb B x 2 ⟨0, by simp [B, compileWhilePos]⟩
      (by simp [B, compileWhilePos])
      (fun st qN inSym syms => by
        simp only [B, compileWhilePos, show ¬ (2 + st.1 = 0) by omega,
          show ¬ (2 + st.1 = 1) by omega, ↓reduceDIte, Nat.add_sub_cancel_left])
      cfgB tb htb_eq htb_str c2
      (by dsimp only [cfgB]; rw [h2pc])
      rfl rfl rfl rfl rfl rfl
    obtain ⟨epc, eq, ein, ewp, ewt, eout, evis⟩ := hemb
    let cLoop := blockRun B x cfg (2 + tb)
    have hcLoop_pc : cLoop.pc = ⟨0, by omega⟩ := by rw [show cLoop = blockRun B x c2 tb from blockRun_add B x cfg 2 tb, epc]
    have hcLoop_ok : RegOk cLoop s1 := by
      rw [show cLoop = blockRun B x c2 tb from blockRun_add B x cfg 2 tb]
      rw [← htb_cfg] at hok1
      rcases hok1 with ⟨a, b, c, d, e, f, g⟩
      exact ⟨eq.trans a, ein.trans b, eout.trans c, by rw [ewp, ewt]; exact d,
        by rw [ewp, ewt]; exact e, f, by rw [evis]; exact g⟩
    obtain ⟨tl, htl_done, hok2⟩ := ihLoop cLoop hcLoop_pc hcLoop_ok
    exact ⟨2 + tb + tl, by rw [blockRun_add]; exact htl_done, by rw [blockRun_add]; exact hok2⟩
  | @readUnaryN r s hin0 =>
    intro cfg hpc hok
    dsimp only [compileStmt] at cfg hpc ⊢
    let Bi := compileInc N r
    let B := compileReadUnaryN N r
    have hloop : ∀ k ≤ n,
        ∃ t, (blockRun B x cfg t).pc = ⟨0, by simp [B, compileReadUnaryN]⟩ ∧
          RegOk (blockRun B x cfg t)
            { s with
              regs := Function.update s.regs r (s.regs r + k)
              inPosM := k
              maxReg := max s.maxReg (s.regs r + k) } := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨0, hpc, ?_⟩
        simp only [blockRun, Nat.add_zero]
        have hupd : Function.update s.regs r (s.regs r) = s.regs := Function.update_eq_self r s.regs
        have hmx : max s.maxReg (s.regs r) = s.maxReg := max_eq_left (hok.2.2.2.2.2.1 r)
        have hseq : ({ s with regs := Function.update s.regs r (s.regs r), inPosM := 0, maxReg := max s.maxReg (s.regs r) } : AbsState R N) = s := by
          rw [hupd, hmx, ← hin0]
        rw [hseq]; exact hok
      | succ k ih =>
        obtain ⟨tk, hk_pc, hk_ok⟩ := ih (by omega)
        let ck := blockRun B x cfg tk
        let sk : AbsState R N :=
          { s with
            regs := Function.update s.regs r (s.regs r + k)
            inPosM := k
            maxReg := max s.maxReg (s.regs r + k) }
        have hxin : x[ck.inputPos]? = some true := by
          rw [hk_ok.2.1]; simp [x, show k < n by omega]
        have hstep1 : blockRun B x cfg (tk + 1) =
            { ck with
              pc := ⟨1, by simp [B, compileReadUnaryN, compileInc]⟩
              inputPos := k + 1
              visited := ck.visited ∪ Finset.univ.image fun i => (i, ck.workPos i) } := by
          change blockStep B x ck = _
          have hlt : ck.pc.1 < B.states := by rw [hk_pc]; simp [B, compileReadUnaryN, compileInc]
          have hck0 : ck.pc.1 = 0 := congrArg Fin.val hk_pc
          have htr0 : B.trans ⟨ck.pc.1, hlt⟩ ck.qN (some true) (fun t => ck.workTape t (ck.workPos t)) =
              stayAction ⟨1, by simp [B, compileReadUnaryN, compileInc]⟩ ck.qN
                (fun t => ck.workTape t (ck.workPos t)) .right none := by
            rw [show (⟨ck.pc.1, hlt⟩ : Fin B.states) = ⟨0, by simp [B, compileReadUnaryN, compileInc]⟩ from Fin.ext hck0]
            rfl
          simp only [blockStep, hlt, ↓reduceDIte, hxin, htr0, stayAction, Option.toList, List.append_nil]
          have hwp : (fun t => Move.stay.apply (ck.workPos t)) = ck.workPos := by funext t; rfl
          have hwt : (fun t p => if p = ck.workPos t then ck.workTape t (ck.workPos t) else ck.workTape t p) = ck.workTape := by
            funext t p; by_cases hp : p = ck.workPos t <;> simp [hp]
          have hck_in : ck.inputPos = k := hk_ok.2.1
          simp [hwt, Move.apply, hck_in]
        let c1 := blockRun B x cfg (tk + 1)
        let sk1 : AbsState R N := { sk with inPosM := k + 1 }
        have hc1_ok : RegOk c1 sk1 := by
          obtain ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ := hk_ok
          change RegOk (blockRun B x cfg (tk + 1)) sk1
          rw [hstep1]
          exact ⟨hq, rfl, hout, hreg, hbank, hmax,
            Finset.union_subset hvis (stay_image_subset_id ck sk ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ _)⟩
        let cfgI : BlockConfig R N Bi.states :=
          { pc := ⟨0, by simp [Bi, compileInc]⟩, qN := c1.qN, inputPos := c1.inputPos, workPos := c1.workPos,
            workTape := c1.workTape, output := c1.output, visited := c1.visited }
        obtain ⟨ti_raw, hti_done, hok_i⟩ := compileInc_sound N x r sk1 cfgI rfl hc1_ok
        obtain ⟨ti, _, hti_eq, hti_str, hti_cfg⟩ := blockRun_first_exit Bi x cfgI ti_raw hti_done
        have hemb := blockRun_embed Bi B x 1 ⟨0, by simp [B, compileReadUnaryN]⟩
          (by simp [B, Bi, compileReadUnaryN])
          (fun st qN inSym syms => by
            simp only [B, compileReadUnaryN, show ¬ (1 + st.1 = 0) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]; rfl)
          cfgI ti hti_eq hti_str c1
          (by dsimp only [cfgI]; rw [dif_pos (by simp [Bi, compileInc])]; exact congrArg BlockConfig.pc hstep1)
          rfl rfl rfl rfl rfl rfl
        obtain ⟨epc, eq, ein, ewp, ewt, eout, evis⟩ := hemb
        refine ⟨tk + 1 + ti, ?_, ?_⟩
        · rw [blockRun_add]; exact epc
        · rw [blockRun_add]
          rw [← hti_cfg] at hok_i
          have hs_eq : ({ sk1 with
              regs := Function.update sk1.regs r (sk1.regs r + 1)
              maxReg := max sk1.maxReg (sk1.regs r + 1) } : AbsState R N) =
            { s with
              regs := Function.update s.regs r (s.regs r + (k + 1))
              inPosM := k + 1
              maxReg := max s.maxReg (s.regs r + (k + 1)) } := by
            simp only [sk1, sk, Function.update_self, Function.update_idem, Nat.add_assoc]
            congr 1; omega
          rw [hs_eq] at hok_i
          rcases hok_i with ⟨a, b, c, d, e, f, g⟩
          exact ⟨eq.trans a, ein.trans b, eout.trans c, by rw [ewp, ewt]; exact d,
            by rw [ewp, ewt]; exact e, f, by rw [evis]; exact g⟩
    obtain ⟨tn, hn_pc, hn_ok⟩ := hloop n (le_refl n)
    let cn := blockRun B x cfg tn
    let sn : AbsState R N :=
      { s with
        regs := Function.update s.regs r (s.regs r + n)
        inPosM := n
        maxReg := max s.maxReg (s.regs r + n) }
    have hxin : x[cn.inputPos]? = none := by
      rw [hn_ok.2.1]; simp [x]
    have hlt : cn.pc.1 < B.states := by rw [hn_pc]; simp [B, compileReadUnaryN, compileInc]
    have hcn0 : cn.pc.1 = 0 := congrArg Fin.val hn_pc
    have htr0 : B.trans ⟨cn.pc.1, hlt⟩ cn.qN none (fun t => cn.workTape t (cn.workPos t)) =
        stayAction ⟨B.states, by omega⟩ cn.qN (fun t => cn.workTape t (cn.workPos t)) .stay none := by
      rw [show (⟨cn.pc.1, hlt⟩ : Fin B.states) = ⟨0, by simp [B, compileReadUnaryN, compileInc]⟩ from Fin.ext hcn0]
      rfl
    change ∃ t, (blockRun B x cfg t).pc.1 = B.states ∧ RegOk (blockRun B x cfg t) sn
    refine ⟨tn + 1, ?_, ?_⟩
    · change (blockStep B x cn).pc.1 = B.states
      simp only [blockStep, hlt, ↓reduceDIte, hxin, htr0, stayAction]
    · change RegOk (blockStep B x cn) sn
      simp only [blockStep, hlt, ↓reduceDIte, hxin, htr0]
      obtain ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ := hn_ok
      have hwp : (fun t => Move.stay.apply (cn.workPos t)) = cn.workPos := by funext t; rfl
      have hwt : (fun t p => if p = cn.workPos t then cn.workTape t (cn.workPos t) else cn.workTape t p) = cn.workTape := by
        funext t p; by_cases hp : p = cn.workPos t <;> simp [hp]
      simp only [stayAction, hwp, hwt, Option.toList, List.append_nil]
      exact ⟨hq, hin, hout, hreg, hbank, hmax,
        Finset.union_subset hvis (stay_image_subset_id cn sn ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ _)⟩
  | resetQ s =>
    intro cfg hpc hok
    obtain ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ := hok
    have hpc_v : cfg.pc.1 = 0 := congrArg Fin.val hpc
    refine ⟨1, ?_, ?_⟩
    · simp [blockRun, blockStep, compileStmt, compileResetQ, hpc_v, stayAction]
    · simp only [blockRun, blockStep, compileStmt, compileResetQ, hpc_v, Nat.zero_lt_one, ↓reduceDIte, stayAction, Option.toList, List.append_nil]
      have hwp : (fun t => Move.stay.apply (cfg.workPos t)) = cfg.workPos := by funext t; rfl
      have hwt : (fun t p => if p = cfg.workPos t then cfg.workTape t (cfg.workPos t) else cfg.workTape t p) = cfg.workTape := by
        funext t p; by_cases hp : p = cfg.workPos t <;> simp [hp]
      rw [hwp, hwt]
      exact ⟨rfl, hin, hout, hreg, hbank, hmax,
        Finset.union_subset hvis (stay_image_subset_id cfg s ⟨hq, hin, hout, hreg, hbank, hmax, hvis⟩ _)⟩
  | @stepN bank rInLt rInPos rOut rHalt s h12 h13 h23 =>
    intro cfg hpc hok
    dsimp only [compileStmt] at cfg hpc ⊢
    let B := compileStepN N bank rInLt rInPos rOut rHalt
    let tot := branchOffset N rInPos rOut rHalt 18
    have hmul_b : (bank.1 + 1) * N.workTapes = bank.1 * N.workTapes + N.workTapes := by
      rw [Nat.add_mul, one_mul]
    have htest := twoStepZeroTest B x rInLt
      ⟨2, by simp [B, compileStepN]; omega⟩
      ⟨3, by simp [B, compileStepN]; omega⟩
      (by simp [B, compileStepN]; omega)
      (fun qN inSym syms => by simp [B, compileStepN])
      (fun qN inSym syms => by dsimp only [B, compileStepN]; simp only [Nat.one_ne_zero, ↓reduceDIte])
      s cfg hpc hok
    obtain ⟨h2pc, _, _, _, _, _, h2ok⟩ := htest
    let c2 := blockRun B x cfg 2
    obtain ⟨h2q, h2in, h2out, h2reg, h2bank, h2max, h2vis⟩ := h2ok
    let nIn : Option Bool := if s.regs rInLt = 0 then none else some true
    let act := N.transition s.qN nIn (fun i => s.bankTape bank i (s.bankPos bank i))
    let k := branchCode act.inputMove act.output act.halt.isSome
    let off := branchOffset N rInPos rOut rHalt k.1
    let Bk := branchBlock N rInPos rOut rHalt k
    have hoff_le : off + Bk.states ≤ tot := by
      have hstep : branchOffset N rInPos rOut rHalt (k.1 + 1) = off + Bk.states := by
        simp [branchOffset, k.2, off, Bk]
      exact hstep ▸ branchOffset_mono N rInPos rOut rHalt (show k.1 + 1 ≤ 18 by omega)
    let newPos : Fin N.workTapes → ℕ := fun i => (act.workMove i).apply (s.bankPos bank i)
    let newTape : Fin N.workTapes → ℕ → Fin N.symbolCount := fun i p =>
      if p = s.bankPos bank i then act.write i else s.bankTape bank i p
    let newVis : Finset (Fin N.workTapes × ℕ) :=
      s.bankVis bank ∪ Finset.univ.image (fun i => (i, newPos i))
    let sMid : AbsState R N :=
      { s with
        qN := act.nextState
        bankPos := Function.update s.bankPos bank newPos
        bankTape := Function.update s.bankTape bank newTape
        bankVis := Function.update s.bankVis bank newVis }
    have h2pc_23 : c2.pc.1 = 2 ∨ c2.pc.1 = 3 := by
      by_cases hz : s.regs rInLt = 0
      · left; rw [if_pos hz] at h2pc; simp [c2, h2pc]
      · right; rw [if_neg hz] at h2pc; simp [c2, h2pc]
    have h2pc_eq2 : (c2.pc.1 = 2) ↔ (s.regs rInLt = 0) := by
      by_cases hz : s.regs rInLt = 0
      · rw [if_pos hz] at h2pc; simp [c2, h2pc, hz]
      · rw [if_neg hz] at h2pc; simp [c2, h2pc, hz]
    have hproj_eq : (fun i => projSym N (c2.workTape (bankTapeIdx bank i) (c2.workPos (bankTapeIdx bank i)))) =
        (fun i => s.bankTape bank i (s.bankPos bank i)) := by
      funext i
      rw [(h2bank bank i).1, (h2bank bank i).2.2, projSym_embSym]
    let c3 := blockRun B x cfg 3
    have hc3_lt : c2.pc.1 < B.states := by simp [B, compileStepN]; omega
    have hact_eq : N.transition c2.qN (if c2.pc.1 = 2 then none else some true)
        (fun i => projSym N (c2.workTape (bankTapeIdx bank i) (c2.workPos (bankTapeIdx bank i)))) = act := by
      rw [h2q, hproj_eq]
      by_cases hz : s.regs rInLt = 0
      · rw [if_pos (h2pc_eq2.mpr hz)]; simp [act, nIn, hz]
      · rw [if_neg (mt h2pc_eq2.mp hz)]; simp [act, nIn, hz]
    have hc3_tr : B.trans ⟨c2.pc.1, hc3_lt⟩ c2.qN x[c2.inputPos]?
        (fun t => c2.workTape t (c2.workPos t)) =
        { nextPC := if hpos : 0 < Bk.states then ⟨4 + off, by simp [B, compileStepN]; omega⟩ else ⟨4 + tot, by simp [B, compileStepN, tot]⟩
          nextQ := act.nextState
          write := fun t =>
            if h : R + bank.1 * N.workTapes ≤ t.1 ∧ t.1 < R + (bank.1 + 1) * N.workTapes then
              embSym N (act.write ⟨t.1 - (R + bank.1 * N.workTapes), by omega⟩)
            else c2.workTape t (c2.workPos t)
          workMove := fun t =>
            if h : R + bank.1 * N.workTapes ≤ t.1 ∧ t.1 < R + (bank.1 + 1) * N.workTapes then
              act.workMove ⟨t.1 - (R + bank.1 * N.workTapes), by omega⟩
            else .stay
          inputMove := .stay
          output := none } := by
      have hne0 : c2.pc.1 ≠ 0 := by omega
      have hne1 : c2.pc.1 ≠ 1 := by omega
      simp only [B, compileStepN, hne0, hne1, ↓reduceDIte, h2pc_23, hact_eq]
      rfl
    have hc3_eq : c3 =
        { pc := if hpos : 0 < Bk.states then ⟨4 + off, by simp [B, compileStepN]; omega⟩ else ⟨4 + tot, by simp [B, compileStepN, tot]⟩
          qN := act.nextState
          inputPos := c2.inputPos
          workPos := fun t =>
            (if h : R + bank.1 * N.workTapes ≤ t.1 ∧ t.1 < R + (bank.1 + 1) * N.workTapes then
              act.workMove ⟨t.1 - (R + bank.1 * N.workTapes), by omega⟩
            else .stay).apply (c2.workPos t)
          workTape := fun t p =>
            if p = c2.workPos t then
              if h : R + bank.1 * N.workTapes ≤ t.1 ∧ t.1 < R + (bank.1 + 1) * N.workTapes then
                embSym N (act.write ⟨t.1 - (R + bank.1 * N.workTapes), by omega⟩)
              else c2.workTape t (c2.workPos t)
            else c2.workTape t p
          output := c2.output
          visited := c2.visited ∪ Finset.univ.image fun t =>
            (t, (if h : R + bank.1 * N.workTapes ≤ t.1 ∧ t.1 < R + (bank.1 + 1) * N.workTapes then
              act.workMove ⟨t.1 - (R + bank.1 * N.workTapes), by omega⟩
            else .stay).apply (c2.workPos t)) } := by
      change blockStep B x c2 = _
      simp only [blockStep, hc3_lt, ↓reduceDIte, hc3_tr, Move.apply, Option.toList, List.append_nil]
    have hc3_ok : RegOk c3 sMid := by
      rw [hc3_eq]
      refine ⟨rfl, h2in, h2out, ?_, ?_, h2max, ?_⟩
      · intro r
        have hnot : ¬ (R + bank.1 * N.workTapes ≤ (regTape (N := N) r).1 ∧ (regTape (N := N) r).1 < R + (bank.1 + 1) * N.workTapes) := by
          simp only [regTape]; omega
        have hr1 : c2.workPos (regTape r) = 0 := (h2reg r).1
        have hr2 : c2.workTape (regTape r) = encRegTape N (s.regs r) := (h2reg r).2
        refine ⟨by simp [hnot, Move.apply, hr1], ?_⟩
        funext p
        simp only [hnot, ↓reduceDIte]
        by_cases hp : p = c2.workPos (regTape r)
        · subst hp; simp [hr2, sMid]
        · simp [hp, hr2, sMid]
      · intro b i
        have hb1 : c2.workPos (bankTapeIdx b i) = s.bankPos b i := (h2bank b i).1
        have hb2 : ∀ p, c2.workTape (bankTapeIdx b i) p = embSym N (s.bankTape b i p) := (h2bank b i).2.2
        by_cases hb : b = bank
        · subst hb
          have hin_rng : R + b.1 * N.workTapes ≤ (bankTapeIdx (R := R) b i).1 ∧
              (bankTapeIdx (R := R) b i).1 < R + (b.1 + 1) * N.workTapes := by
            simp only [bankTapeIdx]; have := i.2; omega
          have hsub : (⟨(bankTapeIdx (R := R) b i).1 - (R + b.1 * N.workTapes), by
              have := i.2; simp only [bankTapeIdx]; omega⟩ : Fin N.workTapes) = i := by
            apply Fin.ext; simp [bankTapeIdx]
          refine ⟨?_, ?_, ?_⟩
          · dsimp only
            rw [dif_pos hin_rng, hsub, hb1]
            simp only [sMid, Function.update_self, newPos]
          · simp only [sMid, Function.update_self, newVis, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            right; exact ⟨i, rfl⟩
          · intro p
            dsimp only
            rw [hb1]
            by_cases hp : p = s.bankPos b i
            · rw [if_pos hp, dif_pos hin_rng, hsub]
              simp only [sMid, Function.update_self, newTape, if_pos hp]
            · rw [if_neg hp, hb2 p]
              simp only [sMid, Function.update_self, newTape, if_neg hp]
        · have hnot : ¬ (R + bank.1 * N.workTapes ≤ (bankTapeIdx (R := R) b i).1 ∧
              (bankTapeIdx (R := R) b i).1 < R + (bank.1 + 1) * N.workTapes) := by
            simp only [bankTapeIdx]
            have hne : b.1 ≠ bank.1 := fun h => hb (Fin.ext h)
            have hi := i.2
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hb0 : b.1 = 0 := by omega
              have hbk1 : bank.1 = 1 := by omega
              rw [hb0, hbk1]; omega
            · have hbk0 : bank.1 = 0 := by omega
              have hb1 : b.1 = 1 := by omega
              rw [hbk0, hb1]; omega
          refine ⟨?_, ?_, ?_⟩
          · dsimp only; rw [dif_neg hnot]; simp [Move.apply, sMid, hb, hb1]
          · simp [sMid, hb, (h2bank b i).2.1]
          · intro p
            dsimp only
            by_cases hp : p = c2.workPos (bankTapeIdx b i)
            · rw [if_pos hp, dif_neg hnot, ← hp, hb2 p]; simp [sMid, hb]
            · rw [if_neg hp, hb2 p]; simp [sMid, hb]
      · refine Finset.union_subset ?_ ?_
        · refine h2vis.trans ?_
          intro c hc
          simp only [Finset.mem_union] at hc ⊢
          rcases hc with (hc | hc) | hc
          · exact Or.inl (Or.inl hc)
          · refine Or.inl (Or.inr ?_)
            by_cases hb0 : (0 : Fin 2) = bank
            · simp only [sMid, hb0, Function.update_self, embBankVis, Finset.mem_image] at hc ⊢
              obtain ⟨p, hp, rfl⟩ := hc
              exact ⟨p, Finset.mem_union_left _ hp, rfl⟩
            · simpa [sMid, hb0] using hc
          · refine Or.inr ?_
            by_cases hb1 : (1 : Fin 2) = bank
            · simp only [sMid, hb1, Function.update_self, embBankVis, Finset.mem_image] at hc ⊢
              obtain ⟨p, hp, rfl⟩ := hc
              exact ⟨p, Finset.mem_union_left _ hp, rfl⟩
            · simpa [sMid, hb1] using hc
        · intro c hc
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
          obtain ⟨t, rfl⟩ := hc
          by_cases htR : t.1 < R
          · let r : Fin R := ⟨t.1, htR⟩
            have htr : t = regTape (N := N) r := Fin.ext rfl
            have hnot : ¬ (R + bank.1 * N.workTapes ≤ t.1 ∧ t.1 < R + (bank.1 + 1) * N.workTapes) := by omega
            have hr1 : c2.workPos (regTape r) = 0 := (h2reg r).1
            rw [dif_neg hnot, htr, hr1]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_regCells r (by dsimp only [sMid, Move.apply]; omega)))
          · by_cases ht0 : t.1 < R + N.workTapes
            · let i : Fin N.workTapes := ⟨t.1 - R, by omega⟩
              have hti : t = bankTapeIdx (R := R) 0 i := Fin.ext (by simp [bankTapeIdx, i]; omega)
              have hb1 : c2.workPos (bankTapeIdx 0 i) = s.bankPos 0 i := (h2bank 0 i).1
              by_cases hb0 : bank = 0
              · subst hb0
                have hin_rng : R + (0 : Fin 2).1 * N.workTapes ≤ t.1 ∧ t.1 < R + ((0 : Fin 2).1 + 1) * N.workTapes := by
                  simp; omega
                have hsub : (⟨t.1 - (R + (0 : Fin 2).1 * N.workTapes), by omega⟩ : Fin N.workTapes) = i := by
                  apply Fin.ext; simp [i]
                rw [dif_pos hin_rng, hsub, hti, hb1]
                refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                simp only [sMid, Function.update_self, embBankVis, Finset.mem_image, newVis, Finset.mem_union,
                  Finset.mem_univ, true_and]
                exact ⟨(i, newPos i), Or.inr ⟨i, rfl⟩, rfl⟩
              · have hnot : ¬ (R + bank.1 * N.workTapes ≤ t.1 ∧ t.1 < R + (bank.1 + 1) * N.workTapes) := by
                  have : bank.1 = 1 := by omega
                  rw [this]; omega
                rw [dif_neg hnot, hti, hb1]
                refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                have hne0 : (0 : Fin 2) ≠ bank := fun h => hb0 h.symm
                simp only [sMid, Function.update_of_ne hne0, embBankVis, Finset.mem_image]
                exact ⟨(i, s.bankPos 0 i), (h2bank 0 i).2.1, rfl⟩
            · let i : Fin N.workTapes := ⟨t.1 - (R + N.workTapes), by have := t.2; omega⟩
              have hti : t = bankTapeIdx (R := R) 1 i := Fin.ext (by simp [bankTapeIdx, i]; omega)
              have hb1' : c2.workPos (bankTapeIdx 1 i) = s.bankPos 1 i := (h2bank 1 i).1
              by_cases hb1 : bank = 1
              · subst hb1
                have hin_rng : R + (1 : Fin 2).1 * N.workTapes ≤ t.1 ∧ t.1 < R + ((1 : Fin 2).1 + 1) * N.workTapes := by
                  have := t.2; simp; omega
                have hsub : (⟨t.1 - (R + (1 : Fin 2).1 * N.workTapes), by omega⟩ : Fin N.workTapes) = i := by
                  apply Fin.ext; simp [i]
                rw [dif_pos hin_rng, hsub, hti, hb1']
                refine Finset.mem_union_right _ ?_
                simp only [sMid, Function.update_self, embBankVis, Finset.mem_image, newVis, Finset.mem_union,
                  Finset.mem_univ, true_and]
                exact ⟨(i, newPos i), Or.inr ⟨i, rfl⟩, rfl⟩
              · have hnot : ¬ (R + bank.1 * N.workTapes ≤ t.1 ∧ t.1 < R + (bank.1 + 1) * N.workTapes) := by
                  have : bank.1 = 0 := by omega
                  rw [this]; omega
                rw [dif_neg hnot, hti, hb1']
                refine Finset.mem_union_right _ ?_
                have hne1 : (1 : Fin 2) ≠ bank := fun h => hb1 h.symm
                simp only [sMid, Function.update_of_ne hne1, embBankVis, Finset.mem_image]
                exact ⟨(i, s.bankPos 1 i), (h2bank 1 i).2.1, rfl⟩
    have hBk_eq : Bk = compileStepNPost N rInPos rOut rHalt act.inputMove act.output act.halt.isSome := by
      simp [Bk, branchBlock, k, decodeBranch_branchCode]
    let cfgK : BlockConfig R N Bk.states :=
      { pc := ⟨0, by omega⟩, qN := c3.qN, inputPos := c3.inputPos, workPos := c3.workPos,
        workTape := c3.workTape, output := c3.output, visited := c3.visited }
    have hBk_sound : ∃ tk, (blockRun Bk x cfgK tk).pc.1 = Bk.states ∧
        RegOk (blockRun Bk x cfgK tk) (absApplyStepN s bank rInLt rInPos rOut rHalt) := by
      have hgen : ∀ (B' : Block R N) (heq : B' = compileStepNPost N rInPos rOut rHalt act.inputMove act.output act.halt.isSome)
          (cfg' : BlockConfig R N B'.states), cfg'.pc = ⟨0, by omega⟩ → RegOk cfg' sMid →
          ∃ tk, (blockRun B' x cfg' tk).pc.1 = B'.states ∧
            RegOk (blockRun B' x cfg' tk) (absApplyStepN s bank rInLt rInPos rOut rHalt) := by
        intro B' heq cfg' hpc' hok'
        subst heq
        exact compileStepNPost_sound N x rInPos rOut rHalt act.inputMove act.output act.halt.isSome sMid cfg' hpc' hok'
      exact hgen Bk hBk_eq cfgK rfl hc3_ok
    obtain ⟨tk_raw, htk_done, hok_end⟩ := hBk_sound
    obtain ⟨tk, _, htk_eq, htk_str, htk_cfg⟩ := blockRun_first_exit Bk x cfgK tk_raw htk_done
    have hemb := blockRun_embed Bk B x (4 + off) ⟨4 + tot, by simp [B, compileStepN, tot]⟩
      (by simp [B, compileStepN]; omega)
      (fun st qN inSym syms =>
        compileStepN_trans_branch N bank rInLt rInPos rOut rHalt k st qN inSym syms hoff_le)
      cfgK tk htk_eq htk_str c3
      (by dsimp only [cfgK]; rw [hc3_eq]; split_ifs <;> rfl)
      rfl rfl rfl rfl rfl rfl
    obtain ⟨epc, eq, ein, ewp, ewt, eout, evis⟩ := hemb
    change ∃ t, (blockRun B x cfg t).pc.1 = B.states ∧ RegOk (blockRun B x cfg t) (absApplyStepN s bank rInLt rInPos rOut rHalt)
    refine ⟨3 + tk, ?_, ?_⟩
    · rw [blockRun_add, epc]; rfl
    · rw [blockRun_add]; rw [← htk_cfg] at hok_end
      rcases hok_end with ⟨a, b, c, d, e, f, g⟩
      exact ⟨eq.trans a, ein.trans b, eout.trans c, by rw [ewp, ewt]; exact d,
        by rw [ewp, ewt]; exact e, f, by rw [evis]; exact g⟩

private lemma toMachine_trans_init {R : ℕ} {N : Machine} (B : Block R N)
    (st : Fin (toMachine B).stateCount) (inSym : Option Bool)
    (syms : Fin (toMachine B).workTapes → Fin (toMachine B).symbolCount)
    (h0 : st.1 / N.stateCount = 0)
    (hst0_lt : 1 * N.stateCount + N.startState.1 < (toMachine B).stateCount) :
    (toMachine B).transition st inSym syms =
      { nextState := ⟨1 * N.stateCount + N.startState.1, hst0_lt⟩
        write := fun t => if t.1 < R then symStart N else syms t
        workMove := fun _ => .stay
        inputMove := .stay
        output := none
        halt := none } := by
  dsimp only [toMachine]
  rw [dif_pos h0]

private lemma toMachine_trans_exec {R : ℕ} {N : Machine} (B : Block R N)
    (st : Fin (toMachine B).stateCount) (inSym : Option Bool)
    (syms : Fin (toMachine B).workTapes → Fin (toMachine B).symbolCount)
    (hq_pos : 0 < N.stateCount)
    (hne0 : st.1 / N.stateCount ≠ 0)
    (h1 : st.1 / N.stateCount - 1 < B.states)
    (act : BlockAction R N B.states)
    (hact : B.trans ⟨st.1 / N.stateCount - 1, h1⟩ ⟨st.1 % N.stateCount, Nat.mod_lt _ hq_pos⟩ inSym syms = act)
    (hnext_lt : (act.nextPC.1 + 1) * N.stateCount + act.nextQ.1 < (toMachine B).stateCount) :
    (toMachine B).transition st inSym syms =
      { nextState := ⟨(act.nextPC.1 + 1) * N.stateCount + act.nextQ.1, hnext_lt⟩
        write := act.write
        workMove := act.workMove
        inputMove := act.inputMove
        output := act.output
        halt := none } := by
  subst hact
  dsimp only [toMachine]
  rw [dif_neg hne0, dif_pos h1]

private lemma toMachine_trans_halt {R : ℕ} {N : Machine} (B : Block R N)
    (st : Fin (toMachine B).stateCount) (inSym : Option Bool)
    (syms : Fin (toMachine B).workTapes → Fin (toMachine B).symbolCount)
    (hne0 : st.1 / N.stateCount ≠ 0)
    (hge : ¬ (st.1 / N.stateCount - 1 < B.states)) :
    (toMachine B).transition st inSym syms =
      { nextState := st
        write := syms
        workMove := fun _ => .stay
        inputMove := .stay
        output := none
        halt := some true } := by
  dsimp only [toMachine]
  rw [dif_neg hne0, dif_neg hge]

private lemma toMachine_sound {R : ℕ} (N : Machine) (n : ℕ) (prog : Stmt R) (sEnd : AbsState R N)
    (hex : Exec N n prog (absInit R N) sEnd) :
    let M := toMachine (compileStmt N prog)
    ∃ t, (run M (List.replicate n true) t).halted = some true ∧
      (run M (List.replicate n true) t).output = sEnd.out ∧
      (run M (List.replicate n true) t).visited.card ≤
        R * (bitLen sEnd.maxReg + 3) + (sEnd.bankVis 0).card + (sEnd.bankVis 1).card := by
  let B := compileStmt N prog
  let M := toMachine B
  let x := List.replicate n true
  have hq_pos : 0 < N.stateCount :=
    Nat.pos_of_ne_zero (by intro h; exact Fin.elim0 (h ▸ N.startState))
  let cfg1 : BlockConfig R N B.states :=
    { pc := ⟨0, by omega⟩
      qN := N.startState
      inputPos := 0
      workPos := fun _ => 0
      workTape := fun t p => if p = 0 then (if t.1 < R then symStart N else symBlank N) else symBlank N
      output := []
      visited := Finset.univ.image fun i => (i, 0) }
  have hok1 : RegOk cfg1 (absInit R N) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, fun _ => le_refl 0, ?_⟩
    · intro r
      refine ⟨rfl, ?_⟩
      funext p
      by_cases hp : p = 0
      · subst hp; simp [cfg1, regTape, r.2, encRegTape]
      · simp [cfg1, absInit, encRegTape, hp, bitLen]
    · intro b i
      refine ⟨rfl, ?_, ?_⟩
      · simp [absInit]
      · intro p
        have hge : ¬ ((bankTapeIdx (R := R) b i).1 < R) := by simp [bankTapeIdx]; omega
        by_cases hp : p = 0
        · subst hp; simp [cfg1, hge, absInit, symBlank, embSym]
        · simp [cfg1, hp, absInit, symBlank, embSym]
    · intro c hc
      simp only [cfg1, Finset.mem_image, Finset.mem_univ, true_and] at hc
      obtain ⟨t, rfl⟩ := hc
      by_cases htR : t.1 < R
      · let r : Fin R := ⟨t.1, htR⟩
        have htr : t = regTape (N := N) r := Fin.ext rfl
        rw [htr]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_regCells r (by omega)))
      · by_cases ht0 : t.1 < R + N.workTapes
        · let i : Fin N.workTapes := ⟨t.1 - R, by omega⟩
          have hti : t = bankTapeIdx (R := R) 0 i := Fin.ext (by simp [bankTapeIdx, i]; omega)
          rw [hti]
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [absInit, embBankVis, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨(i, 0), ⟨i, rfl⟩, rfl⟩
        · let i : Fin N.workTapes := ⟨t.1 - (R + N.workTapes), by have := t.2; omega⟩
          have hti : t = bankTapeIdx (R := R) 1 i := Fin.ext (by simp [bankTapeIdx, i]; omega)
          rw [hti]
          refine Finset.mem_union_right _ ?_
          simp only [absInit, embBankVis, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨(i, 0), ⟨i, rfl⟩, rfl⟩
  obtain ⟨t_raw, ht_done, hok_end⟩ := exec_sound N n hex cfg1 rfl hok1
  obtain ⟨t_exec, _, ht_eq, ht_str, ht_cfg⟩ := blockRun_first_exit B x cfg1 t_raw ht_done
  have hst0_lt : 1 * N.stateCount + N.startState.1 < M.stateCount := by
    change 1 * N.stateCount + N.startState.1 < (B.states + 2) * N.stateCount
    have h1 := N.startState.2
    have h2 : 2 * N.stateCount ≤ (B.states + 2) * N.stateCount := Nat.mul_le_mul_right _ (by omega)
    omega
  have hstep0 : run M x 1 =
      { state := ⟨1 * N.stateCount + N.startState.1, hst0_lt⟩
        inputPos := cfg1.inputPos
        workPos := cfg1.workPos
        workTape := cfg1.workTape
        output := cfg1.output
        halted := none
        visited := cfg1.visited } := by
    change OMA.S_e_pm_nc.step M x (initialConfig M) = _
    unfold OMA.S_e_pm_nc.step
    have hdiv0 : (initialConfig M).state.1 / N.stateCount = 0 := by
      simp [initialConfig, M, toMachine, Nat.div_eq_of_lt N.startState.2]
    have htr0 := toMachine_trans_init B (initialConfig M).state x[(initialConfig M).inputPos]?
      (fun i => (initialConfig M).workTape i ((initialConfig M).workPos i)) hdiv0 hst0_lt
    rw [show (initialConfig M).halted = none from rfl]
    dsimp only
    rw [htr0]
    have hblk : M.blankSymbol = symBlank N := rfl
    simp only [initialConfig, cfg1, hblk, Move.apply, Option.toList, List.append_nil, Finset.union_idempotent]
    rfl
  have hsim : ∀ k ≤ t_exec,
      let ck := blockRun B x cfg1 k
      let mk := run M x (1 + k)
      mk.state.1 = (ck.pc.1 + 1) * N.stateCount + ck.qN.1 ∧
      mk.halted = none ∧
      mk.inputPos = ck.inputPos ∧
      mk.workPos = ck.workPos ∧
      mk.workTape = ck.workTape ∧
      mk.output = ck.output ∧
      mk.visited = ck.visited := by
    intro k hk
    induction k with
    | zero =>
      rw [Nat.add_zero, hstep0]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨ihst, ihh, ihin, ihwp, ihwt, ihout, ihvis⟩ := ih (by omega)
      have hlt : (blockRun B x cfg1 k).pc.1 < B.states := ht_str k (by omega)
      have hdiv : (run M x (1 + k)).state.1 / N.stateCount = (blockRun B x cfg1 k).pc.1 + 1 := by
        rw [ihst, Nat.mul_comm _ N.stateCount, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (blockRun B x cfg1 k).qN.2, Nat.add_zero]
      have hmod : (run M x (1 + k)).state.1 % N.stateCount = (blockRun B x cfg1 k).qN.1 := by
        rw [ihst, Nat.mul_comm _ N.stateCount, Nat.mul_add_mod, Nat.mod_eq_of_lt (blockRun B x cfg1 k).qN.2]
      let ck := blockRun B x cfg1 k
      let mk := run M x (1 + k)
      let actB := B.trans ⟨ck.pc.1, hlt⟩ ck.qN x[ck.inputPos]? (fun t => ck.workTape t (ck.workPos t))
      have hdiv' : mk.state.1 / N.stateCount = ck.pc.1 + 1 := hdiv
      have hne0 : mk.state.1 / N.stateCount ≠ 0 := by omega
      have hsub : mk.state.1 / N.stateCount - 1 = ck.pc.1 := by omega
      have hlt1 : mk.state.1 / N.stateCount - 1 < B.states := by rw [hsub]; exact hlt
      have hact_eq : B.trans ⟨mk.state.1 / N.stateCount - 1, hlt1⟩ ⟨mk.state.1 % N.stateCount, Nat.mod_lt _ hq_pos⟩
          x[mk.inputPos]? (fun t => mk.workTape t (mk.workPos t)) = actB := by
        have hf1 : (⟨mk.state.1 / N.stateCount - 1, hlt1⟩ : Fin B.states) = ⟨ck.pc.1, hlt⟩ := Fin.ext hsub
        have hq' : (⟨mk.state.1 % N.stateCount, Nat.mod_lt _ hq_pos⟩ : Fin N.stateCount) = ck.qN := Fin.ext hmod
        have hin' : mk.inputPos = ck.inputPos := ihin
        have hwp' : mk.workPos = ck.workPos := ihwp
        have hwt' : mk.workTape = ck.workTape := ihwt
        rw [hf1, hq', hin', hwp', hwt']
      have hnext_lt : (actB.nextPC.1 + 1) * N.stateCount + actB.nextQ.1 < M.stateCount := by
        change (actB.nextPC.1 + 1) * N.stateCount + actB.nextQ.1 < (B.states + 2) * N.stateCount
        have hna : actB.nextPC.1 + 1 < B.states + 2 := by have := actB.nextPC.2; omega
        have hnq : actB.nextQ.1 < N.stateCount := actB.nextQ.2
        have hmul : (actB.nextPC.1 + 1 + 1) * N.stateCount ≤ (B.states + 2) * N.stateCount :=
          Nat.mul_le_mul_right _ hna
        rw [Nat.succ_mul] at hmul; omega
      have htr := toMachine_trans_exec B mk.state x[mk.inputPos]?
        (fun t => mk.workTape t (mk.workPos t)) hq_pos hne0 hlt1 actB hact_eq hnext_lt
      have hm_step : run M x (1 + (k + 1)) = OMA.S_e_pm_nc.step M x mk := by
        rw [show 1 + (k + 1) = (1 + k) + 1 by omega]; rfl
      have hstep_eq : OMA.S_e_pm_nc.step M x mk =
          { state := ⟨(actB.nextPC.1 + 1) * N.stateCount + actB.nextQ.1, hnext_lt⟩
            inputPos := actB.inputMove.apply mk.inputPos
            workPos := fun i => (actB.workMove i).apply (mk.workPos i)
            workTape := fun i p => if p = mk.workPos i then actB.write i else mk.workTape i p
            output := mk.output ++ actB.output.toList
            halted := none
            visited := mk.visited ∪ Finset.univ.image fun i => (i, (actB.workMove i).apply (mk.workPos i)) } := by
        unfold OMA.S_e_pm_nc.step
        have ihh' : mk.halted = none := ihh
        rw [ihh']; dsimp only; rw [htr]
      have hb_step : blockRun B x cfg1 (k + 1) = blockStep B x ck := rfl
      dsimp only
      rw [hm_step, hstep_eq, hb_step]
      unfold blockStep; rw [dif_pos hlt]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact congrArg actB.inputMove.apply ihin
      · funext i; exact congrArg (actB.workMove i).apply (congrFun ihwp i)
      · funext i p; dsimp only; rw [show mk.workPos = ck.workPos from ihwp, show mk.workTape = ck.workTape from ihwt]; rfl
      · exact congrArg (· ++ actB.output.toList) ihout
      · dsimp only; rw [show mk.visited = ck.visited from ihvis, show mk.workPos = ck.workPos from ihwp]; rfl
  obtain ⟨hst_e, hh_e, hin_e, hwp_e, hwt_e, hout_e, hvis_e⟩ := hsim t_exec (le_refl t_exec)
  have hdiv_e : (run M x (1 + t_exec)).state.1 / N.stateCount = B.states + 1 := by
    rw [hst_e, ht_eq, Nat.mul_comm _ N.stateCount, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (blockRun B x cfg1 t_exec).qN.2, Nat.add_zero]
  have hhalt_step : run M x (1 + t_exec + 1) =
      { (run M x (1 + t_exec)) with
        halted := some true
        visited := (run M x (1 + t_exec)).visited ∪
          Finset.univ.image fun t => (t, (run M x (1 + t_exec)).workPos t) } := by
    let me := run M x (1 + t_exec)
    change OMA.S_e_pm_nc.step M x me =
      { me with halted := some true, visited := me.visited ∪ Finset.univ.image fun t => (t, me.workPos t) }
    unfold OMA.S_e_pm_nc.step
    have hh_e' : me.halted = none := hh_e
    rw [hh_e']
    have hne0 : me.state.1 / N.stateCount ≠ 0 := by rw [show me.state.1 / N.stateCount = B.states + 1 from hdiv_e]; omega
    have hge : ¬ (me.state.1 / N.stateCount - 1 < B.states) := by rw [show me.state.1 / N.stateCount = B.states + 1 from hdiv_e]; omega
    have htr_e := toMachine_trans_halt B me.state x[me.inputPos]? (fun t => me.workTape t (me.workPos t)) hne0 hge
    dsimp only; rw [htr_e]
    have hwt_id : (fun i p => if p = me.workPos i then me.workTape i (me.workPos i) else me.workTape i p) = me.workTape := by
      funext i p; by_cases hp : p = me.workPos i <;> simp [hp]
    simp only [hwt_id, Move.apply, Option.toList, List.append_nil]
  refine ⟨1 + t_exec + 1, ?_, ?_, ?_⟩
  · rw [hhalt_step]
  · rw [hhalt_step, hout_e, ht_cfg]; exact hok_end.2.2.1
  · rw [hhalt_step, hvis_e, hwp_e]
    rw [← ht_cfg] at hok_end
    have hsub : (blockRun B x cfg1 t_exec).visited ∪
        Finset.univ.image (fun t => (t, (blockRun B x cfg1 t_exec).workPos t)) ⊆
        regCells R N (bitLen sEnd.maxReg + 2) ∪ embBankVis 0 (sEnd.bankVis 0) ∪ embBankVis 1 (sEnd.bankVis 1) :=
      Finset.union_subset hok_end.2.2.2.2.2.2 (stay_image_subset_id _ sEnd hok_end _)
    calc ((blockRun B x cfg1 t_exec).visited ∪
            Finset.univ.image (fun t => (t, (blockRun B x cfg1 t_exec).workPos t))).card
        ≤ (regCells R N (bitLen sEnd.maxReg + 2) ∪ embBankVis 0 (sEnd.bankVis 0) ∪ embBankVis 1 (sEnd.bankVis 1)).card :=
          Finset.card_le_card hsub
      _ ≤ (regCells R N (bitLen sEnd.maxReg + 2) ∪ embBankVis 0 (sEnd.bankVis 0)).card +
            (embBankVis 1 (sEnd.bankVis 1)).card := Finset.card_union_le _ _
      _ ≤ (regCells R N (bitLen sEnd.maxReg + 2)).card + (embBankVis 0 (sEnd.bankVis 0)).card +
            (embBankVis 1 (sEnd.bankVis 1)).card := by linarith [Finset.card_union_le (regCells R N (bitLen sEnd.maxReg + 2)) (embBankVis 0 (sEnd.bankVis 0))]
      _ ≤ R * (bitLen sEnd.maxReg + 3) + (sEnd.bankVis 0).card + (sEnd.bankVis 1).card := by
          have h1 : (regCells R N (bitLen sEnd.maxReg + 2)).card ≤ R * (bitLen sEnd.maxReg + 3) := by
            have := regCells_card_le R N (bitLen sEnd.maxReg + 2)
            rwa [show bitLen sEnd.maxReg + 2 + 1 = bitLen sEnd.maxReg + 3 by omega] at this
          have h2 : (embBankVis (R := R) 0 (sEnd.bankVis 0)).card ≤ (sEnd.bankVis 0).card := Finset.card_image_le
          have h3 : (embBankVis (R := R) 1 (sEnd.bankVis 1)).card ≤ (sEnd.bankVis 1).card := Finset.card_image_le
          omega


/-! ## Section B: Part 4 Proofs -/

private lemma pow2Ceil_pos' (m : ℕ) : 1 ≤ pow2Ceil m := by
  unfold pow2Ceil; exact Nat.one_le_two_pow

private lemma le_pow2Ceil' (m : ℕ) : m ≤ pow2Ceil m := by
  unfold pow2Ceil pow2CeilLog
  split_ifs with h
  · omega
  · have := Nat.lt_log2_self (n := m - 1)
    rw [Nat.pow_succ, Nat.mul_comm] at this; omega

private lemma pow2Ceil_le' (m : ℕ) : pow2Ceil m ≤ 2 * m + 1 := by
  unfold pow2Ceil pow2CeilLog
  split_ifs with h
  · omega
  · have hle : 2 ^ Nat.log2 (m - 1) ≤ m - 1 := Nat.log2_self_le (by omega)
    rw [Nat.pow_succ]; omega

private lemma SameSim.refl {R : ℕ} {N : Machine} (s : AbsState R N) : SameSim s s :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma SameSim.trans {R : ℕ} {N : Machine} {s1 s2 s3 : AbsState R N}
    (h1 : SameSim s1 s2) (h2 : SameSim s2 s3) : SameSim s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

private lemma RegsEqBelow.refl {N : Machine} (k : ℕ) (s : AbsState 40 N) : RegsEqBelow k s s :=
  fun _ _ => rfl

private lemma RegsEqBelow.trans {N : Machine} {k : ℕ} {s1 s2 s3 : AbsState 40 N}
    (h1 : RegsEqBelow k s1 s2) (h2 : RegsEqBelow k s2 s3) : RegsEqBelow k s1 s3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)

private lemma RegsEqBelow.mono {N : Machine} {k1 k2 : ℕ} {s1 s2 : AbsState 40 N}
    (h : k2 ≤ k1) (heq : RegsEqBelow k1 s1 s2) : RegsEqBelow k2 s1 s2 :=
  fun r hr => heq r (by omega)

private lemma LayoutOk_of_eq {N : Machine} {g0 o0 n : ℕ} {s1 s2 : AbsState 40 N}
    (h : LayoutOk g0 o0 n s1) (heq : RegsEqBelow 17 s1 s2) : LayoutOk g0 o0 n s2 := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact ⟨(heq rN (by decide)).trans h0, (heq rG0 (by decide)).trans h1, (heq rO0 (by decide)).trans h2,
    (heq rN2 (by decide)).trans h3, (heq rN2Sq (by decide)).trans h4, (heq rNSq (by decide)).trans h5,
    (heq rBS (by decide)).trans h6, (heq rK (by decide)).trans h7, (heq rK2 (by decide)).trans h8,
    (heq rRowStr (by decide)).trans h9, (heq rBlkStr (by decide)).trans h10,
    (heq rBlocksB (by decide)).trans h11, (heq rNotValB (by decide)).trans h12,
    (heq rAnyB (by decide)).trans h13, (heq rFstB (by decide)).trans h14,
    (heq rMuxB (by decide)).trans h15, (heq rTotal (by decide)).trans h16⟩

private lemma max_le_of_le {a b c d e : ℕ} (h1 : a ≤ max b e) (h2 : b ≤ max c d) (h3 : e ≤ d) :
    a ≤ max c d := by omega

private lemma max_le_of_le' {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ max c d) :
    a ≤ max c d := le_trans h1 h2

private lemma list_flatMap_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

/-! ### Section B1: Elementary Macro `Exec` Lemmas -/

private lemma stClear_exec {R : ℕ} (N : Machine) (n : ℕ) (r : Fin R) (s : AbsState R N) :
    ∃ s', Exec N n (stClear r) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs r = 0 ∧ (∀ q, q ≠ r → s'.regs q = s.regs q) ∧ s'.maxReg ≤ s.maxReg := by
  generalize hv : s.regs r = v
  induction v generalizing s with
  | zero =>
    exact ⟨s, Exec.whilePos_zero hv, SameSim.refl s, rfl, hv, fun _ _ => rfl, le_refl _⟩
  | succ v ih =>
    have hnz : s.regs r ≠ 0 := by omega
    have hdec := Exec.dec (n := n) r s
    set s1 : AbsState R N := { s with regs := Function.update s.regs r (s.regs r - 1) }
    have hs1r : s1.regs r = v := by simp [s1, hv]
    obtain ⟨s', hex, hsim, hout, hr', hoth, hmx⟩ := ih s1 hs1r
    refine ⟨s', Exec.whilePos_pos hnz hdec hex, hsim, hout, hr', ?_, hmx⟩
    intro q hq
    rw [hoth q hq]; simp [s1, hq]

private lemma stAddConst_exec {R : ℕ} (N : Machine) (n : ℕ) (r : Fin R) (c : ℕ) (s : AbsState R N) :
    ∃ s', Exec N n (stAddConst r c) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs r = s.regs r + c ∧ (∀ q, q ≠ r → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (s.regs r + c) := by
  induction c with
  | zero =>
    exact ⟨s, Exec.nop s, SameSim.refl s, rfl, by simp, fun _ _ => rfl, le_max_left _ _⟩
  | succ c ih =>
    obtain ⟨s1, hex1, hsim1, hout1, hr1, hoth1, hmx1⟩ := ih
    have hinc := Exec.inc (n := n) r s1
    refine ⟨_, Exec.seq hex1 hinc, hsim1, hout1, ?_, ?_, ?_⟩
    · simp [hr1, Nat.add_assoc]
    · intro q hq; simp [hq, hoth1 q hq]
    · dsimp only; rw [hr1]; omega

private lemma stSetConst_exec {R : ℕ} (N : Machine) (n : ℕ) (r : Fin R) (c : ℕ) (s : AbsState R N) :
    ∃ s', Exec N n (stSetConst r c) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs r = c ∧ (∀ q, q ≠ r → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg c := by
  obtain ⟨s1, hex1, hsim1, hout1, hr1, hoth1, hmx1⟩ := stClear_exec N n r s
  obtain ⟨s2, hex2, hsim2, hout2, hr2, hoth2, hmx2⟩ := stAddConst_exec N n r c s1
  refine ⟨s2, Exec.seq hex1 hex2, hsim1.trans hsim2, hout2.trans hout1, by omega, ?_, by omega⟩
  intro q hq; rw [hoth2 q hq, hoth1 q hq]

private lemma stMoveAdd_exec {R : ℕ} (N : Machine) (n : ℕ) (dst src : Fin R) (hne : dst ≠ src)
    (s : AbsState R N) :
    ∃ s', Exec N n (stMoveAdd dst src) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = s.regs dst + s.regs src ∧ s'.regs src = 0 ∧
      (∀ q, q ≠ dst → q ≠ src → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (s.regs dst + s.regs src) := by
  generalize hv : s.regs src = v
  induction v generalizing s with
  | zero =>
    exact ⟨s, Exec.whilePos_zero hv, SameSim.refl s, rfl, by omega, hv, fun _ _ _ => rfl, le_max_left _ _⟩
  | succ v ih =>
    have hnz : s.regs src ≠ 0 := by omega
    have hdec := Exec.dec (n := n) src s
    set s1 : AbsState R N := { s with regs := Function.update s.regs src (s.regs src - 1) }
    have hinc := Exec.inc (n := n) dst s1
    set s2 : AbsState R N :=
      { s1 with
        regs := Function.update s1.regs dst (s1.regs dst + 1)
        maxReg := max s1.maxReg (s1.regs dst + 1) }
    have hs2src : s2.regs src = v := by simp [s2, s1, hne.symm, hv]
    have hs2dst : s2.regs dst = s.regs dst + 1 := by simp [s2, s1, hne]
    obtain ⟨s', hex, hsim, hout, hdst', hsrc', hoth, hmx⟩ := ih s2 hs2src
    refine ⟨s', Exec.whilePos_pos hnz (Exec.seq hdec hinc) hex, hsim, hout, ?_, hsrc', ?_, ?_⟩
    · rw [hdst', hs2dst]; omega
    · intro q hqd hqs; rw [hoth q hqd hqs]; simp [s2, s1, hqd, hqs]
    · have : s2.maxReg = max s.maxReg (s.regs dst + 1) := by simp [s2, s1, hne]
      rw [this, hs2dst] at hmx; omega

private lemma stCopy_exec {R : ℕ} (N : Machine) (n : ℕ) (dst src tmp : Fin R)
    (h1 : dst ≠ src) (h2 : dst ≠ tmp) (h3 : src ≠ tmp) (s : AbsState R N) :
    ∃ s', Exec N n (stCopy dst src tmp) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = s.regs src ∧ s'.regs src = s.regs src ∧ s'.regs tmp = 0 ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (s.regs src) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1d, h1o, h1m⟩ := stClear_exec N n dst s
  obtain ⟨s2, hex2, hsim2, hout2, h2t, h2o, h2m⟩ := stClear_exec N n tmp s1
  have h2d : s2.regs dst = 0 := by rw [h2o dst h2, h1d]
  have h2s : s2.regs src = s.regs src := by rw [h2o src h3, h1o src h1.symm]
  have hloop : ∀ (v : ℕ) (st : AbsState R N), st.regs src = v →
      ∃ st', Exec N n (.whilePos src (stSeqs [.dec src, .inc dst, .inc tmp])) st st' ∧
        SameSim st st' ∧ st'.out = st.out ∧
        st'.regs src = 0 ∧ st'.regs dst = st.regs dst + v ∧ st'.regs tmp = st.regs tmp + v ∧
        (∀ q, q ≠ dst → q ≠ src → q ≠ tmp → st'.regs q = st.regs q) ∧
        st'.maxReg ≤ max (max st.maxReg (st.regs dst + v)) (st.regs tmp + v) := by
    intro v
    induction v with
    | zero =>
      intro st hst
      exact ⟨st, Exec.whilePos_zero hst, SameSim.refl st, rfl, hst, by omega, by omega,
        fun _ _ _ _ => rfl, by omega⟩
    | succ v ih =>
      intro st hst
      have hnz : st.regs src ≠ 0 := by omega
      have hstep := Exec.seq (Exec.dec (n := n) src st)
        (Exec.seq (Exec.inc (n := n) dst _) (Exec.inc (n := n) tmp _))
      set st1 : AbsState R N :=
        { regs := Function.update (Function.update (Function.update st.regs src (st.regs src - 1)) dst (Function.update st.regs src (st.regs src - 1) dst + 1)) tmp (Function.update (Function.update st.regs src (st.regs src - 1)) dst (Function.update st.regs src (st.regs src - 1) dst + 1) tmp + 1)
          inPosM := st.inPosM
          qN := st.qN
          bankPos := st.bankPos
          bankTape := st.bankTape
          bankVis := st.bankVis
          out := st.out
          maxReg := max (max st.maxReg (Function.update st.regs src (st.regs src - 1) dst + 1)) (Function.update (Function.update st.regs src (st.regs src - 1)) dst (Function.update st.regs src (st.regs src - 1) dst + 1) tmp + 1) }
      have h1src : st1.regs src = v := by simp [st1, h3, h1.symm, hst]
      have h1dst : st1.regs dst = st.regs dst + 1 := by simp [st1, h2, h1]
      have h1tmp : st1.regs tmp = st.regs tmp + 1 := by simp [st1, h2.symm, h3.symm]
      have h1mx : st1.maxReg = max (max st.maxReg (st.regs dst + 1)) (st.regs tmp + 1) := by
        simp [st1, h1, h2.symm, h3.symm]
      obtain ⟨st', hex, hsim, hout, hsrc', hdst', htmp', hoth, hmx⟩ := ih st1 h1src
      refine ⟨st', Exec.whilePos_pos hnz hstep hex, hsim, hout, hsrc', by omega, by omega, ?_, by omega⟩
      intro q hqd hqs hqt; rw [hoth q hqd hqs hqt]; simp [st1, hqd, hqs, hqt]
  obtain ⟨s3, hex3, hsim3, hout3, h3s, h3d, h3t, h3o, h3m⟩ := hloop (s.regs src) s2 h2s
  obtain ⟨s4, hex4, hsim4, hout4, h4s, h4t, h4o, h4m⟩ := stMoveAdd_exec N n src tmp h3 s3
  refine ⟨s4, Exec.seq hex1 (Exec.seq hex2 (Exec.seq hex3 hex4)),
    (hsim1.trans hsim2).trans (hsim3.trans hsim4),
    hout4.trans (hout3.trans (hout2.trans hout1)), ?_, ?_, h4t, ?_, ?_⟩
  · rw [h4o dst h1 h2, h3d, h2d, zero_add]
  · rw [h4s, h3s, h3t, h2t]; omega
  · intro q hqd hqt
    by_cases hqs : q = src
    · subst hqs; rw [h4s, h3s, h3t, h2t]; omega
    · rw [h4o q hqs hqt, h3o q hqd hqs hqt, h2o q hqt, h1o q hqd]
  · rw [h3s, h3t, h2t] at h4m; rw [h2d, h2t] at h3m; omega

private lemma stAddTo_exec {R : ℕ} (N : Machine) (n : ℕ) (dst src tmp : Fin R)
    (h1 : dst ≠ src) (h2 : dst ≠ tmp) (h3 : src ≠ tmp) (s : AbsState R N) :
    ∃ s', Exec N n (stAddTo dst src tmp) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = s.regs dst + s.regs src ∧ s'.regs src = s.regs src ∧ s'.regs tmp = 0 ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (s.regs dst + s.regs src) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1t, h1o, h1m⟩ := stClear_exec N n tmp s
  have h1d : s1.regs dst = s.regs dst := h1o dst h2
  have h1s : s1.regs src = s.regs src := h1o src h3
  have hloop : ∀ (v : ℕ) (st : AbsState R N), st.regs src = v →
      ∃ st', Exec N n (.whilePos src (stSeqs [.dec src, .inc dst, .inc tmp])) st st' ∧
        SameSim st st' ∧ st'.out = st.out ∧
        st'.regs src = 0 ∧ st'.regs dst = st.regs dst + v ∧ st'.regs tmp = st.regs tmp + v ∧
        (∀ q, q ≠ dst → q ≠ src → q ≠ tmp → st'.regs q = st.regs q) ∧
        st'.maxReg ≤ max (max st.maxReg (st.regs dst + v)) (st.regs tmp + v) := by
    intro v
    induction v with
    | zero =>
      intro st hst
      exact ⟨st, Exec.whilePos_zero hst, SameSim.refl st, rfl, hst, by omega, by omega,
        fun _ _ _ _ => rfl, by omega⟩
    | succ v ih =>
      intro st hst
      have hnz : st.regs src ≠ 0 := by omega
      have hstep := Exec.seq (Exec.dec (n := n) src st)
        (Exec.seq (Exec.inc (n := n) dst _) (Exec.inc (n := n) tmp _))
      set st1 : AbsState R N :=
        { regs := Function.update (Function.update (Function.update st.regs src (st.regs src - 1)) dst (Function.update st.regs src (st.regs src - 1) dst + 1)) tmp (Function.update (Function.update st.regs src (st.regs src - 1)) dst (Function.update st.regs src (st.regs src - 1) dst + 1) tmp + 1)
          inPosM := st.inPosM
          qN := st.qN
          bankPos := st.bankPos
          bankTape := st.bankTape
          bankVis := st.bankVis
          out := st.out
          maxReg := max (max st.maxReg (Function.update st.regs src (st.regs src - 1) dst + 1)) (Function.update (Function.update st.regs src (st.regs src - 1)) dst (Function.update st.regs src (st.regs src - 1) dst + 1) tmp + 1) }
      have h1src : st1.regs src = v := by simp [st1, h3, h1.symm, hst]
      have h1dst : st1.regs dst = st.regs dst + 1 := by simp [st1, h2, h1]
      have h1tmp : st1.regs tmp = st.regs tmp + 1 := by simp [st1, h2.symm, h3.symm]
      have h1mx : st1.maxReg = max (max st.maxReg (st.regs dst + 1)) (st.regs tmp + 1) := by
        simp [st1, h1, h2.symm, h3.symm]
      obtain ⟨st', hex, hsim, hout, hsrc', hdst', htmp', hoth, hmx⟩ := ih st1 h1src
      refine ⟨st', Exec.whilePos_pos hnz hstep hex, hsim, hout, hsrc', by omega, by omega, ?_, by omega⟩
      intro q hqd hqs hqt; rw [hoth q hqd hqs hqt]; simp [st1, hqd, hqs, hqt]
  obtain ⟨s2, hex2, hsim2, hout2, h2s, h2d, h2t, h2o, h2m⟩ := hloop (s.regs src) s1 h1s
  obtain ⟨s3, hex3, hsim3, hout3, h3s, h3t, h3o, h3m⟩ := stMoveAdd_exec N n src tmp h3 s2
  refine ⟨s3, Exec.seq hex1 (Exec.seq hex2 hex3), hsim1.trans (hsim2.trans hsim3),
    hout3.trans (hout2.trans hout1), ?_, ?_, h3t, ?_, ?_⟩
  · rw [h3o dst h1 h2, h2d, h1d]
  · rw [h3s, h2s, h2t, h1t]; omega
  · intro q hqd hqt
    by_cases hqs : q = src
    · subst hqs; rw [h3s, h2s, h2t, h1t]; omega
    · rw [h3o q hqs hqt, h2o q hqd hqs hqt, h1o q hqt]
  · rw [h2s, h2t, h1t] at h3m; rw [h1d, h1t] at h2m; omega

private lemma stSubTo_exec {R : ℕ} (N : Machine) (n : ℕ) (dst src tmp : Fin R)
    (h1 : dst ≠ src) (h2 : dst ≠ tmp) (h3 : src ≠ tmp) (s : AbsState R N) :
    ∃ s', Exec N n (stSubTo dst src tmp) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = s.regs dst - s.regs src ∧ s'.regs src = s.regs src ∧ s'.regs tmp = 0 ∧
      (∀ q, q ≠ dst → q ≠ tmp → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (s.regs src) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1t, h1o, h1m⟩ := stClear_exec N n tmp s
  have h1d : s1.regs dst = s.regs dst := h1o dst h2
  have h1s : s1.regs src = s.regs src := h1o src h3
  have hloop : ∀ (v : ℕ) (st : AbsState R N), st.regs src = v →
      ∃ st', Exec N n (.whilePos src (stSeqs [.dec src, .dec dst, .inc tmp])) st st' ∧
        SameSim st st' ∧ st'.out = st.out ∧
        st'.regs src = 0 ∧ st'.regs dst = st.regs dst - v ∧ st'.regs tmp = st.regs tmp + v ∧
        (∀ q, q ≠ dst → q ≠ src → q ≠ tmp → st'.regs q = st.regs q) ∧
        st'.maxReg ≤ max st.maxReg (st.regs tmp + v) := by
    intro v
    induction v with
    | zero =>
      intro st hst
      exact ⟨st, Exec.whilePos_zero hst, SameSim.refl st, rfl, hst, by omega, by omega,
        fun _ _ _ _ => rfl, by omega⟩
    | succ v ih =>
      intro st hst
      have hnz : st.regs src ≠ 0 := by omega
      have hstep := Exec.seq (Exec.dec (n := n) src st)
        (Exec.seq (Exec.dec (n := n) dst _) (Exec.inc (n := n) tmp _))
      set st1 : AbsState R N :=
        { regs := Function.update (Function.update (Function.update st.regs src (st.regs src - 1)) dst (Function.update st.regs src (st.regs src - 1) dst - 1)) tmp (Function.update (Function.update st.regs src (st.regs src - 1)) dst (Function.update st.regs src (st.regs src - 1) dst - 1) tmp + 1)
          inPosM := st.inPosM
          qN := st.qN
          bankPos := st.bankPos
          bankTape := st.bankTape
          bankVis := st.bankVis
          out := st.out
          maxReg := max st.maxReg (Function.update (Function.update st.regs src (st.regs src - 1)) dst (Function.update st.regs src (st.regs src - 1) dst - 1) tmp + 1) }
      have h1src : st1.regs src = v := by simp [st1, h3, h1.symm, hst]
      have h1dst : st1.regs dst = st.regs dst - 1 := by simp [st1, h2, h1]
      have h1tmp : st1.regs tmp = st.regs tmp + 1 := by simp [st1, h2.symm, h3.symm]
      have h1mx : st1.maxReg = max st.maxReg (st.regs tmp + 1) := by simp [st1, h2.symm, h3.symm]
      obtain ⟨st', hex, hsim, hout, hsrc', hdst', htmp', hoth, hmx⟩ := ih st1 h1src
      refine ⟨st', Exec.whilePos_pos hnz hstep hex, hsim, hout, hsrc', by omega, by omega, ?_, by omega⟩
      intro q hqd hqs hqt; rw [hoth q hqd hqs hqt]; simp [st1, hqd, hqs, hqt]
  obtain ⟨s2, hex2, hsim2, hout2, h2s, h2d, h2t, h2o, h2m⟩ := hloop (s.regs src) s1 h1s
  obtain ⟨s3, hex3, hsim3, hout3, h3s, h3t, h3o, h3m⟩ := stMoveAdd_exec N n src tmp h3 s2
  refine ⟨s3, Exec.seq hex1 (Exec.seq hex2 hex3), hsim1.trans (hsim2.trans hsim3),
    hout3.trans (hout2.trans hout1), ?_, ?_, h3t, ?_, ?_⟩
  · rw [h3o dst h1 h2, h2d, h1d]
  · rw [h3s, h2s, h2t, h1t]; omega
  · intro q hqd hqt
    by_cases hqs : q = src
    · subst hqs; rw [h3s, h2s, h2t, h1t]; omega
    · rw [h3o q hqs hqt, h2o q hqd hqs hqt, h1o q hqt]
  · rw [h2s, h2t, h1t] at h3m; rw [h1t] at h2m; omega

private lemma stMul_exec {R : ℕ} (N : Machine) (n : ℕ) (dst a b t0 t1 : Fin R)
    (hda : dst ≠ a) (hdb : dst ≠ b) (hdt0 : dst ≠ t0) (hdt1 : dst ≠ t1)
    (hat0 : a ≠ t0) (hat1 : a ≠ t1) (hbt0 : b ≠ t0) (hbt1 : b ≠ t1) (ht01 : t0 ≠ t1)
    (s : AbsState R N) :
    ∃ s', Exec N n (stMul dst a b t0 t1) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = s.regs a * s.regs b ∧
      (∀ q, q ≠ dst → q ≠ t0 → q ≠ t1 → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (max (s.regs a) (s.regs a * s.regs b)) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1d, h1o, h1m⟩ := stClear_exec N n dst s
  obtain ⟨s2, hex2, hsim2, hout2, h2t0, _, _, h2o, h2m⟩ := stCopy_exec N n t0 a t1 hat0.symm ht01 hat1 s1
  have h2d : s2.regs dst = 0 := by rw [h2o dst hdt0 hdt1, h1d]
  have h2b : s2.regs b = s.regs b := by rw [h2o b hbt0 hbt1, h1o b hdb.symm]
  have h2a : s2.regs a = s.regs a := by rw [h2o a hat0 hat1, h1o a hda.symm]
  have h2t0' : s2.regs t0 = s.regs a := by rw [h2t0, h1o a hda.symm]
  have hloop : ∀ (v : ℕ) (st : AbsState R N), st.regs t0 = v → st.regs b = s.regs b →
      ∃ st', Exec N n (.whilePos t0 (.seq (.dec t0) (stAddTo dst b t1))) st st' ∧
        SameSim st st' ∧ st'.out = st.out ∧
        st'.regs dst = st.regs dst + v * s.regs b ∧
        (∀ q, q ≠ dst → q ≠ t0 → q ≠ t1 → st'.regs q = st.regs q) ∧
        st'.maxReg ≤ max st.maxReg (st.regs dst + v * s.regs b) := by
    intro v
    induction v with
    | zero =>
      intro st hst _
      exact ⟨st, Exec.whilePos_zero hst, SameSim.refl st, rfl, by simp, fun _ _ _ _ => rfl, by omega⟩
    | succ v ih =>
      intro st hst hstb
      have hnz : st.regs t0 ≠ 0 := by omega
      have hdec := Exec.dec (n := n) t0 st
      set st1 : AbsState R N := { st with regs := Function.update st.regs t0 (st.regs t0 - 1) }
      obtain ⟨st2, hexA, hsimA, houtA, h2dst, h2b', _, h2oA, h2mA⟩ := stAddTo_exec N n dst b t1 hdb hdt1 hbt1 st1
      have hst2t0 : st2.regs t0 = v := by rw [h2oA t0 hdt0.symm ht01]; simp [st1, hst]
      have hst2b : st2.regs b = s.regs b := by rw [h2b']; simp [st1, hbt0, hstb]
      have hst2d : st2.regs dst = st.regs dst + s.regs b := by rw [h2dst]; simp [st1, hdt0, hbt0, hstb]
      obtain ⟨st', hex, hsim, hout, hdst', hoth, hmx⟩ := ih st2 hst2t0 hst2b
      refine ⟨st', Exec.whilePos_pos hnz (Exec.seq hdec hexA) hex, hsimA.trans hsim, hout.trans houtA, ?_, ?_, ?_⟩
      · rw [hdst', hst2d, Nat.succ_mul]; omega
      · intro q hqd hqt0 hqt1; rw [hoth q hqd hqt0 hqt1, h2oA q hqd hqt1]; simp [st1, hqt0]
      · have : st2.maxReg ≤ max st.maxReg (st.regs dst + s.regs b) := by
          simpa [st1, hdt0, hbt0, hstb] using h2mA
        rw [hst2d] at hmx
        have hmul : (v + 1) * s.regs b = v * s.regs b + s.regs b := Nat.succ_mul v (s.regs b)
        omega
  obtain ⟨s3, hex3, hsim3, hout3, h3d, h3o, h3m⟩ := hloop (s.regs a) s2 h2t0' h2b
  refine ⟨s3, Exec.seq hex1 (Exec.seq hex2 hex3), (hsim1.trans hsim2).trans hsim3,
    hout3.trans (hout2.trans hout1), by rw [h3d, h2d, zero_add], ?_, ?_⟩
  · intro q hqd hqt0 hqt1; rw [h3o q hqd hqt0 hqt1, h2o q hqt0 hqt1, h1o q hqd]
  · rw [h2d, zero_add] at h3m; rw [h1o a hda.symm] at h2m; omega

private lemma stCmpLt_exec {R : ℕ} (N : Machine) (n : ℕ) (dst a b t0 t1 : Fin R)
    (hdt0 : dst ≠ t0) (_hdt1 : dst ≠ t1) (hat0 : a ≠ t0) (hat1 : a ≠ t1)
    (hbt0 : b ≠ t0) (hbt1 : b ≠ t1) (ht01 : t0 ≠ t1)
    (s : AbsState R N) :
    ∃ s', Exec N n (stCmpLt dst a b t0 t1) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = (if s.regs a < s.regs b then 1 else 0) ∧
      (∀ q, q ≠ dst → q ≠ t0 → q ≠ t1 → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (max (s.regs a) (max (s.regs b) 1)) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1t0, _, _, h1o, h1m⟩ := stCopy_exec N n t0 b t1 hbt0.symm ht01 hbt1 s
  obtain ⟨s2, hex2, hsim2, hout2, h2t0, _, _, h2o, h2m⟩ := stSubTo_exec N n t0 a t1 hat0.symm ht01 hat1 s1
  have h1a : s1.regs a = s.regs a := h1o a hat0 hat1
  have h2t0' : s2.regs t0 = s.regs b - s.regs a := by rw [h2t0, h1t0, h1a]
  obtain ⟨s3, hex3, hsim3, hout3, h3d, h3o, h3m⟩ := stClear_exec N n dst s2
  have h3t0 : s3.regs t0 = s.regs b - s.regs a := by rw [h3o t0 hdt0.symm, h2t0']
  have hif : ∃ s4, Exec N n (.ifZero t0 .nop (.inc dst)) s3 s4 ∧ SameSim s3 s4 ∧ s4.out = s3.out ∧
      s4.regs dst = (if s.regs a < s.regs b then 1 else 0) ∧
      (∀ q, q ≠ dst → s4.regs q = s3.regs q) ∧ s4.maxReg ≤ max s3.maxReg 1 := by
    by_cases hlt : s.regs a < s.regs b
    · have hnz : s3.regs t0 ≠ 0 := by omega
      refine ⟨_, Exec.ifZero_false hnz (Exec.inc dst s3), SameSim.refl s3, rfl,
        by simp [hlt, h3d], fun q hq => by simp [hq], by simp [h3d]⟩
    · have hz : s3.regs t0 = 0 := by omega
      exact ⟨s3, Exec.ifZero_true hz (Exec.nop s3), SameSim.refl s3, rfl,
        by simp [hlt, h3d], fun _ _ => rfl, le_max_left _ _⟩
  obtain ⟨s4, hex4, hsim4, hout4, h4d, h4o, h4m⟩ := hif
  obtain ⟨s5, hex5, hsim5, hout5, _, h5o, h5m⟩ := stClear_exec N n t0 s4
  refine ⟨s5, Exec.seq hex1 (Exec.seq hex2 (Exec.seq hex3 (Exec.seq hex4 hex5))),
    ((hsim1.trans hsim2).trans (hsim3.trans hsim4)).trans hsim5,
    hout5.trans (hout4.trans (hout3.trans (hout2.trans hout1))),
    by rw [h5o dst hdt0, h4d], ?_, by rw [h1a] at h2m; omega⟩
  intro q hqd hqt0 hqt1
  rw [h5o q hqt0, h4o q hqd, h3o q hqd, h2o q hqt0 hqt1, h1o q hqt0 hqt1]

private lemma stCmpNe_exec {R : ℕ} (N : Machine) (n : ℕ) (dst a b t0 t1 : Fin R)
    (hda : dst ≠ a) (hdb : dst ≠ b) (hdt0 : dst ≠ t0) (hdt1 : dst ≠ t1)
    (hat0 : a ≠ t0) (hat1 : a ≠ t1) (hbt0 : b ≠ t0) (hbt1 : b ≠ t1) (ht01 : t0 ≠ t1)
    (s : AbsState R N) :
    ∃ s', Exec N n (stCmpNe dst a b t0 t1) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = (if s.regs a ≠ s.regs b then 1 else 0) ∧
      (∀ q, q ≠ dst → q ≠ t0 → q ≠ t1 → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (max (s.regs a) (max (s.regs b) 1)) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1d, h1o, h1m⟩ :=
    stCmpLt_exec N n dst a b t0 t1 hdt0 hdt1 hat0 hat1 hbt0 hbt1 ht01 s
  have h1a : s1.regs a = s.regs a := h1o a hda.symm hat0 hat1
  have h1b : s1.regs b = s.regs b := h1o b hdb.symm hbt0 hbt1
  by_cases hlt : s.regs a < s.regs b
  · have hne : s.regs a ≠ s.regs b := by omega
    have hnz : s1.regs dst ≠ 0 := by rw [h1d, if_pos hlt]; omega
    refine ⟨s1, Exec.seq hex1 (Exec.ifZero_false hnz (Exec.nop s1)), hsim1, hout1,
      by rw [h1d, if_pos hlt, if_pos hne], h1o, h1m⟩
  · have hz : s1.regs dst = 0 := by rw [h1d, if_neg hlt]
    obtain ⟨s2, hex2, hsim2, hout2, h2d, h2o, h2m⟩ :=
      stCmpLt_exec N n dst b a t0 t1 hdt0 hdt1 hbt0 hbt1 hat0 hat1 ht01 s1
    refine ⟨s2, Exec.seq hex1 (Exec.ifZero_true hz hex2), hsim1.trans hsim2, hout2.trans hout1, ?_, ?_, ?_⟩
    · rw [h2d, h1a, h1b]
      by_cases hgt : s.regs b < s.regs a
      · rw [if_pos hgt, if_pos (by omega)]
      · rw [if_neg hgt, if_neg (by omega)]
    · intro q hqd hqt0 hqt1; rw [h2o q hqd hqt0 hqt1, h1o q hqd hqt0 hqt1]
    · rw [h1a, h1b] at h2m; omega

private lemma stDiv_exec {R : ℕ} (N : Machine) (n : ℕ) (dst a b t0 t1 t2 t3 : Fin R)
    (hda : dst ≠ a) (hdb : dst ≠ b) (hdt0 : dst ≠ t0) (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2) (hdt3 : dst ≠ t3)
    (hat0 : a ≠ t0) (hat1 : a ≠ t1) (_hat2 : a ≠ t2) (_hat3 : a ≠ t3)
    (hbt0 : b ≠ t0) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (hbt3 : b ≠ t3)
    (ht01 : t0 ≠ t1) (ht02 : t0 ≠ t2) (ht03 : t0 ≠ t3)
    (ht12 : t1 ≠ t2) (ht13 : t1 ≠ t3) (ht23 : t2 ≠ t3)
    (s : AbsState R N) (hbpos : 0 < s.regs b) :
    ∃ s', Exec N n (stDiv dst a b t0 t1 t2 t3) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = s.regs a / s.regs b ∧
      (∀ q, q ≠ dst → q ≠ t0 → q ≠ t1 → q ≠ t2 → q ≠ t3 → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (max (s.regs a) (max (s.regs b) 1)) := by
  let setCont : Stmt R := stSeqs [stCmpLt t1 t0 b t2 t3, stSetConst t2 1, .ifZero t1 .nop (.dec t2)]
  have hcont : ∀ st : AbsState R N,
      ∃ st', Exec N n setCont st st' ∧ SameSim st st' ∧ st'.out = st.out ∧
        st'.regs t2 = (if st.regs b ≤ st.regs t0 then 1 else 0) ∧
        (∀ q, q ≠ t1 → q ≠ t2 → q ≠ t3 → st'.regs q = st.regs q) ∧
        st'.maxReg ≤ max st.maxReg (max (st.regs t0) (max (st.regs b) 1)) := by
    intro st
    obtain ⟨u1, hu1, hs1, ho1, hr1, hoth1, hm1⟩ :=
      stCmpLt_exec N n t1 t0 b t2 t3 ht12 ht13 ht02 ht03 hbt2 hbt3 ht23 st
    obtain ⟨u2, hu2, hs2, ho2, hr2, hoth2, hm2⟩ := stSetConst_exec N n t2 1 u1
    have hu2t1 : u2.regs t1 = if st.regs t0 < st.regs b then 1 else 0 := by rw [hoth2 t1 ht12, hr1]
    by_cases hle : st.regs b ≤ st.regs t0
    · have hz : u2.regs t1 = 0 := by rw [hu2t1, if_neg (by omega)]
      refine ⟨u2, Exec.seq hu1 (Exec.seq hu2 (Exec.ifZero_true hz (Exec.nop u2))),
        hs1.trans hs2, ho2.trans ho1, by rw [hr2, if_pos hle], ?_, by omega⟩
      intro q hq1 hq2 hq3; rw [hoth2 q hq2, hoth1 q hq1 hq2 hq3]
    · have hnz : u2.regs t1 ≠ 0 := by rw [hu2t1, if_pos (by omega)]; omega
      refine ⟨_, Exec.seq hu1 (Exec.seq hu2 (Exec.ifZero_false hnz (Exec.dec t2 u2))),
        hs1.trans hs2, ho2.trans ho1, by simp [hr2, hle], ?_, by dsimp only; omega⟩
      intro q hq1 hq2 hq3; simp [hq2, hoth2 q hq2, hoth1 q hq1 hq2 hq3]
  obtain ⟨s1, hex1, hsim1, hout1, h1d, h1o, h1m⟩ := stClear_exec N n dst s
  obtain ⟨s2, hex2, hsim2, hout2, h2t0, _, _, h2o, h2m⟩ := stCopy_exec N n t0 a t1 hat0.symm ht01 hat1 s1
  obtain ⟨s3, hex3, hsim3, hout3, h3t2, h3o, h3m⟩ := hcont s2
  have h2b : s2.regs b = s.regs b := by rw [h2o b hbt0 hbt1, h1o b hdb.symm]
  have h2d : s2.regs dst = 0 := by rw [h2o dst hdt0 hdt1, h1d]
  have h2t0' : s2.regs t0 = s.regs a := by rw [h2t0, h1o a hda.symm]
  have h3b : s3.regs b = s.regs b := by rw [h3o b hbt1 hbt2 hbt3, h2b]
  have h3d : s3.regs dst = 0 := by rw [h3o dst hdt1 hdt2 hdt3, h2d]
  have h3t0 : s3.regs t0 = s.regs a := by rw [h3o t0 ht01 ht02 ht03, h2t0']
  have hloop : ∀ (v : ℕ) (st : AbsState R N), v ≤ s.regs a → st.regs t0 = v → st.regs b = s.regs b →
      st.regs t2 = (if s.regs b ≤ v then 1 else 0) →
      st.regs dst + v / s.regs b ≤ s.regs a →
      ∃ st', Exec N n (.whilePos t2 (stSeqs [stSubTo t0 b t3, .inc dst, setCont])) st st' ∧
        SameSim st st' ∧ st'.out = st.out ∧
        st'.regs dst = st.regs dst + v / s.regs b ∧
        (∀ q, q ≠ dst → q ≠ t0 → q ≠ t1 → q ≠ t2 → q ≠ t3 → st'.regs q = st.regs q) ∧
        st'.maxReg ≤ max st.maxReg (max (s.regs a) (max (s.regs b) 1)) := by
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih =>
      intro st hv_a hst0 hstb hst2 hle_a
      by_cases hge : s.regs b ≤ v
      · have hnz : st.regs t2 ≠ 0 := by rw [hst2, if_pos hge]; omega
        obtain ⟨u1, hu1, hs1, ho1, h1t0, h1b, _, h1o, hm1⟩ := stSubTo_exec N n t0 b t3 hbt0.symm ht03 hbt3 st
        have hinc := Exec.inc (n := n) dst u1
        set u2 : AbsState R N :=
          { u1 with regs := Function.update u1.regs dst (u1.regs dst + 1), maxReg := max u1.maxReg (u1.regs dst + 1) }
        obtain ⟨u3, hu3, hs3, ho3, h3t2', h3o', hm3⟩ := hcont u2
        have hu1d : u1.regs dst = st.regs dst := h1o dst hdt0 hdt3
        have hu2d : u2.regs dst = st.regs dst + 1 := by simp [u2, hu1d]
        have hu2t0 : u2.regs t0 = v - s.regs b := by simp [u2, hdt0.symm, h1t0, hst0, hstb]
        have hu2b : u2.regs b = s.regs b := by simp [u2, hdb.symm, h1b, hstb]
        have hdiv_step : v / s.regs b = (v - s.regs b) / s.regs b + 1 := Nat.div_eq_sub_div hbpos hge
        have hu3t0 : u3.regs t0 = v - s.regs b := by rw [h3o' t0 ht01 ht02 ht03, hu2t0]
        have hu3b : u3.regs b = s.regs b := by rw [h3o' b hbt1 hbt2 hbt3, hu2b]
        have hu3d : u3.regs dst = st.regs dst + 1 := by rw [h3o' dst hdt1 hdt2 hdt3, hu2d]
        have hu3t2 : u3.regs t2 = if s.regs b ≤ v - s.regs b then 1 else 0 := by rw [h3t2', hu2b, hu2t0]
        obtain ⟨st', hex, hsim, hout, hdst', hoth, hmx⟩ :=
          ih (v - s.regs b) (by omega) u3 (by omega) hu3t0 hu3b hu3t2 (by omega)
        refine ⟨st', Exec.whilePos_pos hnz (Exec.seq hu1 (Exec.seq hinc hu3)) hex,
          (hs1.trans hs3).trans hsim, hout.trans (ho3.trans ho1), by omega, ?_, ?_⟩
        · intro q hqd hqt0 hqt1 hqt2 hqt3
          rw [hoth q hqd hqt0 hqt1 hqt2 hqt3, h3o' q hqt1 hqt2 hqt3]
          simp [u2, hqd, h1o q hqt0 hqt3]
        · have hm1' : u1.maxReg ≤ max st.maxReg (s.regs b) := by rwa [hstb] at hm1
          have hdiv_pos : 1 ≤ v / s.regs b := by rw [hdiv_step]; exact Nat.succ_pos _
          have hdst_le : st.regs dst + 1 ≤ s.regs a := (Nat.add_le_add_left hdiv_pos _).trans hle_a
          have hm2' : u2.maxReg ≤ max st.maxReg (max (s.regs a) (max (s.regs b) 1)) := by
            have hu2m : u2.maxReg = max u1.maxReg (st.regs dst + 1) := by simp [u2, hu1d]
            omega
          have hm3' : u3.maxReg ≤ max u2.maxReg (max (v - s.regs b) (max (s.regs b) 1)) := by
            rw [hu2t0, hu2b] at hm3; omega
          omega
      · have hz : st.regs t2 = 0 := by rw [hst2, if_neg hge]
        have hdiv0 : v / s.regs b = 0 := Nat.div_eq_of_lt (by omega)
        exact ⟨st, Exec.whilePos_zero hz, SameSim.refl st, rfl, by simp [hdiv0],
          fun _ _ _ _ _ _ => rfl, by omega⟩
  have hdiv_le : 0 + s.regs a / s.regs b ≤ s.regs a := by
    have := Nat.div_le_self (s.regs a) (s.regs b); omega
  obtain ⟨s4, hex4, hsim4, hout4, h4d, h4o, h4m⟩ := hloop (s.regs a) s3 (le_refl _) h3t0 h3b (by rw [h3t2, h2b, h2t0']) (by omega)
  obtain ⟨s5, hex5, hsim5, hout5, _, h5o, h5m⟩ := stClear_exec N n t0 s4
  obtain ⟨s6, hex6, hsim6, hout6, _, h6o, h6m⟩ := stClear_exec N n t1 s5
  refine ⟨s6, Exec.seq hex1 (Exec.seq hex2 (Exec.seq hex3 (Exec.seq hex4 (Exec.seq hex5 hex6)))),
    (((hsim1.trans hsim2).trans (hsim3.trans hsim4)).trans hsim5).trans hsim6,
    hout6.trans (hout5.trans (hout4.trans (hout3.trans (hout2.trans hout1)))),
    by rw [h6o dst hdt1, h5o dst hdt0, h4d, h3d, zero_add], ?_, ?_⟩
  · intro q hqd hqt0 hqt1 hqt2 hqt3
    rw [h6o q hqt1, h5o q hqt0, h4o q hqd hqt0 hqt1 hqt2 hqt3, h3o q hqt1 hqt2 hqt3,
      h2o q hqt0 hqt1, h1o q hqd]
  · rw [h2t0', h2b] at h3m; rw [h1o a hda.symm] at h2m; omega

private lemma stPow2Ceil_exec {R : ℕ} (N : Machine) (n : ℕ) (dst a t0 t1 t2 : Fin R)
    (hda : dst ≠ a) (hdt0 : dst ≠ t0) (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2)
    (hat0 : a ≠ t0) (hat1 : a ≠ t1) (hat2 : a ≠ t2)
    (ht01 : t0 ≠ t1) (ht02 : t0 ≠ t2) (ht12 : t1 ≠ t2)
    (s : AbsState R N) :
    ∃ s', Exec N n (stPow2Ceil dst a t0 t1 t2) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = pow2Ceil (s.regs a) ∧
      (∀ q, q ≠ dst → q ≠ t0 → q ≠ t1 → q ≠ t2 → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (2 * s.regs a + 1) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1d, h1o, h1m⟩ := stSetConst_exec N n dst 1 s
  have h1a : s1.regs a = s.regs a := h1o a hda.symm
  obtain ⟨s2, hex2, hsim2, hout2, h2t0, h2o, h2m⟩ :=
    stCmpLt_exec N n t0 dst a t1 t2 ht01 ht02 hdt1 hdt2 hat1 hat2 ht12 s1
  have h2d : s2.regs dst = 1 := by rw [h2o dst hdt0 hdt1 hdt2, h1d]
  have h2a : s2.regs a = s.regs a := by rw [h2o a hat0 hat1 hat2, h1a]
  have h2t0' : s2.regs t0 = if 1 < s.regs a then 1 else 0 := by rw [h2t0, h1d, h1a]
  set L := pow2CeilLog (s.regs a)
  have hpow_le : ∀ k ≤ L, 2 ^ k ≤ 2 * s.regs a + 1 := by
    intro k hk
    exact (Nat.pow_le_pow_right (by omega) hk).trans (pow2Ceil_le' (s.regs a))
  have hlt_iff : ∀ k < L, 2 ^ k < s.regs a := by
    intro k hk
    unfold L pow2CeilLog at hk
    split_ifs at hk with ha1
    · omega
    · have hk' : k ≤ Nat.log2 (s.regs a - 1) := by omega
      have h1 : 2 ^ k ≤ 2 ^ Nat.log2 (s.regs a - 1) := Nat.pow_le_pow_right (by omega) hk'
      have h2 : 2 ^ Nat.log2 (s.regs a - 1) ≤ s.regs a - 1 := Nat.log2_self_le (by omega)
      omega
  have hloop : ∀ (rem : ℕ) (k : ℕ) (st : AbsState R N),
      k + rem = L → st.regs dst = 2 ^ k → st.regs a = s.regs a →
      st.regs t0 = (if 2 ^ k < s.regs a then 1 else 0) →
      ∃ st', Exec N n (.whilePos t0 (stSeqs [stCopy t1 dst t2, stAddTo dst t1 t2, stCmpLt t0 dst a t1 t2])) st st' ∧
        SameSim st st' ∧ st'.out = st.out ∧
        st'.regs dst = 2 ^ L ∧
        (∀ q, q ≠ dst → q ≠ t0 → q ≠ t1 → q ≠ t2 → st'.regs q = st.regs q) ∧
        st'.maxReg ≤ max st.maxReg (2 * s.regs a + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro k st hkl hstd hsta hst0
      have hkeq : k = L := by omega
      subst hkeq
      have hge : ¬ (2 ^ L < s.regs a) := by
        have := le_pow2Ceil' (s.regs a); unfold pow2Ceil at this; unfold L; omega
      have hz : st.regs t0 = 0 := by rw [hst0, if_neg hge]
      exact ⟨st, Exec.whilePos_zero hz, SameSim.refl st, rfl, hstd, fun _ _ _ _ _ => rfl, le_max_left _ _⟩
    | succ rem ih =>
      intro k st hkl hstd hsta hst0
      have hlt : 2 ^ k < s.regs a := hlt_iff k (by omega)
      have hnz : st.regs t0 ≠ 0 := by rw [hst0, if_pos hlt]; omega
      obtain ⟨u1, hu1, hs1, ho1, h1t1, h1dst, _, h1o, hm1⟩ := stCopy_exec N n t1 dst t2 hdt1.symm ht12 hdt2 st
      obtain ⟨u2, hu2, hs2, ho2, h2dst, _, _, h2o', hm2⟩ := stAddTo_exec N n dst t1 t2 hdt1 hdt2 ht12 u1
      obtain ⟨u3, hu3, hs3, ho3, h3t0, h3o, hm3⟩ :=
        stCmpLt_exec N n t0 dst a t1 t2 ht01 ht02 hdt1 hdt2 hat1 hat2 ht12 u2
      have hu2d : u2.regs dst = 2 ^ (k + 1) := by rw [h2dst, h1dst, h1t1, hstd, Nat.pow_succ]; omega
      have hu2a : u2.regs a = s.regs a := by rw [h2o' a hda.symm hat2, h1o a hat1 hat2, hsta]
      have hu3d : u3.regs dst = 2 ^ (k + 1) := by rw [h3o dst hdt0 hdt1 hdt2, hu2d]
      have hu3a : u3.regs a = s.regs a := by rw [h3o a hat0 hat1 hat2, hu2a]
      have hu3t0 : u3.regs t0 = if 2 ^ (k + 1) < s.regs a then 1 else 0 := by rw [h3t0, hu2d, hu2a]
      obtain ⟨st', hex, hsim, hout, hdst', hoth, hmx⟩ := ih (k + 1) u3 (by omega) hu3d hu3a hu3t0
      refine ⟨st', Exec.whilePos_pos hnz (Exec.seq hu1 (Exec.seq hu2 hu3)) hex,
        (hs1.trans hs2).trans (hs3.trans hsim), hout.trans (ho3.trans (ho2.trans ho1)), hdst', ?_, ?_⟩
      · intro q hqd hqt0 hqt1 hqt2
        rw [hoth q hqd hqt0 hqt1 hqt2, h3o q hqt0 hqt1 hqt2, h2o' q hqd hqt2, h1o q hqt1 hqt2]
      · have hpk1 : 2 ^ (k + 1) ≤ 2 * s.regs a + 1 := hpow_le (k + 1) (by omega)
        rw [hstd] at hm1; rw [h1dst, h1t1, hstd] at hm2; rw [hu2d, hu2a] at hm3
        have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        omega
  obtain ⟨s3, hex3, hsim3, hout3, h3d, h3o, h3m⟩ := hloop L 0 s2 (by omega) h2d h2a h2t0'
  refine ⟨s3, Exec.seq hex1 (Exec.seq hex2 hex3), (hsim1.trans hsim2).trans hsim3,
    hout3.trans (hout2.trans hout1), h3d, ?_, ?_⟩
  · intro q hqd hqt0 hqt1 hqt2; rw [h3o q hqd hqt0 hqt1 hqt2, h2o q hqt0 hqt1 hqt2, h1o q hqd]
  · rw [h1d, h1a] at h2m; omega

private lemma stEmitBits_exec {R : ℕ} (N : Machine) (n : ℕ) (bs : List Bool) (s : AbsState R N) :
    ∃ s', Exec N n (stEmitBits bs) s s' ∧ SameSim s s' ∧ s'.out = s.out ++ bs ∧
      s'.regs = s.regs ∧ s'.maxReg ≤ s.maxReg := by
  induction bs generalizing s with
  | nil =>
    exact ⟨s, Exec.nop s, SameSim.refl s, by simp, rfl, le_refl _⟩
  | cons b bs ih =>
    have he := Exec.emit (n := n) b s
    obtain ⟨s', hex, hsim, hout, hregs, hmx⟩ := ih { s with out := s.out ++ [b] }
    exact ⟨s', Exec.seq he hex, hsim, by simpa [List.append_assoc] using hout, hregs, hmx⟩

private lemma stEmitCodeNat_exec {R : ℕ} (N : Machine) (n : ℕ) (r tmp : Fin R) (hne : r ≠ tmp)
    (s : AbsState R N) :
    ∃ s', Exec N n (stEmitCodeNat r tmp) s s' ∧ SameSim s s' ∧
      s'.out = s.out ++ codeNat (s.regs r) ∧
      (∀ q, q ≠ tmp → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (s.regs r) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1t, h1o, h1m⟩ := stClear_exec N n tmp s
  have h1r : s1.regs r = s.regs r := h1o r hne
  have hloop : ∀ (v : ℕ) (st : AbsState R N), st.regs r = v →
      ∃ st', Exec N n (.whilePos r (stSeqs [.dec r, .inc tmp, .emit true])) st st' ∧
        SameSim st st' ∧ st'.out = st.out ++ List.replicate v true ∧
        st'.regs r = 0 ∧ st'.regs tmp = st.regs tmp + v ∧
        (∀ q, q ≠ r → q ≠ tmp → st'.regs q = st.regs q) ∧
        st'.maxReg ≤ max st.maxReg (st.regs tmp + v) := by
    intro v
    induction v with
    | zero =>
      intro st hst
      exact ⟨st, Exec.whilePos_zero hst, SameSim.refl st, by simp, hst, by omega,
        fun _ _ _ => rfl, by omega⟩
    | succ v ih =>
      intro st hst
      have hnz : st.regs r ≠ 0 := by omega
      have hstep := Exec.seq (Exec.dec (n := n) r st)
        (Exec.seq (Exec.inc (n := n) tmp _) (Exec.emit true _))
      set st1 : AbsState R N :=
        { st with
          regs := Function.update (Function.update st.regs r (st.regs r - 1)) tmp
            (Function.update st.regs r (st.regs r - 1) tmp + 1)
          out := st.out ++ [true]
          maxReg := max st.maxReg (Function.update st.regs r (st.regs r - 1) tmp + 1) }
      have h1r' : st1.regs r = v := by simp [st1, hne, hst]
      have h1t' : st1.regs tmp = st.regs tmp + 1 := by simp [st1, hne.symm]
      have h1mx : st1.maxReg = max st.maxReg (st.regs tmp + 1) := by simp [st1, hne.symm]
      obtain ⟨st', hex, hsim, hout, hr', ht', hoth, hmx⟩ := ih st1 h1r'
      refine ⟨st', Exec.whilePos_pos hnz hstep hex, hsim, ?_, hr', by omega, ?_, by omega⟩
      · rw [hout]; simp [st1, List.replicate_succ]
      · intro q hqr hqt; rw [hoth q hqr hqt]; simp [st1, hqr, hqt]
  obtain ⟨s2, hex2, hsim2, hout2, h2r, h2t, h2o, h2m⟩ := hloop (s.regs r) s1 h1r
  have he := Exec.emit (n := n) false s2
  set s3 : AbsState R N := { s2 with out := s2.out ++ [false] }
  obtain ⟨s4, hex4, hsim4, hout4, h4r, _, h4o, h4m⟩ := stMoveAdd_exec N n r tmp hne s3
  refine ⟨s4, Exec.seq hex1 (Exec.seq hex2 (Exec.seq he hex4)),
    (hsim1.trans hsim2).trans hsim4, ?_, ?_, ?_⟩
  · rw [hout4]; simp only [s3, hout2, hout1, codeNat, List.append_assoc]
  · intro q hqt
    by_cases hqr : q = r
    · subst hqr; rw [h4r]; simp only [s3, h2r, h2t, h1t]; omega
    · rw [h4o q hqr hqt]; simp only [s3]; rw [h2o q hqr hqt, h1o q hqt]
  · simp only [s3, h2r, h2t, h1t] at h4m; rw [h1t] at h2m; omega

private lemma stEmitConst_exec {R : ℕ} (N : Machine) (n : ℕ) (b : Bool) (s : AbsState R N) :
    ∃ s', Exec N n (stEmitConst b) s s' ∧ SameSim s s' ∧
      s'.out = s.out ++ encodeGate (.const b) ∧ s'.regs = s.regs ∧ s'.maxReg ≤ s.maxReg :=
  stEmitBits_exec N n (encodeGate (.const b)) s

private lemma stEmitNot_exec {R : ℕ} (N : Machine) (n : ℕ) (a tmp : Fin R) (hne : a ≠ tmp)
    (s : AbsState R N) :
    ∃ s', Exec N n (stEmitNot a tmp) s s' ∧ SameSim s s' ∧
      s'.out = s.out ++ encodeGate (.not (s.regs a)) ∧
      (∀ q, q ≠ tmp → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (s.regs a) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1r, h1m⟩ := stEmitBits_exec N n (codeNat 4) s
  obtain ⟨s2, hex2, hsim2, hout2, h2o, h2m⟩ := stEmitCodeNat_exec N n a tmp hne s1
  refine ⟨s2, Exec.seq hex1 hex2, hsim1.trans hsim2, ?_, ?_, ?_⟩
  · rw [hout2, hout1, h1r]; simp [encodeGate, List.append_assoc]
  · intro q hq; rw [h2o q hq, h1r]
  · rw [h1r] at h2m; omega

private lemma stEmitAnd_exec {R : ℕ} (N : Machine) (n : ℕ) (a b tmp : Fin R)
    (ha : a ≠ tmp) (hb : b ≠ tmp) (s : AbsState R N) :
    ∃ s', Exec N n (stEmitAnd a b tmp) s s' ∧ SameSim s s' ∧
      s'.out = s.out ++ encodeGate (.and (s.regs a) (s.regs b)) ∧
      (∀ q, q ≠ tmp → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (max (s.regs a) (s.regs b)) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1r, h1m⟩ := stEmitBits_exec N n (codeNat 2) s
  obtain ⟨s2, hex2, hsim2, hout2, h2o, h2m⟩ := stEmitCodeNat_exec N n a tmp ha s1
  obtain ⟨s3, hex3, hsim3, hout3, h3o, h3m⟩ := stEmitCodeNat_exec N n b tmp hb s2
  have h2b : s2.regs b = s.regs b := by rw [h2o b hb, h1r]
  refine ⟨s3, Exec.seq hex1 (Exec.seq hex2 hex3), (hsim1.trans hsim2).trans hsim3, ?_, ?_, ?_⟩
  · rw [hout3, hout2, hout1, h2b, h1r]; simp [encodeGate, List.append_assoc]
  · intro q hq; rw [h3o q hq, h2o q hq, h1r]
  · rw [h2b] at h3m; rw [h1r] at h2m; omega

private lemma stEmitOr_exec {R : ℕ} (N : Machine) (n : ℕ) (a b tmp : Fin R)
    (ha : a ≠ tmp) (hb : b ≠ tmp) (s : AbsState R N) :
    ∃ s', Exec N n (stEmitOr a b tmp) s s' ∧ SameSim s s' ∧
      s'.out = s.out ++ encodeGate (.or (s.regs a) (s.regs b)) ∧
      (∀ q, q ≠ tmp → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (max (s.regs a) (s.regs b)) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1r, h1m⟩ := stEmitBits_exec N n (codeNat 3) s
  obtain ⟨s2, hex2, hsim2, hout2, h2o, h2m⟩ := stEmitCodeNat_exec N n a tmp ha s1
  obtain ⟨s3, hex3, hsim3, hout3, h3o, h3m⟩ := stEmitCodeNat_exec N n b tmp hb s2
  have h2b : s2.regs b = s.regs b := by rw [h2o b hb, h1r]
  refine ⟨s3, Exec.seq hex1 (Exec.seq hex2 hex3), (hsim1.trans hsim2).trans hsim3, ?_, ?_, ?_⟩
  · rw [hout3, hout2, hout1, h2b, h1r]; simp [encodeGate, List.append_assoc]
  · intro q hq; rw [h3o q hq, h2o q hq, h1r]
  · rw [h2b] at h3m; rw [h1r] at h2m; omega

private lemma stForRange_exec (N : Machine) (n : ℕ) (idx lim rem tmp : RegIdx) (body : Stmt 40)
    (kBase : ℕ) (hidx_ge : kBase ≤ idx.1) (hrem_ge : kBase ≤ rem.1) (htmp_ge : kBase ≤ tmp.1)
    (hlim_lt : lim.1 < kBase) (hir : idx ≠ rem) (hit : idx ≠ tmp) (hrt : rem ≠ tmp)
    (f : ℕ → List Bool) (M : ℕ) (s : AbsState 40 N)
    (hbody : ∀ (i : ℕ) (st : AbsState 40 N), i < s.regs lim →
      st.regs idx = i → RegsEqBelow kBase s st →
      ∃ st', Exec N n body st st' ∧ SameSim st st' ∧ st'.out = st.out ++ f i ∧
        RegsEqBelow kBase st st' ∧ st'.regs idx = i ∧ st'.regs rem = st.regs rem ∧
        st'.maxReg ≤ max st.maxReg M) :
    ∃ s', Exec N n (stForRange idx lim rem tmp body) s s' ∧ SameSim s s' ∧
      s'.out = s.out ++ (List.range (s.regs lim)).flatMap f ∧
      RegsEqBelow kBase s s' ∧
      s'.maxReg ≤ max s.maxReg (max M (s.regs lim)) := by
  have hli : lim ≠ idx := fun h => by subst h; omega
  have hlr : lim ≠ rem := fun h => by subst h; omega
  have hlt : lim ≠ tmp := fun h => by subst h; omega
  obtain ⟨s1, hex1, hsim1, hout1, h1i, h1o, h1m⟩ := stClear_exec N n idx s
  obtain ⟨s2, hex2, hsim2, hout2, h2r, _, _, h2o, h2m⟩ := stCopy_exec N n rem lim tmp hlr.symm hrt hlt s1
  have h1lim : s1.regs lim = s.regs lim := h1o lim hli
  have h2i : s2.regs idx = 0 := by rw [h2o idx hir hit, h1i]
  have h2r' : s2.regs rem = s.regs lim := by rw [h2r, h1lim]
  have h2eq : RegsEqBelow kBase s s2 := fun q hq => by
    have hqr : q ≠ rem := fun h => by subst h; omega
    have hqt : q ≠ tmp := fun h => by subst h; omega
    have hqi : q ≠ idx := fun h => by subst h; omega
    rw [h2o q hqr hqt, h1o q hqi]
  have hloop : ∀ (cnt i : ℕ) (st : AbsState 40 N),
      i + cnt = s.regs lim → st.regs idx = i → st.regs rem = cnt → RegsEqBelow kBase s st →
      ∃ st', Exec N n (.whilePos rem (stSeqs [body, .inc idx, .dec rem])) st st' ∧
        SameSim st st' ∧ st'.out = st.out ++ ((List.range cnt).map (fun j => i + j)).flatMap f ∧
        RegsEqBelow kBase s st' ∧
        st'.maxReg ≤ max st.maxReg (max M (s.regs lim)) := by
    intro cnt
    induction cnt with
    | zero =>
      intro i st _ _ hrem heq
      exact ⟨st, Exec.whilePos_zero hrem, SameSim.refl st, by simp, heq, le_max_left _ _⟩
    | succ cnt ih =>
      intro i st hsum hidx hrem heq
      have hnz : st.regs rem ≠ 0 := by omega
      obtain ⟨u1, hu1, hs1, ho1, heq1, h1i', h1r', hm1⟩ := hbody i st (by omega) hidx heq
      have hinc := Exec.inc (n := n) idx u1
      set u2 : AbsState 40 N :=
        { u1 with regs := Function.update u1.regs idx (u1.regs idx + 1), maxReg := max u1.maxReg (u1.regs idx + 1) }
      have hdec := Exec.dec (n := n) rem u2
      set u3 : AbsState 40 N := { u2 with regs := Function.update u2.regs rem (u2.regs rem - 1) }
      have hu3i : u3.regs idx = i + 1 := by simp [u3, u2, hir, h1i']
      have hu3r : u3.regs rem = cnt := by simp [u3, u2, hir.symm, h1r', hrem]
      have hu3eq : RegsEqBelow kBase s u3 := fun q hq => by
        have hqi : q ≠ idx := fun h => by subst h; omega
        have hqr : q ≠ rem := fun h => by subst h; omega
        simp [u3, u2, hqi, hqr, heq1 q hq, heq q hq]
      obtain ⟨st', hex, hsim, hout, heq', hmx⟩ := ih (i + 1) u3 (by omega) hu3i hu3r hu3eq
      refine ⟨st', Exec.whilePos_pos hnz (Exec.seq hu1 (Exec.seq hinc hdec)) hex,
        hs1.trans hsim, ?_, heq', ?_⟩
      · rw [hout]; simp only [u3, u2, ho1, List.range_succ_eq_map, List.map_cons, List.flatMap_cons,
          Nat.add_zero, List.append_assoc]
        congr 2; congr 1
        rw [List.map_map]
        apply List.map_congr_left
        intro j _; dsimp only [Function.comp]; omega
      · have : u3.maxReg = max u1.maxReg (i + 1) := by simp [u3, u2, h1i']
        rw [this] at hmx; omega
  obtain ⟨s3, hex3, hsim3, hout3, h3eq, h3m⟩ := hloop (s.regs lim) 0 s2 (by omega) h2i h2r' h2eq
  refine ⟨s3, Exec.seq hex1 (Exec.seq hex2 hex3), (hsim1.trans hsim2).trans hsim3, ?_, h3eq, ?_⟩
  · rw [hout3, hout2, hout1]; simp
  · rw [h1lim] at h2m; omega

private lemma stEmitFlatTree_exec (N : Machine) (n : ℕ) (isOr : Bool) (rBase rP : RegIdx)
    (hB : rBase.1 < 34) (hP : rP.1 < 34) (s : AbsState 40 N) (hPpos : 1 ≤ s.regs rP) :
    ∃ s', Exec N n (stEmitFlatTree isOr rBase rP) s s' ∧ SameSim s s' ∧
      s'.out = s.out ++ (flatTreeGates isOr (s.regs rBase) (s.regs rP)).flatMap encodeGate ∧
      RegsEqBelow 34 s s' ∧
      s'.maxReg ≤ max s.maxReg (s.regs rBase + 2 * s.regs rP) := by
  have hB34 : rBase ≠ rTreeIdx := fun h => by subst h; simp [rTreeIdx] at hB
  have hB35 : rBase ≠ rTreeRem := fun h => by subst h; simp [rTreeRem] at hB
  have hB36 : rBase ≠ rT0 := fun h => by subst h; simp [rT0] at hB
  have hB38 : rBase ≠ rT2 := fun h => by subst h; simp [rT2] at hB
  have hP34 : rP ≠ rTreeIdx := fun h => by subst h; simp [rTreeIdx] at hP
  have hP35 : rP ≠ rTreeRem := fun h => by subst h; simp [rTreeRem] at hP
  have hP36 : rP ≠ rT0 := fun h => by subst h; simp [rT0] at hP
  obtain ⟨s1, hex1, hsim1, hout1, h1idx, h1o, h1m⟩ := stClear_exec N n rTreeIdx s
  obtain ⟨s2, hex2, hsim2, hout2, h2rem, _, _, h2o, h2m⟩ :=
    stCopy_exec N n rTreeRem rP rT0 hP35.symm (by decide) hP36 s1
  have h1P : s1.regs rP = s.regs rP := h1o rP hP34
  have hdec := Exec.dec (n := n) rTreeRem s2
  set s3 : AbsState 40 N := { s2 with regs := Function.update s2.regs rTreeRem (s2.regs rTreeRem - 1) }
  have h3idx : s3.regs rTreeIdx = 0 := by simp [s3, show rTreeIdx ≠ rTreeRem by decide, h2o rTreeIdx (by decide) (by decide), h1idx]
  have h3rem : s3.regs rTreeRem = s.regs rP - 1 := by simp [s3, h2rem, h1P]
  have h3eq : RegsEqBelow 34 s s3 := fun q hq => by
    have hq34 : q ≠ rTreeIdx := fun h => by subst h; simp [rTreeIdx] at hq
    have hq35 : q ≠ rTreeRem := fun h => by subst h; simp [rTreeRem] at hq
    have hq36 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    simp [s3, hq35, h2o q hq35 hq36, h1o q hq34]
  have hloop : ∀ (cnt r : ℕ) (st : AbsState 40 N),
      r + cnt = s.regs rP - 1 → st.regs rTreeIdx = r → st.regs rTreeRem = cnt → RegsEqBelow 34 s st →
      ∃ st', Exec N n (.whilePos rTreeRem (stSeqs [
          stCopy rT2 rBase rT0, stAddTo rT2 rTreeIdx rT0, stAddTo rT2 rTreeIdx rT0,
          stCopy rT3 rT2 rT0, .inc rT3,
          if isOr then stEmitOr rT2 rT3 rT0 else stEmitAnd rT2 rT3 rT0,
          .inc rTreeIdx, .dec rTreeRem])) st st' ∧
        SameSim st st' ∧
        st'.out = st.out ++ ((List.range cnt).map fun j =>
          if isOr then Gate.or (s.regs rBase + 2 * (r + j)) (s.regs rBase + 2 * (r + j) + 1)
          else Gate.and (s.regs rBase + 2 * (r + j)) (s.regs rBase + 2 * (r + j) + 1)).flatMap encodeGate ∧
        RegsEqBelow 34 s st' ∧
        st'.maxReg ≤ max st.maxReg (s.regs rBase + 2 * s.regs rP) := by
    intro cnt
    induction cnt with
    | zero =>
      intro r st _ _ hrem heq
      exact ⟨st, Exec.whilePos_zero hrem, SameSim.refl st, by simp, heq, le_max_left _ _⟩
    | succ cnt ih =>
      intro r st hsum hr hrem heq
      have hnz : st.regs rTreeRem ≠ 0 := by omega
      have hstB : st.regs rBase = s.regs rBase := heq rBase hB
      obtain ⟨u1, hu1, hs1, ho1, h1t2, _, _, h1o', hm1⟩ := stCopy_exec N n rT2 rBase rT0 hB38.symm (by decide) hB36 st
      obtain ⟨u2, hu2, hs2, ho2, h2t2, _, _, h2o', hm2⟩ := stAddTo_exec N n rT2 rTreeIdx rT0 (by decide) (by decide) (by decide) u1
      obtain ⟨u3, hu3, hs3, ho3, h3t2, _, _, h3o', hm3⟩ := stAddTo_exec N n rT2 rTreeIdx rT0 (by decide) (by decide) (by decide) u2
      obtain ⟨u4, hu4, hs4, ho4, h4t3, _, _, h4o', hm4⟩ := stCopy_exec N n rT3 rT2 rT0 (by decide) (by decide) (by decide) u3
      have hinc3 := Exec.inc (n := n) rT3 u4
      set u5 : AbsState 40 N :=
        { u4 with regs := Function.update u4.regs rT3 (u4.regs rT3 + 1), maxReg := max u4.maxReg (u4.regs rT3 + 1) }
      have hu1idx : u1.regs rTreeIdx = r := by rw [h1o' rTreeIdx (by decide) (by decide), hr]
      have hu2idx : u2.regs rTreeIdx = r := by rw [h2o' rTreeIdx (by decide) (by decide), hu1idx]
      have hu3t2 : u3.regs rT2 = s.regs rBase + 2 * r := by rw [h3t2, h2t2, h1t2, hstB, hu1idx, hu2idx]; omega
      have hu5t2 : u5.regs rT2 = s.regs rBase + 2 * r := by
        simp [u5, show rT2 ≠ rT3 by decide, h4o' rT2 (by decide) (by decide), hu3t2]
      have hu5t3 : u5.regs rT3 = s.regs rBase + 2 * r + 1 := by simp [u5, h4t3, hu3t2]
      have hemit : ∃ u6, Exec N n (if isOr then stEmitOr rT2 rT3 rT0 else stEmitAnd rT2 rT3 rT0) u5 u6 ∧
          SameSim u5 u6 ∧
          u6.out = u5.out ++ encodeGate (if isOr then Gate.or (s.regs rBase + 2 * r) (s.regs rBase + 2 * r + 1)
            else Gate.and (s.regs rBase + 2 * r) (s.regs rBase + 2 * r + 1)) ∧
          (∀ q, q ≠ rT0 → u6.regs q = u5.regs q) ∧
          u6.maxReg ≤ max u5.maxReg (s.regs rBase + 2 * r + 1) := by
        cases isOr with
        | false =>
          obtain ⟨u6, hu6, hs6, ho6, h6o, hm6⟩ := stEmitAnd_exec N n rT2 rT3 rT0 (by decide) (by decide) u5
          exact ⟨u6, hu6, hs6, by simpa [hu5t2, hu5t3] using ho6, h6o, by rw [hu5t2, hu5t3] at hm6; omega⟩
        | true =>
          obtain ⟨u6, hu6, hs6, ho6, h6o, hm6⟩ := stEmitOr_exec N n rT2 rT3 rT0 (by decide) (by decide) u5
          exact ⟨u6, hu6, hs6, by simpa [hu5t2, hu5t3] using ho6, h6o, by rw [hu5t2, hu5t3] at hm6; omega⟩
      obtain ⟨u6, hu6, hs6, ho6, h6o, hm6⟩ := hemit
      have hincI := Exec.inc (n := n) rTreeIdx u6
      set u7 : AbsState 40 N := { u6 with regs := Function.update u6.regs rTreeIdx (u6.regs rTreeIdx + 1), maxReg := max u6.maxReg (u6.regs rTreeIdx + 1) }
      have hdecR := Exec.dec (n := n) rTreeRem u7
      set u8 : AbsState 40 N := { u7 with regs := Function.update u7.regs rTreeRem (u7.regs rTreeRem - 1) }
      have hu6eq : ∀ q : RegIdx, q.1 < 36 → u6.regs q = st.regs q := fun q hq => by
        have hq36 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
        have hq38 : q ≠ rT2 := fun h => by subst h; simp [rT2] at hq
        have hq39 : q ≠ rT3 := fun h => by subst h; simp [rT3] at hq
        rw [h6o q hq36]; simp only [u5, Function.update_of_ne hq39]
        rw [h4o' q hq39 hq36, h3o' q hq38 hq36, h2o' q hq38 hq36, h1o' q hq38 hq36]
      have hu8idx : u8.regs rTreeIdx = r + 1 := by
        simp [u8, u7, show rTreeIdx ≠ rTreeRem by decide, hu6eq rTreeIdx (by decide), hr]
      have hu8rem : u8.regs rTreeRem = cnt := by
        simp [u8, u7, show rTreeRem ≠ rTreeIdx by decide, hu6eq rTreeRem (by decide), hrem]
      have hu8eq : RegsEqBelow 34 s u8 := fun q hq => by
        have hq34 : q ≠ rTreeIdx := fun h => by subst h; simp [rTreeIdx] at hq
        have hq35 : q ≠ rTreeRem := fun h => by subst h; simp [rTreeRem] at hq
        simp [u8, u7, hq34, hq35, hu6eq q (by omega), heq q hq]
      obtain ⟨st', hex, hsim, hout, heq', hmx⟩ := ih (r + 1) u8 (by omega) hu8idx hu8rem hu8eq
      refine ⟨st', Exec.whilePos_pos hnz
        (Exec.seq hu1 (Exec.seq hu2 (Exec.seq hu3 (Exec.seq hu4 (Exec.seq hinc3 (Exec.seq hu6 (Exec.seq hincI hdecR))))))) hex,
        (((hs1.trans hs2).trans (hs3.trans hs4)).trans hs6).trans hsim, ?_, heq', ?_⟩
      · rw [hout]
        simp only [u8, u7, ho6, u5, ho4, ho3, ho2, ho1, List.range_succ_eq_map, List.map_cons,
          List.flatMap_cons, Nat.add_zero, List.append_assoc]
        congr 2; congr 1
        rw [List.map_map]; apply List.map_congr_left
        intro j _; cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> congr 1 <;> omega
      · set M0 := s.regs rBase + 2 * s.regs rP
        have hbound : s.regs rBase + 2 * r + 1 ≤ M0 := by unfold M0; omega
        have h1m : u1.maxReg ≤ max st.maxReg M0 := max_le_of_le hm1 (le_max_left _ _) (by rw [hstB]; omega)
        have h2m : u2.maxReg ≤ max st.maxReg M0 := max_le_of_le hm2 h1m (by rw [h1t2, hstB, hu1idx]; omega)
        have h3m : u3.maxReg ≤ max st.maxReg M0 := max_le_of_le hm3 h2m (by rw [h2t2, h1t2, hstB, hu1idx, hu2idx]; omega)
        have h4m : u4.maxReg ≤ max st.maxReg M0 := max_le_of_le hm4 h3m (by rw [hu3t2]; omega)
        have h5m : u5.maxReg ≤ max st.maxReg M0 := by
          have : u5.maxReg = max u4.maxReg (s.regs rBase + 2 * r + 1) := by simp [u5, h4t3, hu3t2]
          exact max_le_of_le this.le h4m hbound
        have h6m : u6.maxReg ≤ max st.maxReg M0 := max_le_of_le hm6 h5m hbound
        have h8m : u8.maxReg ≤ max st.maxReg M0 := by
          have : u8.maxReg = max u6.maxReg (r + 1) := by simp [u8, u7, hu6eq rTreeIdx (by decide), hr]
          exact max_le_of_le this.le h6m (by omega)
        exact max_le_of_le hmx h8m (le_refl _)
  obtain ⟨s4, hex4, hsim4, hout4, h4eq, h4m⟩ := hloop (s.regs rP - 1) 0 s3 (by omega) h3idx h3rem h3eq
  refine ⟨s4, Exec.seq hex1 (Exec.seq hex2 (Exec.seq hdec hex4)),
    (hsim1.trans hsim2).trans hsim4, ?_, h4eq, ?_⟩
  · rw [hout4]; simp only [s3, hout2, hout1, flatTreeGates, Nat.zero_add]
  · simp only [s3] at h4m; rw [h1P] at h2m; omega

/-! ### Section B2: Stream Puller, Pass 1, Layout Computation, and Pass 2 `Exec` Proofs -/

private lemma run_output_prefix (N : Machine) (x : List Bool) {k m : ℕ} (hkm : k ≤ m) :
    ∃ suf, (run N x m).output = (run N x k).output ++ suf := by
  induction hkm with
  | refl => exact ⟨[], by simp⟩
  | @step m' _ ih =>
    obtain ⟨suf, hsuf⟩ := ih
    rw [run]; unfold OMA.S_e_pm_nc.step
    cases (run N x m').halted
    · dsimp only
      refine ⟨suf ++ (N.transition (run N x m').state x[(run N x m').inputPos]?
        (fun i => (run N x m').workTape i ((run N x m').workPos i))).output.toList, ?_⟩
      rw [hsuf, List.append_assoc]
    · exact ⟨suf, hsuf⟩

private lemma stPullBit_exec (N : Machine) (n t_min W_in : ℕ) (bank : Fin 2)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (k : ℕ) (b : Bool) (rem : List Bool) (s : AbsState 40 N)
    (hstr : StreamAt N n t_min bank k (b :: rem) s)
    (hrN : s.regs rN = n) (hrH : s.regs rHalt ≤ 1) :
    ∃ k' s', Exec N n (stPullBit bank) s s' ∧
      k < k' ∧ StreamAt N n t_min bank k' rem s' ∧
      s'.regs rOut = (if b then 2 else 1) ∧
      s'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
      s'.inPosM = s.inPosM ∧ s'.out = s.out ∧
      (∀ b', b' ≠ bank → s'.bankPos b' = s.bankPos b' ∧ s'.bankTape b' = s.bankTape b' ∧ s'.bankVis b' = s.bankVis b') ∧
      (∀ q : RegIdx, q.1 < 17 ∨ (22 ≤ q.1 ∧ q.1 < 36) → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (max n (max W_in 2)) := by
  classical
  let x := List.replicate n true
  have ht_none' : ∀ m < t_min, (run N x m).halted = none := ht_none
  have hin_le' : ∀ m ≤ t_min, (run N x m).inputPos ≤ W_in := hin_le
  have hk_lt : k < t_min := by
    by_contra hge
    have hk_le := hstr.1
    have heq : k = t_min := by omega
    subst heq
    have := hstr.2.2.2.2.2.2
    have hlen := congrArg List.length this
    simp at hlen
  have hex_out : ∃ j, k ≤ j ∧ j < t_min ∧ (run N x (j + 1)).output.length > (run N x k).output.length := by
    by_contra hno
    push Not at hno
    have hstay : ∀ m, k ≤ m → m ≤ t_min → (run N x m).output.length ≤ (run N x k).output.length := by
      intro m hkm hmt
      induction hkm with
      | refl => exact le_refl _
      | @step m' hkm' _ => exact hno m' hkm' (by omega)
    have hlen := hstay t_min (le_of_lt hk_lt) (le_refl _)
    have hlen2 := congrArg List.length hstr.2.2.2.2.2.2
    change (run N x t_min).output.length = ((run N x k).output ++ b :: rem).length at hlen2
    simp at hlen2; omega
  let j0 := Nat.find hex_out
  have ⟨hk_j0, hj0_lt, hj0_gt⟩ : k ≤ j0 ∧ j0 < t_min ∧ (run N x (j0 + 1)).output.length > (run N x k).output.length :=
    Nat.find_spec hex_out
  have hno_before : ∀ j, k ≤ j → j < j0 → (run N x (j + 1)).output = (run N x k).output := by
    intro j hkj hjj0
    have hle : (run N x (j + 1)).output.length ≤ (run N x k).output.length := by
      by_contra hgt
      exact Nat.find_min hex_out hjj0 ⟨hkj, by omega, by omega⟩
    obtain ⟨suf, hsuf⟩ := run_output_prefix N x (show k ≤ j + 1 by omega)
    have hnil : suf = [] := by
      have := congrArg List.length hsuf; simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    simpa [hnil] using hsuf
  have hj0_eq : (run N x j0).output = (run N x k).output := by
    rcases eq_or_lt_of_le hk_j0 with heq | hlt
    · rw [heq]
    · have := hno_before (j0 - 1) (by omega) (by omega)
      rwa [show j0 - 1 + 1 = j0 by omega] at this
  have hstep_b : (N.transition (run N x j0).state x[(run N x j0).inputPos]?
      (fun i => (run N x j0).workTape i ((run N x j0).workPos i))).output = some b := by
    obtain ⟨suf, hsuf⟩ := run_output_prefix N x (show j0 + 1 ≤ t_min by omega)
    have hst : (run N x (j0 + 1)).output = (run N x j0).output ++
        (N.transition (run N x j0).state x[(run N x j0).inputPos]?
          (fun i => (run N x j0).workTape i ((run N x j0).workPos i))).output.toList := by
      rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' j0 hj0_lt]
    rw [hj0_eq] at hst
    cases hob : (N.transition (run N x j0).state x[(run N x j0).inputPos]?
      (fun i => (run N x j0).workTape i ((run N x j0).workPos i))).output with
    | none =>
      rw [hob] at hst; simp at hst; rw [hst] at hj0_gt; omega
    | some b' =>
      rw [hob] at hst
      rw [hst, List.append_assoc] at hsuf
      have hstr_out : (run N x t_min).output = (run N x k).output ++ b :: rem := hstr.2.2.2.2.2.2
      rw [hstr_out] at hsuf
      have htail := List.append_cancel_left hsuf
      simp only [Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at htail
      rw [htail.1]
  have hj0_rem : (run N x t_min).output = (run N x (j0 + 1)).output ++ rem := by
    obtain ⟨suf, hsuf⟩ := run_output_prefix N x (show j0 + 1 ≤ t_min by omega)
    have hst : (run N x (j0 + 1)).output = (run N x k).output ++ [b] := by
      rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' j0 hj0_lt]; dsimp only; rw [hj0_eq, hstep_b]; rfl
    have hstr_out : (run N x t_min).output = (run N x k).output ++ b :: rem := hstr.2.2.2.2.2.2
    have hst2 : (run N x k).output ++ b :: rem = (run N x k).output ++ ([b] ++ suf) := by
      rw [← hstr_out, hsuf, hst, List.append_assoc]
    have htail := List.append_cancel_left hst2
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail
    rw [hsuf, ← htail.2]
  obtain ⟨s1, hex1, hsim1, hout1, h1w, h1o, h1m⟩ := stSetConst_exec N n rWait 1 s
  obtain ⟨s2, hex2, hsim2, hout2, h2out, h2o, h2m⟩ := stClear_exec N n rOut s1
  have h2str : StreamAt N n t_min bank k (b :: rem) s2 := by
    rcases hstr with ⟨hk1, hq, hinp, hbp, hbt, hbv, ho⟩
    refine ⟨hk1, hsim2.2.1.trans (hsim1.2.1.trans hq), ?_,
      hsim2.2.2.1.symm ▸ hsim1.2.2.1.symm ▸ hbp,
      hsim2.2.2.2.1.symm ▸ hsim1.2.2.2.1.symm ▸ hbt,
      hsim2.2.2.2.2.symm ▸ hsim1.2.2.2.2.symm ▸ hbv, ho⟩
    rw [h2o rInPos (by decide), h1o rInPos (by decide), hinp]
  have hloop : ∀ (d : ℕ) (m : ℕ) (st : AbsState 40 N),
      m + d = j0 → k ≤ m → StreamAt N n t_min bank m (b :: rem) st →
      st.regs rN = n → st.regs rWait = 1 → st.regs rOut = 0 → st.regs rHalt ≤ 1 →
      ∃ st', Exec N n (.whilePos rWait (stSeqs [
          stCmpLt rInLt rInPos rN rT0 rT1, .stepN bank rInLt rInPos rOut rHalt,
          .ifZero rOut .nop (.dec rWait)])) st st' ∧
        StreamAt N n t_min bank (j0 + 1) rem st' ∧
        st'.regs rOut = (if b then 2 else 1) ∧
        st'.regs rHalt ≤ (if j0 + 1 = t_min then 2 else 1) ∧
        st'.inPosM = st.inPosM ∧ st'.out = st.out ∧
        (∀ b', b' ≠ bank → st'.bankPos b' = st.bankPos b' ∧ st'.bankTape b' = st.bankTape b' ∧ st'.bankVis b' = st.bankVis b') ∧
        (∀ q : RegIdx, q.1 < 17 ∨ (22 ≤ q.1 ∧ q.1 < 36) → st'.regs q = st.regs q) ∧
        st'.maxReg ≤ max st.maxReg (max n (max W_in 2)) := by
    intro d
    induction d with
    | zero =>
      intro m st hmd _ hstm hstN hstW hstO hstH
      have hmeq : m = j0 := by omega
      subst hmeq
      have hnzW : st.regs rWait ≠ 0 := by omega
      obtain ⟨u1, hu1, hs1, ho1, h1lt, h1o', hm1⟩ :=
        stCmpLt_exec N n rInLt rInPos rN rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st
      have hstep := Exec.stepN (n := n) bank rInLt rInPos rOut rHalt u1 (by decide) (by decide) (by decide)
      set u2 := absApplyStepN u1 bank rInLt rInPos rOut rHalt
      have hu1in : u1.regs rInPos = (run N x j0).inputPos := by rw [h1o' rInPos (by decide) (by decide) (by decide), hstm.2.2.1]
      have hu1O : u1.regs rOut = 0 := by rw [h1o' rOut (by decide) (by decide) (by decide), hstO]
      have hu1H : u1.regs rHalt = st.regs rHalt := h1o' rHalt (by decide) (by decide) (by decide)
      have hu1W : u1.regs rWait = 1 := by rw [h1o' rWait (by decide) (by decide) (by decide), hstW]
      have hinSym : (if u1.regs rInLt = 0 then (none : Option Bool) else some true) = x[(run N x j0).inputPos]? := by
        rw [h1lt, hstm.2.2.1, hstN]
        by_cases hlt : (run N x j0).inputPos < n
        · simp [x, hlt]
        · simp [x, hlt]
      have hu1q : u1.qN = (run N x j0).state := hs1.2.1.trans hstm.2.1
      have hu1bp : u1.bankPos bank = (run N x j0).workPos := hs1.2.2.1.symm ▸ hstm.2.2.2.1
      have hu1bt : u1.bankTape bank = (run N x j0).workTape := hs1.2.2.2.1.symm ▸ hstm.2.2.2.2.1
      have hu1bv : u1.bankVis bank = (run N x j0).visited := hs1.2.2.2.2.symm ▸ hstm.2.2.2.2.2.1
      have hact_out : (N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
          (fun i => u1.bankTape bank i (u1.bankPos bank i))).output = some b := by
        rw [hu1q, hinSym, hu1bp, hu1bt]; exact hstep_b
      have hact_halt : (N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
          (fun i => u1.bankTape bank i (u1.bankPos bank i))).halt.isSome = false ∨ j0 + 1 = t_min := by
        by_cases heqt : j0 + 1 = t_min
        · right; exact heqt
        · left
          have hnn := ht_none' (j0 + 1) (by omega)
          rw [run] at hnn; unfold OMA.S_e_pm_nc.step at hnn; rw [ht_none' j0 hj0_lt] at hnn; dsimp only at hnn
          rw [hu1q, hinSym, hu1bp, hu1bt, hnn]; rfl
      have hu2O : u2.regs rOut = if b then 2 else 1 := by
        simp only [u2, absApplyStepN, Function.update_of_ne (show rOut ≠ rHalt by decide),
          Function.update_self, Function.update_of_ne (show rOut ≠ rInPos by decide), hu1O, hact_out]
        cases b <;> rfl
      have hnzO : u2.regs rOut ≠ 0 := by rw [hu2O]; cases b <;> decide
      have hdecW := Exec.dec (n := n) rWait u2
      set u3 : AbsState 40 N := { u2 with regs := Function.update u2.regs rWait (u2.regs rWait - 1) }
      have hu3W : u3.regs rWait = 0 := by
        simp [u3, u2, absApplyStepN, show rWait ≠ rHalt by decide, show rWait ≠ rOut by decide,
          show rWait ≠ rInPos by decide, hu1W]
      refine ⟨u3, Exec.whilePos_pos hnzW (Exec.seq hu1 (Exec.seq hstep (Exec.ifZero_false hnzO hdecW))) (Exec.whilePos_zero hu3W),
        ?_, ?_, ?_, hs1.1, ho1, ?_, ?_, ?_⟩
      · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, hj0_rem⟩
        · change u2.qN = (run N x (j0 + 1)).state
          rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' j0 hj0_lt]
          simp only [u2, absApplyStepN, hu1q, hinSym, hu1bp, hu1bt]
        · change u3.regs rInPos = (run N x (j0 + 1)).inputPos
          rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' j0 hj0_lt]
          simp only [u3, u2, absApplyStepN, Function.update_of_ne (show rInPos ≠ rWait by decide),
            Function.update_of_ne (show rInPos ≠ rHalt by decide), Function.update_of_ne (show rInPos ≠ rOut by decide),
            Function.update_self, hu1q, hinSym, hu1bp, hu1bt, hu1in]
        · change u2.bankPos bank = (run N x (j0 + 1)).workPos
          rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' j0 hj0_lt]
          simp only [u2, absApplyStepN, Function.update_self, hu1q, hinSym, hu1bp, hu1bt]
        · change u2.bankTape bank = (run N x (j0 + 1)).workTape
          rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' j0 hj0_lt]
          simp only [u2, absApplyStepN, Function.update_self, hu1q, hinSym, hu1bp, hu1bt]
        · change u2.bankVis bank = (run N x (j0 + 1)).visited
          rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' j0 hj0_lt]
          simp only [u2, absApplyStepN, Function.update_self, hu1q, hinSym, hu1bp, hu1bt, hu1bv]
      · simp only [u3, Function.update_of_ne (show rOut ≠ rWait by decide), hu2O]
      · simp only [u3, u2, absApplyStepN, Function.update_of_ne (show rHalt ≠ rWait by decide),
          Function.update_self, Function.update_of_ne (show rHalt ≠ rOut by decide),
          Function.update_of_ne (show rHalt ≠ rInPos by decide), hu1H]
        rcases hact_halt with hf | heqt
        · rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
        · rw [if_pos heqt]; split_ifs <;> omega
      · intro b' hb'
        simp [u3, u2, absApplyStepN, Function.update_of_ne hb', hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2]
      · intro q hq
        have hq17 : q ≠ rInPos := fun h => by subst h; rcases hq with h | h <;> simp [rInPos] at h
        have hq18 : q ≠ rInLt := fun h => by subst h; rcases hq with h | h <;> simp [rInLt] at h
        have hq19 : q ≠ rOut := fun h => by subst h; rcases hq with h | h <;> simp [rOut] at h
        have hq20 : q ≠ rHalt := fun h => by subst h; rcases hq with h | h <;> simp [rHalt] at h
        have hq21 : q ≠ rWait := fun h => by subst h; rcases hq with h | h <;> simp [rWait] at h
        have hq36 : q ≠ rT0 := fun h => by subst h; rcases hq with h | h <;> simp [rT0] at h
        have hq37 : q ≠ rT1 := fun h => by subst h; rcases hq with h | h <;> simp [rT1] at h
        simp only [u3, u2, absApplyStepN, Function.update_of_ne hq21, Function.update_of_ne hq20,
          Function.update_of_ne hq19, Function.update_of_ne hq17]
        exact h1o' q hq18 hq36 hq37
      · have hnewIn : (N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
            (fun i => u1.bankTape bank i (u1.bankPos bank i))).inputMove.apply (u1.regs rInPos) ≤ W_in := by
          have := hin_le' (j0 + 1) (by omega)
          rw [run] at this; unfold OMA.S_e_pm_nc.step at this; rw [ht_none' j0 hj0_lt] at this
          rwa [hu1q, hinSym, hu1bp, hu1bt, hu1in]
        have hnewO : ∀ v, Function.update u1.regs rInPos v rOut +
            optBoolCode (N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
              (fun i => u1.bankTape bank i (u1.bankPos bank i))).output ≤ 2 := by
          intro v; rw [Function.update_of_ne (show rOut ≠ rInPos by decide), hu1O, hact_out]
          cases b <;> decide
        have hnewH : ∀ v w, Function.update (Function.update u1.regs rInPos v) rOut w rHalt +
            (if (N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
              (fun i => u1.bankTape bank i (u1.bankPos bank i))).halt.isSome then 1 else 0) ≤ 2 := by
          intro v w; rw [Function.update_of_ne (show rHalt ≠ rOut by decide),
            Function.update_of_ne (show rHalt ≠ rInPos by decide), hu1H]
          split_ifs <;> omega
        have hm1' : u1.maxReg ≤ max st.maxReg (max n (max W_in 2)) := by
          have := hin_le j0 (by omega); rw [hstm.2.2.1, hstN] at hm1; omega
        let act0 := N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
          (fun i => u1.bankTape bank i (u1.bankPos bank i))
        have hno := hnewO (act0.inputMove.apply (u1.regs rInPos))
        have hnh := hnewH (act0.inputMove.apply (u1.regs rInPos))
          (Function.update u1.regs rInPos (act0.inputMove.apply (u1.regs rInPos)) rOut + optBoolCode act0.output)
        dsimp only [act0] at hno hnh
        have hW_le : W_in ≤ max st.maxReg (max n (max W_in 2)) :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have h2_le : 2 ≤ max st.maxReg (max n (max W_in 2)) :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        simp only [u3, u2, absApplyStepN]
        exact max_le (max_le (max_le hm1' (hnewIn.trans hW_le)) (hno.trans h2_le)) (hnh.trans h2_le)
    | succ d ih =>
      intro m st hmd hkm hstm hstN hstW hstO hstH
      have hm_lt : m < t_min := by omega
      have hnzW : st.regs rWait ≠ 0 := by omega
      obtain ⟨u1, hu1, hs1, ho1, h1lt, h1o', hm1⟩ :=
        stCmpLt_exec N n rInLt rInPos rN rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st
      have hstep := Exec.stepN (n := n) bank rInLt rInPos rOut rHalt u1 (by decide) (by decide) (by decide)
      set u2 := absApplyStepN u1 bank rInLt rInPos rOut rHalt
      have hu1in : u1.regs rInPos = (run N x m).inputPos := by rw [h1o' rInPos (by decide) (by decide) (by decide), hstm.2.2.1]
      have hu1O : u1.regs rOut = 0 := by rw [h1o' rOut (by decide) (by decide) (by decide), hstO]
      have hu1H : u1.regs rHalt = st.regs rHalt := h1o' rHalt (by decide) (by decide) (by decide)
      have hu1W : u1.regs rWait = 1 := by rw [h1o' rWait (by decide) (by decide) (by decide), hstW]
      have hinSym : (if u1.regs rInLt = 0 then (none : Option Bool) else some true) = x[(run N x m).inputPos]? := by
        rw [h1lt, hstm.2.2.1, hstN]
        by_cases hlt : (run N x m).inputPos < n
        · simp [x, hlt]
        · simp [x, hlt]
      have hu1q : u1.qN = (run N x m).state := hs1.2.1.trans hstm.2.1
      have hu1bp : u1.bankPos bank = (run N x m).workPos := hs1.2.2.1.symm ▸ hstm.2.2.2.1
      have hu1bt : u1.bankTape bank = (run N x m).workTape := hs1.2.2.2.1.symm ▸ hstm.2.2.2.2.1
      have hu1bv : u1.bankVis bank = (run N x m).visited := hs1.2.2.2.2.symm ▸ hstm.2.2.2.2.2.1
      have hact_out : (N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
          (fun i => u1.bankTape bank i (u1.bankPos bank i))).output = none := by
        have h1 := hno_before m hkm (by omega)
        have h2 : (run N x m).output = (run N x k).output := by
          rcases eq_or_lt_of_le hkm with heq | hlt
          · rw [heq]
          · have := hno_before (m - 1) (by omega) (by omega)
            rwa [show m - 1 + 1 = m by omega] at this
        rw [run] at h1; unfold OMA.S_e_pm_nc.step at h1; rw [ht_none' m hm_lt] at h1; dsimp only at h1; rw [h2] at h1
        rw [hu1q, hinSym, hu1bp, hu1bt]
        cases hob : (N.transition (run N x m).state x[(run N x m).inputPos]?
          (fun i => (run N x m).workTape i ((run N x m).workPos i))).output with
        | none => rfl
        | some b' => rw [hob] at h1; have := congrArg List.length h1; simp at this
      have hact_halt : (N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
          (fun i => u1.bankTape bank i (u1.bankPos bank i))).halt.isSome = false := by
        have hnn := ht_none' (m + 1) (by omega)
        rw [run] at hnn; unfold OMA.S_e_pm_nc.step at hnn; rw [ht_none' m hm_lt] at hnn; dsimp only at hnn
        rw [hu1q, hinSym, hu1bp, hu1bt, hnn]; rfl
      have hu2O : u2.regs rOut = 0 := by
        simp only [u2, absApplyStepN, Function.update_of_ne (show rOut ≠ rHalt by decide),
          Function.update_self, Function.update_of_ne (show rOut ≠ rInPos by decide), hu1O, hact_out, optBoolCode]
      have hu2str : StreamAt N n t_min bank (m + 1) (b :: rem) u2 := by
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change u2.qN = (run N x (m + 1)).state
          rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' m hm_lt]
          simp only [u2, absApplyStepN, hu1q, hinSym, hu1bp, hu1bt]
        · change u2.regs rInPos = (run N x (m + 1)).inputPos
          rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' m hm_lt]
          simp only [u2, absApplyStepN, Function.update_of_ne (show rInPos ≠ rHalt by decide),
            Function.update_of_ne (show rInPos ≠ rOut by decide), Function.update_self,
            hu1q, hinSym, hu1bp, hu1bt, hu1in]
        · change u2.bankPos bank = (run N x (m + 1)).workPos
          rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' m hm_lt]
          simp only [u2, absApplyStepN, Function.update_self, hu1q, hinSym, hu1bp, hu1bt]
        · change u2.bankTape bank = (run N x (m + 1)).workTape
          rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' m hm_lt]
          simp only [u2, absApplyStepN, Function.update_self, hu1q, hinSym, hu1bp, hu1bt]
        · change u2.bankVis bank = (run N x (m + 1)).visited
          rw [run]; unfold OMA.S_e_pm_nc.step; rw [ht_none' m hm_lt]
          simp only [u2, absApplyStepN, Function.update_self, hu1q, hinSym, hu1bp, hu1bt, hu1bv]
        · have h1 := hno_before m hkm (by omega)
          have h2 : (run N x m).output = (run N x k).output := by
            rcases eq_or_lt_of_le hkm with heq | hlt
            · rw [heq]
            · have := hno_before (m - 1) (by omega) (by omega)
              rwa [show m - 1 + 1 = m by omega] at this
          change (run N x t_min).output = (run N x (m + 1)).output ++ b :: rem
          rw [h1, ← h2]; exact hstm.2.2.2.2.2.2
      have hu2N : u2.regs rN = n := by
        simp only [u2, absApplyStepN, Function.update_of_ne (show rN ≠ rHalt by decide),
          Function.update_of_ne (show rN ≠ rOut by decide), Function.update_of_ne (show rN ≠ rInPos by decide)]
        rw [h1o' rN (by decide) (by decide) (by decide), hstN]
      have hu2W : u2.regs rWait = 1 := by
        simp only [u2, absApplyStepN, Function.update_of_ne (show rWait ≠ rHalt by decide),
          Function.update_of_ne (show rWait ≠ rOut by decide), Function.update_of_ne (show rWait ≠ rInPos by decide), hu1W]
      have hu2H : u2.regs rHalt ≤ 1 := by
        simp only [u2, absApplyStepN, Function.update_self, Function.update_of_ne (show rHalt ≠ rOut by decide),
          Function.update_of_ne (show rHalt ≠ rInPos by decide), hu1H, hact_halt, Bool.false_eq_true, ↓reduceIte]
        omega
      obtain ⟨st', hex, hstr', hO', hH', hinM', hout', hbank', hreg', hmx'⟩ :=
        ih (m + 1) u2 (by omega) (by omega) hu2str hu2N hu2W hu2O hu2H
      refine ⟨st', Exec.whilePos_pos hnzW (Exec.seq hu1 (Exec.seq hstep (Exec.ifZero_true hu2O (Exec.nop u2)))) hex,
        hstr', hO', hH', hinM'.trans hs1.1, hout'.trans ho1, ?_, ?_, ?_⟩
      · intro b' hb'
        obtain ⟨hb1, hb2, hb3⟩ := hbank' b' hb'
        simp only [u2, absApplyStepN, Function.update_of_ne hb', hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2] at hb1 hb2 hb3
        exact ⟨hb1, hb2, hb3⟩
      · intro q hq
        rw [hreg' q hq]
        have hq17 : q ≠ rInPos := fun h => by subst h; rcases hq with h | h <;> simp [rInPos] at h
        have hq18 : q ≠ rInLt := fun h => by subst h; rcases hq with h | h <;> simp [rInLt] at h
        have hq19 : q ≠ rOut := fun h => by subst h; rcases hq with h | h <;> simp [rOut] at h
        have hq20 : q ≠ rHalt := fun h => by subst h; rcases hq with h | h <;> simp [rHalt] at h
        have hq36 : q ≠ rT0 := fun h => by subst h; rcases hq with h | h <;> simp [rT0] at h
        have hq37 : q ≠ rT1 := fun h => by subst h; rcases hq with h | h <;> simp [rT1] at h
        simp only [u2, absApplyStepN, Function.update_of_ne hq20, Function.update_of_ne hq19, Function.update_of_ne hq17]
        exact h1o' q hq18 hq36 hq37
      · have hnewIn : (N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
            (fun i => u1.bankTape bank i (u1.bankPos bank i))).inputMove.apply (u1.regs rInPos) ≤ W_in := by
          have := hin_le' (m + 1) (by omega)
          rw [run] at this; unfold OMA.S_e_pm_nc.step at this; rw [ht_none' m hm_lt] at this
          rwa [hu1q, hinSym, hu1bp, hu1bt, hu1in]
        have hnewO : ∀ v, Function.update u1.regs rInPos v rOut +
            optBoolCode (N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
              (fun i => u1.bankTape bank i (u1.bankPos bank i))).output ≤ 2 := by
          intro v; rw [Function.update_of_ne (show rOut ≠ rInPos by decide), hu1O, hact_out]; decide
        have hnewH : ∀ v w, Function.update (Function.update u1.regs rInPos v) rOut w rHalt +
            (if (N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
              (fun i => u1.bankTape bank i (u1.bankPos bank i))).halt.isSome then 1 else 0) ≤ 2 := by
          intro v w; rw [Function.update_of_ne (show rHalt ≠ rOut by decide),
            Function.update_of_ne (show rHalt ≠ rInPos by decide), hu1H, hact_halt]
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        have hm1' : u1.maxReg ≤ max st.maxReg (max n (max W_in 2)) := by
          have := hin_le m (by omega); rw [hstm.2.2.1, hstN] at hm1; omega
        let act0 := N.transition u1.qN (if u1.regs rInLt = 0 then none else some true)
          (fun i => u1.bankTape bank i (u1.bankPos bank i))
        have hno := hnewO (act0.inputMove.apply (u1.regs rInPos))
        have hnh := hnewH (act0.inputMove.apply (u1.regs rInPos))
          (Function.update u1.regs rInPos (act0.inputMove.apply (u1.regs rInPos)) rOut + optBoolCode act0.output)
        dsimp only [act0] at hno hnh
        have hW_le : W_in ≤ max st.maxReg (max n (max W_in 2)) :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have h2_le : 2 ≤ max st.maxReg (max n (max W_in 2)) :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hu2m : u2.maxReg ≤ max st.maxReg (max n (max W_in 2)) := by
          simp only [u2, absApplyStepN]
          exact max_le (max_le (max_le hm1' (hnewIn.trans hW_le)) (hno.trans h2_le)) (hnh.trans h2_le)
        omega
  have h2N : s2.regs rN = n := by rw [h2o rN (by decide), h1o rN (by decide), hrN]
  have h2W : s2.regs rWait = 1 := by rw [h2o rWait (by decide), h1w]
  have h2H : s2.regs rHalt ≤ 1 := by rw [h2o rHalt (by decide), h1o rHalt (by decide)]; exact hrH
  obtain ⟨s3, hex3, h3str, h3O, h3H, h3inM, h3out, h3bank, h3reg, h3m⟩ :=
    hloop (j0 - k) k s2 (by omega) (le_refl k) h2str h2N h2W h2out h2H
  refine ⟨j0 + 1, s3, Exec.seq hex1 (Exec.seq hex2 hex3), by omega, h3str, h3O, h3H,
    h3inM.trans (hsim2.1.trans hsim1.1), h3out.trans (hout2.trans hout1), ?_, ?_, ?_⟩
  · intro b' hb'
    obtain ⟨hb1, hb2, hb3⟩ := h3bank b' hb'
    exact ⟨hb1.trans (hsim2.2.2.1.symm ▸ hsim1.2.2.1.symm ▸ rfl),
      hb2.trans (hsim2.2.2.2.1.symm ▸ hsim1.2.2.2.1.symm ▸ rfl),
      hb3.trans (hsim2.2.2.2.2.symm ▸ hsim1.2.2.2.2.symm ▸ rfl)⟩
  · intro q hq
    have hq19 : q ≠ rOut := fun h => by subst h; rcases hq with h | h <;> simp [rOut] at h
    have hq21 : q ≠ rWait := fun h => by subst h; rcases hq with h | h <;> simp [rWait] at h
    rw [h3reg q hq, h2o q hq19, h1o q hq21]
  · omega

private lemma streamAt_lt_of_cons {N : Machine} {n t_min : ℕ} {bank : Fin 2} {k : ℕ}
    {b : Bool} {rem : List Bool} {s : AbsState 40 N}
    (h : StreamAt N n t_min bank k (b :: rem) s) : k < t_min := by
  have hle := h.1
  by_contra hge
  have heq : k = t_min := by omega
  subst heq
  have hlen := congrArg List.length h.2.2.2.2.2.2
  simp at hlen

private lemma stReadCodeNat_exec (N : Machine) (n t_min W_in : ℕ) (bank : Fin 2)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (dst : RegIdx) (hdst : dst.1 < 17 ∨ dst = rTag) (hdstN : dst ≠ rN)
    (k q : ℕ) (rem : List Bool) (s : AbsState 40 N)
    (hstr : StreamAt N n t_min bank k (codeNat q ++ rem) s)
    (hrN : s.regs rN = n) (hrH : s.regs rHalt ≤ 1) :
    ∃ k' s', Exec N n (stReadCodeNat bank dst) s s' ∧
      k < k' ∧ StreamAt N n t_min bank k' rem s' ∧
      s'.regs dst = q ∧
      s'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
      s'.inPosM = s.inPosM ∧ s'.out = s.out ∧
      (∀ b', b' ≠ bank → s'.bankPos b' = s.bankPos b' ∧ s'.bankTape b' = s.bankTape b' ∧ s'.bankVis b' = s.bankVis b') ∧
      (∀ r : RegIdx, r ≠ dst → (r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36)) → s'.regs r = s.regs r) ∧
      s'.maxReg ≤ max s.maxReg (max n (max W_in (max q 2))) := by
  have hdst_ok : dst.1 < 17 ∨ (22 ≤ dst.1 ∧ dst.1 < 36) := by
    rcases hdst with h | rfl
    · left; exact h
    · right; decide
  have hdst17 : dst ≠ rInPos := fun h => by subst h; rcases hdst_ok with h | h <;> simp [rInPos] at h
  have hdst19 : dst ≠ rOut := fun h => by subst h; rcases hdst_ok with h | h <;> simp [rOut] at h
  have hdst20 : dst ≠ rHalt := fun h => by subst h; rcases hdst_ok with h | h <;> simp [rHalt] at h
  obtain ⟨s1, hex1, hsim1, hout1, h1d, h1o, h1m⟩ := stClear_exec N n dst s
  have h1str : StreamAt N n t_min bank k (codeNat q ++ rem) s1 := by
    rcases hstr with ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, hsim1.2.1.trans b, (h1o rInPos hdst17.symm).trans c,
      hsim1.2.2.1.symm ▸ d, hsim1.2.2.2.1.symm ▸ e, hsim1.2.2.2.2.symm ▸ f, g⟩
  have h1N : s1.regs rN = n := (h1o rN hdstN.symm).trans hrN
  have h1H : s1.regs rHalt ≤ 1 := by rw [h1o rHalt hdst20.symm]; exact hrH
  have hloop : ∀ (cnt acc k0 : ℕ) (st : AbsState 40 N),
      acc + cnt = q →
      StreamAt N n t_min bank k0 (List.replicate cnt true ++ false :: rem) st →
      st.regs dst = acc → st.regs rN = n → st.regs rHalt ≤ 1 →
      ∃ k' st', Exec N n (stSeqs [stPullBit bank, .dec rOut,
          .whilePos rOut (stSeqs [.inc dst, stPullBit bank, .dec rOut])]) st st' ∧
        k0 < k' ∧ StreamAt N n t_min bank k' rem st' ∧
        st'.regs dst = q ∧
        st'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
        st'.inPosM = st.inPosM ∧ st'.out = st.out ∧
        (∀ b', b' ≠ bank → st'.bankPos b' = st.bankPos b' ∧ st'.bankTape b' = st.bankTape b' ∧ st'.bankVis b' = st.bankVis b') ∧
        (∀ r : RegIdx, r ≠ dst → (r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36)) → st'.regs r = st.regs r) ∧
        st'.maxReg ≤ max st.maxReg (max n (max W_in (max q 2))) := by
    intro cnt
    induction cnt with
    | zero =>
      intro acc k0 st hsum hst0 hd0 hN0 hH0
      simp only [List.replicate_zero, List.nil_append] at hst0
      obtain ⟨k1, u1, hu1, hk01, h1str', h1O, h1H', h1in, h1out, h1bk, h1rg, h1mx⟩ :=
        stPullBit_exec N n t_min W_in bank ht_none hin_le k0 false rem st hst0 hN0 hH0
      have hdec := Exec.dec (n := n) rOut u1
      set u2 : AbsState 40 N := { u1 with regs := Function.update u1.regs rOut (u1.regs rOut - 1) }
      have hu2O : u2.regs rOut = 0 := by simp [u2, h1O]
      refine ⟨k1, u2, Exec.seq hu1 (Exec.seq hdec (Exec.whilePos_zero hu2O)), hk01, ?_, ?_, ?_, h1in, h1out, h1bk, ?_, ?_⟩
      · rcases h1str' with ⟨a, b, c, d, e, f, g⟩
        exact ⟨a, b, by simp [u2, show rInPos ≠ rOut by decide, c], d, e, f, g⟩
      · simp [u2, hdst19, h1rg dst hdst_ok, hd0]; omega
      · simp [u2, show rHalt ≠ rOut by decide]; exact h1H'
      · intro r hrd hrok
        have hr19 : r ≠ rOut := fun h => by subst h; rcases hrok with h | h <;> simp [rOut] at h
        simp [u2, hr19, h1rg r hrok]
      · simp only [u2]; omega
    | succ cnt ih =>
      intro acc k0 st hsum hst0 hd0 hN0 hH0
      simp only [List.replicate_succ, List.cons_append] at hst0
      obtain ⟨k1, u1, hu1, hk01, h1str', h1O, h1H', h1in, h1out, h1bk, h1rg, h1mx⟩ :=
        stPullBit_exec N n t_min W_in bank ht_none hin_le k0 true (List.replicate cnt true ++ false :: rem) st hst0 hN0 hH0
      have hk1_lt : k1 < t_min := by
        cases cnt with
        | zero => exact streamAt_lt_of_cons (by simpa using h1str')
        | succ cnt' => exact streamAt_lt_of_cons (by simpa [List.replicate_succ] using h1str')
      have h1H1 : u1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H'; exact h1H'
      have hdec := Exec.dec (n := n) rOut u1
      set u2 : AbsState 40 N := { u1 with regs := Function.update u1.regs rOut (u1.regs rOut - 1) }
      have hu2O : u2.regs rOut = 1 := by simp [u2, h1O]
      have hinc := Exec.inc (n := n) dst u2
      set u3 : AbsState 40 N := { u2 with regs := Function.update u2.regs dst (u2.regs dst + 1), maxReg := max u2.maxReg (u2.regs dst + 1) }
      have hu3str : StreamAt N n t_min bank k1 (List.replicate cnt true ++ false :: rem) u3 := by
        rcases h1str' with ⟨a, b, c, d, e, f, g⟩
        exact ⟨a, b, by simp [u3, u2, hdst17.symm, show rInPos ≠ rOut by decide, c], d, e, f, g⟩
      have hu3d : u3.regs dst = acc + 1 := by
        simp [u3, u2, hdst19, h1rg dst hdst_ok, hd0]
      have hu3N : u3.regs rN = n := by
        simp [u3, u2, hdstN.symm, show rN ≠ rOut by decide, h1rg rN (Or.inl (by decide)), hN0]
      have hu3H : u3.regs rHalt ≤ 1 := by
        simp [u3, u2, hdst20.symm, show rHalt ≠ rOut by decide]; exact h1H1
      obtain ⟨k', st', hrest, hk1k', hstr', hd', hH', hin', hout', hbk', hrg', hmx'⟩ :=
        ih (acc + 1) k1 u3 (by omega) hu3str hu3d hu3N hu3H
      cases hrest with
      | seq hpull hrest2 =>
        cases hrest2 with
        | seq hdec2 hwhile =>
          refine ⟨k', st',
            Exec.seq hu1 (Exec.seq hdec (Exec.whilePos_pos (by omega : u2.regs rOut ≠ 0)
              (Exec.seq hinc (Exec.seq hpull hdec2)) hwhile)),
            by omega, hstr', hd', hH', hin'.trans h1in, hout'.trans h1out, ?_, ?_, ?_⟩
          · intro b' hb'
            obtain ⟨a1, a2, a3⟩ := hbk' b' hb'
            obtain ⟨b1, b2, b3⟩ := h1bk b' hb'
            exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
          · intro r hrd hrok
            have hr19 : r ≠ rOut := fun h => by subst h; rcases hrok with h | h <;> simp [rOut] at h
            rw [hrg' r hrd hrok]
            simp [u3, u2, hrd, hr19, h1rg r hrok]
          · have : u3.maxReg = max u1.maxReg (acc + 1) := by
              simp [u3, u2, hdst19, h1rg dst hdst_ok, hd0]
            rw [this] at hmx'; omega
  have hcode : codeNat q ++ rem = List.replicate q true ++ false :: rem := by
    simp [codeNat, List.append_assoc]
  rw [hcode] at h1str
  obtain ⟨k', s2, hex2, hklt, h2str, h2d, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
    hloop q 0 k s1 (by omega) h1str h1d h1N h1H
  refine ⟨k', s2, Exec.seq hex1 hex2, hklt, h2str, h2d, h2H, h2in.trans hsim1.1, h2out.trans hout1, ?_, ?_, by omega⟩
  · intro b' hb'
    obtain ⟨a1, a2, a3⟩ := h2bk b' hb'
    exact ⟨a1.trans (hsim1.2.2.1.symm ▸ rfl), a2.trans (hsim1.2.2.2.1.symm ▸ rfl), a3.trans (hsim1.2.2.2.2.symm ▸ rfl)⟩
  · intro r hrd hrok; rw [h2rg r hrd hrok, h1o r hrd]

private lemma stSkipCodeNat_exec (N : Machine) (n t_min W_in : ℕ) (bank : Fin 2)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (k q : ℕ) (rem : List Bool) (s : AbsState 40 N)
    (hstr : StreamAt N n t_min bank k (codeNat q ++ rem) s)
    (hrN : s.regs rN = n) (hrH : s.regs rHalt ≤ 1) :
    ∃ k' s', Exec N n (stSkipCodeNat bank) s s' ∧
      k < k' ∧ StreamAt N n t_min bank k' rem s' ∧
      s'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
      s'.inPosM = s.inPosM ∧ s'.out = s.out ∧
      (∀ b', b' ≠ bank → s'.bankPos b' = s.bankPos b' ∧ s'.bankTape b' = s.bankTape b' ∧ s'.bankVis b' = s.bankVis b') ∧
      (∀ r : RegIdx, r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) → s'.regs r = s.regs r) ∧
      s'.maxReg ≤ max s.maxReg (max n (max W_in 2)) := by
  have hcode : codeNat q ++ rem = List.replicate q true ++ false :: rem := by
    simp [codeNat, List.append_assoc]
  rw [hcode] at hstr
  clear hcode
  induction q generalizing k s with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at hstr
    obtain ⟨k1, u1, hu1, hk01, h1str, h1O, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stPullBit_exec N n t_min W_in bank ht_none hin_le k false rem s hstr hrN hrH
    have hdec := Exec.dec (n := n) rOut u1
    set u2 : AbsState 40 N := { u1 with regs := Function.update u1.regs rOut (u1.regs rOut - 1) }
    have hu2O : u2.regs rOut = 0 := by simp [u2, h1O]
    refine ⟨k1, u2, Exec.seq hu1 (Exec.seq hdec (Exec.whilePos_zero hu2O)), hk01, ?_, ?_, h1in, h1out, h1bk, ?_, ?_⟩
    · rcases h1str with ⟨a, b, c, d, e, f, g⟩
      exact ⟨a, b, by simp [u2, show rInPos ≠ rOut by decide, c], d, e, f, g⟩
    · simp [u2, show rHalt ≠ rOut by decide]; exact h1H
    · intro r hrok
      have hr19 : r ≠ rOut := fun h => by subst h; rcases hrok with h | h <;> simp [rOut] at h
      simp [u2, hr19, h1rg r hrok]
    · simp only [u2]; exact h1mx
  | succ q ih =>
    simp only [List.replicate_succ, List.cons_append] at hstr
    obtain ⟨k1, u1, hu1, hk01, h1str, h1O, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stPullBit_exec N n t_min W_in bank ht_none hin_le k true (List.replicate q true ++ false :: rem) s hstr hrN hrH
    have hk1_lt : k1 < t_min := by
      cases q with
      | zero => exact streamAt_lt_of_cons (by simpa using h1str)
      | succ q' => exact streamAt_lt_of_cons (by simpa [List.replicate_succ] using h1str)
    have h1H1 : u1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have hdec := Exec.dec (n := n) rOut u1
    set u2 : AbsState 40 N := { u1 with regs := Function.update u1.regs rOut (u1.regs rOut - 1) }
    have hu2O : u2.regs rOut = 1 := by simp [u2, h1O]
    have hu2str : StreamAt N n t_min bank k1 (List.replicate q true ++ false :: rem) u2 := by
      rcases h1str with ⟨a, b, c, d, e, f, g⟩
      exact ⟨a, b, by simp [u2, show rInPos ≠ rOut by decide, c], d, e, f, g⟩
    have hu2N : u2.regs rN = n := by simp [u2, show rN ≠ rOut by decide, h1rg rN (Or.inl (by decide)), hrN]
    have hu2H : u2.regs rHalt ≤ 1 := by simp [u2, show rHalt ≠ rOut by decide]; exact h1H1
    obtain ⟨k', st', hrest, hk1k', hstr', hH', hin', hout', hbk', hrg', hmx'⟩ := ih k1 u2 hu2str hu2N hu2H
    cases hrest with
    | seq hpull hrest2 =>
      cases hrest2 with
      | seq hdec2 hwhile =>
        refine ⟨k', st',
          Exec.seq hu1 (Exec.seq hdec (Exec.whilePos_pos (by omega : u2.regs rOut ≠ 0)
            (Exec.seq hpull hdec2) hwhile)),
          by omega, hstr', hH', hin'.trans h1in, hout'.trans h1out, ?_, ?_, by simp only [u2] at hmx'; omega⟩
        · intro b' hb'
          obtain ⟨a1, a2, a3⟩ := hbk' b' hb'
          obtain ⟨b1, b2, b3⟩ := h1bk b' hb'
          exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
        · intro r hrok
          have hr19 : r ≠ rOut := fun h => by subst h; rcases hrok with h | h <;> simp [rOut] at h
          rw [hrg' r hrok]; simp [u2, hr19, h1rg r hrok]

private lemma stSkipGate_exec (N : Machine) (n t_min W_in : ℕ) (bank : Fin 2)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (k : ℕ) (g : Gate) (rem : List Bool) (s : AbsState 40 N)
    (hstr : StreamAt N n t_min bank k (encodeGate g ++ rem) s)
    (hrN : s.regs rN = n) (hrH : s.regs rHalt ≤ 1) :
    ∃ k' s', Exec N n (stSkipGate bank) s s' ∧
      k < k' ∧ StreamAt N n t_min bank k' rem s' ∧
      s'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
      s'.inPosM = s.inPosM ∧ s'.out = s.out ∧
      (∀ b', b' ≠ bank → s'.bankPos b' = s.bankPos b' ∧ s'.bankTape b' = s.bankTape b' ∧ s'.bankVis b' = s.bankVis b') ∧
      (∀ r : RegIdx, r.1 < 17 ∨ (23 ≤ r.1 ∧ r.1 < 36) → s'.regs r = s.regs r) ∧
      s'.maxReg ≤ max s.maxReg (max n (max W_in 4)) := by
  have hdecTag : ∀ (st : AbsState 40 N) (kk : ℕ) (rr : List Bool),
      StreamAt N n t_min bank kk rr st →
      StreamAt N n t_min bank kk rr { st with regs := Function.update st.regs rTag (st.regs rTag - 1) } := by
    intro st kk rr h; rcases h with ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, b, by simp [show rInPos ≠ rTag by decide, c], d, e, f, g⟩
  cases g with
  | input i =>
    simp only [encodeGate, List.append_assoc] at hstr
    obtain ⟨k1, s1, hex1, hk01, h1str, h1tag, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stReadCodeNat_exec N n t_min W_in bank ht_none hin_le rTag (Or.inr rfl) (by decide) k 0 (codeNat i ++ rem) s hstr hrN hrH
    have hk1_lt : k1 < t_min := by
      cases i <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h1str)
    have h1H1 : s1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have h1N : s1.regs rN = n := (h1rg rN (by decide) (Or.inl (by decide))).trans hrN
    obtain ⟨k2, s2, hex2, hk12, h2str, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
      stSkipCodeNat_exec N n t_min W_in bank ht_none hin_le k1 i rem s1 h1str h1N h1H1
    refine ⟨k2, s2, Exec.seq hex1 (Exec.ifZero_true h1tag hex2), by omega, h2str, h2H,
      h2in.trans h1in, h2out.trans h1out, ?_, ?_, by omega⟩
    · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h2bk b' hb'; obtain ⟨b1, b2, b3⟩ := h1bk b' hb'
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    · intro r hr; have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
      have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [h2rg r hr', h1rg r hrT hr']
  | const b =>
    simp only [encodeGate, List.append_assoc, List.cons_append, List.nil_append] at hstr
    obtain ⟨k1, s1, hex1, hk01, h1str, h1tag, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stReadCodeNat_exec N n t_min W_in bank ht_none hin_le rTag (Or.inr rfl) (by decide) k 1 (b :: rem) s hstr hrN hrH
    have hk1_lt : k1 < t_min := streamAt_lt_of_cons h1str
    have h1H1 : s1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have hd1 := Exec.dec (n := n) rTag s1
    set s1a : AbsState 40 N := { s1 with regs := Function.update s1.regs rTag (s1.regs rTag - 1) }
    have hs1a_tag : s1a.regs rTag = 0 := by simp [s1a, h1tag]
    have hs1aN : s1a.regs rN = n := by simp [s1a, show rN ≠ rTag by decide, h1rg rN (by decide) (Or.inl (by decide)), hrN]
    have hs1aH : s1a.regs rHalt ≤ 1 := by simp [s1a, show rHalt ≠ rTag by decide]; exact h1H1
    obtain ⟨k2, s2, hex2, hk12, h2str, _, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
      stPullBit_exec N n t_min W_in bank ht_none hin_le k1 b rem s1a (hdecTag s1 k1 (b :: rem) h1str) hs1aN hs1aH
    refine ⟨k2, s2, Exec.seq hex1 (Exec.ifZero_false (by omega) (Exec.seq hd1 (Exec.ifZero_true hs1a_tag hex2))),
      by omega, h2str, h2H, h2in.trans h1in, h2out.trans h1out, ?_, ?_, by simp only [s1a] at h2mx; omega⟩
    · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h2bk b' hb'; obtain ⟨b1, b2, b3⟩ := h1bk b' hb'
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    · intro r hr; have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
      have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [h2rg r hr']; simp [s1a, hrT, h1rg r hrT hr']
  | and a b =>
    simp only [encodeGate, List.append_assoc] at hstr
    obtain ⟨k1, s1, hex1, hk01, h1str, h1tag, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stReadCodeNat_exec N n t_min W_in bank ht_none hin_le rTag (Or.inr rfl) (by decide) k 2 (codeNat a ++ (codeNat b ++ rem)) s hstr hrN hrH
    have hk1_lt : k1 < t_min := by cases a <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h1str)
    have h1H1 : s1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have hd1 := Exec.dec (n := n) rTag s1
    set s1a : AbsState 40 N := { s1 with regs := Function.update s1.regs rTag (s1.regs rTag - 1) }
    have hd2 := Exec.dec (n := n) rTag s1a
    set s1b : AbsState 40 N := { s1a with regs := Function.update s1a.regs rTag (s1a.regs rTag - 1) }
    have hs1a_t : s1a.regs rTag = 1 := by simp [s1a, h1tag]
    have hs1b_t : s1b.regs rTag = 0 := by simp [s1b, hs1a_t]
    have hs1bN : s1b.regs rN = n := by simp [s1b, s1a, show rN ≠ rTag by decide, h1rg rN (by decide) (Or.inl (by decide)), hrN]
    have hs1bH : s1b.regs rHalt ≤ 1 := by simp [s1b, s1a, show rHalt ≠ rTag by decide]; exact h1H1
    obtain ⟨k2, s2, hex2, hk12, h2str, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
      stSkipCodeNat_exec N n t_min W_in bank ht_none hin_le k1 a (codeNat b ++ rem) s1b (hdecTag _ _ _ (hdecTag _ _ _ h1str)) hs1bN hs1bH
    have hk2_lt : k2 < t_min := by cases b <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h2str)
    have h2H1 : s2.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h2H; exact h2H
    have h2N : s2.regs rN = n := (h2rg rN (Or.inl (by decide))).trans hs1bN
    obtain ⟨k3, s3, hex3, hk23, h3str, h3H, h3in, h3out, h3bk, h3rg, h3mx⟩ :=
      stSkipCodeNat_exec N n t_min W_in bank ht_none hin_le k2 b rem s2 h2str h2N h2H1
    refine ⟨k3, s3, Exec.seq hex1 (Exec.ifZero_false (by omega) (Exec.seq hd1 (Exec.ifZero_false (by omega) (Exec.seq hd2 (Exec.ifZero_true hs1b_t (Exec.seq hex2 hex3)))))),
      by omega, h3str, h3H, h3in.trans (h2in.trans h1in), h3out.trans (h2out.trans h1out), ?_, ?_, by simp only [s1b, s1a] at h2mx; omega⟩
    · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h3bk b' hb'; obtain ⟨b1, b2, b3⟩ := h2bk b' hb'; obtain ⟨c1, c2, c3⟩ := h1bk b' hb'
      exact ⟨a1.trans (b1.trans c1), a2.trans (b2.trans c2), a3.trans (b3.trans c3)⟩
    · intro r hr; have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
      have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [h3rg r hr', h2rg r hr']; simp [s1b, s1a, hrT, h1rg r hrT hr']
  | or a b =>
    simp only [encodeGate, List.append_assoc] at hstr
    obtain ⟨k1, s1, hex1, hk01, h1str, h1tag, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stReadCodeNat_exec N n t_min W_in bank ht_none hin_le rTag (Or.inr rfl) (by decide) k 3 (codeNat a ++ (codeNat b ++ rem)) s hstr hrN hrH
    have hk1_lt : k1 < t_min := by cases a <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h1str)
    have h1H1 : s1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have hd1 := Exec.dec (n := n) rTag s1
    set s1a : AbsState 40 N := { s1 with regs := Function.update s1.regs rTag (s1.regs rTag - 1) }
    have hd2 := Exec.dec (n := n) rTag s1a
    set s1b : AbsState 40 N := { s1a with regs := Function.update s1a.regs rTag (s1a.regs rTag - 1) }
    have hd3 := Exec.dec (n := n) rTag s1b
    set s1c : AbsState 40 N := { s1b with regs := Function.update s1b.regs rTag (s1b.regs rTag - 1) }
    have hs1a_t : s1a.regs rTag = 2 := by simp [s1a, h1tag]
    have hs1b_t : s1b.regs rTag = 1 := by simp [s1b, hs1a_t]
    have hs1c_t : s1c.regs rTag = 0 := by simp [s1c, hs1b_t]
    have hs1cN : s1c.regs rN = n := by simp [s1c, s1b, s1a, show rN ≠ rTag by decide, h1rg rN (by decide) (Or.inl (by decide)), hrN]
    have hs1cH : s1c.regs rHalt ≤ 1 := by simp [s1c, s1b, s1a, show rHalt ≠ rTag by decide]; exact h1H1
    obtain ⟨k2, s2, hex2, hk12, h2str, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
      stSkipCodeNat_exec N n t_min W_in bank ht_none hin_le k1 a (codeNat b ++ rem) s1c (hdecTag _ _ _ (hdecTag _ _ _ (hdecTag _ _ _ h1str))) hs1cN hs1cH
    have hk2_lt : k2 < t_min := by cases b <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h2str)
    have h2H1 : s2.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h2H; exact h2H
    have h2N : s2.regs rN = n := (h2rg rN (Or.inl (by decide))).trans hs1cN
    obtain ⟨k3, s3, hex3, hk23, h3str, h3H, h3in, h3out, h3bk, h3rg, h3mx⟩ :=
      stSkipCodeNat_exec N n t_min W_in bank ht_none hin_le k2 b rem s2 h2str h2N h2H1
    refine ⟨k3, s3, Exec.seq hex1 (Exec.ifZero_false (by omega) (Exec.seq hd1 (Exec.ifZero_false (by omega)
      (Exec.seq hd2 (Exec.ifZero_false (by omega) (Exec.seq hd3 (Exec.ifZero_true hs1c_t (Exec.seq hex2 hex3)))))))),
      by omega, h3str, h3H, h3in.trans (h2in.trans h1in), h3out.trans (h2out.trans h1out), ?_, ?_, by simp only [s1c, s1b, s1a] at h2mx; omega⟩
    · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h3bk b' hb'; obtain ⟨b1, b2, b3⟩ := h2bk b' hb'; obtain ⟨c1, c2, c3⟩ := h1bk b' hb'
      exact ⟨a1.trans (b1.trans c1), a2.trans (b2.trans c2), a3.trans (b3.trans c3)⟩
    · intro r hr; have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
      have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [h3rg r hr', h2rg r hr']; simp [s1c, s1b, s1a, hrT, h1rg r hrT hr']
  | not a =>
    simp only [encodeGate, List.append_assoc] at hstr
    obtain ⟨k1, s1, hex1, hk01, h1str, h1tag, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stReadCodeNat_exec N n t_min W_in bank ht_none hin_le rTag (Or.inr rfl) (by decide) k 4 (codeNat a ++ rem) s hstr hrN hrH
    have hk1_lt : k1 < t_min := by cases a <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h1str)
    have h1H1 : s1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have hd1 := Exec.dec (n := n) rTag s1
    set s1a : AbsState 40 N := { s1 with regs := Function.update s1.regs rTag (s1.regs rTag - 1) }
    have hd2 := Exec.dec (n := n) rTag s1a
    set s1b : AbsState 40 N := { s1a with regs := Function.update s1a.regs rTag (s1a.regs rTag - 1) }
    have hd3 := Exec.dec (n := n) rTag s1b
    set s1c : AbsState 40 N := { s1b with regs := Function.update s1b.regs rTag (s1b.regs rTag - 1) }
    have hs1a_t : s1a.regs rTag = 3 := by simp [s1a, h1tag]
    have hs1b_t : s1b.regs rTag = 2 := by simp [s1b, hs1a_t]
    have hs1c_t : s1c.regs rTag = 1 := by simp [s1c, hs1b_t]
    have hs1cN : s1c.regs rN = n := by simp [s1c, s1b, s1a, show rN ≠ rTag by decide, h1rg rN (by decide) (Or.inl (by decide)), hrN]
    have hs1cH : s1c.regs rHalt ≤ 1 := by simp [s1c, s1b, s1a, show rHalt ≠ rTag by decide]; exact h1H1
    obtain ⟨k2, s2, hex2, hk12, h2str, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
      stSkipCodeNat_exec N n t_min W_in bank ht_none hin_le k1 a rem s1c (hdecTag _ _ _ (hdecTag _ _ _ (hdecTag _ _ _ h1str))) hs1cN hs1cH
    refine ⟨k2, s2, Exec.seq hex1 (Exec.ifZero_false (by omega) (Exec.seq hd1 (Exec.ifZero_false (by omega)
      (Exec.seq hd2 (Exec.ifZero_false (by omega) (Exec.seq hd3 (Exec.ifZero_false (by omega) hex2))))))),
      by omega, h2str, h2H, h2in.trans h1in, h2out.trans h1out, ?_, ?_, by simp only [s1c, s1b, s1a] at h2mx; omega⟩
    · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h2bk b' hb'; obtain ⟨b1, b2, b3⟩ := h1bk b' hb'
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    · intro r hr; have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
      have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [h2rg r hr']; simp [s1c, s1b, s1a, hrT, h1rg r hrT hr']

private lemma stFwdBit_exec (N : Machine) (n t_min W_in : ℕ) (bank : Fin 2)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (k : ℕ) (b : Bool) (rem : List Bool) (s : AbsState 40 N)
    (hstr : StreamAt N n t_min bank k (b :: rem) s)
    (hrN : s.regs rN = n) (hrH : s.regs rHalt ≤ 1) :
    ∃ k' s', Exec N n (stFwdBit bank) s s' ∧
      k < k' ∧ StreamAt N n t_min bank k' rem s' ∧
      s'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
      s'.inPosM = s.inPosM ∧ s'.out = s.out ++ [b] ∧
      (∀ b', b' ≠ bank → s'.bankPos b' = s.bankPos b' ∧ s'.bankTape b' = s.bankTape b' ∧ s'.bankVis b' = s.bankVis b') ∧
      (∀ r : RegIdx, r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) → s'.regs r = s.regs r) ∧
      s'.maxReg ≤ max s.maxReg (max n (max W_in 2)) := by
  obtain ⟨k1, u1, hu1, hk01, h1str, h1O, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
    stPullBit_exec N n t_min W_in bank ht_none hin_le k b rem s hstr hrN hrH
  have hdec := Exec.dec (n := n) rOut u1
  set u2 : AbsState 40 N := { u1 with regs := Function.update u1.regs rOut (u1.regs rOut - 1) }
  cases b with
  | false =>
    have hu2O : u2.regs rOut = 0 := by simp [u2, h1O]
    have he := Exec.emit (n := n) false u2
    refine ⟨k1, { u2 with out := u2.out ++ [false] },
      Exec.seq hu1 (Exec.seq hdec (Exec.ifZero_true hu2O he)), hk01, ?_, ?_, h1in, by simp [u2, h1out], h1bk, ?_, h1mx⟩
    · rcases h1str with ⟨a, b, c, d, e, f, g⟩
      exact ⟨a, b, by simp [u2, show rInPos ≠ rOut by decide, c], d, e, f, g⟩
    · simp [u2, show rHalt ≠ rOut by decide]; exact h1H
    · intro r hr; have hr19 : r ≠ rOut := fun h => by subst h; rcases hr with h | h <;> simp [rOut] at h
      simp [u2, hr19, h1rg r hr]
  | true =>
    have hu2O : u2.regs rOut = 1 := by simp [u2, h1O]
    have he := Exec.emit (n := n) true u2
    refine ⟨k1, { u2 with out := u2.out ++ [true] },
      Exec.seq hu1 (Exec.seq hdec (Exec.ifZero_false (by omega) he)), hk01, ?_, ?_, h1in, by simp [u2, h1out], h1bk, ?_, h1mx⟩
    · rcases h1str with ⟨a, b, c, d, e, f, g⟩
      exact ⟨a, b, by simp [u2, show rInPos ≠ rOut by decide, c], d, e, f, g⟩
    · simp [u2, show rHalt ≠ rOut by decide]; exact h1H
    · intro r hr; have hr19 : r ≠ rOut := fun h => by subst h; rcases hr with h | h <;> simp [rOut] at h
      simp [u2, hr19, h1rg r hr]

private lemma stFwdCodeNat_exec (N : Machine) (n t_min W_in : ℕ) (bank : Fin 2)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (k q : ℕ) (rem : List Bool) (s : AbsState 40 N)
    (hstr : StreamAt N n t_min bank k (codeNat q ++ rem) s)
    (hrN : s.regs rN = n) (hrH : s.regs rHalt ≤ 1) :
    ∃ k' s', Exec N n (stFwdCodeNat bank) s s' ∧
      k < k' ∧ StreamAt N n t_min bank k' rem s' ∧
      s'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
      s'.inPosM = s.inPosM ∧ s'.out = s.out ++ codeNat q ∧
      (∀ b', b' ≠ bank → s'.bankPos b' = s.bankPos b' ∧ s'.bankTape b' = s.bankTape b' ∧ s'.bankVis b' = s.bankVis b') ∧
      (∀ r : RegIdx, r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) → s'.regs r = s.regs r) ∧
      s'.maxReg ≤ max s.maxReg (max n (max W_in 2)) := by
  have hcode : codeNat q ++ rem = List.replicate q true ++ false :: rem := by simp [codeNat, List.append_assoc]
  rw [hcode] at hstr
  have hloop : ∀ (cnt k0 : ℕ) (st : AbsState 40 N),
      StreamAt N n t_min bank k0 (List.replicate cnt true ++ false :: rem) st →
      st.regs rN = n → st.regs rHalt ≤ 1 →
      ∃ k' st', Exec N n (stSeqs [stPullBit bank, .dec rOut,
          .whilePos rOut (stSeqs [.emit true, stPullBit bank, .dec rOut]), .emit false]) st st' ∧
        k0 < k' ∧ StreamAt N n t_min bank k' rem st' ∧
        st'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
        st'.inPosM = st.inPosM ∧ st'.out = st.out ++ (List.replicate cnt true ++ [false]) ∧
        (∀ b', b' ≠ bank → st'.bankPos b' = st.bankPos b' ∧ st'.bankTape b' = st.bankTape b' ∧ st'.bankVis b' = st.bankVis b') ∧
        (∀ r : RegIdx, r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) → st'.regs r = st.regs r) ∧
        st'.maxReg ≤ max st.maxReg (max n (max W_in 2)) := by
    intro cnt
    induction cnt with
    | zero =>
      intro k0 st hst0 hN0 hH0
      simp only [List.replicate_zero, List.nil_append] at hst0
      obtain ⟨k1, u1, hu1, hk01, h1str, h1O, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
        stPullBit_exec N n t_min W_in bank ht_none hin_le k0 false rem st hst0 hN0 hH0
      have hdec := Exec.dec (n := n) rOut u1
      set u2 : AbsState 40 N := { u1 with regs := Function.update u1.regs rOut (u1.regs rOut - 1) }
      have hu2O : u2.regs rOut = 0 := by simp [u2, h1O]
      have he := Exec.emit (n := n) false u2
      refine ⟨k1, { u2 with out := u2.out ++ [false] },
        Exec.seq hu1 (Exec.seq hdec (Exec.seq (Exec.whilePos_zero hu2O) he)), hk01, ?_, ?_, h1in,
        by simp [u2, h1out], h1bk, ?_, h1mx⟩
      · rcases h1str with ⟨a, b, c, d, e, f, g⟩
        exact ⟨a, b, by simp [u2, show rInPos ≠ rOut by decide, c], d, e, f, g⟩
      · simp [u2, show rHalt ≠ rOut by decide]; exact h1H
      · intro r hr; have hr19 : r ≠ rOut := fun h => by subst h; rcases hr with h | h <;> simp [rOut] at h
        simp [u2, hr19, h1rg r hr]
    | succ cnt ih =>
      intro k0 st hst0 hN0 hH0
      simp only [List.replicate_succ, List.cons_append] at hst0
      obtain ⟨k1, u1, hu1, hk01, h1str, h1O, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
        stPullBit_exec N n t_min W_in bank ht_none hin_le k0 true (List.replicate cnt true ++ false :: rem) st hst0 hN0 hH0
      have hk1_lt : k1 < t_min := by
        cases cnt with
        | zero => exact streamAt_lt_of_cons (by simpa using h1str)
        | succ cnt' => exact streamAt_lt_of_cons (by simpa [List.replicate_succ] using h1str)
      have h1H1 : u1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
      have hdec := Exec.dec (n := n) rOut u1
      set u2 : AbsState 40 N := { u1 with regs := Function.update u1.regs rOut (u1.regs rOut - 1) }
      have hu2O : u2.regs rOut = 1 := by simp [u2, h1O]
      have heT := Exec.emit (n := n) true u2
      set u3 : AbsState 40 N := { u2 with out := u2.out ++ [true] }
      have hu3str : StreamAt N n t_min bank k1 (List.replicate cnt true ++ false :: rem) u3 := by
        rcases h1str with ⟨a, b, c, d, e, f, g⟩
        exact ⟨a, b, by simp [u3, u2, show rInPos ≠ rOut by decide, c], d, e, f, g⟩
      have hu3N : u3.regs rN = n := by simp [u3, u2, show rN ≠ rOut by decide, h1rg rN (Or.inl (by decide)), hN0]
      have hu3H : u3.regs rHalt ≤ 1 := by simp [u3, u2, show rHalt ≠ rOut by decide]; exact h1H1
      obtain ⟨k', st', hrest, hk1k', hstr', hH', hin', hout', hbk', hrg', hmx'⟩ := ih k1 u3 hu3str hu3N hu3H
      cases hrest with
      | seq hpull hrest2 =>
        cases hrest2 with
        | seq hdec2 hrest3 =>
          cases hrest3 with
          | seq hwhile heF =>
            refine ⟨k', st',
              Exec.seq hu1 (Exec.seq hdec (Exec.seq (Exec.whilePos_pos (by omega : u2.regs rOut ≠ 0)
                (Exec.seq heT (Exec.seq hpull hdec2)) hwhile) heF)),
              by omega, hstr', hH', hin'.trans h1in, ?_, ?_, ?_, by simp only [u3, u2] at hmx'; omega⟩
            · rw [hout']; simp [u3, u2, h1out, List.replicate_succ]
            · intro b' hb'; obtain ⟨a1, a2, a3⟩ := hbk' b' hb'; obtain ⟨b1, b2, b3⟩ := h1bk b' hb'
              exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
            · intro r hr; have hr19 : r ≠ rOut := fun h => by subst h; rcases hr with h | h <;> simp [rOut] at h
              rw [hrg' r hr]; simp [u3, u2, hr19, h1rg r hr]
  exact hloop q k s hstr hrN hrH

private lemma stFwdCodeNatRead_exec (N : Machine) (n t_min W_in : ℕ) (bank : Fin 2)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (k q : ℕ) (rem : List Bool) (s : AbsState 40 N)
    (hstr : StreamAt N n t_min bank k (codeNat q ++ rem) s)
    (hrN : s.regs rN = n) (hrH : s.regs rHalt ≤ 1) :
    ∃ k' s', Exec N n (stFwdCodeNatRead bank rTag) s s' ∧
      k < k' ∧ StreamAt N n t_min bank k' rem s' ∧
      s'.regs rTag = q ∧
      s'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
      s'.inPosM = s.inPosM ∧ s'.out = s.out ++ codeNat q ∧
      (∀ b', b' ≠ bank → s'.bankPos b' = s.bankPos b' ∧ s'.bankTape b' = s.bankTape b' ∧ s'.bankVis b' = s.bankVis b') ∧
      (∀ r : RegIdx, r.1 < 17 ∨ (23 ≤ r.1 ∧ r.1 < 36) → s'.regs r = s.regs r) ∧
      s'.maxReg ≤ max s.maxReg (max n (max W_in (max q 2))) := by
  obtain ⟨s1, hex1, hsim1, hout1, h1d, h1o, h1m⟩ := stClear_exec N n rTag s
  have h1str : StreamAt N n t_min bank k (List.replicate q true ++ false :: rem) s1 := by
    rcases hstr with ⟨a, b, c, d, e, f, g⟩
    have hcode : codeNat q ++ rem = List.replicate q true ++ false :: rem := by simp [codeNat, List.append_assoc]
    rw [hcode] at g
    exact ⟨a, hsim1.2.1.trans b, (h1o rInPos (by decide)).trans c,
      hsim1.2.2.1.symm ▸ d, hsim1.2.2.2.1.symm ▸ e, hsim1.2.2.2.2.symm ▸ f, g⟩
  have h1N : s1.regs rN = n := (h1o rN (by decide)).trans hrN
  have h1H : s1.regs rHalt ≤ 1 := by rw [h1o rHalt (by decide)]; exact hrH
  have hloop : ∀ (cnt acc k0 : ℕ) (st : AbsState 40 N),
      acc + cnt = q →
      StreamAt N n t_min bank k0 (List.replicate cnt true ++ false :: rem) st →
      st.regs rTag = acc → st.regs rN = n → st.regs rHalt ≤ 1 →
      ∃ k' st', Exec N n (stSeqs [stPullBit bank, .dec rOut,
          .whilePos rOut (stSeqs [.emit true, .inc rTag, stPullBit bank, .dec rOut]), .emit false]) st st' ∧
        k0 < k' ∧ StreamAt N n t_min bank k' rem st' ∧
        st'.regs rTag = q ∧
        st'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
        st'.inPosM = st.inPosM ∧ st'.out = st.out ++ (List.replicate cnt true ++ [false]) ∧
        (∀ b', b' ≠ bank → st'.bankPos b' = st.bankPos b' ∧ st'.bankTape b' = st.bankTape b' ∧ st'.bankVis b' = st.bankVis b') ∧
        (∀ r : RegIdx, r.1 < 17 ∨ (23 ≤ r.1 ∧ r.1 < 36) → st'.regs r = st.regs r) ∧
        st'.maxReg ≤ max st.maxReg (max n (max W_in (max q 2))) := by
    intro cnt
    induction cnt with
    | zero =>
      intro acc k0 st hsum hst0 hd0 hN0 hH0
      simp only [List.replicate_zero, List.nil_append] at hst0
      obtain ⟨k1, u1, hu1, hk01, h1str', h1O, h1H', h1in, h1out, h1bk, h1rg, h1mx⟩ :=
        stPullBit_exec N n t_min W_in bank ht_none hin_le k0 false rem st hst0 hN0 hH0
      have hdec := Exec.dec (n := n) rOut u1
      set u2 : AbsState 40 N := { u1 with regs := Function.update u1.regs rOut (u1.regs rOut - 1) }
      have hu2O : u2.regs rOut = 0 := by simp [u2, h1O]
      have he := Exec.emit (n := n) false u2
      refine ⟨k1, { u2 with out := u2.out ++ [false] },
        Exec.seq hu1 (Exec.seq hdec (Exec.seq (Exec.whilePos_zero hu2O) he)), hk01, ?_, ?_, ?_, h1in,
        by simp [u2, h1out], h1bk, ?_, by simp only [u2]; omega⟩
      · rcases h1str' with ⟨a, b, c, d, e, f, g⟩
        exact ⟨a, b, by simp [u2, show rInPos ≠ rOut by decide, c], d, e, f, g⟩
      · simp [u2, show rTag ≠ rOut by decide, h1rg rTag (Or.inr (by decide)), hd0]; omega
      · simp [u2, show rHalt ≠ rOut by decide]; exact h1H'
      · intro r hr; have hr19 : r ≠ rOut := fun h => by subst h; rcases hr with h | h <;> simp [rOut] at h
        have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
        simp [u2, hr19, h1rg r hr']
    | succ cnt ih =>
      intro acc k0 st hsum hst0 hd0 hN0 hH0
      simp only [List.replicate_succ, List.cons_append] at hst0
      obtain ⟨k1, u1, hu1, hk01, h1str', h1O, h1H', h1in, h1out, h1bk, h1rg, h1mx⟩ :=
        stPullBit_exec N n t_min W_in bank ht_none hin_le k0 true (List.replicate cnt true ++ false :: rem) st hst0 hN0 hH0
      have hk1_lt : k1 < t_min := by
        cases cnt with
        | zero => exact streamAt_lt_of_cons (by simpa using h1str')
        | succ cnt' => exact streamAt_lt_of_cons (by simpa [List.replicate_succ] using h1str')
      have h1H1 : u1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H'; exact h1H'
      have hdec := Exec.dec (n := n) rOut u1
      set u2 : AbsState 40 N := { u1 with regs := Function.update u1.regs rOut (u1.regs rOut - 1) }
      have hu2O : u2.regs rOut = 1 := by simp [u2, h1O]
      have heT := Exec.emit (n := n) true u2
      set u3 : AbsState 40 N := { u2 with out := u2.out ++ [true] }
      have hinc := Exec.inc (n := n) rTag u3
      set u4 : AbsState 40 N := { u3 with regs := Function.update u3.regs rTag (u3.regs rTag + 1), maxReg := max u3.maxReg (u3.regs rTag + 1) }
      have hu4str : StreamAt N n t_min bank k1 (List.replicate cnt true ++ false :: rem) u4 := by
        rcases h1str' with ⟨a, b, c, d, e, f, g⟩
        exact ⟨a, b, by simp [u4, u3, u2, show rInPos ≠ rTag by decide, show rInPos ≠ rOut by decide, c], d, e, f, g⟩
      have hu4t : u4.regs rTag = acc + 1 := by
        simp [u4, u3, u2, show rTag ≠ rOut by decide, h1rg rTag (Or.inr (by decide)), hd0]
      have hu4N : u4.regs rN = n := by
        simp [u4, u3, u2, show rN ≠ rTag by decide, show rN ≠ rOut by decide, h1rg rN (Or.inl (by decide)), hN0]
      have hu4H : u4.regs rHalt ≤ 1 := by
        simp [u4, u3, u2, show rHalt ≠ rTag by decide, show rHalt ≠ rOut by decide]; exact h1H1
      obtain ⟨k', st', hrest, hk1k', hstr', ht', hH', hin', hout', hbk', hrg', hmx'⟩ :=
        ih (acc + 1) k1 u4 (by omega) hu4str hu4t hu4N hu4H
      cases hrest with
      | seq hpull hrest2 =>
        cases hrest2 with
        | seq hdec2 hrest3 =>
          cases hrest3 with
          | seq hwhile heF =>
            refine ⟨k', st',
              Exec.seq hu1 (Exec.seq hdec (Exec.seq (Exec.whilePos_pos (by omega : u2.regs rOut ≠ 0)
                (Exec.seq heT (Exec.seq hinc (Exec.seq hpull hdec2))) hwhile) heF)),
              by omega, hstr', ht', hH', hin'.trans h1in, ?_, ?_, ?_, ?_⟩
            · rw [hout']; simp [u4, u3, u2, h1out, List.replicate_succ]
            · intro b' hb'; obtain ⟨a1, a2, a3⟩ := hbk' b' hb'; obtain ⟨b1, b2, b3⟩ := h1bk b' hb'
              exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
            · intro r hr
              have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
              have hr19 : r ≠ rOut := fun h => by subst h; rcases hr with h | h <;> simp [rOut] at h
              have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
              rw [hrg' r hr]; simp [u4, u3, u2, hrT, hr19, h1rg r hr']
            · have : u4.maxReg = max u1.maxReg (acc + 1) := by
                simp [u4, u3, u2, show rTag ≠ rOut by decide, h1rg rTag (Or.inr (by decide)), hd0]
              rw [this] at hmx'; omega
  obtain ⟨k', s2, hex2, hklt, h2str, h2t, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
    hloop q 0 k s1 (by omega) h1str h1d h1N h1H
  refine ⟨k', s2, Exec.seq hex1 hex2, hklt, h2str, h2t, h2H, h2in.trans hsim1.1, by rw [h2out, hout1]; rfl, ?_, ?_, by omega⟩
  · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h2bk b' hb'
    exact ⟨a1.trans (hsim1.2.2.1.symm ▸ rfl), a2.trans (hsim1.2.2.2.1.symm ▸ rfl), a3.trans (hsim1.2.2.2.2.symm ▸ rfl)⟩
  · intro r hr
    have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
    rw [h2rg r hr, h1o r hrT]

private lemma stFwdGate_exec (N : Machine) (n t_min W_in : ℕ) (bank : Fin 2)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (k : ℕ) (g : Gate) (rem : List Bool) (s : AbsState 40 N)
    (hstr : StreamAt N n t_min bank k (encodeGate g ++ rem) s)
    (hrN : s.regs rN = n) (hrH : s.regs rHalt ≤ 1) :
    ∃ k' s', Exec N n (stFwdGate bank) s s' ∧
      k < k' ∧ StreamAt N n t_min bank k' rem s' ∧
      s'.regs rHalt ≤ (if k' = t_min then 2 else 1) ∧
      s'.inPosM = s.inPosM ∧ s'.out = s.out ++ encodeGate g ∧
      (∀ b', b' ≠ bank → s'.bankPos b' = s.bankPos b' ∧ s'.bankTape b' = s.bankTape b' ∧ s'.bankVis b' = s.bankVis b') ∧
      (∀ r : RegIdx, r.1 < 17 ∨ (23 ≤ r.1 ∧ r.1 < 36) → s'.regs r = s.regs r) ∧
      s'.maxReg ≤ max s.maxReg (max n (max W_in 4)) := by
  have hdecTag : ∀ (st : AbsState 40 N) (kk : ℕ) (rr : List Bool),
      StreamAt N n t_min bank kk rr st →
      StreamAt N n t_min bank kk rr { st with regs := Function.update st.regs rTag (st.regs rTag - 1) } := by
    intro st kk rr h; rcases h with ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, b, by simp [show rInPos ≠ rTag by decide, c], d, e, f, g⟩
  cases g with
  | input i =>
    simp only [encodeGate, List.append_assoc] at hstr
    obtain ⟨k1, s1, hex1, hk01, h1str, h1tag, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stFwdCodeNatRead_exec N n t_min W_in bank ht_none hin_le k 0 (codeNat i ++ rem) s hstr hrN hrH
    have hk1_lt : k1 < t_min := by cases i <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h1str)
    have h1H1 : s1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have h1N : s1.regs rN = n := (h1rg rN (Or.inl (by decide))).trans hrN
    obtain ⟨k2, s2, hex2, hk12, h2str, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
      stFwdCodeNat_exec N n t_min W_in bank ht_none hin_le k1 i rem s1 h1str h1N h1H1
    refine ⟨k2, s2, Exec.seq hex1 (Exec.ifZero_true h1tag hex2), by omega, h2str, h2H,
      h2in.trans h1in, by rw [h2out, h1out, List.append_assoc]; rfl, ?_, ?_, by omega⟩
    · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h2bk b' hb'; obtain ⟨b1, b2, b3⟩ := h1bk b' hb'
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    · intro r hr
      have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [h2rg r hr', h1rg r hr]
  | const b =>
    simp only [encodeGate, List.append_assoc, List.cons_append, List.nil_append] at hstr
    obtain ⟨k1, s1, hex1, hk01, h1str, h1tag, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stFwdCodeNatRead_exec N n t_min W_in bank ht_none hin_le k 1 (b :: rem) s hstr hrN hrH
    have hk1_lt : k1 < t_min := streamAt_lt_of_cons h1str
    have h1H1 : s1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have hd1 := Exec.dec (n := n) rTag s1
    set s1a : AbsState 40 N := { s1 with regs := Function.update s1.regs rTag (s1.regs rTag - 1) }
    have hs1a_t : s1a.regs rTag = 0 := by simp [s1a, h1tag]
    have hs1aN : s1a.regs rN = n := by simp [s1a, show rN ≠ rTag by decide, h1rg rN (Or.inl (by decide)), hrN]
    have hs1aH : s1a.regs rHalt ≤ 1 := by simp [s1a, show rHalt ≠ rTag by decide]; exact h1H1
    obtain ⟨k2, s2, hex2, hk12, h2str, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
      stFwdBit_exec N n t_min W_in bank ht_none hin_le k1 b rem s1a (hdecTag _ _ _ h1str) hs1aN hs1aH
    refine ⟨k2, s2, Exec.seq hex1 (Exec.ifZero_false (by omega) (Exec.seq hd1 (Exec.ifZero_true hs1a_t hex2))),
      by omega, h2str, h2H, h2in.trans h1in, by rw [h2out]; simp [s1a, h1out, encodeGate, List.append_assoc], ?_, ?_, by simp only [s1a] at h2mx; omega⟩
    · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h2bk b' hb'; obtain ⟨b1, b2, b3⟩ := h1bk b' hb'
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    · intro r hr; have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
      have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [h2rg r hr']; simp [s1a, hrT, h1rg r hr]
  | and a b =>
    simp only [encodeGate, List.append_assoc] at hstr
    obtain ⟨k1, s1, hex1, hk01, h1str, h1tag, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stFwdCodeNatRead_exec N n t_min W_in bank ht_none hin_le k 2 (codeNat a ++ (codeNat b ++ rem)) s hstr hrN hrH
    have hk1_lt : k1 < t_min := by cases a <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h1str)
    have h1H1 : s1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have hd1 := Exec.dec (n := n) rTag s1
    set s1a : AbsState 40 N := { s1 with regs := Function.update s1.regs rTag (s1.regs rTag - 1) }
    have hd2 := Exec.dec (n := n) rTag s1a
    set s1b : AbsState 40 N := { s1a with regs := Function.update s1a.regs rTag (s1a.regs rTag - 1) }
    have hs1a_t : s1a.regs rTag = 1 := by simp [s1a, h1tag]
    have hs1b_t : s1b.regs rTag = 0 := by simp [s1b, hs1a_t]
    have hs1bN : s1b.regs rN = n := by simp [s1b, s1a, show rN ≠ rTag by decide, h1rg rN (Or.inl (by decide)), hrN]
    have hs1bH : s1b.regs rHalt ≤ 1 := by simp [s1b, s1a, show rHalt ≠ rTag by decide]; exact h1H1
    obtain ⟨k2, s2, hex2, hk12, h2str, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
      stFwdCodeNat_exec N n t_min W_in bank ht_none hin_le k1 a (codeNat b ++ rem) s1b (hdecTag _ _ _ (hdecTag _ _ _ h1str)) hs1bN hs1bH
    have hk2_lt : k2 < t_min := by cases b <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h2str)
    have h2H1 : s2.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h2H; exact h2H
    have h2N : s2.regs rN = n := (h2rg rN (Or.inl (by decide))).trans hs1bN
    obtain ⟨k3, s3, hex3, hk23, h3str, h3H, h3in, h3out, h3bk, h3rg, h3mx⟩ :=
      stFwdCodeNat_exec N n t_min W_in bank ht_none hin_le k2 b rem s2 h2str h2N h2H1
    refine ⟨k3, s3, Exec.seq hex1 (Exec.ifZero_false (by omega) (Exec.seq hd1 (Exec.ifZero_false (by omega) (Exec.seq hd2 (Exec.ifZero_true hs1b_t (Exec.seq hex2 hex3)))))),
      by omega, h3str, h3H, h3in.trans (h2in.trans h1in), by rw [h3out, h2out]; simp [s1b, s1a, h1out, encodeGate, List.append_assoc], ?_, ?_, by simp only [s1b, s1a] at h2mx; omega⟩
    · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h3bk b' hb'; obtain ⟨b1, b2, b3⟩ := h2bk b' hb'; obtain ⟨c1, c2, c3⟩ := h1bk b' hb'
      exact ⟨a1.trans (b1.trans c1), a2.trans (b2.trans c2), a3.trans (b3.trans c3)⟩
    · intro r hr; have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
      have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [h3rg r hr', h2rg r hr']; simp [s1b, s1a, hrT, h1rg r hr]
  | or a b =>
    simp only [encodeGate, List.append_assoc] at hstr
    obtain ⟨k1, s1, hex1, hk01, h1str, h1tag, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stFwdCodeNatRead_exec N n t_min W_in bank ht_none hin_le k 3 (codeNat a ++ (codeNat b ++ rem)) s hstr hrN hrH
    have hk1_lt : k1 < t_min := by cases a <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h1str)
    have h1H1 : s1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have hd1 := Exec.dec (n := n) rTag s1
    set s1a : AbsState 40 N := { s1 with regs := Function.update s1.regs rTag (s1.regs rTag - 1) }
    have hd2 := Exec.dec (n := n) rTag s1a
    set s1b : AbsState 40 N := { s1a with regs := Function.update s1a.regs rTag (s1a.regs rTag - 1) }
    have hd3 := Exec.dec (n := n) rTag s1b
    set s1c : AbsState 40 N := { s1b with regs := Function.update s1b.regs rTag (s1b.regs rTag - 1) }
    have hs1a_t : s1a.regs rTag = 2 := by simp [s1a, h1tag]
    have hs1b_t : s1b.regs rTag = 1 := by simp [s1b, hs1a_t]
    have hs1c_t : s1c.regs rTag = 0 := by simp [s1c, hs1b_t]
    have hs1cN : s1c.regs rN = n := by simp [s1c, s1b, s1a, show rN ≠ rTag by decide, h1rg rN (Or.inl (by decide)), hrN]
    have hs1cH : s1c.regs rHalt ≤ 1 := by simp [s1c, s1b, s1a, show rHalt ≠ rTag by decide]; exact h1H1
    obtain ⟨k2, s2, hex2, hk12, h2str, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
      stFwdCodeNat_exec N n t_min W_in bank ht_none hin_le k1 a (codeNat b ++ rem) s1c (hdecTag _ _ _ (hdecTag _ _ _ (hdecTag _ _ _ h1str))) hs1cN hs1cH
    have hk2_lt : k2 < t_min := by cases b <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h2str)
    have h2H1 : s2.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h2H; exact h2H
    have h2N : s2.regs rN = n := (h2rg rN (Or.inl (by decide))).trans hs1cN
    obtain ⟨k3, s3, hex3, hk23, h3str, h3H, h3in, h3out, h3bk, h3rg, h3mx⟩ :=
      stFwdCodeNat_exec N n t_min W_in bank ht_none hin_le k2 b rem s2 h2str h2N h2H1
    refine ⟨k3, s3, Exec.seq hex1 (Exec.ifZero_false (by omega) (Exec.seq hd1 (Exec.ifZero_false (by omega)
      (Exec.seq hd2 (Exec.ifZero_false (by omega) (Exec.seq hd3 (Exec.ifZero_true hs1c_t (Exec.seq hex2 hex3)))))))),
      by omega, h3str, h3H, h3in.trans (h2in.trans h1in), by rw [h3out, h2out]; simp [s1c, s1b, s1a, h1out, encodeGate, List.append_assoc], ?_, ?_, by simp only [s1c, s1b, s1a] at h2mx; omega⟩
    · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h3bk b' hb'; obtain ⟨b1, b2, b3⟩ := h2bk b' hb'; obtain ⟨c1, c2, c3⟩ := h1bk b' hb'
      exact ⟨a1.trans (b1.trans c1), a2.trans (b2.trans c2), a3.trans (b3.trans c3)⟩
    · intro r hr; have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
      have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [h3rg r hr', h2rg r hr']; simp [s1c, s1b, s1a, hrT, h1rg r hr]
  | not a =>
    simp only [encodeGate, List.append_assoc] at hstr
    obtain ⟨k1, s1, hex1, hk01, h1str, h1tag, h1H, h1in, h1out, h1bk, h1rg, h1mx⟩ :=
      stFwdCodeNatRead_exec N n t_min W_in bank ht_none hin_le k 4 (codeNat a ++ rem) s hstr hrN hrH
    have hk1_lt : k1 < t_min := by cases a <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h1str)
    have h1H1 : s1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
    have hd1 := Exec.dec (n := n) rTag s1
    set s1a : AbsState 40 N := { s1 with regs := Function.update s1.regs rTag (s1.regs rTag - 1) }
    have hd2 := Exec.dec (n := n) rTag s1a
    set s1b : AbsState 40 N := { s1a with regs := Function.update s1a.regs rTag (s1a.regs rTag - 1) }
    have hd3 := Exec.dec (n := n) rTag s1b
    set s1c : AbsState 40 N := { s1b with regs := Function.update s1b.regs rTag (s1b.regs rTag - 1) }
    have hs1a_t : s1a.regs rTag = 3 := by simp [s1a, h1tag]
    have hs1b_t : s1b.regs rTag = 2 := by simp [s1b, hs1a_t]
    have hs1c_t : s1c.regs rTag = 1 := by simp [s1c, hs1b_t]
    have hs1cN : s1c.regs rN = n := by simp [s1c, s1b, s1a, show rN ≠ rTag by decide, h1rg rN (Or.inl (by decide)), hrN]
    have hs1cH : s1c.regs rHalt ≤ 1 := by simp [s1c, s1b, s1a, show rHalt ≠ rTag by decide]; exact h1H1
    obtain ⟨k2, s2, hex2, hk12, h2str, h2H, h2in, h2out, h2bk, h2rg, h2mx⟩ :=
      stFwdCodeNat_exec N n t_min W_in bank ht_none hin_le k1 a rem s1c (hdecTag _ _ _ (hdecTag _ _ _ (hdecTag _ _ _ h1str))) hs1cN hs1cH
    refine ⟨k2, s2, Exec.seq hex1 (Exec.ifZero_false (by omega) (Exec.seq hd1 (Exec.ifZero_false (by omega)
      (Exec.seq hd2 (Exec.ifZero_false (by omega) (Exec.seq hd3 (Exec.ifZero_false (by omega) hex2))))))),
      by omega, h2str, h2H, h2in.trans h1in, by rw [h2out]; simp [s1c, s1b, s1a, h1out, encodeGate, List.append_assoc], ?_, ?_, by simp only [s1c, s1b, s1a] at h2mx; omega⟩
    · intro b' hb'; obtain ⟨a1, a2, a3⟩ := h2bk b' hb'; obtain ⟨b1, b2, b3⟩ := h1bk b' hb'
      exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
    · intro r hr; have hrT : r ≠ rTag := fun h => by subst h; rcases hr with h | h <;> simp [rTag] at h
      have hr' : r.1 < 17 ∨ (22 ≤ r.1 ∧ r.1 < 36) := by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)
      rw [h2rg r hr']; simp [s1c, s1b, s1a, hrT, h1rg r hr]

private lemma pass1Prog_exec (N : Machine) (D : Circuit) (n t_min W_in : ℕ)
    (ht_out : (run N (List.replicate n true) t_min).output = encodeCircuit D)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (hvis_mono : ∀ k ≤ t_min, (run N (List.replicate n true) k).visited ⊆ (run N (List.replicate n true) t_min).visited) :
    ∃ s1, Exec N n pass1Prog (absInit 40 N) s1 ∧
      s1.regs rN = n ∧ s1.regs rG0 = D.gates.length ∧ s1.regs rO0 = D.outs.length ∧
      s1.regs rInPos = 0 ∧ s1.regs rHalt = 0 ∧ s1.qN = N.startState ∧ s1.out = [] ∧
      s1.bankVis 0 ⊆ (run N (List.replicate n true) t_min).visited ∧
      s1.bankPos 1 = (run N (List.replicate n true) 0).workPos ∧
      s1.bankTape 1 = (run N (List.replicate n true) 0).workTape ∧
      s1.bankVis 1 = (run N (List.replicate n true) 0).visited ∧
      s1.maxReg ≤ max n (max W_in (max D.gates.length (max D.outs.length 4))) := by
  have hreadN := Exec.readUnaryN (n := n) rN (absInit 40 N) rfl
  set u0 : AbsState 40 N :=
    { absInit 40 N with
      regs := Function.update (absInit 40 N).regs rN ((absInit 40 N).regs rN + n)
      inPosM := n
      maxReg := max (absInit 40 N).maxReg ((absInit 40 N).regs rN + n) }
  have hu0str : StreamAt N n t_min 0 0
      (codeNat D.gates.length ++ ((D.gates.flatMap encodeGate) ++ (codeNat D.outs.length ++ D.outs.flatMap codeNat))) u0 := by
    refine ⟨Nat.zero_le _, rfl, by simp [u0, absInit, show rInPos ≠ rN by decide, run, initialConfig], rfl, rfl, rfl, ?_⟩
    simp [run, initialConfig, ht_out, encodeCircuit, List.append_assoc]
  have hu0N : u0.regs rN = n := by simp [u0, absInit]
  have hu0H : u0.regs rHalt ≤ 1 := by simp [u0, absInit, show rHalt ≠ rN by decide]
  obtain ⟨k1, u1, hu1, _, h1str, h1g0, h1H, _, h1out, h1bk, h1rg, h1mx⟩ :=
    stReadCodeNat_exec N n t_min W_in 0 ht_none hin_le rG0 (Or.inl (by decide)) (by decide) 0 D.gates.length _ u0 hu0str hu0N hu0H
  have hk1_lt : k1 < t_min := by
    cases hgs : D.gates with
    | nil =>
      rw [hgs] at h1str; simp only [List.flatMap_nil, List.nil_append] at h1str
      rcases Nat.eq_zero_or_pos D.outs.length with h0 | hpos
      · rw [h0] at h1str; exact streamAt_lt_of_cons (by simpa [codeNat] using h1str)
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D.outs.length ≠ 0)
        rw [hm] at h1str; exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h1str)
    | cons g gs =>
      rw [hgs] at h1str; simp only [List.flatMap_cons, List.append_assoc] at h1str
      cases g <;> exact streamAt_lt_of_cons (by simpa [encodeGate, codeNat, List.replicate_succ, List.append_assoc] using h1str)
  have h1H1 : u1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H; exact h1H
  have h1N : u1.regs rN = n := (h1rg rN (by decide) (Or.inl (by decide))).trans hu0N
  obtain ⟨u2, hu2, hs2, ho2, h2rem, _, _, h2o, h2mx⟩ := stCopy_exec N n rRem1 rG0 rT0 (by decide) (by decide) (by decide) u1
  have h2str : StreamAt N n t_min 0 k1 ((D.gates.flatMap encodeGate) ++ (codeNat D.outs.length ++ D.outs.flatMap codeNat)) u2 := by
    rcases h1str with ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, hs2.2.1.trans b, (h2o rInPos (by decide) (by decide)).trans c,
      hs2.2.2.1.symm ▸ d, hs2.2.2.2.1.symm ▸ e, hs2.2.2.2.2.symm ▸ f, g⟩
  have h2N : u2.regs rN = n := (h2o rN (by decide) (by decide)).trans h1N
  have h2g0 : u2.regs rG0 = D.gates.length := (h2o rG0 (by decide) (by decide)).trans h1g0
  have h2H : u2.regs rHalt ≤ 1 := by rw [h2o rHalt (by decide) (by decide)]; exact h1H1
  have hskipAll : ∀ (gs : List Gate) (kk : ℕ) (rem : List Bool) (st : AbsState 40 N),
      StreamAt N n t_min 0 kk (gs.flatMap encodeGate ++ rem) st →
      (rem ≠ []) → st.regs rRem1 = gs.length → st.regs rN = n → st.regs rHalt ≤ 1 →
      ∃ kk' st', Exec N n (.whilePos rRem1 (stSeqs [stSkipGate 0, .dec rRem1])) st st' ∧
        StreamAt N n t_min 0 kk' rem st' ∧
        st'.regs rHalt ≤ 1 ∧ st'.out = st.out ∧
        (∀ b', b' ≠ 0 → st'.bankPos b' = st.bankPos b' ∧ st'.bankTape b' = st.bankTape b' ∧ st'.bankVis b' = st.bankVis b') ∧
        RegsEqBelow 17 st st' ∧
        st'.maxReg ≤ max st.maxReg (max n (max W_in 4)) := by
    intro gs
    induction gs with
    | nil =>
      intro kk rem st hst _ hrem _ hH
      exact ⟨kk, st, Exec.whilePos_zero hrem, by simpa using hst, hH, rfl,
        fun _ _ => ⟨rfl, rfl, rfl⟩, RegsEqBelow.refl 17 st, le_max_left _ _⟩
    | cons g gs ih =>
      intro kk rem st hst hrem_ne hrem hN hH
      simp only [List.flatMap_cons, List.append_assoc] at hst
      obtain ⟨k', v1, hv1, _, h1s, h1H', _, h1o', h1b, h1r, h1m⟩ :=
        stSkipGate_exec N n t_min W_in 0 ht_none hin_le kk g (gs.flatMap encodeGate ++ rem) st hst hN hH
      have hk'_lt : k' < t_min := by
        cases hrem_eq : gs.flatMap encodeGate ++ rem with
        | nil =>
          have : rem = [] := (List.append_eq_nil_iff.mp hrem_eq).2
          exact False.elim (hrem_ne this)
        | cons bb rr => rw [hrem_eq] at h1s; exact streamAt_lt_of_cons h1s
      have h1H1' : v1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H'; exact h1H'
      have hdec := Exec.dec (n := n) rRem1 v1
      set v2 : AbsState 40 N := { v1 with regs := Function.update v1.regs rRem1 (v1.regs rRem1 - 1) }
      have hv2s : StreamAt N n t_min 0 k' (gs.flatMap encodeGate ++ rem) v2 := by
        rcases h1s with ⟨a, b, c, d, e, f, g⟩
        exact ⟨a, b, by simp [v2, show rInPos ≠ rRem1 by decide, c], d, e, f, g⟩
      have hv2rem : v2.regs rRem1 = gs.length := by
        simp [v2, h1r rRem1 (Or.inr (by decide)), hrem]
      have hv2N : v2.regs rN = n := by simp [v2, show rN ≠ rRem1 by decide, h1r rN (Or.inl (by decide)), hN]
      have hv2H : v2.regs rHalt ≤ 1 := by simp [v2, show rHalt ≠ rRem1 by decide]; exact h1H1'
      obtain ⟨kk', st', hrest, hs', hH', ho', hbk', heq', hm'⟩ := ih k' rem v2 hv2s hrem_ne hv2rem hv2N hv2H
      refine ⟨kk', st', Exec.whilePos_pos (by simp [hrem]) (Exec.seq hv1 hdec) hrest,
        hs', hH', ho'.trans h1o', ?_, ?_, by simp only [v2] at hm'; omega⟩
      · intro b' hb'; obtain ⟨a1, a2, a3⟩ := hbk' b' hb'; obtain ⟨b1, b2, b3⟩ := h1b b' hb'
        exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
      · intro r hr
        have hrR : r ≠ rRem1 := fun h => by subst h; simp [rRem1] at hr
        rw [heq' r hr]; simp [v2, hrR, h1r r (Or.inl hr)]
  have hrem_ne : codeNat D.outs.length ++ D.outs.flatMap codeNat ≠ [] := by
    cases D.outs.length <;> simp [codeNat, List.replicate_succ]
  obtain ⟨k3, u3, hu3, h3str, h3H, h3out, h3bk, h3eq17, h3mx⟩ :=
    hskipAll D.gates k1 (codeNat D.outs.length ++ D.outs.flatMap codeNat) u2 h2str hrem_ne (by rw [h2rem, h1g0]) h2N h2H
  have h3N : u3.regs rN = n := (h3eq17 rN (by decide)).trans h2N
  have h3g0 : u3.regs rG0 = D.gates.length := (h3eq17 rG0 (by decide)).trans h2g0
  obtain ⟨k4, u4, hu4, _, h4str, h4o0, _, _, h4out, h4bk, h4rg, h4mx⟩ :=
    stReadCodeNat_exec N n t_min W_in 0 ht_none hin_le rO0 (Or.inl (by decide)) (by decide) k3 D.outs.length _ u3 h3str h3N h3H
  obtain ⟨u5, hu5, hs5, ho5, h5in, h5o, h5mx⟩ := stClear_exec N n rInPos u4
  obtain ⟨u6, hu6, hs6, ho6, h6H, h6o, h6mx⟩ := stClear_exec N n rHalt u5
  have hresQ := Exec.resetQ (n := n) u6
  set u7 : AbsState 40 N := { u6 with qN := N.startState }
  refine ⟨u7, Exec.seq hreadN (Exec.seq hu1 (Exec.seq hu2 (Exec.seq hu3 (Exec.seq hu4 (Exec.seq hu5 (Exec.seq hu6 hresQ)))))),
    ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u7, h6o rN (by decide), h5o rN (by decide), h4rg rN (by decide) (Or.inl (by decide)), h3N]
  · simp [u7, h6o rG0 (by decide), h5o rG0 (by decide), h4rg rG0 (by decide) (Or.inl (by decide)), h3g0]
  · simp [u7, h6o rO0 (by decide), h5o rO0 (by decide), h4o0]
  · simp [u7, h6o rInPos (by decide), h5in]
  · simp [u7, h6H]
  · simp [u7, ho6, ho5, h4out, h3out, ho2, h1out, u0, absInit]
  · have : u7.bankVis 0 = u4.bankVis 0 := by simp [u7, hs6.2.2.2.2, hs5.2.2.2.2]
    rw [this, h4str.2.2.2.2.2.1]; exact hvis_mono k4 h4str.1
  · have h1b1 := h1bk 1 (by decide)
    have h3b1 := h3bk 1 (by decide)
    have h4b1 := h4bk 1 (by decide)
    simp only [u7, hs6.2.2.1, hs5.2.2.1, h4b1.1, h3b1.1, hs2.2.2.1, h1b1.1, u0, absInit, run, initialConfig]
  · have h1b1 := h1bk 1 (by decide)
    have h3b1 := h3bk 1 (by decide)
    have h4b1 := h4bk 1 (by decide)
    simp only [u7, hs6.2.2.2.1, hs5.2.2.2.1, h4b1.2.1, h3b1.2.1, hs2.2.2.2.1, h1b1.2.1, u0, absInit, run, initialConfig]
  · have h1b1 := h1bk 1 (by decide)
    have h3b1 := h3bk 1 (by decide)
    have h4b1 := h4bk 1 (by decide)
    simp only [u7, hs6.2.2.2.2, hs5.2.2.2.2, h4b1.2.2, h3b1.2.2, hs2.2.2.2.2, h1b1.2.2, u0, absInit, run, initialConfig]
  · set B0 := max n (max W_in (max D.gates.length (max D.outs.length 4)))
    have hu0m : u0.maxReg ≤ max 0 B0 := by simp [u0, absInit, B0]
    have hm1' : u1.maxReg ≤ max 0 B0 := max_le_of_le h1mx hu0m (by unfold B0; omega)
    have hm2' : u2.maxReg ≤ max 0 B0 := max_le_of_le h2mx hm1' (by rw [h1g0]; unfold B0; omega)
    have hm3' : u3.maxReg ≤ max 0 B0 := max_le_of_le h3mx hm2' (by unfold B0; omega)
    have hm4' : u4.maxReg ≤ max 0 B0 := max_le_of_le h4mx hm3' (by unfold B0; omega)
    have hm5' : u5.maxReg ≤ max 0 B0 := le_trans h5mx hm4'
    have hm6' : u6.maxReg ≤ max 0 B0 := le_trans h6mx hm5'
    have hm7' : u7.maxReg ≤ B0 := by change u6.maxReg ≤ B0; omega
    exact hm7'

private lemma computeLayout_part1_exec (N : Machine) (g0 o0 n : ℕ) (s : AbsState 40 N)
    (hN : s.regs rN = n) (hG0 : s.regs rG0 = g0) (hO0 : s.regs rO0 = o0)
    (hIn : s.regs rInPos = 0) (hH : s.regs rHalt = 0) :
    ∃ u15, Exec N n computeLayoutPart1 s u15 ∧ SameSim s u15 ∧ u15.out = s.out ∧
      u15.regs rN = n ∧ u15.regs rG0 = g0 ∧ u15.regs rO0 = o0 ∧
      u15.regs rN2 = N2 n ∧ u15.regs rN2Sq = N2 n * N2 n ∧ u15.regs rNSq = n * n ∧
      u15.regs rBS = bs n ∧ u15.regs rK = numBlocks o0 n ∧ u15.regs rK2 = K2 o0 n ∧
      u15.regs rRowStr = rowStride n ∧ u15.regs rBlkStr = blockStride n ∧
      u15.regs rInPos = 0 ∧ u15.regs rHalt = 0 ∧
      u15.maxReg ≤ max s.maxReg (MPoly g0 o0 n) := by
  have hN2pos : 1 ≤ N2 n := pow2Ceil_pos' n
  have hK2pos : 1 ≤ K2 o0 n := pow2Ceil_pos' (numBlocks o0 n)
  have hN2sq_pos : 1 ≤ N2 n * N2 n := Nat.mul_pos hN2pos hN2pos
  have hN2_le : N2 n ≤ 2 * n + 1 := pow2Ceil_le' n
  have hK_le : numBlocks o0 n ≤ o0 := Nat.div_le_self o0 (bs n)
  have hK2_le : K2 o0 n ≤ 2 * numBlocks o0 n + 1 := pow2Ceil_le' _
  have hrowStr_eq : rowStride n = 2 * N2 n + 2 * (N2 n * N2 n) := by
    unfold rowStride rowHas1Len rowHas2Len; omega
  have hrowStr_le : rowStride n ≤ MPoly g0 o0 n := by
    by_cases hn0 : n = 0
    · subst hn0; have hN20 : N2 0 = 1 := by decide
      unfold rowStride rowHas1Len rowHas2Len MPoly; rw [hN20]; omega
    · have h1 : rowStride n ≤ n * rowStride n := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : n * rowStride n ≤ blockStride n := by unfold blockStride; omega
      unfold MPoly; omega
  -- Chain the 35 elementary instructions cleanly
  obtain ⟨u1, e1, hs1, ho1, hr1, hq1, hm1⟩ :=
    stPow2Ceil_exec N n rN2 rN rT0 rT1 rT2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s
  obtain ⟨u2, e2, hs2, ho2, hr2, hq2, hm2⟩ :=
    stMul_exec N n rN2Sq rN2 rN2 rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u1
  obtain ⟨u3, e3, hs3, ho3, hr3, hq3, hm3⟩ :=
    stMul_exec N n rNSq rN rN rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u2
  obtain ⟨u4, e4, hs4, ho4, hr4, _, _, hq4, hm4⟩ :=
    stCopy_exec N n rBS rNSq rT0 (by decide) (by decide) (by decide) u3
  have e5 := Exec.inc (n := n) rBS u4
  set u5 : AbsState 40 N := { u4 with regs := Function.update u4.regs rBS (u4.regs rBS + 1), maxReg := max u4.maxReg (u4.regs rBS + 1) }
  have hu1N : u1.regs rN = n := by rw [hq1 rN (by decide) (by decide) (by decide) (by decide), hN]
  have hu2N : u2.regs rN = n := by rw [hq2 rN (by decide) (by decide) (by decide), hu1N]
  have hu3N : u3.regs rN = n := by rw [hq3 rN (by decide) (by decide) (by decide), hu2N]
  have hu3NSq : u3.regs rNSq = n * n := by rw [hr3, hu2N]
  have hu5BS : u5.regs rBS = bs n := by simp [u5, hr4, hu3NSq, bs, Nat.add_comm]
  have hu5O0 : u5.regs rO0 = o0 := by
    simp [u5, show rO0 ≠ rBS by decide, hq4 rO0 (by decide) (by decide), hq3 rO0 (by decide) (by decide) (by decide),
      hq2 rO0 (by decide) (by decide) (by decide), hq1 rO0 (by decide) (by decide) (by decide) (by decide), hO0]
  obtain ⟨u6, e6, hs6, ho6, hr6, hq6, hm6⟩ :=
    stDiv_exec N n rK rO0 rBS rT0 rT1 rT2 rT3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u5 (by rw [hu5BS]; unfold bs; omega)
  obtain ⟨u7, e7, hs7, ho7, hr7, hq7, hm7⟩ :=
    stPow2Ceil_exec N n rK2 rK rT0 rT1 rT2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u6
  have hu6K : u6.regs rK = numBlocks o0 n := by rw [hr6, hu5O0, hu5BS]; rfl
  have hu7K2 : u7.regs rK2 = K2 o0 n := by rw [hr7, hu6K]; rfl
  have hu7N2 : u7.regs rN2 = N2 n := by
    rw [hq7 rN2 (by decide) (by decide) (by decide) (by decide), hq6 rN2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [u5, show rN2 ≠ rBS by decide, hq4 rN2 (by decide) (by decide), hq3 rN2 (by decide) (by decide) (by decide),
      hq2 rN2 (by decide) (by decide) (by decide), hr1, hN, N2]
  have hu7N2Sq : u7.regs rN2Sq = N2 n * N2 n := by
    rw [hq7 rN2Sq (by decide) (by decide) (by decide) (by decide), hq6 rN2Sq (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [u5, show rN2Sq ≠ rBS by decide, hq4 rN2Sq (by decide) (by decide), hq3 rN2Sq (by decide) (by decide) (by decide),
      hr2, hr1, hN, N2]
  obtain ⟨u8, e8, hs8, ho8, hr8, _, _, hq8, hm8⟩ := stCopy_exec N n rRowStr rN2 rT0 (by decide) (by decide) (by decide) u7
  obtain ⟨u9, e9, hs9, ho9, hr9, _, _, hq9, hm9⟩ := stAddTo_exec N n rRowStr rN2 rT0 (by decide) (by decide) (by decide) u8
  obtain ⟨u10, e10, hs10, ho10, hr10, _, _, hq10, hm10⟩ := stAddTo_exec N n rRowStr rN2Sq rT0 (by decide) (by decide) (by decide) u9
  obtain ⟨u11, e11, hs11, ho11, hr11, _, _, hq11, hm11⟩ := stAddTo_exec N n rRowStr rN2Sq rT0 (by decide) (by decide) (by decide) u10
  have hu11Row : u11.regs rRowStr = rowStride n := by
    have h8N2 : u8.regs rN2 = N2 n := by rw [hq8 rN2 (by decide) (by decide), hu7N2]
    have h9N2Sq : u9.regs rN2Sq = N2 n * N2 n := by rw [hq9 rN2Sq (by decide) (by decide), hq8 rN2Sq (by decide) (by decide), hu7N2Sq]
    have h10N2Sq : u10.regs rN2Sq = N2 n * N2 n := by rw [hq10 rN2Sq (by decide) (by decide), h9N2Sq]
    rw [hr11, hr10, hr9, hr8, hu7N2, h8N2, h9N2Sq, h10N2Sq, hrowStr_eq]; omega
  -- Helper: track all values at u11 that are untouched from u7..u11
  have hu11_eq : ∀ q : RegIdx, q ≠ rRowStr → q ≠ rT0 → u11.regs q = u7.regs q := fun q h1 h2 => by
    rw [hq11 q h1 h2, hq10 q h1 h2, hq9 q h1 h2, hq8 q h1 h2]
  have hu7_base : ∀ q : RegIdx, q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 2 ∨ q.1 = 17 ∨ q.1 = 20 → u7.regs q = s.regs q := by
    intro q hq
    have hd : q ≠ rK2 ∧ q ≠ rK ∧ q ≠ rBS ∧ q ≠ rNSq ∧ q ≠ rN2Sq ∧ q ≠ rN2 ∧
        q ≠ rT0 ∧ q ≠ rT1 ∧ q ≠ rT2 ∧ q ≠ rT3 := by
      rcases hq with h | h | h | h | h <;>
        (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro heq; subst heq; simp [rK2, rK, rBS, rNSq, rN2Sq, rN2, rT0, rT1, rT2, rT3] at h))
    rw [hq7 q hd.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1,
      hq6 q hd.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2]
    simp only [u5, Function.update_of_ne hd.2.2.1]
    rw [hq4 q hd.2.2.1 hd.2.2.2.2.2.2.1,
      hq3 q hd.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1,
      hq2 q hd.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1,
      hq1 q hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.1]
  have hu11N : u11.regs rN = n := by rw [hu11_eq rN (by decide) (by decide), hu7_base rN (Or.inl rfl), hN]
  have hu11N2 : u11.regs rN2 = N2 n := by rw [hu11_eq rN2 (by decide) (by decide), hu7N2]
  obtain ⟨u12, e12, hs12, ho12, hr12, hq12, hm12⟩ :=
    stMul_exec N n rBlkStr rN rRowStr rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u11
  obtain ⟨u13, e13, hs13, ho13, hr13, _, _, hq13, hm13⟩ := stAddTo_exec N n rBlkStr rN2 rT0 (by decide) (by decide) (by decide) u12
  obtain ⟨u14, e14, hs14, ho14, hr14, _, _, hq14, hm14⟩ := stAddTo_exec N n rBlkStr rN2 rT0 (by decide) (by decide) (by decide) u13
  have e15 := Exec.dec (n := n) rBlkStr u14
  set u15 : AbsState 40 N := { u14 with regs := Function.update u14.regs rBlkStr (u14.regs rBlkStr - 1) }
  have hu15_eq : ∀ q : RegIdx, q ≠ rBlkStr → q ≠ rT0 → q ≠ rT1 → u15.regs q = u11.regs q := fun q h1 h2 h3 => by
    simp only [u15, Function.update_of_ne h1]; rw [hq14 q h1 h2, hq13 q h1 h2, hq12 q h1 h2 h3]
  have hu15Blk : u15.regs rBlkStr = blockStride n := by
    have h12N2 : u12.regs rN2 = N2 n := by rw [hq12 rN2 (by decide) (by decide) (by decide), hu11N2]
    have h13N2 : u13.regs rN2 = N2 n := by rw [hq13 rN2 (by decide) (by decide), h12N2]
    simp only [u15, Function.update_self, hr14, hr13, hr12, hu11N, hu11Row, h12N2, h13N2, blockStride]
    omega
  refine ⟨u15,
    Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5 (Exec.seq e6 (Exec.seq e7 (Exec.seq e8
      (Exec.seq e9 (Exec.seq e10 (Exec.seq e11 (Exec.seq e12 (Exec.seq e13 (Exec.seq e14 e15))))))))))))),
    ((((hs1.trans hs2).trans (hs3.trans hs4)).trans (hs6.trans hs7)).trans ((hs8.trans hs9).trans (hs10.trans hs11))).trans
      ((hs12.trans hs13).trans hs14),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu15Blk, ?_, ?_, ?_⟩
  · simp only [u15]; rw [ho14, ho13, ho12, ho11, ho10, ho9, ho8, ho7, ho6]; simp only [u5]; rw [ho4, ho3, ho2, ho1]
  · rw [hu15_eq rN (by decide) (by decide) (by decide), hu11N]
  · rw [hu15_eq rG0 (by decide) (by decide) (by decide), hu11_eq rG0 (by decide) (by decide), hu7_base rG0 (Or.inr (Or.inl rfl)), hG0]
  · rw [hu15_eq rO0 (by decide) (by decide) (by decide), hu11_eq rO0 (by decide) (by decide), hu7_base rO0 (Or.inr (Or.inr (Or.inl rfl))), hO0]
  · rw [hu15_eq rN2 (by decide) (by decide) (by decide), hu11N2]
  · rw [hu15_eq rN2Sq (by decide) (by decide) (by decide), hu11_eq rN2Sq (by decide) (by decide), hu7N2Sq]
  · rw [hu15_eq rNSq (by decide) (by decide) (by decide), hu11_eq rNSq (by decide) (by decide),
      hq7 rNSq (by decide) (by decide) (by decide) (by decide), hq6 rNSq (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [u5, show rNSq ≠ rBS by decide, hq4 rNSq (by decide) (by decide), hu3NSq]
  · rw [hu15_eq rBS (by decide) (by decide) (by decide), hu11_eq rBS (by decide) (by decide),
      hq7 rBS (by decide) (by decide) (by decide) (by decide), hq6 rBS (by decide) (by decide) (by decide) (by decide) (by decide), hu5BS]
  · rw [hu15_eq rK (by decide) (by decide) (by decide), hu11_eq rK (by decide) (by decide),
      hq7 rK (by decide) (by decide) (by decide) (by decide), hu6K]
  · rw [hu15_eq rK2 (by decide) (by decide) (by decide), hu11_eq rK2 (by decide) (by decide), hu7K2]
  · rw [hu15_eq rRowStr (by decide) (by decide) (by decide), hu11Row]
  · rw [hu15_eq rInPos (by decide) (by decide) (by decide), hu11_eq rInPos (by decide) (by decide),
      hu7_base rInPos (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hIn]
  · rw [hu15_eq rHalt (by decide) (by decide) (by decide), hu11_eq rHalt (by decide) (by decide),
      hu7_base rHalt (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hH]
  · clear e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
      hs1 hs2 hs3 hs4 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14
      ho1 ho2 ho3 ho4 ho6 ho7 ho8 ho9 ho10 ho11 ho12 ho13 ho14
    set MP := MPoly g0 o0 n
    have hMP_bs : bs n ≤ MP := by unfold bs MP MPoly; omega
    have hMP_blk : blockStride n + 1 ≤ MP := by unfold MP MPoly; omega
    have hMP_N2sq : 2 * (N2 n * N2 n) ≤ MP := by unfold MP MPoly; omega
    have hMP_nn : 2 * (n * n) ≤ MP := by unfold MP MPoly; omega
    have hMP_o20 : 2 * o0 + 20 ≤ MP := by unfold MP MPoly; omega
    have hMP_n : 2 * n + 20 ≤ MP := by unfold MP MPoly; omega
    have h1m : u1.maxReg ≤ max s.maxReg MP := max_le_of_le hm1 (le_max_left _ _) (by rw [hN]; omega)
    have h2m : u2.maxReg ≤ max s.maxReg MP := by
      have : N2 n ≤ N2 n * N2 n := Nat.le_mul_of_pos_right _ hN2pos
      exact max_le_of_le hm2 h1m (by rw [hr1, hN]; unfold N2 at hMP_N2sq this; omega)
    have h3m : u3.maxReg ≤ max s.maxReg MP := max_le_of_le hm3 h2m (by rw [hu2N]; omega)
    have h4m : u4.maxReg ≤ max s.maxReg MP := max_le_of_le hm4 h3m (by rw [hu3NSq]; omega)
    have h5m : u5.maxReg ≤ max s.maxReg MP := by
      have : u5.maxReg = max u4.maxReg (n * n + 1) := by simp [u5, hr4, hu3NSq]
      exact max_le_of_le this.le h4m (by unfold bs at hMP_bs; omega)
    have h6m : u6.maxReg ≤ max s.maxReg MP := max_le_of_le hm6 h5m (by rw [hu5O0, hu5BS]; omega)
    have h7m : u7.maxReg ≤ max s.maxReg MP :=
      max_le_of_le hm7 h6m (by rw [hu6K]; exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hK_le) 1).trans ((Nat.add_le_add_left (by decide : 1 ≤ 20) (2 * o0)).trans hMP_o20))
    have h11m : u11.maxReg ≤ max s.maxReg MP := by
      have h8N2 : u8.regs rN2 = N2 n := by rw [hq8 rN2 (by decide) (by decide), hu7N2]
      have h9N2Sq : u9.regs rN2Sq = N2 n * N2 n := by rw [hq9 rN2Sq (by decide) (by decide), hq8 rN2Sq (by decide) (by decide), hu7N2Sq]
      have h10N2Sq : u10.regs rN2Sq = N2 n * N2 n := by rw [hq10 rN2Sq (by decide) (by decide), h9N2Sq]
      have hleN2 : N2 n ≤ N2 n * N2 n := Nat.le_mul_of_pos_right _ hN2pos
      have h8m : u8.maxReg ≤ max s.maxReg MP := max_le_of_le hm8 h7m (by rw [hu7N2]; omega)
      have h9m : u9.maxReg ≤ max s.maxReg MP := max_le_of_le hm9 h8m (by rw [hr8, hu7N2, h8N2]; omega)
      have h10m : u10.maxReg ≤ max s.maxReg MP := max_le_of_le hm10 h9m (by rw [hr9, hr8, hu7N2, h8N2, h9N2Sq]; omega)
      exact max_le_of_le hm11 h10m (by rw [hr10, hr9, hr8, hu7N2, h8N2, h9N2Sq, h10N2Sq]; omega)
    have h12N2 : u12.regs rN2 = N2 n := by rw [hq12 rN2 (by decide) (by decide) (by decide), hu11N2]
    have h13N2 : u13.regs rN2 = N2 n := by rw [hq13 rN2 (by decide) (by decide), h12N2]
    have h1 : n * rowStride n + 2 * N2 n ≤ blockStride n + 1 := by unfold blockStride; omega
    have h12m : u12.maxReg ≤ max s.maxReg MP := max_le_of_le hm12 h11m (by rw [hu11N, hu11Row]; omega)
    have h13m : u13.maxReg ≤ max s.maxReg MP := max_le_of_le hm13 h12m (by rw [hr12, hu11N, hu11Row, h12N2]; omega)
    have h14m : u14.maxReg ≤ max s.maxReg MP := max_le_of_le hm14 h13m (by rw [hr13, hr12, hu11N, hu11Row, h12N2, h13N2]; omega)
    exact h14m

private lemma computeLayout_part2_exec (N : Machine) (g0 o0 n : ℕ) (u15 : AbsState 40 N)
    (hu15N : u15.regs rN = n) (hu15G0 : u15.regs rG0 = g0) (hu15O0 : u15.regs rO0 = o0)
    (hu15N2 : u15.regs rN2 = N2 n) (hu15N2Sq : u15.regs rN2Sq = N2 n * N2 n) (hu15NSq : u15.regs rNSq = n * n)
    (hu15BS : u15.regs rBS = bs n) (hu15K : u15.regs rK = numBlocks o0 n) (hu15K2 : u15.regs rK2 = K2 o0 n)
    (hu15Row : u15.regs rRowStr = rowStride n) (hu15Blk : u15.regs rBlkStr = blockStride n)
    (hu15In : u15.regs rInPos = 0) (hu15H : u15.regs rHalt = 0) :
    ∃ u37, Exec N n computeLayoutPart2 u15 u37 ∧ SameSim u15 u37 ∧ u37.out = u15.out ∧
      LayoutOk g0 o0 n u37 ∧ u37.regs rInPos = 0 ∧ u37.regs rHalt = 0 ∧
      u37.maxReg ≤ max u15.maxReg (MPoly g0 o0 n) := by
  have hK2pos : 1 ≤ K2 o0 n := pow2Ceil_pos' (numBlocks o0 n)
  have hK_le : numBlocks o0 n ≤ o0 := Nat.div_le_self o0 (bs n)
  -- rBlocksB = rG0 + 2 + rO0
  obtain ⟨u16, e16, hs16, ho16, hr16, _, _, hq16, hm16⟩ := stCopy_exec N n rBlocksB rG0 rT0 (by decide) (by decide) (by decide) u15
  have e17 := Exec.inc (n := n) rBlocksB u16
  set u17 : AbsState 40 N := { u16 with regs := Function.update u16.regs rBlocksB (u16.regs rBlocksB + 1), maxReg := max u16.maxReg (u16.regs rBlocksB + 1) }
  have e18 := Exec.inc (n := n) rBlocksB u17
  set u18 : AbsState 40 N := { u17 with regs := Function.update u17.regs rBlocksB (u17.regs rBlocksB + 1), maxReg := max u17.maxReg (u17.regs rBlocksB + 1) }
  obtain ⟨u19, e19, hs19, ho19, hr19, _, _, hq19, hm19⟩ := stAddTo_exec N n rBlocksB rO0 rT0 (by decide) (by decide) (by decide) u18
  have hu19_eq : ∀ q : RegIdx, q ≠ rBlocksB → q ≠ rT0 → u19.regs q = u15.regs q := fun q h1 h2 => by
    rw [hq19 q h1 h2]; simp only [u18, u17, Function.update_of_ne h1]; exact hq16 q h1 h2
  have hu19BlocksB : u19.regs rBlocksB = blocksBase g0 o0 := by
    have h18O0 : u18.regs rO0 = o0 := by simp [u18, u17, show rO0 ≠ rBlocksB by decide, hq16 rO0 (by decide) (by decide), hu15O0]
    rw [hr19, h18O0]; simp [u18, u17, hr16, hu15G0, blocksBase]
  -- rNotValB = rBlocksB + rK * rBlkStr
  have hu19K : u19.regs rK = numBlocks o0 n := by rw [hu19_eq rK (by decide) (by decide), hu15K]
  have hu19Blk : u19.regs rBlkStr = blockStride n := by rw [hu19_eq rBlkStr (by decide) (by decide), hu15Blk]
  obtain ⟨u20, e20, hs20, ho20, hr20, hq20, hm20⟩ :=
    stMul_exec N n rT2 rK rBlkStr rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u19
  obtain ⟨u21, e21, hs21, ho21, hr21, _, _, hq21, hm21⟩ := stCopy_exec N n rNotValB rBlocksB rT0 (by decide) (by decide) (by decide) u20
  obtain ⟨u22, e22, hs22, ho22, hr22, _, _, hq22, hm22⟩ := stAddTo_exec N n rNotValB rT2 rT0 (by decide) (by decide) (by decide) u21
  have hu22_eq : ∀ q : RegIdx, q ≠ rNotValB → q ≠ rT0 → q ≠ rT1 → q ≠ rT2 → u22.regs q = u19.regs q := fun q h1 h2 h3 h4 => by
    rw [hq22 q h1 h2, hq21 q h1 h2, hq20 q h4 h2 h3]
  have hu22NotVal : u22.regs rNotValB = notValidBase g0 o0 n := by
    have h20B : u20.regs rBlocksB = blocksBase g0 o0 := by rw [hq20 rBlocksB (by decide) (by decide) (by decide), hu19BlocksB]
    have h21T2 : u21.regs rT2 = numBlocks o0 n * blockStride n := by rw [hq21 rT2 (by decide) (by decide), hr20, hu19K, hu19Blk]
    rw [hr22, hr21, h20B, h21T2]; rfl
  -- rAnyB = rNotValB + rK
  have hu22K : u22.regs rK = numBlocks o0 n := by rw [hu22_eq rK (by decide) (by decide) (by decide) (by decide), hu19K]
  obtain ⟨u23, e23, hs23, ho23, hr23, _, _, hq23, hm23⟩ := stCopy_exec N n rAnyB rNotValB rT0 (by decide) (by decide) (by decide) u22
  obtain ⟨u24, e24, hs24, ho24, hr24, _, _, hq24, hm24⟩ := stAddTo_exec N n rAnyB rK rT0 (by decide) (by decide) (by decide) u23
  have hu24_eq : ∀ q : RegIdx, q ≠ rAnyB → q ≠ rT0 → u24.regs q = u22.regs q := fun q h1 h2 => by
    rw [hq24 q h1 h2, hq23 q h1 h2]
  have hu24Any : u24.regs rAnyB = anyBase g0 o0 n := by
    have h23K : u23.regs rK = numBlocks o0 n := by rw [hq23 rK (by decide) (by decide), hu22K]
    rw [hr24, hr23, hu22NotVal, h23K]; rfl
  -- rFstB = rAnyB + (2 * rK2 - 1)
  have hu24K2 : u24.regs rK2 = K2 o0 n := by
    rw [hu24_eq rK2 (by decide) (by decide), hu22_eq rK2 (by decide) (by decide) (by decide) (by decide),
      hu19_eq rK2 (by decide) (by decide), hu15K2]
  obtain ⟨u25, e25, hs25, ho25, hr25, _, _, hq25, hm25⟩ := stCopy_exec N n rFstB rAnyB rT0 (by decide) (by decide) (by decide) u24
  obtain ⟨u26, e26, hs26, ho26, hr26, _, _, hq26, hm26⟩ := stAddTo_exec N n rFstB rK2 rT0 (by decide) (by decide) (by decide) u25
  obtain ⟨u27, e27, hs27, ho27, hr27, _, _, hq27, hm27⟩ := stAddTo_exec N n rFstB rK2 rT0 (by decide) (by decide) (by decide) u26
  have e28 := Exec.dec (n := n) rFstB u27
  set u28 : AbsState 40 N := { u27 with regs := Function.update u27.regs rFstB (u27.regs rFstB - 1) }
  have hu28_eq : ∀ q : RegIdx, q ≠ rFstB → q ≠ rT0 → u28.regs q = u24.regs q := fun q h1 h2 => by
    simp only [u28, Function.update_of_ne h1]; rw [hq27 q h1 h2, hq26 q h1 h2, hq25 q h1 h2]
  have hu28Fst : u28.regs rFstB = firstBase g0 o0 n := by
    have h25K2 : u25.regs rK2 = K2 o0 n := by rw [hq25 rK2 (by decide) (by decide), hu24K2]
    have h26K2 : u26.regs rK2 = K2 o0 n := by rw [hq26 rK2 (by decide) (by decide), h25K2]
    simp only [u28, Function.update_self, hr27, hr26, hr25, hu24Any, h25K2, h26K2, firstBase]; omega
  -- rMuxB = rFstB + rK * (2 * rK2)
  have hu28K2 : u28.regs rK2 = K2 o0 n := by rw [hu28_eq rK2 (by decide) (by decide), hu24K2]
  have hu28K : u28.regs rK = numBlocks o0 n := by rw [hu28_eq rK (by decide) (by decide), hu24_eq rK (by decide) (by decide), hu22K]
  obtain ⟨u29, e29, hs29, ho29, hr29, _, _, hq29, hm29⟩ := stCopy_exec N n rArgA rK2 rT0 (by decide) (by decide) (by decide) u28
  obtain ⟨u30, e30, hs30, ho30, hr30, _, _, hq30, hm30⟩ := stAddTo_exec N n rArgA rK2 rT0 (by decide) (by decide) (by decide) u29
  have hu30A : u30.regs rArgA = 2 * K2 o0 n := by
    rw [hr30, hr29, hq29 rK2 (by decide) (by decide), hu28K2]; omega
  have hu30K : u30.regs rK = numBlocks o0 n := by rw [hq30 rK (by decide) (by decide), hq29 rK (by decide) (by decide), hu28K]
  obtain ⟨u31, e31, hs31, ho31, hr31, hq31, hm31⟩ :=
    stMul_exec N n rT2 rK rArgA rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u30
  obtain ⟨u32, e32, hs32, ho32, hr32, _, _, hq32, hm32⟩ := stCopy_exec N n rMuxB rFstB rT0 (by decide) (by decide) (by decide) u31
  obtain ⟨u33, e33, hs33, ho33, hr33, _, _, hq33, hm33⟩ := stAddTo_exec N n rMuxB rT2 rT0 (by decide) (by decide) (by decide) u32
  have hu33_eq : ∀ q : RegIdx, q ≠ rMuxB → q ≠ rArgA → q ≠ rT0 → q ≠ rT1 → q ≠ rT2 → u33.regs q = u28.regs q := fun q h1 h2 h3 h4 h5 => by
    rw [hq33 q h1 h3, hq32 q h1 h3, hq31 q h5 h3 h4, hq30 q h2 h3, hq29 q h2 h3]
  have hu33Mux : u33.regs rMuxB = muxBase g0 o0 n := by
    have h31F : u31.regs rFstB = firstBase g0 o0 n := by
      rw [hq31 rFstB (by decide) (by decide) (by decide), hq30 rFstB (by decide) (by decide), hq29 rFstB (by decide) (by decide), hu28Fst]
    have h32T2 : u32.regs rT2 = numBlocks o0 n * (2 * K2 o0 n) := by
      rw [hq32 rT2 (by decide) (by decide), hr31, hu30K, hu30A]
    rw [hr33, hr32, h31F, h32T2]; rfl
  -- rTotal = rMuxB + rNSq * (2 * rK2 - 1)
  have hu33A : u33.regs rArgA = 2 * K2 o0 n := by
    rw [hq33 rArgA (by decide) (by decide), hq32 rArgA (by decide) (by decide), hq31 rArgA (by decide) (by decide) (by decide), hu30A]
  have e34 := Exec.dec (n := n) rArgA u33
  set u34 : AbsState 40 N := { u33 with regs := Function.update u33.regs rArgA (u33.regs rArgA - 1) }
  have hu34A : u34.regs rArgA = 2 * K2 o0 n - 1 := by simp [u34, hu33A]
  have hu34NSq : u34.regs rNSq = n * n := by
    simp only [u34, Function.update_of_ne (show rNSq ≠ rArgA by decide)]
    rw [hu33_eq rNSq (by decide) (by decide) (by decide) (by decide) (by decide),
      hu28_eq rNSq (by decide) (by decide), hu24_eq rNSq (by decide) (by decide),
      hu22_eq rNSq (by decide) (by decide) (by decide) (by decide),
      hu19_eq rNSq (by decide) (by decide), hu15NSq]
  obtain ⟨u35, e35, hs35, ho35, hr35, hq35, hm35⟩ :=
    stMul_exec N n rT2 rNSq rArgA rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) u34
  obtain ⟨u36, e36, hs36, ho36, hr36, _, _, hq36, hm36⟩ := stCopy_exec N n rTotal rMuxB rT0 (by decide) (by decide) (by decide) u35
  obtain ⟨u37, e37, hs37, ho37, hr37, _, _, hq37, hm37⟩ := stAddTo_exec N n rTotal rT2 rT0 (by decide) (by decide) (by decide) u36
  have hu37_eq : ∀ q : RegIdx, q ≠ rTotal → q ≠ rArgA → q ≠ rT0 → q ≠ rT1 → q ≠ rT2 → u37.regs q = u33.regs q := fun q h1 h2 h3 h4 h5 => by
    rw [hq37 q h1 h3, hq36 q h1 h3, hq35 q h5 h3 h4]; simp [u34, h2]
  have hu37Tot : u37.regs rTotal = totalGates g0 o0 n := by
    have h35M : u35.regs rMuxB = muxBase g0 o0 n := by
      rw [hq35 rMuxB (by decide) (by decide) (by decide)]; simp [u34, show rMuxB ≠ rArgA by decide, hu33Mux]
    have h36T2 : u36.regs rT2 = (n * n) * (2 * K2 o0 n - 1) := by
      rw [hq36 rT2 (by decide) (by decide), hr35, hu34NSq, hu34A]
    rw [hr37, hr36, h35M, h36T2]; rfl
  refine ⟨u37,
    Exec.seq e16 (Exec.seq e17 (Exec.seq e18 (Exec.seq e19 (Exec.seq e20 (Exec.seq e21 (Exec.seq e22
      (Exec.seq e23 (Exec.seq e24 (Exec.seq e25 (Exec.seq e26 (Exec.seq e27 (Exec.seq e28 (Exec.seq e29
      (Exec.seq e30 (Exec.seq e31 (Exec.seq e32 (Exec.seq e33 (Exec.seq e34 (Exec.seq e35 (Exec.seq e36 e37)))))))))))))))))))),
    (((hs16.trans hs19).trans ((hs20.trans hs21).trans (hs22.trans hs23))).trans
      ((hs24.trans hs25).trans (hs26.trans hs27))).trans
      (((hs29.trans hs30).trans (hs31.trans hs32)).trans (hs33.trans ((hs35.trans hs36).trans hs37))),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho37, ho36, ho35]; simp only [u34]; rw [ho33, ho32, ho31, ho30, ho29]; simp only [u28]
    rw [ho27, ho26, ho25, ho24, ho23, ho22, ho21, ho20, ho19]; simp only [u18, u17]; rw [ho16]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu37Tot⟩
    · rw [hu37_eq rN (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rN (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rN (by decide) (by decide), hu24_eq rN (by decide) (by decide),
        hu22_eq rN (by decide) (by decide) (by decide) (by decide),
        hu19_eq rN (by decide) (by decide), hu15N]
    · rw [hu37_eq rG0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rG0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rG0 (by decide) (by decide), hu24_eq rG0 (by decide) (by decide),
        hu22_eq rG0 (by decide) (by decide) (by decide) (by decide),
        hu19_eq rG0 (by decide) (by decide), hu15G0]
    · rw [hu37_eq rO0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rO0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rO0 (by decide) (by decide), hu24_eq rO0 (by decide) (by decide),
        hu22_eq rO0 (by decide) (by decide) (by decide) (by decide),
        hu19_eq rO0 (by decide) (by decide), hu15O0]
    · rw [hu37_eq rN2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rN2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rN2 (by decide) (by decide), hu24_eq rN2 (by decide) (by decide),
        hu22_eq rN2 (by decide) (by decide) (by decide) (by decide),
        hu19_eq rN2 (by decide) (by decide), hu15N2]
    · rw [hu37_eq rN2Sq (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rN2Sq (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rN2Sq (by decide) (by decide), hu24_eq rN2Sq (by decide) (by decide),
        hu22_eq rN2Sq (by decide) (by decide) (by decide) (by decide),
        hu19_eq rN2Sq (by decide) (by decide), hu15N2Sq]
    · rw [hu37_eq rNSq (by decide) (by decide) (by decide) (by decide) (by decide)]
      simpa [u34, show rNSq ≠ rArgA by decide] using hu34NSq
    · rw [hu37_eq rBS (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rBS (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rBS (by decide) (by decide), hu24_eq rBS (by decide) (by decide),
        hu22_eq rBS (by decide) (by decide) (by decide) (by decide),
        hu19_eq rBS (by decide) (by decide), hu15BS]
    · rw [hu37_eq rK (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rK (by decide) (by decide) (by decide) (by decide) (by decide), hu28K]
    · rw [hu37_eq rK2 (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rK2 (by decide) (by decide) (by decide) (by decide) (by decide), hu28K2]
    · rw [hu37_eq rRowStr (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rRowStr (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rRowStr (by decide) (by decide), hu24_eq rRowStr (by decide) (by decide),
        hu22_eq rRowStr (by decide) (by decide) (by decide) (by decide),
        hu19_eq rRowStr (by decide) (by decide), hu15Row]
    · rw [hu37_eq rBlkStr (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rBlkStr (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rBlkStr (by decide) (by decide), hu24_eq rBlkStr (by decide) (by decide),
        hu22_eq rBlkStr (by decide) (by decide) (by decide) (by decide), hu19Blk]
    · rw [hu37_eq rBlocksB (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rBlocksB (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rBlocksB (by decide) (by decide), hu24_eq rBlocksB (by decide) (by decide),
        hu22_eq rBlocksB (by decide) (by decide) (by decide) (by decide), hu19BlocksB]
    · rw [hu37_eq rNotValB (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rNotValB (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rNotValB (by decide) (by decide), hu24_eq rNotValB (by decide) (by decide), hu22NotVal]
    · rw [hu37_eq rAnyB (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rAnyB (by decide) (by decide) (by decide) (by decide) (by decide),
        hu28_eq rAnyB (by decide) (by decide), hu24Any]
    · rw [hu37_eq rFstB (by decide) (by decide) (by decide) (by decide) (by decide),
        hu33_eq rFstB (by decide) (by decide) (by decide) (by decide) (by decide), hu28Fst]
    · rw [hu37_eq rMuxB (by decide) (by decide) (by decide) (by decide) (by decide), hu33Mux]
  · rw [hu37_eq rInPos (by decide) (by decide) (by decide) (by decide) (by decide),
      hu33_eq rInPos (by decide) (by decide) (by decide) (by decide) (by decide),
      hu28_eq rInPos (by decide) (by decide), hu24_eq rInPos (by decide) (by decide),
      hu22_eq rInPos (by decide) (by decide) (by decide) (by decide),
      hu19_eq rInPos (by decide) (by decide), hu15In]
  · rw [hu37_eq rHalt (by decide) (by decide) (by decide) (by decide) (by decide),
      hu33_eq rHalt (by decide) (by decide) (by decide) (by decide) (by decide),
      hu28_eq rHalt (by decide) (by decide), hu24_eq rHalt (by decide) (by decide),
      hu22_eq rHalt (by decide) (by decide) (by decide) (by decide),
      hu19_eq rHalt (by decide) (by decide), hu15H]
  · clear e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37
      hs16 hs19 hs20 hs21 hs22 hs23 hs24 hs25 hs26 hs27 hs29 hs30 hs31 hs32 hs33 hs35 hs36 hs37
      ho16 ho19 ho20 ho21 ho22 ho23 ho24 ho25 ho26 ho27 ho29 ho30 ho31 ho32 ho33 ho35 ho36 ho37
    set MP := MPoly g0 o0 n
    have hMP_tot : totalGates g0 o0 n + 1 ≤ MP := by unfold MP MPoly; omega
    have hMP_mux : muxBase g0 o0 n + 1 ≤ MP := by unfold totalGates at hMP_tot; omega
    have hMP_fst : firstBase g0 o0 n + 1 ≤ MP := by unfold muxBase at hMP_mux; omega
    have hMP_any : anyBase g0 o0 n ≤ MP := by unfold firstBase at hMP_fst; omega
    have hMP_nv : notValidBase g0 o0 n ≤ MP := by unfold anyBase at hMP_any; omega
    have hMP_bb : blocksBase g0 o0 ≤ MP := by unfold notValidBase at hMP_nv; omega
    have hMP_K2 : 2 * K2 o0 n ≤ MP := by unfold MP MPoly; omega
    have hMP_nn : 2 * (n * n) ≤ MP := by unfold MP MPoly; omega
    have hMP_g : 2 * g0 ≤ MP := by unfold MP MPoly; omega
    have hMP_o : 2 * o0 ≤ MP := by unfold MP MPoly; omega
    have hMP_n : 2 * n + 20 ≤ MP := by unfold MP MPoly; omega
    have h19m : u19.maxReg ≤ max u15.maxReg MP := by
      have h18O0 : u18.regs rO0 = o0 := by simp [u18, u17, show rO0 ≠ rBlocksB by decide, hq16 rO0 (by decide) (by decide), hu15O0]
      have h16m : u16.maxReg ≤ max u15.maxReg MP := max_le_of_le hm16 (le_max_left _ _) (by rw [hu15G0]; omega)
      have h17m : u17.maxReg ≤ max u15.maxReg MP := by
        have : u17.maxReg = max u16.maxReg (g0 + 1) := by simp [u17, hr16, hu15G0]
        exact max_le_of_le this.le h16m (by omega)
      have h18m : u18.maxReg ≤ max u15.maxReg MP := by
        have : u18.maxReg = max u17.maxReg (g0 + 2) := by simp [u18, u17, hr16, hu15G0]
        exact max_le_of_le this.le h17m (by omega)
      have h18B : u18.regs rBlocksB = g0 + 2 := by simp [u18, u17, hr16, hu15G0]
      exact max_le_of_le hm19 h18m (by rw [h18B, h18O0]; unfold blocksBase at hMP_bb; omega)
    have h22m : u22.maxReg ≤ max u15.maxReg MP := by
      have h20B : u20.regs rBlocksB = blocksBase g0 o0 := by rw [hq20 rBlocksB (by decide) (by decide) (by decide), hu19BlocksB]
      have h21T2 : u21.regs rT2 = numBlocks o0 n * blockStride n := by rw [hq21 rT2 (by decide) (by decide), hr20, hu19K, hu19Blk]
      have h20m : u20.maxReg ≤ max u15.maxReg MP := max_le_of_le hm20 h19m (by rw [hu19K, hu19Blk]; unfold notValidBase at hMP_nv; omega)
      have h21m : u21.maxReg ≤ max u15.maxReg MP := max_le_of_le hm21 h20m (by rw [h20B]; omega)
      exact max_le_of_le hm22 h21m (by rw [hr21, h20B, h21T2]; unfold notValidBase at hMP_nv; omega)
    have h24m : u24.maxReg ≤ max u15.maxReg MP := by
      have h23K : u23.regs rK = numBlocks o0 n := by rw [hq23 rK (by decide) (by decide), hu22K]
      have h23m : u23.maxReg ≤ max u15.maxReg MP := max_le_of_le hm23 h22m (by rw [hu22NotVal]; omega)
      exact max_le_of_le hm24 h23m (by rw [hr23, hu22NotVal, h23K]; unfold anyBase at hMP_any; omega)
    have h28m : u28.maxReg ≤ max u15.maxReg MP := by
      have h25K2 : u25.regs rK2 = K2 o0 n := by rw [hq25 rK2 (by decide) (by decide), hu24K2]
      have h26K2 : u26.regs rK2 = K2 o0 n := by rw [hq26 rK2 (by decide) (by decide), h25K2]
      have h1 : anyBase g0 o0 n + 2 * K2 o0 n ≤ firstBase g0 o0 n + 1 := by unfold firstBase; omega
      have h25m : u25.maxReg ≤ max u15.maxReg MP := max_le_of_le hm25 h24m (by rw [hu24Any]; omega)
      have h26m : u26.maxReg ≤ max u15.maxReg MP := max_le_of_le hm26 h25m (by rw [hr25, hu24Any, h25K2]; omega)
      have h27m : u27.maxReg ≤ max u15.maxReg MP := max_le_of_le hm27 h26m (by rw [hr26, hr25, hu24Any, h25K2, h26K2]; omega)
      exact h27m
    have h33m : u33.maxReg ≤ max u15.maxReg MP := by
      have h31F : u31.regs rFstB = firstBase g0 o0 n := by
        rw [hq31 rFstB (by decide) (by decide) (by decide), hq30 rFstB (by decide) (by decide), hq29 rFstB (by decide) (by decide), hu28Fst]
      have h32T2 : u32.regs rT2 = numBlocks o0 n * (2 * K2 o0 n) := by
        rw [hq32 rT2 (by decide) (by decide), hr31, hu30K, hu30A]
      have h29m : u29.maxReg ≤ max u15.maxReg MP := max_le_of_le hm29 h28m (by rw [hu28K2]; omega)
      have h30m : u30.maxReg ≤ max u15.maxReg MP := max_le_of_le hm30 h29m (by rw [hr29, hq29 rK2 (by decide) (by decide), hu28K2]; omega)
      have h31m : u31.maxReg ≤ max u15.maxReg MP := max_le_of_le hm31 h30m (by rw [hu30K, hu30A]; unfold muxBase firstStride at hMP_mux; omega)
      have h32m : u32.maxReg ≤ max u15.maxReg MP := max_le_of_le hm32 h31m (by rw [h31F]; omega)
      exact max_le_of_le hm33 h32m (by rw [hr32, h31F, h32T2]; unfold muxBase firstStride at hMP_mux; omega)
    have h35M : u35.regs rMuxB = muxBase g0 o0 n := by
      rw [hq35 rMuxB (by decide) (by decide) (by decide)]; simp [u34, show rMuxB ≠ rArgA by decide, hu33Mux]
    have h36T2 : u36.regs rT2 = (n * n) * (2 * K2 o0 n - 1) := by
      rw [hq36 rT2 (by decide) (by decide), hr35, hu34NSq, hu34A]
    have h34m : u34.maxReg ≤ max u15.maxReg MP := h33m
    have h35m : u35.maxReg ≤ max u15.maxReg MP := max_le_of_le hm35 h34m (by rw [hu34NSq, hu34A]; unfold totalGates muxStride at hMP_tot; omega)
    have h36m : u36.maxReg ≤ max u15.maxReg MP := max_le_of_le hm36 h35m (by rw [h35M]; omega)
    exact max_le_of_le hm37 h36m (by rw [hr36, h35M, h36T2]; unfold totalGates muxStride at hMP_tot; omega)

private lemma computeLayoutProg_exec (N : Machine) (g0 o0 n : ℕ) (s : AbsState 40 N)
    (hN : s.regs rN = n) (hG0 : s.regs rG0 = g0) (hO0 : s.regs rO0 = o0)
    (hIn : s.regs rInPos = 0) (hH : s.regs rHalt = 0) :
    ∃ s', Exec N n computeLayoutProg s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      LayoutOk g0 o0 n s' ∧ s'.regs rInPos = 0 ∧ s'.regs rHalt = 0 ∧
      s'.maxReg ≤ max s.maxReg (MPoly g0 o0 n) := by
  obtain ⟨u15, e1, hs1, ho1, h15N, h15G0, h15O0, h15N2, h15N2Sq, h15NSq, h15BS, h15K, h15K2,
    h15Row, h15Blk, h15In, h15H, hm1⟩ := computeLayout_part1_exec N g0 o0 n s hN hG0 hO0 hIn hH
  obtain ⟨u37, e2, hs2, ho2, hLay, h37In, h37H, hm2⟩ :=
    computeLayout_part2_exec N g0 o0 n u15 h15N h15G0 h15O0 h15N2 h15N2Sq h15NSq h15BS h15K h15K2
      h15Row h15Blk h15In h15H
  exact ⟨u37, Exec.seq e1 e2, hs1.trans hs2, ho2.trans ho1, hLay, h37In, h37H, max_le_of_le hm2 hm1 (le_refl _)⟩

private lemma pass2Prog_exec (N : Machine) (D : Circuit) (n t_min W_in : ℕ)
    (ht_out : (run N (List.replicate n true) t_min).output = encodeCircuit D)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (hvis_mono : ∀ k ≤ t_min, (run N (List.replicate n true) k).visited ⊆ (run N (List.replicate n true) t_min).visited)
    (s : AbsState 40 N)
    (hLay : LayoutOk D.gates.length D.outs.length n s)
    (hIn : s.regs rInPos = 0) (hH : s.regs rHalt = 0) (hQ : s.qN = N.startState) (hOut : s.out = [])
    (hB1p : s.bankPos 1 = (run N (List.replicate n true) 0).workPos)
    (hB1t : s.bankTape 1 = (run N (List.replicate n true) 0).workTape)
    (hB1v : s.bankVis 1 = (run N (List.replicate n true) 0).visited) :
    ∃ s', Exec N n pass2Prog s s' ∧
      LayoutOk D.gates.length D.outs.length n s' ∧
      s'.bankVis 0 = s.bankVis 0 ∧
      s'.bankVis 1 ⊆ (run N (List.replicate n true) t_min).visited ∧
      s'.out = codeNat (totalGates D.gates.length D.outs.length n) ++
        (D.gates.flatMap encodeGate) ++ encodeGate (.const false) ++ encodeGate (.const true) ++
        (D.outs.flatMap fun o => encodeGate (.or o (cF D.gates.length))) ∧
      s'.maxReg ≤ max s.maxReg (max W_in (MPoly D.gates.length D.outs.length n)) := by
  set g0 := D.gates.length
  set o0 := D.outs.length
  obtain ⟨u1, e1, hs1, ho1, h1o, h1m⟩ := stEmitCodeNat_exec N n rTotal rT0 (by decide) s
  have h1Lay : LayoutOk g0 o0 n u1 := LayoutOk_of_eq hLay (fun r hr => h1o r (fun h => by subst h; simp [rT0] at hr))
  have h1str : StreamAt N n t_min 1 0
      (codeNat g0 ++ ((D.gates.flatMap encodeGate) ++ (codeNat o0 ++ D.outs.flatMap codeNat))) u1 := by
    refine ⟨Nat.zero_le _, hs1.2.1.trans hQ, (h1o rInPos (by decide)).trans hIn,
      hs1.2.2.1.symm ▸ hB1p, hs1.2.2.2.1.symm ▸ hB1t, hs1.2.2.2.2.symm ▸ hB1v, ?_⟩
    simp [run, initialConfig, ht_out, encodeCircuit, g0, o0, List.append_assoc]
  have h1H : u1.regs rHalt ≤ 1 := by rw [h1o rHalt (by decide), hH]; omega
  obtain ⟨k2, u2, e2, _, h2str, h2H, _, h2out, h2bk, h2rg, h2m⟩ :=
    stSkipCodeNat_exec N n t_min W_in 1 ht_none hin_le 0 g0 _ u1 h1str h1Lay.1 h1H
  have hk2_lt : k2 < t_min := by
    cases hgs : D.gates with
    | nil =>
      rw [hgs] at h2str; simp only [List.flatMap_nil, List.nil_append] at h2str
      rcases Nat.eq_zero_or_pos o0 with h0 | hpos
      · rw [h0] at h2str; exact streamAt_lt_of_cons (by simpa [codeNat] using h2str)
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : o0 ≠ 0)
        rw [hm] at h2str; exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using h2str)
    | cons g gs =>
      rw [hgs] at h2str; simp only [List.flatMap_cons, List.append_assoc] at h2str
      cases g <;> exact streamAt_lt_of_cons (by simpa [encodeGate, codeNat, List.replicate_succ, List.append_assoc] using h2str)
  have h2H1 : u2.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h2H; exact h2H
  have h2Lay : LayoutOk g0 o0 n u2 := LayoutOk_of_eq h1Lay (fun r hr => h2rg r (Or.inl hr))
  obtain ⟨u3, e3, hs3, ho3, h3rem, _, _, h3o, h3m⟩ := stCopy_exec N n rRem1 rG0 rT0 (by decide) (by decide) (by decide) u2
  have h3Lay : LayoutOk g0 o0 n u3 := LayoutOk_of_eq h2Lay (fun r hr => h3o r (fun h => by subst h; simp [rRem1] at hr) (fun h => by subst h; simp [rT0] at hr))
  have h3str : StreamAt N n t_min 1 k2 ((D.gates.flatMap encodeGate) ++ (codeNat o0 ++ D.outs.flatMap codeNat)) u3 := by
    rcases h2str with ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, hs3.2.1.trans b, (h3o rInPos (by decide) (by decide)).trans c,
      hs3.2.2.1.symm ▸ d, hs3.2.2.2.1.symm ▸ e, hs3.2.2.2.2.symm ▸ f, g⟩
  have h3H : u3.regs rHalt ≤ 1 := by rw [h3o rHalt (by decide) (by decide)]; exact h2H1
  have hfwdAll : ∀ (gs : List Gate) (kk : ℕ) (rem : List Bool) (st : AbsState 40 N),
      StreamAt N n t_min 1 kk (gs.flatMap encodeGate ++ rem) st →
      (rem ≠ []) → st.regs rRem1 = gs.length → st.regs rN = n → st.regs rHalt ≤ 1 →
      ∃ kk' st', Exec N n (.whilePos rRem1 (stSeqs [stFwdGate 1, .dec rRem1])) st st' ∧
        StreamAt N n t_min 1 kk' rem st' ∧
        st'.regs rHalt ≤ 1 ∧ st'.out = st.out ++ gs.flatMap encodeGate ∧
        (∀ b', b' ≠ 1 → st'.bankPos b' = st.bankPos b' ∧ st'.bankTape b' = st.bankTape b' ∧ st'.bankVis b' = st.bankVis b') ∧
        RegsEqBelow 17 st st' ∧
        st'.maxReg ≤ max st.maxReg (max n (max W_in 4)) := by
    intro gs
    induction gs with
    | nil =>
      intro kk rem st hst _ hrem _ hH
      exact ⟨kk, st, Exec.whilePos_zero hrem, by simpa using hst, hH, by simp,
        fun _ _ => ⟨rfl, rfl, rfl⟩, RegsEqBelow.refl 17 st, le_max_left _ _⟩
    | cons g gs ih =>
      intro kk rem st hst hrem_ne hrem hN hH
      simp only [List.flatMap_cons, List.append_assoc] at hst
      obtain ⟨k', v1, hv1, _, h1s, h1H', _, h1o', h1b, h1r, h1m'⟩ :=
        stFwdGate_exec N n t_min W_in 1 ht_none hin_le kk g (gs.flatMap encodeGate ++ rem) st hst hN hH
      have hk'_lt : k' < t_min := by
        cases hrem_eq : gs.flatMap encodeGate ++ rem with
        | nil => exact False.elim (hrem_ne (List.append_eq_nil_iff.mp hrem_eq).2)
        | cons bb rr => rw [hrem_eq] at h1s; exact streamAt_lt_of_cons h1s
      have h1H1' : v1.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at h1H'; exact h1H'
      have hdec := Exec.dec (n := n) rRem1 v1
      set v2 : AbsState 40 N := { v1 with regs := Function.update v1.regs rRem1 (v1.regs rRem1 - 1) }
      have hv2s : StreamAt N n t_min 1 k' (gs.flatMap encodeGate ++ rem) v2 := by
        rcases h1s with ⟨a, b, c, d, e, f, g⟩
        exact ⟨a, b, by simp [v2, show rInPos ≠ rRem1 by decide, c], d, e, f, g⟩
      have hv2rem : v2.regs rRem1 = gs.length := by simp [v2, h1r rRem1 (Or.inr (by decide)), hrem]
      have hv2N : v2.regs rN = n := by simp [v2, show rN ≠ rRem1 by decide, h1r rN (Or.inl (by decide)), hN]
      have hv2H : v2.regs rHalt ≤ 1 := by simp [v2, show rHalt ≠ rRem1 by decide]; exact h1H1'
      obtain ⟨kk', st', hrest, hs', hH', ho', hbk', heq', hm'⟩ := ih k' rem v2 hv2s hrem_ne hv2rem hv2N hv2H
      refine ⟨kk', st', Exec.whilePos_pos (by simp [hrem]) (Exec.seq hv1 hdec) hrest,
        hs', hH', by rw [ho']; simp [v2, h1o', List.flatMap_cons, List.append_assoc], ?_, ?_, by simp only [v2] at hm'; omega⟩
      · intro b' hb'; obtain ⟨a1, a2, a3⟩ := hbk' b' hb'; obtain ⟨b1, b2, b3⟩ := h1b b' hb'
        exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩
      · intro r hr; have hrR : r ≠ rRem1 := fun h => by subst h; simp [rRem1] at hr
        rw [heq' r hr]; simp [v2, hrR, h1r r (Or.inl hr)]
  have hrem_ne : codeNat o0 ++ D.outs.flatMap codeNat ≠ [] := by cases o0 <;> simp [codeNat, List.replicate_succ]
  obtain ⟨k4, u4, e4, h4str, h4H, h4out, h4bk, h4eq17, h4m⟩ :=
    hfwdAll D.gates k2 _ u3 h3str hrem_ne (by rw [h3rem, h2Lay.2.1]) h3Lay.1 h3H
  have h4Lay : LayoutOk g0 o0 n u4 := LayoutOk_of_eq h3Lay h4eq17
  obtain ⟨u5, e5, hs5, ho5, h5r, h5m⟩ := stEmitConst_exec N n false u4
  obtain ⟨u6, e6, hs6, ho6, h6r, h6m⟩ := stEmitConst_exec N n true u5
  have h6str : StreamAt N n t_min 1 k4 (codeNat o0 ++ D.outs.flatMap codeNat) u6 := by
    rcases h4str with ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, hs6.2.1.trans (hs5.2.1.trans b), by rw [h6r, h5r]; exact c,
      hs6.2.2.1.symm ▸ hs5.2.2.1.symm ▸ d, hs6.2.2.2.1.symm ▸ hs5.2.2.2.1.symm ▸ e,
      hs6.2.2.2.2.symm ▸ hs5.2.2.2.2.symm ▸ f, g⟩
  have h6Lay : LayoutOk g0 o0 n u6 := LayoutOk_of_eq h4Lay (fun r _ => by rw [h6r, h5r])
  have h6H : u6.regs rHalt ≤ 1 := by rw [h6r, h5r]; exact h4H
  obtain ⟨k7, u7, e7, _, h7str, h7H, _, h7out, h7bk, h7rg, h7m⟩ :=
    stSkipCodeNat_exec N n t_min W_in 1 ht_none hin_le k4 o0 (D.outs.flatMap codeNat) u6 h6str h6Lay.1 h6H
  have h7Lay : LayoutOk g0 o0 n u7 := LayoutOk_of_eq h6Lay (fun r hr => h7rg r (Or.inl hr))
  obtain ⟨u8, e8, hs8, ho8, h8rem, _, _, h8o, h8m⟩ := stCopy_exec N n rRem1 rO0 rT0 (by decide) (by decide) (by decide) u7
  have h8Lay : LayoutOk g0 o0 n u8 := LayoutOk_of_eq h7Lay (fun r hr => h8o r (fun h => by subst h; simp [rRem1] at hr) (fun h => by subst h; simp [rT0] at hr))
  have h8str : StreamAt N n t_min 1 k7 (D.outs.flatMap codeNat) u8 := by
    rcases h7str with ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, hs8.2.1.trans b, (h8o rInPos (by decide) (by decide)).trans c,
      hs8.2.2.1.symm ▸ d, hs8.2.2.2.1.symm ▸ e, hs8.2.2.2.2.symm ▸ f, g⟩
  have h8H : u8.regs rHalt ≤ (if k7 = t_min then 2 else 1) := by rw [h8o rHalt (by decide) (by decide)]; exact h7H
  have hfwdOuts : ∀ (os : List ℕ) (kk : ℕ) (st : AbsState 40 N),
      StreamAt N n t_min 1 kk (os.flatMap codeNat) st →
      st.regs rRem1 = os.length → st.regs rN = n → st.regs rG0 = g0 →
      st.regs rHalt ≤ (if kk = t_min then 2 else 1) →
      ∃ kk' st', Exec N n (.whilePos rRem1 (stSeqs [stEmitBits (codeNat 3), stFwdCodeNat 1, stEmitCodeNat rG0 rT0, .dec rRem1])) st st' ∧
        StreamAt N n t_min 1 kk' [] st' ∧
        st'.out = st.out ++ (os.flatMap fun o => encodeGate (.or o (cF g0))) ∧
        (∀ b', b' ≠ 1 → st'.bankPos b' = st.bankPos b' ∧ st'.bankTape b' = st.bankTape b' ∧ st'.bankVis b' = st.bankVis b') ∧
        RegsEqBelow 17 st st' ∧
        st'.maxReg ≤ max st.maxReg (max n (max W_in (max g0 2))) := by
    intro os
    induction os with
    | nil =>
      intro kk st hst hrem _ _ _
      exact ⟨kk, st, Exec.whilePos_zero hrem, by simpa using hst, by simp,
        fun _ _ => ⟨rfl, rfl, rfl⟩, RegsEqBelow.refl 17 st, le_max_left _ _⟩
    | cons o os ih =>
      intro kk st hst hrem hN hG hH'
      simp only [List.flatMap_cons] at hst
      have hkk_lt : kk < t_min := by cases o <;> exact streamAt_lt_of_cons (by simpa [codeNat, List.replicate_succ] using hst)
      have hH1 : st.regs rHalt ≤ 1 := by rw [if_neg (by omega)] at hH'; exact hH'
      obtain ⟨v1, hv1, hs1', ho1', h1r', h1m'⟩ := stEmitBits_exec N n (codeNat 3) st
      have hv1str : StreamAt N n t_min 1 kk (codeNat o ++ os.flatMap codeNat) v1 := by
        rcases hst with ⟨a, b, c, d, e, f, g⟩
        exact ⟨a, hs1'.2.1.trans b, by rw [h1r']; exact c,
          hs1'.2.2.1.symm ▸ d, hs1'.2.2.2.1.symm ▸ e, hs1'.2.2.2.2.symm ▸ f, g⟩
      obtain ⟨k', v2, hv2, _, h2s, h2H', _, h2o', h2b, h2r, h2m'⟩ :=
        stFwdCodeNat_exec N n t_min W_in 1 ht_none hin_le kk o (os.flatMap codeNat) v1 hv1str (by rw [h1r', hN]) (by rw [h1r']; exact hH1)
      obtain ⟨v3, hv3, hs3', ho3', h3o', h3m'⟩ := stEmitCodeNat_exec N n rG0 rT0 (by decide) v2
      have hdec := Exec.dec (n := n) rRem1 v3
      set v4 : AbsState 40 N := { v3 with regs := Function.update v3.regs rRem1 (v3.regs rRem1 - 1) }
      have hv2g0 : v2.regs rG0 = g0 := by rw [h2r rG0 (Or.inl (by decide)), h1r', hG]
      have hv4s : StreamAt N n t_min 1 k' (os.flatMap codeNat) v4 := by
        rcases h2s with ⟨a, b, c, d, e, f, g⟩
        exact ⟨a, hs3'.2.1.trans b, by simp [v4, show rInPos ≠ rRem1 by decide, h3o' rInPos (by decide), c],
          hs3'.2.2.1.symm ▸ d, hs3'.2.2.2.1.symm ▸ e, hs3'.2.2.2.2.symm ▸ f, g⟩
      have hv4rem : v4.regs rRem1 = os.length := by
        simp [v4, h3o' rRem1 (by decide), h2r rRem1 (Or.inr (by decide)), h1r', hrem]
      have hv4N : v4.regs rN = n := by simp [v4, show rN ≠ rRem1 by decide, h3o' rN (by decide), h2r rN (Or.inl (by decide)), h1r', hN]
      have hv4G : v4.regs rG0 = g0 := by simp [v4, show rG0 ≠ rRem1 by decide, h3o' rG0 (by decide), hv2g0]
      have hv4H : v4.regs rHalt ≤ (if k' = t_min then 2 else 1) := by
        simp [v4, show rHalt ≠ rRem1 by decide, h3o' rHalt (by decide)]; exact h2H'
      obtain ⟨kk', st', hrest, hs', ho', hbk', heq', hm'⟩ := ih k' v4 hv4s hv4rem hv4N hv4G hv4H
      refine ⟨kk', st', Exec.whilePos_pos (by simp [hrem]) (Exec.seq hv1 (Exec.seq hv2 (Exec.seq hv3 hdec))) hrest,
        hs', ?_, ?_, ?_, by simp only [v4] at hm'; rw [hv2g0] at h3m'; omega⟩
      · rw [ho']; simp [v4, ho3', hv2g0, h2o', ho1', encodeGate, cF, List.flatMap_cons, List.append_assoc]
      · intro b' hb'; obtain ⟨a1, a2, a3⟩ := hbk' b' hb'; obtain ⟨b1, b2, b3⟩ := h2b b' hb'
        exact ⟨a1.trans (hs3'.2.2.1.symm ▸ b1.trans (hs1'.2.2.1.symm ▸ rfl)),
          a2.trans (hs3'.2.2.2.1.symm ▸ b2.trans (hs1'.2.2.2.1.symm ▸ rfl)),
          a3.trans (hs3'.2.2.2.2.symm ▸ b3.trans (hs1'.2.2.2.2.symm ▸ rfl))⟩
      · intro r hr; have hrR : r ≠ rRem1 := fun h => by subst h; simp [rRem1] at hr
        have hrT : r ≠ rT0 := fun h => by subst h; simp [rT0] at hr
        rw [heq' r hr]; simp [v4, hrR, h3o' r hrT, h2r r (Or.inl hr), h1r']
  obtain ⟨k9, u9, e9, h9str, h9out, h9bk, h9eq17, h9m⟩ :=
    hfwdOuts D.outs k7 u8 h8str (by rw [h8rem, h7Lay.2.2.1]) h8Lay.1 h8Lay.2.1 h8H
  refine ⟨u9, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5 (Exec.seq e6 (Exec.seq e7 (Exec.seq e8 e9))))))),
    LayoutOk_of_eq h8Lay h9eq17, ?_, ?_, ?_, ?_⟩
  · have hb9 := (h9bk 0 (by decide)).2.2
    have hb7 := (h7bk 0 (by decide)).2.2
    have hb4 := (h4bk 0 (by decide)).2.2
    have hb2 := (h2bk 0 (by decide)).2.2
    rw [hb9, hs8.2.2.2.2, hb7, hs6.2.2.2.2, hs5.2.2.2.2, hb4, hs3.2.2.2.2, hb2, hs1.2.2.2.2]
  · rw [h9str.2.2.2.2.2.1]; exact hvis_mono k9 h9str.1
  · rw [h9out, ho8, h7out, ho6, ho5, h4out, ho3, h2out, ho1, hOut, hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    simp [List.append_assoc, g0, o0]
  · set B0 := max W_in (MPoly g0 o0 n)
    have hMP : totalGates g0 o0 n ≤ MPoly g0 o0 n ∧ g0 ≤ MPoly g0 o0 n ∧ o0 ≤ MPoly g0 o0 n ∧ n + 4 ≤ MPoly g0 o0 n := by
      unfold MPoly; omega
    have hm1 : u1.maxReg ≤ max s.maxReg B0 := max_le_of_le h1m (le_max_left _ _) (by rw [hLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; unfold B0; omega)
    have hm2 : u2.maxReg ≤ max s.maxReg B0 := max_le_of_le h2m hm1 (by unfold B0; omega)
    have hm3 : u3.maxReg ≤ max s.maxReg B0 := max_le_of_le h3m hm2 (by rw [h2Lay.2.1]; unfold B0; omega)
    have hm4 : u4.maxReg ≤ max s.maxReg B0 := max_le_of_le h4m hm3 (by unfold B0; omega)
    have hm5 : u5.maxReg ≤ max s.maxReg B0 := le_trans h5m hm4
    have hm6 : u6.maxReg ≤ max s.maxReg B0 := le_trans h6m hm5
    have hm7 : u7.maxReg ≤ max s.maxReg B0 := max_le_of_le h7m hm6 (by unfold B0; omega)
    have hm8 : u8.maxReg ≤ max s.maxReg B0 := max_le_of_le h8m hm7 (by rw [h7Lay.2.2.1]; unfold B0; omega)
    exact max_le_of_le h9m hm8 (by unfold B0; omega)

/-! ### Section B3: Phase 3 Circuit Emission and `selectorProg` `Exec` Proofs -/

private lemma stComputeBitGate_exec (N : Machine) (g0 o0 n : ℕ) (dst rM rI rJ : RegIdx)
    (hd_lo : 31 ≤ dst.1) (hd_hi : dst.1 < 36)
    (hM_lt : rM.1 < 31) (hI_lt : rI.1 < 31) (hJ_lt : rJ.1 < 31)
    (s : AbsState 40 N) (hLay : LayoutOk g0 o0 n s)
    (hm : s.regs rM < numBlocks o0 n) (hi : s.regs rI < n) (hj : s.regs rJ < n) :
    ∃ s', Exec N n (stComputeBitGate dst rM rI rJ) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = bitGate g0 n (s.regs rM) (s.regs rI) (s.regs rJ) ∧
      (∀ q : RegIdx, q ≠ dst → q.1 < 36 → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (MPoly g0 o0 n) := by
  have hdg0 : dst ≠ rG0 := fun h => by subst h; simp [rG0] at hd_lo
  have hdt0 : dst ≠ rT0 := fun h => by subst h; simp [rT0] at hd_hi
  have hdt2 : dst ≠ rT2 := fun h => by subst h; simp [rT2] at hd_hi
  have hdj : dst ≠ rJ := fun h => by subst h; omega
  have hM36 : rM ≠ rT0 := fun h => by subst h; simp [rT0] at hM_lt
  have hM37 : rM ≠ rT1 := fun h => by subst h; simp [rT1] at hM_lt
  have hM38 : rM ≠ rT2 := fun h => by subst h; simp [rT2] at hM_lt
  have hI36 : rI ≠ rT0 := fun h => by subst h; simp [rT0] at hI_lt
  have hI37 : rI ≠ rT1 := fun h => by subst h; simp [rT1] at hI_lt
  have hI38 : rI ≠ rT2 := fun h => by subst h; simp [rT2] at hI_lt
  have hJ36 : rJ ≠ rT0 := fun h => by subst h; simp [rT0] at hJ_lt
  set m := s.regs rM; set i := s.regs rI; set j := s.regs rJ
  have hm_bs : m * bs n + bs n ≤ o0 := by
    have h1 : (m + 1) * bs n ≤ numBlocks o0 n * bs n := Nat.mul_le_mul_right _ hm
    have h2 : numBlocks o0 n * bs n ≤ o0 := Nat.div_mul_le_self o0 (bs n)
    rw [Nat.add_mul, one_mul] at h1; omega
  have hin_le : i * n + j < n * n := by
    have h1 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at h1; omega
  have hMP_bound : g0 + 3 + m * bs n + i * n + j ≤ MPoly g0 o0 n := by
    have hbs : bs n = 1 + n * n := rfl
    unfold MPoly; omega
  have hMP_mi : m ≤ MPoly g0 o0 n ∧ i ≤ MPoly g0 o0 n ∧ n * n ≤ MPoly g0 o0 n := by
    have hm_le : m ≤ o0 := hm.le.trans (Nat.div_le_self o0 (bs n))
    unfold MPoly; omega
  obtain ⟨u1, e1, hs1, ho1, hr1, _, _, hq1, hm1⟩ := stCopy_exec N n dst rG0 rT0 hdg0 hdt0 (by decide) s
  have e2 := Exec.inc (n := n) dst u1
  set u2 : AbsState 40 N := { u1 with regs := Function.update u1.regs dst (u1.regs dst + 1), maxReg := max u1.maxReg (u1.regs dst + 1) }
  have e3 := Exec.inc (n := n) dst u2
  set u3 : AbsState 40 N := { u2 with regs := Function.update u2.regs dst (u2.regs dst + 1), maxReg := max u2.maxReg (u2.regs dst + 1) }
  have e4 := Exec.inc (n := n) dst u3
  set u4 : AbsState 40 N := { u3 with regs := Function.update u3.regs dst (u3.regs dst + 1), maxReg := max u3.maxReg (u3.regs dst + 1) }
  have hu4_oth : ∀ q : RegIdx, q ≠ dst → q.1 < 36 → u4.regs q = s.regs q := fun q hqd hq => by
    have hqt0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    simp [u4, u3, u2, hqd, hq1 q hqd hqt0]
  have hu4_dst : u4.regs dst = g0 + 3 := by simp [u4, u3, u2, hr1, hLay.2.1]
  have hu4_M : u4.regs rM = m := hu4_oth rM (fun h => by subst h; omega) (by omega)
  have hu4_BS : u4.regs rBS = bs n := (hu4_oth rBS (fun h => by subst h; simp [rBS] at hd_lo) (by decide)).trans hLay.2.2.2.2.2.2.1
  obtain ⟨u5, e5, hs5, ho5, hr5, hq5, hm5⟩ :=
    stMul_exec N n rT2 rM rBS rT0 rT1 hM38.symm (by decide) (by decide) (by decide) hM36 hM37 (by decide) (by decide) (by decide) u4
  obtain ⟨u6, e6, hs6, ho6, hr6, _, _, hq6, hm6⟩ := stAddTo_exec N n dst rT2 rT0 hdt2 hdt0 (by decide) u5
  have hu6_oth : ∀ q : RegIdx, q ≠ dst → q.1 < 36 → u6.regs q = s.regs q := fun q hqd hq => by
    have hqt0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    have hqt1 : q ≠ rT1 := fun h => by subst h; simp [rT1] at hq
    have hqt2 : q ≠ rT2 := fun h => by subst h; simp [rT2] at hq
    rw [hq6 q hqd hqt0, hq5 q hqt2 hqt0 hqt1, hu4_oth q hqd hq]
  have hu6_dst : u6.regs dst = g0 + 3 + m * bs n := by
    have h5d : u5.regs dst = g0 + 3 := by rw [hq5 dst hdt2 hdt0 (fun h => by subst h; simp [rT1] at hd_hi), hu4_dst]
    rw [hr6, h5d, hr5, hu4_M, hu4_BS]
  have hu6_I : u6.regs rI = i := hu6_oth rI (fun h => by subst h; omega) (by omega)
  have hu6_N : u6.regs rN = n := (hu6_oth rN (fun h => by subst h; simp [rN] at hd_lo) (by decide)).trans hLay.1
  obtain ⟨u7, e7, hs7, ho7, hr7, hq7, hm7⟩ :=
    stMul_exec N n rT2 rI rN rT0 rT1 hI38.symm (by decide) (by decide) (by decide) hI36 hI37 (by decide) (by decide) (by decide) u6
  obtain ⟨u8, e8, hs8, ho8, hr8, _, _, hq8, hm8⟩ := stAddTo_exec N n dst rT2 rT0 hdt2 hdt0 (by decide) u7
  have hu8_oth : ∀ q : RegIdx, q ≠ dst → q.1 < 36 → u8.regs q = s.regs q := fun q hqd hq => by
    have hqt0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    have hqt1 : q ≠ rT1 := fun h => by subst h; simp [rT1] at hq
    have hqt2 : q ≠ rT2 := fun h => by subst h; simp [rT2] at hq
    rw [hq8 q hqd hqt0, hq7 q hqt2 hqt0 hqt1, hu6_oth q hqd hq]
  have hu8_dst : u8.regs dst = g0 + 3 + m * bs n + i * n := by
    have h7d : u7.regs dst = g0 + 3 + m * bs n := by
      rw [hq7 dst hdt2 hdt0 (fun h => by subst h; simp [rT1] at hd_hi), hu6_dst]
    rw [hr8, h7d, hr7, hu6_I, hu6_N]
  have hu8_J : u8.regs rJ = j := hu8_oth rJ (fun h => by subst h; omega) (by omega)
  obtain ⟨u9, e9, hs9, ho9, hr9, _, _, hq9, hm9⟩ := stAddTo_exec N n dst rJ rT0 hdj hdt0 hJ36 u8
  refine ⟨u9, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5 (Exec.seq e6 (Exec.seq e7 (Exec.seq e8 e9))))))),
    ((hs1.trans hs5).trans (hs6.trans hs7)).trans (hs8.trans hs9),
    by rw [ho9, ho8, ho7, ho6, ho5]; simp [u4, u3, u2, ho1], ?_, ?_, ?_⟩
  · rw [hr9, hu8_dst, hu8_J]; unfold bitGate outBase; omega
  · intro q hqd hq
    have hqt0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    rw [hq9 q hqd hqt0, hu8_oth q hqd hq]
  · have hu4m : u4.maxReg ≤ max s.maxReg (MPoly g0 o0 n) := by
      simp only [u4, u3, u2, Function.update_self, hr1, hLay.2.1] at hm1 ⊢; omega
    have h5d : u5.regs dst = g0 + 3 := by rw [hq5 dst hdt2 hdt0 (fun h => by subst h; simp [rT1] at hd_hi), hu4_dst]
    have h7d : u7.regs dst = g0 + 3 + m * bs n := by rw [hq7 dst hdt2 hdt0 (fun h => by subst h; simp [rT1] at hd_hi), hu6_dst]
    rw [hu4_M, hu4_BS] at hm5; rw [h5d, hr5, hu4_M, hu4_BS] at hm6
    rw [hu6_I, hu6_N] at hm7; rw [h7d, hr7, hu6_I, hu6_N] at hm8
    rw [hu8_dst, hu8_J] at hm9
    omega

private lemma stComputeRowBase_exec (N : Machine) (g0 o0 n : ℕ) (dst rM rI : RegIdx)
    (hd_lo : 31 ≤ dst.1) (hd_hi : dst.1 < 36)
    (hM_lt : rM.1 < 31) (hI_lt : rI.1 < 31)
    (s : AbsState 40 N) (hLay : LayoutOk g0 o0 n s)
    (hm : s.regs rM < numBlocks o0 n) (hi : s.regs rI ≤ n) :
    ∃ s', Exec N n (stComputeRowBase dst rM rI) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = rowBase g0 o0 n (s.regs rM) (s.regs rI) ∧
      (∀ q : RegIdx, q ≠ dst → q.1 < 36 → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (MPoly g0 o0 n) := by
  have hdBB : dst ≠ rBlocksB := fun h => by subst h; simp [rBlocksB] at hd_lo
  have hdt0 : dst ≠ rT0 := fun h => by subst h; simp [rT0] at hd_hi
  have hdt2 : dst ≠ rT2 := fun h => by subst h; simp [rT2] at hd_hi
  have hM36 : rM ≠ rT0 := fun h => by subst h; simp [rT0] at hM_lt
  have hM37 : rM ≠ rT1 := fun h => by subst h; simp [rT1] at hM_lt
  have hM38 : rM ≠ rT2 := fun h => by subst h; simp [rT2] at hM_lt
  have hI36 : rI ≠ rT0 := fun h => by subst h; simp [rT0] at hI_lt
  have hI37 : rI ≠ rT1 := fun h => by subst h; simp [rT1] at hI_lt
  have hI38 : rI ≠ rT2 := fun h => by subst h; simp [rT2] at hI_lt
  set m := s.regs rM; set i := s.regs rI
  have hN2pos : 1 ≤ N2 n := pow2Ceil_pos' n
  have hrow_le_blk : i * rowStride n ≤ blockStride n := by
    have h1 : i * rowStride n ≤ n * rowStride n := Nat.mul_le_mul_right _ hi
    unfold blockStride; omega
  have hrb_le_nv : rowBase g0 o0 n m i ≤ notValidBase g0 o0 n := by
    have h1 : (m + 1) * blockStride n ≤ numBlocks o0 n * blockStride n := Nat.mul_le_mul_right _ hm
    rw [Nat.add_mul, one_mul] at h1
    unfold rowBase notValidBase; omega
  have hnv_le_tot : notValidBase g0 o0 n ≤ totalGates g0 o0 n := by
    unfold totalGates muxBase firstBase anyBase; omega
  have hMP_all : rowBase g0 o0 n m i ≤ MPoly g0 o0 n ∧ m ≤ MPoly g0 o0 n ∧ i ≤ MPoly g0 o0 n := by
    have hm_le : m ≤ o0 := hm.le.trans (Nat.div_le_self o0 (bs n))
    unfold MPoly; omega
  obtain ⟨u1, e1, hs1, ho1, hr1, _, _, hq1, hm1⟩ := stCopy_exec N n dst rBlocksB rT0 hdBB hdt0 (by decide) s
  have hu1_M : u1.regs rM = m := hq1 rM (fun h => by subst h; omega) hM36
  have hu1_Blk : u1.regs rBlkStr = blockStride n := (hq1 rBlkStr (fun h => by subst h; simp [rBlkStr] at hd_lo) (by decide)).trans hLay.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨u2, e2, hs2, ho2, hr2, hq2, hm2⟩ :=
    stMul_exec N n rT2 rM rBlkStr rT0 rT1 hM38.symm (by decide) (by decide) (by decide) hM36 hM37 (by decide) (by decide) (by decide) u1
  obtain ⟨u3, e3, hs3, ho3, hr3, _, _, hq3, hm3⟩ := stAddTo_exec N n dst rT2 rT0 hdt2 hdt0 (by decide) u2
  have hu3_oth : ∀ q : RegIdx, q ≠ dst → q.1 < 36 → u3.regs q = s.regs q := fun q hqd hq => by
    have hqt0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    have hqt1 : q ≠ rT1 := fun h => by subst h; simp [rT1] at hq
    have hqt2 : q ≠ rT2 := fun h => by subst h; simp [rT2] at hq
    rw [hq3 q hqd hqt0, hq2 q hqt2 hqt0 hqt1, hq1 q hqd hqt0]
  have hu2_dst : u2.regs dst = blocksBase g0 o0 := by
    rw [hq2 dst hdt2 hdt0 (fun h => by subst h; simp [rT1] at hd_hi), hr1, hLay.2.2.2.2.2.2.2.2.2.2.2.1]
  have hu3_dst : u3.regs dst = blocksBase g0 o0 + m * blockStride n := by rw [hr3, hu2_dst, hr2, hu1_M, hu1_Blk]
  have hu3_I : u3.regs rI = i := hu3_oth rI (fun h => by subst h; omega) (by omega)
  have hu3_Row : u3.regs rRowStr = rowStride n := (hu3_oth rRowStr (fun h => by subst h; simp [rRowStr] at hd_lo) (by decide)).trans hLay.2.2.2.2.2.2.2.2.2.1
  obtain ⟨u4, e4, hs4, ho4, hr4, hq4, hm4⟩ :=
    stMul_exec N n rT2 rI rRowStr rT0 rT1 hI38.symm (by decide) (by decide) (by decide) hI36 hI37 (by decide) (by decide) (by decide) u3
  obtain ⟨u5, e5, hs5, ho5, hr5, _, _, hq5, hm5⟩ := stAddTo_exec N n dst rT2 rT0 hdt2 hdt0 (by decide) u4
  have hu4_dst : u4.regs dst = blocksBase g0 o0 + m * blockStride n := by
    rw [hq4 dst hdt2 hdt0 (fun h => by subst h; simp [rT1] at hd_hi), hu3_dst]
  refine ⟨u5, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 e5))),
    ((hs1.trans hs2).trans (hs3.trans hs4)).trans hs5,
    by rw [ho5, ho4, ho3, ho2, ho1], ?_, ?_, ?_⟩
  · rw [hr5, hu4_dst, hr4, hu3_I, hu3_Row]; rfl
  · intro q hqd hq
    have hqt0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    have hqt1 : q ≠ rT1 := fun h => by subst h; simp [rT1] at hq
    have hqt2 : q ≠ rT2 := fun h => by subst h; simp [rT2] at hq
    rw [hq5 q hqd hqt0, hq4 q hqt2 hqt0 hqt1, hu3_oth q hqd hq]
  · rw [hLay.2.2.2.2.2.2.2.2.2.2.2.1] at hm1
    rw [hu1_M, hu1_Blk] at hm2; rw [hu2_dst, hr2, hu1_M, hu1_Blk] at hm3
    rw [hu3_I, hu3_Row] at hm4; rw [hu4_dst, hr4, hu3_I, hu3_Row] at hm5
    unfold rowBase at hMP_all; omega

private lemma stComputeBlockAndBase_exec (N : Machine) (g0 o0 n : ℕ) (dst rM : RegIdx)
    (hd_lo : 31 ≤ dst.1) (hd_hi : dst.1 < 36) (hM_lt : rM.1 < 31)
    (s : AbsState 40 N) (hLay : LayoutOk g0 o0 n s) (hm : s.regs rM < numBlocks o0 n) :
    ∃ s', Exec N n (stComputeBlockAndBase dst rM) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = blockAndBase g0 o0 n (s.regs rM) ∧
      (∀ q : RegIdx, q ≠ dst → q.1 < 36 → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (MPoly g0 o0 n) := by
  obtain ⟨s', hex, hsim, hout, hdst, hoth, hmx⟩ :=
    stComputeRowBase_exec N g0 o0 n dst rM rN hd_lo hd_hi hM_lt (by decide) s hLay hm (by rw [hLay.1])
  exact ⟨s', hex, hsim, hout, by rw [hdst, hLay.1]; rfl, hoth, hmx⟩

private lemma stComputeBlockValid_exec (N : Machine) (g0 o0 n : ℕ) (dst rM : RegIdx)
    (hd_lo : 31 ≤ dst.1) (hd_hi : dst.1 < 36) (hM_lt : rM.1 < 31)
    (s : AbsState 40 N) (hLay : LayoutOk g0 o0 n s) (hm : s.regs rM < numBlocks o0 n) :
    ∃ s', Exec N n (stComputeBlockValid dst rM) s s' ∧ SameSim s s' ∧ s'.out = s.out ∧
      s'.regs dst = blockValidGate g0 o0 n (s.regs rM) ∧
      (∀ q : RegIdx, q ≠ dst → q.1 < 36 → s'.regs q = s.regs q) ∧
      s'.maxReg ≤ max s.maxReg (MPoly g0 o0 n) := by
  have hdN2 : dst ≠ rN2 := fun h => by subst h; simp [rN2] at hd_lo
  have hdt0 : dst ≠ rT0 := fun h => by subst h; simp [rT0] at hd_hi
  have hN2pos : 1 ≤ N2 n := pow2Ceil_pos' n
  obtain ⟨u1, e1, hs1, ho1, hr1, hq1, hm1⟩ := stComputeBlockAndBase_exec N g0 o0 n dst rM hd_lo hd_hi hM_lt s hLay hm
  have h1N2 : u1.regs rN2 = N2 n := (hq1 rN2 hdN2.symm (by decide)).trans hLay.2.2.2.1
  obtain ⟨u2, e2, hs2, ho2, hr2, _, _, hq2, hm2⟩ := stAddTo_exec N n dst rN2 rT0 hdN2 hdt0 (by decide) u1
  have h2N2 : u2.regs rN2 = N2 n := (hq2 rN2 hdN2.symm (by decide)).trans h1N2
  obtain ⟨u3, e3, hs3, ho3, hr3, _, _, hq3, hm3⟩ := stAddTo_exec N n dst rN2 rT0 hdN2 hdt0 (by decide) u2
  have e4 := Exec.dec (n := n) dst u3
  set u4 : AbsState 40 N := { u3 with regs := Function.update u3.regs dst (u3.regs dst - 1) }
  have e5 := Exec.dec (n := n) dst u4
  set u5 : AbsState 40 N := { u4 with regs := Function.update u4.regs dst (u4.regs dst - 1) }
  have hbound : blockAndBase g0 o0 n (s.regs rM) + 2 * N2 n ≤ MPoly g0 o0 n := by
    have h1 : (s.regs rM + 1) * blockStride n ≤ numBlocks o0 n * blockStride n := Nat.mul_le_mul_right _ hm
    rw [Nat.add_mul, one_mul] at h1
    have h2 : notValidBase g0 o0 n ≤ totalGates g0 o0 n := by unfold totalGates muxBase firstBase anyBase; omega
    unfold MPoly notValidBase blockAndBase blockStride at *; omega
  refine ⟨u5, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 e5))),
    (hs1.trans hs2).trans hs3, by simp [u5, u4, ho3, ho2, ho1], ?_, ?_, ?_⟩
  · simp only [u5, u4, Function.update_self, hr3, hr2, hr1, h1N2, h2N2]; unfold blockValidGate; omega
  · intro q hqd hq
    have hqt0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    simp only [u5, u4, Function.update_of_ne hqd]
    rw [hq3 q hqd hqt0, hq2 q hqd hqt0, hq1 q hqd hq]
  · simp only [u5, u4]; rw [hr1, h1N2] at hm2; rw [hr2, hr1, h1N2, h2N2] at hm3; omega

private lemma stEmitRowGates_exec (N : Machine) (g0 o0 n : ℕ) (s : AbsState 40 N)
    (hLay : LayoutOk g0 o0 n s) (hm : s.regs rLoop1 < numBlocks o0 n) (hi : s.regs rLoop2 < n) :
    ∃ s', Exec N n stEmitRowGates s s' ∧ SameSim s s' ∧
      s'.out = s.out ++ (rowGates g0 o0 n (s.regs rLoop1) (s.regs rLoop2)).flatMap encodeGate ∧
      RegsEqBelow 27 s s' ∧
      s'.maxReg ≤ max s.maxReg (MPoly g0 o0 n) := by
  set m := s.regs rLoop1; set i := s.regs rLoop2
  have hN2pos : 1 ≤ N2 n := pow2Ceil_pos' n
  have hN2sq_pos : 1 ≤ N2 n * N2 n := Nat.mul_pos hN2pos hN2pos
  have hN2_le : N2 n ≤ 2 * n + 1 := pow2Ceil_le' n
  have hMP_basic : N2 n ≤ MPoly g0 o0 n ∧ n ≤ MPoly g0 o0 n ∧ g0 ≤ MPoly g0 o0 n ∧ 1 ≤ MPoly g0 o0 n := by
    unfold MPoly; omega
  have hrb_plus_rs : rowBase g0 o0 n m i + rowStride n ≤ totalGates g0 o0 n := by
    have h1 : (i + 1) * rowStride n ≤ n * rowStride n := Nat.mul_le_mul_right _ hi
    have h2 : (m + 1) * blockStride n ≤ numBlocks o0 n * blockStride n := Nat.mul_le_mul_right _ hm
    have h3 : n * rowStride n ≤ blockStride n := by unfold blockStride; omega
    rw [Nat.add_mul, one_mul] at h1 h2
    unfold totalGates muxBase firstBase anyBase notValidBase rowBase; omega
  have hMP_row : rowBase g0 o0 n m i + rowStride n + 2 ≤ MPoly g0 o0 n := by unfold MPoly; omega
  -- 1. N2 leaves for rowHas1
  obtain ⟨u1, e1, hs1, ho1, heq1, hm1⟩ :=
    stForRange_exec N n rLoop3 rN2 rRem3 rT0
      (stSeqs [stCmpLt rCond rLoop3 rN rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stComputeBitGate rArgA rLoop1 rLoop2 rLoop3, stEmitOr rArgA rG0 rT0])])
      27 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun j => encodeGate (if j < n then Gate.or (bitGate g0 n m i j) (cF g0) else Gate.const false))
      (MPoly g0 o0 n) s (fun j st hj hst3 hsteq => by
        have hstLay : LayoutOk g0 o0 n st := LayoutOk_of_eq hLay (hsteq.mono (by omega))
        have hstM : st.regs rLoop1 = m := hsteq rLoop1 (by decide)
        have hstI : st.regs rLoop2 = i := hsteq rLoop2 (by decide)
        obtain ⟨v1, ev1, hsv1, hov1, hv1c, hv1o, hv1m⟩ :=
          stCmpLt_exec N n rCond rLoop3 rN rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st
        have hv1eq : RegsEqBelow 31 st v1 := fun q hq =>
          hv1o q (fun h => by subst h; simp [rCond] at hq) (fun h => by subst h; simp [rT0] at hq) (fun h => by subst h; simp [rT1] at hq)
        have hv1Lay : LayoutOk g0 o0 n v1 := LayoutOk_of_eq hstLay (hv1eq.mono (by omega))
        rw [hst3, hstLay.1] at hv1c hv1m
        rw [hLay.2.2.2.1] at hj
        by_cases hjn : j < n
        · have hnz : v1.regs rCond ≠ 0 := by rw [hv1c, if_pos hjn]; decide
          obtain ⟨v2, ev2, hsv2, hov2, hv2a, hv2o, hv2m⟩ :=
            stComputeBitGate_exec N g0 o0 n rArgA rLoop1 rLoop2 rLoop3 (by decide) (by decide) (by decide) (by decide) (by decide)
              v1 hv1Lay (by rw [hv1eq rLoop1 (by decide), hstM]; exact hm)
              (by rw [hv1eq rLoop2 (by decide), hstI]; exact hi) (by rw [hv1eq rLoop3 (by decide), hst3]; exact hjn)
          obtain ⟨v3, ev3, hsv3, hov3, hv3o, hv3m⟩ := stEmitOr_exec N n rArgA rG0 rT0 (by decide) (by decide) v2
          have hv2g0 : v2.regs rG0 = g0 := (hv2o rG0 (by decide) (by decide)).trans hv1Lay.2.1
          have hv2a' : v2.regs rArgA = bitGate g0 n m i j := by
            rw [hv2a, hv1eq rLoop1 (by decide), hv1eq rLoop2 (by decide), hv1eq rLoop3 (by decide), hstM, hstI, hst3]
          have hv3eq31 : RegsEqBelow 31 st v3 := fun q hq => by
            rw [hv3o q (fun h => by subst h; simp [rT0] at hq), hv2o q (fun h => by subst h; simp [rArgA] at hq) (by omega), hv1eq q hq]
          have hbg_le : bitGate g0 n m i j ≤ MPoly g0 o0 n := by
            have h1 : (m + 1) * bs n ≤ o0 := (Nat.mul_le_mul_right _ hm).trans (Nat.div_mul_le_self o0 (bs n))
            have h2 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul, one_mul] at h1 h2
            unfold MPoly bitGate outBase bs at *; omega
          refine ⟨v3, Exec.seq ev1 (Exec.ifZero_false hnz (Exec.seq ev2 ev3)),
            (hsv1.trans hsv2).trans hsv3, ?_, hv3eq31.mono (by omega),
            (hv3eq31 rLoop3 (by decide)).trans hst3, hv3eq31 rRem3 (by decide), by rw [hv2a', hv2g0] at hv3m; omega⟩
          rw [hov3, hov2, hov1, hv2a', hv2g0, if_pos hjn]; rfl
        · have hz : v1.regs rCond = 0 := by rw [hv1c, if_neg hjn]
          obtain ⟨v2, ev2, hsv2, hov2, hv2r, hv2m⟩ := stEmitConst_exec N n false v1
          have hv2eq31 : RegsEqBelow 31 st v2 := fun q hq => by rw [hv2r, hv1eq q hq]
          refine ⟨v2, Exec.seq ev1 (Exec.ifZero_true hz ev2), hsv1.trans hsv2,
            by rw [hov2, hov1, if_neg hjn], hv2eq31.mono (by omega),
            (hv2eq31 rLoop3 (by decide)).trans hst3, hv2eq31 rRem3 (by decide), by omega⟩)
  have hu1Lay : LayoutOk g0 o0 n u1 := LayoutOk_of_eq hLay (heq1.mono (by omega))
  have hu1M : u1.regs rLoop1 = m := heq1 rLoop1 (by decide)
  have hu1I : u1.regs rLoop2 = i := heq1 rLoop2 (by decide)
  -- 2. flatTree OR for rowHas1
  obtain ⟨u2, e2, hs2, ho2, hu2a, hu2o, hm2⟩ :=
    stComputeRowBase_exec N g0 o0 n rArgA rLoop1 rLoop2 (by decide) (by decide) (by decide) (by decide) u1 hu1Lay (by rw [hu1M]; exact hm) (by rw [hu1I]; exact hi.le)
  have hu2a' : u2.regs rArgA = rowBase g0 o0 n m i := by rw [hu2a, hu1M, hu1I]
  have hu2eq : RegsEqBelow 27 u1 u2 := fun q hq => hu2o q (fun h => by subst h; simp [rArgA] at hq) (by omega)
  have hu2Lay : LayoutOk g0 o0 n u2 := LayoutOk_of_eq hu1Lay (hu2eq.mono (by omega))
  obtain ⟨u3, e3, hs3, ho3, heq3, hm3⟩ := stEmitFlatTree_exec N n true rArgA rN2 (by decide) (by decide) u2 (by rw [hu2Lay.2.2.2.1]; exact hN2pos)
  have hu3eq : RegsEqBelow 27 s u3 := (heq1.trans hu2eq).trans (heq3.mono (by omega))
  have hu3Lay : LayoutOk g0 o0 n u3 := LayoutOk_of_eq hLay (hu3eq.mono (by omega))
  -- 3. N2 * N2 leaves for rowHas2
  obtain ⟨u4, e4, hs4, ho4, heq4, hm4⟩ :=
    stForRange_exec N n rLoop3 rN2 rRem3 rT0
      (stForRange rLoop4 rN2 rRem4 rT0 (stSeqs [stCmpLt rCond rLoop3 rN rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stCmpLt rCond rLoop4 rN rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stCmpNe rCond rLoop3 rLoop4 rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stComputeBitGate rArgA rLoop1 rLoop2 rLoop3, stComputeBitGate rArgB rLoop1 rLoop2 rLoop4, stEmitAnd rArgA rArgB rT0])])])]))
      27 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun j1 => (List.range (N2 n)).flatMap fun j2 =>
        encodeGate (if j1 < n ∧ j2 < n ∧ j1 ≠ j2 then Gate.and (bitGate g0 n m i j1) (bitGate g0 n m i j2) else Gate.const false))
      (MPoly g0 o0 n) u3 (fun j1 st1 hj1 hst1_3 hst1eq => by
        have hst1Lay : LayoutOk g0 o0 n st1 := LayoutOk_of_eq hu3Lay (hst1eq.mono (by omega))
        have hst1M : st1.regs rLoop1 = m := (hst1eq rLoop1 (by decide)).trans (hu3eq rLoop1 (by decide))
        have hst1I : st1.regs rLoop2 = i := (hst1eq rLoop2 (by decide)).trans (hu3eq rLoop2 (by decide))
        obtain ⟨w, ew, hsw, how, hweq29, hwm⟩ :=
          stForRange_exec N n rLoop4 rN2 rRem4 rT0
            (stSeqs [stCmpLt rCond rLoop3 rN rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stCmpLt rCond rLoop4 rN rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stCmpNe rCond rLoop3 rLoop4 rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stComputeBitGate rArgA rLoop1 rLoop2 rLoop3, stComputeBitGate rArgB rLoop1 rLoop2 rLoop4, stEmitAnd rArgA rArgB rT0])])])])
            29 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
            (fun j2 => encodeGate (if j1 < n ∧ j2 < n ∧ j1 ≠ j2 then Gate.and (bitGate g0 n m i j1) (bitGate g0 n m i j2) else Gate.const false))
            (MPoly g0 o0 n) st1 (fun j2 st2 hj2 hst2_4 hst2eq => by
              have hst2Lay : LayoutOk g0 o0 n st2 := LayoutOk_of_eq hst1Lay (hst2eq.mono (by omega))
              have hst2M : st2.regs rLoop1 = m := (hst2eq rLoop1 (by decide)).trans hst1M
              have hst2I : st2.regs rLoop2 = i := (hst2eq rLoop2 (by decide)).trans hst1I
              have hst2_3 : st2.regs rLoop3 = j1 := (hst2eq rLoop3 (by decide)).trans hst1_3
              rw [hu3Lay.2.2.2.1] at hj1; rw [hst1Lay.2.2.2.1] at hj2
              obtain ⟨v1, ev1, hsv1, hov1, hv1c, hv1o, hv1m⟩ :=
                stCmpLt_exec N n rCond rLoop3 rN rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st2
              have hv1eq : RegsEqBelow 31 st2 v1 := fun q hq =>
                hv1o q (fun h => by subst h; simp [rCond] at hq) (fun h => by subst h; simp [rT0] at hq) (fun h => by subst h; simp [rT1] at hq)
              rw [hst2_3, hst2Lay.1] at hv1c hv1m
              by_cases hj1n : j1 < n
              · have hnz1 : v1.regs rCond ≠ 0 := by rw [hv1c, if_pos hj1n]; decide
                have hv1Lay : LayoutOk g0 o0 n v1 := LayoutOk_of_eq hst2Lay (hv1eq.mono (by omega))
                obtain ⟨v2, ev2, hsv2, hov2, hv2c, hv2o, hv2m⟩ :=
                  stCmpLt_exec N n rCond rLoop4 rN rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v1
                have hv2eq : RegsEqBelow 31 st2 v2 := hv1eq.trans (fun q hq =>
                  hv2o q (fun h => by subst h; simp [rCond] at hq) (fun h => by subst h; simp [rT0] at hq) (fun h => by subst h; simp [rT1] at hq))
                rw [hv1eq rLoop4 (by decide), hst2_4, hv1Lay.1] at hv2c hv2m
                by_cases hj2n : j2 < n
                · have hnz2 : v2.regs rCond ≠ 0 := by rw [hv2c, if_pos hj2n]; decide
                  have hv2Lay : LayoutOk g0 o0 n v2 := LayoutOk_of_eq hst2Lay (hv2eq.mono (by omega))
                  obtain ⟨v3, ev3, hsv3, hov3, hv3c, hv3o, hv3m⟩ :=
                    stCmpNe_exec N n rCond rLoop3 rLoop4 rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v2
                  have hv3eq : RegsEqBelow 31 st2 v3 := hv2eq.trans (fun q hq =>
                    hv3o q (fun h => by subst h; simp [rCond] at hq) (fun h => by subst h; simp [rT0] at hq) (fun h => by subst h; simp [rT1] at hq))
                  rw [hv2eq rLoop3 (by decide), hst2_3, hv2eq rLoop4 (by decide), hst2_4] at hv3c hv3m
                  by_cases hne12 : j1 ≠ j2
                  · have hnz3 : v3.regs rCond ≠ 0 := by rw [hv3c, if_pos hne12]; decide
                    have hv3Lay : LayoutOk g0 o0 n v3 := LayoutOk_of_eq hst2Lay (hv3eq.mono (by omega))
                    obtain ⟨v4, ev4, hsv4, hov4, hv4a, hv4o, hv4m⟩ :=
                      stComputeBitGate_exec N g0 o0 n rArgA rLoop1 rLoop2 rLoop3 (by decide) (by decide) (by decide) (by decide) (by decide)
                        v3 hv3Lay (by rw [hv3eq rLoop1 (by decide), hst2M]; exact hm)
                        (by rw [hv3eq rLoop2 (by decide), hst2I]; exact hi) (by rw [hv3eq rLoop3 (by decide), hst2_3]; exact hj1n)
                    have hv4eq : RegsEqBelow 31 st2 v4 := hv3eq.trans (fun q hq => hv4o q (fun h => by subst h; simp [rArgA] at hq) (by omega))
                    have hv4Lay : LayoutOk g0 o0 n v4 := LayoutOk_of_eq hst2Lay (hv4eq.mono (by omega))
                    obtain ⟨v5, ev5, hsv5, hov5, hv5b, hv5o, hv5m⟩ :=
                      stComputeBitGate_exec N g0 o0 n rArgB rLoop1 rLoop2 rLoop4 (by decide) (by decide) (by decide) (by decide) (by decide)
                        v4 hv4Lay (by rw [hv4eq rLoop1 (by decide), hst2M]; exact hm)
                        (by rw [hv4eq rLoop2 (by decide), hst2I]; exact hi) (by rw [hv4eq rLoop4 (by decide), hst2_4]; exact hj2n)
                    obtain ⟨v6, ev6, hsv6, hov6, hv6o, hv6m⟩ := stEmitAnd_exec N n rArgA rArgB rT0 (by decide) (by decide) v5
                    have hv5a : v5.regs rArgA = bitGate g0 n m i j1 := by
                      rw [hv5o rArgA (by decide) (by decide), hv4a, hv3eq rLoop1 (by decide), hv3eq rLoop2 (by decide), hv3eq rLoop3 (by decide), hst2M, hst2I, hst2_3]
                    have hv5b' : v5.regs rArgB = bitGate g0 n m i j2 := by
                      rw [hv5b, hv4eq rLoop1 (by decide), hv4eq rLoop2 (by decide), hv4eq rLoop4 (by decide), hst2M, hst2I, hst2_4]
                    have hv6eq : RegsEqBelow 31 st2 v6 := hv4eq.trans (fun q hq => by
                      rw [hv6o q (fun h => by subst h; simp [rT0] at hq), hv5o q (fun h => by subst h; simp [rArgB] at hq) (by omega)])
                    have hbg_le : bitGate g0 n m i j1 ≤ MPoly g0 o0 n ∧ bitGate g0 n m i j2 ≤ MPoly g0 o0 n := by
                      have h1 : (m + 1) * bs n ≤ o0 := (Nat.mul_le_mul_right _ hm).trans (Nat.div_mul_le_self o0 (bs n))
                      have h2 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi
                      rw [Nat.add_mul, one_mul] at h1 h2
                      unfold MPoly bitGate outBase bs at *; omega
                    refine ⟨v6, Exec.seq ev1 (Exec.ifZero_false hnz1 (Exec.seq ev2 (Exec.ifZero_false hnz2
                        (Exec.seq ev3 (Exec.ifZero_false hnz3 (Exec.seq ev4 (Exec.seq ev5 ev6))))))),
                      ((hsv1.trans hsv2).trans (hsv3.trans hsv4)).trans (hsv5.trans hsv6),
                      by rw [hov6, hov5, hov4, hov3, hov2, hov1, hv5a, hv5b', if_pos ⟨hj1n, hj2n, hne12⟩],
                      hv6eq.mono (by omega), (hv6eq rLoop4 (by decide)).trans hst2_4, hv6eq rRem4 (by decide),
                      by rw [hv5a, hv5b'] at hv6m; omega⟩
                  · have hz3 : v3.regs rCond = 0 := by rw [hv3c, if_neg hne12]
                    obtain ⟨v4, ev4, hsv4, hov4, hv4r, hv4m⟩ := stEmitConst_exec N n false v3
                    have hv4eq : RegsEqBelow 31 st2 v4 := fun q hq => by rw [hv4r, hv3eq q hq]
                    refine ⟨v4, Exec.seq ev1 (Exec.ifZero_false hnz1 (Exec.seq ev2 (Exec.ifZero_false hnz2
                        (Exec.seq ev3 (Exec.ifZero_true hz3 ev4))))),
                      ((hsv1.trans hsv2).trans hsv3).trans hsv4,
                      by rw [hov4, hov3, hov2, hov1, if_neg (fun h => hne12 h.2.2)],
                      hv4eq.mono (by omega), (hv4eq rLoop4 (by decide)).trans hst2_4, hv4eq rRem4 (by decide), by omega⟩
                · have hz2 : v2.regs rCond = 0 := by rw [hv2c, if_neg hj2n]
                  obtain ⟨v3, ev3, hsv3, hov3, hv3r, hv3m⟩ := stEmitConst_exec N n false v2
                  have hv3eq : RegsEqBelow 31 st2 v3 := fun q hq => by rw [hv3r, hv2eq q hq]
                  refine ⟨v3, Exec.seq ev1 (Exec.ifZero_false hnz1 (Exec.seq ev2 (Exec.ifZero_true hz2 ev3))),
                    (hsv1.trans hsv2).trans hsv3, by rw [hov3, hov2, hov1, if_neg (fun h => hj2n h.2.1)],
                    hv3eq.mono (by omega), (hv3eq rLoop4 (by decide)).trans hst2_4, hv3eq rRem4 (by decide), by omega⟩
              · have hz1 : v1.regs rCond = 0 := by rw [hv1c, if_neg hj1n]
                obtain ⟨v2, ev2, hsv2, hov2, hv2r, hv2m⟩ := stEmitConst_exec N n false v1
                have hv2eq : RegsEqBelow 31 st2 v2 := fun q hq => by rw [hv2r, hv1eq q hq]
                refine ⟨v2, Exec.seq ev1 (Exec.ifZero_true hz1 ev2), hsv1.trans hsv2,
                  by rw [hov2, hov1, if_neg (fun h => hj1n h.1)],
                  hv2eq.mono (by omega), (hv2eq rLoop4 (by decide)).trans hst2_4, hv2eq rRem4 (by decide), by omega⟩)
        refine ⟨w, ew, hsw, by rw [how, hst1Lay.2.2.2.1], hweq29.mono (by omega),
          (hweq29 rLoop3 (by decide)).trans hst1_3, hweq29 rRem3 (by decide),
          by rw [hst1Lay.2.2.2.1] at hwm; omega⟩)
  have hu4eq : RegsEqBelow 27 s u4 := hu3eq.trans heq4
  have hu4Lay : LayoutOk g0 o0 n u4 := LayoutOk_of_eq hLay (hu4eq.mono (by omega))
  -- 4. flatTree OR for rowHas2
  obtain ⟨u5, e5, hs5, ho5, hu5a, hu5o, hm5⟩ :=
    stComputeRowBase_exec N g0 o0 n rArgA rLoop1 rLoop2 (by decide) (by decide) (by decide) (by decide)
      u4 hu4Lay (by rw [hu4eq rLoop1 (by decide)]; exact hm) (by rw [hu4eq rLoop2 (by decide)]; exact hi.le)
  have hu5a' : u5.regs rArgA = rowBase g0 o0 n m i := by rw [hu5a, hu4eq rLoop1 (by decide), hu4eq rLoop2 (by decide)]
  have hu5eq : RegsEqBelow 27 s u5 := hu4eq.trans (fun q hq => hu5o q (fun h => by subst h; simp [rArgA] at hq) (by omega))
  have hu5Lay : LayoutOk g0 o0 n u5 := LayoutOk_of_eq hLay (hu5eq.mono (by omega))
  obtain ⟨u6, e6, hs6, ho6, hu6a, _, _, hu6o, hm6⟩ := stAddTo_exec N n rArgA rN2 rT0 (by decide) (by decide) (by decide) u5
  have hu6N2 : u6.regs rN2 = N2 n := (hu6o rN2 (by decide) (by decide)).trans hu5Lay.2.2.2.1
  obtain ⟨u7, e7, hs7, ho7, hu7a, _, _, hu7o, hm7⟩ := stAddTo_exec N n rArgA rN2 rT0 (by decide) (by decide) (by decide) u6
  have e8 := Exec.dec (n := n) rArgA u7
  set u8 : AbsState 40 N := { u7 with regs := Function.update u7.regs rArgA (u7.regs rArgA - 1) }
  have hu8a : u8.regs rArgA = rowHas2Base g0 o0 n m i := by
    simp only [u8, Function.update_self, hu7a, hu6a, hu5a', hu5Lay.2.2.2.1, hu6N2]
    unfold rowHas2Base rowHas1Len; omega
  have hu8eq : RegsEqBelow 27 s u8 := hu5eq.trans (fun q hq => by
    have hqA : q ≠ rArgA := fun h => by subst h; simp [rArgA] at hq
    have hqT : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    simp only [u8, Function.update_of_ne hqA]
    rw [hu7o q hqA hqT, hu6o q hqA hqT])
  have hu8Lay : LayoutOk g0 o0 n u8 := LayoutOk_of_eq hLay (hu8eq.mono (by omega))
  obtain ⟨u9, e9, hs9, ho9, heq9, hm9⟩ :=
    stEmitFlatTree_exec N n true rArgA rN2Sq (by decide) (by decide) u8 (by rw [hu8Lay.2.2.2.2.1]; exact hN2sq_pos)
  have hu9eq : RegsEqBelow 27 s u9 := hu8eq.trans (heq9.mono (by omega))
  have hu9Lay : LayoutOk g0 o0 n u9 := LayoutOk_of_eq hLay (hu9eq.mono (by omega))
  have hu9a : u9.regs rArgA = rowHas2Base g0 o0 n m i := (heq9 rArgA (by decide)).trans hu8a
  -- 5. not (rowHas2Root)
  obtain ⟨u10, e10, hs10, ho10, hu10b, _, _, hu10o, hm10⟩ := stCopy_exec N n rArgB rArgA rT0 (by decide) (by decide) (by decide) u9
  have hu10N2Sq : u10.regs rN2Sq = N2 n * N2 n := (hu10o rN2Sq (by decide) (by decide)).trans hu9Lay.2.2.2.2.1
  obtain ⟨u11, e11, hs11, ho11, hu11b, _, _, hu11o, hm11⟩ := stAddTo_exec N n rArgB rN2Sq rT0 (by decide) (by decide) (by decide) u10
  have hu11N2Sq : u11.regs rN2Sq = N2 n * N2 n := (hu11o rN2Sq (by decide) (by decide)).trans hu10N2Sq
  obtain ⟨u12, e12, hs12, ho12, hu12b, _, _, hu12o, hm12⟩ := stAddTo_exec N n rArgB rN2Sq rT0 (by decide) (by decide) (by decide) u11
  have e13 := Exec.dec (n := n) rArgB u12
  set u13 : AbsState 40 N := { u12 with regs := Function.update u12.regs rArgB (u12.regs rArgB - 1) }
  have e14 := Exec.dec (n := n) rArgB u13
  set u14 : AbsState 40 N := { u13 with regs := Function.update u13.regs rArgB (u13.regs rArgB - 1) }
  have hu14b : u14.regs rArgB = rowHas2Root g0 o0 n m i := by
    simp only [u14, u13, Function.update_self, hu12b, hu11b, hu10b, hu9a, hu10N2Sq, hu11N2Sq]
    unfold rowHas2Root; omega
  have hu14a : u14.regs rArgA = rowHas2Base g0 o0 n m i := by
    simp only [u14, u13, Function.update_of_ne (show rArgA ≠ rArgB by decide)]
    rw [hu12o rArgA (by decide) (by decide), hu11o rArgA (by decide) (by decide), hu10o rArgA (by decide) (by decide), hu9a]
  obtain ⟨u15, e15, hs15, ho15, hu15o, hm15⟩ := stEmitNot_exec N n rArgB rT0 (by decide) u14
  -- 6. and (rowHas1Root) (rowNotHas2Gate)
  have e16 := Exec.dec (n := n) rArgA u15
  set u16 : AbsState 40 N := { u15 with regs := Function.update u15.regs rArgA (u15.regs rArgA - 1) }
  have e17 := Exec.inc (n := n) rArgB u16
  set u17 : AbsState 40 N := { u16 with regs := Function.update u16.regs rArgB (u16.regs rArgB + 1), maxReg := max u16.maxReg (u16.regs rArgB + 1) }
  have hu17a : u17.regs rArgA = rowHas1Root g0 o0 n m i := by
    simp only [u17, u16, Function.update_of_ne (show rArgA ≠ rArgB by decide), Function.update_self,
      hu15o rArgA (by decide), hu14a]
    unfold rowHas1Root rowHas2Base rowHas1Len; omega
  have hu17b : u17.regs rArgB = rowNotHas2Gate g0 o0 n m i := by
    simp only [u17, u16, Function.update_self, Function.update_of_ne (show rArgB ≠ rArgA by decide),
      hu15o rArgB (by decide), hu14b]
    unfold rowNotHas2Gate rowHas2Root rowHas2Len; omega
  obtain ⟨u18, e18, hs18, ho18, hu18o, hm18⟩ := stEmitAnd_exec N n rArgA rArgB rT0 (by decide) (by decide) u17
  refine ⟨u18, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5 (Exec.seq e6 (Exec.seq e7
    (Exec.seq e8 (Exec.seq e9 (Exec.seq e10 (Exec.seq e11 (Exec.seq e12 (Exec.seq e13 (Exec.seq e14
    (Exec.seq e15 (Exec.seq e16 (Exec.seq e17 e18)))))))))))))))),
    ((((hs1.trans hs2).trans (hs3.trans hs4)).trans ((hs5.trans hs6).trans (hs7.trans hs9))).trans
      ((hs10.trans hs11).trans (hs12.trans hs15))).trans hs18, ?_, ?_, ?_⟩
  · rw [ho18, hu17a, hu17b]; simp only [u17, u16]; rw [ho15, hu14b]; simp only [u14, u13, ho12, ho11, ho10]
    rw [ho9, hu8a, hu8Lay.2.2.2.2.1]; simp only [u8, ho7, ho6, ho5, ho4, ho3, ho2, ho1]
    rw [hu3Lay.2.2.2.1, hu2a', hu2Lay.2.2.2.1, hLay.2.2.2.1]
    simp only [rowGates, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_map, list_flatMap_flatMap, List.append_assoc]
  · intro q hq
    have hqA : q ≠ rArgA := fun h => by subst h; simp [rArgA] at hq
    have hqB : q ≠ rArgB := fun h => by subst h; simp [rArgB] at hq
    have hqT : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    rw [hu18o q hqT]; simp only [u17, u16, Function.update_of_ne hqB, Function.update_of_ne hqA]
    rw [hu15o q hqT]; simp only [u14, u13, Function.update_of_ne hqB]
    rw [hu12o q hqB hqT, hu11o q hqB hqT, hu10o q hqB hqT, hu9eq q hq]
  · clear e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
      hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs9 hs10 hs11 hs12 hs15 hs18
      ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho9 ho10 ho11 ho12 ho15 ho18
    set MP := MPoly g0 o0 n
    have hbound_rs : rowHas2Base g0 o0 n m i + 2 * (N2 n * N2 n) ≤ rowBase g0 o0 n m i + rowStride n := by
      unfold rowHas2Base rowStride rowHas1Len rowHas2Len; omega
    have hbound_h1 : rowBase g0 o0 n m i + 2 * N2 n ≤ rowBase g0 o0 n m i + rowStride n := by
      unfold rowStride rowHas1Len rowHas2Len; omega
    have hroots : rowHas1Root g0 o0 n m i ≤ rowBase g0 o0 n m i + rowStride n ∧
        rowHas2Root g0 o0 n m i + 1 ≤ rowBase g0 o0 n m i + rowStride n ∧
        rowNotHas2Gate g0 o0 n m i ≤ rowBase g0 o0 n m i + rowStride n := by
      unfold rowHas1Root rowHas2Root rowNotHas2Gate rowHas2Base rowStride rowHas1Len rowHas2Len; omega
    have h1m : u1.maxReg ≤ max s.maxReg MP := max_le_of_le hm1 (le_max_left _ _) (by rw [hLay.2.2.2.1]; omega)
    have h2m : u2.maxReg ≤ max s.maxReg MP := max_le_of_le hm2 h1m (le_refl MP)
    have h3m : u3.maxReg ≤ max s.maxReg MP := max_le_of_le hm3 h2m (by rw [hu2a', hu2Lay.2.2.2.1]; omega)
    have h4m : u4.maxReg ≤ max s.maxReg MP := max_le_of_le hm4 h3m (by rw [hu3Lay.2.2.2.1]; omega)
    have h5m : u5.maxReg ≤ max s.maxReg MP := max_le_of_le hm5 h4m (le_refl MP)
    have h6m : u6.maxReg ≤ max s.maxReg MP := max_le_of_le hm6 h5m (by rw [hu5a', hu5Lay.2.2.2.1]; omega)
    have h7m : u7.maxReg ≤ max s.maxReg MP := max_le_of_le hm7 h6m (by rw [hu6a, hu5a', hu5Lay.2.2.2.1, hu6N2]; omega)
    have h8m : u8.maxReg ≤ max s.maxReg MP := h7m
    have h9m : u9.maxReg ≤ max s.maxReg MP := max_le_of_le hm9 h8m (by rw [hu8a, hu8Lay.2.2.2.2.1]; omega)
    have h10m : u10.maxReg ≤ max s.maxReg MP := max_le_of_le hm10 h9m (by rw [hu9a]; omega)
    have h11m : u11.maxReg ≤ max s.maxReg MP := max_le_of_le hm11 h10m (by rw [hu10b, hu9a, hu10N2Sq]; omega)
    have h12m : u12.maxReg ≤ max s.maxReg MP := max_le_of_le hm12 h11m (by rw [hu11b, hu10b, hu9a, hu10N2Sq, hu11N2Sq]; omega)
    have h14m : u14.maxReg ≤ max s.maxReg MP := h12m
    have h15m : u15.maxReg ≤ max s.maxReg MP := max_le_of_le hm15 h14m (by rw [hu14b]; omega)
    have h17m : u17.maxReg ≤ max s.maxReg MP := by
      have : u17.maxReg = max u15.maxReg (rowHas2Root g0 o0 n m i + 1) := by
        simp only [u17, u16, Function.update_of_ne (show rArgB ≠ rArgA by decide), hu15o rArgB (by decide), hu14b]
      exact max_le_of_le this.le h15m (by omega)
    exact max_le_of_le hm18 h17m (by rw [hu17a, hu17b]; omega)

private lemma stEmitBlockGates_exec (N : Machine) (g0 o0 n : ℕ) (s : AbsState 40 N)
    (hLay : LayoutOk g0 o0 n s) (hm : s.regs rLoop1 < numBlocks o0 n) :
    ∃ s', Exec N n stEmitBlockGates s s' ∧ SameSim s s' ∧
      s'.out = s.out ++ (blockGates g0 o0 n (s.regs rLoop1)).flatMap encodeGate ∧
      RegsEqBelow 25 s s' ∧
      s'.maxReg ≤ max s.maxReg (MPoly g0 o0 n) := by
  set m := s.regs rLoop1
  have hN2pos : 1 ≤ N2 n := pow2Ceil_pos' n
  have hN2_le : N2 n ≤ 2 * n + 1 := pow2Ceil_le' n
  have hMP_basic : N2 n ≤ MPoly g0 o0 n ∧ n ≤ MPoly g0 o0 n ∧ g0 ≤ MPoly g0 o0 n ∧ 1 ≤ MPoly g0 o0 n := by
    unfold MPoly; omega
  have hba_bound : blockAndBase g0 o0 n m + 2 * N2 n ≤ MPoly g0 o0 n := by
    have h1 : (m + 1) * blockStride n ≤ numBlocks o0 n * blockStride n := Nat.mul_le_mul_right _ hm
    rw [Nat.add_mul, one_mul] at h1
    have hba : blockAndBase g0 o0 n m + (2 * N2 n - 1) = blocksBase g0 o0 + m * blockStride n + blockStride n := by
      unfold blockAndBase blockStride; omega
    unfold MPoly totalGates muxBase firstBase anyBase notValidBase; omega
  -- 1. All n rows
  obtain ⟨u1, e1, hs1, ho1, heq1, hm1⟩ :=
    stForRange_exec N n rLoop2 rN rRem2 rT0 stEmitRowGates 25 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun i => (rowGates g0 o0 n m i).flatMap encodeGate) (MPoly g0 o0 n) s
      (fun i st hi hst2 hsteq => by
        have hstLay : LayoutOk g0 o0 n st := LayoutOk_of_eq hLay (hsteq.mono (by omega))
        have hstM : st.regs rLoop1 = m := hsteq rLoop1 (by decide)
        rw [hLay.1] at hi
        obtain ⟨st', hex, hsim, hout, heq27, hmx⟩ := stEmitRowGates_exec N g0 o0 n st hstLay (by rw [hstM]; exact hm) (by rw [hst2]; exact hi)
        exact ⟨st', hex, hsim, by rw [hout, hstM, hst2], heq27.mono (by omega),
          (heq27 rLoop2 (by decide)).trans hst2, heq27 rRem2 (by decide), hmx⟩)
  have hu1Lay : LayoutOk g0 o0 n u1 := LayoutOk_of_eq hLay (heq1.mono (by omega))
  -- 2. N2 leaves for blockAnd
  obtain ⟨u2, e2, hs2, ho2, heq2, hm2⟩ :=
    stForRange_exec N n rLoop2 rN2 rRem2 rT0
      (stSeqs [stCmpLt rCond rLoop2 rN rT0 rT1, .ifZero rCond (stEmitConst true) (stSeqs [stComputeRowBase rArgA rLoop1 rLoop2, stAddTo rArgA rRowStr rT0, .dec rArgA, stEmitOr rArgA rG0 rT0])])
      25 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun i => encodeGate (if i < n then Gate.or (rowExact1Gate g0 o0 n m i) (cF g0) else Gate.const true))
      (MPoly g0 o0 n) u1 (fun i st hi hst2 hsteq => by
        have hstLay : LayoutOk g0 o0 n st := LayoutOk_of_eq hu1Lay (hsteq.mono (by omega))
        have hstM : st.regs rLoop1 = m := (hsteq rLoop1 (by decide)).trans (heq1 rLoop1 (by decide))
        rw [hu1Lay.2.2.2.1] at hi
        obtain ⟨v1, ev1, hsv1, hov1, hv1c, hv1o, hv1m⟩ :=
          stCmpLt_exec N n rCond rLoop2 rN rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st
        have hv1eq : RegsEqBelow 31 st v1 := fun q hq =>
          hv1o q (fun h => by subst h; simp [rCond] at hq) (fun h => by subst h; simp [rT0] at hq) (fun h => by subst h; simp [rT1] at hq)
        rw [hst2, hstLay.1] at hv1c hv1m
        by_cases hin : i < n
        · have hnz : v1.regs rCond ≠ 0 := by rw [hv1c, if_pos hin]; decide
          have hv1Lay : LayoutOk g0 o0 n v1 := LayoutOk_of_eq hstLay (hv1eq.mono (by omega))
          obtain ⟨v2, ev2, hsv2, hov2, hv2a, hv2o, hv2m⟩ :=
            stComputeRowBase_exec N g0 o0 n rArgA rLoop1 rLoop2 (by decide) (by decide) (by decide) (by decide)
              v1 hv1Lay (by rw [hv1eq rLoop1 (by decide), hstM]; exact hm) (by rw [hv1eq rLoop2 (by decide), hst2]; exact hin.le)
          have hv2a' : v2.regs rArgA = rowBase g0 o0 n m i := by
            rw [hv2a, hv1eq rLoop1 (by decide), hv1eq rLoop2 (by decide), hstM, hst2]
          have hv2rs : v2.regs rRowStr = rowStride n := (hv2o rRowStr (by decide) (by decide)).trans hv1Lay.2.2.2.2.2.2.2.2.2.1
          obtain ⟨v3, ev3, hsv3, hov3, hv3a, _, _, hv3o, hv3m⟩ := stAddTo_exec N n rArgA rRowStr rT0 (by decide) (by decide) (by decide) v2
          have ev4 := Exec.dec (n := n) rArgA v3
          set v4 : AbsState 40 N := { v3 with regs := Function.update v3.regs rArgA (v3.regs rArgA - 1) }
          have hv4a : v4.regs rArgA = rowExact1Gate g0 o0 n m i := by
            simp only [v4, Function.update_self, hv3a, hv2a', hv2rs]
            unfold rowExact1Gate rowHas2Base rowStride rowHas1Len rowHas2Len; omega
          have hv4g0 : v4.regs rG0 = g0 := by
            simp only [v4, Function.update_of_ne (show rG0 ≠ rArgA by decide)]
            rw [hv3o rG0 (by decide) (by decide), hv2o rG0 (by decide) (by decide), hv1Lay.2.1]
          obtain ⟨v5, ev5, hsv5, hov5, hv5o, hv5m⟩ := stEmitOr_exec N n rArgA rG0 rT0 (by decide) (by decide) v4
          have hv5eq : RegsEqBelow 31 st v5 := hv1eq.trans (fun q hq => by
            have hqA : q ≠ rArgA := fun h => by subst h; simp [rArgA] at hq
            have hqT : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
            rw [hv5o q hqT]; simp only [v4, Function.update_of_ne hqA]
            rw [hv3o q hqA hqT, hv2o q hqA (by omega)])
          have hre_le : rowBase g0 o0 n m i + rowStride n ≤ MPoly g0 o0 n := by
            have h1 : (i + 1) * rowStride n ≤ n * rowStride n := Nat.mul_le_mul_right _ hin
            rw [Nat.add_mul, one_mul] at h1
            unfold rowBase blockAndBase at *; omega
          refine ⟨v5, Exec.seq ev1 (Exec.ifZero_false hnz (Exec.seq ev2 (Exec.seq ev3 (Exec.seq ev4 ev5)))),
            ((hsv1.trans hsv2).trans hsv3).trans hsv5,
            by rw [hov5, hv4a, hv4g0]; simp only [v4, hov3, hov2, hov1, cF, if_pos hin],
            hv5eq.mono (by omega), (hv5eq rLoop2 (by decide)).trans hst2, hv5eq rRem2 (by decide), ?_⟩
          rw [hv4a, hv4g0] at hv5m; simp only [v4] at hv5m; rw [hv2a', hv2rs] at hv3m
          have : rowExact1Gate g0 o0 n m i ≤ rowBase g0 o0 n m i + rowStride n := by
            unfold rowExact1Gate rowHas2Base rowStride rowHas1Len rowHas2Len; omega
          omega
        · have hz : v1.regs rCond = 0 := by rw [hv1c, if_neg hin]
          obtain ⟨v2, ev2, hsv2, hov2, hv2r, hv2m⟩ := stEmitConst_exec N n true v1
          have hv2eq : RegsEqBelow 31 st v2 := fun q hq => by rw [hv2r, hv1eq q hq]
          refine ⟨v2, Exec.seq ev1 (Exec.ifZero_true hz ev2), hsv1.trans hsv2,
            by rw [hov2, hov1, if_neg hin], hv2eq.mono (by omega),
            (hv2eq rLoop2 (by decide)).trans hst2, hv2eq rRem2 (by decide), by omega⟩)
  have hu2eq : RegsEqBelow 25 s u2 := heq1.trans heq2
  have hu2Lay : LayoutOk g0 o0 n u2 := LayoutOk_of_eq hLay (hu2eq.mono (by omega))
  -- 3. flatTree AND for blockValid
  obtain ⟨u3, e3, hs3, ho3, hu3a, hu3o, hm3⟩ :=
    stComputeBlockAndBase_exec N g0 o0 n rArgA rLoop1 (by decide) (by decide) (by decide)
      u2 hu2Lay (by rw [hu2eq rLoop1 (by decide)]; exact hm)
  have hu3a' : u3.regs rArgA = blockAndBase g0 o0 n m := by rw [hu3a, hu2eq rLoop1 (by decide)]
  have hu3eq : RegsEqBelow 25 s u3 := hu2eq.trans (fun q hq => hu3o q (fun h => by subst h; simp [rArgA] at hq) (by omega))
  have hu3Lay : LayoutOk g0 o0 n u3 := LayoutOk_of_eq hLay (hu3eq.mono (by omega))
  obtain ⟨u4, e4, hs4, ho4, heq4, hm4⟩ :=
    stEmitFlatTree_exec N n false rArgA rN2 (by decide) (by decide) u3 (by rw [hu3Lay.2.2.2.1]; exact hN2pos)
  refine ⟨u4, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 e4)),
    ((hs1.trans hs2).trans hs3).trans hs4, ?_, hu3eq.trans (heq4.mono (by omega)), ?_⟩
  · rw [ho4, ho3, ho2, ho1, hu3a', hu3Lay.2.2.2.1, hu1Lay.2.2.2.1, hLay.1]
    simp only [blockGates, List.flatMap_append, List.flatMap_map, list_flatMap_flatMap, List.append_assoc]
  · rw [hLay.1] at hm1; rw [hu1Lay.2.2.2.1] at hm2; rw [hu3a', hu3Lay.2.2.2.1] at hm4; omega

private lemma phase3_first_exec (N : Machine) (g0 o0 n : ℕ) (u4 : AbsState 40 N)
    (hu4Lay : LayoutOk g0 o0 n u4) :
    ∃ u5, Exec N n (stForRange rLoop1 rK rRem1 rT0 (stSeqs [stForRange rLoop2 rK2 rRem2 rT0 (stSeqs [stCmpLt rCond rLoop2 rLoop1 rT0 rT1, .ifZero rCond (stEmitConst true) (stSeqs [stCopy rArgA rNotValB rT0, stAddTo rArgA rLoop2 rT0, stEmitOr rArgA rG0 rT0])]), stCopy rArgB rK2 rT0, stAddTo rArgB rK2 rT0, stMul rT2 rLoop1 rArgB rT0 rT1, stCopy rArgA rFstB rT0, stAddTo rArgA rT2 rT0, stEmitFlatTree false rArgA rK2, stAddTo rArgA rArgB rT0, .dec rArgA, .dec rArgA, stComputeBlockValid rArgB rLoop1, stEmitAnd rArgB rArgA rT0])) u4 u5 ∧
      SameSim u4 u5 ∧
      u5.out = u4.out ++ (List.range (u4.regs rK)).flatMap (fun m => (firstBlockGates g0 o0 n m).flatMap encodeGate) ∧
      RegsEqBelow 23 u4 u5 ∧
      u5.maxReg ≤ max u4.maxReg (max (MPoly g0 o0 n) (u4.regs rK)) := by
  have hK2pos : 1 ≤ K2 o0 n := pow2Ceil_pos' (numBlocks o0 n)
  have hK_le_o0 : numBlocks o0 n ≤ o0 := Nat.div_le_self o0 (bs n)
  have hMP_basic : numBlocks o0 n ≤ MPoly g0 o0 n ∧ K2 o0 n ≤ MPoly g0 o0 n ∧
      2 * K2 o0 n ≤ MPoly g0 o0 n ∧ n * n ≤ MPoly g0 o0 n ∧ bs n ≤ MPoly g0 o0 n ∧
      g0 ≤ MPoly g0 o0 n ∧ o0 ≤ MPoly g0 o0 n ∧ n ≤ MPoly g0 o0 n ∧ 1 ≤ MPoly g0 o0 n ∧
      totalGates g0 o0 n + 1 ≤ MPoly g0 o0 n := by
    unfold MPoly bs; omega
  have hChain : notValidBase g0 o0 n ≤ anyBase g0 o0 n ∧
      anyBase g0 o0 n + 2 * K2 o0 n ≤ firstBase g0 o0 n + 1 ∧
      firstBase g0 o0 n ≤ muxBase g0 o0 n ∧
      muxBase g0 o0 n ≤ totalGates g0 o0 n := by
    unfold totalGates muxBase firstBase anyBase; omega
  -- 4. firstBlockGates
  obtain ⟨u5, e5, hs5, ho5, heq5, hm5⟩ :=
    stForRange_exec N n rLoop1 rK rRem1 rT0
      (stSeqs [stForRange rLoop2 rK2 rRem2 rT0 (stSeqs [stCmpLt rCond rLoop2 rLoop1 rT0 rT1, .ifZero rCond (stEmitConst true) (stSeqs [stCopy rArgA rNotValB rT0, stAddTo rArgA rLoop2 rT0, stEmitOr rArgA rG0 rT0])]), stCopy rArgB rK2 rT0, stAddTo rArgB rK2 rT0, stMul rT2 rLoop1 rArgB rT0 rT1, stCopy rArgA rFstB rT0, stAddTo rArgA rT2 rT0, stEmitFlatTree false rArgA rK2, stAddTo rArgA rArgB rT0, .dec rArgA, .dec rArgA, stComputeBlockValid rArgB rLoop1, stEmitAnd rArgB rArgA rT0])
      23 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun m => (firstBlockGates g0 o0 n m).flatMap encodeGate) (MPoly g0 o0 n) u4
      (fun m st hm hst1 hsteq => by
        have hstLay : LayoutOk g0 o0 n st := LayoutOk_of_eq hu4Lay (hsteq.mono (by omega))
        rw [hu4Lay.2.2.2.2.2.2.2.1] at hm
        obtain ⟨w1, ew1, hsw1, how1, hw1eq, hwm1⟩ :=
          stForRange_exec N n rLoop2 rK2 rRem2 rT0
            (stSeqs [stCmpLt rCond rLoop2 rLoop1 rT0 rT1, .ifZero rCond (stEmitConst true) (stSeqs [stCopy rArgA rNotValB rT0, stAddTo rArgA rLoop2 rT0, stEmitOr rArgA rG0 rT0])])
            25 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
            (fun m' => encodeGate (if m' < m then Gate.or (notValidBase g0 o0 n + m') (cF g0) else Gate.const true))
            (MPoly g0 o0 n) st (fun m' st2 hm' hst2_2 hst2eq => by
              have hst2Lay : LayoutOk g0 o0 n st2 := LayoutOk_of_eq hstLay (hst2eq.mono (by omega))
              have hst2_1 : st2.regs rLoop1 = m := (hst2eq rLoop1 (by decide)).trans hst1
              rw [hstLay.2.2.2.2.2.2.2.2.1] at hm'
              obtain ⟨v1, ev1, hsv1, hov1, hv1c, hv1o, hv1m⟩ :=
                stCmpLt_exec N n rCond rLoop2 rLoop1 rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st2
              have hv1eq : RegsEqBelow 31 st2 v1 := fun q hq =>
                hv1o q (fun h => by subst h; simp [rCond] at hq) (fun h => by subst h; simp [rT0] at hq) (fun h => by subst h; simp [rT1] at hq)
              rw [hst2_2, hst2_1] at hv1c hv1m
              by_cases hlt : m' < m
              · have hnz : v1.regs rCond ≠ 0 := by rw [hv1c, if_pos hlt]; decide
                have hv1Lay : LayoutOk g0 o0 n v1 := LayoutOk_of_eq hst2Lay (hv1eq.mono (by omega))
                obtain ⟨v2, ev2, hsv2, hov2, hv2a, _, _, hv2o, hv2m⟩ :=
                  stCopy_exec N n rArgA rNotValB rT0 (by decide) (by decide) (by decide) v1
                have hv2_2 : v2.regs rLoop2 = m' := (hv2o rLoop2 (by decide) (by decide)).trans ((hv1eq rLoop2 (by decide)).trans hst2_2)
                obtain ⟨v3, ev3, hsv3, hov3, hv3a, _, _, hv3o, hv3m⟩ :=
                  stAddTo_exec N n rArgA rLoop2 rT0 (by decide) (by decide) (by decide) v2
                obtain ⟨v4, ev4, hsv4, hov4, hv4o, hv4m⟩ := stEmitOr_exec N n rArgA rG0 rT0 (by decide) (by decide) v3
                have hv3a' : v3.regs rArgA = notValidBase g0 o0 n + m' := by rw [hv3a, hv2a, hv1Lay.2.2.2.2.2.2.2.2.2.2.2.2.1, hv2_2]
                have hv3g0 : v3.regs rG0 = g0 := (hv3o rG0 (by decide) (by decide)).trans ((hv2o rG0 (by decide) (by decide)).trans hv1Lay.2.1)
                have hv4eq : RegsEqBelow 31 st2 v4 := hv1eq.trans (fun q hq => by
                  have hqA : q ≠ rArgA := fun h => by subst h; simp [rArgA] at hq
                  have hqT : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
                  rw [hv4o q hqT, hv3o q hqA hqT, hv2o q hqA hqT])
                have hnv_m : notValidBase g0 o0 n + m' ≤ MPoly g0 o0 n := by unfold anyBase at hChain; omega
                refine ⟨v4, Exec.seq ev1 (Exec.ifZero_false hnz (Exec.seq ev2 (Exec.seq ev3 ev4))),
                  ((hsv1.trans hsv2).trans hsv3).trans hsv4,
                  by rw [hov4, hov3, hov2, hov1, hv3a', hv3g0, if_pos hlt]; rfl,
                  hv4eq.mono (by omega), (hv4eq rLoop2 (by decide)).trans hst2_2, hv4eq rRem2 (by decide),
                  by rw [hv1Lay.2.2.2.2.2.2.2.2.2.2.2.2.1] at hv2m; rw [hv2a, hv1Lay.2.2.2.2.2.2.2.2.2.2.2.2.1, hv2_2] at hv3m; rw [hv3a', hv3g0] at hv4m; omega⟩
              · have hz : v1.regs rCond = 0 := by rw [hv1c, if_neg hlt]
                obtain ⟨v2, ev2, hsv2, hov2, hv2r, hv2m⟩ := stEmitConst_exec N n true v1
                have hv2eq : RegsEqBelow 31 st2 v2 := fun q hq => by rw [hv2r, hv1eq q hq]
                refine ⟨v2, Exec.seq ev1 (Exec.ifZero_true hz ev2), hsv1.trans hsv2,
                  by rw [hov2, hov1, if_neg hlt], hv2eq.mono (by omega),
                  (hv2eq rLoop2 (by decide)).trans hst2_2, hv2eq rRem2 (by decide), by omega⟩)
        have hw1Lay : LayoutOk g0 o0 n w1 := LayoutOk_of_eq hstLay (hw1eq.mono (by omega))
        have hw1M : w1.regs rLoop1 = m := (hw1eq rLoop1 (by decide)).trans hst1
        obtain ⟨w2, ew2, hsw2, how2, hw2b, _, _, hw2o, hwm2⟩ := stCopy_exec N n rArgB rK2 rT0 (by decide) (by decide) (by decide) w1
        have hw2K2 : w2.regs rK2 = K2 o0 n := (hw2o rK2 (by decide) (by decide)).trans hw1Lay.2.2.2.2.2.2.2.2.1
        obtain ⟨w3, ew3, hsw3, how3, hw3b, _, _, hw3o, hwm3⟩ := stAddTo_exec N n rArgB rK2 rT0 (by decide) (by decide) (by decide) w2
        have hw3b' : w3.regs rArgB = 2 * K2 o0 n := by rw [hw3b, hw2b, hw1Lay.2.2.2.2.2.2.2.2.1, hw2K2]; omega
        have hw3M : w3.regs rLoop1 = m := (hw3o rLoop1 (by decide) (by decide)).trans ((hw2o rLoop1 (by decide) (by decide)).trans hw1M)
        obtain ⟨w4, ew4, hsw4, how4, hw4t2, hw4o, hwm4⟩ :=
          stMul_exec N n rT2 rLoop1 rArgB rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) w3
        have hw4Fst : w4.regs rFstB = firstBase g0 o0 n := by
          rw [hw4o rFstB (by decide) (by decide) (by decide), hw3o rFstB (by decide) (by decide), hw2o rFstB (by decide) (by decide), hw1Lay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        obtain ⟨w5, ew5, hsw5, how5, hw5a, _, _, hw5o, hwm5⟩ := stCopy_exec N n rArgA rFstB rT0 (by decide) (by decide) (by decide) w4
        have hw5t2 : w5.regs rT2 = m * (2 * K2 o0 n) := by rw [hw5o rT2 (by decide) (by decide), hw4t2, hw3M, hw3b']
        obtain ⟨w6, ew6, hsw6, how6, hw6a, _, _, hw6o, hwm6⟩ := stAddTo_exec N n rArgA rT2 rT0 (by decide) (by decide) (by decide) w5
        have hw6a' : w6.regs rArgA = firstBase g0 o0 n + m * firstStride o0 n := by rw [hw6a, hw5a, hw4Fst, hw5t2]; rfl
        have hw6eq25 : RegsEqBelow 25 st w6 := hw1eq.trans (fun q hq => by
          have hqA : q ≠ rArgA := fun h => by subst h; simp [rArgA] at hq
          have hqB : q ≠ rArgB := fun h => by subst h; simp [rArgB] at hq
          have hqT0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
          have hqT1 : q ≠ rT1 := fun h => by subst h; simp [rT1] at hq
          have hqT2 : q ≠ rT2 := fun h => by subst h; simp [rT2] at hq
          rw [hw6o q hqA hqT0, hw5o q hqA hqT0, hw4o q hqT2 hqT0 hqT1, hw3o q hqB hqT0, hw2o q hqB hqT0])
        have hw6Lay : LayoutOk g0 o0 n w6 := LayoutOk_of_eq hstLay (hw6eq25.mono (by omega))
        have hw6b : w6.regs rArgB = 2 * K2 o0 n := by
          rw [hw6o rArgB (by decide) (by decide), hw5o rArgB (by decide) (by decide), hw4o rArgB (by decide) (by decide) (by decide), hw3b']
        obtain ⟨w7, ew7, hsw7, how7, hw7eq, hwm7⟩ :=
          stEmitFlatTree_exec N n false rArgA rK2 (by decide) (by decide) w6 (by rw [hw6Lay.2.2.2.2.2.2.2.2.1]; exact hK2pos)
        have hw7a : w7.regs rArgA = firstBase g0 o0 n + m * firstStride o0 n := (hw7eq rArgA (by decide)).trans hw6a'
        have hw7b : w7.regs rArgB = 2 * K2 o0 n := (hw7eq rArgB (by decide)).trans hw6b
        obtain ⟨w8, ew8, hsw8, how8, hw8a, _, _, hw8o, hwm8⟩ := stAddTo_exec N n rArgA rArgB rT0 (by decide) (by decide) (by decide) w7
        have ew9 := Exec.dec (n := n) rArgA w8
        set w9 : AbsState 40 N := { w8 with regs := Function.update w8.regs rArgA (w8.regs rArgA - 1) }
        have ew10 := Exec.dec (n := n) rArgA w9
        set w10 : AbsState 40 N := { w9 with regs := Function.update w9.regs rArgA (w9.regs rArgA - 1) }
        have hw10eq25 : RegsEqBelow 25 st w10 := hw6eq25.trans (fun q hq => by
          have hqA : q ≠ rArgA := fun h => by subst h; simp [rArgA] at hq
          have hqT0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
          simp only [w10, w9, Function.update_of_ne hqA]
          rw [hw8o q hqA hqT0, hw7eq q (by omega)])
        have hw10Lay : LayoutOk g0 o0 n w10 := LayoutOk_of_eq hstLay (hw10eq25.mono (by omega))
        have hw10a : w10.regs rArgA = firstNoEarlierRoot g0 o0 n m := by
          have hK2p : 1 ≤ K2 o0 n := pow2Ceil_pos' _
          simp only [w10, w9, Function.update_self, hw8a, hw7a, hw7b]; unfold firstNoEarlierRoot
          generalize firstBase g0 o0 n + m * firstStride o0 n = A; generalize K2 o0 n = K at hK2p ⊢; omega
        obtain ⟨w11, ew11, hsw11, how11, hw11b, hw11o, hwm11⟩ :=
          stComputeBlockValid_exec N g0 o0 n rArgB rLoop1 (by decide) (by decide) (by decide)
            w10 hw10Lay (by rw [hw10eq25 rLoop1 (by decide), hst1]; exact hm)
        have hw11a : w11.regs rArgA = firstNoEarlierRoot g0 o0 n m := (hw11o rArgA (by decide) (by decide)).trans hw10a
        have hw11b' : w11.regs rArgB = blockValidGate g0 o0 n m := by rw [hw11b, hw10eq25 rLoop1 (by decide), hst1]
        obtain ⟨w12, ew12, hsw12, how12, hw12o, hwm12⟩ := stEmitAnd_exec N n rArgB rArgA rT0 (by decide) (by decide) w11
        have hw12eq25 : RegsEqBelow 25 st w12 := hw10eq25.trans (fun q hq => by
          have hqB : q ≠ rArgB := fun h => by subst h; simp [rArgB] at hq
          have hqT0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
          rw [hw12o q hqT0, hw11o q hqB (by omega)])
        have hfb_bound : firstBase g0 o0 n + m * firstStride o0 n + 2 * K2 o0 n ≤ totalGates g0 o0 n := by
          have h1 : (m + 1) * firstStride o0 n ≤ numBlocks o0 n * firstStride o0 n := Nat.mul_le_mul_right _ hm
          rw [Nat.add_mul, one_mul] at h1
          have hfs : firstStride o0 n = 2 * K2 o0 n := rfl
          unfold totalGates muxBase; omega
        have hbv_le : blockValidGate g0 o0 n m ≤ MPoly g0 o0 n := by
          have h1 : (m + 1) * blockStride n ≤ numBlocks o0 n * blockStride n := Nat.mul_le_mul_right _ hm
          rw [Nat.add_mul, one_mul] at h1
          have hN2pos : 1 ≤ N2 n := pow2Ceil_pos' n
          have hbv : blockValidGate g0 o0 n m ≤ blocksBase g0 o0 + m * blockStride n + blockStride n := by
            unfold blockValidGate blockAndBase blockStride; omega
          unfold notValidBase at hChain; omega
        refine ⟨w12, Exec.seq ew1 (Exec.seq ew2 (Exec.seq ew3 (Exec.seq ew4 (Exec.seq ew5 (Exec.seq ew6
          (Exec.seq ew7 (Exec.seq ew8 (Exec.seq ew9 (Exec.seq ew10 (Exec.seq ew11 ew12)))))))))),
          (((hsw1.trans hsw2).trans (hsw3.trans hsw4)).trans ((hsw5.trans hsw6).trans (hsw7.trans hsw8))).trans (hsw11.trans hsw12),
          ?_, hw12eq25.mono (by omega), (hw12eq25 rLoop1 (by decide)).trans hst1, hw12eq25 rRem1 (by decide), ?_⟩
        · rw [how12, how11]; simp only [w10, w9, how8, how7, how6, how5, how4, how3, how2, how1]
          rw [hw11b', hw11a, hw6a', hw6Lay.2.2.2.2.2.2.2.2.1, hstLay.2.2.2.2.2.2.2.2.1]
          simp only [firstBlockGates, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.flatMap_map, List.append_assoc]
        · rw [hstLay.2.2.2.2.2.2.2.2.1] at hwm1; rw [hw1Lay.2.2.2.2.2.2.2.2.1] at hwm2
          rw [hw2b, hw1Lay.2.2.2.2.2.2.2.2.1, hw2K2] at hwm3; rw [hw3M, hw3b'] at hwm4
          rw [hw4Fst] at hwm5; rw [hw5a, hw4Fst, hw5t2] at hwm6; rw [hw6a', hw6Lay.2.2.2.2.2.2.2.2.1] at hwm7
          rw [hw7a, hw7b] at hwm8; simp only [w10, w9] at hwm11; rw [hw11b', hw11a] at hwm12
          have : firstNoEarlierRoot g0 o0 n m ≤ totalGates g0 o0 n := by unfold firstNoEarlierRoot; omega
          omega)
  exact ⟨u5, e5, hs5, ho5, heq5, hm5⟩

private lemma phase3_mux_inner_exec (N : Machine) (g0 o0 n p : ℕ) (st : AbsState 40 N)
    (hstLay : LayoutOk g0 o0 n st) (hp : p < n * n) (hst1 : st.regs rLoop1 = p) :
    ∃ w1, Exec N n (stForRange rLoop2 rK2 rRem2 rT0 (stSeqs [stCmpLt rCond rLoop2 rK rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stCopy rArgB rK2 rT0, stAddTo rArgB rK2 rT0, stMul rT2 rLoop2 rArgB rT0 rT1, stCopy rArgA rFstB rT0, stAddTo rArgA rT2 rT0, stAddTo rArgA rArgB rT0, .dec rArgA, stCopy rArgB rG0 rT0, .inc rArgB, .inc rArgB, .inc rArgB, stMul rT2 rLoop2 rBS rT0 rT1, stAddTo rArgB rT2 rT0, stAddTo rArgB rLoop1 rT0, stEmitAnd rArgA rArgB rT0])])) st w1 ∧
      SameSim st w1 ∧
      w1.out = st.out ++ (List.range (st.regs rK2)).flatMap
        (fun m => encodeGate (if m < numBlocks o0 n then Gate.and (firstValidGate g0 o0 n m) (outBase g0 + m * bs n + 1 + p) else Gate.const false)) ∧
      RegsEqBelow 25 st w1 ∧
      w1.maxReg ≤ max st.maxReg (max (MPoly g0 o0 n) (st.regs rK2)) := by
  have hK2pos : 1 ≤ K2 o0 n := pow2Ceil_pos' (numBlocks o0 n)
  have hK_le_o0 : numBlocks o0 n ≤ o0 := Nat.div_le_self o0 (bs n)
  have hMP_basic : numBlocks o0 n ≤ MPoly g0 o0 n ∧ K2 o0 n ≤ MPoly g0 o0 n ∧
      2 * K2 o0 n ≤ MPoly g0 o0 n ∧ n * n ≤ MPoly g0 o0 n ∧ bs n ≤ MPoly g0 o0 n ∧
      g0 ≤ MPoly g0 o0 n ∧ o0 ≤ MPoly g0 o0 n ∧ n ≤ MPoly g0 o0 n ∧ 1 ≤ MPoly g0 o0 n ∧
      totalGates g0 o0 n + 1 ≤ MPoly g0 o0 n := by
    unfold MPoly bs; omega
  have hChain : notValidBase g0 o0 n ≤ anyBase g0 o0 n ∧
      anyBase g0 o0 n + 2 * K2 o0 n ≤ firstBase g0 o0 n + 1 ∧
      firstBase g0 o0 n ≤ muxBase g0 o0 n ∧
      muxBase g0 o0 n ≤ totalGates g0 o0 n := by
    unfold totalGates muxBase firstBase anyBase; omega
  obtain ⟨w1, ew1, hsw1, how1, hw1eq, hwm1⟩ :=
    stForRange_exec N n rLoop2 rK2 rRem2 rT0
      (stSeqs [stCmpLt rCond rLoop2 rK rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stCopy rArgB rK2 rT0, stAddTo rArgB rK2 rT0, stMul rT2 rLoop2 rArgB rT0 rT1, stCopy rArgA rFstB rT0, stAddTo rArgA rT2 rT0, stAddTo rArgA rArgB rT0, .dec rArgA, stCopy rArgB rG0 rT0, .inc rArgB, .inc rArgB, .inc rArgB, stMul rT2 rLoop2 rBS rT0 rT1, stAddTo rArgB rT2 rT0, stAddTo rArgB rLoop1 rT0, stEmitAnd rArgA rArgB rT0])])
      25 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun m => encodeGate (if m < numBlocks o0 n then Gate.and (firstValidGate g0 o0 n m) (outBase g0 + m * bs n + 1 + p) else Gate.const false))
      (MPoly g0 o0 n) st (fun m st2 hm hst2_2 hst2eq => by
        have hst2Lay : LayoutOk g0 o0 n st2 := LayoutOk_of_eq hstLay (hst2eq.mono (by omega))
        have hst2_1 : st2.regs rLoop1 = p := (hst2eq rLoop1 (by decide)).trans hst1
        rw [hstLay.2.2.2.2.2.2.2.2.1] at hm
        obtain ⟨v1, ev1, hsv1, hov1, hv1c, hv1o, hv1m⟩ :=
          stCmpLt_exec N n rCond rLoop2 rK rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st2
        have hv1eq : RegsEqBelow 31 st2 v1 := fun q hq =>
          hv1o q (fun h => by subst h; simp [rCond] at hq) (fun h => by subst h; simp [rT0] at hq) (fun h => by subst h; simp [rT1] at hq)
        rw [hst2_2, hst2Lay.2.2.2.2.2.2.2.1] at hv1c hv1m
        by_cases hmK : m < numBlocks o0 n
        · have hnz : v1.regs rCond ≠ 0 := by rw [hv1c, if_pos hmK]; decide
          have hv1Lay : LayoutOk g0 o0 n v1 := LayoutOk_of_eq hst2Lay (hv1eq.mono (by omega))
          obtain ⟨v2, ev2, hsv2, hov2, hv2b, _, _, hv2o, hv2m⟩ := stCopy_exec N n rArgB rK2 rT0 (by decide) (by decide) (by decide) v1
          have hv2K2 : v2.regs rK2 = K2 o0 n := (hv2o rK2 (by decide) (by decide)).trans hv1Lay.2.2.2.2.2.2.2.2.1
          obtain ⟨v3, ev3, hsv3, hov3, hv3b, _, _, hv3o, hv3m⟩ := stAddTo_exec N n rArgB rK2 rT0 (by decide) (by decide) (by decide) v2
          have hv3b' : v3.regs rArgB = 2 * K2 o0 n := by rw [hv3b, hv2b, hv1Lay.2.2.2.2.2.2.2.2.1, hv2K2]; omega
          have hv3_2 : v3.regs rLoop2 = m := (hv3o rLoop2 (by decide) (by decide)).trans ((hv2o rLoop2 (by decide) (by decide)).trans ((hv1eq rLoop2 (by decide)).trans hst2_2))
          obtain ⟨v4, ev4, hsv4, hov4, hv4t2, hv4o, hv4m⟩ :=
            stMul_exec N n rT2 rLoop2 rArgB rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v3
          have hv4Fst : v4.regs rFstB = firstBase g0 o0 n := by
            rw [hv4o rFstB (by decide) (by decide) (by decide), hv3o rFstB (by decide) (by decide), hv2o rFstB (by decide) (by decide), hv1Lay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          obtain ⟨v5, ev5, hsv5, hov5, hv5a, _, _, hv5o, hv5m⟩ := stCopy_exec N n rArgA rFstB rT0 (by decide) (by decide) (by decide) v4
          have hv5t2 : v5.regs rT2 = m * (2 * K2 o0 n) := by rw [hv5o rT2 (by decide) (by decide), hv4t2, hv3_2, hv3b']
          obtain ⟨v6, ev6, hsv6, hov6, hv6a, _, _, hv6o, hv6m⟩ := stAddTo_exec N n rArgA rT2 rT0 (by decide) (by decide) (by decide) v5
          have hv6b : v6.regs rArgB = 2 * K2 o0 n := by
            rw [hv6o rArgB (by decide) (by decide), hv5o rArgB (by decide) (by decide), hv4o rArgB (by decide) (by decide) (by decide), hv3b']
          obtain ⟨v7, ev7, hsv7, hov7, hv7a, _, _, hv7o, hv7m⟩ := stAddTo_exec N n rArgA rArgB rT0 (by decide) (by decide) (by decide) v6
          have ev8 := Exec.dec (n := n) rArgA v7
          set v8 : AbsState 40 N := { v7 with regs := Function.update v7.regs rArgA (v7.regs rArgA - 1) }
          have hv8a : v8.regs rArgA = firstValidGate g0 o0 n m := by
            have hK2p : 1 ≤ K2 o0 n := pow2Ceil_pos' _
            simp only [v8, Function.update_self, hv7a, hv6a, hv5a, hv4Fst, hv5t2, hv6b]
            unfold firstValidGate firstStride
            generalize firstBase g0 o0 n = A; generalize K2 o0 n = K at hK2p ⊢; omega
          have hv8eq31 : RegsEqBelow 31 st2 v8 := hv1eq.trans (fun q hq => by
            have hqA : q ≠ rArgA := fun h => by subst h; simp [rArgA] at hq
            have hqB : q ≠ rArgB := fun h => by subst h; simp [rArgB] at hq
            have hqT0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
            have hqT1 : q ≠ rT1 := fun h => by subst h; simp [rT1] at hq
            have hqT2 : q ≠ rT2 := fun h => by subst h; simp [rT2] at hq
            simp only [v8, Function.update_of_ne hqA]
            rw [hv7o q hqA hqT0, hv6o q hqA hqT0, hv5o q hqA hqT0, hv4o q hqT2 hqT0 hqT1, hv3o q hqB hqT0, hv2o q hqB hqT0])
          have hv8Lay : LayoutOk g0 o0 n v8 := LayoutOk_of_eq hst2Lay (hv8eq31.mono (by decide))
          obtain ⟨v9, ev9, hsv9, hov9, hv9b, _, _, hv9o, hv9m⟩ := stCopy_exec N n rArgB rG0 rT0 (by decide) (by decide) (by decide) v8
          have ev10 := Exec.inc (n := n) rArgB v9
          set v10 : AbsState 40 N := { v9 with regs := Function.update v9.regs rArgB (v9.regs rArgB + 1), maxReg := max v9.maxReg (v9.regs rArgB + 1) }
          have ev11 := Exec.inc (n := n) rArgB v10
          set v11 : AbsState 40 N := { v10 with regs := Function.update v10.regs rArgB (v10.regs rArgB + 1), maxReg := max v10.maxReg (v10.regs rArgB + 1) }
          have ev12 := Exec.inc (n := n) rArgB v11
          set v12 : AbsState 40 N := { v11 with regs := Function.update v11.regs rArgB (v11.regs rArgB + 1), maxReg := max v11.maxReg (v11.regs rArgB + 1) }
          have hv12_2 : v12.regs rLoop2 = m := by
            simp only [v12, v11, v10, Function.update_of_ne (show rLoop2 ≠ rArgB by decide)]
            rw [hv9o rLoop2 (by decide) (by decide), hv8eq31 rLoop2 (by decide), hst2_2]
          have hv12_BS : v12.regs rBS = bs n := by
            simp only [v12, v11, v10, Function.update_of_ne (show rBS ≠ rArgB by decide)]
            rw [hv9o rBS (by decide) (by decide), hv8Lay.2.2.2.2.2.2.1]
          obtain ⟨v13, ev13, hsv13, hov13, hv13t2, hv13o, hv13m⟩ :=
            stMul_exec N n rT2 rLoop2 rBS rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v12
          have hv13b : v13.regs rArgB = g0 + 3 := by
            rw [hv13o rArgB (by decide) (by decide) (by decide)]
            simp only [v12, v11, v10, Function.update_self, hv9b, hv8Lay.2.1]
          obtain ⟨v14, ev14, hsv14, hov14, hv14b, _, _, hv14o, hv14m⟩ := stAddTo_exec N n rArgB rT2 rT0 (by decide) (by decide) (by decide) v13
          have hv14_1 : v14.regs rLoop1 = p := by
            rw [hv14o rLoop1 (by decide) (by decide), hv13o rLoop1 (by decide) (by decide) (by decide)]
            simp only [v12, v11, v10, Function.update_of_ne (show rLoop1 ≠ rArgB by decide)]
            rw [hv9o rLoop1 (by decide) (by decide), hv8eq31 rLoop1 (by decide), hst2_1]
          obtain ⟨v15, ev15, hsv15, hov15, hv15b, _, _, hv15o, hv15m⟩ := stAddTo_exec N n rArgB rLoop1 rT0 (by decide) (by decide) (by decide) v14
          have hv15a : v15.regs rArgA = firstValidGate g0 o0 n m := by
            rw [hv15o rArgA (by decide) (by decide), hv14o rArgA (by decide) (by decide), hv13o rArgA (by decide) (by decide) (by decide)]
            simp only [v12, v11, v10, Function.update_of_ne (show rArgA ≠ rArgB by decide)]
            rw [hv9o rArgA (by decide) (by decide), hv8a]
          have hv15b' : v15.regs rArgB = outBase g0 + m * bs n + 1 + p := by
            rw [hv15b, hv14b, hv13b, hv13t2, hv12_2, hv12_BS, hv14_1]; unfold outBase; omega
          obtain ⟨v16, ev16, hsv16, hov16, hv16o, hv16m⟩ := stEmitAnd_exec N n rArgA rArgB rT0 (by decide) (by decide) v15
          have hv16eq31 : RegsEqBelow 31 st2 v16 := hv8eq31.trans (fun q hq => by
            have hqB : q ≠ rArgB := fun h => by subst h; simp [rArgB] at hq
            have hqT0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
            have hqT1 : q ≠ rT1 := fun h => by subst h; simp [rT1] at hq
            have hqT2 : q ≠ rT2 := fun h => by subst h; simp [rT2] at hq
            rw [hv16o q hqT0, hv15o q hqB hqT0, hv14o q hqB hqT0, hv13o q hqT2 hqT0 hqT1]
            simp only [v12, v11, v10, Function.update_of_ne hqB]; rw [hv9o q hqB hqT0])
          have hfv_le : firstBase g0 o0 n + m * (2 * K2 o0 n) + 2 * K2 o0 n ≤ totalGates g0 o0 n := by
            have h1 : (m + 1) * firstStride o0 n ≤ numBlocks o0 n * firstStride o0 n := Nat.mul_le_mul_right _ hmK
            rw [Nat.add_mul, one_mul] at h1
            have h2 : firstBase g0 o0 n + numBlocks o0 n * firstStride o0 n ≤ totalGates g0 o0 n := by
              unfold totalGates muxBase; omega
            have hfs : firstStride o0 n = 2 * K2 o0 n := rfl
            rw [← hfs]; omega
          have hbit_le : g0 + 3 + m * bs n + p ≤ MPoly g0 o0 n := by
            have h1 : (m + 1) * bs n ≤ o0 := (Nat.mul_le_mul_right _ hmK).trans (Nat.div_mul_le_self o0 (bs n))
            rw [Nat.add_mul, one_mul] at h1
            unfold MPoly bs at *; omega
          refine ⟨v16, Exec.seq ev1 (Exec.ifZero_false hnz (Exec.seq ev2 (Exec.seq ev3 (Exec.seq ev4
              (Exec.seq ev5 (Exec.seq ev6 (Exec.seq ev7 (Exec.seq ev8 (Exec.seq ev9 (Exec.seq ev10
              (Exec.seq ev11 (Exec.seq ev12 (Exec.seq ev13 (Exec.seq ev14 (Exec.seq ev15 ev16))))))))))))))),
            ((((hsv1.trans hsv2).trans (hsv3.trans hsv4)).trans ((hsv5.trans hsv6).trans (hsv7.trans hsv9))).trans
              ((hsv13.trans hsv14).trans (hsv15.trans hsv16))),
            ?_, hv16eq31.mono (by omega), (hv16eq31 rLoop2 (by decide)).trans hst2_2, hv16eq31 rRem2 (by decide), ?_⟩
          · rw [hov16, hov15, hov14, hov13]; simp only [v12, v11, v10, hov9, v8, hov7, hov6, hov5, hov4, hov3, hov2, hov1]
            rw [hv15a, hv15b', if_pos hmK]
          · clear ev1 ev2 ev3 ev4 ev5 ev6 ev7 ev8 ev9 ev10 ev11 ev12 ev13 ev14 ev15 ev16
              hsv1 hsv2 hsv3 hsv4 hsv5 hsv6 hsv7 hsv9 hsv13 hsv14 hsv15 hsv16
              hov1 hov2 hov3 hov4 hov5 hov6 hov7 hov9 hov13 hov14 hov15 hov16
            set MP := MPoly g0 o0 n
            have hfv_g : firstValidGate g0 o0 n m ≤ MP := by
              have : firstValidGate g0 o0 n m ≤ firstBase g0 o0 n + m * (2 * K2 o0 n) + 2 * K2 o0 n := by
                unfold firstValidGate firstStride; omega
              omega
            have h1m : v1.maxReg ≤ max st2.maxReg MP := max_le_of_le hv1m (le_max_left _ _) (by omega)
            have h2m : v2.maxReg ≤ max st2.maxReg MP := max_le_of_le hv2m h1m (by rw [hv1Lay.2.2.2.2.2.2.2.2.1]; omega)
            have h3m : v3.maxReg ≤ max st2.maxReg MP := max_le_of_le hv3m h2m (by rw [hv2b, hv1Lay.2.2.2.2.2.2.2.2.1, hv2K2]; omega)
            have h4m : v4.maxReg ≤ max st2.maxReg MP := max_le_of_le hv4m h3m (by rw [hv3_2, hv3b']; omega)
            have h5m : v5.maxReg ≤ max st2.maxReg MP := max_le_of_le hv5m h4m (by rw [hv4Fst]; omega)
            have h6m : v6.maxReg ≤ max st2.maxReg MP := max_le_of_le hv6m h5m (by rw [hv5a, hv4Fst, hv5t2]; omega)
            have h7m : v7.maxReg ≤ max st2.maxReg MP := max_le_of_le hv7m h6m (by rw [hv6a, hv5a, hv4Fst, hv5t2, hv6b]; omega)
            have h8m : v8.maxReg ≤ max st2.maxReg MP := h7m
            have h9m : v9.maxReg ≤ max st2.maxReg MP := max_le_of_le hv9m h8m (by rw [hv8Lay.2.1]; omega)
            have h12m : v12.maxReg ≤ max st2.maxReg MP := by
              have h12 : v12.maxReg ≤ max v9.maxReg (g0 + 3) := by
                simp only [v12, v11, v10, Function.update_self, hv9b, hv8Lay.2.1]; omega
              exact max_le_of_le h12 h9m (by omega)
            have h13m : v13.maxReg ≤ max st2.maxReg MP := max_le_of_le hv13m h12m (by rw [hv12_2, hv12_BS]; omega)
            have h14m : v14.maxReg ≤ max st2.maxReg MP := max_le_of_le hv14m h13m (by rw [hv13b, hv13t2, hv12_2, hv12_BS]; omega)
            have h15m : v15.maxReg ≤ max st2.maxReg MP := max_le_of_le hv15m h14m (by rw [hv14b, hv13b, hv13t2, hv12_2, hv12_BS, hv14_1]; omega)
            exact max_le_of_le hv16m h15m (by rw [hv15a, hv15b']; unfold outBase; omega)
        · have hz : v1.regs rCond = 0 := by rw [hv1c, if_neg hmK]
          obtain ⟨v2, ev2, hsv2, hov2, hv2r, hv2m⟩ := stEmitConst_exec N n false v1
          have hv2eq : RegsEqBelow 31 st2 v2 := fun q hq => by rw [hv2r, hv1eq q hq]
          refine ⟨v2, Exec.seq ev1 (Exec.ifZero_true hz ev2), hsv1.trans hsv2,
            by rw [hov2, hov1, if_neg hmK], hv2eq.mono (by omega),
            (hv2eq rLoop2 (by decide)).trans hst2_2, hv2eq rRem2 (by decide), by omega⟩)
  exact ⟨w1, ew1, hsw1, how1, hw1eq, hwm1⟩

private lemma phase3_mux_exec (N : Machine) (g0 o0 n : ℕ) (u5 : AbsState 40 N)
    (hu5Lay : LayoutOk g0 o0 n u5) :
    ∃ u6, Exec N n (stForRange rLoop1 rNSq rRem1 rT0 (stSeqs [stForRange rLoop2 rK2 rRem2 rT0 (stSeqs [stCmpLt rCond rLoop2 rK rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stCopy rArgB rK2 rT0, stAddTo rArgB rK2 rT0, stMul rT2 rLoop2 rArgB rT0 rT1, stCopy rArgA rFstB rT0, stAddTo rArgA rT2 rT0, stAddTo rArgA rArgB rT0, .dec rArgA, stCopy rArgB rG0 rT0, .inc rArgB, .inc rArgB, .inc rArgB, stMul rT2 rLoop2 rBS rT0 rT1, stAddTo rArgB rT2 rT0, stAddTo rArgB rLoop1 rT0, stEmitAnd rArgA rArgB rT0])]), stCopy rArgB rK2 rT0, stAddTo rArgB rK2 rT0, .dec rArgB, stMul rT2 rLoop1 rArgB rT0 rT1, stCopy rArgA rMuxB rT0, stAddTo rArgA rT2 rT0, stEmitFlatTree true rArgA rK2])) u5 u6 ∧
      SameSim u5 u6 ∧
      u6.out = u5.out ++ (List.range (u5.regs rNSq)).flatMap (fun p => (muxBitGates g0 o0 n p).flatMap encodeGate) ∧
      RegsEqBelow 23 u5 u6 ∧
      u6.maxReg ≤ max u5.maxReg (max (MPoly g0 o0 n) (u5.regs rNSq)) := by
  have hK2pos : 1 ≤ K2 o0 n := pow2Ceil_pos' (numBlocks o0 n)
  have hK_le_o0 : numBlocks o0 n ≤ o0 := Nat.div_le_self o0 (bs n)
  have hMP_basic : numBlocks o0 n ≤ MPoly g0 o0 n ∧ K2 o0 n ≤ MPoly g0 o0 n ∧
      2 * K2 o0 n ≤ MPoly g0 o0 n ∧ n * n ≤ MPoly g0 o0 n ∧ bs n ≤ MPoly g0 o0 n ∧
      g0 ≤ MPoly g0 o0 n ∧ o0 ≤ MPoly g0 o0 n ∧ n ≤ MPoly g0 o0 n ∧ 1 ≤ MPoly g0 o0 n ∧
      totalGates g0 o0 n + 1 ≤ MPoly g0 o0 n := by
    unfold MPoly bs; omega
  have hChain : notValidBase g0 o0 n ≤ anyBase g0 o0 n ∧
      anyBase g0 o0 n + 2 * K2 o0 n ≤ firstBase g0 o0 n + 1 ∧
      firstBase g0 o0 n ≤ muxBase g0 o0 n ∧
      muxBase g0 o0 n ≤ totalGates g0 o0 n := by
    unfold totalGates muxBase firstBase anyBase; omega
  obtain ⟨u6, e6, hs6, ho6, heq6, hm6⟩ :=
    stForRange_exec N n rLoop1 rNSq rRem1 rT0
      (stSeqs [stForRange rLoop2 rK2 rRem2 rT0 (stSeqs [stCmpLt rCond rLoop2 rK rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stCopy rArgB rK2 rT0, stAddTo rArgB rK2 rT0, stMul rT2 rLoop2 rArgB rT0 rT1, stCopy rArgA rFstB rT0, stAddTo rArgA rT2 rT0, stAddTo rArgA rArgB rT0, .dec rArgA, stCopy rArgB rG0 rT0, .inc rArgB, .inc rArgB, .inc rArgB, stMul rT2 rLoop2 rBS rT0 rT1, stAddTo rArgB rT2 rT0, stAddTo rArgB rLoop1 rT0, stEmitAnd rArgA rArgB rT0])]), stCopy rArgB rK2 rT0, stAddTo rArgB rK2 rT0, .dec rArgB, stMul rT2 rLoop1 rArgB rT0 rT1, stCopy rArgA rMuxB rT0, stAddTo rArgA rT2 rT0, stEmitFlatTree true rArgA rK2])
      23 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun p => (muxBitGates g0 o0 n p).flatMap encodeGate) (MPoly g0 o0 n) u5
      (fun p st hp hst1 hsteq => by
        have hstLay : LayoutOk g0 o0 n st := LayoutOk_of_eq hu5Lay (hsteq.mono (by omega))
        rw [hu5Lay.2.2.2.2.2.1] at hp
        obtain ⟨w1, ew1, hsw1, how1, hw1eq, hwm1⟩ := phase3_mux_inner_exec N g0 o0 n p st hstLay hp hst1
        have hw1Lay : LayoutOk g0 o0 n w1 := LayoutOk_of_eq hstLay (hw1eq.mono (by omega))
        have hw1P : w1.regs rLoop1 = p := (hw1eq rLoop1 (by decide)).trans hst1
        obtain ⟨w2, ew2, hsw2, how2, hw2b, _, _, hw2o, hwm2⟩ := stCopy_exec N n rArgB rK2 rT0 (by decide) (by decide) (by decide) w1
        have hw2K2 : w2.regs rK2 = K2 o0 n := (hw2o rK2 (by decide) (by decide)).trans hw1Lay.2.2.2.2.2.2.2.2.1
        obtain ⟨w3, ew3, hsw3, how3, hw3b, _, _, hw3o, hwm3⟩ := stAddTo_exec N n rArgB rK2 rT0 (by decide) (by decide) (by decide) w2
        have ew4 := Exec.dec (n := n) rArgB w3
        set w4 : AbsState 40 N := { w3 with regs := Function.update w3.regs rArgB (w3.regs rArgB - 1) }
        have hw4b : w4.regs rArgB = muxStride o0 n := by
          simp only [w4, Function.update_self, hw3b, hw2b, hw1Lay.2.2.2.2.2.2.2.2.1, hw2K2]; unfold muxStride; omega
        have hw4P : w4.regs rLoop1 = p := by
          simp only [w4, Function.update_of_ne (show rLoop1 ≠ rArgB by decide)]
          rw [hw3o rLoop1 (by decide) (by decide), hw2o rLoop1 (by decide) (by decide), hw1P]
        obtain ⟨w5, ew5, hsw5, how5, hw5t2, hw5o, hwm5⟩ :=
          stMul_exec N n rT2 rLoop1 rArgB rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) w4
        have hw5Mux : w5.regs rMuxB = muxBase g0 o0 n := by
          rw [hw5o rMuxB (by decide) (by decide) (by decide)]
          simp only [w4, Function.update_of_ne (show rMuxB ≠ rArgB by decide)]
          rw [hw3o rMuxB (by decide) (by decide), hw2o rMuxB (by decide) (by decide), hw1Lay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        obtain ⟨w6, ew6, hsw6, how6, hw6a, _, _, hw6o, hwm6⟩ := stCopy_exec N n rArgA rMuxB rT0 (by decide) (by decide) (by decide) w5
        have hw6t2 : w6.regs rT2 = p * muxStride o0 n := by rw [hw6o rT2 (by decide) (by decide), hw5t2, hw4P, hw4b]
        obtain ⟨w7, ew7, hsw7, how7, hw7a, _, _, hw7o, hwm7⟩ := stAddTo_exec N n rArgA rT2 rT0 (by decide) (by decide) (by decide) w6
        have hw7a' : w7.regs rArgA = muxBase g0 o0 n + p * muxStride o0 n := by rw [hw7a, hw6a, hw5Mux, hw6t2]
        have hw7eq25 : RegsEqBelow 25 st w7 := hw1eq.trans (fun q hq => by
          have hqA : q ≠ rArgA := fun h => by subst h; simp [rArgA] at hq
          have hqB : q ≠ rArgB := fun h => by subst h; simp [rArgB] at hq
          have hqT0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
          have hqT1 : q ≠ rT1 := fun h => by subst h; simp [rT1] at hq
          have hqT2 : q ≠ rT2 := fun h => by subst h; simp [rT2] at hq
          rw [hw7o q hqA hqT0, hw6o q hqA hqT0, hw5o q hqT2 hqT0 hqT1]
          simp only [w4, Function.update_of_ne hqB]
          rw [hw3o q hqB hqT0, hw2o q hqB hqT0])
        have hw7Lay : LayoutOk g0 o0 n w7 := LayoutOk_of_eq hstLay (hw7eq25.mono (by omega))
        obtain ⟨w8, ew8, hsw8, how8, hw8eq, hwm8⟩ :=
          stEmitFlatTree_exec N n true rArgA rK2 (by decide) (by decide) w7 (by rw [hw7Lay.2.2.2.2.2.2.2.2.1]; exact hK2pos)
        have hw8eq25 : RegsEqBelow 25 st w8 := hw7eq25.trans (hw8eq.mono (by omega))
        have hmb_bound : muxBase g0 o0 n + p * muxStride o0 n + 2 * K2 o0 n ≤ totalGates g0 o0 n + 1 := by
          have h1 : (p + 1) * muxStride o0 n ≤ (n * n) * muxStride o0 n := Nat.mul_le_mul_right _ hp
          rw [Nat.add_mul, one_mul] at h1
          have hms : 2 * K2 o0 n ≤ muxStride o0 n + 1 := by unfold muxStride; omega
          unfold totalGates; omega
        refine ⟨w8, Exec.seq ew1 (Exec.seq ew2 (Exec.seq ew3 (Exec.seq ew4 (Exec.seq ew5 (Exec.seq ew6 (Exec.seq ew7 ew8)))))),
          (((hsw1.trans hsw2).trans (hsw3.trans hsw5)).trans (hsw6.trans hsw7)).trans hsw8,
          ?_, hw8eq25.mono (by omega), (hw8eq25 rLoop1 (by decide)).trans hst1, hw8eq25 rRem1 (by decide), ?_⟩
        · rw [how8, how7, how6, how5]; simp only [w4, how3, how2, how1]
          rw [hw7a', hw7Lay.2.2.2.2.2.2.2.2.1, hstLay.2.2.2.2.2.2.2.2.1]
          simp only [muxBitGates, List.flatMap_append, List.flatMap_map, List.append_assoc]
        · rw [hstLay.2.2.2.2.2.2.2.2.1] at hwm1; rw [hw1Lay.2.2.2.2.2.2.2.2.1] at hwm2
          rw [hw2b, hw1Lay.2.2.2.2.2.2.2.2.1, hw2K2] at hwm3
          rw [hw4P, hw4b] at hwm5; simp only [w4] at hwm5; rw [hw5Mux] at hwm6; rw [hw6a, hw5Mux, hw6t2] at hwm7
          rw [hw7a', hw7Lay.2.2.2.2.2.2.2.2.1] at hwm8; omega)
  exact ⟨u6, e6, hs6, ho6, heq6, hm6⟩

private lemma phase3_muxOut_exec (N : Machine) (g0 o0 n : ℕ) (u13 : AbsState 40 N)
    (hu13Lay : LayoutOk g0 o0 n u13) :
    ∃ u14, Exec N n (stForRange rLoop1 rNSq rRem1 rT0 (stSeqs [stCopy rArgB rK2 rT0, stAddTo rArgB rK2 rT0, .dec rArgB, stMul rT2 rLoop1 rArgB rT0 rT1, stCopy rArgA rMuxB rT0, stAddTo rArgA rT2 rT0, stAddTo rArgA rArgB rT0, .dec rArgA, stEmitCodeNat rArgA rT0])) u13 u14 ∧
      SameSim u13 u14 ∧
      u14.out = u13.out ++ (List.range (u13.regs rNSq)).flatMap (fun p => codeNat (muxOutGate g0 o0 n p)) ∧
      u14.maxReg ≤ max u13.maxReg (max (MPoly g0 o0 n) (u13.regs rNSq)) := by
  have hK2pos : 1 ≤ K2 o0 n := pow2Ceil_pos' (numBlocks o0 n)
  have hK_le_o0 : numBlocks o0 n ≤ o0 := Nat.div_le_self o0 (bs n)
  have hMP_basic : numBlocks o0 n ≤ MPoly g0 o0 n ∧ K2 o0 n ≤ MPoly g0 o0 n ∧
      2 * K2 o0 n ≤ MPoly g0 o0 n ∧ n * n ≤ MPoly g0 o0 n ∧ bs n ≤ MPoly g0 o0 n ∧
      g0 ≤ MPoly g0 o0 n ∧ o0 ≤ MPoly g0 o0 n ∧ n ≤ MPoly g0 o0 n ∧ 1 ≤ MPoly g0 o0 n ∧
      totalGates g0 o0 n + 1 ≤ MPoly g0 o0 n := by
    unfold MPoly bs; omega
  have hChain : notValidBase g0 o0 n ≤ anyBase g0 o0 n ∧
      anyBase g0 o0 n + 2 * K2 o0 n ≤ firstBase g0 o0 n + 1 ∧
      firstBase g0 o0 n ≤ muxBase g0 o0 n ∧
      muxBase g0 o0 n ≤ totalGates g0 o0 n := by
    unfold totalGates muxBase firstBase anyBase; omega
  obtain ⟨u14, e14, hs14, ho14, _, hm14⟩ :=
    stForRange_exec N n rLoop1 rNSq rRem1 rT0
      (stSeqs [stCopy rArgB rK2 rT0, stAddTo rArgB rK2 rT0, .dec rArgB, stMul rT2 rLoop1 rArgB rT0 rT1, stCopy rArgA rMuxB rT0, stAddTo rArgA rT2 rT0, stAddTo rArgA rArgB rT0, .dec rArgA, stEmitCodeNat rArgA rT0])
      23 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun p => codeNat (muxOutGate g0 o0 n p)) (MPoly g0 o0 n) u13
      (fun p st hp hst1 hsteq => by
        have hstLay : LayoutOk g0 o0 n st := LayoutOk_of_eq hu13Lay (hsteq.mono (by omega))
        rw [hu13Lay.2.2.2.2.2.1] at hp
        obtain ⟨w1, ew1, hsw1, how1, hw1b, _, _, hw1o, hwm1⟩ := stCopy_exec N n rArgB rK2 rT0 (by decide) (by decide) (by decide) st
        have hw1K2 : w1.regs rK2 = K2 o0 n := (hw1o rK2 (by decide) (by decide)).trans hstLay.2.2.2.2.2.2.2.2.1
        obtain ⟨w2, ew2, hsw2, how2, hw2b, _, _, hw2o, hwm2⟩ := stAddTo_exec N n rArgB rK2 rT0 (by decide) (by decide) (by decide) w1
        have ew3 := Exec.dec (n := n) rArgB w2
        set w3 : AbsState 40 N := { w2 with regs := Function.update w2.regs rArgB (w2.regs rArgB - 1) }
        have hw3b : w3.regs rArgB = muxStride o0 n := by
          simp only [w3, Function.update_self, hw2b, hw1b, hstLay.2.2.2.2.2.2.2.2.1, hw1K2]; unfold muxStride; omega
        have hw3P : w3.regs rLoop1 = p := by
          simp only [w3, Function.update_of_ne (show rLoop1 ≠ rArgB by decide)]
          rw [hw2o rLoop1 (by decide) (by decide), hw1o rLoop1 (by decide) (by decide), hst1]
        obtain ⟨w4, ew4, hsw4, how4, hw4t2, hw4o, hwm4⟩ :=
          stMul_exec N n rT2 rLoop1 rArgB rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) w3
        have hw4Mux : w4.regs rMuxB = muxBase g0 o0 n := by
          rw [hw4o rMuxB (by decide) (by decide) (by decide)]
          simp only [w3, Function.update_of_ne (show rMuxB ≠ rArgB by decide)]
          rw [hw2o rMuxB (by decide) (by decide), hw1o rMuxB (by decide) (by decide), hstLay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        obtain ⟨w5, ew5, hsw5, how5, hw5a, _, _, hw5o, hwm5⟩ := stCopy_exec N n rArgA rMuxB rT0 (by decide) (by decide) (by decide) w4
        have hw5t2 : w5.regs rT2 = p * muxStride o0 n := by rw [hw5o rT2 (by decide) (by decide), hw4t2, hw3P, hw3b]
        obtain ⟨w6, ew6, hsw6, how6, hw6a, _, _, hw6o, hwm6⟩ := stAddTo_exec N n rArgA rT2 rT0 (by decide) (by decide) (by decide) w5
        have hw6b : w6.regs rArgB = muxStride o0 n := by
          rw [hw6o rArgB (by decide) (by decide), hw5o rArgB (by decide) (by decide), hw4o rArgB (by decide) (by decide) (by decide), hw3b]
        obtain ⟨w7, ew7, hsw7, how7, hw7a, _, _, hw7o, hwm7⟩ := stAddTo_exec N n rArgA rArgB rT0 (by decide) (by decide) (by decide) w6
        have ew8 := Exec.dec (n := n) rArgA w7
        set w8 : AbsState 40 N := { w7 with regs := Function.update w7.regs rArgA (w7.regs rArgA - 1) }
        have hw8a : w8.regs rArgA = muxOutGate g0 o0 n p := by
          have hK2p : 1 ≤ K2 o0 n := pow2Ceil_pos' _
          simp only [w8, Function.update_self, hw7a, hw6a, hw5a, hw4Mux, hw5t2, hw6b]
          unfold muxOutGate muxStride
          generalize muxBase g0 o0 n = A; generalize K2 o0 n = K at hK2p ⊢; omega
        obtain ⟨w9, ew9, hsw9, how9, hw9o, hwm9⟩ := stEmitCodeNat_exec N n rArgA rT0 (by decide) w8
        have hw9eq31 : RegsEqBelow 31 st w9 := fun q hq => by
          have hqA : q ≠ rArgA := fun h => by subst h; simp [rArgA] at hq
          have hqB : q ≠ rArgB := fun h => by subst h; simp [rArgB] at hq
          have hqT0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
          have hqT1 : q ≠ rT1 := fun h => by subst h; simp [rT1] at hq
          have hqT2 : q ≠ rT2 := fun h => by subst h; simp [rT2] at hq
          rw [hw9o q hqT0]; simp only [w8, Function.update_of_ne hqA]
          rw [hw7o q hqA hqT0, hw6o q hqA hqT0, hw5o q hqA hqT0, hw4o q hqT2 hqT0 hqT1]
          simp only [w3, Function.update_of_ne hqB]
          rw [hw2o q hqB hqT0, hw1o q hqB hqT0]
        have hmux_le : muxBase g0 o0 n + p * muxStride o0 n + muxStride o0 n ≤ totalGates g0 o0 n := by
          have h1 : (p + 1) * muxStride o0 n ≤ (n * n) * muxStride o0 n := Nat.mul_le_mul_right _ hp
          rw [Nat.add_mul, one_mul] at h1
          unfold totalGates; omega
        refine ⟨w9, Exec.seq ew1 (Exec.seq ew2 (Exec.seq ew3 (Exec.seq ew4 (Exec.seq ew5 (Exec.seq ew6 (Exec.seq ew7 (Exec.seq ew8 ew9))))))),
          (((hsw1.trans hsw2).trans (hsw4.trans hsw5)).trans (hsw6.trans hsw7)).trans hsw9,
          by rw [how9, hw8a]; simp only [w8, how7, how6, how5, how4, w3, how2, how1],
          hw9eq31.mono (by omega), (hw9eq31 rLoop1 (by decide)).trans hst1, hw9eq31 rRem1 (by decide), ?_⟩
        rw [hstLay.2.2.2.2.2.2.2.2.1] at hwm1; rw [hw1b, hstLay.2.2.2.2.2.2.2.2.1, hw1K2] at hwm2
        rw [hw3P, hw3b] at hwm4; simp only [w3] at hwm4; rw [hw4Mux] at hwm5
        rw [hw5a, hw4Mux, hw5t2] at hwm6; rw [hw6a, hw5a, hw4Mux, hw5t2, hw6b] at hwm7
        rw [hw8a] at hwm9; simp only [w8] at hwm9
        have : muxOutGate g0 o0 n p ≤ totalGates g0 o0 n := by unfold muxOutGate muxStride at *; omega
        omega)
  exact ⟨u14, e14, hs14, ho14, hm14⟩

private lemma phase3Prog_exec (N : Machine) (g0 o0 n : ℕ) (s : AbsState 40 N)
    (hLay : LayoutOk g0 o0 n s) :
    ∃ s', Exec N n phase3Prog s s' ∧ SameSim s s' ∧
      s'.out = s.out ++ (selectorExtraGates g0 o0 n).flatMap encodeGate ++
        codeNat (bs n) ++ codeNat (anyGate g0 o0 n) ++
        (List.range (n * n)).flatMap (fun p => codeNat (muxOutGate g0 o0 n p)) ∧
      s'.maxReg ≤ max s.maxReg (MPoly g0 o0 n) := by
  have hK2pos : 1 ≤ K2 o0 n := pow2Ceil_pos' (numBlocks o0 n)
  have hK_le_o0 : numBlocks o0 n ≤ o0 := Nat.div_le_self o0 (bs n)
  have hMP_basic : numBlocks o0 n ≤ MPoly g0 o0 n ∧ K2 o0 n ≤ MPoly g0 o0 n ∧
      2 * K2 o0 n ≤ MPoly g0 o0 n ∧ n * n ≤ MPoly g0 o0 n ∧ bs n ≤ MPoly g0 o0 n ∧
      g0 ≤ MPoly g0 o0 n ∧ o0 ≤ MPoly g0 o0 n ∧ n ≤ MPoly g0 o0 n ∧ 1 ≤ MPoly g0 o0 n ∧
      totalGates g0 o0 n + 1 ≤ MPoly g0 o0 n := by
    unfold MPoly bs; omega
  have hChain : notValidBase g0 o0 n ≤ anyBase g0 o0 n ∧
      anyBase g0 o0 n + 2 * K2 o0 n ≤ firstBase g0 o0 n + 1 ∧
      firstBase g0 o0 n ≤ muxBase g0 o0 n ∧
      muxBase g0 o0 n ≤ totalGates g0 o0 n := by
    unfold totalGates muxBase firstBase anyBase; omega
  -- 1. All K blocks
  obtain ⟨u1, e1, hs1, ho1, heq1, hm1⟩ :=
    stForRange_exec N n rLoop1 rK rRem1 rT0 stEmitBlockGates 23 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun m => (blockGates g0 o0 n m).flatMap encodeGate) (MPoly g0 o0 n) s
      (fun m st hm hst1 hsteq => by
        have hstLay : LayoutOk g0 o0 n st := LayoutOk_of_eq hLay (hsteq.mono (by omega))
        rw [hLay.2.2.2.2.2.2.2.1] at hm
        obtain ⟨st', hex, hsim, hout, heq25, hmx⟩ := stEmitBlockGates_exec N g0 o0 n st hstLay (by rw [hst1]; exact hm)
        exact ⟨st', hex, hsim, by rw [hout, hst1], heq25.mono (by omega),
          (heq25 rLoop1 (by decide)).trans hst1, heq25 rRem1 (by decide), hmx⟩)
  have hu1Lay : LayoutOk g0 o0 n u1 := LayoutOk_of_eq hLay (heq1.mono (by omega))
  -- 2. notValidGates
  obtain ⟨u2, e2, hs2, ho2, heq2, hm2⟩ :=
    stForRange_exec N n rLoop1 rK rRem1 rT0
      (stSeqs [stComputeBlockValid rArgA rLoop1, stEmitNot rArgA rT0])
      23 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun m => encodeGate (.not (blockValidGate g0 o0 n m))) (MPoly g0 o0 n) u1
      (fun m st hm hst1 hsteq => by
        have hstLay : LayoutOk g0 o0 n st := LayoutOk_of_eq hu1Lay (hsteq.mono (by omega))
        rw [hu1Lay.2.2.2.2.2.2.2.1] at hm
        obtain ⟨v1, ev1, hsv1, hov1, hv1a, hv1o, hv1m⟩ :=
          stComputeBlockValid_exec N g0 o0 n rArgA rLoop1 (by decide) (by decide) (by decide) st hstLay (by rw [hst1]; exact hm)
        obtain ⟨v2, ev2, hsv2, hov2, hv2o, hv2m⟩ := stEmitNot_exec N n rArgA rT0 (by decide) v1
        have hv1a' : v1.regs rArgA = blockValidGate g0 o0 n m := by rw [hv1a, hst1]
        have hv2eq : RegsEqBelow 31 st v2 := fun q hq => by
          rw [hv2o q (fun h => by subst h; simp [rT0] at hq), hv1o q (fun h => by subst h; simp [rArgA] at hq) (by omega)]
        have hbv_le : blockValidGate g0 o0 n m ≤ MPoly g0 o0 n := by
          have h1 : (m + 1) * blockStride n ≤ numBlocks o0 n * blockStride n := Nat.mul_le_mul_right _ hm
          rw [Nat.add_mul, one_mul] at h1
          have hN2pos : 1 ≤ N2 n := pow2Ceil_pos' n
          have hbv : blockValidGate g0 o0 n m ≤ blocksBase g0 o0 + m * blockStride n + blockStride n := by
            unfold blockValidGate blockAndBase blockStride; omega
          unfold notValidBase at hChain; omega
        exact ⟨v2, Exec.seq ev1 ev2, hsv1.trans hsv2, by rw [hov2, hov1, hv1a'],
          hv2eq.mono (by omega), (hv2eq rLoop1 (by decide)).trans hst1, hv2eq rRem1 (by decide),
          by rw [hv1a'] at hv2m; omega⟩)
  have hu2Lay : LayoutOk g0 o0 n u2 := LayoutOk_of_eq hu1Lay (heq2.mono (by omega))
  -- 3. anyGates
  obtain ⟨u3, e3, hs3, ho3, heq3, hm3⟩ :=
    stForRange_exec N n rLoop1 rK2 rRem1 rT0
      (stSeqs [stCmpLt rCond rLoop1 rK rT0 rT1, .ifZero rCond (stEmitConst false) (stSeqs [stComputeBlockValid rArgA rLoop1, stEmitOr rArgA rG0 rT0])])
      23 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun m => encodeGate (if m < numBlocks o0 n then Gate.or (blockValidGate g0 o0 n m) (cF g0) else Gate.const false))
      (MPoly g0 o0 n) u2 (fun m st hm hst1 hsteq => by
        have hstLay : LayoutOk g0 o0 n st := LayoutOk_of_eq hu2Lay (hsteq.mono (by omega))
        rw [hu2Lay.2.2.2.2.2.2.2.2.1] at hm
        obtain ⟨v1, ev1, hsv1, hov1, hv1c, hv1o, hv1m⟩ :=
          stCmpLt_exec N n rCond rLoop1 rK rT0 rT1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st
        have hv1eq : RegsEqBelow 31 st v1 := fun q hq =>
          hv1o q (fun h => by subst h; simp [rCond] at hq) (fun h => by subst h; simp [rT0] at hq) (fun h => by subst h; simp [rT1] at hq)
        rw [hst1, hstLay.2.2.2.2.2.2.2.1] at hv1c hv1m
        by_cases hmK : m < numBlocks o0 n
        · have hnz : v1.regs rCond ≠ 0 := by rw [hv1c, if_pos hmK]; decide
          have hv1Lay : LayoutOk g0 o0 n v1 := LayoutOk_of_eq hstLay (hv1eq.mono (by omega))
          obtain ⟨v2, ev2, hsv2, hov2, hv2a, hv2o, hv2m⟩ :=
            stComputeBlockValid_exec N g0 o0 n rArgA rLoop1 (by decide) (by decide) (by decide) v1 hv1Lay (by rw [hv1eq rLoop1 (by decide), hst1]; exact hmK)
          obtain ⟨v3, ev3, hsv3, hov3, hv3o, hv3m⟩ := stEmitOr_exec N n rArgA rG0 rT0 (by decide) (by decide) v2
          have hv2a' : v2.regs rArgA = blockValidGate g0 o0 n m := by rw [hv2a, hv1eq rLoop1 (by decide), hst1]
          have hv2g0 : v2.regs rG0 = g0 := (hv2o rG0 (by decide) (by decide)).trans hv1Lay.2.1
          have hv3eq : RegsEqBelow 31 st v3 := hv1eq.trans (fun q hq => by
            rw [hv3o q (fun h => by subst h; simp [rT0] at hq), hv2o q (fun h => by subst h; simp [rArgA] at hq) (by omega)])
          have hbv_le : blockValidGate g0 o0 n m ≤ MPoly g0 o0 n := by
            have h1 : (m + 1) * blockStride n ≤ numBlocks o0 n * blockStride n := Nat.mul_le_mul_right _ hmK
            rw [Nat.add_mul, one_mul] at h1
            have hN2pos : 1 ≤ N2 n := pow2Ceil_pos' n
            have hbv : blockValidGate g0 o0 n m ≤ blocksBase g0 o0 + m * blockStride n + blockStride n := by
              unfold blockValidGate blockAndBase blockStride; omega
            unfold notValidBase at hChain; omega
          refine ⟨v3, Exec.seq ev1 (Exec.ifZero_false hnz (Exec.seq ev2 ev3)), (hsv1.trans hsv2).trans hsv3,
            by rw [hov3, hov2, hov1, hv2a', hv2g0, if_pos hmK]; rfl,
            hv3eq.mono (by omega), (hv3eq rLoop1 (by decide)).trans hst1, hv3eq rRem1 (by decide),
            by rw [hv2a', hv2g0] at hv3m; omega⟩
        · have hz : v1.regs rCond = 0 := by rw [hv1c, if_neg hmK]
          obtain ⟨v2, ev2, hsv2, hov2, hv2r, hv2m⟩ := stEmitConst_exec N n false v1
          have hv2eq : RegsEqBelow 31 st v2 := fun q hq => by rw [hv2r, hv1eq q hq]
          refine ⟨v2, Exec.seq ev1 (Exec.ifZero_true hz ev2), hsv1.trans hsv2,
            by rw [hov2, hov1, if_neg hmK], hv2eq.mono (by omega),
            (hv2eq rLoop1 (by decide)).trans hst1, hv2eq rRem1 (by decide), by omega⟩)
  have hu3Lay : LayoutOk g0 o0 n u3 := LayoutOk_of_eq hu2Lay (heq3.mono (by omega))
  obtain ⟨u4, e4, hs4, ho4, heq4, hm4⟩ :=
    stEmitFlatTree_exec N n true rAnyB rK2 (by decide) (by decide) u3 (by rw [hu3Lay.2.2.2.2.2.2.2.2.1]; exact hK2pos)
  have hu4Lay : LayoutOk g0 o0 n u4 := LayoutOk_of_eq hu3Lay (heq4.mono (by omega))
  -- 4. firstBlockGates
  obtain ⟨u5, e5, hs5, ho5, heq5, hm5⟩ := phase3_first_exec N g0 o0 n u4 hu4Lay
  have hu5Lay : LayoutOk g0 o0 n u5 := LayoutOk_of_eq hu4Lay (heq5.mono (by omega))
  -- 5. muxBitGates
  obtain ⟨u6, e6, hs6, ho6, heq6, hm6⟩ := phase3_mux_exec N g0 o0 n u5 hu5Lay
  have hu6Lay : LayoutOk g0 o0 n u6 := LayoutOk_of_eq hu5Lay (heq6.mono (by omega))
  -- 6. Outputs: codeNat (bs n), codeNat (anyGate), codeNat (muxOutGate p)
  obtain ⟨u7, e7, hs7, ho7, hu7o, hm7⟩ := stEmitCodeNat_exec N n rBS rT0 (by decide) u6
  have hu7Lay : LayoutOk g0 o0 n u7 := LayoutOk_of_eq hu6Lay (fun q hq => hu7o q (fun h => by subst h; simp [rT0] at hq))
  obtain ⟨u8, e8, hs8, ho8, hu8a, _, _, hu8o, hm8⟩ := stCopy_exec N n rArgA rAnyB rT0 (by decide) (by decide) (by decide) u7
  have hu8K2 : u8.regs rK2 = K2 o0 n := (hu8o rK2 (by decide) (by decide)).trans hu7Lay.2.2.2.2.2.2.2.2.1
  obtain ⟨u9, e9, hs9, ho9, hu9a, _, _, hu9o, hm9⟩ := stAddTo_exec N n rArgA rK2 rT0 (by decide) (by decide) (by decide) u8
  have hu9K2 : u9.regs rK2 = K2 o0 n := (hu9o rK2 (by decide) (by decide)).trans hu8K2
  obtain ⟨u10, e10, hs10, ho10, hu10a, _, _, hu10o, hm10⟩ := stAddTo_exec N n rArgA rK2 rT0 (by decide) (by decide) (by decide) u9
  have e11 := Exec.dec (n := n) rArgA u10
  set u11 : AbsState 40 N := { u10 with regs := Function.update u10.regs rArgA (u10.regs rArgA - 1) }
  have e12 := Exec.dec (n := n) rArgA u11
  set u12 : AbsState 40 N := { u11 with regs := Function.update u11.regs rArgA (u11.regs rArgA - 1) }
  have hu12a : u12.regs rArgA = anyGate g0 o0 n := by
    have hK2p : 1 ≤ K2 o0 n := pow2Ceil_pos' _
    simp only [u12, u11, Function.update_self, hu10a, hu9a, hu8a, hu7Lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hu8K2, hu9K2]
    unfold anyGate; generalize anyBase g0 o0 n = A; generalize K2 o0 n = K at hK2p ⊢; omega
  obtain ⟨u13, e13, hs13, ho13, hu13o, hm13⟩ := stEmitCodeNat_exec N n rArgA rT0 (by decide) u12
  have hu13Lay : LayoutOk g0 o0 n u13 := LayoutOk_of_eq hu7Lay (fun q hq => by
    have hqA : q ≠ rArgA := fun h => by subst h; simp [rArgA] at hq
    have hqT0 : q ≠ rT0 := fun h => by subst h; simp [rT0] at hq
    rw [hu13o q hqT0]; simp only [u12, u11, Function.update_of_ne hqA]
    rw [hu10o q hqA hqT0, hu9o q hqA hqT0, hu8o q hqA hqT0])
  obtain ⟨u14, e14, hs14, ho14, hm14⟩ := phase3_muxOut_exec N g0 o0 n u13 hu13Lay
  refine ⟨u14, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 (Exec.seq e4 (Exec.seq e5 (Exec.seq e6
    (Exec.seq e7 (Exec.seq e8 (Exec.seq e9 (Exec.seq e10 (Exec.seq e11 (Exec.seq e12 (Exec.seq e13 e14)))))))))))),
    ((((hs1.trans hs2).trans (hs3.trans hs4)).trans ((hs5.trans hs6).trans (hs7.trans hs8))).trans
      ((hs9.trans hs10).trans hs13)).trans hs14, ?_, ?_⟩
  · rw [ho14, ho13, hu12a]; simp only [u12, u11, ho10, ho9, ho8, ho7, ho6, ho5, ho4, ho3, ho2, ho1]
    rw [hu13Lay.2.2.2.2.2.1, hu6Lay.2.2.2.2.2.2.1, hu5Lay.2.2.2.2.2.1, hu4Lay.2.2.2.2.2.2.2.1,
      hu3Lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hu3Lay.2.2.2.2.2.2.2.2.1, hu2Lay.2.2.2.2.2.2.2.2.1,
      hu1Lay.2.2.2.2.2.2.2.1, hLay.2.2.2.2.2.2.2.1]
    simp only [selectorExtraGates, notValidGates, anyGates, List.flatMap_append, List.flatMap_map,
      list_flatMap_flatMap, List.append_assoc]
  · rw [hLay.2.2.2.2.2.2.2.1] at hm1; rw [hu1Lay.2.2.2.2.2.2.2.1] at hm2; rw [hu2Lay.2.2.2.2.2.2.2.2.1] at hm3
    rw [hu3Lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hu3Lay.2.2.2.2.2.2.2.2.1] at hm4
    rw [hu4Lay.2.2.2.2.2.2.2.1] at hm5; rw [hu5Lay.2.2.2.2.2.1] at hm6
    rw [hu6Lay.2.2.2.2.2.2.1] at hm7; rw [hu7Lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm8
    rw [hu8a, hu7Lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hu8K2] at hm9
    rw [hu9a, hu8a, hu7Lay.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hu8K2, hu9K2] at hm10
    rw [hu12a] at hm13; simp only [u12, u11] at hm13; rw [hu13Lay.2.2.2.2.2.1] at hm14
    have : anyGate g0 o0 n ≤ totalGates g0 o0 n := by unfold anyGate; omega
    omega

private lemma selectorProg_exec (N : Machine) (D : Circuit) (n t_min W_in : ℕ)
    (ht_out : (run N (List.replicate n true) t_min).output = encodeCircuit D)
    (ht_none : ∀ k < t_min, (run N (List.replicate n true) k).halted = none)
    (hin_le : ∀ k ≤ t_min, (run N (List.replicate n true) k).inputPos ≤ W_in)
    (hvis_mono : ∀ k ≤ t_min, (run N (List.replicate n true) k).visited ⊆ (run N (List.replicate n true) t_min).visited)
    (hg_len : (selectorCircuit D n).gates.length = totalGates D.gates.length D.outs.length n) :
    ∃ sEnd, Exec N n selectorProg (absInit 40 N) sEnd ∧
      sEnd.out = encodeCircuit (selectorCircuit D n) ∧
      sEnd.bankVis 0 ⊆ (run N (List.replicate n true) t_min).visited ∧
      sEnd.bankVis 1 ⊆ (run N (List.replicate n true) t_min).visited ∧
      sEnd.maxReg ≤ max W_in (MPoly D.gates.length D.outs.length n) := by
  obtain ⟨s1, e1, h1N, h1G0, h1O0, h1In, h1H, h1Q, h1Out, h1V0, h1B1p, h1B1t, h1B1v, h1m⟩ :=
    pass1Prog_exec N D n t_min W_in ht_out ht_none hin_le hvis_mono
  obtain ⟨s2, e2, hs2, ho2, h2Lay, h2In, h2H, h2m⟩ :=
    computeLayoutProg_exec N D.gates.length D.outs.length n s1 h1N h1G0 h1O0 h1In h1H
  obtain ⟨s3, e3, h3Lay, h3V0, h3V1, h3Out, h3m⟩ :=
    pass2Prog_exec N D n t_min W_in ht_out ht_none hin_le hvis_mono s2 h2Lay h2In h2H
      (hs2.2.1.trans h1Q) (ho2.trans h1Out)
      (hs2.2.2.1.symm ▸ h1B1p) (hs2.2.2.2.1.symm ▸ h1B1t) (hs2.2.2.2.2.symm ▸ h1B1v)
  obtain ⟨s4, e4, hs4, ho4, h4m⟩ :=
    phase3Prog_exec N D.gates.length D.outs.length n s3 h3Lay
  refine ⟨s4, Exec.seq e1 (Exec.seq e2 (Exec.seq e3 e4)), ?_, ?_, ?_, ?_⟩
  · rw [ho4, h3Out]
    have ho_len : (selectorCircuit D n).outs.length = bs n := by
      simp [selectorCircuit, bs, Nat.add_comm]
    unfold encodeCircuit
    rw [hg_len, ho_len]
    simp only [selectorCircuit, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.flatMap_map, List.append_assoc]
  · rw [hs4.2.2.2.2, h3V0, hs2.2.2.2.2]; exact h1V0
  · rw [hs4.2.2.2.2]; exact h3V1
  · have hMP_p1 : n ≤ MPoly D.gates.length D.outs.length n ∧
        D.gates.length ≤ MPoly D.gates.length D.outs.length n ∧
        D.outs.length ≤ MPoly D.gates.length D.outs.length n ∧
        4 ≤ MPoly D.gates.length D.outs.length n := by unfold MPoly; omega
    omega


/-! ## Section C: Asymptotic Bounds and Main Proof -/

private lemma bitLen_le_of_lt_pow {m K : ℕ} (h : m < 2 ^ K) : bitLen m ≤ K := by
  unfold bitLen
  split_ifs with hm
  · exact Nat.zero_le K
  · by_contra hgt
    have hK : K ≤ Nat.log2 m := by omega
    have h1 : 2 ^ K ≤ 2 ^ Nat.log2 m := Nat.pow_le_pow_right (by omega) hK
    have h2 : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm
    omega

private lemma bitLen_add_le (a b : ℕ) : bitLen (a + b) ≤ max (bitLen a) (bitLen b) + 1 := by
  apply bitLen_le_of_lt_pow
  set M := max (bitLen a) (bitLen b)
  have ha : a < 2 ^ M := (lt_two_pow_bitLen a).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ M := (lt_two_pow_bitLen b).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hpow : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [Nat.pow_succ]; omega
  omega

private lemma bitLen_mul_le (a b : ℕ) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  apply bitLen_le_of_lt_pow
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 : a < 2 ^ bitLen a := lt_two_pow_bitLen a
      have h2 : b < 2 ^ bitLen b := lt_two_pow_bitLen b
      have hmul : a * b < 2 ^ bitLen a * 2 ^ bitLen b := by
        calc a * b < a * 2 ^ bitLen b := Nat.mul_lt_mul_of_pos_left h2 (Nat.pos_of_ne_zero ha)
          _ ≤ 2 ^ bitLen a * 2 ^ bitLen b := Nat.mul_le_mul_right _ (Nat.le_of_lt h1)
      simpa [Nat.pow_add] using hmul

private lemma bitLen_pow_le (a p : ℕ) : bitLen (a ^ p) ≤ p * bitLen a + 1 := by
  apply bitLen_le_of_lt_pow
  by_cases hp : p = 0
  · subst hp; simp
  · have h1 : a ^ p < (2 ^ bitLen a) ^ p := Nat.pow_lt_pow_left (lt_two_pow_bitLen a) hp
    have h2 : (2 ^ bitLen a) ^ p = 2 ^ (p * bitLen a) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    have h3 : 2 ^ (p * bitLen a) ≤ 2 ^ (p * bitLen a + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma bitLen_max_le (a b : ℕ) : bitLen (max a b) ≤ bitLen a + bitLen b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private lemma pow2CeilLog_le_bitLen (m : ℕ) : pow2CeilLog m ≤ bitLen m := by
  unfold pow2CeilLog
  split_ifs with h1
  · exact Nat.zero_le _
  · have hbm : bitLen (m - 1) ≤ bitLen m := bitLen_mono (by omega)
    have hm1 : m - 1 ≠ 0 := by omega
    simp only [bitLen, hm1, ↓reduceIte] at hbm
    exact hbm

private lemma MPoly_le_poly (g0 o0 n B e : ℕ)
    (hg0 : g0 ≤ (B + 1) * (n + 2) ^ e) (ho0 : o0 ≤ (B + 1) * (n + 2) ^ e) :
    MPoly g0 o0 n ≤ 160 * (B + 1) ^ 2 * (n + 2) ^ (2 * e + 3) := by
  have htot := totalGates_le_poly g0 o0 n B e hg0 ho0
  have hN : N2 n ≤ 2 * (n + 2) := by have := pow2Ceil_le n; unfold N2; omega
  have hN2 : N2 n * N2 n ≤ 4 * (n + 2) ^ 2 := by nlinarith
  have hKnum : numBlocks o0 n ≤ o0 := Nat.div_le_self o0 (bs n)
  have hK2 : K2 o0 n ≤ 3 * ((B + 1) * (n + 2) ^ e) := by
    have h1 : K2 o0 n ≤ 2 * numBlocks o0 n + 1 := pow2Ceil_le _
    have hpow : 1 ≤ (B + 1) * (n + 2) ^ e := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  have hrowS : rowStride n ≤ 12 * (n + 2) ^ 2 := by
    unfold rowStride rowHas1Len rowHas2Len
    have h1 : 2 * N2 n - 1 ≤ 2 * N2 n := Nat.sub_le _ _
    have h2 : 2 * (N2 n * N2 n) - 1 ≤ 2 * (N2 n * N2 n) := Nat.sub_le _ _
    have h3 : 2 * N2 n ≤ 4 * (n + 2) ^ 2 := by nlinarith
    have h4 : 2 ≤ 4 * (n + 2) ^ 2 := by nlinarith
    omega
  have hblkS : blockStride n ≤ 16 * (n + 2) ^ 3 := by
    unfold blockStride
    have h1 : n * rowStride n ≤ (n + 2) * (12 * (n + 2) ^ 2) := Nat.mul_le_mul (by omega) hrowS
    have h2 : 12 * (n + 2) ^ 3 = (n + 2) * (12 * (n + 2) ^ 2) := by ring
    have h3 : 2 * N2 n - 1 ≤ 2 * N2 n := Nat.sub_le _ _
    have h4 : 2 * N2 n ≤ 4 * (n + 2) ^ 3 := by nlinarith
    omega
  set P := (B + 1) ^ 2 * (n + 2) ^ (2 * e + 3)
  have hB1 : B + 1 ≤ (B + 1) ^ 2 := by nlinarith
  have hBpos : 1 ≤ (B + 1) ^ 2 := by nlinarith
  have hpow_e : (n + 2) ^ e ≤ (n + 2) ^ (2 * e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_3 : (n + 2) ^ 3 ≤ (n + 2) ^ (2 * e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_2 : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hA : (B + 1) * (n + 2) ^ e ≤ P := Nat.mul_le_mul hB1 hpow_e
  have h3P : (n + 2) ^ 3 ≤ P := by simpa using Nat.mul_le_mul hBpos hpow_3
  have h2P : (n + 2) ^ 2 ≤ P := hpow_2.trans h3P
  have h8P : 8 ≤ P := by
    have : 8 ≤ (n + 2) ^ 3 := by nlinarith
    omega
  have hnn : n * n ≤ (n + 2) ^ 2 := by nlinarith
  have hnP : n ≤ P := by
    have : n ≤ (n + 2) ^ 2 := by nlinarith
    omega
  have htot' : totalGates g0 o0 n ≤ 100 * P := by
    have : 100 * (B + 1) ^ 2 * (n + 2) ^ (2 * e + 3) = 100 * P := by ring
    omega
  have h160 : 160 * (B + 1) ^ 2 * (n + 2) ^ (2 * e + 3) = 160 * P := by ring
  rw [h160]
  unfold MPoly
  omega

private lemma h3_main : OMA.R_e_pm_nc_R1.H3 := by
  intro D N B e l hN
  let M : Machine := toMachine (compileStmt N selectorProg)
  let C_W : ℕ :=
    bitLen N.stateCount + N.workTapes * (bitLen (B + 1) + 1) + (B + 1) * bitLen N.symbolCount + 4
  let C_MP : ℕ := bitLen (160 * (B + 1) ^ 2) + 2 * e + 4
  let C_depth : ℕ := B + 1 + 12 + 2 * (bitLen (B + 1) + e + 1)
  let b : ℕ := max (100 * (B + 1) ^ 2) (max (40 * (C_W + C_MP + 3) + 2 * (B + 1)) C_depth)
  refine ⟨M, b, 2 * e + 3, max l 1, fun n => ?_⟩
  obtain ⟨t0, h0_halt, h0_out, h0_vis, h0_val, h0_g, h0_dep, h0_o⟩ := hN n
  obtain ⟨t_min, _, hrun_eq, _, hmin_none, hmin_in⟩ := inputPos_le_bound N n t0 h0_halt
  have ht_out : (run N (List.replicate n true) t_min).output = encodeCircuit (D n) :=
    hrun_eq ▸ h0_out
  have ht_vis : (run N (List.replicate n true) t_min).visited.card ≤ (B + 1) * (Nat.log2 (n + 2) + 1) :=
    hrun_eq ▸ h0_vis
  set V := (run N (List.replicate n true) t_min).visited.card
  set W_in := max n 1 + N.stateCount * V ^ N.workTapes * N.symbolCount ^ V
  have hL_pos : 1 ≤ Nat.log2 (n + 2) + 1 := by omega
  set L := Nat.log2 (n + 2) + 1
  have hbl_n2 : bitLen (n + 2) = L := by simp [bitLen, L]
  have hL_le_n2 : L ≤ n + 2 := by
    have hlog_lt : Nat.log2 (n + 2) < n + 2 :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (by omega))
    omega
  have hbl_L : bitLen L ≤ L := by
    calc bitLen L ≤ bitLen (n + 2) := bitLen_mono hL_le_n2
      _ = L := hbl_n2
  have hbl_Win : bitLen W_in ≤ C_W * L := by
    have hbl_max : bitLen (max n 1) ≤ L := by
      calc bitLen (max n 1) ≤ bitLen (n + 2) := bitLen_mono (by omega)
        _ = L := hbl_n2
    have hbl_V : bitLen V ≤ (bitLen (B + 1) + 1) * L := by
      have h1 : bitLen V ≤ bitLen ((B + 1) * L) := bitLen_mono ht_vis
      have h2 : bitLen ((B + 1) * L) ≤ bitLen (B + 1) + bitLen L := bitLen_mul_le _ _
      have h3 : bitLen (B + 1) ≤ bitLen (B + 1) * L := Nat.le_mul_of_pos_right _ (by omega)
      have h4 : (bitLen (B + 1) + 1) * L = bitLen (B + 1) * L + L := by ring
      omega
    have hbl_Vpow : bitLen (V ^ N.workTapes) ≤ N.workTapes * (bitLen (B + 1) + 1) * L + 1 := by
      have h1 := bitLen_pow_le V N.workTapes
      have h2 : N.workTapes * bitLen V ≤ N.workTapes * ((bitLen (B + 1) + 1) * L) :=
        Nat.mul_le_mul_left _ hbl_V
      have h3 : N.workTapes * ((bitLen (B + 1) + 1) * L) = N.workTapes * (bitLen (B + 1) + 1) * L := by ring
      omega
    have hbl_Spow : bitLen (N.symbolCount ^ V) ≤ (B + 1) * bitLen N.symbolCount * L + 1 := by
      have h1 := bitLen_pow_le N.symbolCount V
      have h2 : V * bitLen N.symbolCount ≤ ((B + 1) * L) * bitLen N.symbolCount :=
        Nat.mul_le_mul_right _ ht_vis
      have h3 : ((B + 1) * L) * bitLen N.symbolCount = (B + 1) * bitLen N.symbolCount * L := by ring
      omega
    have hbl_prod : bitLen (N.stateCount * V ^ N.workTapes * N.symbolCount ^ V) ≤
        bitLen N.stateCount + bitLen (V ^ N.workTapes) + bitLen (N.symbolCount ^ V) := by
      have h1 := bitLen_mul_le (N.stateCount * V ^ N.workTapes) (N.symbolCount ^ V)
      have h2 := bitLen_mul_le N.stateCount (V ^ N.workTapes)
      omega
    have hbl_sum : bitLen W_in ≤ max (bitLen (max n 1))
        (bitLen (N.stateCount * V ^ N.workTapes * N.symbolCount ^ V)) + 1 :=
      bitLen_add_le (max n 1) (N.stateCount * V ^ N.workTapes * N.symbolCount ^ V)
    have hst_le : bitLen N.stateCount ≤ bitLen N.stateCount * L := Nat.le_mul_of_pos_right _ (by omega)
    have hCW_exp : C_W * L =
        bitLen N.stateCount * L + N.workTapes * (bitLen (B + 1) + 1) * L +
        (B + 1) * bitLen N.symbolCount * L + 4 * L := by
      dsimp only [C_W]; ring
    omega
  have hbl_MP : bitLen (MPoly (D n).gates.length (D n).outs.length n) ≤ C_MP * L := by
    have h1 := bitLen_mono (MPoly_le_poly (D n).gates.length (D n).outs.length n B e h0_g h0_o)
    have h2 := bitLen_mul_le (160 * (B + 1) ^ 2) ((n + 2) ^ (2 * e + 3))
    have h3 := bitLen_pow_le (n + 2) (2 * e + 3)
    rw [hbl_n2] at h3
    have h4 : bitLen (160 * (B + 1) ^ 2) ≤ bitLen (160 * (B + 1) ^ 2) * L :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hCMP_exp : C_MP * L = bitLen (160 * (B + 1) ^ 2) * L + (2 * e + 3) * L + L := by
      dsimp only [C_MP]; ring
    omega
  obtain ⟨sEnd, hex, hsEnd_out, hsEnd_v0, hsEnd_v1, hsEnd_maxReg⟩ :=
    selectorProg_exec N (D n) n t_min W_in ht_out hmin_none hmin_in
      (fun k hk => run_visited_mono N _ hk) (selectorCircuit_gates_length (D n) n)
  obtain ⟨t, ht_halt, ht_out', ht_vis'⟩ := toMachine_sound N n selectorProg sEnd hex
  refine ⟨selectorCircuit (D n) n, t, ht_halt, ht_out'.trans hsEnd_out, ?_,
    selectorCircuit_valid (D n) n h0_val, ?_, ?_,
    selectorCircuit_outs_length (D n) n,
    selectorCircuit_correct (D n) n h0_val⟩
  · have hv0 : (sEnd.bankVis 0).card ≤ V := Finset.card_le_card hsEnd_v0
    have hv1 : (sEnd.bankVis 1).card ≤ V := Finset.card_le_card hsEnd_v1
    have hbl_mr : bitLen sEnd.maxReg ≤ (C_W + C_MP) * L := by
      have h1 := bitLen_mono hsEnd_maxReg
      have h2 := bitLen_max_le W_in (MPoly (D n).gates.length (D n).outs.length n)
      have h3 : (C_W + C_MP) * L = C_W * L + C_MP * L := by ring
      omega
    have hb_sp : 40 * (C_W + C_MP + 3) + 2 * (B + 1) ≤ b + 1 := by
      have : 40 * (C_W + C_MP + 3) + 2 * (B + 1) ≤ b :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hmul : (40 * (C_W + C_MP + 3) + 2 * (B + 1)) * L ≤ (b + 1) * L :=
      Nat.mul_le_mul_right L hb_sp
    have hexp : (40 * (C_W + C_MP + 3) + 2 * (B + 1)) * L =
        40 * ((C_W + C_MP) * L) + 120 * L + 2 * ((B + 1) * L) := by ring
    dsimp only [M]
    omega
  · rw [selectorCircuit_gates_length]
    have htg := totalGates_le_poly (D n).gates.length (D n).outs.length n B e h0_g h0_o
    have hb_g : 100 * (B + 1) ^ 2 ≤ b + 1 := by
      have : 100 * (B + 1) ^ 2 ≤ b := le_max_left _ _
      omega
    exact htg.trans (Nat.mul_le_mul_right _ hb_g)
  · have hdep := selectorCircuit_depth_le (D n) n h0_val
    have hL_l : L ^ l ≤ L ^ (max l 1) := Nat.pow_le_pow_right (by omega) (le_max_left l 1)
    have hL_1 : L ≤ L ^ (max l 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < L) (le_max_right l 1)
    have hp1 : pow2CeilLog n ≤ L := pow2CeilLog_le n
    have hp2 : pow2CeilLog (numBlocks (D n).outs.length n) ≤ (bitLen (B + 1) + e + 1) * L := by
      have h1 := pow2CeilLog_le_bitLen (numBlocks (D n).outs.length n)
      have h2 : numBlocks (D n).outs.length n ≤ (B + 1) * (n + 2) ^ e :=
        (Nat.div_le_self _ _).trans h0_o
      have h3 := bitLen_mono h2
      have h4 := bitLen_mul_le (B + 1) ((n + 2) ^ e)
      have h5 := bitLen_pow_le (n + 2) e
      rw [hbl_n2] at h5
      have h6 : bitLen (B + 1) ≤ bitLen (B + 1) * L := Nat.le_mul_of_pos_right _ (by omega)
      have hexp : (bitLen (B + 1) + e + 1) * L = bitLen (B + 1) * L + e * L + L := by ring
      omega
    have hdepD : circuitDepth (D n) ≤ (B + 1) * L ^ (max l 1) :=
      h0_dep.trans (Nat.mul_le_mul_left _ hL_l)
    have hrem : 9 + 3 * pow2CeilLog n + 2 * pow2CeilLog (numBlocks (D n).outs.length n) ≤
        (12 + 2 * (bitLen (B + 1) + e + 1)) * L ^ (max l 1) := by
      have hsum : 9 + 3 * pow2CeilLog n + 2 * pow2CeilLog (numBlocks (D n).outs.length n) ≤
          (12 + 2 * (bitLen (B + 1) + e + 1)) * L := by
        have hexp : (12 + 2 * (bitLen (B + 1) + e + 1)) * L =
            12 * L + 2 * ((bitLen (B + 1) + e + 1) * L) := by ring
        omega
      exact hsum.trans (Nat.mul_le_mul_left _ hL_1)
    have hb_d : C_depth ≤ b + 1 := by
      have : C_depth ≤ b := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have hmul : C_depth * L ^ (max l 1) ≤ (b + 1) * L ^ (max l 1) :=
      Nat.mul_le_mul_right _ hb_d
    have hexp : C_depth * L ^ (max l 1) =
        (B + 1) * L ^ (max l 1) + (12 + 2 * (bitLen (B + 1) + e + 1)) * L ^ (max l 1) := by
      dsimp only [C_depth]; ring
    omega

end EPMNC_H3

theorem OMA.solution : OMA.R_e_pm_nc_R1.H3 :=
  EPMNC_H3.h3_main
