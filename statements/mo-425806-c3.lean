-- corrects: mo-425806-c2
import Mathlib

/-!
# Complexity of counting Latin squares

Source: https://mathoverflow.net/questions/425806

The question asks whether counting Latin squares of order `n` is `#P`-complete. The prior edition
`mo-425806-c2` only established combinatorial identities relating one-row extensions of Latin
rectangles to permanents of `(0,1)`-matrices, without formalizing Turing machines, `#P`,
reductions, or a complexity classification of the Latin-square counting problem.

This edition formalizes the full complexity classification with explicit encoding and reductions:

* **Problem and encoding**: A Latin square of order `n` is an `n × n` array `S : Fin n → Fin n → Fin n`
  whose rows and columns are injective (hence bijective on `Fin n`), and `latinSquareCount n` is the
  number of labelled Latin squares of order `n`. Because a Latin square has `n^2` entries and
  `latinSquareCount n` has `Θ(n^2 log n)` bits, membership in `#P` requires `n` to be given in unary.
  We define `countLatinUnary : BitString → ℕ` to map `1^n` (`List.replicate n true`) to
  `latinSquareCount n`, and every non-unary bitstring to `0`. Natural-number outputs are encoded in
  standard little-endian binary via `Nat.bits`.
* **Computation model**: Standard deterministic multi-tape Turing machines (`TM`) with a finite
  state set, a read-only input tape, `k` two-way infinite work tapes over a finite alphabet
  `Fin (a + 1)` (`0` blank), and a write-only output tape. Function-oracle Turing machines
  (`OracleTM`) add a write-only query tape and a read-only oracle answer tape; executing `.query q`
  replaces the answer tape with `Nat.bits (oracle query)`, resets the answer head, clears the query
  tape, and enters state `q` in one step.
* **Complexity classes and reductions**:
  - `InP L` and `InFP f`: decided/computed in binary by a deterministic polynomial-time `TM`.
  - `InNP L` and `InSharpP f`: existence / count of witnesses `w : Fin (p.eval x.length) → Bool`
    accepted by a deterministic polynomial-time verifier on `pair x (List.ofFn w)` (equivalent to
    accepting paths of a nondeterministic polynomial-time Turing machine).
  - `InPPoly L` and `InFPPoly f`: decided/computed in polynomial time with polynomial-length advice
    depending only on the input length `x.length`.
  - `PolyTuringReduces f g`: polynomial-time Turing (Cook) reduction via an `OracleTM` with oracle
    `g`. `IsSharpPHard g` requires every `f ∈ #P` to Turing-reduce to `g`, and `IsSharpPComplete g`
    requires `InSharpP g ∧ IsSharpPHard g`.
* **Main result**:
  1. `countLatinUnary` is in `#P`.
  2. If `countLatinUnary` is `#P`-hard under polynomial-time Turing reductions, then `#P ⊆ FP/poly`
     and `NP ⊆ P/poly`.
  3. Consequently, assuming `NP ⊈ P/poly`, `countLatinUnary` is not `#P`-complete.
-/

namespace OMA.S_mo_425806_c3

/-- Binary strings. -/
abbrev BitString := List Bool

/-- `S` is a Latin square of order `n`: every row and every column is injective on `Fin n`. -/
def IsLatinSquare {n : ℕ} (S : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (S i)) ∧ (∀ j, Function.Injective fun i => S i j)

/-- The number of labelled Latin squares of order `n`. -/
noncomputable def latinSquareCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Fin n → Fin n → Fin n => IsLatinSquare S).card

/-- Unary-encoded Latin-square counting problem: maps `1^n` to `latinSquareCount n`, and
non-unary bitstrings to `0`. -/
noncomputable def countLatinUnary (x : BitString) : ℕ :=
  if x.all (· = true) then latinSquareCount x.length else 0

/-- Head movement direction on a tape. -/
inductive Direction where
  | back | stay | forward

/-- Position after moving one step in direction `d`. -/
def moved (i : ℤ) : Direction → ℤ
  | .back => i - 1
  | .stay => i
  | .forward => i + 1

/-- Symbol read from a read-only binary tape. -/
inductive InputSymbol where
  | beforeInput | afterInput | digit (b : Bool)

/-- Read the read-only tape `x` at integer position `i` (`1`-indexed bits, `≤ 0` before input,
`> x.length` after input). -/
def readInput (x : BitString) (i : ℤ) : InputSymbol :=
  if i ≤ 0 then .beforeInput
  else match x[i.toNat - 1]? with
    | none => .afterInput
    | some b => .digit b

/-- Transition action of a deterministic multi-tape Turing machine. -/
inductive Action (Q : Type) (a k : ℕ) where
  | finish (yes : Bool)
  | proceed (nextState : Q) (inputMove : Direction)
      (symbols : Fin k → Fin (a + 1)) (moves : Fin k → Direction)
      (outputBit : Option Bool)

/-- A deterministic multi-tape Turing machine with finite state set `Q`, read-only input tape,
`k` two-way infinite work tapes over alphabet `Fin (a + 1)`, and write-only output tape. -/
structure TM where
  Q : Type
  [finQ : Fintype Q]
  init : Q
  a : ℕ
  k : ℕ
  table : Q → InputSymbol → (Fin k → Fin (a + 1)) → Action Q a k

/-- Instantaneous configuration of `M : TM`. -/
structure Config (M : TM) where
  state : M.Q
  inputPos : ℤ
  heads : Fin M.k → ℤ
  cells : Fin M.k → ℤ → Fin (M.a + 1)
  outRev : BitString

/-- Run `M : TM` on input `x` for at most `t` steps from configuration `z`. -/
def runFor (M : TM) (x : BitString) : ℕ → Config M → Option (Bool × BitString)
  | 0, _ => none
  | t + 1, z =>
    match M.table z.state (readInput x z.inputPos) (fun j => z.cells j (z.heads j)) with
    | .finish answer => some (answer, z.outRev.reverse)
    | .proceed q dir write shift emit =>
      let out := match emit with
        | none => z.outRev
        | some b => b :: z.outRev
      runFor M x t
        ⟨q, moved z.inputPos dir, fun j => moved (z.heads j) (shift j),
          fun j i => if i = z.heads j then write j else z.cells j i, out⟩

/-- Run `M : TM` from its initial configuration on input `x` for at most `t` steps. -/
def run (M : TM) (x : BitString) (t : ℕ) : Option (Bool × BitString) :=
  runFor M x t ⟨M.init, 0, fun _ => 0, fun _ _ => 0, []⟩

/-- Transition action of a deterministic multi-tape function-oracle Turing machine. -/
inductive OracleAction (Q : Type) (a k : ℕ) where
  | finish (yes : Bool)
  | proceed (nextState : Q) (inputMove : Direction) (ansMove : Direction)
      (symbols : Fin k → Fin (a + 1)) (moves : Fin k → Direction)
      (outputBit : Option Bool) (queryBit : Option Bool)
  | query (nextState : Q)

/-- A deterministic multi-tape Turing machine with a write-only oracle query tape and a read-only
oracle answer tape. -/
structure OracleTM where
  Q : Type
  [finQ : Fintype Q]
  init : Q
  a : ℕ
  k : ℕ
  table : Q → InputSymbol → InputSymbol → (Fin k → Fin (a + 1)) → OracleAction Q a k

/-- Instantaneous configuration of `M : OracleTM`. -/
structure OracleConfig (M : OracleTM) where
  state : M.Q
  inputPos : ℤ
  ansPos : ℤ
  heads : Fin M.k → ℤ
  cells : Fin M.k → ℤ → Fin (M.a + 1)
  ansTape : BitString
  queryRev : BitString
  outRev : BitString

/-- Run `M : OracleTM` with function oracle `oracle : BitString → ℕ` on input `x` for at most `t`
steps from configuration `z`. Executing `.query q` replaces the answer tape with
`Nat.bits (oracle query)`, resets `ansPos` to `0`, and clears the query tape. -/
def runOracleFor (M : OracleTM) (oracle : BitString → ℕ) (x : BitString) :
    ℕ → OracleConfig M → Option (Bool × BitString)
  | 0, _ => none
  | t + 1, z =>
    match M.table z.state (readInput x z.inputPos) (readInput z.ansTape z.ansPos)
        (fun j => z.cells j (z.heads j)) with
    | .finish answer => some (answer, z.outRev.reverse)
    | .proceed q inDir ansDir write shift emit qbit =>
      let out := match emit with
        | none => z.outRev
        | some b => b :: z.outRev
      let qry := match qbit with
        | none => z.queryRev
        | some b => b :: z.queryRev
      runOracleFor M oracle x t
        ⟨q, moved z.inputPos inDir, moved z.ansPos ansDir,
          fun j => moved (z.heads j) (shift j),
          fun j i => if i = z.heads j then write j else z.cells j i,
          z.ansTape, qry, out⟩
    | .query q =>
      runOracleFor M oracle x t
        ⟨q, z.inputPos, 0, z.heads, z.cells,
          Nat.bits (oracle z.queryRev.reverse), [], z.outRev⟩

/-- Run `M : OracleTM` from its initial configuration with oracle `oracle` on input `x` for at
most `t` steps. -/
def runOracle (M : OracleTM) (oracle : BitString → ℕ) (x : BitString) (t : ℕ) :
    Option (Bool × BitString) :=
  runOracleFor M oracle x t ⟨M.init, 0, 0, fun _ => 0, fun _ _ => 0, [], [], []⟩

/-- Prefix-free pairing of two bitstrings: each bit `b` of `x` becomes `[true, b]`, followed by
separator `[false, false]` and then `w`. -/
def pair (x w : BitString) : BitString :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ w

/-- Language `L` is in `P`: decided by a deterministic polynomial-time `TM`. -/
def InP (L : BitString → Prop) : Prop :=
  ∃ (M : TM) (p : Polynomial ℕ), ∀ x : BitString,
    ∃ (b : Bool) (out : BitString),
      run M x (p.eval x.length) = some (b, out) ∧ (b = true ↔ L x)

/-- Language `L` is in `NP`: there exist a polynomial-time verifier `V` and polynomial `p` such
that `x ∈ L` iff some witness `w` of length `p(|x|)` satisfies `V (pair x w)`. -/
def InNP (L : BitString → Prop) : Prop :=
  ∃ (V : BitString → Prop) (p : Polynomial ℕ), InP V ∧
    ∀ x : BitString, L x ↔ ∃ w : Fin (p.eval x.length) → Bool, V (pair x (List.ofFn w))

/-- Function `f : BitString → ℕ` is in `#P`: there exist a polynomial-time verifier `V` and
polynomial `p` such that `f x` counts witnesses `w` of length `p(|x|)` satisfying
`V (pair x w)`. -/
def InSharpP (f : BitString → ℕ) : Prop :=
  ∃ (V : BitString → Prop) (p : Polynomial ℕ), InP V ∧
    ∀ x : BitString,
      f x = by
        classical
        exact (Finset.univ.filter fun w : Fin (p.eval x.length) → Bool =>
          V (pair x (List.ofFn w))).card

/-- Language `L` is in `P/poly`: decided in polynomial time using polynomial-length advice
depending only on the input length. -/
def InPPoly (L : BitString → Prop) : Prop :=
  ∃ (M : TM) (p q : Polynomial ℕ) (adv : ℕ → BitString),
    (∀ n, (adv n).length ≤ p.eval n) ∧
    ∀ x : BitString, ∃ (b : Bool) (out : BitString),
      run M (pair x (adv x.length)) (q.eval x.length) = some (b, out) ∧ (b = true ↔ L x)

/-- Function `f : BitString → ℕ` is in `FP/poly`: computed in binary (`Nat.bits`) in polynomial
time using polynomial-length advice depending only on the input length. -/
def InFPPoly (f : BitString → ℕ) : Prop :=
  ∃ (M : TM) (p q : Polynomial ℕ) (adv : ℕ → BitString),
    (∀ n, (adv n).length ≤ p.eval n) ∧
    ∀ x : BitString, ∃ b : Bool,
      run M (pair x (adv x.length)) (q.eval x.length) = some (b, Nat.bits (f x))

/-- Polynomial-time Turing (Cook) reduction from `f` to `g`: an `OracleTM` with oracle `g`
computes `Nat.bits (f x)` in polynomial time. -/
def PolyTuringReduces (f g : BitString → ℕ) : Prop :=
  ∃ (M : OracleTM) (p : Polynomial ℕ), ∀ x : BitString,
    ∃ b : Bool,
      runOracle M g x (p.eval x.length) = some (b, Nat.bits (f x))

/-- `g` is `#P`-hard under polynomial-time Turing reductions. -/
def IsSharpPHard (g : BitString → ℕ) : Prop :=
  ∀ f : BitString → ℕ, InSharpP f → PolyTuringReduces f g

/-- `g` is `#P`-complete under polynomial-time Turing reductions. -/
def IsSharpPComplete (g : BitString → ℕ) : Prop :=
  InSharpP g ∧ IsSharpPHard g

theorem main :
    InSharpP countLatinUnary ∧
    (IsSharpPHard countLatinUnary →
      (∀ f, InSharpP f → InFPPoly f) ∧ (∀ L, InNP L → InPPoly L)) ∧
    ((¬ ∀ L, InNP L → InPPoly L) → ¬ IsSharpPComplete countLatinUnary) := by
  sorry

end OMA.S_mo_425806_c3
