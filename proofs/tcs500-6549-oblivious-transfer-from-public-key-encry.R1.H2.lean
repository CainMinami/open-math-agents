import OMAReductions.R_tcs500_6549_oblivious_transfer_from_public_key_encry_R1
import Mathlib

/-!
Parallel Two-Block Majority-Comparison Protocol Combiner and 2m-Step Hybrid Reduction

Proves `OMA.R_tcs500_6549_oblivious_transfer_from_public_key_encry_R1.H2`:
Given any efficient well-formed protocol `p` and budget `d`, constructs a lockstep
`2m`-copy (`m = n * d.atSize n`) efficient well-formed protocol `q` running `m` copies
of `p` on `[x, false]/[z]` (block `false`) and `m` copies on `[y, false]/[z]` (block `true`),
returning `[decide (j < i)]` comparing the two blocks `true`-output counts.
Proves the exact product binomial output distribution via induction + Pascal identity,
and proves the `2m`-step hybrid identity via an advice-indexed polynomial-time wrapper
distinguisher that embeds a single-copy challenge view into slot `(i, j n)` and simulates
the remaining `2m - 1` copies honestly.

Architecture:
- Part 1: Finite-alphabet `PolyTimeLib` (MIT, Formal Conjectures / Robert Thomas Collins
  / @istamenkovic) wrapped in `OMA.OT6549H2.PT`, plus `RawBits` <-> `List Bool` finite-alphabet
  TM2 bridge.
- Part 2: Exact two-way simulation bridge between `polynomialTime` (`Program`/`execute`)
  and `IsPolyTime` (`isPolyTime_of_polynomialTime`, `polynomialTime_of_isPolyTime`).
- Part 3: `pack`/`unpackOne`/`unpackList`/`filterRange`, `onesM`, `extractCopyTr`/`zipManyTr`,
  `uniformMeanVec` + binomial count + slot-replacement Fubini lemmas, capped single-copy
  simulator, `2m`-copy protocol `q`, and advice-indexed wrapper distinguisher `u`.
- Part 4: `theorem OMA.solution : OMA.R_tcs500_6549_oblivious_transfer_from_public_key_encry_R1.H2`.
-/

-- Step tcs500-6549-oblivious-transfer-from-public-key-encry.R1.H2: hypothesis H2 of reduction tcs500-6549-oblivious-transfer-from-public-key-encry.R1
-- Credit: @fullstackzach

/-! ## Part 1: Finite-Alphabet Polynomial-Time TM2 Library -/
-- PolyTime TM2 library: Formal Conjectures, Robert Thomas Collins (MIT), and @istamenkovic
-- Adapted here to carry `∀ k, Finite (m.tm.Γ k)` through every combinator.

namespace OMA.OT6549H2.PT

open Computability

section BitstringEncodings

/-- A canonical encoding of a type as bitstrings (`List Bool`).

This is a class version of Mathlib's `Computability.Encoding`, specialized to the
alphabet `Bool`. -/
class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- The encoding function of the canonical `BitstringEncoding` of `α`. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- The decoding function of the canonical `BitstringEncoding` of `α`. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- Decoding is a left inverse of encoding. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective

/-- Transport a `BitstringEncoding` along an injection `f` with left inverse `g`. -/
abbrev ofLeftInverse [BitstringEncoding β] (f : α → β) (g : β → Option α)
    (h : ∀ x, g (f x) = some x) : BitstringEncoding α where
  encode a := bitEncode (f a)
  decode l := (bitDecode l).bind g
  decode_encode a := by simp [h]

/-  Ground instances -/

/-- `ℕ` is encoded by its (little-endian) binary representation, as in
`Computability.encodeNat`. -/
instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/-  Self-delimiting blocks

To concatenate encodings of multipartite data structures,
we need each piece to announce its own end.
`delimit` writes each payload bit `b` as `true :: b :: ·` and terminates with `false`;
`undelimit` parses one such block off the front of the input. -/

/-- Make a bitstring self-delimiting: each payload bit `b` becomes the two bits
`[true, b]`, and the block is terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Parse one self-delimiting block from the front of the input, returning the payload
and the remaining input. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

/-- Parse a sequence of self-delimiting blocks, using `fuel` to bound the number of blocks.

This is the auxiliary, fuel-carrying implementation of `undelimitBlocks`; since every block
is nonempty, `input.length` is always enough fuel. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    -- `p.1` is the parsed block and `p.2` the remaining input; using projections rather than a
    -- pattern-matching lambda keeps the body free of matchers.
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- Parse a sequence of self-delimiting blocks off the front of the input.

Since every block is nonempty, `input.length` bounds the number of blocks, so it always
suffices as fuel for `undelimitBlocksAux`. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-  Derived instances -/

/-- A pair is encoded as a self-delimiting block for the first component followed by the
encoding of the second. -/
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

/-- A list is encoded as the concatenation of self-delimiting blocks for its elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

/-- A subtype inherits the encoding of the ambient type; decoding additionally checks the
defining predicate. -/
abbrev ofSubtype {p : α → Prop} [BitstringEncoding α] [DecidablePred p] :
    BitstringEncoding (Subtype p) where
  encode x := bitEncode x.val
  decode input := (bitDecode input).bind fun a => if h : p a then some ⟨a, h⟩ else none
  decode_encode x := by simp [x.property]

/-- `ℕ+` is encoded as the subtype `{n : ℕ // 0 < n}` it is defined to be. -/
instance : BitstringEncoding ℕ+ :=
  ofSubtype (p := fun n : ℕ => 0 < n)

/-- `ℤ` is encoded via the pair `(n.toNat, (-n).toNat)` (one component is always `0`). -/
instance : BitstringEncoding ℤ :=
  ofLeftInverse (fun n : ℤ => (n.toNat, (-n).toNat))
    (fun p => some ((p.1 : ℤ) - (p.2 : ℤ))) (fun n => congrArg some (by dsimp only; omega))

/-- `ℚ` is encoded as its (reduced) numerator-denominator pair. -/
instance : BitstringEncoding ℚ :=
  ofLeftInverse (fun q : ℚ => (q.num, q.den))
    (fun p => some ((p.1 : ℚ) / (p.2 : ℚ))) (fun q => by simp [Rat.num_div_den])

end BitstringEncoding

end BitstringEncodings

open Computability Turing
namespace ComplexityTheory
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  ∃ m : TM2ComputableInPolyTime ea.encode eb.encode f, ∀ k, Finite (m.tm.Γ k)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode, fun _ => inferInstanceAs (Finite Bool)⟩
end ComplexityTheory


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/429658331daccea06b9dd313aeff7900bbfc092d/proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H1.R1.H3.lean
/-
MIT License

Copyright (c) 2026 Robert Thomas Collins and contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

section
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih
private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl
private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0
private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]
private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)
private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega
private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]
private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]
private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)
private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)
private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]
/-- Deterministic tape transfers often agree on control and registers by reduction.
Only the finitely many stack contents require inspection. -/
private theorem stackAgreement {K Λ σ : Type*} {Γ : K → Type*} {x y : TM2.Cfg Γ Λ σ}
    (hl : x.l = y.l) (hv : x.var = y.var) (hs : ∀ i, x.stk i = y.stk i) :
    some x = some y := by
  cases x
  cases y
  simp_all
  exact funext hs

/-- Lifting a successful single step suffices to lift any successful finite run. -/
private theorem simulateSteps {X Y : Type*} {src : X → Option X} {dst : Y → Option Y}
    (embed : X → Y) (one : ∀ x y, src x = some y → dst (embed x) = some (embed y))
    {n : ℕ} {x y : X} (run : (flip bind src)^[n] (some x) = some y) :
    (flip bind dst)^[n] (some (embed x)) = some (embed y) := by
  induction n generalizing x with
  | zero => cases run; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,flip_bind_some] at run ⊢
    cases h : src x with
    | none => rw [h,iterate_bind_none] at run; cases run
    | some z => rw [one x z h]; exact ih (h ▸ run)

section
variable {K K' L L' V V' : Type} {Γ : K' → Type}
variable (slot : K → K') (label : L → L') (get : V' → V) (put : V' → V → V')
  (finish : TM2.Stmt Γ L' V')

/-- Embed a machine instruction into the larger register and stack space. -/
private def liftInstruction :
    TM2.Stmt (fun k => Γ (slot k)) L V → TM2.Stmt Γ L' V'
  | .push k f s => .push (slot k) (fun v => f (get v)) (liftInstruction s)
  | .peek k f s => .peek (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .pop k f s => .pop (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .load f s => .load (fun v => put v (f (get v))) (liftInstruction s)
  | .branch p s t => .branch (fun v => p (get v)) (liftInstruction s) (liftInstruction t)
  | .goto f => .goto (fun v => label (f (get v)))
  | .halt => finish

private theorem liftInstruction_correct [DecidableEq K] [DecidableEq K']
    (pack : V → V') (target : Option L → Option L')
    (mem : (∀ k, List (Γ (slot k))) → ∀ i, List (Γ i))
    (readVar : ∀ v, get (pack v) = v) (writeVar : ∀ v w, put (pack v) w = pack w)
    (readMem : ∀ s k, mem s (slot k) = s k)
    (writeMem : ∀ s k w, Function.update (mem s) (slot k) w = mem (Function.update s k w))
    (jump : ∀ l, target (some l) = some (label l))
    (stop : ∀ v s, TM2.stepAux finish (pack v) (mem s) = ⟨target none,pack v,mem s⟩)
    (q : TM2.Stmt (fun k => Γ (slot k)) L V) (v : V) (s : ∀ k, List (Γ (slot k))) :
    TM2.stepAux (liftInstruction slot label get put finish q) (pack v) (mem s) =
      (fun c : TM2.Cfg (fun k => Γ (slot k)) L V => ⟨target c.l,pack c.var,mem c.stk⟩)
        (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem] using ih v (Function.update s k (f v :: s k))
  | peek k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeVar] using ih (f v (s k).head?) s
  | pop k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem,writeVar] using ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,writeVar] using ih (f v) s
  | branch p q t ih jt =>
    simp only [liftInstruction,TM2.stepAux,readVar]
    cases p v <;> first | exact jt v s | exact ih v s
  | goto f => simp only [liftInstruction,TM2.stepAux,readVar,jump]
  | halt => exact stop v s
end

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)
private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩
/-- Read one symbol and push it to the accumulator on each transition. -/
private theorem reverseScan {X : Type} (step : X → Option X)
    (scan : List Bool → List Bool → X) (exit : List Bool → X)
    (empty : ∀ acc, step (scan [] acc) = some (exit acc))
    (next : ∀ b xs acc, step (scan (b::xs) acc) = some (scan xs (b::acc)))
    (xs acc : List Bool) :
    (flip bind step)^[xs.length+1] (some (scan xs acc)) = some (exit (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil,zero_add,Function.iterate_one,flip_bind_some]
    exact empty acc
  | cons b xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply,flip_bind_some,next,ih]
    simp [List.reverse_cons,List.append_assoc]
private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  apply reverseScan fstTM.step (fun xs acc => mkFstCfg (some 0) none (delimit xs ++ rest) acc) (fun acc => mkFstCfg (some 1) none rest acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  apply reverseScan fstTM.step (fun zs acc => mkFstCfg (some 2) none acc zs) (fun acc => mkFstCfg none none acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))
private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl
lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]
lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]
lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega
lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega
private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩
private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))
private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt
private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]
private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse
private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev singletonTM (tag : Bool) : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (if tag then .push 0 (fun _ => false) (.push 0 (fun _ => false) (.push 0 (fun _ => true) (.push 0 (fun _ => false) (.goto (fun _ => 1))))) else .push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)
private abbrev mkSingCfg (tag : Bool) (l : Option (Fin 2)) (s0 s1 : List Bool) : (singletonTM tag).Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma sing_p0 (tag : Bool) (xs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[xs.length + 1] (some (mkSingCfg tag (some 0) xs acc)) =
      some (mkSingCfg tag (some 1) (false :: (if tag then [true,false,false] else [])) (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (singletonTM tag).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    cases tag <;> simp only [Bool.false_eq_true, singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and] <;> funext i <;> fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 0) (b :: xs) acc) =
        some (mkSingCfg tag (some 0) xs (b :: acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sing_p1 (tag : Bool) (rs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[rs.length + 1] (some (mkSingCfg tag (some 1) acc rs)) =
      some (mkSingCfg tag none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 1) acc (b :: rs)) =
        some (mkSingCfg tag (some 1) (true :: b :: acc) rs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]
private theorem delimitedOutput {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (tag : Bool) (f : α → β) (h : ∀ x, bitEncode (f x) = delimit (bitEncode x) ++ (if tag then [true,false,false] else [])) :
    IsPolyTime f := by
  refine ⟨{
    tm := singletonTM tag
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime (singletonTM tag) (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (f x))))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [h x]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (singletonTM tag) X = mkSingCfg tag (some 0) X [] := rfl
  have hhalt : mkSingCfg tag none (delimit X ++ (if tag then [true,false,false] else [])) [] = haltList (singletonTM tag) (delimit X ++ (if tag then [true,false,false] else [])) := rfl
  have hp0 := sing_p0 tag X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 tag X.reverse (false :: (if tag then [true,false,false] else []))
  rw [delimitRevAux_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans (singletonTM tag).step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega
theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) :=
  delimitedOutput false _ (fun x => by simp [bitEncode_singleton])
private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool
private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ
private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks
private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)
private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt
private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩
private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)
@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other
private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)
private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmI.K) (L:=C.tmI.Λ) (L':=C.FΛ) (V:=C.tmI.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
    (fun v => (v1,v,v3)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inl i))) (C.mergeI baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | j | _) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vi Si
  refine run.trans ?_
  generalize TM2.stepAux q vi Si = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmI (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inl l)) = C.liftI (.inl 2) (C.tmI.m l)) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by

  refine simulateSteps (C.embedI (Sum.inl 2) v1 v3 baseStk) ?_ heval
  rintro ⟨_ | li,vi,Si⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other
private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)
private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmS.K) (L:=C.tmS.Λ) (L':=C.FΛ) (V:=C.tmS.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
    (fun v => (v1,v2,v)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inr i))) (C.mergeS baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | _ | j) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vs Ss
  refine run.trans ?_
  generalize TM2.stepAux q vs Ss = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmS (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inr l)) = C.liftS (.inl 9) (C.tmS.m l)) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by

  refine simulateSteps (C.embedS (Sum.inl 9) v1 v2 baseStk) ?_ heval
  rintro ⟨_ | ls,vs,Ss⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
private abbrev Word := List Bool
private inductive PortBlock where
  | idle
  | input (bits : Word)
  | output (bits : Word)

private def PortBlock.stacks (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool) :
    PortBlock → ∀ k, List (M.Γ k)
  | .idle => fun _ => []
  | .input w => (initList M (w.map input.invFun)).stk
  | .output w => (haltList M (w.map output.invFun)).stk

private def FoldData.frame (C : FoldData) (pc : Option C.FΛ) (a b c d e : Word)
    (i s : PortBlock := .idle) : C.fTM.Cfg :=
  C.mkCfg pc C.initVar fun
    | .inl j => match j with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
    | .inr (.inl k) => i.stacks C.tmI C.inI C.outI k
    | .inr (.inr k) => s.stacks C.tmS C.inS C.outS k

/-- The saved words describe the caller's stacks while a block is transferred. -/
private inductive BlockPhase where
  | saveContext (tail : Word)
  | loadInit (tail context : Word)
  | readInit (tail context : Word)
  | takeItem (tail context acc : Word)
  | loadItem (tail context acc : Word)
  | loadAcc (tail context args : Word)
  | loadContext (tail args : Word)
  | restoreContext (tail args : Word)
  | readStep (tail context : Word)
  | clearContext (acc : Word)
  | giveResult

private def FoldData.scanning (C : FoldData) (p : BlockPhase) (unread seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 0)) (delimit unread ++ t) seen [] [] seen
  | .loadInit t a => C.frame (some (.inl 1)) t a [] [] unread (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 2)) t a seen [] [] (.output unread) .idle
  | .takeItem t a b => C.frame (some (.inl 4)) (delimit unread ++ t) a b seen []
  | .loadItem t a b => C.frame (some (.inl 5)) t a b unread [] .idle (.input seen)
  | .loadAcc t a args => C.frame (some (.inl 6)) t a unread [] [] .idle
      (.input (seen.flatMap (fun b => [true,b]) ++ args))
  | .loadContext t args => C.frame (some (.inl 7)) t unread [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inl 8)) t seen [] [] unread .idle (.input args)
  | .readStep t a => C.frame (some (.inl 9)) t a seen [] [] .idle (.output unread)
  | .clearContext acc => C.frame (some (.inl 10)) [] unread acc [] []
  | .giveResult => C.frame (some (.inl 11)) seen [] unread [] []

private def FoldData.afterBlock (C : FoldData) (p : BlockPhase) (seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 1)) t seen [] [] seen
  | .loadInit t a => C.frame (some (.inr (.inl C.tmI.main))) t a [] [] [] (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 3)) t a seen [] []
  | .takeItem t a b => C.frame (some (.inl 5)) t a b seen []
  | .loadItem t a b => C.frame (some (.inl 6)) t a b [] [] .idle (.input (false::seen))
  | .loadAcc t a args => C.frame (some (.inl 7)) t a [] [] [] .idle
      (.input (true::false::(seen.flatMap (fun b => [true,b]) ++ args)))
  | .loadContext t args => C.frame (some (.inl 8)) t [] [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inr (.inr C.tmS.main))) t seen [] [] [] .idle (.input args)
  | .readStep t a => C.frame (some (.inl 3)) t a seen [] []
  | .clearContext acc => C.frame (some (.inl 11)) [] [] acc [] []
  | .giveResult => C.frame none seen [] [] [] []

private theorem FoldData.finishBlock (C : FoldData) (p : BlockPhase) (seen : Word) :
    C.fTM.step (C.scanning p [] seen) = some (C.afterBlock p seen) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moreBlock (C : FoldData) (p : BlockPhase) (b : Bool) (xs seen : Word) :
    C.fTM.step (C.scanning p (b::xs) seen) = some (C.scanning p xs (b::seen)) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moveBlock (C : FoldData) (p : BlockPhase) (xs : Word) :
    (flip bind C.fTM.step)^[xs.length+1] (some (C.scanning p xs [])) =
      some (C.afterBlock p xs.reverse) := by
  simpa only [List.append_nil] using reverseScan C.fTM.step (C.scanning p) (C.afterBlock p)
    (C.finishBlock p) (fun b ys acc => C.moreBlock p b ys acc) xs []
private theorem callBlock {M : FinTM2} {X : Type} {host : X → Option X}
    (embed : M.Cfg → X) (simulate : ∀ n a b,
      (flip bind M.step)^[n] (some a) = some b →
      (flip bind host)^[n] (some (embed a)) = some (embed b))
    {u v clock} (run : TM2OutputsInTime M u (some v) clock) {entry ret : X}
    (enter : entry = embed (initList M u)) (leave : embed (haltList M v) = ret) :
    (flip bind host)^[run.steps] (some entry) = some ret := by
  rw [enter,← leave]
  exact simulate _ _ _ run.evals_in_steps

private theorem joinBlock {X : Type} {f : X → Option X} {x y z : X} {n m : ℕ}
    (a : (flip bind f)^[n] (some x) = some y) (b : (flip bind f)^[m] (some y) = some z) :
    (flip bind f)^[m+n] (some x) = some z := by rw [Function.iterate_add_apply,a,b]

private theorem FoldData.callInit (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmI (u.map C.inI.invFun) (some (v.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.loadInit t a) u)) =
      some (C.scanning (.readInit t a) v []) := by
  let base := (C.afterBlock (.loadInit t a) u).stk
  refine callBlock (C.embedI (.inl 2) none C.tmS.initialState base)
    (fold_sim_tmI C C.fStmt (fun _ => rfl) none C.tmS.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private theorem FoldData.callStep (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmS (u.map C.inS.invFun) (some (v.map C.outS.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.restoreContext t u) a)) =
      some (C.scanning (.readStep t a) v []) := by
  let base := (C.afterBlock (.restoreContext t u) a).stk
  refine callBlock (C.embedS (.inl 9) none C.tmI.initialState base)
    (fold_sim_tmS C C.fStmt (fun _ => rfl) none C.tmI.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private def FoldData.loopCfg (C : FoldData) (a t b : Word) :=
  C.frame (some (.inl 3)) t a.reverse b.reverse [] []

private theorem FoldData.beginFold (C : FoldData) (a gs b : Word) {clock}
    (run : TM2OutputsInTime C.tmI (a.map C.inI.invFun) (some (b.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[b.length+1 + (run.steps + (a.reverse.length+1 + (a.length+1)))]
      (some (initList C.fTM (delimit a ++ gs))) = some (C.loopCfg a gs b) := by
  have h0 := C.moveBlock (.saveContext gs) a
  have h1 := C.moveBlock (.loadInit gs a.reverse) a.reverse
  have h2 := C.moveBlock (.readInit gs a.reverse) b
  have hi := C.callInit gs a.reverse a b run
  simp only [List.reverse_reverse] at h1
  have start : initList C.fTM (delimit a ++ gs) = C.scanning (.saveContext gs) a [] := by
    apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (i|i|i)
    · fin_cases i <;> rfl
    all_goals simp [initList,FoldData.fTM,FoldData.scanning,FoldData.frame,PortBlock.stacks]
  rw [start]
  apply joinBlock (b:=h2)
  apply joinBlock (b:=hi)
  apply joinBlock h0
  convert h1 using 3
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmI.k₀
  · subst j; simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.afterBlock,FoldData.scanning,FoldData.frame,
    PortBlock.stacks,initList,h]

private theorem word_delimit (s tail : Word) :
    s.flatMap (fun b => [true,b]) ++ false :: tail = delimit s ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]

private theorem word_pair_delimit (s acc tail : Word) :
    s.flatMap (fun b => [true,true,true,b]) ++ true::false::(delimit acc ++ tail) =
      delimit (delimit s ++ acc) ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]
private theorem FoldData.idleStep (C : FoldData) (l : Option C.FΛ) (a b c d e : Word) :
    C.frame l a b c d e .idle (.input []) = C.frame l a b c d e := by
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmS.k₀
  · subst j; simp [FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.frame,PortBlock.stacks,initList,h]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : Word)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (run : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B')) (4*N+2*M+8+ps.eval (5*N+2*M+3))) := by
  have openBlock : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.scanning (.takeItem rem A.reverse B.reverse) G []) := by
    rw [Function.iterate_one,flip_bind_some]
    cases G <;> rfl
  let inp := delimit (delimit A ++ B) ++ G
  have take := C.moveBlock (.takeItem rem A.reverse B.reverse) G
  have item := C.moveBlock (.loadItem rem A.reverse B.reverse) G.reverse
  have acc := C.moveBlock (.loadAcc rem A.reverse (false::G)) B.reverse
  have ctx := C.moveBlock (.loadContext rem (true::false::(delimit B ++ G))) A.reverse
  have restore := C.moveBlock (.restoreContext rem inp) A
  have call := C.callStep rem A.reverse inp B' run
  have read := C.moveBlock (.readStep rem A.reverse) B'
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse,List.flatMap_nil,
    List.nil_append,word_delimit,word_pair_delimit,FoldData.idleStep] at take item acc ctx restore call read
  have chain := joinBlock (joinBlock (joinBlock (joinBlock (joinBlock (joinBlock
    (joinBlock openBlock take) item) acc) ctx) restore) call) read
  refine ⟨⟨⟨_,chain⟩,?_⟩⟩
  have size : inp.length ≤ 5*N+2*M+3 := by simp only [inp,List.length_append,length_delimit]; omega
  have bound := run.steps_le_m.trans (poly_eval_mono ps size)
  simp only [List.length_reverse]; omega

private theorem FoldData.endFold (C : FoldData) (a b : Word) :
    (flip bind C.fTM.step)^[b.reverse.length+1 + (a.reverse.length+1+1)]
      (some (C.loopCfg a [] b)) = some (haltList C.fTM b) := by
  have firstStep : (flip bind C.fTM.step)^[1] (some (C.loopCfg a [] b)) =
      some (C.scanning (.clearContext b.reverse) a.reverse []) := by rfl
  have clear := C.moveBlock (.clearContext b.reverse) a.reverse
  have copyOut := C.moveBlock .giveResult b.reverse
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse] at clear copyOut
  have chain := joinBlock (joinBlock firstStep clear) copyOut
  refine chain.trans (congrArg some ?_)
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (i|i|i)
  · fin_cases i <;> rfl
  all_goals simp [FoldData.frame,PortBlock.stacks,haltList,FoldData.fTM]
theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi, hMi⟩
  rcases hstep with ⟨Ms, hMs⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let B₀ := bitEncode (init a)
      have runI : TM2OutputsInTime C.tmI (A.map C.inI.invFun) (some (B₀.map C.outI.invFun))
          (Mi.time.eval A.length) := Mi.outputsFun a
      have initCost := runI.steps_le_m.trans (poly_eval_mono Mi.time hA_le)
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      let eInit : EvalsToInTime C.fTM.step (initList C.fTM (delimit A ++ GS))
          (some (C.loopCfg A GS B₀)) (2*N+M+3+Mi.time.eval N) :=
        ⟨⟨_, C.beginFold A GS B₀ runI⟩, by simp only [List.length_reverse]; omega⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N+M+3) := ⟨⟨_,C.endFold A B_fin⟩, by simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }, by intro k; rcases k with _ | ki | ks; exact inferInstance; exact hMi ki; exact hMs ks⟩
/-- Composition uses the fold controller's two component banks. After reading the
initializer's output it sends that word directly to the second component. -/
private def FoldData.pipeStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .inl 3 =>
    .pop (.inl 2) (fun v o => (o,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (.inr (.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 3))))
        (.goto (fun _ => .inr (.inr C.tmS.main))))
  | .inl 9 => .halt
  | l => C.fStmt l

private abbrev FoldData.pipeTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := .inr (.inl C.tmI.k₀)
  k₁ := .inr (.inr C.tmS.k₁)
  Γ := C.fΓ
  Λ := C.FΛ
  main := .inr (.inl C.tmI.main)
  σ := C.Fσ
  initialState := C.initVar
  Γk₀Fin := C.tmI.Γk₀Fin
  m := C.pipeStmt

private def FoldData.loading (C : FoldData) (xs seen : Word) :=
  C.frame (some (.inl 3)) [] [] xs [] [] .idle (.input seen)

private theorem FoldData.pipeCopy (C : FoldData) (w : Word) :
    (flip bind C.pipeTM.step)^[w.reverse.length+1 + (w.length+1)]
      (some (C.scanning (.readInit [] []) w [])) = some (C.afterBlock (.restoreContext [] w) []) := by
  have read := reverseScan C.pipeTM.step (C.scanning (.readInit [] [])) (C.afterBlock (.readInit [] []))
    (C.finishBlock (.readInit [] [])) (C.moreBlock (.readInit [] [])) w []
  have send := reverseScan C.pipeTM.step C.loading (fun bits => C.afterBlock (.restoreContext [] bits) [])
    (by
      intro seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
        initList,FoldData.pipeStmt,TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j) <;> rfl)
    (by
      intro b xs seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.frame,PortBlock.stacks,initList,FoldData.pipeStmt,
        TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j)
      · fin_cases j <;> rfl
      · rfl
      · by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]))
    w.reverse []
  simp only [FoldData.afterBlock,FoldData.scanning,FoldData.loading,List.reverse_reverse,List.append_nil,
    FoldData.idleStep] at read send ⊢
  exact joinBlock read send

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  let C : FoldData := ⟨F.tm,G.tm,F.inputAlphabet,F.outputAlphabet,G.inputAlphabet,G.outputAlphabet⟩
  let P := Polynomial.X + F.time * Polynomial.C (maxPushes F.tm)
  refine ⟨{
    tm := C.pipeTM
    inputAlphabet := F.inputAlphabet
    outputAlphabet := G.outputAlphabet
    time := F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P
    outputsFun := fun x => ?_
  }, ?_⟩
  swap
  · intro k; rcases k with _ | ki | ks
    · exact inferInstance
    · exact hF ki
    · exact hG ks
  let u := bitEncode x
  let w := bitEncode (f x)
  let v := bitEncode (g (f x))
  let rf := F.outputsFun x
  let rg := G.outputsFun (f x)
  have outSize := evals_stk_length_le F.tm rf.steps _ _ rf.evals_in_steps F.tm.k₁
  rw [haltList_stk_k1,List.length_map] at outSize
  have inputSize := initList_stk_length_le F.tm (u.map F.inputAlphabet.invFun) F.tm.k₁
  rw [List.length_map] at inputSize
  have limF := rf.steps_le_m
  have size : w.length ≤ P.eval u.length := by
    have h := Nat.mul_le_mul_right (maxPushes F.tm) limF
    simp only [P,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    change w.length ≤ _ at outSize
    change rf.steps * maxPushes F.tm ≤ F.time.eval u.length * maxPushes F.tm at h
    exact outSize.trans (Nat.add_le_add inputSize h)
  have limG := rg.steps_le_m.trans (poly_eval_mono G.time size)
  let blank : ∀ k : C.FK, List (C.fΓ k) := fun _ => []
  have firstRun : (flip bind C.pipeTM.step)^[rf.steps] (some (initList C.pipeTM (u.map C.inI.invFun))) =
      some (C.scanning (.readInit [] []) w []) := by
    refine callBlock (C.embedI (.inl 2) none C.tmS.initialState blank)
      (fold_sim_tmI C C.pipeStmt (fun _ => rfl) none C.tmS.initialState blank) rf ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j)
    all_goals solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [FoldData.pipeTM,initList,FoldData.embedI,blank,C,u] | simp [FoldData.pipeTM,initList,FoldData.embedI,blank,h]))
      | (simp [FoldData.pipeTM,initList,FoldData.embedI,blank]; split <;> rfl)
  have secondRun :
      (flip bind C.pipeTM.step)^[rg.steps] (some (C.afterBlock (.restoreContext [] w) [])) =
        some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) := by
    refine callBlock (C.embedS (.inl 9) none C.tmI.initialState blank)
      (fold_sim_tmS C C.pipeStmt (fun _ => rfl) none C.tmI.initialState blank) rg ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j) <;> first | rfl | (fin_cases j <;> rfl)
  have halt : (flip bind C.pipeTM.step)^[1] (some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v))) =
      some (haltList C.pipeTM (v.map C.outS.invFun)) := by
    rw [Function.iterate_one]
    change TM2.step C.pipeStmt (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) = _
    change some (C.frame none [] [] [] [] [] .idle (.output v)) = _
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (j|j|j) <;> solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmS.k₁ <;> simp [FoldData.frame,FoldData.pipeTM,haltList,PortBlock.stacks,h])
  have total := joinBlock (joinBlock (joinBlock firstRun (C.pipeCopy w)) secondRun) halt
  refine ⟨⟨_,total⟩,?_⟩
  change rf.steps ≤ F.time.eval u.length at limF
  change rg.steps ≤ G.time.eval (P.eval u.length) at limG
  change _ ≤ (F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P).eval u.length
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,List.length_reverse]
  omega
end PolyTimeLib
namespace PolyTimeRatLib
open ComplexityTheory BitstringEncoding Turing Computability
theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M, hM⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }, hM⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout
end PolyTimeRatLib
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
/-- The raw accumulator of the one-element contextual fold has the identity encoding. -/
private structure RawWord where
  bits : List Bool

local instance : BitstringEncoding RawWord where
  encode := RawWord.bits
  decode := fun bs => some ⟨bs⟩
  decode_encode := fun _ => rfl

private lemma outputSize {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    ∃ P : Polynomial ℕ, ∀ x, (bitEncode (f x)).length ≤ P.eval (bitEncode x).length := by
  obtain ⟨M⟩ := hf
  refine ⟨Polynomial.X + M.time * Polynomial.C (maxPushes M.tm), fun x => ?_⟩
  let run := M.outputsFun x
  have h := evals_stk_length_le M.tm run.steps _ _ run.evals_in_steps M.tm.k₁
  rw [haltList_stk_k1, List.length_map] at h
  have h₀ := initList_stk_length_le M.tm ((bitEncode x).map M.inputAlphabet.invFun) M.tm.k₁
  rw [List.length_map] at h₀
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  exact h.trans (Nat.add_le_add h₀ (Nat.mul_le_mul_right _ run.steps_le_m))

/-- Use one iteration to concatenate the self-delimited context and the encoded result.
For arbitrary loop inputs each additional iteration prepends exactly one context block. -/
theorem isPolyTime_pairId {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) : IsPolyTime (fun x => (x, f x)) := by
  let init (x : α) : RawWord := ⟨bitEncode (f x)⟩
  let step (s : (α × RawWord) × Bool) : RawWord := ⟨bitEncode s.1⟩
  have hi : IsPolyTime init := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod hf (fun _ => rfl)
  have hs : IsPolyTime step := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod
    (isPolyTime_fst (α:=α × RawWord) (β:=Bool)) (fun _ => rfl)
  obtain ⟨P,hP⟩ := outputSize hf
  have cost := isPolyTime_foldlCtx hi hs (P + Polynomial.X * Polynomial.X) (by
    intro x done rem
    have size (xs : List Bool) (v : RawWord) :
        (xs.foldl (fun b g => step ((x,b),g)) v).bits.length =
          v.bits.length + xs.length * (delimit (bitEncode x)).length := by
      induction xs generalizing v with
      | nil => simp
      | cons a xs ih =>
        rw [List.foldl_cons, ih]
        simp only [step,bitEncode_pair,List.length_append,List.length_cons,Nat.succ_mul]
        change _ + v.bits.length + _ = _
        omega
    let N := (bitEncode (x,done ++ rem)).length
    have hd : (delimit (bitEncode x)).length ≤ N := by simp [N,bitEncode_pair]
    have hx : (bitEncode x).length ≤ N := by rw [length_delimit] at hd; omega
    have hn := list_length_le_bitEncode_length (done ++ rem)
    have hn' : done.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append] at *
      omega
    change (done.foldl _ (init x)).bits.length ≤ _
    rw [size,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
    exact Nat.add_le_add ((hP x).trans (poly_eval_mono P hx)) (Nat.mul_le_mul hn' hd))
  have tagged : IsPolyTime (fun x : α => (x,[false])) :=
    delimitedOutput true (fun x => (x,[false])) (fun _ => rfl)
  exact PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod (isPolyTime_comp tagged cost) (fun _ => rfl)
theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst
/-- Apply a binary machine to two independently computed values. -/
theorem combineP {A B C D : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] [BitstringEncoding D] {f : A → B} {g : A → C} {op : B × C → D}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (hop : IsPolyTime op) :
    IsPolyTime (fun a => op (f a,g a)) := isPolyTime_comp (isPolyTime_pair hf hg) hop

/-- A true input bit emits a one-element list. A false bit emits the empty list. -/
private abbrev flagTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ := .pop () (fun _ b => b.getD false) (.branch id
    (.load (fun _ => false) (.push () (fun _ => false) (.push () (fun _ => false)
      (.push () (fun _ => true) .halt)))) .halt)

private theorem flagP : IsPolyTime (fun b : Bool => if b then [false] else []) := by
  refine ⟨{ tm := flagTM, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
            time := 1, outputsFun := fun b => ⟨⟨1,?_⟩,by simp⟩ }, fun _ => inferInstance⟩
  cases b <;> rfl

/-- With zero flags the accumulator is the second input. Every flag replaces it
with the first input. Thus one bounded contextual fold selects between them. -/
theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let step (p : ((β × β) × β) × Bool) := p.1.1.1
  have hs : IsPolyTime step := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have fold := isPolyTime_foldlCtx (init:=@Prod.snd β β) isPolyTime_snd hs Polynomial.X (by
    intro x done rem
    obtain ⟨u,v⟩ := x
    have mem (xs : List Bool) (v : β) :
        xs.foldl (fun b g => step (((u,v),b),g)) v = v ∨
        xs.foldl (fun b g => step (((u,v),b),g)) v = u := by
      cases xs with
      | nil => exact Or.inl rfl
      | cons a t =>
        right
        change t.foldl (fun _ _ => u) u = u
        induction t with
        | nil => rfl
        | cons a t ih => exact ih
    rcases mem done v with h | h <;> rw [h] <;>
      simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit] <;> omega)
  have run := combineP (isPolyTime_snd (α:=Bool) (β:=β × β))
    (isPolyTime_comp isPolyTime_fst flagP) fold
  convert run using 1
  funext ⟨b,u,v⟩
  cases b <;> rfl
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  combineP hc (isPolyTime_pair ht he) isPolyTime_select
private theorem consP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod isPolyTime_id (fun _ => rfl)

private theorem reverseOntoP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.2.reverse ++ p.1) := by
  let step (p : (List α × List α) × α) := p.2 :: p.1.2
  have hs : IsPolyTime step := combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) consP
  have act (xs acc : List α) : xs.foldl (fun v a => a :: v) acc = xs.reverse ++ acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons a l ih => simp [ih, List.append_assoc]
  have rev (xs : List α) : (bitEncode xs.reverse).length = (bitEncode xs).length := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      simp only [List.reverse_cons,bitEncode_append,bitEncode_cons,bitEncode_nil,List.length_nil,List.length_append,ih]
      omega
  have fold := isPolyTime_foldlCtx (init:=id (α:=List α)) isPolyTime_id hs Polynomial.X (by
    intro x done rem
    change (bitEncode (done.foldl (fun v a => a :: v) x)).length ≤ _
    rw [act]
    simp only [bitEncode_append,List.length_append,rev,Polynomial.eval_X,bitEncode_pair,length_delimit]
    omega)
  simpa only [step,act,id_eq] using fold

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  have rev := combineP (isPolyTime_const ([] : List α))
    (isPolyTime_fst (α:=List α) (β:=List α)) reverseOntoP
  simpa only [List.append_nil,List.reverse_reverse] using
    combineP isPolyTime_snd rev reverseOntoP
private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
/-- Concatenate a polynomial-size output for each item, retaining a shared context. -/
private theorem collectWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → List γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.flatMap (fun b => f (z.1,b))) := by
  obtain ⟨P,hP⟩ := outputSize hf
  have step : IsPolyTime (fun z : (α × List γ) × β => z.1.2 ++ f (z.1.1,z.2)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd hf) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const ([] : List γ)) step (Polynomial.X * P) (by
    intro a used rest
    change (bitEncode (used.foldl (fun acc b => acc ++ f (a,b)) [])).length ≤ _
    rw [foldl_append_flatMap (fun b => f (a,b)),List.nil_append]
    let N := (bitEncode (a,used++rest)).length
    have sub (b) (hb : b ∈ used) : (bitEncode (a,b)).length ≤ N := by
      have h := elem_bitEncode_le_list_bitEncode (List.mem_append_left rest hb)
      simp only [N,bitEncode_pair,List.length_append]
      omega
    have bound (xs : List β) (inside : ∀ b ∈ xs, b ∈ used) :
        (bitEncode (xs.flatMap (fun b => f (a,b)))).length ≤ xs.length * P.eval N := by
      induction xs with
      | nil => simp [bitEncode_nil]
      | cons b xs ih =>
        have one := (hP (a,b)).trans (poly_eval_mono P (sub b (inside b List.mem_cons_self)))
        have tail := ih (fun c hc => inside c (List.mem_cons_of_mem _ hc))
        simpa only [List.flatMap_cons,bitEncode_append,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add one tail
    have len := list_length_le_bitEncode_length (used++rest)
    have small : used.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append]
      rw [List.length_append] at len
      omega
    simpa only [Polynomial.eval_mul,Polynomial.eval_X] using
      (bound used (fun _ h => h)).trans (Nat.mul_le_mul_right _ small))
  change IsPolyTime (fun z : α × List β => z.2.foldl (fun acc b => acc ++ f (z.1,b)) []) at fold
  simpa only [foldl_append_flatMap,List.nil_append] using fold

private theorem mapWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.map (fun b => f (z.1,b))) := by
  have singleton (a : α) (l : List β) : l.flatMap (fun b => [f (a,b)]) = l.map (fun b => f (a,b)) := by
    induction l with
    | nil => rfl
    | cons b bs ih => simp [ih]
  simpa only [singleton] using collectWithContext (isPolyTime_comp hf isPolyTime_singleton)

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) : IsPolyTime (fun xs : List α => xs.map g) :=
  isPolyTime_comp (f:=fun xs : List α => (false,xs)) (g:=fun z : Bool × List α => z.2.map g)
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) (mapWithContext (isPolyTime_comp (isPolyTime_snd (α:=Bool)) hg))

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs
private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl
lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h
lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl
private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega
lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm
private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)
private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega
private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h
private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]
private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])
lemma encodeNat_zero : encodeNat 0 = [] := rfl
private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm
lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega
lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega
lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega
private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring
private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]
private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys
private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)
private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)
private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  apply reverseScan addNatTM.step (fun xs acc => mkAddCfg (some 0) false (delimit xs ++ rest) acc []) (fun acc => mkAddCfg (some 1) false rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 1) false s0 zs acc) (fun acc => mkAddCfg (some 2) false s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]
private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 3) false acc zs []) (fun acc => mkAddCfg none false acc [] [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega
theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }, fun _ => inferInstance⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)
private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl
private theorem readBitsP {α : Type} [BitstringEncoding α] : IsPolyTime (fun x : α => (bitEncode x).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }, fun _ => inferInstance⟩
  let X := bitEncode n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := readBitsP
private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0
private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]
private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega
private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)
theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    combineP hAcc2 hAddA isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp
private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys
private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits,ofBitsLE]
    | cons y ys ih =>
      cases y <;> simp only [leBits,Bool.false_beq,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,ih.1,ih.2,ofBitsLE,Bool.toNat_false,Bool.toNat_true] <;>
        constructor <;> apply decide_eq_decide.mpr <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases x <;> simp [leBits, (ih []).1, (ih []).2, ofBitsLE]
    | cons y ys =>
      cases x <;> cases y <;> simp [leBits, (ih ys).1, (ih ys).2, ofBitsLE] <;> omega
private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))
private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  apply reverseScan leNatTM.step (fun xs acc => mkLeCfg (some 0) true (delimit xs ++ rest) acc []) (fun acc => mkLeCfg (some 1) true rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan leNatTM.step (fun zs acc => mkLeCfg (some 1) true s0 zs acc) (fun acc => mkLeCfg (some 2) true s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]
theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }, fun _ => inferInstance⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private lemma sumWordBound (xs : List ℕ) : xs.sum < 2^(bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    have digit := ofBitsLE_lt_two_pow (encodeNat a)
    rw [ofBitsLE_encodeNat] at digit
    let n := (bitEncode a).length
    let m := (bitEncode xs).length
    have hn : 2^n ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : 2^m ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    change a < 2^n at digit
    change xs.sum < 2^m at ih
    rw [List.sum_cons,bitEncode_cons,List.length_append,length_delimit]
    change a + xs.sum < 2 ^ (2*n+1+m)
    rw [show 2*n+1+m = (2*n+m)+1 by omega, pow_succ]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  have step := combineP (isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=ℕ)) isPolyTime_snd) isPolyTime_snd
    isPolyTime_addNat
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) (0:ℕ)) step Polynomial.X (by
    intro a used rest
    change (encodeNat (used.foldl (·+·) 0)).length ≤ _
    rw [← List.sum_eq_foldl]
    apply (encodeNat_length_le_of_lt_two_pow _ _ (sumWordBound used)).trans
    simp [bitEncode_pair,bitEncode_append]
    omega)
  simpa only [← List.sum_eq_foldl,id_eq] using
    combineP (isPolyTime_const false) (isPolyTime_id (α:=List ℕ)) fold
theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1
theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  have bits := isPolyTime_comp (readBitsP (α:=α)) (isPolyTime_map (isPolyTime_const (α:=Bool) true))
  simpa only [List.map_const',List.length_reverse,List.replicate_succ] using
    combineP (isPolyTime_const true) bits consP
private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]
theorem isPolyTime_pow2Len : IsPolyTime (fun us : List Bool => 2 ^ us.length) := by
  let upd (p : (Bool × ℕ) × Bool) := p.1.2 + p.1.2
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=Bool)) isPolyTime_snd
  have hu : IsPolyTime upd := combineP acc acc isPolyTime_addNat
  have val (xs : List Bool) (n : ℕ) : xs.foldl (fun v _ => v+v) n = n * 2^xs.length := by
    induction xs generalizing n with
    | nil => simp
    | cons a t ih => simp [ih,pow_succ]; ring
  have fold := isPolyTime_foldlCtx (init:=fun _ : Bool => 1) (isPolyTime_const 1) hu
    (Polynomial.X + 1) (by
      intro x done rem
      change (bitEncode (done.foldl (fun v _ => v+v) 1)).length ≤ _
      rw [val,one_mul,bitEncode_nat_eq,encodeNat_two_pow]
      have h := list_length_le_bitEncode_length (done ++ rem)
      simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,bitEncode_pair] at *
      omega)
  simpa only [upd,val,one_mul,id_eq] using
    combineP (isPolyTime_const false) isPolyTime_id fold
def revPows : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: revPows k
private lemma foldl_build_revPows (bs : List Bool) :
    bs.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ)) =
      (2 ^ bs.length, revPows bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, revPows, List.singleton_append, Nat.pow_succ]
    congr 1
    omega
private lemma bitEncode_revPows_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (revPows k)).length ≤ k * (2 * N + 3) := by
  induction k with
  | zero => simp [revPows, bitEncode_nil]
  | succ k ih =>
    rw [revPows, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      Nat.succ_mul]
    have h1 := ih (by omega)
    nlinarith
theorem isPolyTime_powersDesc : IsPolyTime (fun n : ℕ => revPows (encodeNat n).length) := by
  let B : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hDouble : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => q.1.2.1 + q.1.2.1) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    combineP (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_append
  have hStep := isPolyTime_pair hDouble hCons
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((1 : ℕ), ([] : List ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    rw [foldl_build_revPows, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrev := bitEncode_revPows_len done.length N hdone_len
    have hmul : done.length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun n : ℕ => (false, (encodeNat n).reverse)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_bitsMSB
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun n : ℕ =>
      (((encodeNat n).reverse).foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2))
        ((1 : ℕ), ([] : List ℕ))).2) =
      (fun n : ℕ => revPows (encodeNat n).length) := by
    funext n
    rw [foldl_build_revPows, List.length_reverse]
  exact heq ▸ hComp
end PolyTimeLib
namespace PolyTimeRatLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib
theorem isPolyTime_of_bitEncode_eq_dom {α δ β : Type}
    [BitstringEncoding α] [BitstringEncoding δ] [BitstringEncoding β]
    {f : α → β} {g : δ → β} {enc : α → δ} (hg : IsPolyTime g)
    (he : ∀ a, bitEncode (enc a) = bitEncode a) (hf : ∀ a, f a = g (enc a)) :
    IsPolyTime f := by
  rcases hg with ⟨M, hM⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }, hM⟩
  have hout := M.outputsFun (enc a)
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [← he a, hf a]
  exact hout
theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.mapWithContext hg)

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.collectWithContext hh)

theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  have h1 : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h1
theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    combineP isPolyTime_leNat
        (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leNat)
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1
lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega
/-- Read a bounded natural answer one binary digit at a time. Only queries at
positive candidates have to agree with the cutoff; this includes truncation at zero. -/
private theorem cutoffNatP (value : ℕ × ℕ → ℕ) (small : ∀ a, value a ≤ a.1)
    (test : (ℕ × ℕ) × ℕ → Bool) (ht : IsPolyTime test)
    (cut : ∀ a q, 0 < q → (test (a,q) = true ↔ q ≤ value a)) : IsPolyTime value := by
  let advance (a : ℕ × ℕ) (r p : ℕ) := if test (a,r+p) then r+p else r
  have bounded (a) (xs : List ℕ) (r) (hr : r ≤ value a) : xs.foldl (advance a) r ≤ value a := by
    induction xs generalizing r with
    | nil => exact hr
    | cons p xs ih =>
      apply ih
      dsimp only [advance]
      split
      · rename_i ok
        by_cases pos : 0 < r+p
        · exact (cut a _ pos).mp ok
        · omega
      · exact hr
  have digits (a) (k r) (lo : r ≤ value a) (hi : value a < r+2^k) :
      (revPows k).foldl (advance a) r = value a := by
    induction k generalizing r with
    | zero => simp only [pow_zero] at hi; change r = value a; omega
    | succ k ih =>
      rw [revPows,List.foldl_cons]
      have pos : 0 < r+2^k := by positivity
      have testEq := cut a _ pos
      rw [Nat.pow_succ] at hi
      dsimp only [advance]
      split
      · rename_i h
        have lower := testEq.mp h
        apply ih <;> omega
      · rename_i h
        have upper := mt testEq.mpr h
        apply ih <;> omega
  have cand : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.2+z.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat
  have step : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => advance z.1.1 z.1.2 z.2) :=
    isPolyTime_ite (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) cand ht)
      cand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have fold := isPolyTime_foldlCtx (init:=fun _ : ℕ × ℕ => 0) (isPolyTime_const 0) step Polynomial.X (by
    intro a used rest
    have bound := bounded a used 0 (Nat.zero_le _)
    have len := encodeNat_length_mono (bound.trans (small a))
    change (encodeNat (used.foldl (advance a) 0)).length ≤ _
    obtain ⟨x,y⟩ := a
    change _ ≤ (encodeNat x).length at len
    simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit,bitEncode_nat_eq]
    omega)
  have pows := isPolyTime_comp (isPolyTime_fst (α:=ℕ) (β:=ℕ)) isPolyTime_powersDesc
  have computed := combineP isPolyTime_id pows fold
  convert computed using 1
  funext a
  have hi := ofBitsLE_lt_two_pow (encodeNat a.1)
  rw [ofBitsLE_encodeNat] at hi
  exact (digits a _ 0 (Nat.zero_le _) (by simpa using (small a).trans_lt hi)).symm

theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  apply cutoffNatP _ (fun a => Nat.sub_le ..) (fun z => decide (z.1.2+z.2 ≤ z.1.1))
  · exact combineP (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat
  · intro a q pos
    simp only [decide_eq_true_eq]
    omega

theorem isPolyTime_divNat : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) := by
  apply cutoffNatP _ (fun a => Nat.div_le_self ..)
    (fun z => decide (0 < z.1.2) && decide (z.2*z.1.2 ≤ z.1.1))
  · have divisor : IsPolyTime (fun z : (ℕ × ℕ) × ℕ => z.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have nonzero := combineP (isPolyTime_const 1) divisor isPolyTime_leNat
    exact combineP nonzero (combineP (combineP isPolyTime_snd divisor isPolyTime_mulNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat) isPolyTime_and
  · intro a q pos
    by_cases h : 0 < a.2
    · simp [h,Nat.le_div_iff_mul_le h]
    · have hz : a.2 = 0 := by omega
      simp [hz,pos.ne']

theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := by
  simpa only [Nat.mod_eq_sub_mul_div] using
    (combineP (isPolyTime_fst (α:=ℕ) (β:=ℕ))
      (combineP isPolyTime_snd isPolyTime_divNat isPolyTime_mulNat) isPolyTime_subNat)

private def euclidStep (xy : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if decide (xy.2 = 0) then xy else (xy.2, xy.1 % xy.2)
private lemma euclidStep_zero (x : ℕ) (c : Bool) : euclidStep (x, 0) c = (x, 0) := rfl
private lemma euclidStep_pos {x y : ℕ} (hy : y ≠ 0) (c : Bool) :
    euclidStep (x, y) c = (y, x % y) := by
  simp [euclidStep, hy]
private lemma foldl_euclidStep_inv (a b : ℕ) (xs : List Bool) (x y : ℕ)
    (hgcd : Nat.gcd x y = Nat.gcd a b) (hmax : x ≤ max a b ∧ y ≤ max a b) :
    let res := xs.foldl euclidStep (x, y)
    Nat.gcd res.1 res.2 = Nat.gcd a b ∧ res.1 ≤ max a b ∧ res.2 ≤ max a b := by
  induction xs generalizing x y with
  | nil => exact ⟨hgcd, hmax⟩
  | cons c xs ih =>
    simp only [List.foldl_cons]
    by_cases hy : y = 0
    · subst hy
      rw [euclidStep_zero]
      exact ih x 0 hgcd hmax
    · rw [euclidStep_pos hy]
      apply ih
      · rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
      · exact ⟨hmax.2, le_trans (Nat.mod_le x y) hmax.1⟩
/-- After two Euclidean steps, the second coordinate is at most half its previous value. -/
private lemma euclid_halves (x y : ℕ) (c d : Bool) :
    2 * (euclidStep (euclidStep (x,y) c) d).2 ≤ y := by
  rcases Nat.eq_zero_or_pos y with rfl | pos
  · simp only [euclidStep_zero, Nat.mul_zero, le_refl]
  rw [euclidStep_pos pos.ne']
  by_cases h : x % y = 0
  · simp [h,euclidStep_zero]
  rw [euclidStep_pos h]
  have rlt := Nat.mod_lt x pos
  have small := Nat.mod_lt y (Nat.pos_of_ne_zero h)
  have q := Nat.div_add_mod y (x%y)
  have one : 1 ≤ y / (x%y) := Nat.div_pos rlt.le (Nat.pos_of_ne_zero h)
  have room := Nat.mul_le_mul_left (x%y) one
  change 2 * (y % (x % y)) ≤ y
  omega

private lemma euclid_terminal (xs : List Bool) (x y k : ℕ) (val : y < 2^k)
    (fuel : 2*k ≤ xs.length) : (xs.foldl euclidStep (x,y)).2 = 0 := by
  induction k generalizing xs x y with
  | zero =>
    have : y = 0 := by simpa using val
    subst y
    induction xs with
    | nil => rfl
    | cons c l ih => simpa only [List.foldl_cons,euclidStep_zero] using ih (by omega)
  | succ k ih =>
    rcases xs with _ | ⟨c,_ | ⟨d,xs⟩⟩
    · simp at fuel
    · simp only [List.length_cons,List.length_nil] at fuel; omega
    have half := euclid_halves x y c d
    rw [Nat.pow_succ] at val
    rw [List.foldl_cons,List.foldl_cons]
    let z := euclidStep (euclidStep (x,y) c) d
    have shrunk : z.2 < 2^k := by change (euclidStep (euclidStep (x,y) c) d).2 < 2^k; omega
    exact ih xs z.1 z.2 shrunk (by simp only [List.length_cons] at fuel; omega)

theorem isPolyTime_gcdNat : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => decide (q.1.2.2 = 0)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const 0)
      isPolyTime_eqNat
  have hXY : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hNext : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool =>
      (q.1.2.2, q.1.2.1 % q.1.2.2)) :=
    isPolyTime_pair
      (isPolyTime_comp hXY isPolyTime_snd)
      (isPolyTime_comp hXY isPolyTime_modNat)
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => euclidStep q.1.2 q.2) :=
    isPolyTime_ite hCond hXY hNext
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2.foldl euclidStep p.1) := by
    refine isPolyTime_foldlCtx isPolyTime_id hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => euclidStep b g) (id ab) = done.foldl euclidStep ab := rfl
    rw [hfold_eq]
    have hinv := foldl_euclidStep_inv ab.1 ab.2 done ab.1 ab.2 rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hlen_max : (encodeNat (max ab.1 ab.2)).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, bitEncode_nat_eq, List.length_append, length_delimit]
      rcases max_choice ab.1 ab.2 with hmax | hmax <;> rw [hmax] <;> omega
    have hlen_ab : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have h1 : (encodeNat (done.foldl euclidStep ab).1).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.1) (le_trans hlen_max hlen_ab)
    have h2 : (encodeNat (done.foldl euclidStep ab).2).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.2) (le_trans hlen_max hlen_ab)
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  let uFn : (ℕ × ℕ) → List Bool := fun ab => List.replicate ((bitEncode ab).length + 1) true
  have huFn : IsPolyTime uFn := isPolyTime_unaryBitLenSucc
  have hLenList : IsPolyTime (fun ab : ℕ × ℕ => uFn ab ++ uFn ab) :=
    isPolyTime_comp (f := fun ab : ℕ × ℕ => (uFn ab, uFn ab)) (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair huFn huFn) isPolyTime_append
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, uFn ab ++ uFn ab)) :=
    isPolyTime_pair isPolyTime_id hLenList
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun ab : ℕ × ℕ => ((uFn ab ++ uFn ab).foldl euclidStep ab).1) =
      (fun ab : ℕ × ℕ => Nat.gcd ab.1 ab.2) := by
    funext ⟨a, b⟩
    set xs := uFn (a, b) ++ uFn (a, b)
    have hinv := foldl_euclidStep_inv a b xs a b rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hzero : (xs.foldl euclidStep (a, b)).2 = 0 := by
      apply euclid_terminal xs a b (encodeNat b).length
      · simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat b)
      · simp only [xs,uFn,List.length_append,List.length_replicate,bitEncode_pair,
          length_delimit,bitEncode_nat_eq]
        omega
    rw [← hinv.1, hzero, Nat.gcd_zero_right]
  exact heq ▸ hComp

private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith
theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  let addIndex (acc : List ℕ) (_ : α) := acc ++ [acc.length]
  have indices (xs : List α) (k : ℕ) :
      xs.foldl addIndex (List.range k) = List.range (k + xs.length) := by
    induction xs generalizing k with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldl_cons, addIndex, List.length_range, ← List.range_succ,
        ih, List.length_cons]
      congr 1
      omega
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × List ℕ) (β:=α)) isPolyTime_snd
  have step := combineP acc
    (isPolyTime_comp (isPolyTime_comp acc isPolyTime_listLength) isPolyTime_singleton) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) ([] : List ℕ)) step
    (Polynomial.X * (2 * Polynomial.X + 1)) (by
      intro a done rem
      change (bitEncode (done.foldl addIndex (List.range 0))).length ≤ _
      rw [indices,zero_add]
      let N := (bitEncode (a,done ++ rem)).length
      have len := list_length_le_bitEncode_length (done ++ rem)
      have bound : done.length ≤ N := by
        simp only [N,bitEncode_pair,List.length_append] at *
        omega
      exact (bitEncode_range_len _ _ bound).trans (by
        simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] using Nat.mul_le_mul_right (2*N+1) bound))
  have run := combineP (isPolyTime_const false) (isPolyTime_id (α:=List α)) fold
  change IsPolyTime (fun xs : List α => xs.foldl addIndex (List.range 0)) at run
  simpa only [indices,zero_add] using run
private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']
private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)
theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp

theorem isPolyTime_ltNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => !decide (p.2 ≤ p.1)) :=
    isPolyTime_comp (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leNat) isPolyTime_not
  have heq : (fun p : ℕ × ℕ => !decide (p.2 ≤ p.1)) = (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a < b
    · have h' : ¬ b ≤ a := by omega
      simp [h, h']
    · have h' : b ≤ a := by omega
      simp [h, h']
  exact heq ▸ h1


theorem isPolyTime_listRangeSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range (xs.length + 1)) := by
  have h1 : IsPolyTime (fun xs : List α => List.range xs.length ++ [xs.length]) :=
    combineP isPolyTime_listIndices
      (isPolyTime_comp isPolyTime_listLength isPolyTime_singleton) isPolyTime_append
  have heq : (fun xs : List α => List.range xs.length ++ [xs.length]) =
      (fun xs : List α => List.range (xs.length + 1)) := by
    funext xs
    exact (List.range_succ).symm
  exact heq ▸ h1

lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := rfl

lemma bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  simp [bitEncode_pair, List.length_append, length_delimit]

lemma bitEncode_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode a).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

lemma bitEncode_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode b).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega
end PolyTimeRatLib
end

end OMA.OT6549H2.PT

/-! ## Part 3: Bridge from `IsPolyTime` to `PolyTimeBool` + Extra Combinators -/

namespace OMA.OT6549H2.PolyBridge

open Computability Turing StateTransition OMA.OT6549H2.PT
open OMA.OT6549H2.PT.BitstringEncoding
open OMA.OT6549H2.PT.ComplexityTheory
open OMA.OT6549H2.PT.PolyTimeLib
open OMA.OT6549H2.PT.PolyTimeRatLib

private structure RawBits where
  val : List Bool

private instance : BitstringEncoding RawBits where
  encode x := x.val
  decode l := some ⟨l⟩
  decode_encode _ := rfl

private abbrev rawToListBoolTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.goto (fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun _ => false)
            (.push 0 (fun v => v.getD false)
              (.push 0 (fun _ => true)
                (.load (fun _ => none) (.goto (fun _ => 1))))))
          .halt)

private abbrev mkRawCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : rawToListBoolTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma rawToListBool_phase0 (xs acc : List Bool) :
    (flip bind rawToListBoolTM.step)^[xs.length + 1] (some (mkRawCfg (some 0) xs acc)) =
      some (mkRawCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : rawToListBoolTM.step (mkRawCfg (some 0) (b :: xs) acc) =
        some (mkRawCfg (some 0) xs (b :: acc)) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 0) none _ = TM2.Cfg.mk (some 0) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind rawToListBoolTM.step)^[xs.length + 1] (rawToListBoolTM.step (mkRawCfg (some 0) (b :: xs) acc)) = _
    rw [hstep, ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private lemma rawToListBool_phase1 (zs acc : List Bool) :
    (flip bind rawToListBoolTM.step)^[zs.length + 1] (some (mkRawCfg (some 1) acc zs)) =
      some (mkRawCfg none (bitEncode zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change rawToListBoolTM.step (mkRawCfg (some 1) acc []) = some (mkRawCfg none (bitEncode ([] : List Bool) ++ acc) [])
    simp only [bitEncode_nil, List.nil_append]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk none none _ = TM2.Cfg.mk none none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : rawToListBoolTM.step (mkRawCfg (some 1) acc (b :: zs)) =
        some (mkRawCfg (some 1) (true :: b :: false :: acc) zs) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind rawToListBoolTM.step)^[zs.length + 1] (rawToListBoolTM.step (mkRawCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (true :: b :: false :: acc)]
    have hbe : bitEncode (b :: zs).reverse ++ acc = bitEncode zs.reverse ++ (true :: b :: false :: acc) := by
      rw [List.reverse_cons, bitEncode_append, List.append_assoc]
      rfl
    rw [hbe]

private theorem isPolyTime_rawToListBool : IsPolyTime (fun x : RawBits => x.val) := by
  refine ⟨{
    tm := rawToListBoolTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let s : List Bool := x.val
  change TM2OutputsInTime rawToListBoolTM (List.map (Equiv.refl Bool).invFun s)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode s)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval s.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList rawToListBoolTM s = mkRawCfg (some 0) s [] := rfl
  have hhalt : mkRawCfg none (bitEncode s) [] = haltList rawToListBoolTM (bitEncode s) := rfl
  have hp0 := rawToListBool_phase0 s []
  rw [List.append_nil] at hp0
  have hp1 := rawToListBool_phase1 s.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp1
  let e0 : EvalsTo rawToListBoolTM.step (initList rawToListBoolTM s) (some (mkRawCfg (some 1) [] s.reverse)) :=
    ⟨s.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo rawToListBoolTM.step (mkRawCfg (some 1) [] s.reverse) (some (haltList rawToListBoolTM (bitEncode s))) :=
    ⟨s.reverse.length + 1, hp1⟩
  refine ⟨EvalsTo.trans rawToListBoolTM.step _ _ _ e0 e1, ?_⟩
  dsimp only [e0, e1, EvalsTo.trans]
  rw [List.length_reverse]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private abbrev listBoolToRawTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.pop 0 (fun _ _ => none)
                (.goto (fun _ => 0)))))
          (.goto (fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)

private abbrev mkRaw2Cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : listBoolToRawTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma listBoolToRaw_phase0 (xs acc : List Bool) :
    (flip bind listBoolToRawTM.step)^[xs.length + 1] (some (mkRaw2Cfg (some 0) (bitEncode xs) acc)) =
      some (mkRaw2Cfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, bitEncode_nil]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hbe : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := by
      rw [bitEncode_cons]; rfl
    have hstep : listBoolToRawTM.step (mkRaw2Cfg (some 0) (true :: b :: false :: bitEncode xs) acc) =
        some (mkRaw2Cfg (some 0) (bitEncode xs) (b :: acc)) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 0) none _ = TM2.Cfg.mk (some 0) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [hbe, List.length_cons, Function.iterate_succ_apply]
    change (flip bind listBoolToRawTM.step)^[xs.length + 1]
      (listBoolToRawTM.step (mkRaw2Cfg (some 0) (true :: b :: false :: bitEncode xs) acc)) = _
    rw [hstep, ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private lemma listBoolToRaw_phase1 (zs acc : List Bool) :
    (flip bind listBoolToRawTM.step)^[zs.length + 1] (some (mkRaw2Cfg (some 1) acc zs)) =
      some (mkRaw2Cfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk none none _ = TM2.Cfg.mk none none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : listBoolToRawTM.step (mkRaw2Cfg (some 1) acc (b :: zs)) =
        some (mkRaw2Cfg (some 1) (b :: acc) zs) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind listBoolToRawTM.step)^[zs.length + 1]
      (listBoolToRawTM.step (mkRaw2Cfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private lemma bitEncode_listBool_len_bridge (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, bitEncode_bool_len, ih, List.length_cons]
    omega

private theorem isPolyTime_listBoolToRaw : IsPolyTime (fun l : List Bool => RawBits.mk l) := by
  refine ⟨{
    tm := listBoolToRawTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun s => ?_
  }, fun _ => inferInstance⟩
  change TM2OutputsInTime listBoolToRawTM (List.map (Equiv.refl Bool).invFun (bitEncode s))
    (some (List.map (Equiv.refl Bool).invFun s))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval (bitEncode s).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList listBoolToRawTM (bitEncode s) = mkRaw2Cfg (some 0) (bitEncode s) [] := rfl
  have hhalt : mkRaw2Cfg none s [] = haltList listBoolToRawTM s := rfl
  have hp0 := listBoolToRaw_phase0 s []
  rw [List.append_nil] at hp0
  have hp1 := listBoolToRaw_phase1 s.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp1
  let e0 : EvalsTo listBoolToRawTM.step (initList listBoolToRawTM (bitEncode s))
      (some (mkRaw2Cfg (some 1) [] s.reverse)) :=
    ⟨s.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo listBoolToRawTM.step (mkRaw2Cfg (some 1) [] s.reverse)
      (some (haltList listBoolToRawTM s)) :=
    ⟨s.reverse.length + 1, hp1⟩
  refine ⟨EvalsTo.trans listBoolToRawTM.step _ _ _ e0 e1, ?_⟩
  dsimp only [e0, e1, EvalsTo.trans]
  rw [List.length_reverse, bitEncode_listBool_len_bridge]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega


/-! ### Extra Reusable `IsPolyTime` Combinators for `ℕ`, `Bool`, and `List` -/

theorem isPolyTime_maxNat : IsPolyTime (fun p : ℕ × ℕ => max p.1 p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.2 else p.1) :=
    isPolyTime_ite isPolyTime_leNat isPolyTime_snd isPolyTime_fst
  have heq : (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.2 else p.1) =
      (fun p : ℕ × ℕ => max p.1 p.2) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, max_eq_left (le_of_not_ge h)]
  exact heq ▸ h1

theorem isPolyTime_minNat : IsPolyTime (fun p : ℕ × ℕ => min p.1 p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.1 else p.2) :=
    isPolyTime_ite isPolyTime_leNat isPolyTime_fst isPolyTime_snd
  have heq : (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.1 else p.2) =
      (fun p : ℕ × ℕ => min p.1 p.2) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]
  exact heq ▸ h1

theorem isPolyTime_eqBool : IsPolyTime (fun p : Bool × Bool => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else !p.2) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_comp isPolyTime_snd isPolyTime_not)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else !p.2) =
      (fun p : Bool × Bool => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩; cases a <;> cases b <;> rfl
  exact heq ▸ h1

theorem isPolyTime_isEmpty {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.isEmpty) := by
  have h1 : IsPolyTime (fun xs : List α => decide (xs.length = 0)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_listLength (isPolyTime_const (0 : ℕ))) isPolyTime_eqNat
  have heq : (fun xs : List α => decide (xs.length = 0)) = (fun xs : List α => xs.isEmpty) := by
    funext xs; cases xs <;> rfl
  exact heq ▸ h1

theorem isPolyTime_reverse {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.reverse) := by
  have hStep : IsPolyTime (fun q : (Bool × List α) × α => [q.2] ++ q.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_append
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (acc : List α) (x : α) => [x] ++ acc) ([] : List α)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ([] : List α)) hStep Polynomial.X ?_
    intro a done rem
    have hrev : ∀ (l acc : List α),
        l.foldl (fun (acc : List α) (x : α) => [x] ++ acc) acc = l.reverse ++ acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons x t ih => intro acc; simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]; exact ih (x :: acc)
    have hlenRev : ∀ (l : List α), (bitEncode l.reverse).length = (bitEncode l).length := by
      intro l
      induction l with
      | nil => rfl
      | cons x t ih =>
        rw [List.reverse_cons, bitEncode_append, List.length_append, bitEncode_cons, bitEncode_cons,
          bitEncode_nil, List.length_append, List.length_append, List.length_nil, ih]
        omega
    change (bitEncode (done.foldl (fun (acc : List α) (x : α) => [x] ++ acc) [])).length ≤ _
    rw [hrev, List.append_nil, hlenRev]
    simp only [Polynomial.eval_X, bitEncode_pair, List.length_append, bitEncode_append]
    omega
  have hRun := isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold
  have heq : (fun xs : List α => xs.foldl (fun (acc : List α) (x : α) => [x] ++ acc) []) =
      (fun xs : List α => xs.reverse) := by
    funext xs
    have hrev : ∀ (l acc : List α),
        l.foldl (fun (acc : List α) (x : α) => [x] ++ acc) acc = l.reverse ++ acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons x t ih => intro acc; simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]; exact ih (x :: acc)
    rw [hrev, List.append_nil]
  exact heq ▸ hRun

theorem isPolyTime_tail {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.tail) := by
  have hStep : IsPolyTime (fun q : (Bool × (Bool × List α)) × α =>
      if q.1.2.1 then (true, q.1.2.2 ++ [q.2]) else (true, ([] : List α))) :=
    isPolyTime_ite
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
      (isPolyTime_pair (isPolyTime_const true)
        (isPolyTime_comp
          (isPolyTime_pair
            (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
            (isPolyTime_comp isPolyTime_snd isPolyTime_singleton))
          isPolyTime_append))
      (isPolyTime_const (true, ([] : List α)))
  have hspec : ∀ (xs : List α),
      xs.foldl (fun (st : Bool × List α) (x : α) =>
        if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, []) =
      (match xs with | [] => (false, []) | _ :: t => (true, t)) := by
    intro xs
    cases xs with
    | nil => rfl
    | cons x t =>
      simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
      have haux : ∀ (l acc : List α),
          l.foldl (fun (st : Bool × List α) (y : α) =>
            if st.1 then (true, st.2 ++ [y]) else (true, [])) (true, acc) = (true, acc ++ l) := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons y yt ih => intro acc; simp [List.foldl_cons, ih, List.append_assoc]
      simpa using haux t []
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : Bool × List α) (x : α) =>
        if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (false, ([] : List α))) hStep
      (Polynomial.X + Polynomial.C 4) ?_
    intro a done rem
    change (bitEncode (done.foldl (fun (st : Bool × List α) (x : α) =>
      if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, []))).length ≤ _
    rw [hspec done]
    cases done with
    | nil =>
      simp only [bitEncode_pair_len, bitEncode_bool_len, bitEncode_nil, List.length_nil,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
    | cons x t =>
      simp only [bitEncode_pair_len, bitEncode_bool_len, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, bitEncode_append, bitEncode_cons, List.length_append]
      omega
  have hRun := isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold) isPolyTime_snd
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : Bool × List α) (x : α) =>
        if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, [])).2) =
      (fun xs : List α => xs.tail) := by
    funext xs; rw [hspec xs]; cases xs <;> rfl
  exact heq ▸ hRun

theorem isPolyTime_headD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun xs : List α => xs.headD d) := by
  have h1 := isPolyTime_comp (isPolyTime_pair isPolyTime_id (isPolyTime_const (0 : ℕ)))
    (isPolyTime_listGetD d)
  have heq : (fun xs : List α => xs[0]?.getD d) = (fun xs : List α => xs.headD d) := by
    funext xs; cases xs <;> rfl
  exact heq ▸ h1

theorem isPolyTime_zipIdx {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.zipIdx) := by
  have hStep : IsPolyTime (fun q : (Bool × (ℕ × List (α × ℕ))) × α =>
      (q.1.2.1 + 1, q.1.2.2 ++ [(q.2, q.1.2.1)])) :=
    isPolyTime_pair
      (isPolyTime_comp
        (f := fun q : (Bool × (ℕ × List (α × ℕ))) × α => (q.1.2.1, (1 : ℕ)))
        (g := fun p : ℕ × ℕ => p.1 + p.2)
        (isPolyTime_pair
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          (isPolyTime_const (1 : ℕ)))
        isPolyTime_addNat)
      (isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          (isPolyTime_comp
            (isPolyTime_pair isPolyTime_snd
              (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst))
            isPolyTime_singleton))
        isPolyTime_append)
  have hspec : ∀ (xs : List α) (k : ℕ) (acc : List (α × ℕ)),
      xs.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) => (st.1 + 1, st.2 ++ [(x, st.1)])) (k, acc) =
      (k + xs.length, acc ++ xs.zipIdx k) := by
    intro xs
    induction xs with
    | nil => intro k acc; simp
    | cons x t ih =>
      intro k acc
      simp only [List.foldl_cons, List.zipIdx_cons, List.length_cons, ih, List.append_assoc,
        List.singleton_append]
      congr 1; omega
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) => (st.1 + 1, st.2 ++ [(x, st.1)])) (0, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), ([] : List (α × ℕ)))) hStep
      (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 10 * Polynomial.X + Polynomial.C 10) ?_
    intro a done rem
    change (bitEncode (done.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) =>
      (st.1 + 1, st.2 ++ [(x, st.1)])) (0, []))).length ≤ _
    rw [hspec done 0 [], zero_add, List.nil_append]
    set N := (bitEncode (a, done ++ rem)).length
    have hdoneN : (bitEncode done).length ≤ N := by
      simp only [N, bitEncode_pair_len, bitEncode_append, List.length_append]; omega
    have hlenN : done.length ≤ N := le_trans (list_length_le_bitEncode_length done) hdoneN
    have hzipLen : ∀ (l : List α) (k : ℕ), k + l.length ≤ N →
        (bitEncode (l.zipIdx k)).length ≤ 2 * (bitEncode l).length + l.length * (2 * N + 3) := by
      intro l
      induction l with
      | nil => intro _ _; simp [bitEncode_nil]
      | cons x t ihl =>
        intro k hk
        rw [List.zipIdx_cons, bitEncode_cons, bitEncode_cons, List.length_append, List.length_append,
          length_delimit, length_delimit, bitEncode_pair_len]
        have hklt : k < 2 ^ N := lt_of_lt_of_le (by simp at hk; omega) (le_of_lt Nat.lt_two_pow_self)
        have hkb : (bitEncode k).length ≤ N := by
          rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hklt
        have hrec := ihl (k + 1) (by simp at hk; omega)
        simp only [List.length_cons]
        nlinarith
    have hz := hzipLen done 0 (by omega)
    have hdn : (bitEncode done.length).length ≤ N := by
      rw [bitEncode_nat_eq]
      exact encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hlenN Nat.lt_two_pow_self)
    rw [bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hRun := isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold) isPolyTime_snd
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) => (st.1 + 1, st.2 ++ [(x, st.1)])) (0, [])).2) =
      (fun xs : List α => xs.zipIdx) := by
    funext xs; rw [hspec xs 0 [], List.nil_append]
  exact heq ▸ hRun


def FinTM2PolyFun (g : List Bool → List Bool) : Prop :=
  ∃ M : TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode g,
    ∀ k, Finite (M.tm.Γ k)

theorem finTM2PolyFun_of_isPolyTime {g : List Bool → List Bool} (hg : IsPolyTime g) :
    FinTM2PolyFun g := by
  have hcomp : IsPolyTime (fun x : RawBits => RawBits.mk (g x.val)) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_rawToListBool hg) isPolyTime_listBoolToRaw
  rcases hcomp with ⟨M, hFin⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun s => M.outputsFun ⟨s⟩
  }, hFin⟩

end OMA.OT6549H2.PolyBridge

/-! ## Part 2: Exact Two-Way Simulation Bridge `FP ↔ IsPolyTime` -/

namespace OMA.OT6549H2.FPBridge

open Computability Turing StateTransition
open OMA.OT6549H2.PT OMA.OT6549H2.PT.BitstringEncoding
open OMA.OT6549H2.PT.ComplexityTheory OMA.OT6549H2.PT.PolyTimeLib OMA.OT6549H2.PT.PolyTimeRatLib
open OMA.OT6549H2.PolyBridge
open OMA.S_tcs500_6549_oblivious_transfer_from_public_key_encry

abbrev Word := List Bool

def polyBound (B k t : ℕ) : ℕ := B * (t + 1) ^ k

inductive Move
  | left
  | stay
  | right

inductive Action (state cell tapes : Type) where
  | halt
  | step (next : state) (write : tapes → cell) (move : tapes → Move) (out : Option Bool)

structure TM where
  states : ℕ
  symbols : ℕ
  tapes : ℕ
  table : Fin (states + 1) → (Fin (tapes + 1) → Fin (symbols + 3)) → Bool →
    Action (Fin (states + 1)) (Fin (symbols + 3)) (Fin (tapes + 1))

structure Config (M : TM) where
  q : Fin (M.states + 1)
  head : Fin (M.tapes + 1) → ℤ
  cells : Fin (M.tapes + 1) → ℤ → Fin (M.symbols + 3)
  revOutput : Word

def initial (M : TM) (w : Word) : Config M :=
  ⟨0, fun _ => 0, fun i pos => if i = 0 ∧ pos ≥ 0 then
    match w[pos.toNat]? with
    | none => 0
    | some false => 1
    | some true => 2
    else 0, []⟩

def sim (M : TM) : ℕ → (ℕ → Bool) → Config M → Option Word
  | 0, _, _ => none
  | t + 1, r, s => match M.table s.q (fun i => s.cells i (s.head i)) (r 0) with
    | .halt => some s.revOutput.reverse
    | .step next wr mv out => sim M t (fun j => r (j + 1)) {
        q := next
        head := fun i => match mv i with
          | .left => s.head i - 1
          | .stay => s.head i
          | .right => s.head i + 1
        cells := fun i j => if j = s.head i then wr i else s.cells i j
        revOutput := out.toList ++ s.revOutput }

def det (M : TM) (w : Word) (t : ℕ) : Option Word :=
  sim M t (fun _ => false) (initial M w)

def FP (f : Word → Word) : Prop :=
  ∃ (M : TM) (B k : ℕ), ∀ w : Word, det M w (polyBound B k w.length) = some (f w)

/-! ### 2A. Helper combinators (`cons`, `powList`, `polyFuel`, `listEq`, `sim` monotonicity) -/

lemma isPolyTime_cons {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  isPolyTime_of_bitEncode_eq_cod isPolyTime_id (fun _ => rfl)

lemma bitEncode_list_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

lemma bitEncode_list_cons {α : Type} [BitstringEncoding α] (a : α) (xs : List α) :
    bitEncode (a :: xs) = delimit (bitEncode a) ++ bitEncode xs := rfl

lemma bitEncode_list_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, bitEncode_list_cons, ih, List.append_assoc]

lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := rfl

lemma bitEncode_listBool_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [bitEncode_list_cons, List.length_append, length_delimit, bitEncode_bool_len,
      ih, List.length_cons]
    omega

lemma bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

def listAny (xs : List Bool) : Bool :=
  xs.foldl (fun acc b => acc || b) false

def listAll (xs : List Bool) : Bool :=
  xs.foldl (fun acc b => acc && b) true

lemma listAny_foldl_eq (xs : List Bool) (init : Bool) :
    xs.foldl (fun acc b => acc || b) init = (init || xs.any id) := by
  induction xs generalizing init with
  | nil => simp
  | cons b xs ih =>
    simp only [List.foldl_cons, List.any_cons, id_eq, ih, Bool.or_assoc]

lemma listAll_foldl_eq (xs : List Bool) (init : Bool) :
    xs.foldl (fun acc b => acc && b) init = (init && xs.all id) := by
  induction xs generalizing init with
  | nil => simp
  | cons b xs ih =>
    simp only [List.foldl_cons, List.all_cons, id_eq, ih, Bool.and_assoc]

lemma listAny_eq_true (xs : List Bool) : listAny xs = true ↔ true ∈ xs := by
  simp only [listAny, listAny_foldl_eq, Bool.false_or, List.any_eq_true, id_eq, exists_eq_right]

lemma listAll_eq_true (xs : List Bool) : listAll xs = true ↔ ∀ b ∈ xs, b = true := by
  simp only [listAll, listAll_foldl_eq, Bool.true_and, List.all_eq_true, id_eq]

lemma isPolyTime_listAny : IsPolyTime listAny := by
  have hstep : IsPolyTime (fun q : (Bool × Bool) × Bool => q.1.2 || q.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_or
  have hfold := isPolyTime_foldlCtx (init := fun _ : Bool => false) (isPolyTime_const false) hstep
    (Polynomial.C 1) (by
      intro a done rem
      simp only [bitEncode_bool_len, Polynomial.eval_C, le_refl])
  exact combineP (isPolyTime_const false) isPolyTime_id hfold

lemma isPolyTime_listAll : IsPolyTime listAll := by
  have hstep : IsPolyTime (fun q : (Bool × Bool) × Bool => q.1.2 && q.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_and
  have hfold := isPolyTime_foldlCtx (init := fun _ : Bool => true) (isPolyTime_const true) hstep
    (Polynomial.C 1) (by
      intro a done rem
      simp only [bitEncode_bool_len, Polynomial.eval_C, le_refl])
  exact combineP (isPolyTime_const false) isPolyTime_id hfold

lemma isPolyTime_anyCtx {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Bool}
    (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => listAny ((f x).map (fun b => p (x, b)))) :=
  isPolyTime_comp (isPolyTime_mapCtx hf hp) isPolyTime_listAny

lemma isPolyTime_allCtx {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Bool}
    (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => listAll ((f x).map (fun b => p (x, b)))) :=
  isPolyTime_comp (isPolyTime_mapCtx hf hp) isPolyTime_listAll

lemma isPolyTime_listEq {α : Type} [DecidableEq α] [BitstringEncoding α] (d : α)
    (heqA : IsPolyTime (fun p : α × α => decide (p.1 = p.2))) :
    IsPolyTime (fun p : List α × List α => decide (p.1 = p.2)) := by
  have hlen : IsPolyTime (fun p : List α × List α => decide (p.1.length = p.2.length)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_listLength)
      (isPolyTime_comp isPolyTime_snd isPolyTime_listLength) isPolyTime_eqNat
  have hind : IsPolyTime (fun p : List α × List α => List.range p.1.length) :=
    isPolyTime_comp (g := fun xs : List α => List.range xs.length) isPolyTime_fst isPolyTime_listIndices
  have hitem : IsPolyTime (fun q : (List α × List α) × ℕ =>
      decide (q.1.1[q.2]?.getD d = q.1.2[q.2]?.getD d)) :=
    combineP
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd (isPolyTime_listGetD d))
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd (isPolyTime_listGetD d))
      heqA
  have hall := isPolyTime_allCtx hind hitem
  have hcomb : IsPolyTime (fun p : List α × List α =>
      decide (p.1.length = p.2.length) &&
        listAll ((List.range p.1.length).map (fun i => decide (p.1[i]?.getD d = p.2[i]?.getD d)))) :=
    combineP hlen hall isPolyTime_and
  have hfun : (fun p : List α × List α =>
      decide (p.1.length = p.2.length) &&
        listAll ((List.range p.1.length).map (fun i => decide (p.1[i]?.getD d = p.2[i]?.getD d)))) =
      (fun p : List α × List α => decide (p.1 = p.2)) := by
    funext ⟨xs, ys⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, listAll_eq_true, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨hlen, hall⟩
      apply List.ext_getElem hlen
      intro i hi1 hi2
      have h := hall (decide (xs[i]?.getD d = ys[i]?.getD d)) ⟨i, hi1, rfl⟩
      simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some,
        decide_eq_true_eq] at h
      exact h
    · rintro rfl
      refine ⟨rfl, ?_⟩
      rintro b ⟨i, hi, rfl⟩
      simp
  exact hfun ▸ hcomb

lemma isPolyTime_eqListNat : IsPolyTime (fun p : List ℕ × List ℕ => decide (p.1 = p.2)) :=
  isPolyTime_listEq 0 isPolyTime_eqNat

lemma isPolyTime_eqListBool : IsPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2)) :=
  isPolyTime_listEq false isPolyTime_eqBool

def powList (xs : List Bool) : ℕ → List Bool
  | 0 => [false]
  | r + 1 => xs.flatMap (fun _ => powList xs r)

lemma powList_length (xs : List Bool) (r : ℕ) : (powList xs r).length = xs.length ^ r := by
  induction r with
  | zero => simp [powList]
  | succ r ih =>
    simp only [powList, List.length_flatMap, ih, List.map_const', List.sum_replicate, smul_eq_mul,
      Nat.pow_succ, Nat.mul_comm]

lemma isPolyTime_powList (r : ℕ) : IsPolyTime (fun xs : List Bool => powList xs r) := by
  induction r with
  | zero => exact isPolyTime_const [false]
  | succ r ih => exact isPolyTime_flatMapCtx isPolyTime_id (isPolyTime_comp isPolyTime_fst ih)

def polyFuel (B k : ℕ) (w : List Bool) : List Bool :=
  (List.replicate B false).flatMap (fun _ => powList (false :: w) k)

lemma polyFuel_length (B k : ℕ) (w : List Bool) :
    (polyFuel B k w).length = polyBound B k w.length := by
  simp only [polyFuel, List.length_flatMap, powList_length, List.length_cons, List.map_const',
    List.length_replicate, List.sum_replicate, smul_eq_mul, polyBound]

lemma isPolyTime_polyFuel (B k : ℕ) : IsPolyTime (polyFuel B k) :=
  isPolyTime_flatMapCtx (isPolyTime_const (List.replicate B false))
    (isPolyTime_comp
      (combineP (isPolyTime_const false) isPolyTime_fst isPolyTime_cons)
      (isPolyTime_powList k))

lemma sim_mono (M : TM) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (r : ℕ → Bool) (cfg : Config M) {out : List Bool}
    (h : sim M t₁ r cfg = some out) : sim M t₂ r cfg = some out := by
  induction t₁ generalizing t₂ r cfg with
  | zero => simp [sim] at h
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      simp only [sim] at h ⊢
      cases htab : M.table cfg.q (fun i => cfg.cells i (cfg.head i)) (r 0) with
      | halt => rw [htab] at h; exact h
      | step next wr mv o =>
        rw [htab] at h
        exact ih (by omega) _ _ h

/-! ### 2B. Direction 1: `isPolyTime_of_FP : FP f → IsPolyTime f` -/

abbrev ZTape := List ℕ × List ℕ

def moveCode : Move → ℕ
  | .left => 0
  | .stay => 1
  | .right => 2

def moveHead (h : ℤ) : Move → ℤ
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def zStep (t : ZTape) (sym mv : ℕ) : ZTape :=
  if decide (mv = 0) then
    (t.1.tail, t.1.headD 0 :: sym :: t.2.tail)
  else if decide (mv = 1) then
    (t.1, sym :: t.2.tail)
  else
    (sym :: t.1, t.2.tail)

def zCell (head : ℤ) (t : ZTape) (pos : ℤ) : ℕ :=
  if head ≤ pos then t.2[(pos - head).toNat]?.getD 0
  else t.1[(head - 1 - pos).toNat]?.getD 0

lemma zCell_head (head : ℤ) (t : ZTape) : zCell head t head = t.2.headD 0 := by
  simp only [zCell, le_refl, ↓reduceIte, sub_self, Int.toNat_zero]
  cases t.2 <;> rfl

lemma getElem?_tail_nat (xs : List ℕ) (k : ℕ) : xs.tail[k]? = xs[k + 1]? := by
  cases xs with
  | nil => simp
  | cons a rest => rfl

lemma zCell_zStep (head : ℤ) (t : ZTape) (sym : ℕ) (mv : Move) (pos : ℤ) :
    zCell (moveHead head mv) (zStep t sym (moveCode mv)) pos =
      if pos = head then sym else zCell head t pos := by
  cases mv with
  | stay =>
    simp only [moveHead, moveCode, zStep, show (1 : ℕ) ≠ 0 by omega, decide_false,
      Bool.false_eq_true, decide_true, ↓reduceIte, zCell]
    by_cases hph : pos = head
    · subst hph; simp
    · by_cases hle : head ≤ pos
      · simp only [hph, ↓reduceIte, hle]
        generalize hk : (pos - head).toNat - 1 = k
        have hsub : (pos - head).toNat = k + 1 := by omega
        rw [hsub, List.getElem?_cons_succ, getElem?_tail_nat]
      · simp [hph, hle]
  | right =>
    simp only [moveHead, moveCode, zStep, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, zCell]
    by_cases hph : pos = head
    · subst hph
      have hnot : ¬ (pos + 1 ≤ pos) := by omega
      simp [hnot]
    · by_cases hle : head + 1 ≤ pos
      · have hle0 : head ≤ pos := by omega
        have hsub : (pos - (head + 1)).toNat + 1 = (pos - head).toNat := by omega
        simp only [hph, ↓reduceIte, hle, hle0, getElem?_tail_nat, hsub]
      · have hnot0 : ¬ (head ≤ pos) := by omega
        have hsub : (head + 1 - 1 - pos).toNat = (head - 1 - pos).toNat + 1 := by omega
        simp only [hph, ↓reduceIte, hle, hnot0, hsub, List.getElem?_cons_succ]
  | left =>
    simp only [moveHead, moveCode, zStep, decide_true, ↓reduceIte, zCell]
    by_cases hph : pos = head
    · subst hph
      have hle : pos - 1 ≤ pos := by omega
      simp [hle]
    · by_cases hpm1 : pos = head - 1
      · subst hpm1
        have hle : head - 1 ≤ head - 1 := le_rfl
        have hnot : ¬ (head ≤ head - 1) := by omega
        have hz : (head - 1 - (head - 1)).toNat = 0 := by omega
        simp only [hph, ↓reduceIte, hle, hnot, hz, List.getElem?_cons_zero, Option.getD_some]
        cases t.1 <;> rfl
      · by_cases hle : head - 1 ≤ pos
        · have hle0 : head ≤ pos := by omega
          simp only [hph, ↓reduceIte, hle, hle0]
          generalize hk : (pos - head).toNat - 1 = k
          have hsub : (pos - (head - 1)).toNat = k + 2 := by omega
          have hpos : (pos - head).toNat = k + 1 := by omega
          rw [hsub, hpos, List.getElem?_cons_succ, List.getElem?_cons_succ, getElem?_tail_nat]
        · have hnot0 : ¬ (head ≤ pos) := by omega
          have hsub : (head - 1 - 1 - pos).toNat + 1 = (head - 1 - pos).toNat := by omega
          simp only [hph, ↓reduceIte, hle, hnot0, getElem?_tail_nat, hsub]

lemma isPolyTime_zStep : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => zStep p.1 p.2.1 p.2.2) := by
  have ht1 : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.1.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have ht2 : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hsym : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.2.1) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hmv : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.2.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have ht1Tail : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.1.1.tail) :=
    isPolyTime_comp ht1 isPolyTime_tail
  have ht1Head : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.1.1.headD 0) :=
    isPolyTime_comp ht1 (isPolyTime_headD 0)
  have ht2Tail : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.1.2.tail) :=
    isPolyTime_comp ht2 isPolyTime_tail
  have hSymT2 : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.2.1 :: p.1.2.tail) :=
    combineP hsym ht2Tail isPolyTime_cons
  exact isPolyTime_ite (combineP hmv (isPolyTime_const 0) isPolyTime_eqNat)
    (isPolyTime_pair ht1Tail (combineP ht1Head hSymT2 isPolyTime_cons))
    (isPolyTime_ite (combineP hmv (isPolyTime_const 1) isPolyTime_eqNat)
      (isPolyTime_pair ht1 hSymT2)
      (isPolyTime_pair (combineP hsym ht1 isPolyTime_cons) ht2Tail))

abbrev TransOut := Bool × (ℕ × (List (ℕ × ℕ) × (Bool × Bool)))

def encodeAction {M : TM} :
    Action (Fin (M.states + 1)) (Fin (M.symbols + 3)) (Fin (M.tapes + 1)) → TransOut
  | .halt => (true, (0, ([], (false, false))))
  | .step next wr mv out =>
    (false, (next.val,
      ((List.finRange (M.tapes + 1)).map (fun i => ((wr i).val, moveCode (mv i))),
       match out with
       | none => (false, false)
       | some b => (true, b))))

noncomputable def transEntries (M : TM) : List ((ℕ × List ℕ) × TransOut) :=
  (Finset.univ : Finset (Fin (M.states + 1) × (Fin (M.tapes + 1) → Fin (M.symbols + 3)))).toList.map
    (fun p => ((p.1.val, (List.finRange (M.tapes + 1)).map (fun i => (p.2 i).val)),
      encodeAction (M.table p.1 p.2 false)))

def lookupTrans (entries : List ((ℕ × List ℕ) × TransOut)) (key : ℕ × List ℕ) : TransOut :=
  entries.foldl (fun acc e => if decide (e.1 = key) then e.2 else acc)
    (true, (0, ([], (false, false))))

lemma isPolyTime_lookupTrans (entries : List ((ℕ × List ℕ) × TransOut)) :
    IsPolyTime (lookupTrans entries) := by
  have hgen : ∀ (es : List ((ℕ × List ℕ) × TransOut)) (init : ℕ × List ℕ → TransOut),
      IsPolyTime init →
      IsPolyTime (fun key => es.foldl (fun acc e => if decide (e.1 = key) then e.2 else acc) (init key)) := by
    intro es
    induction es with
    | nil => intro init hinit; exact hinit
    | cons e rest ih =>
      intro init hinit
      have hcond : IsPolyTime (fun key : ℕ × List ℕ => decide (e.1 = key)) := by
        have h1 : IsPolyTime (fun key : ℕ × List ℕ =>
            decide (e.1.1 = key.1) && decide (e.1.2 = key.2)) :=
          combineP
            (combineP (isPolyTime_const e.1.1) isPolyTime_fst isPolyTime_eqNat)
            (combineP (isPolyTime_const e.1.2) isPolyTime_snd isPolyTime_eqListNat)
            isPolyTime_and
        have heq : (fun key : ℕ × List ℕ => decide (e.1.1 = key.1) && decide (e.1.2 = key.2)) =
            (fun key : ℕ × List ℕ => decide (e.1 = key)) := by
          funext ⟨a, b⟩; apply Bool.eq_iff_iff.mpr; simp [Prod.ext_iff]
        exact heq ▸ h1
      exact ih (fun key => if decide (e.1 = key) then e.2 else init key)
        (isPolyTime_ite hcond (isPolyTime_const e.2) hinit)
  exact hgen entries (fun _ => (true, (0, ([], (false, false))))) (isPolyTime_const _)

lemma lookupTrans_transEntries (M : TM) (q : Fin (M.states + 1))
    (syms : Fin (M.tapes + 1) → Fin (M.symbols + 3)) :
    lookupTrans (transEntries M) (q.val, (List.finRange (M.tapes + 1)).map (fun i => (syms i).val)) =
      encodeAction (M.table q syms false) := by
  let key := (q.val, (List.finRange (M.tapes + 1)).map (fun i => (syms i).val))
  let target := encodeAction (M.table q syms false)
  have hkeyInj : ∀ p : Fin (M.states + 1) × (Fin (M.tapes + 1) → Fin (M.symbols + 3)),
      (p.1.val, (List.finRange (M.tapes + 1)).map (fun i => (p.2 i).val)) = key → p = (q, syms) := by
    rintro ⟨q', syms'⟩ heq
    rcases Prod.mk.inj heq with ⟨hq, hs⟩
    have hq' : q' = q := Fin.ext hq
    have hs' : syms' = syms := by
      funext i
      have hget := congrArg (fun l : List ℕ => l[i.val]?) hs
      rw [List.getElem?_eq_getElem (by simp [i.isLt]), List.getElem?_eq_getElem (by simp [i.isLt]),
        List.getElem_map, List.getElem_map, List.getElem_finRange] at hget
      simp only [Fin.cast_mk, Fin.eta] at hget
      exact Fin.ext (Option.some.inj hget)
    exact Prod.ext hq' hs'
  have hmem : (key, target) ∈ transEntries M := by
    unfold transEntries
    rw [List.mem_map]
    exact ⟨(q, syms), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  have huniq : ∀ e ∈ transEntries M, e.1 = key → e.2 = target := by
    intro e he h1
    unfold transEntries at he
    rw [List.mem_map] at he
    obtain ⟨p, _, rfl⟩ := he
    have hp := hkeyInj p h1
    subst hp
    rfl
  have hfold : ∀ (es : List ((ℕ × List ℕ) × TransOut)) (acc : TransOut),
      (∀ e ∈ es, e.1 = key → e.2 = target) →
      (acc = target ∨ (key, target) ∈ es) →
      es.foldl (fun a e => if decide (e.1 = key) then e.2 else a) acc = target := by
    intro es
    induction es with
    | nil => intro acc _ h; rcases h with rfl | h; rfl; cases h
    | cons e rest ih =>
      intro acc hu h
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hu x (List.mem_cons_of_mem _ hx))
      by_cases hek : e.1 = key
      · left; simp [hek, hu e (List.mem_cons_self ..) hek]
      · simp only [hek, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases h with rfl | hm
        · left; rfl
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact absurd rfl hek
          · right; exact hm'
  exact hfold (transEntries M) _ huniq (Or.inr hmem)

abbrev SimState := (Bool × ℕ) × (List ZTape × List Bool)

noncomputable def simStep (M : TM) (st : SimState) : SimState :=
  if st.1.1 then st
  else
    let key : ℕ × List ℕ := (st.1.2, st.2.1.map (fun t => t.2.headD 0))
    let tr := lookupTrans (transEntries M) key
    if tr.1 then
      ((true, st.1.2), st.2)
    else
      let newTapes := (List.range (M.tapes + 1)).map (fun i =>
        let t := st.2.1[i]?.getD ([], [])
        let act := tr.2.2.1[i]?.getD (0, 1)
        zStep t act.1 act.2)
      let newOut := if tr.2.2.2.1 then tr.2.2.2.2 :: st.2.2 else st.2.2
      ((false, tr.2.1), (newTapes, newOut))

def simInit (M : TM) (w : List Bool) : SimState :=
  let tape0 : ZTape := ([], w.map (fun b => if b then 2 else 1))
  let tapes : List ZTape := (List.range (M.tapes + 1)).map (fun i =>
    if decide (i = 0) then tape0 else ([], []))
  ((false, 0), (tapes, []))

def RepSimState (M : TM) (st : SimState) (cfg : Config M) : Prop :=
  st.1.1 = false ∧
  st.1.2 = cfg.q.val ∧
  st.2.1.length = M.tapes + 1 ∧
  st.2.2 = cfg.revOutput ∧
  ∀ (i : Fin (M.tapes + 1)) (pos : ℤ),
    zCell (cfg.head i) (st.2.1[i.val]?.getD ([], [])) pos = (cfg.cells i pos).val

lemma repSimState_init (M : TM) (w : List Bool) : RepSimState M (simInit M w) (initial M w) := by
  refine ⟨rfl, rfl, by simp [simInit], rfl, ?_⟩
  intro i pos
  simp only [simInit, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
    initial, zCell]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp only [Fin.val_zero, decide_true, ↓reduceIte, true_and, sub_zero]
    by_cases hpos : 0 ≤ pos
    · simp only [hpos, ↓reduceIte, List.getElem?_map]
      cases hw : w[pos.toNat]? with
      | none => simp
      | some b =>
        cases b
        · simp [Nat.mod_eq_of_lt (show 1 < M.symbols + 3 by omega)]
        · simp [Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega)]
    · simp [hpos]
  · have hi0 : i ≠ 0 := fun h => hi (congrArg Fin.val h)
    simp [hi, hi0]

lemma simStep_halted (M : TM) (st : SimState) (h : st.1.1 = true) : simStep M st = st := by
  simp [simStep, h]

lemma simStep_iter_halted (M : TM) (t : ℕ) (st : SimState) (h : st.1.1 = true) :
    (simStep M)^[t] st = st := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, simStep_halted M st h, ih]

lemma simStep_spec (M : TM) (t : ℕ) (st : SimState) (cfg : Config M) {out : List Bool}
    (hrep : RepSimState M st cfg)
    (hsim : sim M t (fun _ => false) cfg = some out) :
    ((simStep M)^[t] st).1.1 = true ∧ ((simStep M)^[t] st).2.2.reverse = out := by
  induction t generalizing st cfg with
  | zero => simp [sim] at hsim
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    simp only [sim] at hsim
    have hkey : (st.1.2, st.2.1.map (fun tp => tp.2.headD 0)) =
        (cfg.q.val, (List.finRange (M.tapes + 1)).map (fun i => (cfg.cells i (cfg.head i)).val)) := by
      refine Prod.ext hrep.2.1 ?_
      apply List.ext_getElem (by simp [hrep.2.2.1])
      intro j hj1 hj2
      have hj : j < M.tapes + 1 := by simp [hrep.2.2.1] at hj1; omega
      simp only [List.getElem_map, List.getElem_finRange]
      have hc := hrep.2.2.2.2 ⟨j, hj⟩ (cfg.head ⟨j, hj⟩)
      rw [zCell_head, List.getElem?_eq_getElem (hrep.2.2.1.symm ▸ hj), Option.getD_some] at hc
      exact hc
    cases htab : M.table cfg.q (fun i => cfg.cells i (cfg.head i)) false with
    | halt =>
      rw [htab] at hsim
      have hout : cfg.revOutput.reverse = out := Option.some.inj hsim
      have hst1 : simStep M st = ((true, st.1.2), st.2) := by
        unfold simStep
        dsimp only
        rw [if_neg (by rw [hrep.1]; decide), hkey, lookupTrans_transEntries, htab]
        rfl
      rw [hst1, simStep_iter_halted M t _ rfl]
      exact ⟨rfl, by rw [hrep.2.2.2.1, hout]⟩
    | step next wr mv o =>
      rw [htab] at hsim
      have hst1 : simStep M st =
          ((false, next.val),
           ((List.range (M.tapes + 1)).map (fun i =>
              let tp := st.2.1[i]?.getD ([], [])
              let act := ((List.finRange (M.tapes + 1)).map (fun j => ((wr j).val, moveCode (mv j))))[i]?.getD (0, 1)
              zStep tp act.1 act.2),
            o.toList ++ st.2.2)) := by
        unfold simStep
        dsimp only
        rw [if_neg (by rw [hrep.1]; decide), hkey, lookupTrans_transEntries, htab]
        cases o <;> rfl
      rw [hst1]
      apply ih _ _ _ hsim
      refine ⟨rfl, rfl, by simp, ?_, ?_⟩
      · cases o <;> simp [hrep.2.2.2.1]
      · intro i pos
        simp only [List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
        have hact : (List.finRange (M.tapes + 1))[i.val]? = some i := by
          rw [List.getElem?_eq_getElem (by simp [i.isLt]), List.getElem_finRange]; rfl
        rw [hact, Option.map_some, Option.getD_some]
        have hz := zCell_zStep (cfg.head i) (st.2.1[i.val]?.getD ([], [])) (wr i).val (mv i) pos
        rw [hrep.2.2.2.2 i pos] at hz
        cases hmv : mv i <;>
          (rw [hmv] at hz; simp only [moveHead] at hz; dsimp only; rw [hz];
           by_cases hpos : pos = cfg.head i <;> simp [hpos])

lemma isPolyTime_simStep (M : TM) : IsPolyTime (simStep M) := by
  have hKey : IsPolyTime (fun st : SimState => (st.1.2, st.2.1.map (fun t => t.2.headD 0))) :=
    isPolyTime_pair
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
        (isPolyTime_map (isPolyTime_comp isPolyTime_snd (isPolyTime_headD 0))))
  have hTr : IsPolyTime (fun st : SimState =>
      lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun t => t.2.headD 0))) :=
    isPolyTime_comp hKey (isPolyTime_lookupTrans (transEntries M))
  have hTapes : IsPolyTime (fun st : SimState =>
      (List.range (M.tapes + 1)).map (fun i =>
        let t := st.2.1[i]?.getD ([], [])
        let act := (lookupTrans (transEntries M)
          (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.1[i]?.getD (0, 1)
        zStep t act.1 act.2)) :=
    isPolyTime_mapCtx (isPolyTime_const (List.range (M.tapes + 1)))
      (isPolyTime_comp
        (isPolyTime_pair
          (combineP (isPolyTime_comp isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_fst))
            isPolyTime_snd (isPolyTime_listGetD ([], [])))
          (combineP
            (isPolyTime_comp isPolyTime_fst
              (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hTr isPolyTime_snd) isPolyTime_snd)
                isPolyTime_fst))
            isPolyTime_snd (isPolyTime_listGetD (0, 1))))
        isPolyTime_zStep)
  have hOut : IsPolyTime (fun st : SimState =>
      if (lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.2.1
      then (lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.2.2 :: st.2.2
      else st.2.2) :=
    isPolyTime_ite
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hTr isPolyTime_snd)
        isPolyTime_snd) isPolyTime_snd) isPolyTime_fst)
      (combineP
        (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hTr isPolyTime_snd)
          isPolyTime_snd) isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_cons)
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
  exact isPolyTime_ite
    (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
    isPolyTime_id
    (isPolyTime_ite
      (isPolyTime_comp hTr isPolyTime_fst)
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
        isPolyTime_snd)
      (isPolyTime_pair
        (isPolyTime_pair (isPolyTime_const false)
          (isPolyTime_comp (isPolyTime_comp hTr isPolyTime_snd) isPolyTime_fst))
        (isPolyTime_pair hTapes hOut)))

lemma isPolyTime_simInit (M : TM) : IsPolyTime (simInit M) := by
  have hTape0 : IsPolyTime (fun w : List Bool => (([] : List ℕ), w.map (fun b => if b then 2 else 1))) :=
    isPolyTime_pair (isPolyTime_const [])
      (isPolyTime_map (isPolyTime_ite isPolyTime_id (isPolyTime_const 2) (isPolyTime_const 1)))
  have hTapes : IsPolyTime (fun w : List Bool =>
      (List.range (M.tapes + 1)).map (fun i =>
        if decide (i = 0) then (([] : List ℕ), w.map (fun b => if b then 2 else 1)) else ([], []))) :=
    isPolyTime_mapCtx (isPolyTime_const (List.range (M.tapes + 1)))
      (isPolyTime_ite
        (combineP isPolyTime_snd (isPolyTime_const 0) isPolyTime_eqNat)
        (isPolyTime_comp isPolyTime_fst hTape0)
        (isPolyTime_const ([], [])))
  exact isPolyTime_pair (isPolyTime_const (false, 0)) (isPolyTime_pair hTapes (isPolyTime_const []))

lemma bitEncode_listNat_bound (xs : List ℕ) (B : ℕ) (hB : ∀ x ∈ xs, (bitEncode x).length ≤ B) :
    (bitEncode xs).length ≤ (2 * B + 1) * xs.length := by
  induction xs with
  | nil => simp [bitEncode_list_nil]
  | cons a rest ih =>
    rw [bitEncode_list_cons, List.length_append, length_delimit, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have hr := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    nlinarith

lemma bitEncode_simState_bound (M : TM) (st : SimState) (L : ℕ)
    (hq : st.1.2 ≤ M.states)
    (htlen : st.2.1.length = M.tapes + 1)
    (hcells : ∀ t ∈ st.2.1, t.1.length + t.2.length ≤ L ∧
      (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2))
    (hout : st.2.2.length ≤ L) :
    let C := 2 * (M.symbols + 3) + 1
    (bitEncode st).length ≤ 20 * (M.states + 1) + 20 * (M.tapes + 1) * (4 * C * L + 10) + 10 * L + 50 := by
  intro C
  have hsymBit : ∀ x : ℕ, x ≤ M.symbols + 2 → (bitEncode x).length ≤ M.symbols + 3 := by
    intro x hx
    rw [bitEncode_nat_eq]
    exact encodeNat_length_le_of_lt_two_pow x (M.symbols + 3)
      (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  have hqBit : (bitEncode st.1.2).length ≤ M.states + 1 := by
    rw [bitEncode_nat_eq]
    exact encodeNat_length_le_of_lt_two_pow st.1.2 (M.states + 1)
      (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  have htapesBit : ∀ ts : List ZTape,
      (∀ t ∈ ts, t.1.length + t.2.length ≤ L ∧
        (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) →
      (bitEncode ts).length ≤ ts.length * (6 * C * L + 4) := by
    intro ts hts
    induction ts with
    | nil => simp [bitEncode_list_nil]
    | cons t rest ih =>
      rw [bitEncode_list_cons, List.length_append, length_delimit, bitEncode_pair_len,
        List.length_cons]
      have ht := hts t (List.mem_cons_self ..)
      have h1 : (bitEncode t.1).length ≤ C * t.1.length :=
        bitEncode_listNat_bound t.1 (M.symbols + 3) (fun x hx => hsymBit x (ht.2.1 x hx))
      have h2 : (bitEncode t.2).length ≤ C * t.2.length :=
        bitEncode_listNat_bound t.2 (M.symbols + 3) (fun x hx => hsymBit x (ht.2.2 x hx))
      have hr := ih (fun u hu => hts u (List.mem_cons_of_mem _ hu))
      have hCL : C * t.1.length + C * t.2.length ≤ C * L := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left C ht.1
      nlinarith
  have hT := htapesBit st.2.1 hcells
  rw [htlen] at hT
  rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_bool_len,
    bitEncode_listBool_len]
  nlinarith

lemma simStep_preserves_bound (M : TM) (st : SimState) (L : ℕ)
    (hq : st.1.2 ≤ M.states)
    (htlen : st.2.1.length = M.tapes + 1)
    (hcells : ∀ t ∈ st.2.1, t.1.length + t.2.length ≤ L ∧
      (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2))
    (hout : st.2.2.length ≤ L) :
    let st' := simStep M st
    st'.1.2 ≤ M.states ∧
    st'.2.1.length = M.tapes + 1 ∧
    (∀ t ∈ st'.2.1, t.1.length + t.2.length ≤ L + 2 ∧
      (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) ∧
    st'.2.2.length ≤ L + 1 := by
  have hTrBound : ∀ (es : List ((ℕ × List ℕ) × TransOut)) (key : ℕ × List ℕ),
      (∀ e ∈ es, e.2.2.1 ≤ M.states ∧ ∀ p ∈ e.2.2.2.1, p.1 ≤ M.symbols + 2) →
      (lookupTrans es key).2.1 ≤ M.states ∧ ∀ p ∈ (lookupTrans es key).2.2.1, p.1 ≤ M.symbols + 2 := by
    intro es key hes
    unfold lookupTrans
    have hgen : ∀ (l : List ((ℕ × List ℕ) × TransOut)) (acc : TransOut),
        (acc.2.1 ≤ M.states ∧ ∀ p ∈ acc.2.2.1, p.1 ≤ M.symbols + 2) →
        (∀ e ∈ l, e.2.2.1 ≤ M.states ∧ ∀ p ∈ e.2.2.2.1, p.1 ≤ M.symbols + 2) →
        let r := l.foldl (fun a e => if decide (e.1 = key) then e.2 else a) acc
        r.2.1 ≤ M.states ∧ ∀ p ∈ r.2.2.1, p.1 ≤ M.symbols + 2 := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons e rest ih =>
        intro acc hacc hl
        simp only [List.foldl_cons]
        apply ih
        · split_ifs
          · exact hl e (List.mem_cons_self ..)
          · exact hacc
        · exact fun x hx => hl x (List.mem_cons_of_mem _ hx)
    exact hgen es _ ⟨Nat.zero_le _, by simp⟩ hes
  have hTE : ∀ e ∈ transEntries M, e.2.2.1 ≤ M.states ∧ ∀ p ∈ e.2.2.2.1, p.1 ≤ M.symbols + 2 := by
    intro e he
    unfold transEntries at he
    rw [List.mem_map] at he
    obtain ⟨⟨q, syms⟩, _, rfl⟩ := he
    dsimp only
    cases M.table q syms false with
    | halt => exact ⟨Nat.zero_le _, by simp [encodeAction]⟩
    | step next wr mv o =>
      refine ⟨by dsimp only [encodeAction]; have := next.isLt; omega, ?_⟩
      intro p hp
      simp only [encodeAction, List.mem_map] at hp
      obtain ⟨j, _, rfl⟩ := hp
      have := (wr j).isLt; omega
  dsimp only [simStep]
  by_cases h1 : st.1.1 = true
  · rw [if_pos h1]
    refine ⟨hq, htlen, fun t ht => ?_, by omega⟩
    have h := hcells t ht; exact ⟨by omega, h.2⟩
  · rw [if_neg h1]
    by_cases h2 : (lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun t => t.2.headD 0))).1 = true
    · rw [if_pos h2]
      refine ⟨hq, htlen, fun t ht => ?_, by dsimp only; omega⟩
      have h := hcells t ht; exact ⟨by omega, h.2⟩
    · rw [if_neg h2]
      have htr := hTrBound (transEntries M) (st.1.2, st.2.1.map (fun t => t.2.headD 0)) hTE
      refine ⟨htr.1, by simp, ?_, ?_⟩
      · intro t ht
        simp only [List.mem_map, List.mem_range] at ht
        obtain ⟨i, hi, rfl⟩ := ht
        have hti : st.2.1[i]?.getD ([], []) ∈ st.2.1 := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem (by omega)
        have hc := hcells _ hti
        have hsym : ((lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.1[i]?.getD (0, 1)).1 ≤
            M.symbols + 2 := by
          cases hg : (lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.1[i]? with
          | none => simp
          | some p =>
            rw [Option.getD_some]
            exact htr.2 p (List.mem_of_getElem? hg)
        generalize htp : st.2.1[i]?.getD ([], []) = tp at hc ⊢
        generalize hact : (lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.1[i]?.getD (0, 1) = act at hsym ⊢
        unfold zStep
        have hhead : tp.1.headD 0 ≤ M.symbols + 2 := by
          cases h1l : tp.1 with
          | nil => simp
          | cons a rest => exact hc.2.1 a (by rw [h1l]; exact List.mem_cons_self ..)
        have ht1t : tp.1.tail.length ≤ tp.1.length := by cases tp.1 <;> simp
        have ht2t : tp.2.tail.length ≤ tp.2.length := by cases tp.2 <;> simp
        have ht1m : ∀ x ∈ tp.1.tail, x ≤ M.symbols + 2 := by
          intro x hx; exact hc.2.1 x (List.mem_of_mem_tail hx)
        have ht2m : ∀ x ∈ tp.2.tail, x ≤ M.symbols + 2 := by
          intro x hx; exact hc.2.2 x (List.mem_of_mem_tail hx)
        split_ifs
        · refine ⟨by simp; omega, ht1m, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hhead
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact hsym
            · exact ht2m x hx''
        · refine ⟨by simp; omega, hc.2.1, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hsym
          · exact ht2m x hx'
        · refine ⟨by simp; omega, ?_, ht2m⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hsym
          · exact hc.2.1 x hx'
      · dsimp only
        split_ifs <;> (try simp) <;> omega

private lemma simIter_bound (M : TM) (w done : List Bool) :
    let st := done.foldl (fun s _ => simStep M s) (simInit M w)
    st.1.2 ≤ M.states ∧ st.2.1.length = M.tapes + 1 ∧
    (∀ t ∈ st.2.1, t.1.length + t.2.length ≤ w.length + 2 * done.length ∧
      (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) ∧
    st.2.2.length ≤ w.length + 2 * done.length := by
  have hinit : (simInit M w).1.2 ≤ M.states ∧ (simInit M w).2.1.length = M.tapes + 1 ∧
      (∀ t ∈ (simInit M w).2.1, t.1.length + t.2.length ≤ w.length ∧
        (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) ∧
      (simInit M w).2.2.length ≤ w.length := by
    refine ⟨Nat.zero_le _, by simp [simInit], ?_, by simp [simInit]⟩
    intro t ht
    simp only [simInit, List.mem_map, List.mem_range] at ht
    obtain ⟨i, _, rfl⟩ := ht
    split_ifs
    · refine ⟨by simp, by simp, ?_⟩
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp
  have hgen : ∀ (ds : List Bool) (s : SimState) (L : ℕ),
      s.1.2 ≤ M.states → s.2.1.length = M.tapes + 1 →
      (∀ t ∈ s.2.1, t.1.length + t.2.length ≤ L ∧
        (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) →
      s.2.2.length ≤ L →
      let r := ds.foldl (fun acc _ => simStep M acc) s
      r.1.2 ≤ M.states ∧ r.2.1.length = M.tapes + 1 ∧
      (∀ t ∈ r.2.1, t.1.length + t.2.length ≤ L + 2 * ds.length ∧
        (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) ∧
      r.2.2.length ≤ L + 2 * ds.length := by
    intro ds
    induction ds with
    | nil =>
      intro s L h1 h2 h3 h4
      dsimp only [List.foldl_nil, List.length_nil]
      rw [Nat.mul_zero, Nat.add_zero]
      exact ⟨h1, h2, h3, h4⟩
    | cons _ rest ih =>
      intro s L h1 h2 h3 h4
      dsimp only [List.foldl_cons, List.length_cons]
      have hs := simStep_preserves_bound M s L h1 h2 h3 h4
      have hr := ih (simStep M s) (L + 2) hs.1 hs.2.1 hs.2.2.1 (by omega)
      have heqL : L + 2 + 2 * rest.length = L + 2 * (rest.length + 1) := by omega
      rw [heqL] at hr
      exact hr
  exact hgen done (simInit M w) w.length hinit.1 hinit.2.1 hinit.2.2.1 hinit.2.2.2

private lemma simIter_bitEncode_bound (M : TM) (w done rem : List Bool) :
    let C := 2 * (M.symbols + 3) + 1
    let K0 := 20 * (M.states + 1) + 20 * (M.tapes + 1) * 10 + 50
    let K1 := 20 * (M.tapes + 1) * (4 * C) + 10
    (bitEncode (done.foldl (fun s _ => simStep M s) (simInit M w))).length ≤
      (Polynomial.C (2 * K1) * Polynomial.X + Polynomial.C K0).eval (bitEncode (w, done ++ rem)).length := by
  intro C K0 K1
  have hb := simIter_bound M w done
  have hbit := bitEncode_simState_bound M (done.foldl (fun s _ => simStep M s) (simInit M w))
    (w.length + 2 * done.length) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hwd : w.length + done.length ≤ (bitEncode (w, done ++ rem)).length := by
    rw [bitEncode_pair_len, bitEncode_listBool_len, bitEncode_listBool_len, List.length_append]
    omega
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
  have h1 : 20 * (M.states + 1) + 20 * (M.tapes + 1) * (4 * C * (w.length + 2 * done.length) + 10) +
      10 * (w.length + 2 * done.length) + 50 = K1 * (w.length + 2 * done.length) + K0 := by
    dsimp only [K0, K1]; ring
  have h2 : K1 * (w.length + 2 * done.length) ≤ 2 * K1 * (bitEncode (w, done ++ rem)).length := by
    calc K1 * (w.length + 2 * done.length)
        ≤ K1 * (2 * (bitEncode (w, done ++ rem)).length) := Nat.mul_le_mul_left K1 (by omega)
      _ = 2 * K1 * (bitEncode (w, done ++ rem)).length := by ring
  exact (hbit.trans_eq h1).trans (Nat.add_le_add_right h2 K0)

theorem isPolyTime_of_FP {f : List Bool → List Bool} (hf : FP f) : IsPolyTime f := by
  obtain ⟨M, B, k, hdet⟩ := hf
  let C := 2 * (M.symbols + 3) + 1
  let K0 := 20 * (M.states + 1) + 20 * (M.tapes + 1) * 10 + 50
  let K1 := 20 * (M.tapes + 1) * (4 * C) + 10
  let stepFn : (List Bool × SimState) × Bool → SimState := fun q => simStep M q.1.2
  have hStep : IsPolyTime stepFn :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) (isPolyTime_simStep M)
  have hFold : IsPolyTime (fun p : List Bool × List Bool =>
      p.2.foldl (fun s _ => simStep M s) (simInit M p.1)) :=
    isPolyTime_foldlCtx (init := simInit M) (step := stepFn) (isPolyTime_simInit M) hStep
      (Polynomial.C (2 * K1) * Polynomial.X + Polynomial.C K0)
      (fun w done rem => simIter_bitEncode_bound M w done rem)
  have hRun0 : IsPolyTime (fun w : List Bool =>
      (polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w)) :=
    combineP (f := id) (g := polyFuel B k)
      (op := fun p : List Bool × List Bool => p.2.foldl (fun s _ => simStep M s) (simInit M p.1))
      isPolyTime_id (isPolyTime_polyFuel B k) hFold
  have hRun : IsPolyTime (fun w : List Bool =>
      ((polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w)).2.2.reverse) :=
    isPolyTime_comp
      (f := fun w : List Bool => ((polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w)).2.2)
      (g := List.reverse)
      (isPolyTime_comp
        (f := fun w : List Bool => ((polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w)).2)
        (g := Prod.snd)
        (isPolyTime_comp
          (f := fun w : List Bool => (polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w))
          (g := Prod.snd) hRun0 isPolyTime_snd)
        isPolyTime_snd)
      isPolyTime_reverse
  have heq : (fun w : List Bool =>
      ((polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w)).2.2.reverse) = f := by
    funext w
    have hfoldIter : ∀ (ds : List Bool) (s : SimState),
        ds.foldl (fun acc _ => simStep M acc) s = (simStep M)^[ds.length] s := by
      intro ds
      induction ds with
      | nil => intro s; rfl
      | cons _ rest ih => intro s; simp [List.foldl_cons, ih, Function.iterate_succ_apply]
    rw [hfoldIter, polyFuel_length]
    exact (simStep_spec M (polyBound B k w.length) (simInit M w) (initial M w)
      (repSimState_init M w) (hdet w)).2
  exact heq ▸ hRun

/-! ### 2C. Direction 2: `FP_of_isPolyTime : IsPolyTime f → FP f` -/

private def stmtList {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | s@(.push _ _ q) => s :: stmtList q
  | s@(.pop _ _ q) => s :: stmtList q
  | s@(.peek _ _ q) => s :: stmtList q
  | s@(.load _ q) => s :: stmtList q
  | s@(.branch _ q₁ q₂) => s :: (stmtList q₁ ++ stmtList q₂)
  | s@(.goto _) => [s]
  | s@(.halt) => [s]

private def stmtCost {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 2 + stmtCost q
  | .pop _ _ q => 1 + stmtCost q
  | .peek _ _ q => 1 + stmtCost q
  | .load _ q => 1 + stmtCost q
  | .branch _ q₁ q₂ => 1 + max (stmtCost q₁) (stmtCost q₂)
  | .goto _ => 1
  | .halt => 1

private def stmtPushes2 {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes2 q
  | .pop _ _ q => stmtPushes2 q
  | .peek _ _ q => stmtPushes2 q
  | .load _ q => stmtPushes2 q
  | .branch _ q₁ q₂ => max (stmtPushes2 q₁) (stmtPushes2 q₂)
  | .goto _ => 0
  | .halt => 0

private lemma self_mem_stmtList {Γ : K → Type*} {Λ σ : Type*} (s : TM2.Stmt Γ Λ σ) :
    s ∈ stmtList s := by
  cases s <;> simp [stmtList]

private lemma stmtList_sub {Γ : K → Type*} {Λ σ : Type*} {s₁ s₂ : TM2.Stmt Γ Λ σ}
    (h : s₁ ∈ stmtList s₂) : ∀ x ∈ stmtList s₁, x ∈ stmtList s₂ := by
  induction s₂ with
  | push _ _ q ih =>
    simp only [stmtList, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · intro x hx; exact List.mem_cons.mp hx
    · intro x hx; exact Or.inr (ih h' x hx)
  | pop _ _ q ih =>
    simp only [stmtList, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · intro x hx; exact List.mem_cons.mp hx
    · intro x hx; exact Or.inr (ih h' x hx)
  | peek _ _ q ih =>
    simp only [stmtList, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · intro x hx; exact List.mem_cons.mp hx
    · intro x hx; exact Or.inr (ih h' x hx)
  | load _ q ih =>
    simp only [stmtList, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · intro x hx; exact List.mem_cons.mp hx
    · intro x hx; exact Or.inr (ih h' x hx)
  | branch _ q₁ q₂ ih₁ ih₂ =>
    simp only [stmtList, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h₁ | h₂
    · intro x hx
      simp only [stmtList, List.mem_cons, List.mem_append] at hx
      exact hx
    · intro x hx; exact Or.inr (Or.inl (ih₁ h₁ x hx))
    · intro x hx; exact Or.inr (Or.inr (ih₂ h₂ x hx))
  | goto _ =>
    simp only [stmtList, List.mem_singleton] at h ⊢
    subst h; intro x hx; simpa [stmtList] using hx
  | halt =>
    simp only [stmtList, List.mem_singleton] at h ⊢
    subst h; intro x hx; simpa [stmtList] using hx

private inductive SimQ (tm : FinTM2) (allStmts : List (TM2.Stmt tm.Γ tm.Λ tm.σ))
  | initScanRight
  | initCopyLeft
  | initPushSym (b : Bool)
  | run (st : {s // s ∈ allStmts}) (s : tm.σ)
  | pushWrite (k : tm.K) (a : tm.Γ k) (next : {s // s ∈ allStmts}) (s : tm.σ)
  | emitOut

private lemma simQ_finite (tm : FinTM2) (allStmts : List (TM2.Stmt tm.Γ tm.Λ tm.σ))
    (hΓ : ∀ k, Finite (tm.Γ k)) : Finite (SimQ tm allStmts) := by
  have : Fintype tm.K := tm.kFin
  have : Fintype tm.σ := tm.σFin
  have : ∀ k, Finite (tm.Γ k) := hΓ
  have : Finite {s // s ∈ allStmts} := Set.Finite.to_subtype (List.finite_toSet allStmts)
  let emb : SimQ tm allStmts →
      Unit ⊕ Unit ⊕ Bool ⊕ ({s // s ∈ allStmts} × tm.σ) ⊕
        ((k : tm.K) × (tm.Γ k × ({s // s ∈ allStmts} × tm.σ))) ⊕ Unit
    | .initScanRight => Sum.inl ()
    | .initCopyLeft => Sum.inr (Sum.inl ())
    | .initPushSym b => Sum.inr (Sum.inr (Sum.inl b))
    | .run st s => Sum.inr (Sum.inr (Sum.inr (Sum.inl (st, s))))
    | .pushWrite k a nx s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, (a, (nx, s))⟩))))
    | .emitOut => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  have hinj : Function.Injective emb := by
    intro x y h
    cases x <;> cases y <;> simp only [emb, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rfl
    · rfl
    · rw [h]
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h2⟩
      have h3 := eq_of_heq h2
      rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
      rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
      rfl
    · rfl
  exact Finite.of_injective emb hinj

private lemma stepAux_stk_len_le (tm : FinTM2) (stmt : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (k : tm.K) :
    ((TM2.stepAux stmt v S).stk k).length ≤ (S k).length + stmtPushes2 stmt := by
  induction stmt generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes2]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
    · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes2]; exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes2]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1; exact h1
  | load _ q ih => simp only [TM2.stepAux, stmtPushes2]; exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes2]
    cases p v
    · simp only [Bool.cond_false]; have := ih₂ v S; omega
    · simp only [Bool.cond_true]; have := ih₁ v S; omega
  | goto _ => simp [TM2.stepAux, stmtPushes2]
  | halt => simp [TM2.stepAux, stmtPushes2]

private lemma poly_le_polyBound (P : Polynomial ℕ) :
    ∃ B k : ℕ, ∀ m : ℕ, P.eval m ≤ polyBound B k m := by
  refine ⟨∑ i ∈ P.support, P.coeff i, P.natDegree, fun m => ?_⟩
  rw [Polynomial.eval_eq_sum, polyBound, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hle : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  have hpow : m ^ i ≤ (m + 1) ^ P.natDegree :=
    (Nat.pow_le_pow_left (Nat.le_succ m) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos m) hle)
  exact Nat.mul_le_mul_left _ hpow

theorem FP_of_finTM2PolyFun {f : List Bool → List Bool} (hf : FinTM2PolyFun f) : FP f := by
  classical
  obtain ⟨M₂, hΓ⟩ := hf
  let tm := M₂.tm
  have : Fintype tm.K := tm.kFin
  have : Fintype tm.Λ := tm.ΛFin
  have : Fintype tm.σ := tm.σFin
  have : ∀ k, Fintype (tm.Γ k) := fun k => Fintype.ofFinite (tm.Γ k)
  let Kcard := Fintype.card tm.K
  let eK : tm.K ≃ Fin Kcard := Fintype.equivFin tm.K
  let tapeOf : tm.K → Fin (Kcard + 1) := fun k => (eK k).succ
  have htapeOf_ne0 : ∀ k, tapeOf k ≠ 0 := fun k => Fin.succ_ne_zero _
  have htapeOf_inj : Function.Injective tapeOf := fun _ _ h => eK.injective (Fin.succ_inj.mp h)
  let S : ℕ := (Finset.univ : Finset tm.K).sup (fun k => Fintype.card (tm.Γ k))
  let eΓ : ∀ k, tm.Γ k ≃ Fin (Fintype.card (tm.Γ k)) := fun k => Fintype.equivFin (tm.Γ k)
  let symCode : ∀ k, tm.Γ k → Fin (S + 3) := fun k a =>
    ⟨3 + (eΓ k a).val, by
      have h1 : (eΓ k a).val < Fintype.card (tm.Γ k) := (eΓ k a).isLt
      have h2 : Fintype.card (tm.Γ k) ≤ S :=
        Finset.le_sup (f := fun k => Fintype.card (tm.Γ k)) (Finset.mem_univ k)
      omega⟩
  let decodeSym : ∀ k, Fin (S + 3) → Option (tm.Γ k) := fun k c =>
    if h : 3 ≤ c.val ∧ c.val - 3 < Fintype.card (tm.Γ k) then
      some ((eΓ k).symm ⟨c.val - 3, h.2⟩)
    else none
  have hdec0 : ∀ k, decodeSym k 0 = none := fun k => by
    simp [decodeSym]
  have hdecCode : ∀ k a, decodeSym k (symCode k a) = some a := fun k a => by
    have hlt : (eΓ k a).val < Fintype.card (tm.Γ k) := (eΓ k a).isLt
    simp only [decodeSym, symCode]
    have hcond : 3 ≤ 3 + (eΓ k a).val ∧ (3 + (eΓ k a).val) - 3 < Fintype.card (tm.Γ k) := by omega
    rw [dif_pos hcond]
    congr 1
    have : (⟨(3 + (eΓ k a).val) - 3, hcond.2⟩ : Fin (Fintype.card (tm.Γ k))) = eΓ k a := by
      ext; simp
    rw [this, Equiv.symm_apply_apply]
  let allStmts : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
    (Finset.univ : Finset tm.Λ).toList.flatMap (fun l => stmtList (tm.m l))
  have hmem_m : ∀ l : tm.Λ, tm.m l ∈ allStmts := fun l => by
    simp only [allStmts, List.mem_flatMap]
    exact ⟨l, Finset.mem_toList.mpr (Finset.mem_univ l), self_mem_stmtList _⟩
  have hmem_sub : ∀ {s₁ s₂ : TM2.Stmt tm.Γ tm.Λ tm.σ},
      s₂ ∈ allStmts → s₁ ∈ stmtList s₂ → s₁ ∈ allStmts := by
    intro s₁ s₂ hs2 hs1
    simp only [allStmts, List.mem_flatMap] at hs2 ⊢
    obtain ⟨l, hl, hml⟩ := hs2
    exact ⟨l, hl, stmtList_sub hml s₁ hs1⟩
  have : Finite (SimQ tm allStmts) := simQ_finite tm allStmts hΓ
  have : Fintype (SimQ tm allStmts) := Fintype.ofFinite _
  have hQpos : 0 < Fintype.card (SimQ tm allStmts) :=
    Fintype.card_pos_iff.mpr ⟨SimQ.initScanRight⟩
  let Qpred := Fintype.card (SimQ tm allStmts) - 1
  have hQcard : Fintype.card (SimQ tm allStmts) = Qpred + 1 := by omega
  let eQ0 : SimQ tm allStmts ≃ Fin (Qpred + 1) :=
    (Fintype.equivFin (SimQ tm allStmts)).trans (finCongr hQcard)
  let eQ : SimQ tm allStmts ≃ Fin (Qpred + 1) :=
    eQ0.trans (Equiv.swap (eQ0 SimQ.initScanRight) 0)
  have heQ_init : eQ SimQ.initScanRight = 0 := by
    simp [eQ]
  let transQ : SimQ tm allStmts → (Fin (Kcard + 1) → Fin (S + 3)) →
      Action (SimQ tm allStmts) (Fin (S + 3)) (Fin (Kcard + 1)) := fun q syms =>
    match q with
    | .initScanRight =>
      if syms 0 = 0 then
        .step .initCopyLeft syms (fun i => if i = 0 then .left else .stay) none
      else
        .step .initScanRight syms (fun i => if i = 0 then .right else .stay) none
    | .initCopyLeft =>
      if syms 0 = 0 then
        .step (.run ⟨tm.m tm.main, hmem_m tm.main⟩ tm.initialState) syms (fun _ => .stay) none
      else
        .step (.initPushSym (decide (syms 0 = 2))) syms
          (fun i => if i = 0 then .left else if i = tapeOf tm.k₀ then .right else .stay) none
    | .initPushSym b =>
      .step .initCopyLeft
        (fun i => if i = tapeOf tm.k₀ then symCode tm.k₀ (M₂.inputAlphabet.invFun b) else syms i)
        (fun _ => .stay) none
    | .run ⟨stmt, hst⟩ s =>
      match stmt, hst with
      | .push k f q', hst' =>
        have hq' : q' ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        .step (.pushWrite k (f s) ⟨q', hq'⟩ s) syms
          (fun i => if i = tapeOf k then .right else .stay) none
      | .pop k f q', hst' =>
        have hq' : q' ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        match decodeSym k (syms (tapeOf k)) with
        | none =>
          .step (.run ⟨q', hq'⟩ (f s none)) syms (fun _ => .stay) none
        | some a =>
          .step (.run ⟨q', hq'⟩ (f s (some a)))
            (fun i => if i = tapeOf k then 0 else syms i)
            (fun i => if i = tapeOf k then .left else .stay) none
      | .peek k f q', hst' =>
        have hq' : q' ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        .step (.run ⟨q', hq'⟩ (f s (decodeSym k (syms (tapeOf k))))) syms (fun _ => .stay) none
      | .load f q', hst' =>
        have hq' : q' ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        .step (.run ⟨q', hq'⟩ (f s)) syms (fun _ => .stay) none
      | .branch p q₁ q₂, hst' =>
        have hq₁ : q₁ ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        have hq₂ : q₂ ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        .step (.run (if p s then ⟨q₁, hq₁⟩ else ⟨q₂, hq₂⟩) s) syms (fun _ => .stay) none
      | .goto f, _ =>
        .step (.run ⟨tm.m (f s), hmem_m (f s)⟩ s) syms (fun _ => .stay) none
      | .halt, _ =>
        .step .emitOut syms (fun _ => .stay) none
    | .pushWrite k a next s =>
      .step (.run next s)
        (fun i => if i = tapeOf k then symCode k a else syms i)
        (fun _ => .stay) none
    | .emitOut =>
      match decodeSym tm.k₁ (syms (tapeOf tm.k₁)) with
      | none => .halt
      | some a =>
        .step .emitOut
          (fun i => if i = tapeOf tm.k₁ then 0 else syms i)
          (fun i => if i = tapeOf tm.k₁ then .left else .stay)
          (some (M₂.outputAlphabet a))
  let M : TM := {
    states := Qpred
    symbols := S
    tapes := Kcard
    table := fun q syms _ =>
      match transQ (eQ.symm q) syms with
      | .halt => .halt
      | .step next wr mv out => .step (eQ next) wr mv out
  }
  -- Stack tape invariant
  let StackTape : ∀ k, List (tm.Γ k) → ℤ → (ℤ → Fin (S + 3)) → Prop := fun k stk hd cell =>
    hd = (stk.length : ℤ) ∧
    (∀ p : ℤ, p ≤ 0 → cell p = 0) ∧
    (∀ p : ℤ, (stk.length : ℤ) < p → cell p = 0) ∧
    (∀ (j : ℕ) (hj : j < stk.length), cell ((stk.length - j : ℕ) : ℤ) = symCode k stk[j])
  let AllStacks : (∀ k, List (tm.Γ k)) → Config M → Prop := fun stks cfg =>
    ∀ k, StackTape k (stks k) (cfg.head (tapeOf k)) (cfg.cells (tapeOf k))
  -- Helper: top symbol read from StackTape
  have hTop : ∀ k stk hd cell, StackTape k stk hd cell →
      decodeSym k (cell hd) = stk.head? := by
    intro k stk hd cell hst
    rcases hst with ⟨rfl, hle0, _, hget⟩
    cases stk with
    | nil =>
      simp only [List.length_nil, Nat.cast_zero, List.head?_nil]
      rw [hle0 0 le_rfl, hdec0]
    | cons a rest =>
      have h0 := hget 0 (by simp)
      simp only [Nat.sub_zero, List.getElem_cons_zero, List.head?_cons] at h0 ⊢
      rw [h0, hdecCode]
  -- Helper: pop updates StackTape
  have hPopTape : ∀ k a rest hd cell, StackTape k (a :: rest) hd cell →
      StackTape k rest (hd - 1) (fun p => if p = hd then 0 else cell p) := by
    intro k a rest hd cell ⟨hhd, hle0, hgt, hget⟩
    subst hhd
    dsimp only [StackTape]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro p hp
      have hne : p ≠ ((a :: rest).length : ℤ) := by simp; omega
      rw [if_neg hne]; exact hle0 p hp
    · intro p hp
      by_cases heq : p = ((a :: rest).length : ℤ)
      · rw [if_pos heq]
      · rw [if_neg heq]; apply hgt; simp at heq ⊢; omega
    · intro j hj
      have hne : ((rest.length - j : ℕ) : ℤ) ≠ ((a :: rest).length : ℤ) := by simp; omega
      rw [if_neg hne]
      have h1 := hget (j + 1) (by simp; omega)
      have hsub : (a :: rest).length - (j + 1) = rest.length - j := by simp
      rw [hsub] at h1
      simpa using h1
  -- Helper: push updates StackTape
  have hPushTape : ∀ k a stk hd cell, StackTape k stk hd cell →
      StackTape k (a :: stk) (hd + 1) (fun p => if p = hd + 1 then symCode k a else cell p) := by
    intro k a stk hd cell ⟨hhd, hle0, hgt, hget⟩
    subst hhd
    dsimp only [StackTape]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro p hp
      have hne : p ≠ (stk.length : ℤ) + 1 := by omega
      rw [if_neg hne]; exact hle0 p hp
    · intro p hp
      have hne : p ≠ (stk.length : ℤ) + 1 := by simp at hp; omega
      rw [if_neg hne]; exact hgt p (by simp at hp; omega)
    · intro j hj
      cases j with
      | zero =>
        have heq : (((a :: stk).length - 0 : ℕ) : ℤ) = (stk.length : ℤ) + 1 := by simp
        rw [heq, if_pos rfl]; rfl
      | succ j' =>
        have hsub : (a :: stk).length - (j' + 1) = stk.length - j' := by simp
        have hne : ((stk.length - j' : ℕ) : ℤ) ≠ (stk.length : ℤ) + 1 := by omega
        rw [hsub, if_neg hne]
        exact hget j' (by simp at hj; omega)
  -- Helper: single step of M from state qQ
  have hStepM : ∀ (t : ℕ) (qQ : SimQ tm allStmts) (cfg : Config M),
      cfg.q = eQ qQ →
      match transQ qQ (fun i => cfg.cells i (cfg.head i)) with
      | .halt => sim M (t + 1) (fun _ => false) cfg = some cfg.revOutput.reverse
      | .step next wr mv out =>
        sim M (t + 1) (fun _ => false) cfg = sim M t (fun _ => false) {
          q := eQ next
          head := fun i => match mv i with
            | .left => cfg.head i - 1
            | .stay => cfg.head i
            | .right => cfg.head i + 1
          cells := fun i j => if j = cfg.head i then wr i else cfg.cells i j
          revOutput := out.toList ++ cfg.revOutput } := by
    intro t qQ cfg hq
    have htab : M.table cfg.q (fun i => cfg.cells i (cfg.head i)) false =
        match transQ qQ (fun i => cfg.cells i (cfg.head i)) with
        | .halt => .halt
        | .step next wr mv out => .step (eQ next) wr mv out := by
      simp only [M, hq, Equiv.symm_apply_apply]
    cases htr : transQ qQ (fun i => cfg.cells i (cfg.head i)) with
    | halt => simp only [sim, htab, htr]
    | step next wr mv out => simp only [sim, htab, htr]
  -- Phase 1: Emit output from StackTape k₁
  have hEmit : ∀ (stk1 : List (tm.Γ tm.k₁)) (cfg : Config M) (t : ℕ),
      cfg.q = eQ .emitOut →
      StackTape tm.k₁ stk1 (cfg.head (tapeOf tm.k₁)) (cfg.cells (tapeOf tm.k₁)) →
      stk1.length + 1 ≤ t →
      sim M t (fun _ => false) cfg =
        some (cfg.revOutput.reverse ++ stk1.map M₂.outputAlphabet) := by
    intro stk1
    induction stk1 with
    | nil =>
      intro cfg t hq hst ht
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
      have htop := hTop tm.k₁ [] _ _ hst
      have hstep := hStepM t' .emitOut cfg hq
      simp only [transQ, htop] at hstep
      simpa using hstep
    | cons a rest ih =>
      intro cfg t hq hst ht
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by simp at ht; omega)
      have htop := hTop tm.k₁ (a :: rest) _ _ hst
      have hstep := hStepM t' .emitOut cfg hq
      simp only [transQ, htop] at hstep
      let cfg' : Config M := {
        q := eQ .emitOut
        head := fun i => match (if i = tapeOf tm.k₁ then Move.left else Move.stay) with
          | .left => cfg.head i - 1 | .stay => cfg.head i | .right => cfg.head i + 1
        cells := fun i j => if j = cfg.head i then
          (if i = tapeOf tm.k₁ then 0 else cfg.cells i (cfg.head i)) else cfg.cells i j
        revOutput := (some (M₂.outputAlphabet a)).toList ++ cfg.revOutput }
      rw [hstep]
      have hst' : StackTape tm.k₁ rest (cfg'.head (tapeOf tm.k₁)) (cfg'.cells (tapeOf tm.k₁)) := by
        simpa [cfg'] using hPopTape tm.k₁ a rest _ _ hst
      have hrec := ih cfg' t' rfl hst' (by simp at ht; omega)
      simpa [cfg', List.reverse_cons, List.append_assoc] using hrec
  -- Helper: identity cell update lemma
  have hCellId : ∀ (cfg : Config M) (i : Fin (Kcard + 1)),
      (fun j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j) = cfg.cells i := by
    intro cfg i; funext j; by_cases h : j = cfg.head i <;> simp [h]
  -- Phase 2: Execute a single `TM2.Stmt` (matching `TM2.stepAux`)
  have hExecStmt : ∀ (stmt : TM2.Stmt tm.Γ tm.Λ tm.σ) (hst : stmt ∈ allStmts)
      (s : tm.σ) (stks : ∀ k, List (tm.Γ k)) (cfg : Config M),
      cfg.q = eQ (.run ⟨stmt, hst⟩ s) →
      AllStacks stks cfg →
      cfg.revOutput = [] →
      ∃ d ≤ stmtCost stmt, ∃ cfg' : Config M,
        (∀ t, d ≤ t → sim M t (fun _ => false) cfg = sim M (t - d) (fun _ => false) cfg') ∧
        AllStacks (TM2.stepAux stmt s stks).stk cfg' ∧
        cfg'.revOutput = [] ∧
        match (TM2.stepAux stmt s stks).l with
        | none => cfg'.q = eQ .emitOut
        | some l' => cfg'.q = eQ (.run ⟨tm.m l', hmem_m l'⟩ (TM2.stepAux stmt s stks).var) := by
    intro stmt
    induction stmt with
    | halt =>
      intro hst s stks cfg hq hS hout
      let cfg' : Config M := {
        q := eQ .emitOut
        head := cfg.head
        cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
        revOutput := cfg.revOutput }
      refine ⟨1, by simp [stmtCost], cfg', fun t ht => ?_, ?_, hout, rfl⟩
      · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
        have hstep := hStepM t' (.run ⟨.halt, hst⟩ s) cfg hq
        simp only [transQ, Option.toList_none, List.nil_append] at hstep
        simpa [cfg'] using hstep
      · intro k; simpa [TM2.stepAux, cfg', hCellId] using hS k
    | goto f =>
      intro hst s stks cfg hq hS hout
      let cfg' : Config M := {
        q := eQ (.run ⟨tm.m (f s), hmem_m (f s)⟩ s)
        head := cfg.head
        cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
        revOutput := cfg.revOutput }
      refine ⟨1, by simp [stmtCost], cfg', fun t ht => ?_, ?_, hout, rfl⟩
      · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
        have hstep := hStepM t' (.run ⟨.goto f, hst⟩ s) cfg hq
        simp only [transQ, Option.toList_none, List.nil_append] at hstep
        simpa [cfg'] using hstep
      · intro k; simpa [TM2.stepAux, cfg', hCellId] using hS k
    | load f q' ih =>
      intro hst s stks cfg hq hS hout
      have hq' : q' ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      let cfg1 : Config M := {
        q := eQ (.run ⟨q', hq'⟩ (f s))
        head := cfg.head
        cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
        revOutput := cfg.revOutput }
      have hS1 : AllStacks stks cfg1 := fun k => by simpa [cfg1, hCellId] using hS k
      obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ := ih hq' (f s) stks cfg1 rfl hS1 hout
      refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_, hS', hout', hq''⟩
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
      have hstep := hStepM t' (.run ⟨.load f q', hst⟩ s) cfg hq
      simp only [transQ, Option.toList_none, List.nil_append] at hstep
      rw [hstep, hsim' t' (by omega)]
      congr 1; omega
    | branch p q₁ q₂ ih₁ ih₂ =>
      intro hst s stks cfg hq hS hout
      have hq₁ : q₁ ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      have hq₂ : q₂ ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      cases hp : p s with
      | true =>
        let cfg1 : Config M := {
          q := eQ (.run ⟨q₁, hq₁⟩ s)
          head := cfg.head
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        have hS1 : AllStacks stks cfg1 := fun k => by simpa [cfg1, hCellId] using hS k
        obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ := ih₁ hq₁ s stks cfg1 rfl hS1 hout
        refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_,
          by simpa [TM2.stepAux, hp] using hS', hout', by simpa [TM2.stepAux, hp] using hq''⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        have hstep := hStepM t' (.run ⟨.branch p q₁ q₂, hst⟩ s) cfg hq
        simp only [transQ, hp, ↓reduceIte, Option.toList_none, List.nil_append] at hstep
        rw [hstep, hsim' t' (by omega)]
        congr 1; omega
      | false =>
        let cfg1 : Config M := {
          q := eQ (.run ⟨q₂, hq₂⟩ s)
          head := cfg.head
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        have hS1 : AllStacks stks cfg1 := fun k => by simpa [cfg1, hCellId] using hS k
        obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ := ih₂ hq₂ s stks cfg1 rfl hS1 hout
        refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_,
          by simpa [TM2.stepAux, hp] using hS', hout', by simpa [TM2.stepAux, hp] using hq''⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        have hstep := hStepM t' (.run ⟨.branch p q₁ q₂, hst⟩ s) cfg hq
        simp only [transQ, hp, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append] at hstep
        rw [hstep, hsim' t' (by omega)]
        congr 1; omega
    | peek k f q' ih =>
      intro hst s stks cfg hq hS hout
      have hq' : q' ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      have htop := hTop k (stks k) _ _ (hS k)
      let cfg1 : Config M := {
        q := eQ (.run ⟨q', hq'⟩ (f s (stks k).head?))
        head := cfg.head
        cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
        revOutput := cfg.revOutput }
      have hS1 : AllStacks stks cfg1 := fun k' => by simpa [cfg1, hCellId] using hS k'
      obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ := ih hq' (f s (stks k).head?) stks cfg1 rfl hS1 hout
      refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_, hS', hout', hq''⟩
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
      have hstep := hStepM t' (.run ⟨.peek k f q', hst⟩ s) cfg hq
      simp only [transQ, htop, Option.toList_none, List.nil_append] at hstep
      rw [hstep, hsim' t' (by omega)]
      congr 1; omega
    | pop k f q' ih =>
      intro hst s stks cfg hq hS hout
      have hq' : q' ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      have htop := hTop k (stks k) _ _ (hS k)
      cases hstk : stks k with
      | nil =>
        have htop' : decodeSym k (cfg.cells (tapeOf k) (cfg.head (tapeOf k))) = none := by
          rw [htop, hstk]; rfl
        let cfg1 : Config M := {
          q := eQ (.run ⟨q', hq'⟩ (f s none))
          head := cfg.head
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        have hstksEq : Function.update stks k (stks k).tail = stks := by
          funext k'; by_cases hk : k' = k
          · subst hk; simp [hstk]
          · simp [hk]
        have hS1 : AllStacks (Function.update stks k (stks k).tail) cfg1 := by
          rw [hstksEq]; intro k'; simpa [cfg1, hCellId] using hS k'
        obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ :=
          ih hq' (f s none) (Function.update stks k (stks k).tail) cfg1 rfl hS1 hout
        refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_,
          by simpa [TM2.stepAux, hstk] using hS', hout', by simpa [TM2.stepAux, hstk] using hq''⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        have hstep := hStepM t' (.run ⟨.pop k f q', hst⟩ s) cfg hq
        simp only [transQ, htop', Option.toList_none, List.nil_append] at hstep
        rw [hstep, hsim' t' (by omega)]
        congr 1; omega
      | cons a rest =>
        have htop' : decodeSym k (cfg.cells (tapeOf k) (cfg.head (tapeOf k))) = some a := by
          rw [htop, hstk]; rfl
        let cfg1 : Config M := {
          q := eQ (.run ⟨q', hq'⟩ (f s (some a)))
          head := fun i => match (if i = tapeOf k then Move.left else Move.stay) with
            | .left => cfg.head i - 1
            | .stay => cfg.head i
            | .right => cfg.head i + 1
          cells := fun i j => if j = cfg.head i then
            (if i = tapeOf k then 0 else cfg.cells i (cfg.head i)) else cfg.cells i j
          revOutput := cfg.revOutput }
        have hS1 : AllStacks (Function.update stks k (stks k).tail) cfg1 := by
          intro k'
          by_cases hk : k' = k
          · subst k'
            simp only [Function.update_self, hstk, List.tail_cons, cfg1, ↓reduceIte]
            exact hPopTape k a rest _ _ (hstk ▸ hS k)
          · have hne : tapeOf k' ≠ tapeOf k := fun h => hk (htapeOf_inj h)
            simp only [Function.update_of_ne hk, cfg1, if_neg hne]
            simpa [hCellId] using hS k'
        obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ :=
          ih hq' (f s (some a)) (Function.update stks k (stks k).tail) cfg1 rfl hS1 hout
        refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_,
          by simpa [TM2.stepAux, hstk] using hS', hout', by simpa [TM2.stepAux, hstk] using hq''⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        have hstep := hStepM t' (.run ⟨.pop k f q', hst⟩ s) cfg hq
        simp only [transQ, htop', Option.toList_none, List.nil_append] at hstep
        rw [hstep, hsim' t' (by omega)]
        congr 1; omega
    | push k f q' ih =>
      intro hst s stks cfg hq hS hout
      have hq' : q' ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      let cfg1 : Config M := {
        q := eQ (.pushWrite k (f s) ⟨q', hq'⟩ s)
        head := fun i => match (if i = tapeOf k then Move.right else Move.stay) with
          | .left => cfg.head i - 1
          | .stay => cfg.head i
          | .right => cfg.head i + 1
        cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
        revOutput := cfg.revOutput }
      let cfg2 : Config M := {
        q := eQ (.run ⟨q', hq'⟩ s)
        head := cfg1.head
        cells := fun i j => if j = cfg1.head i then
          (if i = tapeOf k then symCode k (f s) else cfg1.cells i (cfg1.head i)) else cfg1.cells i j
        revOutput := cfg.revOutput }
      have hS2 : AllStacks (Function.update stks k (f s :: stks k)) cfg2 := by
        intro k'
        by_cases hk : k' = k
        · subst k'
          have hcelleq : cfg1.cells (tapeOf k) = cfg.cells (tapeOf k) := hCellId cfg (tapeOf k)
          have hhdeq : cfg1.head (tapeOf k) = cfg.head (tapeOf k) + 1 := by simp [cfg1]
          simp only [Function.update_self, cfg2, ↓reduceIte, hcelleq, hhdeq]
          exact hPushTape k (f s) (stks k) _ _ (hS k)
        · have hne : tapeOf k' ≠ tapeOf k := fun h => hk (htapeOf_inj h)
          have hcelleq : cfg1.cells (tapeOf k') = cfg.cells (tapeOf k') := hCellId cfg (tapeOf k')
          have hhdeq : cfg1.head (tapeOf k') = cfg.head (tapeOf k') := by simp [cfg1, if_neg hne]
          simp only [Function.update_of_ne hk, cfg2, if_neg hne, hcelleq, hhdeq]
          simpa [hCellId] using hS k'
      obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ :=
        ih hq' s (Function.update stks k (f s :: stks k)) cfg2 rfl hS2 hout
      refine ⟨2 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_, hS', hout', hq''⟩
      obtain ⟨t1, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
      obtain ⟨t2, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t1 by omega)
      have hstep1 := hStepM (t2 + 1) (.run ⟨.push k f q', hst⟩ s) cfg hq
      simp only [transQ, Option.toList_none, List.nil_append] at hstep1
      have hstep2 := hStepM t2 (.pushWrite k (f s) ⟨q', hq'⟩ s) cfg1 rfl
      simp only [transQ, Option.toList_none, List.nil_append] at hstep2
      rw [hstep1, hstep2, hsim' t2 (by omega)]
      congr 1; omega
  -- Phase 3: Execute `nSteps` of `tm.step`
  let maxCost : ℕ := (Finset.univ : Finset tm.Λ).sup (fun l => stmtCost (tm.m l))
  let maxPush : ℕ := (Finset.univ : Finset tm.Λ).sup (fun l => stmtPushes2 (tm.m l))
  have hRunSteps : ∀ (nSteps : ℕ) (c c' : tm.Cfg) (cfg : Config M),
      (flip bind tm.step)^[nSteps] (some c) = some c' →
      AllStacks c.stk cfg →
      cfg.revOutput = [] →
      (match c.l with
        | none => cfg.q = eQ .emitOut
        | some l => cfg.q = eQ (.run ⟨tm.m l, hmem_m l⟩ c.var)) →
      ∃ d ≤ nSteps * maxCost, ∃ cfg' : Config M,
        (∀ t, d ≤ t → sim M t (fun _ => false) cfg = sim M (t - d) (fun _ => false) cfg') ∧
        AllStacks c'.stk cfg' ∧
        cfg'.revOutput = [] ∧
        (match c'.l with
          | none => cfg'.q = eQ .emitOut
          | some l => cfg'.q = eQ (.run ⟨tm.m l, hmem_m l⟩ c'.var)) ∧
        (c'.stk tm.k₁).length ≤ (c.stk tm.k₁).length + nSteps * maxPush := by
    intro nSteps
    induction nSteps with
    | zero =>
      intro c c' cfg hev hS hout hq
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hev
      subst hev
      exact ⟨0, by simp, cfg, fun t _ => by simp, hS, hout, hq, by simp⟩
    | succ ns ih =>
      intro c c' cfg hev hS hout hq
      rw [Function.iterate_succ_apply] at hev
      rcases c with ⟨l_opt, v, stks⟩
      cases l_opt with
      | none =>
        have hnone : (flip bind tm.step) (some ⟨none, v, stks⟩) = none := rfl
        rw [hnone] at hev
        have hnone2 : ∀ m, (flip bind tm.step)^[m] none = none := by
          intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
        rw [hnone2] at hev; cases hev
      | some l =>
        have hsome : (flip bind tm.step) (some ⟨some l, v, stks⟩) = some (TM2.stepAux (tm.m l) v stks) := rfl
        rw [hsome] at hev
        dsimp only at hq
        obtain ⟨d1, hd1, cfg1, hsim1, hS1, hout1, hq1⟩ := hExecStmt (tm.m l) (hmem_m l) v stks cfg hq hS hout
        obtain ⟨d2, hd2, cfg', hsim2, hS', hout', hq', hlen'⟩ := ih (TM2.stepAux (tm.m l) v stks) c' cfg1 hev hS1 hout1 hq1
        have hcost : stmtCost (tm.m l) ≤ maxCost :=
          Finset.le_sup (f := fun l => stmtCost (tm.m l)) (Finset.mem_univ l)
        have hpush : stmtPushes2 (tm.m l) ≤ maxPush :=
          Finset.le_sup (f := fun l => stmtPushes2 (tm.m l)) (Finset.mem_univ l)
        have hlen1 := stepAux_stk_len_le tm (tm.m l) v stks tm.k₁
        refine ⟨d1 + d2, by rw [Nat.succ_mul]; omega, cfg', fun t ht => ?_, hS', hout', hq', ?_⟩
        · rw [hsim1 t (by omega), hsim2 (t - d1) (by omega)]
          congr 1; omega
        · dsimp only; rw [Nat.succ_mul]; omega
  -- Phase 0: Initialization from `initial M w` to `initList tm (w.map M₂.inputAlphabet.invFun)`
  have hInitPhase : ∀ (w : List Bool),
      ∃ d ≤ 3 * w.length + 2, ∃ cfg : Config M,
        (∀ t, d ≤ t → sim M t (fun _ => false) (initial M w) = sim M (t - d) (fun _ => false) cfg) ∧
        AllStacks (initList tm (w.map M₂.inputAlphabet.invFun)).stk cfg ∧
        cfg.revOutput = [] ∧
        cfg.q = eQ (.run ⟨tm.m tm.main, hmem_m tm.main⟩ tm.initialState) := by
    intro w
    let initT0 : ℤ → Fin (S + 3) := (initial M w).cells 0
    have hT0_eq : ∀ p : ℤ, initT0 p = if 0 ≤ p then
        match w[p.toNat]? with | none => 0 | some false => 1 | some true => 2 else 0 := by
      intro p
      by_cases hp : 0 ≤ p
      · simp only [initT0, initial, ge_iff_le, hp, and_self, ↓reduceIte]
        cases w[p.toNat]? <;> rfl
      · simp [initT0, initial, hp]
    -- Phase 0a: scan right from pos `j` to `w.length`
    have hScan : ∀ (rem : ℕ) (cfg : Config M),
        rem ≤ w.length →
        cfg.q = eQ .initScanRight →
        cfg.head 0 = (w.length - rem : ℕ) →
        cfg.cells 0 = initT0 →
        AllStacks (fun _ => []) cfg →
        cfg.revOutput = [] →
        ∃ cfg' : Config M,
          (∀ t, rem + 1 ≤ t → sim M t (fun _ => false) cfg = sim M (t - (rem + 1)) (fun _ => false) cfg') ∧
          cfg'.q = eQ .initCopyLeft ∧
          cfg'.head 0 = (w.length : ℤ) - 1 ∧
          cfg'.cells 0 = initT0 ∧
          AllStacks (fun _ => []) cfg' ∧
          cfg'.revOutput = [] := by
      intro rem
      induction rem with
      | zero =>
        intro cfg _ hq hhd h0 hS hout
        have hzero : cfg.cells 0 (cfg.head 0) = 0 := by
          rw [h0, hhd, hT0_eq]
          simp
        let cfg' : Config M := {
          q := eQ .initCopyLeft
          head := fun i => match (if i = 0 then Move.left else Move.stay) with
            | .left => cfg.head i - 1 | .stay => cfg.head i | .right => cfg.head i + 1
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        refine ⟨cfg', fun t ht => ?_, rfl, by simp [cfg', hhd], by rw [show cfg'.cells 0 = cfg.cells 0 from hCellId cfg 0, h0],
          fun k => by simp only [cfg', if_neg (htapeOf_ne0 k), hCellId]; exact hS k, hout⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
        have hstep := hStepM t' .initScanRight cfg hq
        simp only [transQ, hzero, ↓reduceIte, Option.toList_none, List.nil_append] at hstep
        simpa [cfg'] using hstep
      | succ rem ih =>
        intro cfg hle hq hhd h0 hS hout
        have hlt : w.length - (rem + 1) < w.length := by omega
        have hne0 : cfg.cells 0 (cfg.head 0) ≠ 0 := by
          rw [h0, hhd, hT0_eq]
          simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, List.getElem?_eq_getElem hlt]
          cases w[w.length - (rem + 1)]
          · simp
          · simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < S + 3 by omega)]
        let cfg1 : Config M := {
          q := eQ .initScanRight
          head := fun i => match (if i = 0 then Move.right else Move.stay) with
            | .left => cfg.head i - 1 | .stay => cfg.head i | .right => cfg.head i + 1
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        have hhd1 : cfg1.head 0 = (w.length - rem : ℕ) := by
          simp only [cfg1, ↓reduceIte, hhd]; omega
        obtain ⟨cfg', hsim', hq', hhd', h0', hS', hout'⟩ :=
          ih cfg1 (by omega) rfl hhd1 (by rw [show cfg1.cells 0 = cfg.cells 0 from hCellId cfg 0, h0])
            (fun k => by simp only [cfg1, if_neg (htapeOf_ne0 k), hCellId]; exact hS k) hout
        refine ⟨cfg', fun t ht => ?_, hq', hhd', h0', hS', hout'⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        have hstep := hStepM t' .initScanRight cfg hq
        simp only [transQ, hne0, ↓reduceIte, Option.toList_none, List.nil_append] at hstep
        rw [hstep, hsim' t' (by omega)]
        congr 1; omega
    -- Phase 0b: copy left from `(m : ℤ) - 1` down to `-1`, building stack `w.drop m` on `tapeOf tm.k₀`
    have hCopy : ∀ (m : ℕ) (cfg : Config M),
        m ≤ w.length →
        cfg.q = eQ .initCopyLeft →
        cfg.head 0 = (m : ℤ) - 1 →
        cfg.cells 0 = initT0 →
        AllStacks (Function.update (fun _ => []) tm.k₀ ((w.drop m).map M₂.inputAlphabet.invFun)) cfg →
        cfg.revOutput = [] →
        ∃ cfg' : Config M,
          (∀ t, 2 * m + 1 ≤ t → sim M t (fun _ => false) cfg = sim M (t - (2 * m + 1)) (fun _ => false) cfg') ∧
          cfg'.q = eQ (.run ⟨tm.m tm.main, hmem_m tm.main⟩ tm.initialState) ∧
          AllStacks (Function.update (fun _ => []) tm.k₀ (w.map M₂.inputAlphabet.invFun)) cfg' ∧
          cfg'.revOutput = [] := by
      intro m
      induction m with
      | zero =>
        intro cfg _ hq hhd h0 hS hout
        have hzero : cfg.cells 0 (cfg.head 0) = 0 := by
          rw [h0, hhd, hT0_eq]; simp
        let cfg' : Config M := {
          q := eQ (.run ⟨tm.m tm.main, hmem_m tm.main⟩ tm.initialState)
          head := cfg.head
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        refine ⟨cfg', fun t ht => ?_, rfl, ?_, hout⟩
        · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
          have hstep := hStepM t' .initCopyLeft cfg hq
          simp only [transQ, hzero, ↓reduceIte, Option.toList_none, List.nil_append] at hstep
          simpa [cfg'] using hstep
        · intro k
          simpa [cfg', hCellId] using hS k
      | succ m ih =>
        intro cfg hle hq hhd h0 hS hout
        have hm : m < w.length := by omega
        have hcell : cfg.cells 0 (cfg.head 0) = if w[m] then 2 else 1 := by
          rw [h0, hhd, hT0_eq]
          have hge : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1 := by omega
          have hto : (((m + 1 : ℕ) : ℤ) - 1).toNat = m := by omega
          rw [if_pos hge, hto, List.getElem?_eq_getElem hm]
          cases w[m] <;> rfl
        have hne0 : cfg.cells 0 (cfg.head 0) ≠ 0 := by
          rw [hcell]; cases w[m]
          · simp
          · simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega)]
        have hbit : decide (cfg.cells 0 (cfg.head 0) = 2) = w[m] := by
          rw [hcell]; cases w[m]
          · simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega)]
          · simp
        let cfg1 : Config M := {
          q := eQ (.initPushSym w[m])
          head := fun i => match (if i = 0 then Move.left else if i = tapeOf tm.k₀ then Move.right else Move.stay) with
            | .left => cfg.head i - 1 | .stay => cfg.head i | .right => cfg.head i + 1
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        let cfg2 : Config M := {
          q := eQ .initCopyLeft
          head := cfg1.head
          cells := fun i j => if j = cfg1.head i then
            (if i = tapeOf tm.k₀ then symCode tm.k₀ (M₂.inputAlphabet.invFun w[m])
              else cfg1.cells i (cfg1.head i)) else cfg1.cells i j
          revOutput := cfg.revOutput }
        have hhd2 : cfg2.head 0 = (m : ℤ) - 1 := by
          simp only [cfg2, cfg1, ↓reduceIte, hhd]; omega
        have h02 : cfg2.cells 0 = initT0 := by
          have hne : (0 : Fin (Kcard + 1)) ≠ tapeOf tm.k₀ := (htapeOf_ne0 tm.k₀).symm
          have h1 : cfg1.cells 0 = initT0 := by rw [show cfg1.cells 0 = cfg.cells 0 from hCellId cfg 0, h0]
          change (fun j => if j = cfg1.head 0 then (if (0 : Fin (Kcard + 1)) = tapeOf tm.k₀ then _ else cfg1.cells 0 (cfg1.head 0)) else cfg1.cells 0 j) = initT0
          simp only [if_neg hne, h1]
          funext j; by_cases h : j = cfg1.head 0 <;> simp [h]
        have hdrop : w.drop m = w[m] :: w.drop (m + 1) := List.drop_eq_getElem_cons hm
        have hS2 : AllStacks (Function.update (fun _ => []) tm.k₀ ((w.drop m).map M₂.inputAlphabet.invFun)) cfg2 := by
          intro k
          by_cases hk : k = tm.k₀
          · subst hk
            have hcelleq : cfg1.cells (tapeOf tm.k₀) = cfg.cells (tapeOf tm.k₀) := hCellId cfg (tapeOf tm.k₀)
            have hhdeq : cfg1.head (tapeOf tm.k₀) = cfg.head (tapeOf tm.k₀) + 1 := by
              simp [cfg1, if_neg (htapeOf_ne0 tm.k₀)]
            simp only [Function.update_self, hdrop, List.map_cons, cfg2, ↓reduceIte, hcelleq, hhdeq]
            exact hPushTape tm.k₀ (M₂.inputAlphabet.invFun w[m]) _ _ _ (by simpa using hS tm.k₀)
          · have hne : tapeOf k ≠ tapeOf tm.k₀ := fun h => hk (htapeOf_inj h)
            have hcelleq : cfg1.cells (tapeOf k) = cfg.cells (tapeOf k) := hCellId cfg (tapeOf k)
            have hhdeq : cfg1.head (tapeOf k) = cfg.head (tapeOf k) := by
              simp [cfg1, if_neg (htapeOf_ne0 k), if_neg hne]
            simp only [Function.update_of_ne hk, cfg2, if_neg hne, hcelleq, hhdeq]
            simpa [hCellId, Function.update_of_ne hk] using hS k
        obtain ⟨cfg', hsim', hq', hS', hout'⟩ := ih cfg2 (by omega) rfl hhd2 h02 hS2 hout
        refine ⟨cfg', fun t ht => ?_, hq', hS', hout'⟩
        obtain ⟨t1, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        obtain ⟨t2, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t1 by omega)
        have hstep1 := hStepM (t2 + 1) .initCopyLeft cfg hq
        simp only [transQ, hne0, ↓reduceIte, hbit, Option.toList_none, List.nil_append] at hstep1
        have hstep2 := hStepM t2 (.initPushSym w[m]) cfg1 rfl
        simp only [transQ, Option.toList_none, List.nil_append] at hstep2
        rw [hstep1, hstep2, hsim' t2 (by omega)]
        congr 1; omega
    have hInitStacks : AllStacks (fun _ => []) (initial M w) := by
      intro k
      refine ⟨rfl, fun p _ => by simp [initial, htapeOf_ne0 k],
        fun p _ => by simp [initial, htapeOf_ne0 k], fun j hj => by simp at hj⟩
    obtain ⟨cfg1, hsim1, hq1, hhd1, h01, hS1, hout1⟩ :=
      hScan w.length (initial M w) le_rfl heQ_init.symm (by simp [initial]) rfl hInitStacks rfl
    have hS1' : AllStacks (Function.update (fun _ => []) tm.k₀ ((w.drop w.length).map M₂.inputAlphabet.invFun)) cfg1 := by
      intro k; by_cases hk : k = tm.k₀
      · subst hk; simp [Function.update_self]; exact hS1 tm.k₀
      · simp [Function.update_of_ne hk]; exact hS1 k
    obtain ⟨cfg2, hsim2, hq2, hS2, hout2⟩ := hCopy w.length cfg1 le_rfl hq1 hhd1 h01 hS1' hout1
    have hInitEq : (initList tm (w.map M₂.inputAlphabet.invFun)).stk =
        Function.update (fun _ => []) tm.k₀ (w.map M₂.inputAlphabet.invFun) := by
      funext k
      by_cases hk : k = tm.k₀
      · subst hk; simp [initList]
      · simp [initList, hk]
    refine ⟨(w.length + 1) + (2 * w.length + 1), by omega, cfg2, fun t ht => ?_,
      by rw [hInitEq]; exact hS2, hout2, hq2⟩
    rw [hsim1 t (by omega), hsim2 (t - (w.length + 1)) (by omega)]
    congr 1; omega
  -- Combine all phases and bound total time by `polyBound B k w.length`
  let Ptime : Polynomial ℕ :=
    Polynomial.C (maxCost + maxPush) * M₂.time + Polynomial.C 4 * Polynomial.X + Polynomial.C 10
  obtain ⟨B, k, hBk⟩ := poly_le_polyBound Ptime
  refine ⟨M, B, k, fun w => ?_⟩
  obtain ⟨⟨nSteps, hev⟩, hnle⟩ := M₂.outputsFun w
  change (flip bind tm.step)^[nSteps] (some (initList tm (w.map M₂.inputAlphabet.invFun))) =
    some (haltList tm ((f w).map M₂.outputAlphabet.invFun)) at hev
  obtain ⟨d0, hd0, cfg0, hsim0, hS0, hout0, hq0⟩ := hInitPhase w
  obtain ⟨d1, hd1, cfg1, hsim1, hS1, hout1, hq1, hlen1⟩ :=
    hRunSteps nSteps _ _ cfg0 hev hS0 hout0 hq0
  have hInitK1Len : ((initList tm (w.map M₂.inputAlphabet.invFun)).stk tm.k₁).length ≤ w.length := by
    by_cases hk : tm.k₁ = tm.k₀
    · rw [hk]; simp [initList]
    · simp [initList, hk]
  have hOutLen : ((f w).map M₂.outputAlphabet.invFun).length ≤ w.length + nSteps * maxPush := by
    have h1 : (haltList tm ((f w).map M₂.outputAlphabet.invFun)).stk tm.k₁ =
        (f w).map M₂.outputAlphabet.invFun := by simp [haltList]
    rw [← h1]
    exact hlen1.trans (Nat.add_le_add_right hInitK1Len _)
  have hTotal : d0 + d1 + (((f w).map M₂.outputAlphabet.invFun).length + 1) ≤
      polyBound B k w.length := by
    have h1 : d0 + d1 + (((f w).map M₂.outputAlphabet.invFun).length + 1) ≤
        (maxCost + maxPush) * M₂.time.eval w.length + 4 * w.length + 10 := by
      have hmul : nSteps * maxCost + nSteps * maxPush ≤ (maxCost + maxPush) * M₂.time.eval w.length := by
        calc nSteps * maxCost + nSteps * maxPush
            = (maxCost + maxPush) * nSteps := by ring
          _ ≤ (maxCost + maxPush) * M₂.time.eval w.length := Nat.mul_le_mul_left _ hnle
      omega
    have h2 : (maxCost + maxPush) * M₂.time.eval w.length + 4 * w.length + 10 =
        Ptime.eval w.length := by
      simp [Ptime]
    exact (h1.trans_eq h2).trans (hBk w.length)
  unfold det
  rw [hsim0 _ (by omega), hsim1 _ (by omega)]
  have hq1' : cfg1.q = eQ .emitOut := by simpa [haltList] using hq1
  have hSk1 : StackTape tm.k₁ ((f w).map M₂.outputAlphabet.invFun)
      (cfg1.head (tapeOf tm.k₁)) (cfg1.cells (tapeOf tm.k₁)) := by
    simpa [haltList] using hS1 tm.k₁
  rw [hEmit _ cfg1 _ hq1' hSk1 (by omega), hout1]
  simp [List.map_map, Function.comp_def]

theorem FP_of_isPolyTime {f : List Bool → List Bool} (hf : IsPolyTime f) : FP f :=
  FP_of_finTM2PolyFun (finTM2PolyFun_of_isPolyTime hf)

/-! ### 2D. Exact Isomorphism between `Program`/`polynomialTime` and `TM`/`FP` -/

def moveOfFin3 (d : Fin 3) : Move :=
  match d.val with
  | 0 => .left
  | 1 => .stay
  | _ => .right

def fin3OfMove : Move → Fin 3
  | .left => 0
  | .stay => 1
  | .right => 2

def toTM (p : Program) : TM where
  states := p.states
  symbols := p.extraSymbols
  tapes := p.extraTapes
  table := fun q syms _ =>
    match p.instruction q syms with
    | none => .halt
    | some (q1, act, bit) =>
      .step q1 (fun i => (act i).1) (fun i => moveOfFin3 (act i).2) bit

def ofTM (M : TM) : Program where
  states := M.states
  extraTapes := M.tapes
  extraSymbols := M.symbols
  instruction := fun q syms =>
    match M.table q syms false with
    | .halt => none
    | .step next wr mv out =>
      some (next, fun i => (wr i, fin3OfMove (mv i)), out)

lemma moveOfFin3_pos (z : ℤ) (d : Fin 3) :
    (match moveOfFin3 d with
      | .left => z - 1
      | .stay => z
      | .right => z + 1) = z + (d.val : ℤ) - 1 := by
  match d with
  | ⟨0, _⟩ => change z - 1 = z + 0 - 1; omega
  | ⟨1, _⟩ => change z = z + 1 - 1; omega
  | ⟨2, _⟩ => change z + 1 = z + 2 - 1; omega

lemma fin3OfMove_pos (z : ℤ) (m : Move) :
    z + ((fin3OfMove m).val : ℤ) - 1 =
      (match m with
        | .left => z - 1
        | .stay => z
        | .right => z + 1) := by
  cases m
  all_goals (dsimp only [fin3OfMove]; omega)

lemma rev_opt_toList_append (bit : Option Bool) (rev : List Bool) :
    (bit.toList ++ rev).reverse = rev.reverse ++ bit.toList := by
  cases bit <;> simp

lemma execute_eq_sim_toTM (p : Program) :
    ∀ (t : ℕ) (s : Snapshot p) (cfg : Config (toTM p)),
      s.state = cfg.q → s.pos = cfg.head → s.tape = cfg.cells → s.written = cfg.revOutput.reverse →
      execute p t s = sim (toTM p) t (fun _ => false) cfg := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _; rfl
  | succ t ih =>
    intro s cfg hq hp ht hw
    simp only [execute, sim, toTM]
    rw [hq, hp, ht]
    cases hinst : p.instruction cfg.q (fun i => cfg.cells i (cfg.head i)) with
    | none => simp [hw]
    | some val =>
      rcases val with ⟨q1, act, bit⟩
      dsimp only
      apply ih
      · rfl
      · funext i; exact (moveOfFin3_pos (cfg.head i) (act i).2).symm
      · rfl
      · rw [rev_opt_toList_append, hw]

lemma execute_ofTM_eq_sim (M : TM) :
    ∀ (t : ℕ) (s : Snapshot (ofTM M)) (cfg : Config M),
      s.state = cfg.q → s.pos = cfg.head → s.tape = cfg.cells → s.written = cfg.revOutput.reverse →
      execute (ofTM M) t s = sim M t (fun _ => false) cfg := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _; rfl
  | succ t ih =>
    intro s cfg hq hp ht hw
    simp only [execute, sim, ofTM]
    rw [hq, hp, ht]
    cases htab : M.table cfg.q (fun i => cfg.cells i (cfg.head i)) false with
    | halt => simp [hw]
    | step next wr mv out =>
      dsimp only
      apply ih
      · rfl
      · funext i; exact fin3OfMove_pos (cfg.head i) (mv i)
      · rfl
      · rw [rev_opt_toList_append, hw]

lemma load_tape_eq_initial_cells (p : Program) (w : Bits) :
    (load p w).tape = (initial (toTM p) w).cells := by
  funext i z
  dsimp only [load, initial, toTM]
  by_cases h : i = 0 ∧ 0 ≤ z
  · rw [if_pos h, if_pos h]
    cases w[z.toNat]? with
    | none => rfl
    | some b => cases b <;> rfl
  · rw [if_neg h, if_neg h]

lemma load_ofTM_tape_eq_initial_cells (M : TM) (w : Bits) :
    (load (ofTM M) w).tape = (initial M w).cells := by
  dsimp only [load, initial, ofTM]
  funext i z
  by_cases h : i = 0 ∧ 0 ≤ z
  · rw [if_pos h, if_pos h]
    cases w[z.toNat]? with
    | none => rfl
    | some b => cases b <;> rfl
  · rw [if_neg h, if_neg h]

theorem isPolyTime_of_polynomialTime {f : Bits → Bits} (hf : polynomialTime f) : IsPolyTime f := by
  obtain ⟨p, b, hp⟩ := hf
  apply isPolyTime_of_FP
  refine ⟨toTM p, b.scale, b.degree, fun w => ?_⟩
  unfold det polyBound
  rw [← execute_eq_sim_toTM p (b.scale * (w.length + 1) ^ b.degree) (load p w) (initial (toTM p) w)
    rfl rfl (load_tape_eq_initial_cells p w) rfl]
  exact hp w

theorem polynomialTime_of_isPolyTime {f : Bits → Bits} (hf : IsPolyTime f) : polynomialTime f := by
  obtain ⟨M, B, k, hM⟩ := FP_of_isPolyTime hf
  refine ⟨ofTM M, ⟨B, k⟩, fun w => ?_⟩
  rw [execute_ofTM_eq_sim M (Budget.atSize ⟨B, k⟩ w.length) (load (ofTM M) w) (initial M w)
    rfl rfl (load_ofTM_tape_eq_initial_cells M w) rfl]
  exact hM w

end OMA.OT6549H2.FPBridge


/-! ## Part 3: `pack`/`unpackOne`, Coin-Splitting Fubini, and Capped Honest Protocol Simulator -/

namespace OMA.OT6549H2.Sim

open OMA.OT6549H2.PT OMA.OT6549H2.PT.BitstringEncoding
open OMA.OT6549H2.PT.ComplexityTheory OMA.OT6549H2.PT.PolyTimeLib OMA.OT6549H2.PT.PolyTimeRatLib
open OMA.OT6549H2.PolyBridge OMA.OT6549H2.FPBridge
open OMA.S_tcs500_6549_oblivious_transfer_from_public_key_encry

/-! ### 3A. Program Output Length Bound, `fastSize` Witness, and `Budget` Helpers -/

lemma execute_length_bound (p : Program) :
    ∀ (t : ℕ) (s : Snapshot p) (out : Bits),
      execute p t s = some out → out.length ≤ s.written.length + t := by
  intro t
  induction t with
  | zero => intro _ _ h; simp [execute] at h
  | succ t ih =>
    intro s out h
    simp only [execute] at h
    cases hinst : p.instruction s.state (fun i => s.tape i (s.pos i)) with
    | none =>
      rw [hinst] at h
      have heq := Option.some.inj h
      subst heq; omega
    | some val =>
      rcases val with ⟨q, act, bit⟩
      rw [hinst] at h
      have h1 := ih _ out h
      have hbit : bit.toList.length ≤ 1 := by cases bit <;> simp
      simp only [List.length_append] at h1
      omega

lemma fastSize_witness {g : ℕ → ℕ} (hg : fastSize g) :
    ∃ (f : Bits → Bits) (b : Budget),
      IsPolyTime f ∧ (∀ n, f (ones n) = ones (g n)) ∧ (∀ n, g n ≤ b.atSize n) := by
  obtain ⟨f, hf, hfg⟩ := hg
  obtain ⟨p, b, hp⟩ := hf
  refine ⟨f, b, isPolyTime_of_polynomialTime ⟨p, b, hp⟩, hfg, fun n => ?_⟩
  have hrun := hp (ones n)
  have hlen := execute_length_bound p (b.atSize (ones n).length) (load p (ones n)) (f (ones n)) hrun
  have hones_len : ∀ k, (ones k).length = k := fun k => List.length_replicate
  rw [hfg n, hones_len, hones_len] at hlen
  simpa [load] using hlen

lemma budget_atSize_mono (b : Budget) {m n : ℕ} (h : m ≤ n) : b.atSize m ≤ b.atSize n :=
  Nat.mul_le_mul_left b.scale (Nat.pow_le_pow_left (by omega) b.degree)

lemma isPolyTime_powConst (d : ℕ) : IsPolyTime (fun t : ℕ => t ^ d) := by
  induction d with
  | zero => exact isPolyTime_const 1
  | succ d ih =>
    have heq : (fun t : ℕ => t ^ (d + 1)) = (fun t : ℕ => t ^ d * t) :=
      funext (fun t => Nat.pow_succ t d)
    rw [heq]
    exact combineP ih isPolyTime_id isPolyTime_mulNat

lemma isPolyTime_budgetAtSize (b : Budget) : IsPolyTime (fun n : ℕ => b.atSize n) :=
  combineP (isPolyTime_const b.scale)
    (isPolyTime_comp (combineP isPolyTime_id (isPolyTime_const 1) isPolyTime_addNat)
      (isPolyTime_powConst b.degree))
    isPolyTime_mulNat

/-! ### 3B. `pack` Algebra and `unpackOne` Parser -/

lemma ones_eq_map (w : Bits) : ones w.length = w.map (fun _ => true) := by
  induction w with
  | nil => rfl
  | cons _ xs ih => simp [ones, List.replicate_succ, ← ih]

lemma pack_nil : pack [] = [] := rfl

lemma pack_cons (w : Bits) (rest : List Bits) :
    pack (w :: rest) = ones w.length ++ (false :: (w ++ pack rest)) := rfl

lemma pack_singleton (w : Bits) : pack [w] = ones w.length ++ (false :: w) := by
  simp [pack]

lemma pack_append (xs ys : List Bits) : pack (xs ++ ys) = pack xs ++ pack ys := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    simp only [List.cons_append, pack_cons, ih, List.append_assoc]

def pack1 (w : Bits) : Bits := w.map (fun _ => true) ++ (false :: w)
def pack4 (a b c d : Bits) : Bits := pack1 a ++ pack1 b ++ pack1 c ++ pack1 d
def pack5 (a b c d e : Bits) : Bits := pack1 a ++ pack1 b ++ pack1 c ++ pack1 d ++ pack1 e

lemma pack1_eq (w : Bits) : pack1 w = pack [w] := by
  simp [pack1, pack_singleton, ones_eq_map]

lemma pack4_eq (a b c d : Bits) : pack4 a b c d = pack [a, b, c, d] := by
  have h : ([a, b, c, d] : List Bits) = [a] ++ [b] ++ [c] ++ [d] := rfl
  rw [h, pack_append, pack_append, pack_append]
  simp only [pack4, pack1_eq]

lemma pack5_eq (a b c d e : Bits) : pack5 a b c d e = pack [a, b, c, d, e] := by
  have h : ([a, b, c, d, e] : List Bits) = [a] ++ [b] ++ [c] ++ [d] ++ [e] := rfl
  rw [h, pack_append, pack_append, pack_append, pack_append]
  simp only [pack5, pack1_eq]

lemma isPolyTime_pack1 : IsPolyTime pack1 :=
  combineP (isPolyTime_map (isPolyTime_const true))
    (combineP (isPolyTime_const false) isPolyTime_id isPolyTime_cons)
    isPolyTime_append

lemma isPolyTime_pack4 : IsPolyTime (fun q : (Bits × Bits) × (Bits × Bits) =>
    pack4 q.1.1 q.1.2 q.2.1 q.2.2) :=
  combineP
    (combineP
      (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_pack1)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_pack1)
        isPolyTime_append)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_pack1)
      isPolyTime_append)
    (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_pack1)
    isPolyTime_append

lemma isPolyTime_pack5 : IsPolyTime (fun q : ((Bits × Bits) × (Bits × Bits)) × Bits =>
    pack5 q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2) :=
  combineP (isPolyTime_comp isPolyTime_fst isPolyTime_pack4)
    (isPolyTime_comp isPolyTime_snd isPolyTime_pack1)
    isPolyTime_append

def unpackStep (st : (ℕ × ℕ) × (Bits × Bits)) (b : Bool) : (ℕ × ℕ) × (Bits × Bits) :=
  let mode := st.1.1
  let rem := st.1.2
  let hd := st.2.1
  let tl := st.2.2
  if decide (mode = 0) then
    if b then ((0, rem + 1), (hd, tl))
    else if decide (rem = 0) then ((2, 0), (hd, tl))
    else ((1, rem), (hd, tl))
  else if decide (mode = 1) then
    if decide (rem ≤ 1) then ((2, 0), (hd ++ [b], tl))
    else ((1, rem - 1), (hd ++ [b], tl))
  else
    ((2, 0), (hd, tl ++ [b]))

def unpackOne (xs : Bits) : Bits × Bits :=
  (xs.foldl unpackStep ((0, 0), ([], []))).2

lemma unpack_foldl_ones (k r : ℕ) (hd tl : Bits) :
    (ones k).foldl unpackStep ((0, r), (hd, tl)) = ((0, r + k), (hd, tl)) := by
  induction k generalizing r with
  | zero => simp [ones]
  | succ k ih =>
    rw [ones, List.replicate_succ, List.foldl_cons]
    simp only [unpackStep, decide_true, ↓reduceIte]
    rw [← ones, ih (r + 1)]
    congr 2; omega

lemma unpack_foldl_mode1 (w hd tl : Bits) (hw : w ≠ []) :
    w.foldl unpackStep ((1, w.length), (hd, tl)) = ((2, 0), (hd ++ w, tl)) := by
  induction w generalizing hd with
  | nil => exact absurd rfl hw
  | cons b ws ih =>
    cases ws with
    | nil =>
      simp only [List.foldl_cons, List.foldl_nil, List.length_singleton, unpackStep]
      simp
    | cons b' ws' =>
      rw [List.foldl_cons]
      have hne0 : decide ((1 : ℕ) = 0) = false := by decide
      have hnotle : ¬ ((b :: b' :: ws').length ≤ 1) := by simp
      simp only [unpackStep, hne0, Bool.false_eq_true, ↓reduceIte, decide_true,
        decide_eq_true_eq, hnotle]
      have hsub : (b :: b' :: ws').length - 1 = (b' :: ws').length := by simp
      rw [hsub, ih (hd ++ [b]) (List.cons_ne_nil b' ws')]
      simp [List.append_assoc]

lemma unpack_foldl_mode2 (ys hd tl : Bits) :
    ys.foldl unpackStep ((2, 0), (hd, tl)) = ((2, 0), (hd, tl ++ ys)) := by
  induction ys generalizing tl with
  | nil => simp
  | cons b ys ih =>
    rw [List.foldl_cons]
    have h1 : decide ((2 : ℕ) = 0) = false := by decide
    have h2 : decide ((2 : ℕ) = 1) = false := by decide
    simp only [unpackStep, h1, h2, Bool.false_eq_true, ↓reduceIte]
    rw [ih (tl ++ [b])]
    simp [List.append_assoc]

lemma unpackOne_pack_cons (w : Bits) (rest : List Bits) :
    unpackOne (pack (w :: rest)) = (w, pack rest) := by
  unfold unpackOne
  rw [pack_cons, List.foldl_append, unpack_foldl_ones, Nat.zero_add, List.foldl_cons]
  cases w with
  | nil =>
    simp only [List.length_nil, unpackStep, decide_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [unpack_foldl_mode2]
    simp
  | cons b ws =>
    have hne : (b :: ws).length ≠ 0 := by simp
    simp only [unpackStep, decide_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hne]
    rw [List.foldl_append, unpack_foldl_mode1 (b :: ws) [] [] (List.cons_ne_nil b ws),
      List.nil_append, unpack_foldl_mode2, List.nil_append]

lemma isPolyTime_unpackOne : IsPolyTime unpackOne := by
  let S := (ℕ × ℕ) × (Bits × Bits)
  let Q := (Bool × S) × Bool
  have hMode : IsPolyTime (fun q : Q => q.1.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst) isPolyTime_fst
  have hRem : IsPolyTime (fun q : Q => q.1.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst) isPolyTime_snd
  have hHd : IsPolyTime (fun q : Q => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hTl : IsPolyTime (fun q : Q => q.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have hB : IsPolyTime (fun q : Q => q.2) := isPolyTime_snd
  have hHdApp := combineP hHd (isPolyTime_comp hB isPolyTime_singleton) isPolyTime_append
  have hTlApp := combineP hTl (isPolyTime_comp hB isPolyTime_singleton) isPolyTime_append
  have hStep : IsPolyTime (fun q : Q => unpackStep q.1.2 q.2) :=
    isPolyTime_ite (combineP hMode (isPolyTime_const 0) isPolyTime_eqNat)
      (isPolyTime_ite hB
        (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 0) (combineP hRem (isPolyTime_const 1) isPolyTime_addNat))
          (isPolyTime_pair hHd hTl))
        (isPolyTime_ite (combineP hRem (isPolyTime_const 0) isPolyTime_eqNat)
          (isPolyTime_pair (isPolyTime_const (2, 0)) (isPolyTime_pair hHd hTl))
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) hRem) (isPolyTime_pair hHd hTl))))
      (isPolyTime_ite (combineP hMode (isPolyTime_const 1) isPolyTime_eqNat)
        (isPolyTime_ite (combineP hRem (isPolyTime_const 1) isPolyTime_leNat)
          (isPolyTime_pair (isPolyTime_const (2, 0)) (isPolyTime_pair hHdApp hTl))
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) (combineP hRem (isPolyTime_const 1) isPolyTime_subNat))
            (isPolyTime_pair hHdApp hTl)))
        (isPolyTime_pair (isPolyTime_const (2, 0)) (isPolyTime_pair hHd hTlApp)))
  let Pbound : Polynomial ℕ := Polynomial.C 40 * (Polynomial.X + Polynomial.C 2)
  have hBound : ∀ (u : Bool) (done rem : Bits),
      (bitEncode (done.foldl unpackStep ((0, 0), ([], [])))).length ≤
        Pbound.eval (bitEncode (u, done ++ rem)).length := by
    intro u done rem
    have hInv : ∀ (d : Bits),
        let st := d.foldl unpackStep ((0, 0), ([], []))
        st.1.1 ≤ 2 ∧ st.1.2 ≤ d.length ∧ st.2.1.length + st.2.2.length ≤ d.length := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp
      | append_singleton prefD b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := prefD.foldl unpackStep ((0, 0), ([], []))
        rcases ih with ⟨hm, hr, hl⟩
        simp only [unpackStep, List.length_append, List.length_singleton]
        split_ifs <;> simp <;> omega
    set st := done.foldl unpackStep ((0, 0), ([], []))
    have hInvDone := hInv done
    change st.1.1 ≤ 2 ∧ st.1.2 ≤ done.length ∧ st.2.1.length + st.2.2.length ≤ done.length at hInvDone
    obtain ⟨hm, hr, hl⟩ := hInvDone
    have hDoneLe : done.length ≤ (bitEncode (u, done ++ rem)).length := by
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len, List.length_append]; omega
    have hNatLen : ∀ n : ℕ, (bitEncode n).length ≤ n := fun n => by
      change (Computability.encodeNat n).length ≤ n
      exact encodeNat_length_le_of_lt_two_pow n n Nat.lt_two_pow_self
    have hM : (bitEncode st.1.1).length ≤ 2 := le_trans (hNatLen st.1.1) hm
    have hR : (bitEncode st.1.2).length ≤ done.length := le_trans (hNatLen st.1.2) hr
    have hbit : (bitEncode st).length =
        2 * (2 * (bitEncode st.1.1).length + 1 + (bitEncode st.1.2).length) + 1 +
          (2 * (3 * st.2.1.length) + 1 + 3 * st.2.2.length) := by
      rcases st with ⟨⟨m0, r0⟩, h0, t0⟩
      simp only [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len]
    have hev : Pbound.eval (bitEncode (u, done ++ rem)).length =
        40 * ((bitEncode (u, done ++ rem)).length + 2) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (u, done ++ rem)).length
    rw [hbit, hev]
    omega
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ((0, 0), ([], []))) hStep Pbound hBound
  exact isPolyTime_comp
    (f := fun w : Bits => w.foldl unpackStep ((0, 0), ([], [])))
    (g := Prod.snd)
    (combineP (isPolyTime_const false) isPolyTime_id hFold)
    isPolyTime_snd

/-! ### 3C. Coin-Splitting Fubini Lemmas for `uniformMean` -/

lemma uniformMean_const (d : ℕ) (v : ℝ) : uniformMean d (fun _ => v) = v := by
  unfold uniformMean
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ v (by positivity)

lemma uniformMean_split (c d : ℕ) (F : Bits → Bits → ℝ) :
    uniformMean (c + d) (fun r => F (r.take c) (r.drop c)) =
      uniformMean c (fun a => uniformMean d (fun b => F a b)) := by
  let e : (Fin (c + d) → Bool) ≃ (Fin c → Bool) × (Fin d → Bool) :=
    { toFun := fun x => (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨c + j.val, by omega⟩)
      invFun := fun p i => if h : i.val < c then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - c, by omega⟩
      left_inv := fun x => by
        funext i
        by_cases h : i.val < c
        · simp [h]
        · simp [h, show c + (i.val - c) = i.val by omega]
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext <;> funext i
        · simp [i.isLt]
        · simp [show ¬ (c + i.val < c) by omega] }
  have hTake : ∀ x : Fin (c + d) → Bool, (List.ofFn x).take c = List.ofFn (e x).1 := by
    intro x
    apply List.ext_getElem
    · simp [List.length_ofFn]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi2
      simp [e, List.getElem_ofFn]
  have hDrop : ∀ x : Fin (c + d) → Bool, (List.ofFn x).drop c = List.ofFn (e x).2 := by
    intro x
    apply List.ext_getElem
    · simp [List.length_ofFn]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi2
      simp [e, List.getElem_ofFn]
  unfold uniformMean
  have hsum : (∑ x : Fin (c + d) → Bool, F ((List.ofFn x).take c) ((List.ofFn x).drop c)) =
      ∑ p : (Fin c → Bool) × (Fin d → Bool), F (List.ofFn p.1) (List.ofFn p.2) :=
    Fintype.sum_equiv e _ (fun p => F (List.ofFn p.1) (List.ofFn p.2)) (fun x => by
      rw [hTake x, hDrop x])
  rw [hsum, Fintype.sum_prod_type, pow_add, mul_comm ((2 : ℝ) ^ c), ← div_div, Finset.sum_div]

lemma uniformMean_take2 (c K : ℕ) (hK : 2 * c ≤ K) (F : Bits → Bits → ℝ) :
    uniformMean K (fun r => F (r.take c) ((r.drop c).take c)) =
      uniformMean c (fun a => uniformMean c (fun b => F a b)) := by
  have hEq : K = c + (c + (K - 2 * c)) := by omega
  rw [hEq]
  rw [uniformMean_split c (c + (K - 2 * c)) (fun a rest => F a (rest.take c))]
  unfold uniformMean
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change uniformMean (c + (K - 2 * c)) (fun rest => (fun b _ => F (List.ofFn a) b) (rest.take c) (rest.drop c)) = _
  rw [uniformMean_split c (K - 2 * c) (fun b _ => F (List.ofFn a) b)]
  unfold uniformMean
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  exact uniformMean_const (K - 2 * c) (F (List.ofFn a) (List.ofFn b))


/-! ### 3D. Budget Algebra, `packList`, `unpackList`, `filterRange`, and Transcript Zip/Unzip -/

def budgetAdd (b₁ b₂ : Budget) : Budget :=
  ⟨b₁.scale + b₂.scale, max b₁.degree b₂.degree⟩

lemma budgetAdd_le (b₁ b₂ : Budget) (n : ℕ) :
    b₁.atSize n + b₂.atSize n ≤ (budgetAdd b₁ b₂).atSize n := by
  simp only [budgetAdd, Budget.atSize, Nat.add_mul]
  have h1 : (n + 1) ^ b₁.degree ≤ (n + 1) ^ max b₁.degree b₂.degree :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 1) ^ b₂.degree ≤ (n + 1) ^ max b₁.degree b₂.degree :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

def budgetComp (b₁ b₂ : Budget) : Budget :=
  ⟨b₁.scale * (b₂.scale + 1) ^ b₁.degree, b₂.degree * b₁.degree⟩

lemma budgetComp_le (b₁ b₂ : Budget) (n : ℕ) :
    b₁.atSize (b₂.atSize n) ≤ (budgetComp b₁ b₂).atSize n := by
  simp only [budgetComp, Budget.atSize]
  have hone : 1 ≤ (n + 1) ^ b₂.degree := Nat.one_le_pow _ _ (by omega)
  have hbase : b₂.scale * (n + 1) ^ b₂.degree + 1 ≤ (b₂.scale + 1) * (n + 1) ^ b₂.degree := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpow : (b₂.scale * (n + 1) ^ b₂.degree + 1) ^ b₁.degree ≤
      (b₂.scale + 1) ^ b₁.degree * (n + 1) ^ (b₂.degree * b₁.degree) := by
    calc (b₂.scale * (n + 1) ^ b₂.degree + 1) ^ b₁.degree
        ≤ ((b₂.scale + 1) * (n + 1) ^ b₂.degree) ^ b₁.degree := Nat.pow_le_pow_left hbase _
      _ = (b₂.scale + 1) ^ b₁.degree * ((n + 1) ^ b₂.degree) ^ b₁.degree := Nat.mul_pow ..
      _ = (b₂.scale + 1) ^ b₁.degree * (n + 1) ^ (b₂.degree * b₁.degree) := by rw [Nat.pow_mul]
  calc b₁.scale * (b₂.scale * (n + 1) ^ b₂.degree + 1) ^ b₁.degree
      ≤ b₁.scale * ((b₂.scale + 1) ^ b₁.degree * (n + 1) ^ (b₂.degree * b₁.degree)) :=
        Nat.mul_le_mul_left _ hpow
    _ = b₁.scale * (b₂.scale + 1) ^ b₁.degree * (n + 1) ^ (b₂.degree * b₁.degree) := by ring

lemma uniformMean_comm (c d : ℕ) (F : Bits → Bits → ℝ) :
    uniformMean c (fun a => uniformMean d (fun b => F a b)) =
      uniformMean d (fun b => uniformMean c (fun a => F a b)) := by
  unfold uniformMean
  simp only [← Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ d) ((2 : ℝ) ^ c)]
  rw [Finset.sum_comm]

def pack2 (a b : Bits) : Bits := pack1 a ++ pack1 b
def pack3 (a b c : Bits) : Bits := pack1 a ++ pack1 b ++ pack1 c
def packList (xs : List Bits) : Bits := xs.flatMap pack1

lemma pack2_eq (a b : Bits) : pack2 a b = pack [a, b] := by
  have h : ([a, b] : List Bits) = [a] ++ [b] := rfl
  rw [h, pack_append]; simp only [pack2, pack1_eq]

lemma pack3_eq (a b c : Bits) : pack3 a b c = pack [a, b, c] := by
  have h : ([a, b, c] : List Bits) = [a] ++ [b] ++ [c] := rfl
  rw [h, pack_append, pack_append]; simp only [pack3, pack1_eq]

lemma packList_eq (xs : List Bits) : packList xs = pack xs := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    simp only [packList, List.flatMap_cons, pack1_eq]
    rw [← packList, ih]
    have h : (w :: xs) = [w] ++ xs := rfl
    rw [h, pack_append]

lemma isPolyTime_pack2 : IsPolyTime (fun p : Bits × Bits => pack2 p.1 p.2) :=
  combineP (isPolyTime_comp isPolyTime_fst isPolyTime_pack1)
    (isPolyTime_comp isPolyTime_snd isPolyTime_pack1) isPolyTime_append

lemma isPolyTime_pack3 : IsPolyTime (fun p : (Bits × Bits) × Bits => pack3 p.1.1 p.1.2 p.2) :=
  combineP (isPolyTime_comp isPolyTime_fst isPolyTime_pack2)
    (isPolyTime_comp isPolyTime_snd isPolyTime_pack1) isPolyTime_append

lemma isPolyTime_packList : IsPolyTime packList :=
  isPolyTime_flatMapCtx isPolyTime_id (isPolyTime_comp isPolyTime_snd isPolyTime_pack1)

def unpackListStep (st : (ℕ × ℕ) × (Bits × List Bits)) (b : Bool) :
    (ℕ × ℕ) × (Bits × List Bits) :=
  let mode := st.1.1
  let rem := st.1.2
  let cur := st.2.1
  let acc := st.2.2
  if decide (mode = 0) then
    if b then ((0, rem + 1), (cur, acc))
    else if decide (rem = 0) then ((0, 0), ([], acc ++ [[]]))
    else ((1, rem), ([], acc))
  else
    if decide (rem ≤ 1) then ((0, 0), ([], acc ++ [cur ++ [b]]))
    else ((1, rem - 1), (cur ++ [b], acc))

def unpackList (xs : Bits) : List Bits :=
  (xs.foldl unpackListStep ((0, 0), ([], []))).2.2

lemma unpackList_foldl_ones (k r : ℕ) (cur : Bits) (acc : List Bits) :
    (ones k).foldl unpackListStep ((0, r), (cur, acc)) = ((0, r + k), (cur, acc)) := by
  induction k generalizing r with
  | zero => simp [ones]
  | succ k ih =>
    rw [ones, List.replicate_succ, List.foldl_cons]
    simp only [unpackListStep, decide_true, ↓reduceIte]
    rw [← ones, ih (r + 1)]
    congr 2; omega

lemma unpackList_foldl_mode1 (w cur : Bits) (acc : List Bits) (hw : w ≠ []) :
    w.foldl unpackListStep ((1, w.length), (cur, acc)) = ((0, 0), ([], acc ++ [cur ++ w])) := by
  induction w generalizing cur with
  | nil => exact absurd rfl hw
  | cons b ws ih =>
    cases ws with
    | nil =>
      simp only [List.foldl_cons, List.foldl_nil, List.length_singleton, unpackListStep]
      simp
    | cons b' ws' =>
      rw [List.foldl_cons]
      have hne0 : decide ((1 : ℕ) = 0) = false := by decide
      have hnotle : ¬ ((b :: b' :: ws').length ≤ 1) := by simp
      simp only [unpackListStep, hne0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hnotle]
      have hsub : (b :: b' :: ws').length - 1 = (b' :: ws').length := by simp
      rw [hsub, ih (cur ++ [b]) (List.cons_ne_nil b' ws')]
      simp [List.append_assoc]

lemma unpackList_foldl_pack (xs : List Bits) (acc : List Bits) :
    (pack xs).foldl unpackListStep ((0, 0), ([], acc)) = ((0, 0), ([], acc ++ xs)) := by
  induction xs generalizing acc with
  | nil => simp [pack]
  | cons w rest ih =>
    rw [pack_cons, List.foldl_append, unpackList_foldl_ones, Nat.zero_add, List.foldl_cons]
    cases w with
    | nil =>
      simp only [List.length_nil, unpackListStep, decide_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [ih (acc ++ [[]])]
      simp [List.append_assoc]
    | cons b ws =>
      have hne : (b :: ws).length ≠ 0 := by simp
      simp only [unpackListStep, decide_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hne]
      rw [List.foldl_append, unpackList_foldl_mode1 (b :: ws) [] acc (List.cons_ne_nil b ws),
        List.nil_append, ih (acc ++ [b :: ws])]
      simp [List.append_assoc]

lemma unpackList_pack (xs : List Bits) : unpackList (pack xs) = xs := by
  unfold unpackList
  rw [unpackList_foldl_pack, List.nil_append]

lemma isPolyTime_unpackList : IsPolyTime unpackList := by
  let S := (ℕ × ℕ) × (Bits × List Bits)
  let Q := (Bool × S) × Bool
  have hMode : IsPolyTime (fun q : Q => q.1.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst) isPolyTime_fst
  have hRem : IsPolyTime (fun q : Q => q.1.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst) isPolyTime_snd
  have hCur : IsPolyTime (fun q : Q => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hAcc : IsPolyTime (fun q : Q => q.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have hB : IsPolyTime (fun q : Q => q.2) := isPolyTime_snd
  have hCurApp := combineP hCur (isPolyTime_comp hB isPolyTime_singleton) isPolyTime_append
  have hStep : IsPolyTime (fun q : Q => unpackListStep q.1.2 q.2) :=
    isPolyTime_ite (combineP hMode (isPolyTime_const 0) isPolyTime_eqNat)
      (isPolyTime_ite hB
        (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 0) (combineP hRem (isPolyTime_const 1) isPolyTime_addNat))
          (isPolyTime_pair hCur hAcc))
        (isPolyTime_ite (combineP hRem (isPolyTime_const 0) isPolyTime_eqNat)
          (isPolyTime_pair (isPolyTime_const (0, 0))
            (isPolyTime_pair (isPolyTime_const ([] : Bits))
              (combineP hAcc (isPolyTime_const ([[]] : List Bits)) isPolyTime_append)))
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) hRem)
            (isPolyTime_pair (isPolyTime_const ([] : Bits)) hAcc))))
      (isPolyTime_ite (combineP hRem (isPolyTime_const 1) isPolyTime_leNat)
        (isPolyTime_pair (isPolyTime_const (0, 0))
          (isPolyTime_pair (isPolyTime_const ([] : Bits))
            (combineP hAcc (isPolyTime_comp hCurApp isPolyTime_singleton) isPolyTime_append)))
        (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) (combineP hRem (isPolyTime_const 1) isPolyTime_subNat))
          (isPolyTime_pair hCurApp hAcc)))
  let Pbound : Polynomial ℕ := Polynomial.C 60 * (Polynomial.X + Polynomial.C 2)
  have hBound : ∀ (u : Bool) (done rem : Bits),
      (bitEncode (done.foldl unpackListStep ((0, 0), ([], [])))).length ≤
        Pbound.eval (bitEncode (u, done ++ rem)).length := by
    intro u done rem
    have hInv : ∀ (d : Bits),
        let st := d.foldl unpackListStep ((0, 0), ([], []))
        st.1.1 ≤ 1 ∧ st.1.2 ≤ d.length ∧ 6 * st.2.1.length + (bitEncode st.2.2).length ≤ 7 * d.length := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp [FPBridge.bitEncode_list_nil]
      | append_singleton prefD b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := prefD.foldl unpackListStep ((0, 0), ([], []))
        rcases ih with ⟨hm, hr, hphi⟩
        have hApp1 : ∀ (acc : List Bits) (e : Bits),
            (bitEncode (acc ++ [e])).length = (bitEncode acc).length + 6 * e.length + 1 := by
          intro acc e
          rw [FPBridge.bitEncode_list_append, List.length_append, FPBridge.bitEncode_list_cons,
            FPBridge.bitEncode_list_nil, List.append_nil, length_delimit, FPBridge.bitEncode_listBool_len]
          omega
        simp only [unpackListStep, List.length_append, List.length_singleton]
        split_ifs
        · simp; omega
        · simp [hApp1]; omega
        · simp; omega
        · simp [hApp1]; omega
        · simp; omega
    set st := done.foldl unpackListStep ((0, 0), ([], []))
    have hInvDone := hInv done
    change st.1.1 ≤ 1 ∧ st.1.2 ≤ done.length ∧ 6 * st.2.1.length + (bitEncode st.2.2).length ≤ 7 * done.length at hInvDone
    obtain ⟨hm, hr, hphi⟩ := hInvDone
    have hDoneLe : done.length ≤ (bitEncode (u, done ++ rem)).length := by
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len, List.length_append]; omega
    have hNatLen : ∀ n : ℕ, (bitEncode n).length ≤ n := fun n => by
      change (Computability.encodeNat n).length ≤ n
      exact encodeNat_length_le_of_lt_two_pow n n Nat.lt_two_pow_self
    have hM : (bitEncode st.1.1).length ≤ 1 := le_trans (hNatLen st.1.1) hm
    have hR : (bitEncode st.1.2).length ≤ done.length := le_trans (hNatLen st.1.2) hr
    have hbit : (bitEncode st).length =
        2 * (2 * (bitEncode st.1.1).length + 1 + (bitEncode st.1.2).length) + 1 +
          (2 * (3 * st.2.1.length) + 1 + (bitEncode st.2.2).length) := by
      rcases st with ⟨⟨m0, r0⟩, c0, a0⟩
      simp only [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len]
    have hev : Pbound.eval (bitEncode (u, done ++ rem)).length =
        60 * ((bitEncode (u, done ++ rem)).length + 2) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (u, done ++ rem)).length
    rw [hbit, hev]
    omega
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ((0, 0), ([], []))) hStep Pbound hBound
  exact isPolyTime_comp
    (f := fun w : Bits => (w.foldl unpackListStep ((0, 0), ([], []))).2)
    (g := Prod.snd)
    (isPolyTime_comp
      (f := fun w : Bits => w.foldl unpackListStep ((0, 0), ([], [])))
      (g := Prod.snd)
      (combineP (isPolyTime_const false) isPolyTime_id hFold)
      isPolyTime_snd)
    isPolyTime_snd

def filterRange (u : Bits) (k : ℕ) : List ℕ :=
  (List.range u.length).flatMap (fun i => if decide (i + 1 ≤ k) then [i] else [])

lemma filterRange_eq_range (u : Bits) (k : ℕ) (hk : k ≤ u.length) :
    filterRange u k = List.range k := by
  unfold filterRange
  have hgen : ∀ (N : ℕ), k ≤ N →
      (List.range N).flatMap (fun i => if decide (i + 1 ≤ k) then [i] else []) = List.range k := by
    intro N
    induction N with
    | zero =>
      intro h
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    | succ N ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hkN : k ≤ N
      · rw [ih hkN, if_neg (by simp; omega), List.append_nil]
      · have hkEq : k = N + 1 := by omega
        subst hkEq
        rw [List.range_succ, if_pos (by simp)]
        congr 1
        have hself : ∀ m, (List.range m).flatMap (fun i => if decide (i + 1 ≤ m + 1) then [i] else []) =
            List.range m := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, if_pos (by simp)]
            congr 1
            have : (List.range m).flatMap (fun i => if decide (i + 1 ≤ m + 1 + 1) then [i] else []) =
                (List.range m).flatMap (fun i => if decide (i + 1 ≤ m + 1) then [i] else []) := by
              apply List.flatMap_congr
              intro i hi; rw [List.mem_range] at hi
              simp [show i + 1 ≤ m + 1 + 1 by omega, show i + 1 ≤ m + 1 by omega]
            rw [this, ihm]
        exact hself N
  exact hgen u.length hk

lemma isPolyTime_filterRange : IsPolyTime (fun p : Bits × ℕ => filterRange p.1 p.2) :=
  isPolyTime_flatMapCtx
    (isPolyTime_comp (f := Prod.fst) (g := fun u : Bits => List.range u.length)
      isPolyTime_fst isPolyTime_listIndices)
    (isPolyTime_ite
      (combineP (combineP isPolyTime_snd (isPolyTime_const 1) isPolyTime_addNat)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_leNat)
      (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
      (isPolyTime_const []))

def unzipTranscript (tr : Bits) : Bits × Bits :=
  let pairs := (unpackList tr).map (fun e => let q := unpackOne e; (q.1, (unpackOne q.2).1))
  (packList (pairs.map Prod.fst), packList (pairs.map Prod.snd))

def zipTranscript (tr₀ tr₁ : Bits) : Bits :=
  let h₀ := unpackList tr₀
  let h₁ := unpackList tr₁
  packList ((List.range h₀.length).map (fun k => pack2 (h₀[k]?.getD []) (h₁[k]?.getD [])))

lemma isPolyTime_unzipTranscript : IsPolyTime unzipTranscript := by
  have hPair : IsPolyTime (fun e : Bits => ((unpackOne e).1, (unpackOne (unpackOne e).2).1)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_unpackOne isPolyTime_fst)
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_unpackOne isPolyTime_snd) isPolyTime_unpackOne)
        isPolyTime_fst)
  have hPairs : IsPolyTime (fun tr : Bits =>
      (unpackList tr).map (fun e => ((unpackOne e).1, (unpackOne (unpackOne e).2).1))) :=
    isPolyTime_comp isPolyTime_unpackList (isPolyTime_map hPair)
  exact isPolyTime_pair
    (isPolyTime_comp (isPolyTime_comp hPairs (isPolyTime_map isPolyTime_fst)) isPolyTime_packList)
    (isPolyTime_comp (isPolyTime_comp hPairs (isPolyTime_map isPolyTime_snd)) isPolyTime_packList)

lemma isPolyTime_zipTranscript : IsPolyTime (fun p : Bits × Bits => zipTranscript p.1 p.2) := by
  have h0 : IsPolyTime (fun p : Bits × Bits => unpackList p.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_unpackList
  have h1 : IsPolyTime (fun p : Bits × Bits => unpackList p.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_unpackList
  have hIdx : IsPolyTime (fun p : Bits × Bits => List.range (unpackList p.1).length) :=
    isPolyTime_comp (f := fun p : Bits × Bits => unpackList p.1)
      (g := fun xs : List Bits => List.range xs.length) h0 isPolyTime_listIndices
  have hItem : IsPolyTime (fun q : (Bits × Bits) × ℕ =>
      pack2 ((unpackList q.1.1)[q.2]?.getD []) ((unpackList q.1.2)[q.2]?.getD [])) :=
    isPolyTime_comp
      (isPolyTime_pair
        (combineP (isPolyTime_comp isPolyTime_fst h0) isPolyTime_snd (isPolyTime_listGetD []))
        (combineP (isPolyTime_comp isPolyTime_fst h1) isPolyTime_snd (isPolyTime_listGetD [])))
      isPolyTime_pack2
  exact isPolyTime_comp
    (f := fun p : Bits × Bits =>
      (List.range (unpackList p.1).length).map (fun k => pack2 ((unpackList p.1)[k]?.getD []) ((unpackList p.2)[k]?.getD [])))
    (g := packList)
    (isPolyTime_mapCtx hIdx hItem) isPolyTime_packList

lemma unzipTranscript_zipWith (h₀ h₁ : List Bits) (hlen : h₀.length = h₁.length) :
    unzipTranscript (pack (List.zipWith (fun m₀ m₁ => pack [m₀, m₁]) h₀ h₁)) = (pack h₀, pack h₁) := by
  unfold unzipTranscript
  rw [unpackList_pack]
  have hmap : (List.zipWith (fun m₀ m₁ => pack [m₀, m₁]) h₀ h₁).map
      (fun e => let q := unpackOne e; (q.1, (unpackOne q.2).1)) = List.zip h₀ h₁ := by
    induction h₀ generalizing h₁ with
    | nil => cases h₁ with | nil => rfl | cons _ _ => simp at hlen
    | cons a r₀ ih =>
      cases h₁ with
      | nil => simp at hlen
      | cons b r₁ =>
        simp only [List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons]
        congr 1
        · rw [unpackOne_pack_cons, unpackOne_pack_cons]
        · exact ih r₁ (by simpa using hlen)
  rw [hmap]
  dsimp only
  rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega), packList_eq, packList_eq]

lemma zipTranscript_pack (h₀ h₁ : List Bits) (hlen : h₀.length = h₁.length) :
    zipTranscript (pack h₀) (pack h₁) = pack (List.zipWith (fun m₀ m₁ => pack [m₀, m₁]) h₀ h₁) := by
  unfold zipTranscript
  rw [unpackList_pack, unpackList_pack, packList_eq]
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith]
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.getD_some, pack2_eq]

lemma pack_zipWith_length (h₀ h₁ : List Bits) (hlen : h₀.length = h₁.length) :
    (pack (List.zipWith (fun m₀ m₁ => pack [m₀, m₁]) h₀ h₁)).length =
      2 * (pack h₀).length + 2 * (pack h₁).length + h₀.length := by
  have hstep : ∀ (x y : Bits) (rest : List Bits),
      (pack (pack [x, y] :: rest)).length = 2 * (2 * x.length + 1) + 2 * (2 * y.length + 1) + 1 + (pack rest).length := by
    intro x y rest
    simp only [pack_cons, pack_nil, ones, List.length_append, List.length_cons, List.length_replicate, List.length_nil]
    omega
  have h1 : ∀ (x : Bits) (rest : List Bits), (pack (x :: rest)).length = 2 * x.length + 1 + (pack rest).length := by
    intro x rest
    simp only [pack_cons, ones, List.length_append, List.length_cons, List.length_replicate]
    omega
  induction h₀ generalizing h₁ with
  | nil => cases h₁ with | nil => rfl | cons _ _ => simp at hlen
  | cons a r₀ ih =>
    cases h₁ with
    | nil => simp at hlen
    | cons b r₁ =>
      have hrec := ih r₁ (by simpa using hlen)
      rw [List.zipWith_cons_cons, hstep, h1 a r₀, h1 b r₁, hrec, List.length_cons]
      omega

lemma uniformMean_congr (k : ℕ) {f g : Bits → ℝ}
    (h : ∀ x : Fin k → Bool, f (List.ofFn x) = g (List.ofFn x)) :
    uniformMean k f = uniformMean k g := by
  unfold uniformMean
  rw [Finset.sum_congr rfl (fun x _ => h x)]

/-! ### 3E. Capped Single-Copy Transcript Simulator (from H4) -/

abbrev SimCtx := ((Bits × Bits) × (Bits × Bits)) × Bits

def simStep (p : Protocol) (bL : Budget) (ctx : SimCtx) (tr : Bits) (t : ℕ) : Bits :=
  let uOnes := ctx.1.1.1
  let xIn := ctx.1.1.2
  let yIn := ctx.1.2.1
  let a := ctx.1.2.2
  let b := ctx.2
  let msg := if decide (t % 2 = 0)
    then p.sendA (pack4 uOnes xIn a tr)
    else p.sendB (pack4 uOnes yIn b tr)
  let tr' := tr ++ pack1 msg
  if decide (tr'.length ≤ bL.atSize uOnes.length) then tr' else tr

lemma isPolyTime_simStep {p : Protocol} (hSA : IsPolyTime p.sendA) (hSB : IsPolyTime p.sendB)
    (bL : Budget) :
    IsPolyTime (fun q : (SimCtx × Bits) × ℕ => simStep p bL q.1.1 q.1.2 q.2) := by
  let Q := (SimCtx × Bits) × ℕ
  have hCtx : IsPolyTime (fun q : Q => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hTr : IsPolyTime (fun q : Q => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hT : IsPolyTime (fun q : Q => q.2) := isPolyTime_snd
  have hU : IsPolyTime (fun q : Q => q.1.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hX : IsPolyTime (fun q : Q => q.1.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hY : IsPolyTime (fun q : Q => q.1.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hA : IsPolyTime (fun q : Q => q.1.1.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
  have hB : IsPolyTime (fun q : Q => q.1.1.2) := isPolyTime_comp hCtx isPolyTime_snd
  have hEven : IsPolyTime (fun q : Q => decide (q.2 % 2 = 0)) :=
    combineP (combineP hT (isPolyTime_const 2) isPolyTime_modNat) (isPolyTime_const 0) isPolyTime_eqNat
  have hReqA : IsPolyTime (fun q : Q => pack4 q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.2 q.1.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hU hX) (isPolyTime_pair hA hTr)) isPolyTime_pack4
  have hReqB : IsPolyTime (fun q : Q => pack4 q.1.1.1.1.1 q.1.1.1.2.1 q.1.1.2 q.1.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hU hY) (isPolyTime_pair hB hTr)) isPolyTime_pack4
  have hMsg : IsPolyTime (fun q : Q =>
      if decide (q.2 % 2 = 0) then p.sendA (pack4 q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.2 q.1.2)
      else p.sendB (pack4 q.1.1.1.1.1 q.1.1.1.2.1 q.1.1.2 q.1.2)) :=
    isPolyTime_ite hEven (isPolyTime_comp hReqA hSA) (isPolyTime_comp hReqB hSB)
  have hTr' := combineP hTr (isPolyTime_comp hMsg isPolyTime_pack1) isPolyTime_append
  have hLim := isPolyTime_comp (isPolyTime_comp hU isPolyTime_listLength) (isPolyTime_budgetAtSize bL)
  exact isPolyTime_ite (combineP (isPolyTime_comp hTr' isPolyTime_listLength) hLim isPolyTime_leNat)
    hTr' hTr

lemma simStep_fold_length_le (p : Protocol) (bL : Budget) (ctx : SimCtx) (done : List ℕ) :
    (done.foldl (simStep p bL ctx) []).length ≤ bL.atSize ctx.1.1.1.length := by
  induction done using List.reverseRecOn with
  | nil => simp
  | append_singleton prefD t ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [simStep]
    set tr := prefD.foldl (simStep p bL ctx) []
    set msg := if decide (t % 2 = 0)
      then p.sendA (pack4 ctx.1.1.1 ctx.1.1.2 ctx.1.2.2 tr)
      else p.sendB (pack4 ctx.1.1.1 ctx.1.2.1 ctx.2 tr)
    by_cases h : decide ((tr ++ pack1 msg).length ≤ bL.atSize ctx.1.1.1.length) = true
    · rw [if_pos h]; exact of_decide_eq_true h
    · rw [if_neg h]; exact ih

lemma simStep_fold_bound (p : Protocol) (bL : Budget) :
    let Pbound : Polynomial ℕ := Polynomial.C (3 * bL.scale) * (Polynomial.X + Polynomial.C 1) ^ bL.degree
    ∀ (ctx : SimCtx) (done rem : List ℕ),
      (bitEncode (done.foldl (simStep p bL ctx) [])).length ≤
        Pbound.eval (bitEncode (ctx, done ++ rem)).length := by
  intro Pbound ctx done rem
  have hLen := simStep_fold_length_le p bL ctx done
  have hULe : ctx.1.1.1.length ≤ (bitEncode (ctx, done ++ rem)).length := by
    rcases ctx with ⟨⟨⟨u, x⟩, y, a⟩, b⟩
    simp only [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len]
    omega
  have hAtLe : bL.atSize ctx.1.1.1.length ≤ bL.atSize (bitEncode (ctx, done ++ rem)).length :=
    budget_atSize_mono bL hULe
  have hev : Pbound.eval (bitEncode (ctx, done ++ rem)).length =
      3 * bL.atSize (bitEncode (ctx, done ++ rem)).length := by
    dsimp only [Pbound, Budget.atSize]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [FPBridge.bitEncode_listBool_len, hev]
  omega

lemma historyAt_length (p : Protocol) (n : ℕ) (x y a b : Bits) (t : ℕ) :
    (historyAt p n x y a b t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [historyAt, ih]

lemma historyAt_pack_length_mono (p : Protocol) (n : ℕ) (x y a b : Bits) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      (pack (historyAt p n x y a b t₁)).length ≤ (pack (historyAt p n x y a b t₂)).length := by
  intro t₁ t₂ h
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    apply ih.trans
    simp only [historyAt, pack_append, List.length_append]
    omega

lemma simTr_eq_pack_historyAt (p : Protocol) (bL : Budget) (n : ℕ) (xIn yIn a b : Bits) :
    ∀ m : ℕ, (pack (historyAt p n xIn yIn a b m)).length ≤ bL.atSize n →
      (List.range m).foldl (simStep p bL (((ones n, xIn), (yIn, a)), b)) [] =
        pack (historyAt p n xIn yIn a b m) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hbound
    have hprev : (pack (historyAt p n xIn yIn a b m)).length ≤ bL.atSize n :=
      (historyAt_pack_length_mono p n xIn yIn a b (Nat.le_succ m)).trans hbound
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih hprev]
    dsimp only [simStep]
    have hUlen : (ones n).length = n := List.length_replicate
    have hMsg :
        (if decide (m % 2 = 0)
          then p.sendA (pack4 (ones n) xIn a (pack (historyAt p n xIn yIn a b m)))
          else p.sendB (pack4 (ones n) yIn b (pack (historyAt p n xIn yIn a b m)))) =
        (if m % 2 = 0
          then p.sendA (request n xIn a (historyAt p n xIn yIn a b m))
          else p.sendB (request n yIn b (historyAt p n xIn yIn a b m))) := by
      simp only [decide_eq_true_eq, pack4_eq, request]
    rw [hMsg, pack1_eq, ← pack_append]
    change (if decide ((pack (historyAt p n xIn yIn a b (m + 1))).length ≤ bL.atSize (ones n).length)
      then pack (historyAt p n xIn yIn a b (m + 1)) else _) = _
    rw [hUlen, if_pos (decide_eq_true_iff.mpr hbound)]

lemma sliceRange_eq_take (r : Bits) (c : ℕ) (h : c ≤ r.length) :
    (List.range c).map (fun i => r[i]?.getD false) = r.take c := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

lemma sliceRange_shift_eq_drop_take (r : Bits) (s c : ℕ) (h : s + c ≤ r.length) :
    (List.range c).map (fun i => r[s + i]?.getD false) = (r.drop s).take c := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]


/-! ### 3F. `onesM`, `countBool`, `isEqTrue`, `extractCopyTr`, and `zipManyTr` -/

def onesPow : ℕ → Bits → Bits
  | 0, _ => [true]
  | k + 1, xs => xs.flatMap (fun _ => onesPow k xs)

def onesBudget (b : Budget) (u : Bits) : Bits :=
  (List.replicate b.scale true).flatMap (fun _ => onesPow b.degree (true :: u))

def onesM (d : Budget) (u : Bits) : Bits :=
  u.flatMap (fun _ => onesBudget d u)

lemma flatMap_ones {α : Type*} (xs : List α) (k : ℕ) :
    xs.flatMap (fun _ => ones k) = ones (xs.length * k) := by
  induction xs with
  | nil => simp [ones]
  | cons _ xs ih =>
    rw [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    simp only [ones, ← List.replicate_add]

lemma onesPow_eq_ones (k : ℕ) (xs : Bits) : onesPow k xs = ones (xs.length ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [onesPow, ih, flatMap_ones, pow_succ']

lemma onesBudget_eq_ones (b : Budget) (u : Bits) : onesBudget b u = ones (b.atSize u.length) := by
  simp only [onesBudget, onesPow_eq_ones, List.length_cons, flatMap_ones, List.length_replicate, Budget.atSize]

lemma onesM_eq_ones (d : Budget) (u : Bits) : onesM d u = ones (u.length * d.atSize u.length) := by
  simp only [onesM, onesBudget_eq_ones, flatMap_ones]

lemma onesM_length (d : Budget) (u : Bits) : (onesM d u).length = u.length * d.atSize u.length := by
  rw [onesM_eq_ones, ones, List.length_replicate]

lemma isPolyTime_onesPow (k : ℕ) : IsPolyTime (onesPow k) := by
  induction k with
  | zero => exact isPolyTime_const [true]
  | succ k ih =>
    exact isPolyTime_flatMapCtx isPolyTime_id (isPolyTime_comp isPolyTime_fst ih)

lemma isPolyTime_onesBudget (b : Budget) : IsPolyTime (onesBudget b) :=
  isPolyTime_flatMapCtx (isPolyTime_const (List.replicate b.scale true))
    (isPolyTime_comp
      (combineP (isPolyTime_const true) isPolyTime_fst isPolyTime_cons)
      (isPolyTime_onesPow b.degree))

lemma isPolyTime_onesM (d : Budget) : IsPolyTime (onesM d) :=
  isPolyTime_flatMapCtx isPolyTime_id (isPolyTime_comp isPolyTime_fst (isPolyTime_onesBudget d))

def isEqTrue (w : Bits) : Bool :=
  decide (w.length = 1) && w.headD false

lemma isEqTrue_eq_decide (w : Bits) : isEqTrue w = decide (w = [true]) := by
  cases w with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => cases a <;> rfl
    | cons b rest' => simp [isEqTrue]

lemma isPolyTime_isEqTrue : IsPolyTime isEqTrue :=
  combineP (combineP isPolyTime_listLength (isPolyTime_const 1) isPolyTime_eqNat)
    (isPolyTime_headD false) isPolyTime_and

def countBool (xs : List Bool) : ℕ :=
  xs.foldl (fun acc b => if b then acc + 1 else acc) 0

lemma countBool_eq_countP (xs : List Bool) : countBool xs = xs.countP id := by
  have hgen : ∀ (l : List Bool) (acc : ℕ),
      l.foldl (fun a b => if b then a + 1 else a) acc = acc + l.countP id := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b l ih =>
      intro acc
      simp only [List.foldl_cons, List.countP_cons, id_eq]
      cases b
      · simp [ih]
      · simp [ih]; omega
  simpa [countBool] using hgen xs 0

lemma countBool_fin_eq_card {m : ℕ} (P : Fin m → Bool) :
    countBool ((List.range m).map (fun i => if hi : i < m then P ⟨i, hi⟩ else false)) =
      (Finset.univ.filter (fun i : Fin m => P i = true)).card := by
  rw [countBool_eq_countP, List.countP_map]
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      (List.range k).countP (fun i => id (if hi : i < m then P ⟨i, hi⟩ else false)) =
        (Finset.univ.filter (fun i : Fin m => i.val < k ∧ P i = true)).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ih (by omega)]
      have hsplit : Finset.univ.filter (fun i : Fin m => i.val < k + 1 ∧ P i = true) =
          Finset.univ.filter (fun i : Fin m => i.val < k ∧ P i = true) ∪
          (if P ⟨k, hk⟩ = true then {⟨k, hk⟩} else ∅) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hjk : j.val < k
        · constructor
          · intro h; exact Or.inl ⟨hjk, h.2⟩
          · intro h; rcases h with h1 | h2
            · exact ⟨by omega, h1.2⟩
            · split_ifs at h2 with hp
              · rw [Finset.mem_singleton] at h2; have := congrArg Fin.val h2; dsimp only at this; omega
              · simp at h2
        · constructor
          · intro ⟨hlt, hp⟩
            have hjEq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
            subst hjEq; right; simp [hp]
          · intro h; rcases h with h1 | h2
            · omega
            · split_ifs at h2 with hp
              · rw [Finset.mem_singleton] at h2
                rw [h2]; exact ⟨by dsimp only; omega, hp⟩
              · simp at h2
      rw [hsplit, Finset.card_union_of_disjoint]
      · dsimp only [id_eq]
        have hkLt : k < m := by omega
        simp only [dif_pos hkLt]
        cases hP : P ⟨k, hkLt⟩ <;> simp
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
        split_ifs at hj2 with hp
        · rw [Finset.mem_singleton] at hj2; have := congrArg Fin.val hj2; dsimp only at this; omega
        · simp at hj2
  have hfull := hgen m le_rfl
  have heq : Finset.univ.filter (fun i : Fin m => i.val < m ∧ P i = true) =
      Finset.univ.filter (fun i : Fin m => P i = true) := by
    ext i; simp
  rwa [heq] at hfull

lemma isPolyTime_countBool : IsPolyTime countBool := by
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × Bool => if q.2 then q.1.2 + 1 else q.1.2) :=
    isPolyTime_ite isPolyTime_snd
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) (isPolyTime_const 1) isPolyTime_addNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  let Pbound : Polynomial ℕ := Polynomial.X + Polynomial.C 1
  have hBound : ∀ (u : Bool) (done rem : Bits),
      (bitEncode (done.foldl (fun acc b => if b then acc + 1 else acc) 0)).length ≤
        Pbound.eval (bitEncode (u, done ++ rem)).length := by
    intro u done rem
    have hLe : done.foldl (fun acc b => if b then acc + 1 else acc) 0 ≤ done.length := by
      rw [show done.foldl (fun acc b => if b then acc + 1 else acc) 0 = countBool done from rfl,
        countBool_eq_countP]
      exact List.countP_le_length
    have hNat : (bitEncode (done.foldl (fun acc b => if b then acc + 1 else acc) 0)).length ≤ done.length :=
      le_trans (encodeNat_length_le_of_lt_two_pow _ _ Nat.lt_two_pow_self) hLe
    have hDoneLe : done.length ≤ (bitEncode (u, done ++ rem)).length := by
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len, List.length_append]; omega
    simp only [Pbound, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hFold := isPolyTime_foldlCtx (isPolyTime_const 0) hStep Pbound hBound
  exact combineP (isPolyTime_const false) isPolyTime_id hFold

def extractCopyTr (tr : Bits) (s : ℕ) : Bits :=
  packList ((unpackList tr).map (fun e => (unpackList e)[s]?.getD []))

def zipManyTr (tIdx : List ℕ) (trs : List Bits) : Bits :=
  let hs := trs.map unpackList
  packList (tIdx.map (fun t => packList (hs.map (fun h => h[t]?.getD []))))

lemma isPolyTime_extractCopyTr : IsPolyTime (fun p : Bits × ℕ => extractCopyTr p.1 p.2) := by
  have hRows : IsPolyTime (fun p : Bits × ℕ => unpackList p.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_unpackList
  have hItem : IsPolyTime (fun q : (Bits × ℕ) × Bits => (unpackList q.2)[q.1.2]?.getD []) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_unpackList)
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd) (isPolyTime_listGetD [])
  exact isPolyTime_comp
    (f := fun p : Bits × ℕ => (unpackList p.1).map (fun e => (unpackList e)[p.2]?.getD []))
    (g := packList)
    (isPolyTime_mapCtx hRows hItem) isPolyTime_packList

lemma isPolyTime_zipManyTr : IsPolyTime (fun p : List ℕ × List Bits => zipManyTr p.1 p.2) := by
  have hHs : IsPolyTime (fun p : List ℕ × List Bits => p.2.map unpackList) :=
    isPolyTime_comp isPolyTime_snd (isPolyTime_map isPolyTime_unpackList)
  have hRow : IsPolyTime (fun q : (List ℕ × List Bits) × ℕ =>
      packList ((q.1.2.map unpackList).map (fun h => h[q.2]?.getD []))) :=
    isPolyTime_comp
      (f := fun q : (List ℕ × List Bits) × ℕ => (q.1.2.map unpackList).map (fun h => h[q.2]?.getD []))
      (g := packList)
      (isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst hHs)
        (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) (isPolyTime_listGetD [])))
      isPolyTime_packList
  exact isPolyTime_comp
    (f := fun p : List ℕ × List Bits =>
      p.1.map (fun t => packList ((p.2.map unpackList).map (fun h => h[t]?.getD []))))
    (g := packList)
    (isPolyTime_mapCtx isPolyTime_fst hRow) isPolyTime_packList

def rowOf (M : ℕ) (hs : ℕ → List Bits) (t : ℕ) : Bits :=
  pack ((List.range M).map (fun s => (hs s)[t]?.getD []))

def matHist (M T : ℕ) (hs : ℕ → List Bits) : List Bits :=
  (List.range T).map (rowOf M hs)

lemma extractCopyTr_matHist (M T : ℕ) (hs : ℕ → List Bits) (s : ℕ) (hsM : s < M)
    (hLen : (hs s).length = T) :
    extractCopyTr (pack (matHist M T hs)) s = pack (hs s) := by
  unfold extractCopyTr
  rw [unpackList_pack, packList_eq]
  congr 1
  apply List.ext_getElem
  · simp [matHist, hLen]
  · intro t ht1 ht2
    simp only [matHist, List.length_map, List.length_range] at ht1
    simp only [matHist, List.getElem_map, List.getElem_range, rowOf, unpackList_pack]
    rw [List.getElem?_eq_getElem (by simp [hsM]), List.getElem_map, List.getElem_range,
      Option.getD_some, List.getElem?_eq_getElem (by omega), Option.getD_some]

lemma zipManyTr_eq_matHist (M T : ℕ) (hs : ℕ → List Bits) :
    zipManyTr (List.range T) ((List.range M).map (fun s => pack (hs s))) =
      pack (matHist M T hs) := by
  unfold zipManyTr
  rw [packList_eq]
  congr 1
  apply List.ext_getElem
  · simp [matHist]
  · intro t ht1 ht2
    simp only [List.length_map, List.length_range] at ht1
    simp only [matHist, List.getElem_map, List.getElem_range, rowOf, packList_eq, List.map_map]
    congr 1
    apply List.ext_getElem
    · simp
    · intro s hs1 hs2
      simp only [List.length_map, List.length_range] at hs1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, unpackList_pack]

lemma pack_map_range_length (M : ℕ) (g : ℕ → Bits) :
    (pack ((List.range M).map g)).length = ∑ s ∈ Finset.range M, (2 * (g s).length + 1) := by
  induction M with
  | zero => simp [pack]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, pack_append, List.length_append,
      ih, Finset.sum_range_succ, pack_singleton]
    simp only [ones, List.length_append, List.length_replicate, List.length_cons]
    omega

lemma pack_matHist_length (M T : ℕ) (hs : ℕ → List Bits) (hLen : ∀ s < M, (hs s).length = T) :
    (pack (matHist M T hs)).length = 2 * (∑ s ∈ Finset.range M, (pack (hs s)).length) + T := by
  have hgen : ∀ k : ℕ, (∀ s < M, k ≤ (hs s).length) →
      (pack (matHist M k hs)).length = 2 * (∑ s ∈ Finset.range M, (pack ((hs s).take k)).length) + k := by
    intro k
    induction k with
    | zero => intro _; simp [matHist, pack]
    | succ k ih =>
      intro hk
      have hprev := ih (fun s hsM => by have := hk s hsM; omega)
      have hApp : matHist M (k + 1) hs = matHist M k hs ++ [rowOf M hs k] := by
        simp [matHist, List.range_succ]
      rw [hApp, pack_append, List.length_append, hprev, pack_singleton]
      simp only [ones, List.length_append, List.length_replicate, List.length_cons]
      have hRowLen : (rowOf M hs k).length = ∑ s ∈ Finset.range M, (2 * ((hs s)[k]?.getD []).length + 1) :=
        pack_map_range_length M (fun s => (hs s)[k]?.getD [])
      have hTakeStep : ∀ s ∈ Finset.range M,
          (pack ((hs s).take (k + 1))).length =
            (pack ((hs s).take k)).length + (2 * ((hs s)[k]?.getD []).length + 1) := by
        intro s hsM
        have hsLt : k < (hs s).length := by have := hk s (Finset.mem_range.mp hsM); omega
        rw [List.take_succ_eq_append_getElem hsLt, pack_append, List.length_append, pack_singleton,
          List.getElem?_eq_getElem hsLt, Option.getD_some]
        simp only [ones, List.length_append, List.length_replicate, List.length_cons]
        omega
      rw [Finset.sum_congr rfl hTakeStep, Finset.sum_add_distrib, ← hRowLen]
      omega
  have hT := hgen T (fun s hsM => (hLen s hsM).ge)
  rw [hT]
  congr 2
  apply Finset.sum_congr rfl
  intro s hsM
  rw [← hLen s (Finset.mem_range.mp hsM), List.take_length]

/-! ### 3G. `uniformMeanVec`, Binomial Count Distribution, and Slot Replacement -/

noncomputable def uniformMeanVec (M c : ℕ) (F : (Fin M → Bits) → ℝ) : ℝ :=
  (∑ xs : Fin M → Fin c → Bool, F (fun s => List.ofFn (xs s))) / ((2 : ℝ) ^ c) ^ M

lemma uniformMeanVec_congr (M c : ℕ) {F G : (Fin M → Bits) → ℝ}
    (h : ∀ xs : Fin M → Fin c → Bool, F (fun s => List.ofFn (xs s)) = G (fun s => List.ofFn (xs s))) :
    uniformMeanVec M c F = uniformMeanVec M c G := by
  unfold uniformMeanVec
  rw [Finset.sum_congr rfl (fun xs _ => h xs)]

lemma uniformMeanVec_comm (M₁ c₁ M₂ c₂ : ℕ) (F : (Fin M₁ → Bits) → (Fin M₂ → Bits) → ℝ) :
    uniformMeanVec M₁ c₁ (fun xs => uniformMeanVec M₂ c₂ (fun ys => F xs ys)) =
      uniformMeanVec M₂ c₂ (fun ys => uniformMeanVec M₁ c₁ (fun xs => F xs ys)) := by
  unfold uniformMeanVec
  simp only [← Finset.sum_div, div_div, mul_comm (((2 : ℝ) ^ c₂) ^ M₂) (((2 : ℝ) ^ c₁) ^ M₁)]
  rw [Finset.sum_comm]

lemma uniformMean_comm_vec (c M c' : ℕ) (F : Bits → (Fin M → Bits) → ℝ) :
    uniformMean c (fun u => uniformMeanVec M c' (fun xs => F u xs)) =
      uniformMeanVec M c' (fun xs => uniformMean c (fun u => F u xs)) := by
  unfold uniformMean uniformMeanVec
  simp only [← Finset.sum_div, div_div, mul_comm (((2 : ℝ) ^ c') ^ M) ((2 : ℝ) ^ c)]
  rw [Finset.sum_comm]

lemma uniformMean_mul_eq_vec (M c : ℕ) (F : (Fin M → Bits) → ℝ) :
    uniformMean (M * c) (fun r => F (fun s => (r.drop (s.val * c)).take c)) =
      uniformMeanVec M c F := by
  by_cases hc : c = 0
  · subst hc
    unfold uniformMean uniformMeanVec
    have h0 : M * 0 = 0 := Nat.mul_zero M
    rw [h0]
    let e0 : (Fin 0 → Bool) ≃ (Fin M → Fin 0 → Bool) :=
      { toFun := fun _ _ j => Fin.elim0 j
        invFun := fun _ j => Fin.elim0 j
        left_inv := fun x => by funext j; exact Fin.elim0 j
        right_inv := fun y => by funext s j; exact Fin.elim0 j }
    have hsum := Fintype.sum_equiv e0
      (fun x => F (fun s => ((List.ofFn x).drop (s.val * 0)).take 0))
      (fun xs => F (fun s => List.ofFn (xs s)))
      (fun _ => rfl)
    rw [hsum]
    simp
  · have hcPos : 0 < c := Nat.pos_of_ne_zero hc
    let e : (Fin (M * c) → Bool) ≃ (Fin M → Fin c → Bool) :=
      { toFun := fun x s k => x ⟨s.val * c + k.val, by
          have h1 : s.val * c + k.val < (s.val + 1) * c := by rw [Nat.succ_mul]; omega
          have h2 : (s.val + 1) * c ≤ M * c := Nat.mul_le_mul_right c (by omega)
          omega⟩
        invFun := fun xs idx => xs ⟨idx.val / c, Nat.div_lt_of_lt_mul
          (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm M c))⟩
          ⟨idx.val % c, Nat.mod_lt _ hcPos⟩
        left_inv := fun x => by
          funext idx
          dsimp only
          congr 1
          apply Fin.ext
          dsimp only
          have := Nat.div_add_mod idx.val c
          rw [Nat.mul_comm]
          omega
        right_inv := fun xs => by
          funext s k
          have hdiv : (s.val * c + k.val) / c = s.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hcPos, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
          have hmod : (s.val * c + k.val) % c = k.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
          exact congrArg₂ xs (Fin.ext hdiv) (Fin.ext hmod) }
    have hSlice : ∀ (x : Fin (M * c) → Bool) (s : Fin M),
        ((List.ofFn x).drop (s.val * c)).take c = List.ofFn (e x s) := by
      intro x s
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_ofFn]
        have h1 : s.val * c + c ≤ M * c := by
          have := Nat.mul_le_mul_right c (show s.val + 1 ≤ M by omega)
          rw [Nat.succ_mul] at this; exact this
        omega
      · intro k hk1 hk2
        simp only [List.length_ofFn] at hk2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, e]
        rfl
    unfold uniformMean uniformMeanVec
    have hsum := Fintype.sum_equiv e
      (fun x => F (fun s => ((List.ofFn x).drop (s.val * c)).take c))
      (fun xs => F (fun s => List.ofFn (xs s)))
      (fun x => by congr 1; funext s; exact hSlice x s)
    rw [hsum, mul_comm M c, pow_mul]

lemma uniformMeanVec_snoc (m c : ℕ) (F : (Fin (m + 1) → Bits) → ℝ) :
    uniformMeanVec (m + 1) c F =
      uniformMeanVec m c (fun pref => uniformMean c (fun last => F (Fin.snoc pref last))) := by
  let e : (Fin (m + 1) → Fin c → Bool) ≃ (Fin m → Fin c → Bool) × (Fin c → Bool) :=
    { toFun := fun xs => (fun i => xs i.castSucc, xs (Fin.last m))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun xs => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc]
      right_inv := fun ⟨pref, last⟩ => by
        apply Prod.ext
        · funext i; simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last] }
  have hSnoc : ∀ (xs : Fin (m + 1) → Fin c → Bool),
      (fun s : Fin (m + 1) => List.ofFn (xs s)) =
        Fin.snoc (fun i : Fin m => List.ofFn ((e xs).1 i)) (List.ofFn (e xs).2) := by
    intro xs
    funext s
    refine Fin.lastCases ?_ ?_ s
    · simp [e, Fin.snoc_last]
    · intro j; simp [e, Fin.snoc_castSucc]
  unfold uniformMeanVec uniformMean
  have hsum := Fintype.sum_equiv e
    (fun xs => F (fun s => List.ofFn (xs s)))
    (fun p => F (Fin.snoc (fun i => List.ofFn (p.1 i)) (List.ofFn p.2)))
    (fun xs => by rw [hSnoc xs])
  rw [hsum, Fintype.sum_prod_type, pow_succ, mul_comm (((2 : ℝ) ^ c) ^ m), ← div_div, Finset.sum_div]

lemma uniformMean_bern_step (c : ℕ) (P : Bits → Bits → Bool) (v0 v1 : ℝ) :
    let α := uniformMean c (fun a => uniformMean c (fun b => if P a b then (1 : ℝ) else 0))
    uniformMean c (fun a => uniformMean c (fun b => if P a b then v1 else v0)) =
      α * v1 + (1 - α) * v0 := by
  intro α
  have hpt : ∀ a b : Bits,
      (if P a b then v1 else v0) =
        (if P a b then (1 : ℝ) else 0) * v1 + (1 - (if P a b then (1 : ℝ) else 0)) * v0 := by
    intro a b; cases P a b <;> simp
  have h1 : uniformMean c (fun a => uniformMean c (fun b => if P a b then v1 else v0)) =
      uniformMean c (fun a => uniformMean c (fun b =>
        (if P a b then (1 : ℝ) else 0) * v1 + (1 - (if P a b then (1 : ℝ) else 0)) * v0)) := by
    apply uniformMean_congr; intro a; apply uniformMean_congr; intro b; exact hpt ..
  rw [h1]
  have hlin : ∀ (f g : Bits → ℝ),
      uniformMean c (fun x => f x + g x) = uniformMean c f + uniformMean c g := by
    intro f g; unfold uniformMean; rw [Finset.sum_add_distrib, add_div]
  have hsub : ∀ (f g : Bits → ℝ),
      uniformMean c (fun x => f x - g x) = uniformMean c f - uniformMean c g := by
    intro f g; unfold uniformMean; rw [Finset.sum_sub_distrib, sub_div]
  have hmul : ∀ (f : Bits → ℝ) (k : ℝ),
      uniformMean c (fun x => f x * k) = uniformMean c f * k := by
    intro f k; unfold uniformMean; rw [← Finset.sum_mul, mul_div_right_comm]
  simp only [hlin, hmul, hsub, uniformMean_const]
  rfl

lemma card_filter_snoc {m : ℕ} (P : Bits → Bits → Bool)
    (as bs : Fin m → Bits) (a b : Bits) :
    (Finset.univ.filter (fun s : Fin (m + 1) =>
        P (Fin.snoc (α := fun _ => Bits) as a s) (Fin.snoc (α := fun _ => Bits) bs b s) = true)).card =
      (Finset.univ.filter (fun s : Fin m => P (as s) (bs s) = true)).card + if P a b then 1 else 0 := by
  let S0 := (Finset.univ.filter (fun s : Fin m => P (as s) (bs s) = true)).map Fin.castSuccEmb
  let S1 : Finset (Fin (m + 1)) := if P a b = true then {Fin.last m} else ∅
  have hEq : Finset.univ.filter (fun s : Fin (m + 1) =>
        P (Fin.snoc (α := fun _ => Bits) as a s) (Fin.snoc (α := fun _ => Bits) bs b s) = true) =
      S0 ∪ S1 := by
    ext s
    refine Fin.lastCases ?_ ?_ s
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last, Finset.mem_union,
        S0, Finset.mem_map, Fin.castSuccEmb_apply, S1]
      have hne : ∀ j : Fin m, j.castSucc ≠ Fin.last m := fun j => Fin.castSucc_ne_last j
      simp only [hne, and_false, exists_false, false_or]
      cases hP : P a b <;> simp
    · intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc, Finset.mem_union,
        S0, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, S1]
      have hne : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
      cases hP : P a b <;> simp [hne]
  have hDisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro s hs0 hs1
    simp only [S0, Finset.mem_map, Fin.castSuccEmb_apply] at hs0
    obtain ⟨j, _, rfl⟩ := hs0
    simp only [S1] at hs1
    split_ifs at hs1
    · rw [Finset.mem_singleton] at hs1
      exact Fin.castSucc_ne_last j hs1
    · simp at hs1
  rw [hEq, Finset.card_union_of_disjoint hDisj]
  simp only [S0, Finset.card_map, S1]
  cases P a b <;> simp

lemma uniformMeanVec_binom (m c : ℕ) (P : Bits → Bits → Bool) (G : ℕ → ℝ) :
    let α := uniformMean c (fun a => uniformMean c (fun b => if P a b then (1 : ℝ) else 0))
    uniformMeanVec m c (fun as => uniformMeanVec m c (fun bs =>
        G ((Finset.univ.filter (fun s : Fin m => P (as s) (bs s) = true)).card))) =
      ∑ i ∈ Finset.range (m + 1), α ^ i * (1 - α) ^ (m - i) * (m.choose i : ℝ) * G i := by
  intro α
  induction m generalizing G with
  | zero =>
    unfold uniformMeanVec
    simp
  | succ m ih =>
    rw [uniformMeanVec_snoc]
    have hStep1 :
        uniformMeanVec m c (fun aP => uniformMean c (fun aL =>
          uniformMeanVec (m + 1) c (fun bs =>
            G ((Finset.univ.filter (fun s : Fin (m + 1) => P (Fin.snoc (α := fun _ => Bits) aP aL s) (bs s) = true)).card)))) =
        uniformMeanVec m c (fun aP => uniformMeanVec m c (fun bP =>
          uniformMean c (fun aL => uniformMean c (fun bL =>
            G ((Finset.univ.filter (fun s : Fin m => P (aP s) (bP s) = true)).card +
               if P aL bL then 1 else 0))))) := by
      apply uniformMeanVec_congr; intro aP
      have hSn : (fun aL : Bits => uniformMeanVec (m + 1) c (fun bs =>
          G ((Finset.univ.filter (fun s : Fin (m + 1) =>
            P (Fin.snoc (α := fun _ => Bits) (fun i => List.ofFn (aP i)) aL s) (bs s) = true)).card))) =
          (fun aL : Bits => uniformMeanVec m c (fun bP => uniformMean c (fun bL =>
            G ((Finset.univ.filter (fun s : Fin m => P (List.ofFn (aP s)) (bP s) = true)).card +
               if P aL bL then 1 else 0)))) := by
        funext aL
        rw [uniformMeanVec_snoc]
        apply uniformMeanVec_congr; intro bP
        apply uniformMean_congr; intro bL
        exact congrArg G (card_filter_snoc P (fun i => List.ofFn (aP i)) (fun i => List.ofFn (bP i)) aL (List.ofFn bL))
      rw [hSn, uniformMean_comm_vec]
    rw [hStep1]
    have hStep2 :
        uniformMeanVec m c (fun aP => uniformMeanVec m c (fun bP =>
          uniformMean c (fun aL => uniformMean c (fun bL =>
            G ((Finset.univ.filter (fun s : Fin m => P (aP s) (bP s) = true)).card +
               if P aL bL then 1 else 0))))) =
        uniformMeanVec m c (fun aP => uniformMeanVec m c (fun bP =>
          let k := (Finset.univ.filter (fun s : Fin m => P (aP s) (bP s) = true)).card
          α * G (k + 1) + (1 - α) * G k)) := by
      apply uniformMeanVec_congr; intro aP
      apply uniformMeanVec_congr; intro bP
      let k := (Finset.univ.filter (fun s : Fin m => P (List.ofFn (aP s)) (List.ofFn (bP s)) = true)).card
      have hIf : (fun aL : Bits => uniformMean c (fun bL => G (k + if P aL bL then 1 else 0))) =
          (fun aL : Bits => uniformMean c (fun bL => if P aL bL then G (k + 1) else G k)) := by
        funext aL; apply uniformMean_congr; intro bL; cases P aL (List.ofFn bL) <;> simp
      rw [hIf]
      exact uniformMean_bern_step c P (G k) (G (k + 1))
    rw [hStep2, ih (fun k => α * G (k + 1) + (1 - α) * G k)]
    have hDist :
        (∑ i ∈ Finset.range (m + 1),
          α ^ i * (1 - α) ^ (m - i) * (m.choose i : ℝ) * (α * G (i + 1) + (1 - α) * G i)) =
        (∑ i ∈ Finset.range (m + 1), α ^ i * (1 - α) ^ (m - i) * (m.choose i : ℝ) * (α * G (i + 1))) +
        (∑ i ∈ Finset.range (m + 1), α ^ i * (1 - α) ^ (m - i) * (m.choose i : ℝ) * ((1 - α) * G i)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hDist, Finset.sum_range_succ (fun i => α ^ i * (1 - α) ^ (m - i) * (m.choose i : ℝ) * (α * G (i + 1))),
      Finset.sum_range_succ' (fun i => α ^ i * (1 - α) ^ (m - i) * (m.choose i : ℝ) * ((1 - α) * G i))]
    rw [Finset.sum_range_succ (fun i => α ^ i * (1 - α) ^ (m + 1 - i) * ((m + 1).choose i : ℝ) * G i),
      Finset.sum_range_succ' (fun i => α ^ i * (1 - α) ^ (m + 1 - i) * ((m + 1).choose i : ℝ) * G i)]
    have hTop : α ^ m * (1 - α) ^ (m - m) * (m.choose m : ℝ) * (α * G (m + 1)) =
        α ^ (m + 1) * (1 - α) ^ (m + 1 - (m + 1)) * ((m + 1).choose (m + 1) : ℝ) * G (m + 1) := by
      simp [pow_succ]; ring
    have hBot : α ^ 0 * (1 - α) ^ (m - 0) * (m.choose 0 : ℝ) * ((1 - α) * G 0) =
        α ^ 0 * (1 - α) ^ (m + 1 - 0) * ((m + 1).choose 0 : ℝ) * G 0 := by
      simp [pow_succ]; ring
    have hMid :
        (∑ i ∈ Finset.range m, α ^ i * (1 - α) ^ (m - i) * (m.choose i : ℝ) * (α * G (i + 1))) +
        (∑ i ∈ Finset.range m, α ^ (i + 1) * (1 - α) ^ (m - (i + 1)) * (m.choose (i + 1) : ℝ) * ((1 - α) * G (i + 1))) =
        ∑ i ∈ Finset.range m,
          α ^ (i + 1) * (1 - α) ^ (m + 1 - (i + 1)) * ((m + 1).choose (i + 1) : ℝ) * G (i + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      have hsub1 : m - i = (m - (i + 1)) + 1 := by omega
      have hsub2 : m + 1 - (i + 1) = (m - (i + 1)) + 1 := by omega
      rw [hsub1, hsub2, Nat.choose_succ_succ m i]
      push_cast
      rw [pow_succ α i, pow_succ (1 - α) (m - (i + 1))]
      ring
    linarith

lemma uniformMeanVec_replace_slot (M c : ℕ) (slot : Fin M) (G : (Fin M → Bits) → ℝ) :
    uniformMean c (fun u => uniformMeanVec M c (fun xs => G (Function.update xs slot u))) =
      uniformMeanVec M c G := by
  let e : (Fin c → Bool) × (Fin M → Fin c → Bool) ≃ (Fin c → Bool) × (Fin M → Fin c → Bool) :=
    { toFun := fun p => (p.2 slot, Function.update p.2 slot p.1)
      invFun := fun p => (p.2 slot, Function.update p.2 slot p.1)
      left_inv := fun ⟨u, xs⟩ => by
        apply Prod.ext
        · simp
        · funext s
          by_cases h : s = slot
          · subst h; simp
          · simp [h]
      right_inv := fun ⟨u, xs⟩ => by
        apply Prod.ext
        · simp
        · funext s
          by_cases h : s = slot
          · subst h; simp
          · simp [h] }
  have hUpd : ∀ (u : Fin c → Bool) (xs : Fin M → Fin c → Bool),
      Function.update (fun s => List.ofFn (xs s)) slot (List.ofFn u) =
        fun s => List.ofFn ((e (u, xs)).2 s) := by
    intro u xs
    funext s
    by_cases h : s = slot
    · subst h; simp [e]
    · simp [e, h]
  unfold uniformMean uniformMeanVec
  rw [← Finset.sum_div, div_div, ← Fintype.sum_prod_type']
  have hsum := Fintype.sum_equiv e
    (fun p => G (Function.update (fun s => List.ofFn (p.2 s)) slot (List.ofFn p.1)))
    (fun p => G (fun s => List.ofFn (p.2 s)))
    (fun ⟨u, xs⟩ => by rw [hUpd u xs])
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm (((2 : ℝ) ^ c) ^ M), mul_div_mul_left _ _ (by positivity)]

/-! ### 3H. Lockstep `2m`-Copy Protocol `makeProtocolM` and Efficiency/Correctness -/

def budgetMul (b₁ b₂ : Budget) : Budget :=
  ⟨b₁.scale * b₂.scale, b₁.degree + b₂.degree⟩

lemma budgetMul_eq (b₁ b₂ : Budget) (n : ℕ) :
    b₁.atSize n * b₂.atSize n = (budgetMul b₁ b₂).atSize n := by
  simp only [budgetMul, Budget.atSize, pow_add]; ring

lemma flatten_ofFn_length {M c : ℕ} (as : Fin M → Bits) (hLen : ∀ s, (as s).length = c) :
    (List.ofFn as).flatten.length = M * c := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hLen 0,
      ih (fun s => as s.succ) (fun s => hLen s.succ), Nat.succ_mul]
    omega

lemma flatten_ofFn_eq_ofFn {M c : ℕ} (r : Bits) (hr : r.length = M * c) :
    (List.ofFn (fun s : Fin M => (r.drop (s.val * c)).take c)).flatten = r := by
  induction M generalizing r with
  | zero =>
    simp only [Nat.zero_mul] at hr
    cases r with
    | nil => simp
    | cons _ _ => simp at hr
  | succ M ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ]
    have hDrop : ∀ s : Fin M, (r.drop ((s.val + 1) * c)).take c = ((r.drop c).drop (s.val * c)).take c := by
      intro s
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
    simp only [hDrop]
    have hrDrop : (r.drop c).length = M * c := by
      rw [List.length_drop, hr, Nat.succ_mul]; omega
    rw [ih (r.drop c) hrDrop, List.take_append_drop]

lemma flatten_ofFn_slice {M c : ℕ} (as : Fin M → Bits) (hLen : ∀ s, (as s).length = c) (s : Fin M) :
    (List.range c).map (fun k => (List.ofFn as).flatten[s.val * c + k]?.getD false) = as s := by
  have hDropTake : (((List.ofFn as).flatten).drop (s.val * c)).take c = as s := by
    induction M with
    | zero => exact Fin.elim0 s
    | succ M ih =>
      rw [List.ofFn_succ, List.flatten_cons]
      refine Fin.cases ?_ ?_ s
      · simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero]
        rw [← hLen 0, List.take_left]
      · intro s'
        simp only [Fin.val_succ, Nat.succ_mul]
        rw [Nat.add_comm, ← List.drop_drop]
        have hDropHead : (as 0 ++ (List.ofFn (fun j : Fin M => as j.succ)).flatten).drop c =
            (List.ofFn (fun j : Fin M => as j.succ)).flatten := by
          rw [← hLen 0, List.drop_left]
        rw [hDropHead]
        exact ih (fun j => as j.succ) (fun j => hLen j.succ) s'
  have hTot : (List.ofFn as).flatten.length = M * c := flatten_ofFn_length as hLen
  have hBound : s.val * c + c ≤ (List.ofFn as).flatten.length := by
    rw [hTot]
    have := Nat.mul_le_mul_right c (show s.val + 1 ≤ M by omega)
    rw [Nat.succ_mul] at this; exact this
  rw [sliceRange_shift_eq_drop_take _ (s.val * c) c hBound, hDropTake]

def mSendA (p : Protocol) (fC : Bits → Bits) (d : Budget) (req : Bits) : Bits :=
  let r0 := unpackOne req
  let uOnes := r0.1.map (fun _ => true)
  let r1 := unpackOne r0.2
  let x := r1.1.headD false
  let y := r1.1.tail.headD false
  let r2 := unpackOne r1.2
  let a := r2.1
  let tr := (unpackOne r2.2).1
  let mBits := onesM d uOnes
  let m := mBits.length
  let mIdx2 := List.range (mBits ++ mBits).length
  let cLen := (fC uOnes).length
  let cIdx := List.range cLen
  packList (mIdx2.map (fun s =>
    let xBit := if decide (s < m) then x else y
    let aS := cIdx.map (fun k => a[s * cLen + k]?.getD false)
    let trS := extractCopyTr tr s
    p.sendA (pack4 uOnes [xBit, false] aS trS)))

def mSendB (p : Protocol) (fC : Bits → Bits) (d : Budget) (req : Bits) : Bits :=
  let r0 := unpackOne req
  let uOnes := r0.1.map (fun _ => true)
  let r1 := unpackOne r0.2
  let z := r1.1.headD false
  let r2 := unpackOne r1.2
  let b := r2.1
  let tr := (unpackOne r2.2).1
  let mBits := onesM d uOnes
  let mIdx2 := List.range (mBits ++ mBits).length
  let cLen := (fC uOnes).length
  let cIdx := List.range cLen
  packList (mIdx2.map (fun s =>
    let bS := cIdx.map (fun k => b[s * cLen + k]?.getD false)
    let trS := extractCopyTr tr s
    p.sendB (pack4 uOnes [z] bS trS)))

def mFinishB (p : Protocol) (fC : Bits → Bits) (d : Budget) (req : Bits) : Bits :=
  let r0 := unpackOne req
  let uOnes := r0.1.map (fun _ => true)
  let r1 := unpackOne r0.2
  let z := r1.1.headD false
  let r2 := unpackOne r1.2
  let b := r2.1
  let tr := (unpackOne r2.2).1
  let mBits := onesM d uOnes
  let m := mBits.length
  let mIdx := List.range m
  let cLen := (fC uOnes).length
  let cIdx := List.range cLen
  let iCnt := countBool (mIdx.map (fun s =>
    let bS := cIdx.map (fun k => b[s * cLen + k]?.getD false)
    let trS := extractCopyTr tr s
    isEqTrue (p.finishB (pack4 uOnes [z] bS trS))))
  let jCnt := countBool (mIdx.map (fun s =>
    let bS := cIdx.map (fun k => b[(m + s) * cLen + k]?.getD false)
    let trS := extractCopyTr tr (m + s)
    isEqTrue (p.finishB (pack4 uOnes [z] bS trS))))
  [decide (jCnt < iCnt)]

lemma isPolyTime_ltNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 + 1 ≤ p.2)) :=
    combineP (combineP isPolyTime_fst (isPolyTime_const 1) isPolyTime_addNat) isPolyTime_snd isPolyTime_leNat
  have heq : (fun p : ℕ × ℕ => decide (p.1 + 1 ≤ p.2)) = (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
    funext ⟨a, b⟩; apply Bool.eq_iff_iff.mpr; simp
  exact heq ▸ h1

lemma isPolyTime_mSendA {p : Protocol} {fC : Bits → Bits}
    (hSA : IsPolyTime p.sendA) (hfC : IsPolyTime fC) (d : Budget) :
    IsPolyTime (mSendA p fC d) := by
  have hR0 := isPolyTime_unpackOne
  have hU : IsPolyTime (fun req : Bits => (unpackOne req).1.map (fun _ => true)) :=
    isPolyTime_comp (isPolyTime_comp hR0 isPolyTime_fst) (isPolyTime_map (isPolyTime_const true))
  have hR1 := isPolyTime_comp (isPolyTime_comp hR0 isPolyTime_snd) isPolyTime_unpackOne
  have hX : IsPolyTime (fun req : Bits => (unpackOne (unpackOne req).2).1.headD false) :=
    isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_fst) (isPolyTime_headD false)
  have hY : IsPolyTime (fun req : Bits => (unpackOne (unpackOne req).2).1.tail.headD false) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_fst) isPolyTime_tail) (isPolyTime_headD false)
  have hR2 := isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_snd) isPolyTime_unpackOne
  have hA := isPolyTime_comp hR2 isPolyTime_fst
  have hTr := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hR2 isPolyTime_snd) isPolyTime_unpackOne) isPolyTime_fst
  have hMBits := isPolyTime_comp hU (isPolyTime_onesM d)
  have hM := isPolyTime_comp hMBits isPolyTime_listLength
  have hMIdx2 : IsPolyTime (fun req : Bits =>
      List.range (onesM d ((unpackOne req).1.map (fun _ => true)) ++
        onesM d ((unpackOne req).1.map (fun _ => true))).length) :=
    isPolyTime_comp
      (f := fun req : Bits => onesM d ((unpackOne req).1.map (fun _ => true)) ++
        onesM d ((unpackOne req).1.map (fun _ => true)))
      (g := fun xs : Bits => List.range xs.length)
      (combineP hMBits hMBits isPolyTime_append) isPolyTime_listIndices
  have hCBits := isPolyTime_comp hU hfC
  have hCLen := isPolyTime_comp hCBits isPolyTime_listLength
  have hCIdx : IsPolyTime (fun req : Bits => List.range (fC ((unpackOne req).1.map (fun _ => true))).length) :=
    isPolyTime_comp (f := fun req : Bits => fC ((unpackOne req).1.map (fun _ => true)))
      (g := fun xs : Bits => List.range xs.length) hCBits isPolyTime_listIndices
  let Q := Bits × ℕ
  have hXBit : IsPolyTime (fun q : Q =>
      if decide (q.2 < (onesM d ((unpackOne q.1).1.map (fun _ => true))).length)
      then (unpackOne (unpackOne q.1).2).1.headD false
      else (unpackOne (unpackOne q.1).2).1.tail.headD false) :=
    isPolyTime_ite (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst hM) isPolyTime_ltNat)
      (isPolyTime_comp isPolyTime_fst hX) (isPolyTime_comp isPolyTime_fst hY)
  have hXIn : IsPolyTime (fun q : Q =>
      [if decide (q.2 < (onesM d ((unpackOne q.1).1.map (fun _ => true))).length)
       then (unpackOne (unpackOne q.1).2).1.headD false
       else (unpackOne (unpackOne q.1).2).1.tail.headD false, false]) :=
    combineP hXBit (isPolyTime_const [false]) isPolyTime_cons
  have hAS : IsPolyTime (fun q : Q =>
      (List.range (fC ((unpackOne q.1).1.map (fun _ => true))).length).map
        (fun k => (unpackOne (unpackOne (unpackOne q.1).2).2).1[q.2 * (fC ((unpackOne q.1).1.map (fun _ => true))).length + k]?.getD false)) :=
    isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst hCIdx)
      (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hA)
        (combineP
          (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
            (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hCLen) isPolyTime_mulNat)
          isPolyTime_snd isPolyTime_addNat)
        (isPolyTime_listGetD false))
  have hTrS : IsPolyTime (fun q : Q =>
      extractCopyTr (unpackOne (unpackOne (unpackOne (unpackOne q.1).2).2).2).1 q.2) :=
    isPolyTime_comp (f := fun q : Q => ((unpackOne (unpackOne (unpackOne (unpackOne q.1).2).2).2).1, q.2))
      (g := fun p : Bits × ℕ => extractCopyTr p.1 p.2)
      (isPolyTime_pair
        (isPolyTime_comp (f := Prod.fst) (g := fun req : Bits => (unpackOne (unpackOne (unpackOne (unpackOne req).2).2).2).1)
          isPolyTime_fst hTr)
        isPolyTime_snd) isPolyTime_extractCopyTr
  have hMsg : IsPolyTime (fun q : Q =>
      p.sendA (pack4 ((unpackOne q.1).1.map (fun _ => true))
        [if decide (q.2 < (onesM d ((unpackOne q.1).1.map (fun _ => true))).length)
         then (unpackOne (unpackOne q.1).2).1.headD false
         else (unpackOne (unpackOne q.1).2).1.tail.headD false, false]
        ((List.range (fC ((unpackOne q.1).1.map (fun _ => true))).length).map
          (fun k => (unpackOne (unpackOne (unpackOne q.1).2).2).1[q.2 * (fC ((unpackOne q.1).1.map (fun _ => true))).length + k]?.getD false))
        (extractCopyTr (unpackOne (unpackOne (unpackOne (unpackOne q.1).2).2).2).1 q.2))) :=
    isPolyTime_comp
      (isPolyTime_comp
        (g := fun r : (Bits × Bits) × (Bits × Bits) => pack4 r.1.1 r.1.2 r.2.1 r.2.2)
        (isPolyTime_pair (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hU) hXIn) (isPolyTime_pair hAS hTrS))
        isPolyTime_pack4)
      hSA
  unfold mSendA
  exact isPolyTime_comp (g := packList) (isPolyTime_mapCtx hMIdx2 hMsg) isPolyTime_packList

lemma isPolyTime_mSendB {p : Protocol} {fC : Bits → Bits}
    (hSB : IsPolyTime p.sendB) (hfC : IsPolyTime fC) (d : Budget) :
    IsPolyTime (mSendB p fC d) := by
  have hR0 := isPolyTime_unpackOne
  have hU : IsPolyTime (fun req : Bits => (unpackOne req).1.map (fun _ => true)) :=
    isPolyTime_comp (isPolyTime_comp hR0 isPolyTime_fst) (isPolyTime_map (isPolyTime_const true))
  have hR1 := isPolyTime_comp (isPolyTime_comp hR0 isPolyTime_snd) isPolyTime_unpackOne
  have hZ : IsPolyTime (fun req : Bits => [(unpackOne (unpackOne req).2).1.headD false]) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_fst) (isPolyTime_headD false))
      isPolyTime_singleton
  have hR2 := isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_snd) isPolyTime_unpackOne
  have hB := isPolyTime_comp hR2 isPolyTime_fst
  have hTr := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hR2 isPolyTime_snd) isPolyTime_unpackOne) isPolyTime_fst
  have hMBits := isPolyTime_comp hU (isPolyTime_onesM d)
  have hMIdx2 : IsPolyTime (fun req : Bits =>
      List.range (onesM d ((unpackOne req).1.map (fun _ => true)) ++
        onesM d ((unpackOne req).1.map (fun _ => true))).length) :=
    isPolyTime_comp
      (f := fun req : Bits => onesM d ((unpackOne req).1.map (fun _ => true)) ++
        onesM d ((unpackOne req).1.map (fun _ => true)))
      (g := fun xs : Bits => List.range xs.length)
      (combineP hMBits hMBits isPolyTime_append) isPolyTime_listIndices
  have hCBits := isPolyTime_comp hU hfC
  have hCLen := isPolyTime_comp hCBits isPolyTime_listLength
  have hCIdx : IsPolyTime (fun req : Bits => List.range (fC ((unpackOne req).1.map (fun _ => true))).length) :=
    isPolyTime_comp (f := fun req : Bits => fC ((unpackOne req).1.map (fun _ => true)))
      (g := fun xs : Bits => List.range xs.length) hCBits isPolyTime_listIndices
  let Q := Bits × ℕ
  have hBS : IsPolyTime (fun q : Q =>
      (List.range (fC ((unpackOne q.1).1.map (fun _ => true))).length).map
        (fun k => (unpackOne (unpackOne (unpackOne q.1).2).2).1[q.2 * (fC ((unpackOne q.1).1.map (fun _ => true))).length + k]?.getD false)) :=
    isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst hCIdx)
      (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hB)
        (combineP
          (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
            (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hCLen) isPolyTime_mulNat)
          isPolyTime_snd isPolyTime_addNat)
        (isPolyTime_listGetD false))
  have hTrS : IsPolyTime (fun q : Q =>
      extractCopyTr (unpackOne (unpackOne (unpackOne (unpackOne q.1).2).2).2).1 q.2) :=
    isPolyTime_comp (f := fun q : Q => ((unpackOne (unpackOne (unpackOne (unpackOne q.1).2).2).2).1, q.2))
      (g := fun p : Bits × ℕ => extractCopyTr p.1 p.2)
      (isPolyTime_pair
        (isPolyTime_comp (f := Prod.fst) (g := fun req : Bits => (unpackOne (unpackOne (unpackOne (unpackOne req).2).2).2).1)
          isPolyTime_fst hTr)
        isPolyTime_snd) isPolyTime_extractCopyTr
  have hMsg : IsPolyTime (fun q : Q =>
      p.sendB (pack4 ((unpackOne q.1).1.map (fun _ => true))
        [(unpackOne (unpackOne q.1).2).1.headD false]
        ((List.range (fC ((unpackOne q.1).1.map (fun _ => true))).length).map
          (fun k => (unpackOne (unpackOne (unpackOne q.1).2).2).1[q.2 * (fC ((unpackOne q.1).1.map (fun _ => true))).length + k]?.getD false))
        (extractCopyTr (unpackOne (unpackOne (unpackOne (unpackOne q.1).2).2).2).1 q.2))) :=
    isPolyTime_comp
      (isPolyTime_comp
        (g := fun r : (Bits × Bits) × (Bits × Bits) => pack4 r.1.1 r.1.2 r.2.1 r.2.2)
        (isPolyTime_pair (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hU) (isPolyTime_comp isPolyTime_fst hZ))
          (isPolyTime_pair hBS hTrS))
        isPolyTime_pack4)
      hSB
  unfold mSendB
  exact isPolyTime_comp (g := packList) (isPolyTime_mapCtx hMIdx2 hMsg) isPolyTime_packList

lemma isPolyTime_mFinishB {p : Protocol} {fC : Bits → Bits}
    (hFB : IsPolyTime p.finishB) (hfC : IsPolyTime fC) (d : Budget) :
    IsPolyTime (mFinishB p fC d) := by
  have hR0 := isPolyTime_unpackOne
  have hU : IsPolyTime (fun req : Bits => (unpackOne req).1.map (fun _ => true)) :=
    isPolyTime_comp (isPolyTime_comp hR0 isPolyTime_fst) (isPolyTime_map (isPolyTime_const true))
  have hR1 := isPolyTime_comp (isPolyTime_comp hR0 isPolyTime_snd) isPolyTime_unpackOne
  have hZ : IsPolyTime (fun req : Bits => [(unpackOne (unpackOne req).2).1.headD false]) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_fst) (isPolyTime_headD false))
      isPolyTime_singleton
  have hR2 := isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_snd) isPolyTime_unpackOne
  have hB := isPolyTime_comp hR2 isPolyTime_fst
  have hTr := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hR2 isPolyTime_snd) isPolyTime_unpackOne) isPolyTime_fst
  have hMBits := isPolyTime_comp hU (isPolyTime_onesM d)
  have hM := isPolyTime_comp hMBits isPolyTime_listLength
  have hMIdx : IsPolyTime (fun req : Bits => List.range (onesM d ((unpackOne req).1.map (fun _ => true))).length) :=
    isPolyTime_comp (f := fun req : Bits => onesM d ((unpackOne req).1.map (fun _ => true)))
      (g := fun xs : Bits => List.range xs.length) hMBits isPolyTime_listIndices
  have hCBits := isPolyTime_comp hU hfC
  have hCLen := isPolyTime_comp hCBits isPolyTime_listLength
  have hCIdx : IsPolyTime (fun req : Bits => List.range (fC ((unpackOne req).1.map (fun _ => true))).length) :=
    isPolyTime_comp (f := fun req : Bits => fC ((unpackOne req).1.map (fun _ => true)))
      (g := fun xs : Bits => List.range xs.length) hCBits isPolyTime_listIndices
  let Q := Bits × ℕ
  have hEvalSlot : IsPolyTime (fun q : Q =>
      let bS := (List.range (fC ((unpackOne q.1).1.map (fun _ => true))).length).map
        (fun k => (unpackOne (unpackOne (unpackOne q.1).2).2).1[q.2 * (fC ((unpackOne q.1).1.map (fun _ => true))).length + k]?.getD false)
      let trS := extractCopyTr (unpackOne (unpackOne (unpackOne (unpackOne q.1).2).2).2).1 q.2
      isEqTrue (p.finishB (pack4 ((unpackOne q.1).1.map (fun _ => true))
        [(unpackOne (unpackOne q.1).2).1.headD false] bS trS))) := by
    have hBS := isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst hCIdx)
      (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hB)
        (combineP
          (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
            (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hCLen) isPolyTime_mulNat)
          isPolyTime_snd isPolyTime_addNat)
        (isPolyTime_listGetD false))
    have hTrS := isPolyTime_comp (f := fun q : Q => ((unpackOne (unpackOne (unpackOne (unpackOne q.1).2).2).2).1, q.2))
      (g := fun p : Bits × ℕ => extractCopyTr p.1 p.2)
      (isPolyTime_pair
        (isPolyTime_comp (f := Prod.fst) (g := fun req : Bits => (unpackOne (unpackOne (unpackOne (unpackOne req).2).2).2).1)
          isPolyTime_fst hTr)
        isPolyTime_snd) isPolyTime_extractCopyTr
    exact isPolyTime_comp
      (isPolyTime_comp
        (isPolyTime_comp
          (g := fun r : (Bits × Bits) × (Bits × Bits) => pack4 r.1.1 r.1.2 r.2.1 r.2.2)
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hU) (isPolyTime_comp isPolyTime_fst hZ))
            (isPolyTime_pair hBS hTrS))
          isPolyTime_pack4)
        hFB)
      isPolyTime_isEqTrue
  have hICnt : IsPolyTime (fun req : Bits =>
      countBool ((List.range (onesM d ((unpackOne req).1.map (fun _ => true))).length).map
        (fun s =>
          let bS := (List.range (fC ((unpackOne req).1.map (fun _ => true))).length).map
            (fun k => (unpackOne (unpackOne (unpackOne req).2).2).1[s * (fC ((unpackOne req).1.map (fun _ => true))).length + k]?.getD false)
          let trS := extractCopyTr (unpackOne (unpackOne (unpackOne (unpackOne req).2).2).2).1 s
          isEqTrue (p.finishB (pack4 ((unpackOne req).1.map (fun _ => true))
            [(unpackOne (unpackOne req).2).1.headD false] bS trS))))) :=
    isPolyTime_comp (isPolyTime_mapCtx hMIdx hEvalSlot) isPolyTime_countBool
  have hSlotShift : IsPolyTime (fun q : Q =>
      (q.1, (onesM d ((unpackOne q.1).1.map (fun _ => true))).length + q.2)) :=
    isPolyTime_pair isPolyTime_fst (combineP (isPolyTime_comp isPolyTime_fst hM) isPolyTime_snd isPolyTime_addNat)
  have hJCnt : IsPolyTime (fun req : Bits =>
      countBool ((List.range (onesM d ((unpackOne req).1.map (fun _ => true))).length).map
        (fun s =>
          let m := (onesM d ((unpackOne req).1.map (fun _ => true))).length
          let bS := (List.range (fC ((unpackOne req).1.map (fun _ => true))).length).map
            (fun k => (unpackOne (unpackOne (unpackOne req).2).2).1[(m + s) * (fC ((unpackOne req).1.map (fun _ => true))).length + k]?.getD false)
          let trS := extractCopyTr (unpackOne (unpackOne (unpackOne (unpackOne req).2).2).2).1 (m + s)
          isEqTrue (p.finishB (pack4 ((unpackOne req).1.map (fun _ => true))
            [(unpackOne (unpackOne req).2).1.headD false] bS trS))))) :=
    isPolyTime_comp (isPolyTime_mapCtx hMIdx (isPolyTime_comp hSlotShift hEvalSlot)) isPolyTime_countBool
  unfold mFinishB
  exact isPolyTime_comp (combineP hJCnt hICnt isPolyTime_ltNat) isPolyTime_singleton

def makeProtocolM (p : Protocol) (fC : Bits → Bits) (d : Budget) : Protocol where
  sendA := mSendA p fC d
  sendB := mSendB p fC d
  finishA := fun _ => []
  finishB := mFinishB p fC d
  coins := fun n => (2 * (n * d.atSize n)) * p.coins n
  turns := p.turns
  limit := fun n => 2 * (2 * (n * d.atSize n)) * p.limit n + p.turns n

lemma historyAt_makeProtocolM (p : Protocol) (fC : Bits → Bits) (d : Budget)
    (hfC_eq : ∀ n, fC (ones n) = ones (p.coins n))
    (n : ℕ) (x y z : Bool)
    (as bs : Fin (2 * (n * d.atSize n)) → Bits)
    (hasL : ∀ s, (as s).length = p.coins n) (hbsL : ∀ s, (bs s).length = p.coins n) :
    let m := n * d.atSize n
    let M := 2 * m
    let hs : ℕ → ℕ → List Bits := fun t s =>
      if hsM : s < M then
        historyAt p n [if s < m then x else y, false] [z] (as ⟨s, hsM⟩) (bs ⟨s, hsM⟩) t
      else []
    ∀ t : ℕ,
      historyAt (makeProtocolM p fC d) n [x, y] [z] (List.ofFn as).flatten (List.ofFn bs).flatten t =
        matHist M t (hs t) := by
  intro m M hs t
  have hMapOnes : (ones n).map (fun _ => true) = ones n := by simp [ones]
  have hOnesM : onesM d (ones n) = ones m := by rw [onesM_eq_ones]; simp [ones, m]
  have hMlen : (ones m).length = m := List.length_replicate
  have h2Mlen : (ones m ++ ones m).length = M := by simp [M, hMlen]; omega
  have hLenC : (ones (p.coins n)).length = p.coins n := List.length_replicate
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [historyAt]
    rw [ih]
    have hMatSame : matHist M t (hs t) = matHist M t (hs (t + 1)) := by
      unfold matHist
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      unfold rowOf
      congr 1
      apply List.map_congr_left
      intro s hsM
      rw [List.mem_range] at hsM
      dsimp only [hs]
      rw [dif_pos hsM, dif_pos hsM]
      simp only [historyAt]
      rw [List.getElem?_append_left (by rw [historyAt_length]; exact hk)]
    have hApp : matHist M (t + 1) (hs (t + 1)) = matHist M t (hs t) ++ [rowOf M (hs (t + 1)) t] := by
      rw [hMatSame]
      simp [matHist, List.range_succ]
    rw [hApp]
    congr 1
    by_cases hev : t % 2 = 0
    · simp only [hev, ↓reduceIte, makeProtocolM, mSendA, request]
      rw [unpackOne_pack_cons]; dsimp only
      rw [hMapOnes, hOnesM, hMlen, h2Mlen, hfC_eq n, hLenC, unpackOne_pack_cons]; dsimp only
      rw [unpackOne_pack_cons]; dsimp only
      rw [unpackOne_pack_cons]; dsimp only [List.headD_cons, List.tail_cons]
      rw [packList_eq]
      unfold rowOf
      congr 2
      apply List.map_congr_left
      intro s hsM
      rw [List.mem_range] at hsM
      have hsLen : (hs t s).length = t := by dsimp only [hs]; rw [dif_pos hsM, historyAt_length]
      rw [extractCopyTr_matHist M t (hs t) s hsM hsLen,
        flatten_ofFn_slice as hasL ⟨s, hsM⟩, pack4_eq]
      dsimp only [hs]
      rw [dif_pos hsM, dif_pos hsM]
      simp only [historyAt, hev, ↓reduceIte, decide_eq_true_eq]
      rw [List.getElem?_append_right (by rw [historyAt_length]), historyAt_length, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      rfl
    · simp only [hev, ↓reduceIte, makeProtocolM, mSendB, request]
      rw [unpackOne_pack_cons]; dsimp only
      rw [hMapOnes, hOnesM, h2Mlen, hfC_eq n, hLenC, unpackOne_pack_cons]; dsimp only
      rw [unpackOne_pack_cons]; dsimp only
      rw [unpackOne_pack_cons]; dsimp only [List.headD_cons]
      rw [packList_eq]
      unfold rowOf
      congr 2
      apply List.map_congr_left
      intro s hsM
      rw [List.mem_range] at hsM
      have hsLen : (hs t s).length = t := by dsimp only [hs]; rw [dif_pos hsM, historyAt_length]
      rw [extractCopyTr_matHist M t (hs t) s hsM hsLen,
        flatten_ofFn_slice bs hbsL ⟨s, hsM⟩, pack4_eq]
      dsimp only [hs]
      rw [dif_pos hsM, dif_pos hsM]
      simp only [historyAt, hev, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [historyAt_length]), historyAt_length, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      rfl

lemma interaction_makeProtocolM (p : Protocol) (fC : Bits → Bits) (d : Budget)
    (hfC_eq : ∀ n, fC (ones n) = ones (p.coins n))
    (n : ℕ) (x y z : Bool)
    (as bs : Fin (2 * (n * d.atSize n)) → Bits)
    (hasL : ∀ s, (as s).length = p.coins n) (hbsL : ∀ s, (bs s).length = p.coins n) :
    let m := n * d.atSize n
    let M := 2 * m
    let rs : Fin M → Result := fun s =>
      interaction p n [if s.val < m then x else y, false] [z] (as s) (bs s)
    let rq := interaction (makeProtocolM p fC d) n [x, y] [z] (List.ofFn as).flatten (List.ofFn bs).flatten
    let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
    let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
    rq.transcript = zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript)) ∧
    rq.alice = [] ∧
    rq.bob = [decide (jCnt < iCnt)] := by
  intro m M rs rq iCnt jCnt
  have hMapOnes : (ones n).map (fun _ => true) = ones n := by simp [ones]
  have hOnesM : onesM d (ones n) = ones m := by rw [onesM_eq_ones]; simp [ones, m]
  have hMlen : (ones m).length = m := List.length_replicate
  have hLenC : (ones (p.coins n)).length = p.coins n := List.length_replicate
  let hs : ℕ → List Bits := fun s =>
    if hsM : s < M then
      historyAt p n [if s < m then x else y, false] [z] (as ⟨s, hsM⟩) (bs ⟨s, hsM⟩) (p.turns n)
    else []
  have hHist := historyAt_makeProtocolM p fC d hfC_eq n x y z as bs hasL hbsL (p.turns n)
  have hTurnsEq : (makeProtocolM p fC d).turns n = p.turns n := rfl
  refine ⟨?_, rfl, ?_⟩
  · dsimp only [rq, interaction]
    rw [hTurnsEq, hHist]
    have hOfFnEq : List.ofFn (fun s : Fin M => (rs s).transcript) = (List.range M).map (fun s => pack (hs s)) := by
      apply List.ext_getElem
      · simp [List.length_ofFn]
      · intro s hs1 hs2
        simp only [List.length_ofFn] at hs1
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, rs, hs, interaction, dif_pos hs1]
    rw [hOfFnEq, zipManyTr_eq_matHist]
  · dsimp only [rq, interaction, request]
    rw [hTurnsEq, hHist]
    dsimp only [makeProtocolM, mFinishB]
    rw [unpackOne_pack_cons]; dsimp only
    rw [hMapOnes, hOnesM, hMlen, hfC_eq n, hLenC, unpackOne_pack_cons]; dsimp only
    rw [unpackOne_pack_cons]; dsimp only
    rw [unpackOne_pack_cons]; dsimp only; simp only [List.headD_cons]
    have hBobEq : ∀ (s : ℕ) (hsM : s < M),
        p.finishB (pack [ones n, [z], bs ⟨s, hsM⟩, pack (hs s)]) = (rs ⟨s, hsM⟩).bob := by
      intro s hsM
      dsimp only [rs, hs, interaction, request]
      rw [dif_pos hsM]
    have hI :
        countBool ((List.range m).map (fun s =>
          isEqTrue (p.finishB (pack4 (ones n) [z]
            ((List.range (p.coins n)).map (fun k => (List.ofFn bs).flatten[s * p.coins n + k]?.getD false))
            (extractCopyTr (pack (matHist M (p.turns n) hs)) s))))) = iCnt := by
      have hmap :
          (List.range m).map (fun s =>
            isEqTrue (p.finishB (pack4 (ones n) [z]
              ((List.range (p.coins n)).map (fun k => (List.ofFn bs).flatten[s * p.coins n + k]?.getD false))
              (extractCopyTr (pack (matHist M (p.turns n) hs)) s)))) =
          (List.range m).map (fun s => if hsm : s < m then decide ((rs ⟨s, by omega⟩).bob = [true]) else false) := by
        apply List.map_congr_left
        intro s hsm
        rw [List.mem_range] at hsm
        have hsM : s < M := by omega
        have hsLen : (hs s).length = p.turns n := by dsimp only [hs]; rw [dif_pos hsM, historyAt_length]
        rw [dif_pos hsm, extractCopyTr_matHist M (p.turns n) hs s hsM hsLen,
          flatten_ofFn_slice bs hbsL ⟨s, hsM⟩, pack4_eq, hBobEq s hsM, isEqTrue_eq_decide]
      rw [hmap, countBool_fin_eq_card (fun s : Fin m => decide ((rs ⟨s.val, by omega⟩).bob = [true]))]
      simp [iCnt]
    have hJ :
        countBool ((List.range m).map (fun s =>
          isEqTrue (p.finishB (pack4 (ones n) [z]
            ((List.range (p.coins n)).map (fun k => (List.ofFn bs).flatten[(m + s) * p.coins n + k]?.getD false))
            (extractCopyTr (pack (matHist M (p.turns n) hs)) (m + s)))))) = jCnt := by
      have hmap :
          (List.range m).map (fun s =>
            isEqTrue (p.finishB (pack4 (ones n) [z]
              ((List.range (p.coins n)).map (fun k => (List.ofFn bs).flatten[(m + s) * p.coins n + k]?.getD false))
              (extractCopyTr (pack (matHist M (p.turns n) hs)) (m + s))))) =
          (List.range m).map (fun s => if hsm : s < m then decide ((rs ⟨m + s, by omega⟩).bob = [true]) else false) := by
        apply List.map_congr_left
        intro s hsm
        rw [List.mem_range] at hsm
        have hsM : m + s < M := by omega
        have hsLen : (hs (m + s)).length = p.turns n := by dsimp only [hs]; rw [dif_pos hsM, historyAt_length]
        rw [dif_pos hsm, extractCopyTr_matHist M (p.turns n) hs (m + s) hsM hsLen,
          flatten_ofFn_slice bs hbsL ⟨m + s, hsM⟩, pack4_eq, hBobEq (m + s) hsM, isEqTrue_eq_decide]
      rw [hmap, countBool_fin_eq_card (fun s : Fin m => decide ((rs ⟨m + s.val, by omega⟩).bob = [true]))]
      simp [jCnt]
    change [decide
      (countBool ((List.range m).map (fun s =>
        isEqTrue (p.finishB (pack4 (ones n) [z]
          ((List.range (p.coins n)).map (fun k => (List.ofFn bs).flatten[(m + s) * p.coins n + k]?.getD false))
          (extractCopyTr (pack (matHist M (p.turns n) hs)) (m + s)))))) <
      countBool ((List.range m).map (fun s =>
        isEqTrue (p.finishB (pack4 (ones n) [z]
          ((List.range (p.coins n)).map (fun k => (List.ofFn bs).flatten[s * p.coins n + k]?.getD false))
          (extractCopyTr (pack (matHist M (p.turns n) hs)) s))))))] = [decide (jCnt < iCnt)]
    rw [hI, hJ]

/-! ### 3I. Advice-Indexed Wrapper Distinguisher `wrapMRun` for `2m`-Step Hybrid -/

abbrev WrapMParsed :=
  ((((Bits × Bits) × (Bits × (Bits × Bits))) × (Bits × (ℕ × ℕ))) × ((ℕ × ℕ) × (List ℕ × List ℕ)))
-- ((((uOnes, advN), (seedS, (trS, outS))), (r, (cLen, m))), ((M, slot), (mIdx2, tIdx)))

def parseWrapMInput (fC fT : Bits → Bits) (d : Budget) (i : Bool) (ir : Bits × Bits) : WrapMParsed :=
  let inp := ir.1
  let r := ir.2
  let p0 := unpackOne inp
  let uOnes := p0.1.map (fun _ => true)
  let p1 := unpackOne p0.2
  let advU := p1.1
  let wS := (unpackOne p1.2).1
  let aP := unpackOne advU
  let advN := aP.1
  let jVal := (unpackOne aP.2).1.length
  let q0 := unpackOne wS
  let q1 := unpackOne q0.2
  let q2 := unpackOne q1.2
  let seedS := q2.1
  let q3 := unpackOne q2.2
  let trS := q3.1
  let outS := (unpackOne q3.2).1
  let cLen := (fC uOnes).length
  let mBits := onesM d uOnes
  let m := mBits.length
  let mBits2 := mBits ++ mBits
  let M := mBits2.length
  let slot := if i then m + jVal else jVal
  let mIdx2 := List.range M
  let tIdx := List.range (fT uOnes).length
  ((((uOnes, advN), (seedS, (trS, outS))), (r, (cLen, m))), ((M, slot), (mIdx2, tIdx)))

def wrapMSlotData (p : Protocol) (bL : Budget) (side x y z x' y' z' : Bool)
    (q : WrapMParsed) (s : ℕ) : (Bits × Bits) × Bits :=
  let uOnes := q.1.1.1.1
  let seedS := q.1.1.2.1
  let trS := q.1.1.2.2.1
  let outS := q.1.1.2.2.2
  let r := q.1.2.1
  let cLen := q.1.2.2.1
  let m := q.1.2.2.2
  let M := q.2.1.1
  let slot := q.2.1.2
  let tIdx := q.2.2.2
  let cIdx := filterRange r cLen
  if decide (s = slot) then
    ((seedS, trS), outS)
  else
    let aS := cIdx.map (fun k => r[s * cLen + k]?.getD false)
    let bS := cIdx.map (fun k => r[(M + s) * cLen + k]?.getD false)
    let xBit := if decide (s < m) then (if decide (s < slot) then x' else x)
                else (if decide (s < slot) then y' else y)
    let zBit := if decide (s < slot) then z' else z
    let ctx : SimCtx := (((uOnes, [xBit, false]), ([zBit], aS)), bS)
    let tr := tIdx.foldl (simStep p bL ctx) []
    let bob := p.finishB (pack4 uOnes [zBit] bS tr)
    ((if side then bS else aS, tr), bob)

def wrapMSlots (p : Protocol) (bL : Budget) (side x y z x' y' z' : Bool) (q : WrapMParsed) :
    List ((Bits × Bits) × Bits) :=
  q.2.2.1.map (fun s => wrapMSlotData p bL side x y z x' y' z' q s)

def wrapMCmp (p : Protocol) (bL : Budget) (side x y z x' y' z' : Bool) (q : WrapMParsed) : Bits :=
  let m := q.1.2.2.2
  let mIdx2 := q.2.2.1
  let slots := wrapMSlots p bL side x y z x' y' z' q
  let iCnt := countBool (mIdx2.map (fun s => decide (s < m) && isEqTrue (slots[s]?.getD (([], []), [])).2))
  let jCnt := countBool (mIdx2.map (fun s => !(decide (s < m)) && isEqTrue (slots[s]?.getD (([], []), [])).2))
  [decide (jCnt < iCnt)]

def wrapMView (p : Protocol) (bL : Budget) (side x y z x' y' z' : Bool) (q : WrapMParsed) : Bits :=
  let uOnes := q.1.1.1.1
  let tIdx := q.2.2.2
  let slots := wrapMSlots p bL side x y z x' y' z' q
  let seedAll := slots.flatMap (fun d0 => d0.1.1)
  let trAll := zipManyTr tIdx (slots.map (fun d0 => d0.1.2))
  if side then
    pack5 uOnes [z] seedAll trAll (wrapMCmp p bL side x y z x' y' z' q)
  else
    pack5 uOnes [x, y] seedAll trAll []

def runParsedWrapM (p : Protocol) (bL dCoins : Budget) (fD : Bits → Bits)
    (side x y z x' y' z' : Bool) (q : WrapMParsed) : Bool :=
  let uOnes := q.1.1.1.1
  let advN := q.1.1.1.2
  let r := q.1.2.1
  let cLen := q.1.2.2.1
  let M := q.2.1.1
  let fullView := wrapMView p bL side x y z x' y' z' q
  let dInp := pack3 uOnes advN fullView
  let rD := (filterRange r (dCoins.atSize dInp.length)).map (fun k => r[2 * M * cLen + k]?.getD false)
  (fD (pack2 dInp rD)).headD false

def wrapMRun (p : Protocol) (fC fT : Bits → Bits) (d bL dCoins : Budget) (fD : Bits → Bits)
    (side x y z x' y' z' i : Bool) (inp r : Bits) : Bool :=
  runParsedWrapM p bL dCoins fD side x y z x' y' z' (parseWrapMInput fC fT d i (inp, r))

lemma isPolyTime_parseWrapMInput {fC fT : Bits → Bits} (hfC : IsPolyTime fC) (hfT : IsPolyTime fT)
    (d : Budget) (i : Bool) : IsPolyTime (parseWrapMInput fC fT d i) := by
  let α := Bits × Bits
  have hInp : IsPolyTime (fun ir : α => ir.1) := isPolyTime_fst
  have hR : IsPolyTime (fun ir : α => ir.2) := isPolyTime_snd
  have hP0 := isPolyTime_comp hInp isPolyTime_unpackOne
  have hU : IsPolyTime (fun ir : α => (unpackOne ir.1).1.map (fun _ => true)) :=
    isPolyTime_comp (isPolyTime_comp hP0 isPolyTime_fst) (isPolyTime_map (isPolyTime_const true))
  have hP1 := isPolyTime_comp (isPolyTime_comp hP0 isPolyTime_snd) isPolyTime_unpackOne
  have hAdvU := isPolyTime_comp hP1 isPolyTime_fst
  have hWS := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hP1 isPolyTime_snd) isPolyTime_unpackOne) isPolyTime_fst
  have hAP := isPolyTime_comp hAdvU isPolyTime_unpackOne
  have hAdvN := isPolyTime_comp hAP isPolyTime_fst
  have hJVal : IsPolyTime (fun ir : α => (unpackOne (unpackOne (unpackOne (unpackOne ir.1).2).1).2).1.length) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hAP isPolyTime_snd) isPolyTime_unpackOne)
      isPolyTime_fst) isPolyTime_listLength
  have hQ0 := isPolyTime_comp hWS isPolyTime_unpackOne
  have hQ1 := isPolyTime_comp (isPolyTime_comp hQ0 isPolyTime_snd) isPolyTime_unpackOne
  have hQ2 := isPolyTime_comp (isPolyTime_comp hQ1 isPolyTime_snd) isPolyTime_unpackOne
  have hSeedS := isPolyTime_comp hQ2 isPolyTime_fst
  have hQ3 := isPolyTime_comp (isPolyTime_comp hQ2 isPolyTime_snd) isPolyTime_unpackOne
  have hTrS := isPolyTime_comp hQ3 isPolyTime_fst
  have hOutS := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ3 isPolyTime_snd) isPolyTime_unpackOne) isPolyTime_fst
  have hCBits := isPolyTime_comp hU hfC
  have hCLen := isPolyTime_comp hCBits isPolyTime_listLength
  have hMBits := isPolyTime_comp hU (isPolyTime_onesM d)
  have hM := isPolyTime_comp hMBits isPolyTime_listLength
  have hMBits2 := combineP hMBits hMBits isPolyTime_append
  have hM2 := isPolyTime_comp hMBits2 isPolyTime_listLength
  have hSlot : IsPolyTime (fun ir : α =>
      if i then (onesM d ((unpackOne ir.1).1.map (fun _ => true))).length +
        (unpackOne (unpackOne (unpackOne (unpackOne ir.1).2).1).2).1.length
      else (unpackOne (unpackOne (unpackOne (unpackOne ir.1).2).1).2).1.length) := by
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hJVal
    · simp only [↓reduceIte]; exact combineP hM hJVal isPolyTime_addNat
  have hMIdx2 : IsPolyTime (fun ir : α =>
      List.range (onesM d ((unpackOne ir.1).1.map (fun _ => true)) ++
        onesM d ((unpackOne ir.1).1.map (fun _ => true))).length) :=
    isPolyTime_comp
      (f := fun ir : α => onesM d ((unpackOne ir.1).1.map (fun _ => true)) ++
        onesM d ((unpackOne ir.1).1.map (fun _ => true)))
      (g := fun xs : Bits => List.range xs.length) hMBits2 isPolyTime_listIndices
  have hTIdx : IsPolyTime (fun ir : α => List.range (fT ((unpackOne ir.1).1.map (fun _ => true))).length) :=
    isPolyTime_comp (f := fun ir : α => fT ((unpackOne ir.1).1.map (fun _ => true)))
      (g := fun xs : Bits => List.range xs.length) (isPolyTime_comp hU hfT) isPolyTime_listIndices
  exact isPolyTime_pair
    (isPolyTime_pair
      (isPolyTime_pair (isPolyTime_pair hU hAdvN) (isPolyTime_pair hSeedS (isPolyTime_pair hTrS hOutS)))
      (isPolyTime_pair hR (isPolyTime_pair hCLen hM)))
    (isPolyTime_pair (isPolyTime_pair hM2 hSlot) (isPolyTime_pair hMIdx2 hTIdx))

lemma isPolyTime_wrapMSlotData {p : Protocol}
    (hSA : IsPolyTime p.sendA) (hSB : IsPolyTime p.sendB) (hFB : IsPolyTime p.finishB)
    (bL : Budget) (side x y z x' y' z' : Bool) :
    IsPolyTime (fun qs : WrapMParsed × ℕ => wrapMSlotData p bL side x y z x' y' z' qs.1 qs.2) := by
  let Q := WrapMParsed × ℕ
  have hQ : IsPolyTime (fun qs : Q => qs.1) := isPolyTime_fst
  have hS : IsPolyTime (fun qs : Q => qs.2) := isPolyTime_snd
  have hU : IsPolyTime (fun qs : Q => qs.1.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hSeedS : IsPolyTime (fun qs : Q => qs.1.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hTrS : IsPolyTime (fun qs : Q => qs.1.1.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_fst) isPolyTime_snd)
      isPolyTime_snd) isPolyTime_fst
  have hOutS : IsPolyTime (fun qs : Q => qs.1.1.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_fst) isPolyTime_snd)
      isPolyTime_snd) isPolyTime_snd
  have hR : IsPolyTime (fun qs : Q => qs.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hCLen : IsPolyTime (fun qs : Q => qs.1.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hM : IsPolyTime (fun qs : Q => qs.1.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have hM2 : IsPolyTime (fun qs : Q => qs.1.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ isPolyTime_snd) isPolyTime_fst) isPolyTime_fst
  have hSlot : IsPolyTime (fun qs : Q => qs.1.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ isPolyTime_snd) isPolyTime_fst) isPolyTime_snd
  have hTIdx : IsPolyTime (fun qs : Q => qs.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have hCIdx := combineP hR hCLen isPolyTime_filterRange
  have hAS := isPolyTime_mapCtx hCIdx
    (combineP (isPolyTime_comp isPolyTime_fst hR)
      (combineP (combineP (isPolyTime_comp isPolyTime_fst hS) (isPolyTime_comp isPolyTime_fst hCLen) isPolyTime_mulNat)
        isPolyTime_snd isPolyTime_addNat)
      (isPolyTime_listGetD false))
  have hBS := isPolyTime_mapCtx hCIdx
    (combineP (isPolyTime_comp isPolyTime_fst hR)
      (combineP
        (combineP (combineP (isPolyTime_comp isPolyTime_fst hM2) (isPolyTime_comp isPolyTime_fst hS) isPolyTime_addNat)
          (isPolyTime_comp isPolyTime_fst hCLen) isPolyTime_mulNat)
        isPolyTime_snd isPolyTime_addNat)
      (isPolyTime_listGetD false))
  have hLtSlot := combineP hS hSlot isPolyTime_ltNat
  have hXBit := isPolyTime_ite (combineP hS hM isPolyTime_ltNat)
    (isPolyTime_ite hLtSlot (isPolyTime_const x') (isPolyTime_const x))
    (isPolyTime_ite hLtSlot (isPolyTime_const y') (isPolyTime_const y))
  have hZBit := isPolyTime_ite hLtSlot (isPolyTime_const z') (isPolyTime_const z)
  have hXIn := combineP hXBit (isPolyTime_const [false]) isPolyTime_cons
  have hZIn := isPolyTime_comp hZBit isPolyTime_singleton
  have hCtx := isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hU hXIn) (isPolyTime_pair hZIn hAS)) hBS
  let Pbound : Polynomial ℕ := Polynomial.C (3 * bL.scale) * (Polynomial.X + Polynomial.C 1) ^ bL.degree
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ([] : Bits)) (isPolyTime_simStep hSA hSB bL)
    Pbound (simStep_fold_bound p bL)
  have hTr := isPolyTime_comp (isPolyTime_pair hCtx hTIdx) hFold
  have hBob := isPolyTime_comp
    (isPolyTime_comp (g := fun r : (Bits × Bits) × (Bits × Bits) => pack4 r.1.1 r.1.2 r.2.1 r.2.2)
      (isPolyTime_pair (isPolyTime_pair hU hZIn) (isPolyTime_pair hBS hTr)) isPolyTime_pack4) hFB
  have hSeed' : IsPolyTime (fun qs : Q =>
      if side then (filterRange qs.1.1.2.1 qs.1.1.2.2.1).map (fun k => qs.1.1.2.1[(qs.1.2.1.1 + qs.2) * qs.1.1.2.2.1 + k]?.getD false)
      else (filterRange qs.1.1.2.1 qs.1.1.2.2.1).map (fun k => qs.1.1.2.1[qs.2 * qs.1.1.2.2.1 + k]?.getD false)) := by
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hAS
    · simp only [↓reduceIte]; exact hBS
  unfold wrapMSlotData
  exact isPolyTime_ite (combineP hS hSlot isPolyTime_eqNat)
    (isPolyTime_pair (isPolyTime_pair hSeedS hTrS) hOutS)
    (isPolyTime_pair (isPolyTime_pair hSeed' hTr) hBob)

lemma isPolyTime_wrapMSlots {p : Protocol}
    (hSA : IsPolyTime p.sendA) (hSB : IsPolyTime p.sendB) (hFB : IsPolyTime p.finishB)
    (bL : Budget) (side x y z x' y' z' : Bool) :
    IsPolyTime (wrapMSlots p bL side x y z x' y' z') := by
  have hMIdx2 : IsPolyTime (fun q : WrapMParsed => q.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  exact isPolyTime_mapCtx hMIdx2 (isPolyTime_wrapMSlotData hSA hSB hFB bL side x y z x' y' z')

lemma isPolyTime_wrapMCmp {p : Protocol}
    (hSA : IsPolyTime p.sendA) (hSB : IsPolyTime p.sendB) (hFB : IsPolyTime p.finishB)
    (bL : Budget) (side x y z x' y' z' : Bool) :
    IsPolyTime (wrapMCmp p bL side x y z x' y' z') := by
  let Q := WrapMParsed
  have hM : IsPolyTime (fun q : Q => q.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have hMIdx2 : IsPolyTime (fun q : Q => q.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  have hSlots : IsPolyTime (wrapMSlots p bL side x y z x' y' z') :=
    isPolyTime_wrapMSlots hSA hSB hFB bL side x y z x' y' z'
  have hSlotOut : IsPolyTime (fun qs : Q × ℕ =>
      isEqTrue ((wrapMSlots p bL side x y z x' y' z' qs.1)[qs.2]?.getD (([], []), [])).2) :=
    isPolyTime_comp
      (isPolyTime_comp
        (combineP (isPolyTime_comp isPolyTime_fst hSlots) isPolyTime_snd (isPolyTime_listGetD (([], []), [])))
        isPolyTime_snd)
      isPolyTime_isEqTrue
  have hLtM : IsPolyTime (fun qs : Q × ℕ => decide (qs.2 < qs.1.1.2.2.2)) :=
    combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst hM) isPolyTime_ltNat
  have hICnt : IsPolyTime (fun q : Q =>
      countBool (q.2.2.1.map (fun s => decide (s < q.1.2.2.2) &&
        isEqTrue ((wrapMSlots p bL side x y z x' y' z' q)[s]?.getD (([], []), [])).2))) :=
    isPolyTime_comp (isPolyTime_mapCtx hMIdx2 (combineP hLtM hSlotOut isPolyTime_and)) isPolyTime_countBool
  have hJCnt : IsPolyTime (fun q : Q =>
      countBool (q.2.2.1.map (fun s => !(decide (s < q.1.2.2.2)) &&
        isEqTrue ((wrapMSlots p bL side x y z x' y' z' q)[s]?.getD (([], []), [])).2))) :=
    isPolyTime_comp (isPolyTime_mapCtx hMIdx2 (combineP (isPolyTime_comp hLtM isPolyTime_not) hSlotOut isPolyTime_and))
      isPolyTime_countBool
  unfold wrapMCmp
  exact isPolyTime_comp (combineP hJCnt hICnt isPolyTime_ltNat) isPolyTime_singleton

lemma isPolyTime_wrapMView {p : Protocol}
    (hSA : IsPolyTime p.sendA) (hSB : IsPolyTime p.sendB) (hFB : IsPolyTime p.finishB)
    (bL : Budget) (side x y z x' y' z' : Bool) :
    IsPolyTime (wrapMView p bL side x y z x' y' z') := by
  let Q := WrapMParsed
  have hU : IsPolyTime (fun q : Q => q.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hTIdx : IsPolyTime (fun q : Q => q.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
  have hSlots : IsPolyTime (wrapMSlots p bL side x y z x' y' z') :=
    isPolyTime_wrapMSlots hSA hSB hFB bL side x y z x' y' z'
  have hSeedAll : IsPolyTime (fun q : Q => (wrapMSlots p bL side x y z x' y' z' q).flatMap (fun d0 => d0.1.1)) :=
    isPolyTime_flatMapCtx hSlots (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_fst)
  have hTrList : IsPolyTime (fun q : Q => (wrapMSlots p bL side x y z x' y' z' q).map (fun d0 => d0.1.2)) :=
    isPolyTime_comp hSlots (isPolyTime_map (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
  have hTrAll : IsPolyTime (fun q : Q =>
      zipManyTr q.2.2.2 ((wrapMSlots p bL side x y z x' y' z' q).map (fun d0 => d0.1.2))) :=
    isPolyTime_comp
      (f := fun q : Q => (q.2.2.2, (wrapMSlots p bL side x y z x' y' z' q).map (fun d0 => d0.1.2)))
      (g := fun r : List ℕ × List Bits => zipManyTr r.1 r.2)
      (isPolyTime_pair hTIdx hTrList) isPolyTime_zipManyTr
  have hCmp : IsPolyTime (wrapMCmp p bL side x y z x' y' z') :=
    isPolyTime_wrapMCmp hSA hSB hFB bL side x y z x' y' z'
  cases side
  · have hEq : wrapMView p bL false x y z x' y' z' = fun q : Q =>
        pack1 q.1.1.1.1 ++ pack1 [x, y] ++
          pack1 ((wrapMSlots p bL false x y z x' y' z' q).flatMap (fun d0 => d0.1.1)) ++
          pack1 (zipManyTr q.2.2.2 ((wrapMSlots p bL false x y z x' y' z' q).map (fun d0 => d0.1.2))) ++
          pack1 [] := by
      funext q; rfl
    rw [hEq]
    have h1 := isPolyTime_comp hU isPolyTime_pack1
    have h2 := isPolyTime_const (α := Q) (pack1 [x, y])
    have h3 := isPolyTime_comp hSeedAll isPolyTime_pack1
    have h4 := isPolyTime_comp hTrAll isPolyTime_pack1
    have h5 := isPolyTime_const (α := Q) (pack1 [])
    exact combineP (combineP (combineP (combineP h1 h2 isPolyTime_append) h3 isPolyTime_append) h4 isPolyTime_append)
      h5 isPolyTime_append
  · have hEq : wrapMView p bL true x y z x' y' z' = fun q : Q =>
        pack1 q.1.1.1.1 ++ pack1 [z] ++
          pack1 ((wrapMSlots p bL true x y z x' y' z' q).flatMap (fun d0 => d0.1.1)) ++
          pack1 (zipManyTr q.2.2.2 ((wrapMSlots p bL true x y z x' y' z' q).map (fun d0 => d0.1.2))) ++
          pack1 (wrapMCmp p bL true x y z x' y' z' q) := by
      funext q; rfl
    rw [hEq]
    have h1 := isPolyTime_comp hU isPolyTime_pack1
    have h2 := isPolyTime_const (α := Q) (pack1 [z])
    have h3 := isPolyTime_comp hSeedAll isPolyTime_pack1
    have h4 := isPolyTime_comp hTrAll isPolyTime_pack1
    have h5 := isPolyTime_comp hCmp isPolyTime_pack1
    exact combineP (combineP (combineP (combineP h1 h2 isPolyTime_append) h3 isPolyTime_append) h4 isPolyTime_append)
      h5 isPolyTime_append

lemma isPolyTime_runParsedWrapM {p : Protocol} {fD : Bits → Bits}
    (hSA : IsPolyTime p.sendA) (hSB : IsPolyTime p.sendB) (hFB : IsPolyTime p.finishB)
    (hfD : IsPolyTime fD) (bL dCoins : Budget) (side x y z x' y' z' : Bool) :
    IsPolyTime (runParsedWrapM p bL dCoins fD side x y z x' y' z') := by
  let Q := WrapMParsed
  have hU : IsPolyTime (fun q : Q => q.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hAdv : IsPolyTime (fun q : Q => q.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hR : IsPolyTime (fun q : Q => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hCLen : IsPolyTime (fun q : Q => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hM2 : IsPolyTime (fun q : Q => q.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_fst
  have hView : IsPolyTime (wrapMView p bL side x y z x' y' z') :=
    isPolyTime_wrapMView hSA hSB hFB bL side x y z x' y' z'
  have hDInp : IsPolyTime (fun q : Q => pack3 q.1.1.1.1 q.1.1.1.2 (wrapMView p bL side x y z x' y' z' q)) :=
    isPolyTime_comp
      (f := fun q : Q => ((q.1.1.1.1, q.1.1.1.2), wrapMView p bL side x y z x' y' z' q))
      (g := fun r : (Bits × Bits) × Bits => pack3 r.1.1 r.1.2 r.2)
      (isPolyTime_pair (isPolyTime_pair hU hAdv) hView) isPolyTime_pack3
  have hK : IsPolyTime (fun q : Q =>
      dCoins.atSize (pack3 q.1.1.1.1 q.1.1.1.2 (wrapMView p bL side x y z x' y' z' q)).length) :=
    isPolyTime_comp (isPolyTime_comp hDInp isPolyTime_listLength) (isPolyTime_budgetAtSize dCoins)
  have hRDIdx : IsPolyTime (fun q : Q =>
      filterRange q.1.2.1 (dCoins.atSize (pack3 q.1.1.1.1 q.1.1.1.2 (wrapMView p bL side x y z x' y' z' q)).length)) :=
    combineP hR hK isPolyTime_filterRange
  have h2MC : IsPolyTime (fun q : Q => 2 * q.2.1.1 * q.1.2.2.1) :=
    combineP (combineP (isPolyTime_const 2) hM2 isPolyTime_mulNat) hCLen isPolyTime_mulNat
  have hRD : IsPolyTime (fun q : Q =>
      (filterRange q.1.2.1 (dCoins.atSize (pack3 q.1.1.1.1 q.1.1.1.2 (wrapMView p bL side x y z x' y' z' q)).length)).map
        (fun k => q.1.2.1[2 * q.2.1.1 * q.1.2.2.1 + k]?.getD false)) :=
    isPolyTime_mapCtx hRDIdx
      (combineP (isPolyTime_comp isPolyTime_fst hR)
        (combineP (isPolyTime_comp isPolyTime_fst h2MC) isPolyTime_snd isPolyTime_addNat)
        (isPolyTime_listGetD false))
  have hPack : IsPolyTime (fun q : Q =>
      pack2 (pack3 q.1.1.1.1 q.1.1.1.2 (wrapMView p bL side x y z x' y' z' q))
        ((filterRange q.1.2.1 (dCoins.atSize (pack3 q.1.1.1.1 q.1.1.1.2 (wrapMView p bL side x y z x' y' z' q)).length)).map
          (fun k => q.1.2.1[2 * q.2.1.1 * q.1.2.2.1 + k]?.getD false))) :=
    isPolyTime_comp
      (f := fun q : Q =>
        (pack3 q.1.1.1.1 q.1.1.1.2 (wrapMView p bL side x y z x' y' z' q),
         (filterRange q.1.2.1 (dCoins.atSize (pack3 q.1.1.1.1 q.1.1.1.2 (wrapMView p bL side x y z x' y' z' q)).length)).map
           (fun k => q.1.2.1[2 * q.2.1.1 * q.1.2.2.1 + k]?.getD false)))
      (g := fun r : Bits × Bits => pack2 r.1 r.2)
      (isPolyTime_pair hDInp hRD) isPolyTime_pack2
  unfold runParsedWrapM
  exact isPolyTime_comp (g := fun bs : Bits => bs.headD false)
    (isPolyTime_comp (g := fD) hPack hfD) (isPolyTime_headD false)

lemma isPolyTime_wrapMTuple {p : Protocol} {fC fT fD : Bits → Bits}
    (hSA : IsPolyTime p.sendA) (hSB : IsPolyTime p.sendB) (hFB : IsPolyTime p.finishB)
    (hfC : IsPolyTime fC) (hfT : IsPolyTime fT) (hfD : IsPolyTime fD)
    (d bL dCoins : Budget) (side x y z x' y' z' i : Bool) :
    IsPolyTime (fun zIn : Bits =>
      let q := unpackOne zIn
      [wrapMRun p fC fT d bL dCoins fD side x y z x' y' z' i q.1 (unpackOne q.2).1]) := by
  have hWrap : IsPolyTime (fun ir : Bits × Bits =>
      wrapMRun p fC fT d bL dCoins fD side x y z x' y' z' i ir.1 ir.2) := by
    have hEq : (fun ir : Bits × Bits =>
        wrapMRun p fC fT d bL dCoins fD side x y z x' y' z' i ir.1 ir.2) =
        fun ir => runParsedWrapM p bL dCoins fD side x y z x' y' z'
          (parseWrapMInput fC fT d i ir) := by
      funext ⟨a, b⟩; rfl
    rw [hEq]
    exact isPolyTime_comp (isPolyTime_parseWrapMInput hfC hfT d i)
      (isPolyTime_runParsedWrapM hSA hSB hFB hfD bL dCoins side x y z x' y' z')
  have hOut : IsPolyTime (fun zIn : Bits => ((unpackOne zIn).1, (unpackOne (unpackOne zIn).2).1)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_unpackOne isPolyTime_fst)
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_unpackOne isPolyTime_snd) isPolyTime_unpackOne)
        isPolyTime_fst)
  exact isPolyTime_comp
    (f := fun zIn : Bits =>
      wrapMRun p fC fT d bL dCoins fD side x y z x' y' z' i (unpackOne zIn).1 (unpackOne (unpackOne zIn).2).1)
    (g := fun b : Bool => [b])
    (isPolyTime_comp
      (f := fun zIn : Bits => ((unpackOne zIn).1, (unpackOne (unpackOne zIn).2).1))
      (g := fun ir : Bits × Bits => wrapMRun p fC fT d bL dCoins fD side x y z x' y' z' i ir.1 ir.2)
      hOut hWrap)
    isPolyTime_singleton

end OMA.OT6549H2.Sim


/-! ## Part 4: Main Theorem `OMA.solution` -/

open OMA.S_tcs500_6549_oblivious_transfer_from_public_key_encry
open OMA.OT6549H2.PT.ComplexityTheory OMA.OT6549H2.PT.PolyTimeLib OMA.OT6549H2.PT.PolyTimeRatLib
open OMA.OT6549H2.FPBridge OMA.OT6549H2.Sim

private lemma makeProtocolM_eff_wf (p : Protocol) (heff : efficientProtocol p) (hwf : wellFormed p)
    (d : Budget) {fC : Bits → Bits} (hfCp : IsPolyTime fC)
    (hfC_eq : ∀ n : ℕ, fC (ones n) = ones (p.coins n)) :
    efficientProtocol (makeProtocolM p fC d) ∧ wellFormed (makeProtocolM p fC d) := by
  rcases heff with ⟨hSA, hSB, hFA, hFB, hCoins, hTurns, bL, hbL⟩
  have hSAp := isPolyTime_of_polynomialTime hSA
  have hSBp := isPolyTime_of_polynomialTime hSB
  have hFBp := isPolyTime_of_polynomialTime hFB
  obtain ⟨fT, bT, hfTp, hfT_eq, hbT⟩ := fastSize_witness hTurns
  let q : Protocol := makeProtocolM p fC d
  let bM : Budget := ⟨2 * d.scale, d.degree + 1⟩
  have hbM : ∀ n : ℕ, 2 * (n * d.atSize n) ≤ bM.atSize n := by
    intro n
    simp only [bM, Budget.atSize, pow_succ]
    have h1 : n ≤ n + 1 := Nat.le_succ n
    calc 2 * (n * (d.scale * (n + 1) ^ d.degree))
        ≤ 2 * ((n + 1) * (d.scale * (n + 1) ^ d.degree)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h1)
      _ = 2 * d.scale * ((n + 1) ^ d.degree * (n + 1)) := by ring
  -- 1. `efficientProtocol q`
  have hqEff : efficientProtocol q := by
    refine ⟨polynomialTime_of_isPolyTime (isPolyTime_mSendA hSAp hfCp d),
      polynomialTime_of_isPolyTime (isPolyTime_mSendB hSBp hfCp d),
      polynomialTime_of_isPolyTime (isPolyTime_const ([] : Bits)),
      polynomialTime_of_isPolyTime (isPolyTime_mFinishB hFBp hfCp d),
      ?_, hTurns, ?_⟩
    · refine ⟨fun u => (onesM d u ++ onesM d u).flatMap (fun _ => fC u),
        polynomialTime_of_isPolyTime
          (isPolyTime_flatMapCtx (combineP (isPolyTime_onesM d) (isPolyTime_onesM d) isPolyTime_append)
            (isPolyTime_comp isPolyTime_fst hfCp)),
        fun n => ?_⟩
      dsimp only
      rw [onesM_eq_ones, hfC_eq n, flatMap_ones]
      simp only [List.length_append, ones, List.length_replicate, q, makeProtocolM]
      congr 1; ring
    · refine ⟨budgetAdd (budgetMul ⟨2 * bM.scale, bM.degree⟩ bL) bT, fun n => ?_⟩
      have h1 : 2 * (2 * (n * d.atSize n)) * p.limit n ≤
          (budgetMul ⟨2 * bM.scale, bM.degree⟩ bL).atSize n := by
        rw [← budgetMul_eq]
        have hM2 : 2 * (2 * (n * d.atSize n)) ≤ (⟨2 * bM.scale, bM.degree⟩ : Budget).atSize n := by
          have := Nat.mul_le_mul_left 2 (hbM n)
          simpa [Budget.atSize, Nat.mul_assoc] using this
        exact Nat.mul_le_mul hM2 (hbL n)
      exact (Nat.add_le_add h1 (hbT n)).trans (budgetAdd_le _ _ n)
  -- 2. `wellFormed q`
  have hqWF : wellFormed q := by
    intro n x y z aFn bFn
    let m := n * d.atSize n
    let M := 2 * m
    let c := p.coins n
    let as : Fin M → Bits := fun s => ((List.ofFn aFn).drop (s.val * c)).take c
    let bs : Fin M → Bits := fun s => ((List.ofFn bFn).drop (s.val * c)).take c
    have haLen : (List.ofFn aFn).length = M * c := List.length_ofFn
    have hbLen : (List.ofFn bFn).length = M * c := List.length_ofFn
    have hasL : ∀ s : Fin M, (as s).length = c := fun s => by
      simp only [as, List.length_take, List.length_drop, haLen]
      have := Nat.mul_le_mul_right c (show s.val + 1 ≤ M by omega)
      rw [Nat.succ_mul] at this; omega
    have hbsL : ∀ s : Fin M, (bs s).length = c := fun s => by
      simp only [bs, List.length_take, List.length_drop, hbLen]
      have := Nat.mul_le_mul_right c (show s.val + 1 ≤ M by omega)
      rw [Nat.succ_mul] at this; omega
    have haEq : List.ofFn aFn = (List.ofFn as).flatten := (flatten_ofFn_eq_ofFn _ haLen).symm
    have hbEq : List.ofFn bFn = (List.ofFn bs).flatten := (flatten_ofFn_eq_ofFn _ hbLen).symm
    let toFn : ∀ (u : Bits), u.length = c → Fin c → Bool := fun u hu k => u[k.val]'(by omega)
    have hOfFn : ∀ (u : Bits) (hu : u.length = c), List.ofFn (toFn u hu) = u := by
      intro u hu
      apply List.ext_getElem
      · simp [List.length_ofFn, hu]
      · intro k hk1 hk2; simp [toFn, List.getElem_ofFn]
    have hHist := historyAt_makeProtocolM p fC d hfC_eq n x y z as bs hasL hbsL (p.turns n)
    have hInt := interaction_makeProtocolM p fC d hfC_eq n x y z as bs hasL hbsL
    dsimp only at hInt
    rw [haEq, hbEq]
    refine ⟨?_, hInt.2.1, Or.inr ⟨_, hInt.2.2⟩⟩
    change (pack (historyAt q n [x, y] [z] (List.ofFn as).flatten (List.ofFn bs).flatten (p.turns n))).length ≤
      2 * M * p.limit n + p.turns n
    rw [hHist, pack_matHist_length M (p.turns n) _ (fun s hsM => by dsimp only; rw [dif_pos hsM, historyAt_length])]
    dsimp only
    have hSumLe : (∑ s ∈ Finset.range M,
        (pack (if hsM : s < M then
          historyAt p n [if s < m then x else y, false] [z] (as ⟨s, hsM⟩) (bs ⟨s, hsM⟩) (p.turns n)
        else [])).length) ≤ M * p.limit n := by
      calc (∑ s ∈ Finset.range M, _)
          ≤ ∑ _s ∈ Finset.range M, p.limit n := by
            apply Finset.sum_le_sum
            intro s hsM
            have hsLt : s < M := Finset.mem_range.mp hsM
            rw [dif_pos hsLt]
            have hw := (hwf n (if s < m then x else y) false z (toFn (as ⟨s, hsLt⟩) (hasL _))
              (toFn (bs ⟨s, hsLt⟩) (hbsL _))).1
            rw [hOfFn _ (hasL _), hOfFn _ (hbsL _)] at hw
            exact hw
        _ = M * p.limit n := by simp
    have hMul2 : 2 * M * p.limit n = 2 * (M * p.limit n) := by ring
    dsimp only [M, m] at hSumLe hMul2 ⊢
    omega
  exact ⟨hqEff, hqWF⟩

private lemma makeProtocolM_binom (p : Protocol) (d : Budget) {fC : Bits → Bits}
    (hfC_eq : ∀ n : ℕ, fC (ones n) = ones (p.coins n)) :
    let A := fun (p : Protocol) (x z : Bool) (n : ℕ) =>
      averageRun p n [x, false] [z] (fun _ _ r => if r.bob = [true] then 1 else 0)
    ∀ (x y z : Bool) (n : ℕ) (f : Bits → ℝ),
      let m := n * d.atSize n
      let B := fun (u : Bool) (i : ℕ) =>
        (A p u z n) ^ i * (1 - A p u z n) ^ (m - i) * (m.choose i : ℝ)
      averageRun (makeProtocolM p fC d) n [x, y] [z] (fun _ _ r => f r.bob) =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
          B x i * B y j * f [decide (j < i)] := by
    intro A x y z n f
    let q : Protocol := makeProtocolM p fC d
    let m := n * d.atSize n
    let M := 2 * m
    let c := p.coins n
    have hqCoins : q.coins n = m * c + m * c := by simp [q, makeProtocolM, m, c]; ring
    unfold averageRun
    rw [hqCoins]
    let splitJoin : (Fin m → Bits) → (Fin m → Bits) → Fin M → Bits := fun u0 u1 s =>
      if h : s.val < m then u0 ⟨s.val, h⟩ else u1 ⟨s.val - m, by omega⟩
    have hJoinFlatten : ∀ (u0 u1 : Fin m → Bits),
        (List.ofFn u0).flatten ++ (List.ofFn u1).flatten = (List.ofFn (splitJoin u0 u1)).flatten := by
      intro u0 u1
      rw [← List.flatten_append]
      congr 1
      apply List.ext_getElem
      · simp [List.length_ofFn, M]; omega
      · intro k hk1 hk2
        simp only [List.length_append, List.length_ofFn] at hk1
        by_cases hkm : k < m
        · rw [List.getElem_append_left (by simp [List.length_ofFn, hkm])]
          simp [splitJoin, hkm, List.getElem_ofFn]
        · rw [List.getElem_append_right (by simp [List.length_ofFn]; omega)]
          simp [splitJoin, hkm, List.getElem_ofFn]
    -- Split `a` into `(a0, a1)` and `b` into `(b0, b1)`, then convert to `uniformMeanVec m c`
    have hSplitVec :
        (uniformMean (m * c + m * c) fun a => uniformMean (m * c + m * c) fun b =>
          f (interaction q n [x, y] [z] a b).bob) =
        uniformMeanVec m c fun a0 => uniformMeanVec m c fun b0 =>
          uniformMeanVec m c fun a1 => uniformMeanVec m c fun b1 =>
            let iCnt := (Finset.univ.filter (fun s : Fin m =>
              (interaction p n [x, false] [z] (a0 s) (b0 s)).bob = [true])).card
            let jCnt := (Finset.univ.filter (fun s : Fin m =>
              (interaction p n [y, false] [z] (a1 s) (b1 s)).bob = [true])).card
            f [decide (jCnt < iCnt)] := by
      let FA : Bits → Bits → ℝ := fun aL aR =>
        uniformMean (m * c + m * c) fun b => f (interaction q n [x, y] [z] (aL ++ aR) b).bob
      have hA : (fun a : Bits => uniformMean (m * c + m * c) fun b => f (interaction q n [x, y] [z] a b).bob) =
          (fun a : Bits => FA (a.take (m * c)) (a.drop (m * c))) := by
        funext a; simp only [FA, List.take_append_drop]
      rw [hA, uniformMean_split (m * c) (m * c) FA]
      let FA0 : (Fin m → Bits) → ℝ := fun a0 =>
        uniformMeanVec m c fun a1 => uniformMean (m * c + m * c) fun b =>
          f (interaction q n [x, y] [z] ((List.ofFn a0).flatten ++ (List.ofFn a1).flatten) b).bob
      have hVecA0 :
          (uniformMean (m * c) fun aL => uniformMean (m * c) fun aR =>
            uniformMean (m * c + m * c) fun b => f (interaction q n [x, y] [z] (aL ++ aR) b).bob) =
          uniformMeanVec m c FA0 := by
        rw [← uniformMean_mul_eq_vec m c FA0]
        apply uniformMean_congr; intro aLFn
        let a0 : Fin m → Bits := fun s => ((List.ofFn aLFn).drop (s.val * c)).take c
        have haL : List.ofFn aLFn = (List.ofFn a0).flatten := (flatten_ofFn_eq_ofFn _ List.length_ofFn).symm
        let FA1 : (Fin m → Bits) → ℝ := fun a1 =>
          uniformMean (m * c + m * c) fun b =>
            f (interaction q n [x, y] [z] ((List.ofFn a0).flatten ++ (List.ofFn a1).flatten) b).bob
        change uniformMean (m * c) (fun aR => uniformMean (m * c + m * c) fun b =>
            f (interaction q n [x, y] [z] (List.ofFn aLFn ++ aR) b).bob) = uniformMeanVec m c FA1
        rw [← uniformMean_mul_eq_vec m c FA1]
        apply uniformMean_congr; intro aRFn
        let a1 : Fin m → Bits := fun s => ((List.ofFn aRFn).drop (s.val * c)).take c
        have haR : List.ofFn aRFn = (List.ofFn a1).flatten := (flatten_ofFn_eq_ofFn _ List.length_ofFn).symm
        dsimp only [FA1]
        rw [← haL, ← haR]
      rw [hVecA0]
      have hInnerB :
          uniformMeanVec m c FA0 =
          uniformMeanVec m c fun a0 => uniformMeanVec m c fun a1 =>
            uniformMeanVec m c fun b0 => uniformMeanVec m c fun b1 =>
              let iCnt := (Finset.univ.filter (fun s : Fin m =>
                (interaction p n [x, false] [z] (a0 s) (b0 s)).bob = [true])).card
              let jCnt := (Finset.univ.filter (fun s : Fin m =>
                (interaction p n [y, false] [z] (a1 s) (b1 s)).bob = [true])).card
              f [decide (jCnt < iCnt)] := by
        apply uniformMeanVec_congr; intro a0Fn
        apply uniformMeanVec_congr; intro a1Fn
        let a0 := fun s : Fin m => List.ofFn (a0Fn s)
        let a1 := fun s : Fin m => List.ofFn (a1Fn s)
        let FB : Bits → Bits → ℝ := fun bL bR =>
          f (interaction q n [x, y] [z] ((List.ofFn a0).flatten ++ (List.ofFn a1).flatten) (bL ++ bR)).bob
        have hB : (fun b : Bits => f (interaction q n [x, y] [z] ((List.ofFn a0).flatten ++ (List.ofFn a1).flatten) b).bob) =
            (fun b : Bits => FB (b.take (m * c)) (b.drop (m * c))) := by
          funext b; simp only [FB, List.take_append_drop]
        change uniformMean (m * c + m * c) _ = _
        rw [hB, uniformMean_split (m * c) (m * c) FB]
        let FB0 : (Fin m → Bits) → ℝ := fun b0 =>
          uniformMeanVec m c fun b1 =>
            let iCnt := (Finset.univ.filter (fun s : Fin m =>
              (interaction p n [x, false] [z] (a0 s) (b0 s)).bob = [true])).card
            let jCnt := (Finset.univ.filter (fun s : Fin m =>
              (interaction p n [y, false] [z] (a1 s) (b1 s)).bob = [true])).card
            f [decide (jCnt < iCnt)]
        rw [← uniformMean_mul_eq_vec m c FB0]
        apply uniformMean_congr; intro bLFn
        let b0 : Fin m → Bits := fun s => ((List.ofFn bLFn).drop (s.val * c)).take c
        have hbL : List.ofFn bLFn = (List.ofFn b0).flatten := (flatten_ofFn_eq_ofFn _ List.length_ofFn).symm
        have hb0L : ∀ s : Fin m, (b0 s).length = c := fun s => by
          simp only [b0, List.length_take, List.length_drop, List.length_ofFn]
          have := Nat.mul_le_mul_right c (show s.val + 1 ≤ m by omega)
          rw [Nat.succ_mul] at this; omega
        let FB1 : (Fin m → Bits) → ℝ := fun b1 =>
          let iCnt := (Finset.univ.filter (fun s : Fin m =>
            (interaction p n [x, false] [z] (a0 s) (b0 s)).bob = [true])).card
          let jCnt := (Finset.univ.filter (fun s : Fin m =>
            (interaction p n [y, false] [z] (a1 s) (b1 s)).bob = [true])).card
          f [decide (jCnt < iCnt)]
        change uniformMean (m * c) (fun bR =>
            f (interaction q n [x, y] [z] ((List.ofFn a0).flatten ++ (List.ofFn a1).flatten) (List.ofFn bLFn ++ bR)).bob) =
          uniformMeanVec m c FB1
        rw [← uniformMean_mul_eq_vec m c FB1]
        apply uniformMean_congr; intro bRFn
        let b1 : Fin m → Bits := fun s => ((List.ofFn bRFn).drop (s.val * c)).take c
        have hbR : List.ofFn bRFn = (List.ofFn b1).flatten := (flatten_ofFn_eq_ofFn _ List.length_ofFn).symm
        have hb1L : ∀ s : Fin m, (b1 s).length = c := fun s => by
          simp only [b1, List.length_take, List.length_drop, List.length_ofFn]
          have := Nat.mul_le_mul_right c (show s.val + 1 ≤ m by omega)
          rw [Nat.succ_mul] at this; omega
        have haS : ∀ s : Fin M, (splitJoin a0 a1 s).length = c := fun s => by
          dsimp only [splitJoin]; split_ifs <;> exact List.length_ofFn
        have hbS : ∀ s : Fin M, (splitJoin b0 b1 s).length = c := fun s => by
          dsimp only [splitJoin]; split_ifs with h
          · exact hb0L ⟨s.val, h⟩
          · exact hb1L ⟨s.val - m, by omega⟩
        conv_lhs => rw [hbL, hbR, hJoinFlatten a0 a1, hJoinFlatten b0 b1]
        have hInt := interaction_makeProtocolM p fC d hfC_eq n x y z (splitJoin a0 a1) (splitJoin b0 b1) haS hbS
        dsimp only at hInt
        rw [hInt.2.2]
        dsimp only [FB1]
        have hIeq : (Finset.univ.filter (fun s : Fin m =>
            (interaction p n [if s.val < m then x else y, false] [z]
              (splitJoin a0 a1 ⟨s.val, by omega⟩) (splitJoin b0 b1 ⟨s.val, by omega⟩)).bob = [true])) =
            (Finset.univ.filter (fun s : Fin m =>
              (interaction p n [x, false] [z] (a0 s) (b0 s)).bob = [true])) := by
          ext s; simp [splitJoin]
        have hJeq : (Finset.univ.filter (fun s : Fin m =>
            (interaction p n [if m + s.val < m then x else y, false] [z]
              (splitJoin a0 a1 ⟨m + s.val, by omega⟩) (splitJoin b0 b1 ⟨m + s.val, by omega⟩)).bob = [true])) =
            (Finset.univ.filter (fun s : Fin m =>
              (interaction p n [y, false] [z] (a1 s) (b1 s)).bob = [true])) := by
          ext s
          simp [splitJoin]
        rw [hIeq, hJeq]
      rw [hInnerB]
      conv_lhs =>
        arg 3; ext a0
        rw [uniformMeanVec_comm]
    rw [hSplitVec]
    let Px : Bits → Bits → Bool := fun a b => decide ((interaction p n [x, false] [z] a b).bob = [true])
    let Py : Bits → Bits → Bool := fun a b => decide ((interaction p n [y, false] [z] a b).bob = [true])
    have hInnerBinom :
        (uniformMeanVec m c fun a0 => uniformMeanVec m c fun b0 =>
          uniformMeanVec m c fun a1 => uniformMeanVec m c fun b1 =>
            let iCnt := (Finset.univ.filter (fun s : Fin m =>
              (interaction p n [x, false] [z] (a0 s) (b0 s)).bob = [true])).card
            let jCnt := (Finset.univ.filter (fun s : Fin m =>
              (interaction p n [y, false] [z] (a1 s) (b1 s)).bob = [true])).card
            f [decide (jCnt < iCnt)]) =
        uniformMeanVec m c fun a0 => uniformMeanVec m c fun b0 =>
          let iCnt := (Finset.univ.filter (fun s : Fin m => Px (a0 s) (b0 s) = true)).card
          ∑ j ∈ Finset.range (m + 1),
            (averageRun p n [y, false] [z] (fun _ _ r => if r.bob = [true] then 1 else 0)) ^ j *
            (1 - averageRun p n [y, false] [z] (fun _ _ r => if r.bob = [true] then 1 else 0)) ^ (m - j) *
            (m.choose j : ℝ) * f [decide (j < iCnt)] := by
      apply uniformMeanVec_congr; intro a0Fn
      apply uniformMeanVec_congr; intro b0Fn
      let iCnt := (Finset.univ.filter (fun s : Fin m =>
        (interaction p n [x, false] [z] (List.ofFn (a0Fn s)) (List.ofFn (b0Fn s))).bob = [true])).card
      have hPy := uniformMeanVec_binom m c Py (fun j => f [decide (j < iCnt)])
      have hEqPy : ∀ (a1 b1 : Fin m → Bits),
          (Finset.univ.filter (fun s : Fin m => (interaction p n [y, false] [z] (a1 s) (b1 s)).bob = [true])).card =
            (Finset.univ.filter (fun s : Fin m => Py (a1 s) (b1 s) = true)).card := by
        intro a1 b1; congr 1; ext s; simp [Py]
      have hEqPx : iCnt = (Finset.univ.filter (fun s : Fin m => Px (List.ofFn (a0Fn s)) (List.ofFn (b0Fn s)) = true)).card := by
        dsimp only [iCnt]; congr 1; ext s; simp [Px]
      rw [← hEqPx]
      have hC : (uniformMeanVec m c fun a1 => uniformMeanVec m c fun b1 =>
            f [decide ((Finset.univ.filter (fun s : Fin m =>
              (interaction p n [y, false] [z] (a1 s) (b1 s)).bob = [true])).card < iCnt)]) =
          uniformMeanVec m c fun a1 => uniformMeanVec m c fun b1 =>
            f [decide ((Finset.univ.filter (fun s : Fin m => Py (a1 s) (b1 s) = true)).card < iCnt)] := by
        apply uniformMeanVec_congr; intro a1Fn; apply uniformMeanVec_congr; intro b1Fn
        rw [hEqPy]
      rw [hC, hPy]
      have hAlphaY : (uniformMean c fun a => uniformMean c fun b => if Py a b = true then (1 : ℝ) else 0) =
          averageRun p n [y, false] [z] (fun _ _ r => if r.bob = [true] then 1 else 0) := by
        unfold averageRun; apply uniformMean_congr; intro a; apply uniformMean_congr; intro b; simp [Py]
      rw [hAlphaY]
    rw [hInnerBinom]
    have hOuter := uniformMeanVec_binom m c Px (fun i =>
      ∑ j ∈ Finset.range (m + 1),
        (averageRun p n [y, false] [z] (fun _ _ r => if r.bob = [true] then 1 else 0)) ^ j *
        (1 - averageRun p n [y, false] [z] (fun _ _ r => if r.bob = [true] then 1 else 0)) ^ (m - j) *
        (m.choose j : ℝ) * f [decide (j < i)])
    rw [hOuter]
    have hAlphaX : (uniformMean c fun a => uniformMean c fun b => if Px a b = true then (1 : ℝ) else 0) =
        averageRun p n [x, false] [z] (fun _ _ r => if r.bob = [true] then 1 else 0) := by
      unfold averageRun; apply uniformMean_congr; intro a; apply uniformMean_congr; intro b; simp [Px]
    rw [hAlphaX]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [A, m]
    unfold averageRun
    ring

private lemma countBool_range_two_mul_left (m : ℕ) (f : ℕ → Bool) (g : Fin m → Bool)
    (hfg : ∀ (s : ℕ) (hs : s < m), f s = g ⟨s, hs⟩) :
    countBool ((List.range (2 * m)).map (fun s => decide (s < m) && f s)) =
      (Finset.univ.filter (fun s : Fin m => g s = true)).card := by
  have hsplitM : List.range (2 * m) = List.range m ++ (List.range m).map (fun s => m + s) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      by_cases hkm : k < m
      · rw [List.getElem_append_left (by simp [hkm])]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hsplitM, List.map_append, countBool_eq_countP, List.countP_append]
  have h2nd : ((List.map (fun s => m + s) (List.range m)).map
      (fun s => decide (s < m) && f s)).countP id = 0 := by
    rw [List.countP_eq_zero]
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    rw [List.mem_map] at hs
    obtain ⟨k, _, rfl⟩ := hs
    have : ¬ (m + k < m) := by omega
    simp [this]
  rw [h2nd, Nat.add_zero, ← countBool_eq_countP]
  have h1st : (List.range m).map (fun s => decide (s < m) && f s) =
      (List.range m).map (fun s => if hsm : s < m then g ⟨s, hsm⟩ else false) := by
    apply List.map_congr_left; intro s hsm
    rw [List.mem_range] at hsm
    rw [dif_pos hsm, decide_eq_true hsm, Bool.true_and, hfg s hsm]
  rw [h1st, countBool_fin_eq_card g]

private lemma countBool_range_two_mul_right (m : ℕ) (f : ℕ → Bool) (g : Fin m → Bool)
    (hfg : ∀ (s : ℕ) (hs : s < m), f (m + s) = g ⟨s, hs⟩) :
    countBool ((List.range (2 * m)).map (fun s => !(decide (s < m)) && f s)) =
      (Finset.univ.filter (fun s : Fin m => g s = true)).card := by
  have hsplitM : List.range (2 * m) = List.range m ++ (List.range m).map (fun s => m + s) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      by_cases hkm : k < m
      · rw [List.getElem_append_left (by simp [hkm])]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hsplitM, List.map_append, countBool_eq_countP, List.countP_append]
  have h1st : ((List.range m).map (fun s => !(decide (s < m)) && f s)).countP id = 0 := by
    rw [List.countP_eq_zero]
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    rw [List.mem_range] at hs
    simp [hs]
  rw [h1st, Nat.zero_add, ← countBool_eq_countP, List.map_map]
  have h2nd : (List.range m).map (fun s => !(decide (m + s < m)) && f (m + s)) =
      (List.range m).map (fun s => if hsm : s < m then g ⟨s, hsm⟩ else false) := by
    apply List.map_congr_left; intro s hsm
    rw [List.mem_range] at hsm
    have hnot : ¬ (m + s < m) := by omega
    rw [dif_pos hsm, decide_eq_false hnot, Bool.not_false, Bool.true_and, hfg s hsm]
  change countBool ((List.range m).map (fun s => !(decide (m + s < m)) && f (m + s))) = _
  rw [h2nd, countBool_fin_eq_card g]

private def hybProfDef (d : Budget) (x y z x' y' z' : Bool) (n k : ℕ)
    (s : Fin (2 * (n * d.atSize n))) : Bool × Bool :=
  let m := n * d.atSize n
  (if s.val < m then (if s.val < k then x' else x) else (if s.val < k then y' else y),
   if s.val < k then z' else z)

private noncomputable def HProfDef (p : Protocol) (d : Budget) (score : ℕ → Bits → ℝ)
    (b x y z : Bool) (n : ℕ) (prof : Fin (2 * (n * d.atSize n)) → Bool × Bool) : ℝ :=
  let m := n * d.atSize n
  let M := 2 * m
  uniformMeanVec M (p.coins n) fun as =>
  uniformMeanVec M (p.coins n) fun bs =>
    let rs : Fin M → Result := fun s => interaction p n [(prof s).1, false] [(prof s).2] (as s) (bs s)
    let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
    let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
    let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
    let view := if b
      then pack [ones n, [z], (List.ofFn bs).flatten, tr, [decide (jCnt < iCnt)]]
      else pack [ones n, [x, y], (List.ofFn as).flatten, tr, []]
    score n view

private lemma makeProtocolM_hybrid_end (p : Protocol) (d : Budget) {fC : Bits → Bits}
    (hfC_eq : ∀ n : ℕ, fC (ones n) = ones (p.coins n))
    (score : ℕ → Bits → ℝ) (b x y z x' y' z' u v w : Bool) (n k : ℕ)
    (hMatch : if b then w = z else u = x ∧ v = y)
    (hProfEq : ∀ s : Fin (2 * (n * d.atSize n)),
      hybProfDef d x y z x' y' z' n k s = (if s.val < n * d.atSize n then u else v, w)) :
    averageRun (makeProtocolM p fC d) n [u, v] [w] (fun a bC r =>
      score n (if b then pack [ones n, [w], bC, r.transcript, r.bob]
               else pack [ones n, [u, v], a, r.transcript, r.alice])) =
    HProfDef p d score b x y z n (hybProfDef d x y z x' y' z' n k) := by
  let q := makeProtocolM p fC d
  let m := n * d.atSize n
  let M := 2 * m
  let c := p.coins n
  have hqC : q.coins n = M * c := rfl
  unfold averageRun HProfDef
  rw [hqC]
  let FA : (Fin M → Bits) → ℝ := fun as =>
    uniformMeanVec M c fun bs =>
      let rs : Fin M → Result := fun s =>
        interaction p n [(hybProfDef d x y z x' y' z' n k s).1, false]
          [(hybProfDef d x y z x' y' z' n k s).2] (as s) (bs s)
      let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
      let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
      let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
      score n (if b then pack [ones n, [z], (List.ofFn bs).flatten, tr, [decide (jCnt < iCnt)]]
               else pack [ones n, [x, y], (List.ofFn as).flatten, tr, []])
  change uniformMean (M * c) _ = uniformMeanVec M c FA
  rw [← uniformMean_mul_eq_vec M c FA]
  apply uniformMean_congr; intro aFn
  let as : Fin M → Bits := fun s => ((List.ofFn aFn).drop (s.val * c)).take c
  have haEq : List.ofFn aFn = (List.ofFn as).flatten := (flatten_ofFn_eq_ofFn _ List.length_ofFn).symm
  have hasL : ∀ s : Fin M, (as s).length = c := fun s => by
    simp only [as, List.length_take, List.length_drop, List.length_ofFn]
    have := Nat.mul_le_mul_right c (show s.val + 1 ≤ M by omega)
    rw [Nat.succ_mul] at this; omega
  let FB : (Fin M → Bits) → ℝ := fun bs =>
    let rs : Fin M → Result := fun s =>
      interaction p n [(hybProfDef d x y z x' y' z' n k s).1, false]
        [(hybProfDef d x y z x' y' z' n k s).2] (as s) (bs s)
    let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
    let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
    let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
    score n (if b then pack [ones n, [z], (List.ofFn bs).flatten, tr, [decide (jCnt < iCnt)]]
             else pack [ones n, [x, y], (List.ofFn as).flatten, tr, []])
  change uniformMean (M * c) _ = uniformMeanVec M c FB
  rw [← uniformMean_mul_eq_vec M c FB]
  apply uniformMean_congr; intro bFn
  let bs : Fin M → Bits := fun s => ((List.ofFn bFn).drop (s.val * c)).take c
  have hbEq : List.ofFn bFn = (List.ofFn bs).flatten := (flatten_ofFn_eq_ofFn _ List.length_ofFn).symm
  have hbsL : ∀ s : Fin M, (bs s).length = c := fun s => by
    simp only [bs, List.length_take, List.length_drop, List.length_ofFn]
    have := Nat.mul_le_mul_right c (show s.val + 1 ≤ M by omega)
    rw [Nat.succ_mul] at this; omega
  change score n (if b then pack [ones n, [w], List.ofFn bFn,
      (interaction q n [u, v] [w] (List.ofFn aFn) (List.ofFn bFn)).transcript,
      (interaction q n [u, v] [w] (List.ofFn aFn) (List.ofFn bFn)).bob]
    else pack [ones n, [u, v], List.ofFn aFn,
      (interaction q n [u, v] [w] (List.ofFn aFn) (List.ofFn bFn)).transcript,
      (interaction q n [u, v] [w] (List.ofFn aFn) (List.ofFn bFn)).alice]) = FB bs
  conv_lhs => rw [haEq, hbEq]
  have hInt := interaction_makeProtocolM p fC d hfC_eq n u v w as bs hasL hbsL
  dsimp only [FB] at hInt ⊢
  rw [hInt.1, hInt.2.1, hInt.2.2]
  have hRsEq : ∀ s : Fin M,
      interaction p n [if s.val < n * d.atSize n then u else v, false] [w] (as s) (bs s) =
      interaction p n [(hybProfDef d x y z x' y' z' n k s).1, false]
        [(hybProfDef d x y z x' y' z' n k s).2] (as s) (bs s) := by
    intro s; rw [hProfEq s]
  have hRsEqNat : ∀ (idx : ℕ) (hidx : idx < M),
      interaction p n [if idx < n * d.atSize n then u else v, false] [w] (as ⟨idx, hidx⟩) (bs ⟨idx, hidx⟩) =
      interaction p n [(hybProfDef d x y z x' y' z' n k ⟨idx, hidx⟩).1, false]
        [(hybProfDef d x y z x' y' z' n k ⟨idx, hidx⟩).2] (as ⟨idx, hidx⟩) (bs ⟨idx, hidx⟩) := by
    intro idx hidx; rw [hProfEq ⟨idx, hidx⟩]
  simp only [hRsEq, hRsEqNat]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hMatch ⊢
    rw [hMatch.1, hMatch.2]
  · simp only [↓reduceIte] at hMatch ⊢
    rw [hMatch]

private lemma makeProtocolM_wrap_eval
    (p : Protocol) (fC fT fD : Bits → Bits) (d bL : Budget) (dT : Draw Bits Bool)
    (adv : ℕ → Bits) (b x y z x' y' z' i uBit wBit : Bool) (n jn K : ℕ)
    (hfC_eq : ∀ n : ℕ, fC (ones n) = ones (p.coins n))
    (hfT_eq : ∀ n : ℕ, fT (ones n) = ones (p.turns n))
    (hbL : ∀ n : ℕ, p.limit n ≤ bL.atSize n)
    (hfD_eq : ∀ (w r : Bits), r.length = dT.coins.atSize w.length → fD (pack [w, r]) = [dT.run w r])
    (hjn : jn < n * d.atSize n)
    (aI bI : Bits) (aAllFn bAllFn : Fin (2 * (n * d.atSize n) * p.coins n) → Bool)
    (tail : Bits)
    (h2MCK : 2 * (2 * (n * d.atSize n)) * p.coins n ≤ K)
    (hCLeK : p.coins n ≤ K)
    (hRsTrLe : ∀ (s : Fin (2 * (n * d.atSize n))),
      let m := n * d.atSize n
      let M := 2 * m
      let c := p.coins n
      let slotNat : ℕ := if i then m + jn else jn
      let slot : Fin M := ⟨slotNat, by dsimp only [slotNat, M, m]; cases i <;> simp <;> omega⟩
      let prof := Function.update (hybProfDef d x y z x' y' z' n slotNat) slot (uBit, wBit)
      let as' := Function.update (fun s : Fin M => ((List.ofFn aAllFn).drop (s.val * c)).take c) slot aI
      let bs' := Function.update (fun s : Fin M => ((List.ofFn bAllFn).drop (s.val * c)).take c) slot bI
      (interaction p n [(prof s).1, false] [(prof s).2] (as' s) (bs' s)).transcript.length ≤ p.limit n)
    (hkDLe :
      let m := n * d.atSize n
      let M := 2 * m
      let c := p.coins n
      let slotNat : ℕ := if i then m + jn else jn
      let slot : Fin M := ⟨slotNat, by dsimp only [slotNat, M, m]; cases i <;> simp <;> omega⟩
      let prof := Function.update (hybProfDef d x y z x' y' z' n slotNat) slot (uBit, wBit)
      let as' := Function.update (fun s : Fin M => ((List.ofFn aAllFn).drop (s.val * c)).take c) slot aI
      let bs' := Function.update (fun s : Fin M => ((List.ofFn bAllFn).drop (s.val * c)).take c) slot bI
      let rs : Fin M → Result := fun s => interaction p n [(prof s).1, false] [(prof s).2] (as' s) (bs' s)
      let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
      let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
      let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
      let fullView := if b
        then pack [ones n, [z], (List.ofFn bs').flatten, tr, [decide (jCnt < iCnt)]]
        else pack [ones n, [x, y], (List.ofFn as').flatten, tr, []]
      let dInp := pack [ones n, adv n, fullView]
      dT.coins.atSize dInp.length ≤ K - 2 * M * c)
    (htailL : tail.length = K - 2 * (2 * (n * d.atSize n)) * p.coins n) :
    let m := n * d.atSize n
    let M := 2 * m
    let c := p.coins n
    let slotNat : ℕ := if i then m + jn else jn
    let slot : Fin M := ⟨slotNat, by dsimp only [slotNat, M, m]; cases i <;> simp <;> omega⟩
    let prof := Function.update (hybProfDef d x y z x' y' z' n slotNat) slot (uBit, wBit)
    let as' := Function.update (fun s : Fin M => ((List.ofFn aAllFn).drop (s.val * c)).take c) slot aI
    let bs' := Function.update (fun s : Fin M => ((List.ofFn bAllFn).drop (s.val * c)).take c) slot bI
    let rs : Fin M → Result := fun s => interaction p n [(prof s).1, false] [(prof s).2] (as' s) (bs' s)
    let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
    let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
    let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
    let fullView := if b
      then pack [ones n, [z], (List.ofFn bs').flatten, tr, [decide (jCnt < iCnt)]]
      else pack [ones n, [x, y], (List.ofFn as').flatten, tr, []]
    let dInp := pack [ones n, adv n, fullView]
    let kD := dT.coins.atSize dInp.length
    let rI := interaction p n [uBit, false] [wBit] aI bI
    let wI := if b then pack [ones n, [wBit], bI, rI.transcript, rI.bob]
              else pack [ones n, [uBit, false], aI, rI.transcript, rI.alice]
    let advU := pack [adv n, ones (min jn m)]
    let inp := pack [ones n, advU, wI]
    wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i inp
      (List.ofFn aAllFn ++ (List.ofFn bAllFn ++ tail)) =
    dT.run dInp (tail.take kD) := by
  intro m M c slotNat slot prof as' bs' rs tr iCnt jCnt fullView dInp kD rI wI advU inp
  have h2MC : 2 * M * c = M * c + M * c := by ring
  have h2MCK' : 2 * M * c ≤ K := h2MCK
  have hCLeK' : c ≤ K := hCLeK
  have htailL' : tail.length = K - 2 * M * c := htailL
  have hkDLe' : kD ≤ K - 2 * M * c := hkDLe
  have hALen : (List.ofFn aAllFn).length = M * c := List.length_ofFn
  have hBLen : (List.ofFn bAllFn).length = M * c := List.length_ofFn
  let as : Fin M → Bits := fun s => ((List.ofFn aAllFn).drop (s.val * c)).take c
  let bs : Fin M → Bits := fun s => ((List.ofFn bAllFn).drop (s.val * c)).take c
  set rFull := List.ofFn aAllFn ++ (List.ofFn bAllFn ++ tail)
  have hRFullLen : rFull.length = K := by
    simp [rFull, hALen, hBLen, htailL']; omega
  have hu0 : unpackOne inp = (ones n, pack [advU, wI]) := unpackOne_pack_cons (ones n) [advU, wI]
  have hu1 : unpackOne (pack [advU, wI]) = (advU, pack [wI]) := unpackOne_pack_cons advU [wI]
  have hu2 : unpackOne (pack [wI]) = (wI, []) := unpackOne_pack_cons wI []
  have haP0 : unpackOne advU = (adv n, pack [ones (min jn m)]) :=
    unpackOne_pack_cons (adv n) [ones (min jn m)]
  have haP1 : unpackOne (pack [ones (min jn m)]) = (ones (min jn m), []) :=
    unpackOne_pack_cons (ones (min jn m)) []
  have hMinEq : min jn m = jn := Nat.min_eq_left (Nat.le_of_lt hjn)
  have hMapOnes : (ones n).map (fun _ => true) = ones n := by simp [ones]
  have hOnesM : onesM d (ones n) = ones m := by rw [onesM_eq_ones]; simp [ones, m]
  have hMlen : (ones m).length = m := List.length_replicate
  have h2Mlen : (ones m ++ ones m).length = M := by simp [M, hMlen]; omega
  have hLenC : (ones c).length = c := List.length_replicate
  have hLenT : (ones (p.turns n)).length = p.turns n := List.length_replicate
  have hUnpackWI :
      let q0 := unpackOne wI
      let q1 := unpackOne q0.2
      let q2 := unpackOne q1.2
      let q3 := unpackOne q2.2
      q2.1 = (if b then bI else aI) ∧ q3.1 = rI.transcript ∧ (unpackOne q3.2).1 = (if b then rI.bob else rI.alice) := by
    dsimp only [wI]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [unpackOne_pack_cons, unpackOne_pack_cons, unpackOne_pack_cons, unpackOne_pack_cons, unpackOne_pack_cons]
      exact ⟨rfl, rfl, rfl⟩
    · simp only [↓reduceIte]
      rw [unpackOne_pack_cons, unpackOne_pack_cons, unpackOne_pack_cons, unpackOne_pack_cons, unpackOne_pack_cons]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hSeedEq, hTrIEq, hOutIEq⟩ := hUnpackWI
  let qParsed : WrapMParsed :=
    ((((ones n, adv n), (if b then bI else aI, (rI.transcript, if b then rI.bob else rI.alice))),
      (rFull, (c, m))), ((M, slotNat), (List.range M, List.range (p.turns n))))
  have hParsed : parseWrapMInput fC fT d i (inp, rFull) = qParsed := by
    dsimp only [parseWrapMInput, qParsed, slotNat]
    rw [hu0]; dsimp only
    rw [hMapOnes, hu1]; dsimp only
    rw [hu2, haP0]; dsimp only
    rw [haP1, hMinEq]; dsimp only
    rw [hfC_eq n, hfT_eq n, hOnesM, hMlen, h2Mlen, hLenC, hLenT, hSeedEq, hTrIEq, hOutIEq]
    have hJLen : (ones jn).length = jn := List.length_replicate
    rw [hJLen]
  have hSlotEval : ∀ (s : ℕ) (hsM : s < M),
      wrapMSlotData p bL b x y z x' y' z' qParsed s =
        ((if b then bs' ⟨s, hsM⟩ else as' ⟨s, hsM⟩, (rs ⟨s, hsM⟩).transcript),
         if b then (rs ⟨s, hsM⟩).bob else (if s = slotNat then rI.alice else (rs ⟨s, hsM⟩).bob)) := by
    intro s hsM
    dsimp only [wrapMSlotData, qParsed]
    by_cases hss : s = slotNat
    · subst hss
      have hsFin : (⟨slotNat, hsM⟩ : Fin M) = slot := rfl
      simp only [decide_true, ↓reduceIte]
      have hasS : as' ⟨slotNat, hsM⟩ = aI := by rw [hsFin]; simp [as']
      have hbsS : bs' ⟨slotNat, hsM⟩ = bI := by rw [hsFin]; simp [bs']
      have hrsS : rs ⟨slotNat, hsM⟩ = rI := by
        dsimp only [rs]; rw [hsFin]; simp [prof, as', bs', rI]
      rw [hasS, hbsS, hrsS]
    · have hsNe : (⟨s, hsM⟩ : Fin M) ≠ slot := fun h => hss (congrArg Fin.val h)
      simp only [hss, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [filterRange_eq_range rFull c (by omega)]
      have haSl : (List.range c).map (fun k => rFull[s * c + k]?.getD false) = as ⟨s, hsM⟩ := by
        have hlt : s * c + c ≤ M * c := by
          have := Nat.mul_le_mul_right c (show s + 1 ≤ M by omega)
          rw [Nat.succ_mul] at this; exact this
        rw [sliceRange_shift_eq_drop_take rFull (s * c) c (by omega)]
        dsimp only [rFull, as]
        rw [List.drop_append_of_le_length (by rw [hALen]; omega),
          List.take_append_of_le_length (by simp [List.length_drop, hALen]; omega)]
      have hbSl : (List.range c).map (fun k => rFull[(M + s) * c + k]?.getD false) = bs ⟨s, hsM⟩ := by
        have hlt : s * c + c ≤ M * c := by
          have := Nat.mul_le_mul_right c (show s + 1 ≤ M by omega)
          rw [Nat.succ_mul] at this; exact this
        rw [sliceRange_shift_eq_drop_take rFull ((M + s) * c) c (by
          have : (M + s) * c + c ≤ 2 * M * c := by rw [Nat.add_mul]; omega
          omega)]
        dsimp only [rFull, bs]
        have hDropA : (List.ofFn aAllFn ++ (List.ofFn bAllFn ++ tail)).drop (M * c) =
            List.ofFn bAllFn ++ tail := by
          rw [List.drop_append]; simp [hALen]
        rw [Nat.add_mul, ← List.drop_drop, hDropA,
          List.drop_append_of_le_length (by rw [hBLen]; omega),
          List.take_append_of_le_length (by simp [List.length_drop, hBLen]; omega)]
      rw [haSl, hbSl]
      have hProfS : prof ⟨s, hsM⟩ =
          (if decide (s < m) then (if decide (s < slotNat) then x' else x)
           else (if decide (s < slotNat) then y' else y),
           if decide (s < slotNat) then z' else z) := by
        dsimp only [prof, m]
        rw [Function.update_of_ne hsNe]
        simp only [hybProfDef, decide_eq_true_eq]
      have hasS : as' ⟨s, hsM⟩ = as ⟨s, hsM⟩ := Function.update_of_ne hsNe _ _
      have hbsS : bs' ⟨s, hsM⟩ = bs ⟨s, hsM⟩ := Function.update_of_ne hsNe _ _
      have hTrB : (pack (historyAt p n
          [if decide (s < m) then (if decide (s < slotNat) then x' else x)
           else (if decide (s < slotNat) then y' else y), false]
          [if decide (s < slotNat) then z' else z] (as ⟨s, hsM⟩) (bs ⟨s, hsM⟩) (p.turns n))).length ≤
          bL.atSize n := by
        have h1 := (hRsTrLe ⟨s, hsM⟩).trans (hbL n)
        dsimp only [interaction] at h1
        change (pack (historyAt p n [(prof ⟨s, hsM⟩).1, false] [(prof ⟨s, hsM⟩).2]
          (as' ⟨s, hsM⟩) (bs' ⟨s, hsM⟩) (p.turns n))).length ≤ bL.atSize n at h1
        rw [hProfS, hasS, hbsS] at h1
        exact h1
      rw [simTr_eq_pack_historyAt p bL n _ _ _ _ (p.turns n) hTrB, pack4_eq]
      have hrsS : rs ⟨s, hsM⟩ = interaction p n
          [if decide (s < m) then (if decide (s < slotNat) then x' else x)
           else (if decide (s < slotNat) then y' else y), false]
          [if decide (s < slotNat) then z' else z] (as ⟨s, hsM⟩) (bs ⟨s, hsM⟩) := by
        dsimp only [rs]; rw [hProfS, hasS, hbsS]
      rw [hrsS, hasS, hbsS]
      cases b <;> rfl
  dsimp only [wrapMRun]
  rw [hParsed]
  dsimp only [runParsedWrapM]
  have hViewEq : wrapMView p bL b x y z x' y' z' qParsed = fullView := by
    let slots := wrapMSlots p bL b x y z x' y' z' qParsed
    have hSlotsEq : slots = (List.range M).map (fun s => wrapMSlotData p bL b x y z x' y' z' qParsed s) := rfl
    have hSeedAllEq : slots.flatMap (fun d0 => d0.1.1) =
        if b then (List.ofFn bs').flatten else (List.ofFn as').flatten := by
      have hflat : ∀ l : List ((Bits × Bits) × Bits),
          l.flatMap (fun d0 => d0.1.1) = (l.map (fun d0 => d0.1.1)).flatten := by
        intro l; induction l with
        | nil => rfl
        | cons a as ih => simp [ih]
      have hmap : slots.map (fun d0 => d0.1.1) =
          List.ofFn (fun s : Fin M => if b then bs' s else as' s) := by
        apply List.ext_getElem
        · simp [hSlotsEq, List.length_ofFn]
        · intro s hs1 hs2
          simp only [hSlotsEq, List.length_map, List.length_range] at hs1
          simp only [hSlotsEq, List.getElem_map, List.getElem_range, List.getElem_ofFn]
          rw [hSlotEval s hs1]
      rw [hflat, hmap]
      cases b <;> simp
    have hTrAllEq : zipManyTr (List.range (p.turns n)) (slots.map (fun d0 => d0.1.2)) = tr := by
      have hmap : slots.map (fun d0 => d0.1.2) = List.ofFn (fun s : Fin M => (rs s).transcript) := by
        apply List.ext_getElem
        · simp [hSlotsEq, List.length_ofFn]
        · intro s hs1 hs2
          simp only [hSlotsEq, List.length_map, List.length_range] at hs1
          simp only [hSlotsEq, List.getElem_map, List.getElem_range, List.getElem_ofFn]
          rw [hSlotEval s hs1]
      rw [hmap]
    have hCmpEq : b = true → wrapMCmp p bL b x y z x' y' z' qParsed = [decide (jCnt < iCnt)] := by
      intro hb
      subst hb
      change [decide
        (countBool ((List.range M).map (fun s => !(decide (s < m)) && isEqTrue (slots[s]?.getD (([], []), [])).2)) <
         countBool ((List.range M).map (fun s => decide (s < m) && isEqTrue (slots[s]?.getD (([], []), [])).2)))] =
        [decide (jCnt < iCnt)]
      have hI : countBool ((List.range M).map (fun s =>
          decide (s < m) && isEqTrue (slots[s]?.getD (([], []), [])).2)) = iCnt := by
        have h1 := countBool_range_two_mul_left m
          (fun s => isEqTrue (slots[s]?.getD (([], []), [])).2)
          (fun s : Fin m => decide ((rs ⟨s.val, by omega⟩).bob = [true]))
          (fun s hsm => by
            have hsM : s < M := by omega
            rw [List.getElem?_eq_getElem (by simp [hSlotsEq, hsM])]
            simp only [hSlotsEq, List.getElem_map, List.getElem_range, Option.getD_some]
            rw [hSlotEval s hsM]
            simp [isEqTrue_eq_decide])
        simpa [M, iCnt] using h1
      have hJ : countBool ((List.range M).map (fun s =>
          !(decide (s < m)) && isEqTrue (slots[s]?.getD (([], []), [])).2)) = jCnt := by
        have h1 := countBool_range_two_mul_right m
          (fun s => isEqTrue (slots[s]?.getD (([], []), [])).2)
          (fun s : Fin m => decide ((rs ⟨m + s.val, by omega⟩).bob = [true]))
          (fun s hsm => by
            have hsM : m + s < M := by omega
            rw [List.getElem?_eq_getElem (by simp [hSlotsEq, hsM])]
            simp only [hSlotsEq, List.getElem_map, List.getElem_range, Option.getD_some]
            rw [hSlotEval (m + s) hsM]
            simp [isEqTrue_eq_decide])
        simpa [M, jCnt] using h1
      apply congrArg (fun d0 => [d0])
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [hI, hJ]
    change (if b then
        pack5 (ones n) [z] (slots.flatMap (fun d0 => d0.1.1))
          (zipManyTr (List.range (p.turns n)) (slots.map (fun d0 => d0.1.2)))
          (wrapMCmp p bL b x y z x' y' z' qParsed)
      else
        pack5 (ones n) [x, y] (slots.flatMap (fun d0 => d0.1.1))
          (zipManyTr (List.range (p.turns n)) (slots.map (fun d0 => d0.1.2))) []) = fullView
    rw [hSeedAllEq, hTrAllEq]
    dsimp only [fullView]
    cases b
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, pack5_eq]
    · rw [hCmpEq rfl, if_pos rfl, if_pos rfl, if_pos rfl, pack5_eq]
  rw [hViewEq]
  dsimp only [qParsed]
  rw [pack3_eq]
  change (fD (pack2 dInp ((filterRange rFull kD).map (fun k => rFull[2 * M * c + k]?.getD false)))).headD false =
    dT.run dInp (tail.take kD)
  rw [filterRange_eq_range rFull kD (by omega),
    sliceRange_shift_eq_drop_take rFull (2 * M * c) kD (by omega)]
  have hDrop2MC : rFull.drop (2 * M * c) = tail := by
    dsimp only [rFull]
    rw [← List.append_assoc]
    have hlenAB : (List.ofFn aAllFn ++ List.ofFn bAllFn).length = 2 * M * c := by
      simp [hALen, hBLen]; omega
    rw [← hlenAB, List.drop_left]
  have hfD_app : fD (pack [dInp, tail.take kD]) = [dT.run dInp (tail.take kD)] :=
    hfD_eq dInp (tail.take kD) (by simp [kD, htailL']; omega)
  rw [hDrop2MC, pack2_eq, hfD_app]
  rfl

private lemma exists_uCoins_budget (bM bC bL bT dCoins : Budget) :
    ∃ (b2MC bView bDInp bDCoin uCoins : Budget),
      (∀ n, (budgetMul ⟨2 * bM.scale, bM.degree⟩ bC).atSize n ≤ b2MC.atSize n) ∧
      (∀ n, (⟨2, 1⟩ : Budget).atSize n + b2MC.atSize n +
          (budgetMul ⟨4 * bM.scale, bM.degree⟩ bL).atSize n +
          (⟨2 * bT.scale, bT.degree⟩ : Budget).atSize n + (⟨30, 0⟩ : Budget).atSize n ≤ bView.atSize n) ∧
      (∀ n, (⟨4, 1⟩ : Budget).atSize n + 2 * bView.atSize n + (⟨10, 0⟩ : Budget).atSize n ≤ bDInp.atSize n) ∧
      (∀ n, dCoins.atSize (bDInp.atSize n) ≤ bDCoin.atSize n) ∧
      (∀ n, b2MC.atSize n + bDCoin.atSize n ≤ uCoins.atSize n) := by
  let b2MC : Budget := budgetMul ⟨2 * bM.scale, bM.degree⟩ bC
  let bView : Budget :=
    budgetAdd (budgetAdd (budgetAdd ⟨2, 1⟩ b2MC)
      (budgetAdd (budgetMul ⟨4 * bM.scale, bM.degree⟩ bL) ⟨2 * bT.scale, bT.degree⟩)) ⟨30, 0⟩
  let bDInp : Budget := budgetAdd (budgetAdd ⟨4, 1⟩ ⟨2 * bView.scale, bView.degree⟩) ⟨10, 0⟩
  let bDCoin : Budget := budgetComp dCoins bDInp
  let uCoins : Budget := budgetAdd b2MC bDCoin
  refine ⟨b2MC, bView, bDInp, bDCoin, uCoins, fun _ => le_rfl, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · have hA1 := budgetAdd_le ⟨2, 1⟩ b2MC n
    have hA2 := budgetAdd_le (budgetMul ⟨4 * bM.scale, bM.degree⟩ bL) ⟨2 * bT.scale, bT.degree⟩ n
    have hA3 := budgetAdd_le (budgetAdd ⟨2, 1⟩ b2MC)
      (budgetAdd (budgetMul ⟨4 * bM.scale, bM.degree⟩ bL) ⟨2 * bT.scale, bT.degree⟩) n
    have hA4 := budgetAdd_le
      (budgetAdd (budgetAdd ⟨2, 1⟩ b2MC) (budgetAdd (budgetMul ⟨4 * bM.scale, bM.degree⟩ bL) ⟨2 * bT.scale, bT.degree⟩))
      ⟨30, 0⟩ n
    dsimp only [bView]; omega
  · have h2V : 2 * bView.atSize n = (⟨2 * bView.scale, bView.degree⟩ : Budget).atSize n := by
      simp [Budget.atSize, Nat.mul_assoc]
    have hA1 := budgetAdd_le ⟨4, 1⟩ ⟨2 * bView.scale, bView.degree⟩ n
    have hA2 := budgetAdd_le (budgetAdd ⟨4, 1⟩ ⟨2 * bView.scale, bView.degree⟩) ⟨10, 0⟩ n
    dsimp only [bDInp]; omega
  · exact budgetComp_le dCoins bDInp n
  · exact budgetAdd_le b2MC bDCoin n

private lemma makeProtocolM_hybrid (p : Protocol) (heff : efficientProtocol p) (hwf : wellFormed p)
    (d : Budget) {fC : Bits → Bits} {bC : Budget} (hfCp : IsPolyTime fC)
    (hfC_eq : ∀ n : ℕ, fC (ones n) = ones (p.coins n)) (hbC : ∀ n : ℕ, p.coins n ≤ bC.atSize n) :
    let V := fun (p : Protocol) (side x y z : Bool) (n : ℕ) (f : Bits → ℝ) =>
      averageRun p n [x, y] [z] fun a b r =>
        f (if side then pack [ones n, [z], b, r.transcript, r.bob]
           else pack [ones n, [x, y], a, r.transcript, r.alice])
    let T := {d : Draw Bits Bool // feasible d id (fun b => [b])} ×
      {a : ℕ → Bits // allowedAdvice a}
    let E := fun (P : Law) (t : T) (n : ℕ) =>
      P n (fun w => expected t.1.val id (pack [ones n, t.2.val n, w]) (fun b => if b then 1 else 0))
    let q := makeProtocolM p fC d
    ∀ (b x y z x' y' z' : Bool), (if b then z = z' else x = x' ∧ y = y') →
    ∀ t : T, ∃ L : Bool → ℕ → ℕ → ℝ,
      (∀ n, let m := n * d.atSize n
            L false n 0 = E (V q b x y z) t n ∧ L false n m = L true n 0 ∧
            L true n m = E (V q b x' y' z') t n) ∧
      ∀ (i : Bool) (j : ℕ → ℕ), ∃ u : T, ∀ n, j n < n * d.atSize n →
        L i n (j n) - L i n (j n + 1) =
          E (V p b (if i then y else x) false z) u n -
          E (V p b (if i then y' else x') false z') u n := by
    intro V T E q b x y z x' y' z' hsame t
    rcases heff with ⟨hSA, hSB, hFA, hFB, hCoins, hTurns, bL, hbL⟩
    have hSAp := isPolyTime_of_polynomialTime hSA
    have hSBp := isPolyTime_of_polynomialTime hSB
    have hFBp := isPolyTime_of_polynomialTime hFB
    obtain ⟨fT, bT, hfTp, hfT_eq, hbT⟩ := fastSize_witness hTurns
    let bM : Budget := ⟨2 * d.scale, d.degree + 1⟩
    have hbM : ∀ n : ℕ, 2 * (n * d.atSize n) ≤ bM.atSize n := by
      intro n
      simp only [bM, Budget.atSize, pow_succ]
      have h1 : n ≤ n + 1 := Nat.le_succ n
      calc 2 * (n * (d.scale * (n + 1) ^ d.degree))
          ≤ 2 * ((n + 1) * (d.scale * (n + 1) ^ d.degree)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h1)
        _ = 2 * d.scale * ((n + 1) ^ d.degree * (n + 1)) := by ring
    rcases t with ⟨⟨dT, hdT⟩, ⟨adv, hadv⟩⟩
    obtain ⟨fD, hfD, hfD_eq⟩ := hdT
    have hfDp := isPolyTime_of_polynomialTime hfD
    obtain ⟨bAdv, hbAdv⟩ := hadv
    let score : ℕ → Bits → ℝ := fun n w =>
      expected dT id (pack [ones n, adv n, w]) (fun yes => if yes then 1 else 0)
    let hybProf := hybProfDef d x y z x' y' z'
    let HProf := HProfDef p d score b x y z
    let L : Bool → ℕ → ℕ → ℝ := fun i n k =>
      if i then HProf n (hybProf n (n * d.atSize n + k)) else HProf n (hybProf n k)
    refine ⟨L, fun n => ⟨?_, ?_, ?_⟩, ?_⟩
    · dsimp only [L, Bool.false_eq_true, ↓reduceIte]
      exact (makeProtocolM_hybrid_end p d hfC_eq score b x y z x' y' z' x y z n 0
        (by by_cases hb : b = true <;> simp [hb]) (fun s => by simp [hybProfDef])).symm
    · dsimp only [L, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun k => HProf n (hybProf n k)) (Nat.add_zero _).symm
    · dsimp only [L, ↓reduceIte]
      have h2m : n * d.atSize n + n * d.atSize n = 2 * (n * d.atSize n) := by omega
      rw [h2m]
      exact (makeProtocolM_hybrid_end p d hfC_eq score b x y z x' y' z' x' y' z' n (2 * (n * d.atSize n))
        (by by_cases hb : b = true <;> simp [hb] at hsame ⊢ <;> tauto)
        (fun s => by simp [hybProfDef, s.isLt])).symm
    · -- Advice-indexed wrapper distinguisher `u` for `(i, j)`
      intro i j
      let advU : ℕ → Bits := fun n => pack [adv n, ones (min (j n) (n * d.atSize n))]
      have hadvU : allowedAdvice advU := by
        refine ⟨budgetAdd (budgetAdd ⟨2 * bAdv.scale, bAdv.degree⟩ bM) ⟨2, 0⟩, fun n => ?_⟩
        have hlen : (advU n).length = 2 * (adv n).length + 1 + (2 * min (j n) (n * d.atSize n) + 1) := by
          simp [advU, pack_cons, pack_nil, ones]; omega
        have h1 : 2 * (adv n).length ≤ (⟨2 * bAdv.scale, bAdv.degree⟩ : Budget).atSize n := by
          have := Nat.mul_le_mul_left 2 (hbAdv n)
          simpa [Budget.atSize, Nat.mul_assoc] using this
        have h2 : 2 * min (j n) (n * d.atSize n) ≤ bM.atSize n :=
          (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)).trans (hbM n)
        have h3 : 2 ≤ (⟨2, 0⟩ : Budget).atSize n := by simp [Budget.atSize]
        have h4 := budgetAdd_le ⟨2 * bAdv.scale, bAdv.degree⟩ bM n
        have h5 := budgetAdd_le (budgetAdd ⟨2 * bAdv.scale, bAdv.degree⟩ bM) ⟨2, 0⟩ n
        omega
      -- Coin budget for `dU`: `2 * M * c + dT.coins.atSize dInp.length`
      obtain ⟨b2MC, bView, bDInp, bDCoin, uCoins, hb2MC, hbView, hbDInp, hbDCoin, huCoins⟩ :=
        exists_uCoins_budget bM bC bL bT dT.coins
      let dU : Draw Bits Bool := ⟨uCoins, wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i⟩
      have hdU_feas : feasible dU id (fun bit => [bit]) := by
        refine ⟨fun zIn => let q := unpackOne zIn
            [wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i q.1 (unpackOne q.2).1],
          polynomialTime_of_isPolyTime (isPolyTime_wrapMTuple hSAp hSBp hFBp hfCp hfTp hfDp
            d bL dT.coins b x y z x' y' z' i),
          fun w r _ => ?_⟩
        dsimp only [id, dU]
        rw [unpackOne_pack_cons, unpackOne_pack_cons]
      refine ⟨(⟨dU, hdU_feas⟩, ⟨advU, hadvU⟩), fun n hjn => ?_⟩
      let m := n * d.atSize n
      let M := 2 * m
      let c := p.coins n
      let slotNat : ℕ := if i then m + j n else j n
      have hSlotLt : slotNat < M := by
        dsimp only [slotNat, M, m]
        by_cases hi : i = true
        · rw [if_pos hi]; omega
        · rw [if_neg hi]; omega
      let slot : Fin M := ⟨slotNat, hSlotLt⟩
      -- General identity for evaluating `E (V p b uBit false wBit) u n`
      have hEvalU : ∀ (uBit wBit : Bool),
          let prof : Fin M → Bool × Bool := Function.update (hybProf n slotNat) slot (uBit, wBit)
          averageRun p n [uBit, false] [wBit] (fun aI bI rI =>
            expected dU id (pack [ones n, advU n,
              if b then pack [ones n, [wBit], bI, rI.transcript, rI.bob]
              else pack [ones n, [uBit, false], aI, rI.transcript, rI.alice]])
              (fun yes => if yes then 1 else 0)) =
          HProf n prof := by
        intro uBit wBit prof
        have hInner : ∀ (aIFn bIFn : Fin c → Bool),
            let aI := List.ofFn aIFn
            let bI := List.ofFn bIFn
            let rI := interaction p n [uBit, false] [wBit] aI bI
            let wI := if b then pack [ones n, [wBit], bI, rI.transcript, rI.bob]
                      else pack [ones n, [uBit, false], aI, rI.transcript, rI.alice]
            expected dU id (pack [ones n, advU n, wI]) (fun yes => if yes then 1 else 0) =
            uniformMeanVec M c fun as => uniformMeanVec M c fun bs =>
              let as' := Function.update as slot aI
              let bs' := Function.update bs slot bI
              let rs : Fin M → Result := fun s =>
                interaction p n [(prof s).1, false] [(prof s).2] (as' s) (bs' s)
              let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
              let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
              let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
              let view := if b
                then pack [ones n, [z], (List.ofFn bs').flatten, tr, [decide (jCnt < iCnt)]]
                else pack [ones n, [x, y], (List.ofFn as').flatten, tr, []]
              score n view := by
          intro aIFn bIFn aI bI rI wI
          let inp := pack [ones n, advU n, wI]
          let K := uCoins.atSize inp.length
          have hNLe : n ≤ inp.length := by simp [inp, pack_cons, ones]
          have hAdvLe : (adv n).length ≤ inp.length := by
            have h1 : (adv n).length ≤ (advU n).length := by simp [advU, pack_cons, ones]
            have h2 : (advU n).length ≤ inp.length := by simp [inp, pack_cons, ones]; omega
            omega
          have h2MCLe : 2 * M * c ≤ b2MC.atSize inp.length := by
            have hM0 : M ≤ bM.atSize n := hbM n
            have hM1 : 2 * M ≤ (⟨2 * bM.scale, bM.degree⟩ : Budget).atSize n := by
              have := Nat.mul_le_mul_left 2 hM0
              simpa [Budget.atSize, Nat.mul_assoc] using this
            have h1 : 2 * M * c ≤ b2MC.atSize n := by
              have hmul : 2 * M * c ≤ (budgetMul ⟨2 * bM.scale, bM.degree⟩ bC).atSize n := by
                rw [← budgetMul_eq]; exact Nat.mul_le_mul hM1 (hbC n)
              exact hmul.trans (hb2MC n)
            exact h1.trans (budget_atSize_mono b2MC hNLe)
          have h2MCK : 2 * M * c ≤ K :=
            h2MCLe.trans ((Nat.le_add_right _ _).trans (huCoins inp.length))
          have hCLeK : c ≤ K := by
            have hMge : 1 ≤ M := by omega
            have : 1 * c ≤ (2 * M) * c := Nat.mul_le_mul_right c (by omega)
            omega
          have hSplit1 : K = M * c + (M * c + (K - 2 * M * c)) := by
            have h2eq : 2 * M * c = M * c + M * c := by ring
            omega
          change uniformMean K (fun r => if wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i inp r then 1 else 0) = _
          rw [hSplit1]
          let FW1 : Bits → Bits → ℝ := fun aAll rest =>
            if wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i inp (aAll ++ rest) then 1 else 0
          have hRW1 :
              (fun r : Bits => if wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i inp r then 1 else 0) =
              (fun r : Bits => FW1 (r.take (M * c)) (r.drop (M * c))) := by
            funext r; simp only [FW1, List.take_append_drop]
          rw [hRW1, uniformMean_split (M * c) (M * c + (K - 2 * M * c)) FW1]
          let FA : (Fin M → Bits) → ℝ := fun as =>
            uniformMeanVec M c fun bs =>
              let as' := Function.update as slot aI
              let bs' := Function.update bs slot bI
              let rs : Fin M → Result := fun s =>
                interaction p n [(prof s).1, false] [(prof s).2] (as' s) (bs' s)
              let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
              let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
              let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
              let view := if b
                then pack [ones n, [z], (List.ofFn bs').flatten, tr, [decide (jCnt < iCnt)]]
                else pack [ones n, [x, y], (List.ofFn as').flatten, tr, []]
              score n view
          rw [← uniformMean_mul_eq_vec M c FA]
          apply uniformMean_congr; intro aAllFn
          let as : Fin M → Bits := fun s => ((List.ofFn aAllFn).drop (s.val * c)).take c
          have haAllEq : List.ofFn aAllFn = (List.ofFn as).flatten := (flatten_ofFn_eq_ofFn _ List.length_ofFn).symm
          have hasL : ∀ s : Fin M, (as s).length = c := fun s => by
            simp only [as, List.length_take, List.length_drop, List.length_ofFn]
            have := Nat.mul_le_mul_right c (show s.val + 1 ≤ M by omega)
            rw [Nat.succ_mul] at this; omega
          let FW2 : Bits → Bits → ℝ := fun bAll tail =>
            if wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i inp (List.ofFn aAllFn ++ (bAll ++ tail)) then 1 else 0
          have hRW2 :
              (fun rest : Bits => if wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i inp (List.ofFn aAllFn ++ rest) then 1 else 0) =
              (fun rest : Bits => FW2 (rest.take (M * c)) (rest.drop (M * c))) := by
            funext rest; simp only [FW2, List.take_append_drop]
          change uniformMean (M * c + (K - 2 * M * c)) _ = FA as
          rw [hRW2, uniformMean_split (M * c) (K - 2 * M * c) FW2]
          let FB : (Fin M → Bits) → ℝ := fun bs =>
            let as' := Function.update as slot aI
            let bs' := Function.update bs slot bI
            let rs : Fin M → Result := fun s =>
              interaction p n [(prof s).1, false] [(prof s).2] (as' s) (bs' s)
            let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
            let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
            let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
            let view := if b
              then pack [ones n, [z], (List.ofFn bs').flatten, tr, [decide (jCnt < iCnt)]]
              else pack [ones n, [x, y], (List.ofFn as').flatten, tr, []]
            score n view
          change uniformMean (M * c) _ = uniformMeanVec M c FB
          rw [← uniformMean_mul_eq_vec M c FB]
          apply uniformMean_congr; intro bAllFn
          let bs : Fin M → Bits := fun s => ((List.ofFn bAllFn).drop (s.val * c)).take c
          have hbAllEq : List.ofFn bAllFn = (List.ofFn bs).flatten := (flatten_ofFn_eq_ofFn _ List.length_ofFn).symm
          have hbsL : ∀ s : Fin M, (bs s).length = c := fun s => by
            simp only [bs, List.length_take, List.length_drop, List.length_ofFn]
            have := Nat.mul_le_mul_right c (show s.val + 1 ≤ M by omega)
            rw [Nat.succ_mul] at this; omega
          -- Fixed `(as, bs)`: define `as'`, `bs'`, `rs`, `tr`, `iCnt`, `jCnt`, `fullView`, `dInp`, `kD`
          let as' := Function.update as slot aI
          let bs' := Function.update bs slot bI
          have has'L : ∀ s : Fin M, (as' s).length = c := fun s => by
            by_cases hs : s = slot
            · subst hs; simp [as', aI, List.length_ofFn]
            · simp [as', hs, hasL s]
          have hbs'L : ∀ s : Fin M, (bs' s).length = c := fun s => by
            by_cases hs : s = slot
            · subst hs; simp [bs', bI, List.length_ofFn]
            · simp [bs', hs, hbsL s]
          let rs : Fin M → Result := fun s =>
            interaction p n [(prof s).1, false] [(prof s).2] (as' s) (bs' s)
          let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
          let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
          let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
          let fullView := if b
            then pack [ones n, [z], (List.ofFn bs').flatten, tr, [decide (jCnt < iCnt)]]
            else pack [ones n, [x, y], (List.ofFn as').flatten, tr, []]
          let dInp := pack [ones n, adv n, fullView]
          let kD := dT.coins.atSize dInp.length
          -- Bound every copy transcript via `hwf`
          let toFn : ∀ (u : Bits), u.length = c → Fin c → Bool := fun u hu k => u[k.val]'(by omega)
          have hOfFn : ∀ (u : Bits) (hu : u.length = c), List.ofFn (toFn u hu) = u := by
            intro u hu
            apply List.ext_getElem
            · simp [List.length_ofFn, hu]
            · intro k hk1 hk2; simp [toFn, List.getElem_ofFn]
          have hRsTrLe : ∀ s : Fin M, (rs s).transcript.length ≤ p.limit n := fun s => by
            have hw := (hwf n (prof s).1 false (prof s).2 (toFn (as' s) (has'L s)) (toFn (bs' s) (hbs'L s))).1
            rw [hOfFn _ (has'L s), hOfFn _ (hbs'L s)] at hw
            exact hw
          have hTrAllLen : tr.length ≤ 2 * M * p.limit n + p.turns n := by
            let hs : ℕ → List Bits := fun s =>
              if hsM : s < M then
                historyAt p n [(prof ⟨s, hsM⟩).1, false] [(prof ⟨s, hsM⟩).2] (as' ⟨s, hsM⟩) (bs' ⟨s, hsM⟩) (p.turns n)
              else []
            have hOf : List.ofFn (fun s : Fin M => (rs s).transcript) = (List.range M).map (fun s => pack (hs s)) := by
              apply List.ext_getElem
              · simp [List.length_ofFn]
              · intro s hs1 hs2
                simp only [List.length_ofFn] at hs1
                simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, rs, hs, interaction, dif_pos hs1]
            dsimp only [tr]
            rw [hOf, zipManyTr_eq_matHist, pack_matHist_length M (p.turns n) hs
              (fun s hsM => by dsimp only [hs]; rw [dif_pos hsM, historyAt_length])]
            have hSum : (∑ s ∈ Finset.range M, (pack (hs s)).length) ≤ M * p.limit n := by
              calc (∑ s ∈ Finset.range M, (pack (hs s)).length)
                  ≤ ∑ _s ∈ Finset.range M, p.limit n := by
                    apply Finset.sum_le_sum; intro s hsM
                    have hsLt : s < M := Finset.mem_range.mp hsM
                    dsimp only [hs]; rw [dif_pos hsLt]
                    exact hRsTrLe ⟨s, hsLt⟩
                _ = M * p.limit n := by simp
            have hMul2 : 2 * M * p.limit n = 2 * (M * p.limit n) := by ring
            omega
          have hViewLen : fullView.length ≤ bView.atSize inp.length := by
            have hSeedB : (List.ofFn bs').flatten.length = M * c := flatten_ofFn_length bs' hbs'L
            have hSeedA : (List.ofFn as').flatten.length = M * c := flatten_ofFn_length as' has'L
            have hFV : fullView.length ≤ 2 * n + 2 * (M * c) + 2 * tr.length + 20 := by
              dsimp only [fullView]
              by_cases hb : b = true
              · rw [if_pos hb]
                simp only [pack_cons, pack_nil, ones,
                  List.length_append, List.length_cons, List.length_replicate, List.length_nil, hSeedB]
                omega
              · rw [if_neg hb]
                simp only [pack_cons, pack_nil, ones,
                  List.length_append, List.length_cons, List.length_replicate, List.length_nil, hSeedA]
                omega
            have hN2 : 2 * n ≤ (⟨2, 1⟩ : Budget).atSize inp.length := by
              simp only [Budget.atSize, pow_one]; omega
            have hTr4 : 4 * M * p.limit n ≤ (budgetMul ⟨4 * bM.scale, bM.degree⟩ bL).atSize inp.length := by
              have hM0 : M ≤ bM.atSize n := hbM n
              have hM4 : 4 * M ≤ (⟨4 * bM.scale, bM.degree⟩ : Budget).atSize n := by
                have := Nat.mul_le_mul_left 4 hM0
                simpa [Budget.atSize, Nat.mul_assoc] using this
              have h1 : 4 * M * p.limit n ≤ (budgetMul ⟨4 * bM.scale, bM.degree⟩ bL).atSize n := by
                rw [← budgetMul_eq]; exact Nat.mul_le_mul hM4 (hbL n)
              exact h1.trans (budget_atSize_mono _ hNLe)
            have hT2 : 2 * p.turns n ≤ (⟨2 * bT.scale, bT.degree⟩ : Budget).atSize inp.length := by
              have h1 : 2 * p.turns n ≤ (⟨2 * bT.scale, bT.degree⟩ : Budget).atSize n := by
                have := Nat.mul_le_mul_left 2 (hbT n)
                simpa [Budget.atSize, Nat.mul_assoc] using this
              exact h1.trans (budget_atSize_mono _ hNLe)
            have h30 : 20 ≤ (⟨30, 0⟩ : Budget).atSize inp.length := by simp [Budget.atSize]
            have hBV := hbView inp.length
            have h2MC' : 2 * (M * c) = 2 * M * c := by ring
            have h4ML : 2 * (2 * M * p.limit n) = 4 * M * p.limit n := by ring
            omega
          have hDInpLen : dInp.length ≤ bDInp.atSize inp.length := by
            have hP3 : dInp.length = 2 * n + 2 * (adv n).length + 2 * fullView.length + 3 := by
              simp [dInp, pack_cons, pack_nil, ones]; omega
            have h4 : 2 * n + 2 * (adv n).length ≤ (⟨4, 1⟩ : Budget).atSize inp.length := by
              simp only [Budget.atSize, pow_one]; omega
            have h10 : 3 ≤ (⟨10, 0⟩ : Budget).atSize inp.length := by simp [Budget.atSize]
            have hBD := hbDInp inp.length
            omega
          have hkDLe : kD ≤ K - 2 * M * c := by
            have h1 : kD ≤ bDCoin.atSize inp.length :=
              (budget_atSize_mono dT.coins hDInpLen).trans (hbDCoin inp.length)
            have h2 : b2MC.atSize inp.length + bDCoin.atSize inp.length ≤ K := huCoins inp.length
            omega
          -- Evaluate `wrapMRun` on `r = List.ofFn aAllFn ++ (List.ofFn bAllFn ++ tail)`
          have hWrapEval : ∀ (tail : Bits), tail.length = K - 2 * M * c →
              wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i inp
                (List.ofFn aAllFn ++ (List.ofFn bAllFn ++ tail)) =
                dT.run dInp (tail.take kD) := fun tail htailL =>
            makeProtocolM_wrap_eval p fC fT fD d bL dT adv b x y z x' y' z' i uBit wBit
              n (j n) K hfC_eq hfT_eq hbL hfD_eq hjn aI bI aAllFn bAllFn tail
              h2MCK hCLeK hRsTrLe hkDLe htailL
          -- Marginalize `tail` over `K - 2 * M * c = kD + (K - 2 * M * c - kD)`
          change uniformMean (K - 2 * M * c) (fun tail =>
              if wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i inp
                (List.ofFn aAllFn ++ (List.ofFn bAllFn ++ tail)) then 1 else 0) =
            score n fullView
          have hMeanTail :
              uniformMean (K - 2 * M * c) (fun tail =>
                if wrapMRun p fC fT d bL dT.coins fD b x y z x' y' z' i inp
                  (List.ofFn aAllFn ++ (List.ofFn bAllFn ++ tail)) then 1 else 0) =
              uniformMean (K - 2 * M * c) (fun tail => if dT.run dInp (tail.take kD) then 1 else 0) := by
            apply uniformMean_congr; intro tFn
            rw [hWrapEval (List.ofFn tFn) List.length_ofFn]
          rw [hMeanTail]
          have hSplitK : K - 2 * M * c = kD + (K - 2 * M * c - kD) := by omega
          rw [hSplitK]
          let FT : Bits → Bits → ℝ := fun rD _ => if dT.run dInp rD then (1 : ℝ) else 0
          change uniformMean (kD + (K - 2 * M * c - kD)) (fun tail => FT (tail.take kD) (tail.drop kD)) = _
          rw [uniformMean_split kD (K - 2 * M * c - kD) FT]
          conv_lhs =>
            arg 2; ext rD
            rw [uniformMean_const]
          rfl
        -- Plug `hInner` into `averageRun` and apply `uniformMeanVec_replace_slot` twice!
        unfold averageRun
        have hPlug :
            (uniformMean c fun aI => uniformMean c fun bI =>
              expected dU id (pack [ones n, advU n,
                if b then pack [ones n, [wBit], bI, (interaction p n [uBit, false] [wBit] aI bI).transcript,
                                (interaction p n [uBit, false] [wBit] aI bI).bob]
                else pack [ones n, [uBit, false], aI, (interaction p n [uBit, false] [wBit] aI bI).transcript,
                           (interaction p n [uBit, false] [wBit] aI bI).alice]])
                (fun yes => if yes then 1 else 0)) =
            uniformMean c fun aI => uniformMean c fun bI =>
              uniformMeanVec M c fun as => uniformMeanVec M c fun bs =>
                let as' := Function.update as slot aI
                let bs' := Function.update bs slot bI
                let rs : Fin M → Result := fun s =>
                  interaction p n [(prof s).1, false] [(prof s).2] (as' s) (bs' s)
                let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
                let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
                let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
                let view := if b
                  then pack [ones n, [z], (List.ofFn bs').flatten, tr, [decide (jCnt < iCnt)]]
                  else pack [ones n, [x, y], (List.ofFn as').flatten, tr, []]
                score n view := by
          apply uniformMean_congr; intro aIFn
          apply uniformMean_congr; intro bIFn
          exact hInner aIFn bIFn
        rw [hPlug]
        let G : (Fin M → Bits) → (Fin M → Bits) → ℝ := fun as' bs' =>
          let rs : Fin M → Result := fun s =>
            interaction p n [(prof s).1, false] [(prof s).2] (as' s) (bs' s)
          let tr := zipManyTr (List.range (p.turns n)) (List.ofFn (fun s => (rs s).transcript))
          let iCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨s.val, by omega⟩).bob = [true])).card
          let jCnt := (Finset.univ.filter (fun s : Fin m => (rs ⟨m + s.val, by omega⟩).bob = [true])).card
          score n (if b then pack [ones n, [z], (List.ofFn bs').flatten, tr, [decide (jCnt < iCnt)]]
                   else pack [ones n, [x, y], (List.ofFn as').flatten, tr, []])
        change (uniformMean c fun aI => uniformMean c fun bI =>
            uniformMeanVec M c fun as => uniformMeanVec M c fun bs =>
              G (Function.update as slot aI) (Function.update bs slot bI)) =
          uniformMeanVec M c fun as => uniformMeanVec M c fun bs => G as bs
        conv_lhs =>
          arg 2; ext aI
          rw [uniformMean_comm_vec]
        conv_lhs =>
          arg 2; ext aI
          arg 3; ext as
          rw [uniformMeanVec_replace_slot M c slot (fun bs' => G (Function.update as slot aI) bs')]
        exact uniformMeanVec_replace_slot M c slot (fun as' => uniformMeanVec M c (fun bs' => G as' bs'))
      -- Compare `hybProf n slotNat` and `hybProf n (slotNat + 1)` with `Function.update`
      have hProf0 : Function.update (hybProf n slotNat) slot (if i then y else x, z) = hybProf n slotNat := by
        funext s
        by_cases hs : s = slot
        · rw [hs, Function.update_self]
          change (if i then y else x, z) =
            (if slotNat < m then (if slotNat < slotNat then x' else x)
             else (if slotNat < slotNat then y' else y),
             if slotNat < slotNat then z' else z)
          simp only [lt_irrefl, ↓reduceIte]
          by_cases hi : i = true
          · have h1 : slotNat = m + j n := if_pos hi
            have hNotLt : ¬ (slotNat < m) := by omega
            simp only [if_pos hi, if_neg hNotLt]
          · have h1 : slotNat = j n := if_neg hi
            have hLt : slotNat < m := by dsimp only [m]; omega
            simp only [if_neg hi, if_pos hLt]
        · exact Function.update_of_ne hs _ _
      have hProf1 : Function.update (hybProf n slotNat) slot (if i then y' else x', z') = hybProf n (slotNat + 1) := by
        funext s
        by_cases hs : s = slot
        · rw [hs, Function.update_self]
          change (if i then y' else x', z') =
            (if slotNat < m then (if slotNat < slotNat + 1 then x' else x)
             else (if slotNat < slotNat + 1 then y' else y),
             if slotNat < slotNat + 1 then z' else z)
          simp only [Nat.lt_succ_self, ↓reduceIte]
          by_cases hi : i = true
          · have h1 : slotNat = m + j n := if_pos hi
            have hNotLt : ¬ (slotNat < m) := by omega
            simp only [if_pos hi, if_neg hNotLt]
          · have h1 : slotNat = j n := if_neg hi
            have hLt : slotNat < m := by dsimp only [m]; omega
            simp only [if_neg hi, if_pos hLt]
        · rw [Function.update_of_ne hs]
          have hne : s.val ≠ slotNat := fun h => hs (Fin.ext h)
          have hltIff : s.val < slotNat ↔ s.val < slotNat + 1 := by omega
          simp only [hybProf, hybProfDef, hltIff]
      have h0 := hEvalU (if i then y else x) z
      have h1 := hEvalU (if i then y' else x') z'
      rw [hProf0] at h0
      rw [hProf1] at h1
      have hL0 : L i n (j n) = HProf n (hybProf n slotNat) := by
        dsimp only [L, slotNat, m]
        by_cases hi : i = true
        · rw [if_pos hi, if_pos hi]
        · rw [if_neg hi, if_neg hi]
      have hL1 : L i n (j n + 1) = HProf n (hybProf n (slotNat + 1)) := by
        dsimp only [L, slotNat, m]
        by_cases hi : i = true
        · rw [if_pos hi, if_pos hi, Nat.add_assoc]
        · rw [if_neg hi, if_neg hi]
      dsimp only [E, V]
      rw [hL0, hL1, ← h0, ← h1]

theorem OMA.solution : OMA.R_tcs500_6549_oblivious_transfer_from_public_key_encry_R1.H2 := by
  intro p heff hwf d
  obtain ⟨fC, bC, hfCp, hfC_eq, hbC⟩ := fastSize_witness heff.2.2.2.2.1
  have ⟨hqEff, hqWF⟩ := makeProtocolM_eff_wf p heff hwf d hfCp hfC_eq
  exact ⟨makeProtocolM p fC d, hqEff, hqWF,
    makeProtocolM_binom p d hfC_eq,
    makeProtocolM_hybrid p heff hwf d hfCp hfC_eq hbC⟩

