import OMAReductions.R_g_learn_two_halfspaces_distribution_free_R1
import Mathlib

/-!
Polynomial-Time Greedy Learner and Concrete Cook-Levin Circuit Compiler

Proves `OMA.R_g_learn_two_halfspaces_distribution_free_R1.H3`:
Given polynomial-time routines `F k` and `G k` (`FP`), constructs a polynomial-time
randomized sampler `L` (`fastSampler L`) that splits its coin string into `r^9 + 4`
trial seeds plus spare bits, runs `2 * r^6` greedy selection rounds checking `ok` on
all seeds and both `k : Bool`, and compiles the conjunction of the `2 * r^6` selected
multitape `TM` evaluations `G (c j)` into a single valid one-output Boolean circuit `h`.

Architecture:
- Part 1: Finite-alphabet `PolyTimeLib` (MIT, Formal Conjectures / Robert Thomas Collins
  / @istamenkovic) wrapped in `OMA.TwoHalfH3.PT`, plus `RawBits` <-> `List Bool` finite-alphabet
  TM2 bridge and reusable list combinators (`reverse`, `tail`, `headD`, `zipIdx`).
- Part 2: Exact two-way simulation bridge between `OMA.S_g_learn_two_halfspaces_distribution_free.FP`
  and `IsPolyTime` (`isPolyTime_of_FP` via zipper multitape simulation and `FP_of_isPolyTime`
  via finite-stack-to-multitape TM compilation).
- Part 3: Concrete Cook-Levin multitape `TM`-to-`BC` circuit unroller (`compileTMToBC`,
  `compileConjBC`), validity/prediction correctness, and `IsPolyTime` circuit + `BC.code` builder.
- Part 4: `frame`/`tuple`/`trainingInput` parser, exact 9th-root recovery, greedy `2 * r^6`-round
  selector, coin-splitting equivalence, and `IsPolyTime` proof for the sampler.
- Part 5: `theorem OMA.solution : OMA.R_g_learn_two_halfspaces_distribution_free_R1.H3`.
-/

-- Step g-learn-two-halfspaces-distribution-free.R1.H3: hypothesis H3 of reduction g-learn-two-halfspaces-distribution-free.R1
-- Credit: @fullstackzach

/-! ## Part 1: Finite-Alphabet Polynomial-Time TM2 Library -/
-- PolyTime TM2 library: Formal Conjectures, Robert Thomas Collins (MIT), and @istamenkovic
-- Adapted here to carry `∀ k, Finite (m.tm.Γ k)` through every combinator.

namespace OMA.TwoHalfH3.PT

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

end OMA.TwoHalfH3.PT

/-! ## Part 3: Bridge from `IsPolyTime` to `PolyTimeBool` + Extra Combinators -/

namespace OMA.TwoHalfH3.PolyBridge

open Computability Turing StateTransition OMA.TwoHalfH3.PT
open OMA.TwoHalfH3.PT.BitstringEncoding
open OMA.TwoHalfH3.PT.ComplexityTheory
open OMA.TwoHalfH3.PT.PolyTimeLib
open OMA.TwoHalfH3.PT.PolyTimeRatLib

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

end OMA.TwoHalfH3.PolyBridge

/-! ## Part 2: Exact Two-Way Simulation Bridge `FP ↔ IsPolyTime` -/

namespace OMA.TwoHalfH3.FPBridge

open Computability Turing StateTransition
open OMA.TwoHalfH3.PT OMA.TwoHalfH3.PT.BitstringEncoding
open OMA.TwoHalfH3.PT.ComplexityTheory OMA.TwoHalfH3.PT.PolyTimeLib OMA.TwoHalfH3.PT.PolyTimeRatLib
open OMA.TwoHalfH3.PolyBridge
open OMA.S_g_learn_two_halfspaces_distribution_free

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
    | step next wr mv out => simp only [sim, htab, htr]; rfl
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

end OMA.TwoHalfH3.FPBridge


/-! ## Part 3: Concrete Cook-Levin `TM -> BC` Circuit Compiler and `BC.code` Encoder -/

namespace OMA.TwoHalfH3.CookLevin

open Computability
open OMA.TwoHalfH3.PT OMA.TwoHalfH3.PT.BitstringEncoding
open OMA.TwoHalfH3.PT.ComplexityTheory OMA.TwoHalfH3.PT.PolyTimeLib OMA.TwoHalfH3.PT.PolyTimeRatLib
open OMA.TwoHalfH3.PolyBridge OMA.TwoHalfH3.FPBridge
open OMA.S_g_learn_two_halfspaces_distribution_free

/-! ### 3A. `natBits`, `frame`, `encNat`, `tuple`, and `BC.code` in `IsPolyTime` -/

lemma natBits_eq_encodeNat_reverse (n : ℕ) :
    natBits n = (encodeNat (n + 1)).reverse := by
  have hbits : ∀ m : ℕ, 0 < m → Nat.bits m = (List.range (m.log2 + 1)).map m.testBit := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hm1 : m = 1
      · subst hm1; decide
      · have hm2 : 2 ≤ m := by omega
        have hdivpos : 0 < m / 2 := by omega
        have hdivlt : m / 2 < m := Nat.div_lt_self hm (by decide)
        have hlog : m.log2 = (m / 2).log2 + 1 := by
          rw [Nat.log2_def, if_pos hm2]
        have hbits_step : Nat.bits m = (m % 2 == 1) :: Nat.bits (m / 2) := by
          have hb := Nat.bits_append_bit (m / 2) (m % 2 == 1) (fun h0 => by omega)
          have hbit_eq : Nat.bit (m % 2 == 1) (m / 2) = m := by
            cases hmod : m % 2 with
            | zero => simp [Nat.bit]; omega
            | succ r =>
              have hr : r = 0 := by omega
              subst hr; simp [Nat.bit]; omega
          rw [hbit_eq] at hb
          exact hb
        rw [hbits_step, ih (m / 2) hdivlt hdivpos, hlog]
        conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        · simp only [Nat.testBit_zero]
          by_cases hm2 : m % 2 = 1 <;> simp [hm2]
        · apply List.map_congr_left
          intro j _
          simp only [Function.comp_apply, Nat.testBit_succ]
  have hnat : Nat.bits (n + 1) = encodeNat (n + 1) := by
    have hof : ofBitsLE (Nat.bits (n + 1)) = n + 1 := by
      induction (n + 1) using Nat.binaryRec with
      | zero => simp [ofBitsLE]
      | bit b m ih =>
        by_cases hbm : b = false ∧ m = 0
        · rcases hbm with ⟨rfl, rfl⟩; simp [ofBitsLE]
        · rw [Nat.bits_append_bit m b (fun hm => by cases b; exact absurd ⟨rfl, hm⟩ hbm; rfl)]
          simp only [ofBitsLE, ih]
          cases b
          · simp [Nat.bit]
          · simp [Nat.bit]; omega
    have hcan : Nat.bits (n + 1) = [] ∨ (Nat.bits (n + 1)).getLast? = some true := by
      right
      rw [hbits (n + 1) (Nat.succ_pos n)]
      rw [List.getLast?_eq_getElem?]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
      rw [List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_range]
      simp [Nat.testBit_log2 (Nat.succ_ne_zero n)]
    exact ofBitsLE_inj_canonical hcan (encodeNat_canonical (n + 1)) (by rw [hof, ofBitsLE_encodeNat])
  unfold natBits
  rw [← hnat, hbits (n + 1) (Nat.succ_pos n), List.map_reverse]

lemma isPolyTime_natBits : IsPolyTime natBits := by
  have h1 : IsPolyTime (fun n : ℕ => (encodeNat (n + 1)).reverse) :=
    isPolyTime_comp (f := fun n : ℕ => n + 1) (g := fun m : ℕ => (encodeNat m).reverse)
      (combineP isPolyTime_id (isPolyTime_const 1) isPolyTime_addNat) isPolyTime_bitsMSB
  have heq : (fun n : ℕ => (encodeNat (n + 1)).reverse) = natBits := by
    funext n; exact (natBits_eq_encodeNat_reverse n).symm
  exact heq ▸ h1

lemma frame_eq_map (x : List Bool) : frame x = x.map (fun _ => true) ++ [false] ++ x := by
  simp [frame, List.map_const']

lemma isPolyTime_frame : IsPolyTime frame := by
  have h1 : IsPolyTime (fun x : List Bool => x.map (fun _ => true) ++ [false] ++ x) :=
    combineP
      (combineP (isPolyTime_map (isPolyTime_const true)) (isPolyTime_const [false]) isPolyTime_append)
      isPolyTime_id isPolyTime_append
  have heq : (fun x : List Bool => x.map (fun _ => true) ++ [false] ++ x) = frame := by
    funext x; exact (frame_eq_map x).symm
  exact heq ▸ h1

lemma isPolyTime_encNat : IsPolyTime encNat :=
  isPolyTime_comp (f := natBits) (g := frame) isPolyTime_natBits isPolyTime_frame

lemma isPolyTime_tuple : IsPolyTime tuple :=
  isPolyTime_flatMapCtx isPolyTime_id (isPolyTime_comp isPolyTime_snd isPolyTime_frame)

/-! ### 3B. RawGate, Append-Only Evaluation, and `orChainGates` / `andChainGates` -/

abbrev RawGate := ℕ × List ℕ

def gF : RawGate := (0, [])
def gT : RawGate := (1, [])
def gNot (a : ℕ) : RawGate := (2, [a])
def gAnd (a b : ℕ) : RawGate := (3, [a, b])
def gOr (a b : ℕ) : RawGate := (4, [a, b])

def rawToGate (rg : RawGate) : Gate :=
  if rg.1 = 0 then .constB false
  else if rg.1 = 1 then .constB true
  else if rg.1 = 2 then .notB (rg.2.headD 0)
  else if rg.1 = 3 then .andB (rg.2.headD 0) (rg.2[1]?.getD 0)
  else .orB (rg.2.headD 0) (rg.2[1]?.getD 0)

def WellFormedRaw (rg : RawGate) : Prop :=
  (rg = gF) ∨ (rg = gT) ∨ (∃ a, rg = gNot a) ∨ (∃ a b, rg = gAnd a b) ∨ (∃ a b, rg = gOr a b)

lemma rawToGate_tag_refs {rg : RawGate} (hwf : WellFormedRaw rg) :
    (rawToGate rg).tag = rg.1 ∧ (rawToGate rg).refs = rg.2 := by
  rcases hwf with rfl | rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;>
    simp [rawToGate, gF, gT, gNot, gAnd, gOr, Gate.tag, Gate.refs]

def encodeRawBC (n : ℕ) (gs : List RawGate) (outs : List ℕ) : List Bool :=
  encNat n ++ encNat gs.length ++
    gs.flatMap (fun rg => encNat rg.1 ++ rg.2.flatMap encNat) ++
    encNat outs.length ++ outs.flatMap encNat

lemma encodeRawBC_eq_code (n : ℕ) (gs : List RawGate) (outs : List ℕ)
    (hwf : ∀ rg ∈ gs, WellFormedRaw rg) :
    encodeRawBC n gs outs = (BC.mk n (gs.map rawToGate) outs).code := by
  unfold encodeRawBC BC.code
  simp only [List.length_map, List.flatMap_map]
  congr 3
  apply List.flatMap_congr
  intro rg hrg
  obtain ⟨ht, hr⟩ := rawToGate_tag_refs (hwf rg hrg)
  rw [ht, hr]

lemma isPolyTime_encodeRawBC :
    IsPolyTime (fun p : (ℕ × List RawGate) × List ℕ => encodeRawBC p.1.1 p.1.2 p.2) := by
  have hn : IsPolyTime (fun p : (ℕ × List RawGate) × List ℕ => encNat p.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_encNat
  have hgs : IsPolyTime (fun p : (ℕ × List RawGate) × List ℕ => p.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hglen : IsPolyTime (fun p : (ℕ × List RawGate) × List ℕ => encNat p.1.2.length) :=
    isPolyTime_comp (isPolyTime_comp hgs isPolyTime_listLength) isPolyTime_encNat
  have hgbody : IsPolyTime (fun p : (ℕ × List RawGate) × List ℕ =>
      p.1.2.flatMap (fun rg => encNat rg.1 ++ rg.2.flatMap encNat)) :=
    isPolyTime_flatMapCtx hgs
      (combineP
        (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_encNat)
        (isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
          (isPolyTime_comp isPolyTime_snd isPolyTime_encNat))
        isPolyTime_append)
  have hol : IsPolyTime (fun p : (ℕ × List RawGate) × List ℕ => encNat p.2.length) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_listLength) isPolyTime_encNat
  have hobody : IsPolyTime (fun p : (ℕ × List RawGate) × List ℕ => p.2.flatMap encNat) :=
    isPolyTime_flatMapCtx isPolyTime_snd (isPolyTime_comp isPolyTime_snd isPolyTime_encNat)
  exact combineP (combineP (combineP (combineP hn hglen isPolyTime_append) hgbody isPolyTime_append)
    hol isPolyTime_append) hobody isPolyTime_append

def ValidRawGates (n : ℕ) (gs : List RawGate) : Prop :=
  (∀ rg ∈ gs, WellFormedRaw rg) ∧
  (∀ (i : ℕ) (hi : i < gs.length), ∀ a ∈ gs[i].2, a < n + i)

lemma validRawGates_to_BC {n : ℕ} {gs : List RawGate} {outs : List ℕ}
    (hvg : ValidRawGates n gs) (ho : ∀ j ∈ outs, j < n + gs.length) :
    (BC.mk n (gs.map rawToGate) outs).valid := by
  refine ⟨?_, by simpa using ho⟩
  intro ⟨i, hi⟩ a ha
  have hi' : i < gs.length := by simpa using hi
  have hget : (gs.map rawToGate)[i]'hi = rawToGate gs[i] := List.getElem_map ..
  change a ∈ ((gs.map rawToGate)[i]'hi).refs at ha
  rw [hget] at ha
  have hwf := hvg.1 gs[i] (List.getElem_mem hi')
  rw [(rawToGate_tag_refs hwf).2] at ha
  exact hvg.2 i hi' a ha

lemma validRawGates_nil (n : ℕ) : ValidRawGates n [] :=
  ⟨by simp, fun _ hi => by simp at hi⟩

lemma validRawGates_append {n : ℕ} {gs₁ gs₂ : List RawGate}
    (h1 : ValidRawGates n gs₁)
    (h2wf : ∀ rg ∈ gs₂, WellFormedRaw rg)
    (h2ref : ∀ (i : ℕ) (hi : i < gs₂.length), ∀ a ∈ gs₂[i].2, a < n + gs₁.length + i) :
    ValidRawGates n (gs₁ ++ gs₂) := by
  refine ⟨fun rg hrg => by rcases List.mem_append.mp hrg with h | h; exact h1.1 rg h; exact h2wf rg h, ?_⟩
  intro i hi a ha
  by_cases hlt : i < gs₁.length
  · rw [List.getElem_append_left hlt] at ha
    exact h1.2 i hlt a ha
  · rw [List.getElem_append_right (by omega)] at ha
    have h := h2ref (i - gs₁.length) (by rw [List.length_append] at hi; omega) a ha
    omega

def evalRawWires (gs : List RawGate) (inp : List Bool) : List Bool :=
  (gs.map rawToGate).foldl (fun env g => env ++ [g.eval env]) inp

lemma evalRawWires_length (gs : List RawGate) (inp : List Bool) :
    (evalRawWires gs inp).length = inp.length + gs.length := by
  unfold evalRawWires
  have hgen : ∀ (l : List Gate) (env : List Bool),
      (l.foldl (fun e g => e ++ [g.eval e]) env).length = env.length + l.length := by
    intro l
    induction l with
    | nil => intro env; simp
    | cons g rest ih =>
      intro env
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega
  rw [hgen, List.length_map]

lemma evalRawWires_append (gs₁ gs₂ : List RawGate) (inp : List Bool) :
    evalRawWires (gs₁ ++ gs₂) inp = evalRawWires gs₂ (evalRawWires gs₁ inp) := by
  simp [evalRawWires, List.map_append, List.foldl_append]

lemma evalRawWires_prefix (gs₁ gs₂ : List RawGate) (inp : List Bool) (i : ℕ)
    (hi : i < inp.length + gs₁.length) :
    (evalRawWires (gs₁ ++ gs₂) inp)[i]?.getD false = (evalRawWires gs₁ inp)[i]?.getD false := by
  rw [evalRawWires_append]
  have hgen : ∀ (l : List Gate) (env : List Bool), i < env.length →
      (l.foldl (fun e g => e ++ [g.eval e]) env)[i]? = env[i]? := by
    intro l
    induction l with
    | nil => intro env _; rfl
    | cons g rest ih =>
      intro env hlt
      simp only [List.foldl_cons]
      rw [ih _ (by simp; omega), List.getElem?_append_left hlt]
  change ((gs₂.map rawToGate).foldl (fun e g => e ++ [g.eval e]) (evalRawWires gs₁ inp))[i]?.getD false = _
  rw [hgen (gs₂.map rawToGate) (evalRawWires gs₁ inp) (by rw [evalRawWires_length]; exact hi)]

lemma evalRawWires_snoc (gs : List RawGate) (rg : RawGate) (inp : List Bool) :
    (evalRawWires (gs ++ [rg]) inp)[inp.length + gs.length]?.getD false =
      (rawToGate rg).eval (evalRawWires gs inp) := by
  rw [evalRawWires_append]
  simp only [evalRawWires, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  have hlen : ((gs.map rawToGate).foldl (fun env g => env ++ [g.eval env]) inp).length =
      inp.length + gs.length := by
    simpa [evalRawWires] using evalRawWires_length gs inp
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

lemma evalRawWires_at (gs : List RawGate) (inp : List Bool) (i : ℕ) (hi : i < gs.length) :
    (evalRawWires gs inp)[inp.length + i]?.getD false =
      (rawToGate gs[i]).eval (evalRawWires (gs.take i) inp) := by
  have hsplit : gs = (gs.take i ++ [gs[i]]) ++ gs.drop (i + 1) := by
    have h1 := (List.take_append_drop i gs).symm
    rw [List.drop_eq_getElem_cons hi] at h1
    exact h1.trans (by simp)
  have hlen : (gs.take i).length = i := List.length_take_of_le (by omega)
  conv_lhs => rw [hsplit]
  rw [evalRawWires_prefix (gs.take i ++ [gs[i]]) (gs.drop (i + 1)) inp (inp.length + i)
      (by rw [List.length_append, List.length_cons, List.length_nil, hlen]; omega)]
  have hsnoc := evalRawWires_snoc (gs.take i) gs[i] inp
  rwa [hlen] at hsnoc

lemma evalRawWires_input (gs : List RawGate) (inp : List Bool) (i : ℕ) (hi : i < inp.length) :
    (evalRawWires gs inp)[i]?.getD false = inp[i] := by
  have h := evalRawWires_prefix [] gs inp i (by simpa using hi)
  simp only [List.nil_append] at h
  rw [h]
  simp [evalRawWires, List.getElem?_eq_getElem hi]

lemma eval_gF (env : List Bool) : (rawToGate gF).eval env = false := rfl
lemma eval_gT (env : List Bool) : (rawToGate gT).eval env = true := rfl
lemma eval_gNot (env : List Bool) (a : ℕ) :
    (rawToGate (gNot a)).eval env = !(env[a]?.getD false) := rfl
lemma eval_gAnd (env : List Bool) (a b : ℕ) :
    (rawToGate (gAnd a b)).eval env = (env[a]?.getD false && env[b]?.getD false) := rfl
lemma eval_gOr (env : List Bool) (a b : ℕ) :
    (rawToGate (gOr a b)).eval env = (env[a]?.getD false || env[b]?.getD false) := rfl

def orChainGates (base : ℕ) (ws : List ℕ) : List RawGate :=
  gF :: (List.range ws.length).map (fun j => gOr (base + j) (ws[j]?.getD 0))

def andChainGates (base : ℕ) (ws : List ℕ) : List RawGate :=
  gT :: (List.range ws.length).map (fun j => gAnd (base + j) (ws[j]?.getD 0))

lemma orChainGates_length (base : ℕ) (ws : List ℕ) :
    (orChainGates base ws).length = ws.length + 1 := by
  simp [orChainGates]

lemma andChainGates_length (base : ℕ) (ws : List ℕ) :
    (andChainGates base ws).length = ws.length + 1 := by
  simp [andChainGates]

lemma orChainGates_valid (n : ℕ) (gs : List RawGate) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < n + gs.length) :
    (∀ rg ∈ orChainGates (n + gs.length) ws, WellFormedRaw rg) ∧
    (∀ (i : ℕ) (hi : i < (orChainGates (n + gs.length) ws).length),
      ∀ a ∈ (orChainGates (n + gs.length) ws)[i].2, a < n + gs.length + i) := by
  refine ⟨?_, ?_⟩
  · intro rg hrg
    simp only [orChainGates, List.mem_cons, List.mem_map] at hrg
    rcases hrg with rfl | ⟨j, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
  · intro i hi a ha
    cases i with
    | zero => simp [orChainGates, gF] at ha
    | succ j =>
      simp only [orChainGates, List.length_cons, List.length_map, List.length_range] at hi
      have hj : j < ws.length := by omega
      simp only [orChainGates, List.getElem_cons_succ, List.getElem_map, List.getElem_range, gOr,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · omega
      · rw [List.getElem?_eq_getElem hj, Option.getD_some]
        have := hws ws[j] (List.getElem_mem hj)
        omega

lemma andChainGates_valid (n : ℕ) (gs : List RawGate) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < n + gs.length) :
    (∀ rg ∈ andChainGates (n + gs.length) ws, WellFormedRaw rg) ∧
    (∀ (i : ℕ) (hi : i < (andChainGates (n + gs.length) ws).length),
      ∀ a ∈ (andChainGates (n + gs.length) ws)[i].2, a < n + gs.length + i) := by
  refine ⟨?_, ?_⟩
  · intro rg hrg
    simp only [andChainGates, List.mem_cons, List.mem_map] at hrg
    rcases hrg with rfl | ⟨j, _, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  · intro i hi a ha
    cases i with
    | zero => simp [andChainGates, gT] at ha
    | succ j =>
      simp only [andChainGates, List.length_cons, List.length_map, List.length_range] at hi
      have hj : j < ws.length := by omega
      simp only [andChainGates, List.getElem_cons_succ, List.getElem_map, List.getElem_range, gAnd,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · omega
      · rw [List.getElem?_eq_getElem hj, Option.getD_some]
        have := hws ws[j] (List.getElem_mem hj)
        omega

lemma orChainGates_eval (gs : List RawGate) (ws : List ℕ) (inp : List Bool)
    (hws : ∀ w ∈ ws, w < inp.length + gs.length) :
    let gs' := gs ++ orChainGates (inp.length + gs.length) ws
    (evalRawWires gs' inp)[inp.length + gs.length + ws.length]?.getD false =
      ws.any (fun w => (evalRawWires gs inp)[w]?.getD false) := by
  intro gs'
  have hstep : ∀ (k : ℕ) (hk : k ≤ ws.length),
      (evalRawWires gs' inp)[inp.length + gs.length + k]?.getD false =
        (ws.take k).any (fun w => (evalRawWires gs inp)[w]?.getD false) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hi : gs.length < gs'.length := by simp [gs', orChainGates]
      have hat := evalRawWires_at gs' inp gs.length hi
      have hget : gs'[gs.length] = gF := by simp [gs', orChainGates]
      rw [Nat.add_zero, hat, hget, eval_gF]; rfl
    | succ k ih =>
      intro hk
      have hi : gs.length + (k + 1) < gs'.length := by simp [gs', orChainGates]; omega
      have hat := evalRawWires_at gs' inp (gs.length + (k + 1)) hi
      have hget : gs'[gs.length + (k + 1)] = gOr (inp.length + gs.length + k) (ws[k]?.getD 0) := by
        simp only [gs', List.getElem_append_right (show gs.length ≤ gs.length + (k + 1) by omega),
          Nat.add_sub_cancel_left, orChainGates, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
      rw [show inp.length + gs.length + (k + 1) = inp.length + (gs.length + (k + 1)) by omega,
        hat, hget, eval_gOr]
      have hpref1 : (evalRawWires (gs'.take (gs.length + (k + 1))) inp)[inp.length + gs.length + k]?.getD false =
          (evalRawWires gs' inp)[inp.length + gs.length + k]?.getD false := by
        have hsp : gs' = gs'.take (gs.length + (k + 1)) ++ gs'.drop (gs.length + (k + 1)) :=
          (List.take_append_drop _ _).symm
        conv_rhs => rw [hsp]
        rw [evalRawWires_prefix _ _ _ _ (by
          rw [List.length_take_of_le (by omega)]; omega)]
      have hwk : ws[k]?.getD 0 < inp.length + gs.length := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hws ws[k] (List.getElem_mem (by omega))
      have hpref2 : (evalRawWires (gs'.take (gs.length + (k + 1))) inp)[ws[k]?.getD 0]?.getD false =
          (evalRawWires gs inp)[ws[k]?.getD 0]?.getD false := by
        have htk : gs'.take (gs.length + (k + 1)) =
            gs ++ (orChainGates (inp.length + gs.length) ws).take (k + 1) := by
          simp [gs', List.take_append]
        rw [htk, evalRawWires_prefix _ _ _ _ hwk]
      have hgetk : ws[k]?.getD 0 = ws[k] := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hpref1, hpref2, hgetk, ih (by omega), List.take_succ_eq_append_getElem (by omega),
        List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  simpa [List.take_length] using hstep ws.length le_rfl

lemma andChainGates_eval (gs : List RawGate) (ws : List ℕ) (inp : List Bool)
    (hws : ∀ w ∈ ws, w < inp.length + gs.length) :
    let gs' := gs ++ andChainGates (inp.length + gs.length) ws
    (evalRawWires gs' inp)[inp.length + gs.length + ws.length]?.getD false =
      ws.all (fun w => (evalRawWires gs inp)[w]?.getD false) := by
  intro gs'
  have hstep : ∀ (k : ℕ) (hk : k ≤ ws.length),
      (evalRawWires gs' inp)[inp.length + gs.length + k]?.getD false =
        (ws.take k).all (fun w => (evalRawWires gs inp)[w]?.getD false) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hi : gs.length < gs'.length := by simp [gs', andChainGates]
      have hat := evalRawWires_at gs' inp gs.length hi
      have hget : gs'[gs.length] = gT := by simp [gs', andChainGates]
      rw [Nat.add_zero, hat, hget, eval_gT]; rfl
    | succ k ih =>
      intro hk
      have hi : gs.length + (k + 1) < gs'.length := by simp [gs', andChainGates]; omega
      have hat := evalRawWires_at gs' inp (gs.length + (k + 1)) hi
      have hget : gs'[gs.length + (k + 1)] = gAnd (inp.length + gs.length + k) (ws[k]?.getD 0) := by
        simp only [gs', List.getElem_append_right (show gs.length ≤ gs.length + (k + 1) by omega),
          Nat.add_sub_cancel_left, andChainGates, List.getElem_cons_succ, List.getElem_map,
          List.getElem_range]
      rw [show inp.length + gs.length + (k + 1) = inp.length + (gs.length + (k + 1)) by omega,
        hat, hget, eval_gAnd]
      have hpref1 : (evalRawWires (gs'.take (gs.length + (k + 1))) inp)[inp.length + gs.length + k]?.getD false =
          (evalRawWires gs' inp)[inp.length + gs.length + k]?.getD false := by
        have hsp : gs' = gs'.take (gs.length + (k + 1)) ++ gs'.drop (gs.length + (k + 1)) :=
          (List.take_append_drop _ _).symm
        conv_rhs => rw [hsp]
        rw [evalRawWires_prefix _ _ _ _ (by
          rw [List.length_take_of_le (by omega)]; omega)]
      have hwk : ws[k]?.getD 0 < inp.length + gs.length := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hws ws[k] (List.getElem_mem (by omega))
      have hpref2 : (evalRawWires (gs'.take (gs.length + (k + 1))) inp)[ws[k]?.getD 0]?.getD false =
          (evalRawWires gs inp)[ws[k]?.getD 0]?.getD false := by
        have htk : gs'.take (gs.length + (k + 1)) =
            gs ++ (andChainGates (inp.length + gs.length) ws).take (k + 1) := by
          simp [gs', List.take_append]
        rw [htk, evalRawWires_prefix _ _ _ _ hwk]
      have hgetk : ws[k]?.getD 0 = ws[k] := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hpref1, hpref2, hgetk, ih (by omega), List.take_succ_eq_append_getElem (by omega),
        List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  simpa [List.take_length] using hstep ws.length le_rfl

lemma isPolyTime_orChainGates :
    IsPolyTime (fun p : ℕ × List ℕ => orChainGates p.1 p.2) :=
  combineP (isPolyTime_const gF)
    (isPolyTime_mapCtx
      (isPolyTime_comp (g := fun xs : List ℕ => List.range xs.length) isPolyTime_snd isPolyTime_listIndices)
      (isPolyTime_pair (isPolyTime_const 4)
        (combineP
          (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd isPolyTime_addNat)
          (isPolyTime_comp
            (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd (isPolyTime_listGetD 0))
            isPolyTime_singleton)
          isPolyTime_cons)))
    isPolyTime_cons

lemma isPolyTime_andChainGates :
    IsPolyTime (fun p : ℕ × List ℕ => andChainGates p.1 p.2) :=
  combineP (isPolyTime_const gT)
    (isPolyTime_mapCtx
      (isPolyTime_comp (g := fun xs : List ℕ => List.range xs.length) isPolyTime_snd isPolyTime_listIndices)
      (isPolyTime_pair (isPolyTime_const 3)
        (combineP
          (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd isPolyTime_addNat)
          (isPolyTime_comp
            (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd (isPolyTime_listGetD 0))
            isPolyTime_singleton)
          isPolyTime_cons)))
    isPolyTime_cons

lemma flatMap_constLen_length {α β : Type*} (xs : List α) (g : α → List β) (L : ℕ)
    (hL : ∀ x ∈ xs, (g x).length = L) : (xs.flatMap g).length = xs.length * L := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, hL a (List.mem_cons_self ..),
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul, Nat.add_comm]

lemma flatMap_range_getElem? {β : Type*} (N L : ℕ) (g : ℕ → List β)
    (hL : ∀ i < N, (g i).length = L) {i j : ℕ} (hi : i < N) (hj : j < L) :
    ((List.range N).flatMap g)[i * L + j]? = (g i)[j]? := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ N) (i : ℕ) (hi : i < k),
      ((List.range k).flatMap g)[i * L + j]? = (g i)[j]? := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hpreLen : ((List.range k).flatMap g).length = k * L := by
        rw [flatMap_constLen_length _ _ L (fun x hx => hL x (by rw [List.mem_range] at hx; omega)),
          List.length_range]
      by_cases hik : i < k
      · have hlt : i * L + j < ((List.range k).flatMap g).length := by
          rw [hpreLen]
          calc i * L + j < i * L + L := by omega
            _ = (i + 1) * L := by rw [Nat.succ_mul]
            _ ≤ k * L := Nat.mul_le_mul_right L (by omega)
        rw [List.getElem?_append_left hlt]
        exact ih (by omega) i hik
      · have hieq : i = k := by omega
        subst hieq
        have hge : ((List.range i).flatMap g).length ≤ i * L + j := by rw [hpreLen]; omega
        rw [List.getElem?_append_right hge, hpreLen, Nat.add_sub_cancel_left]
  exact hgen N le_rfl i hi

lemma flatMap_range_split {β : Type*} (N L : ℕ) (g : ℕ → List β)
    (hL : ∀ i < N, (g i).length = L) {idx : ℕ} (hidx : idx < N) :
    ∃ pre post : List β,
      (List.range N).flatMap g = pre ++ g idx ++ post ∧ pre.length = idx * L := by
  have hsp : List.range N = List.range idx ++ [idx] ++ (List.range (N - idx - 1)).map (fun k => idx + 1 + k) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      simp only [List.getElem_range]
      by_cases h1 : k < idx
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      · by_cases h2 : k = idx
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton, List.getElem_map,
            List.getElem_range]
          omega
  refine ⟨(List.range idx).flatMap g,
    ((List.range (N - idx - 1)).map (fun k => idx + 1 + k)).flatMap g, ?_, ?_⟩
  · conv_lhs => rw [hsp]
    simp [List.flatMap_append]
  · rw [flatMap_constLen_length _ _ L (fun x hx => hL x (by rw [List.mem_range] at hx; omega)),
      List.length_range]

/-! ### 3C. Concrete Cook-Levin Multitape `TM -> BC` Unroller -/

/-- Flat representation of one time layer of wires for a multitape `TM`.
- `.1.1.1` = `wHalted`
- `.1.1.2.1` = `wHasOut`
- `.1.1.2.2` = `wFirstOut`
- `.1.2` = `wQ` (length `M.states + 1`)
- `.2.1` = `wHead` (length `(M.tapes + 1) * W`, indexed `i * W + p`)
- `.2.2` = `wCell` (length `(M.tapes + 1) * W * (M.symbols + 3)`, indexed `(i * W + p) * A + a`) -/
abbrev Layer := ((ℕ × (ℕ × ℕ)) × List ℕ) × (List ℕ × List ℕ)

/-- Encoded transition table entry for Cook-Levin unrolling:
`(q, syms, isHalt, nextQ, wrSyms, mvCodes, emit0, emit1)` -/
abbrev CLEntry := ((ℕ × List ℕ) × (Bool × ℕ)) × ((List ℕ × List ℕ) × (Bool × Bool))

noncomputable def clEntries (M : TM) : List CLEntry :=
  (Finset.univ : Finset (Fin (M.states + 1) × (Fin (M.tapes + 1) → Fin (M.symbols + 3)))).toList.map
    (fun p =>
      let symsL := (List.finRange (M.tapes + 1)).map (fun i => (p.2 i).val)
      match M.table p.1 p.2 false with
      | .halt => (((p.1.val, symsL), (true, 0)), (([], []), (false, false)))
      | .step next wr mv out =>
        (((p.1.val, symsL), (false, next.val)),
         (((List.finRange (M.tapes + 1)).map (fun i => (wr i).val),
           (List.finRange (M.tapes + 1)).map (fun i => moveCode (mv i))),
          (decide (out = some false), decide (out = some true)))))

def clInitGates (n : ℕ) : List RawGate :=
  gF :: gT :: (List.range n).map gNot

lemma clInitGates_length (n : ℕ) : (clInitGates n).length = n + 2 := by
  simp [clInitGates]

def clInitLayer (M : TM) (n : ℕ) (pref : List Bool) (T : ℕ) (b0 : ℕ) : Layer :=
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let W := 2 * T + 1
  let wF := b0
  let wT := b0 + 1
  let wQ := (List.range S).map (fun s => if decide (s = 0) then wT else wF)
  let wHead := (List.range K).flatMap (fun _ =>
    (List.range W).map (fun p => if decide (p = T) then wT else wF))
  let wCell := (List.range K).flatMap (fun i =>
    (List.range W).flatMap (fun p =>
      (List.range A).map (fun a =>
        if decide (i = 0) && decide (T ≤ p) then
          let pos := p - T
          if decide (pos + 1 ≤ pref.length) then
            let sym := if pref[pos]?.getD false then 2 else 1
            if decide (a = sym) then wT else wF
          else if decide (pos + 1 ≤ pref.length + n) then
            let idx := pos - pref.length
            if decide (a = 1) then b0 + 2 + idx
            else if decide (a = 2) then idx
            else wF
          else
            if decide (a = 0) then wT else wF
        else
          if decide (a = 0) then wT else wF)))
  (((wF, (wF, wF)), wQ), (wHead, wCell))

def stepGateCount (M : TM) (E W : ℕ) : ℕ :=
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let cOr := 3 + S + K * A + 3 * K
  3 + K * A * (2 * W + 1) + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S) +
    K * W * 7 + K * W * (3 + 3 * A)

def clReadBlock (W : ℕ) (L : Layer) (A b1 : ℕ) (ia : ℕ) : List RawGate :=
  let i := ia / A
  let a := ia % A
  let b := b1 + ia * (2 * W + 1)
  let ands := (List.range W).map (fun p =>
    gAnd (L.2.1[i * W + p]?.getD 0) (L.2.2[(i * W + p) * A + a]?.getD 0))
  ands ++ orChainGates (b + W) ((List.range W).map (fun p => b + p))

def clStepGates (M : TM) (entries : List CLEntry) (W : ℕ) (b0 : ℕ) (L : Layer) : List RawGate :=
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let E := entries.length
  let wF := b0
  let wNotH := b0 + 2
  let b1 := b0 + 3
  let readWire := fun i a => b1 + (i * A + a) * (2 * W + 1) + 2 * W
  let b2 := b1 + K * A * (2 * W + 1)
  let fireWire := fun e => b2 + e * (K + 3) + (K + 2)
  let b3 := b2 + E * (K + 3)
  let wNowHalt := b3 + E
  let wEmit0 := b3 + (E + 1) + E
  let wEmit1 := b3 + 2 * (E + 1) + E
  let wQNext := fun q' => b3 + (3 + q') * (E + 1) + E
  let wWrite := fun i a => b3 + (3 + S + i * A + a) * (E + 1) + E
  let wMove := fun i d => b3 + (3 + S + K * A + i * 3 + d) * (E + 1) + E
  let cOr := 3 + S + K * A + 3 * K
  let b4 := b3 + cOr * (E + 1)
  let b5 := b4 + (7 + 2 * S)
  let b6 := b5 + K * W * 7
  -- Batch 0 (3 gates)
  let gs0 : List RawGate := [gF, gT, gNot L.1.1.1]
  -- Batch 1 (K * A * (2 * W + 1) gates)
  let gs1 : List RawGate := (List.range (K * A)).flatMap (clReadBlock W L A b1)
  -- Batch 2 (E * (K + 3) gates)
  let gs2 : List RawGate := (List.range E).flatMap (fun e =>
    let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
    let inWires := wNotH :: (L.1.2[ent.1.1.1]?.getD 0) ::
      (List.range K).map (fun i => readWire i (ent.1.1.2[i]?.getD 0))
    andChainGates (b2 + e * (K + 3)) inWires)
  -- Batch 3 (cOr * (E + 1) gates)
  let orOfPred := fun (slot : ℕ) (pred : CLEntry → Bool) =>
    orChainGates (b3 + slot * (E + 1))
      ((List.range E).map (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        if pred ent then fireWire e else wF))
  let gs3_0 := orOfPred 0 (fun ent => ent.1.2.1)
  let gs3_1 := orOfPred 1 (fun ent => !ent.1.2.1 && ent.2.2.1)
  let gs3_2 := orOfPred 2 (fun ent => !ent.1.2.1 && ent.2.2.2)
  let gs3_q := (List.range S).flatMap (fun q' =>
    orOfPred (3 + q') (fun ent => !ent.1.2.1 && decide (ent.1.2.2 = q')))
  let gs3_w := (List.range K).flatMap (fun i =>
    (List.range A).flatMap (fun a =>
      orOfPred (3 + S + i * A + a) (fun ent => !ent.1.2.1 && decide (ent.2.1.1[i]?.getD 0 = a))))
  let gs3_m := (List.range K).flatMap (fun i =>
    (List.range 3).flatMap (fun d =>
      orOfPred (3 + S + K * A + i * 3 + d) (fun ent => !ent.1.2.1 && decide (ent.2.1.2[i]?.getD 0 = d))))
  let gs3 := gs3_0 ++ gs3_1 ++ gs3_2 ++ gs3_q ++ gs3_w ++ gs3_m
  -- Batch 4 (7 + 2 * S gates)
  let gs4_head : List RawGate :=
    [gOr L.1.1.1 wNowHalt,
     gOr wEmit0 wEmit1,
     gOr L.1.1.2.1 (b4 + 1),
     gAnd L.1.1.2.1 L.1.1.2.2,
     gNot L.1.1.2.1,
     gAnd (b4 + 4) wEmit1,
     gOr (b4 + 3) (b4 + 5)]
  let gs4_q : List RawGate := (List.range S).flatMap (fun q' =>
    [gAnd L.1.1.1 (L.1.2[q']?.getD 0), gOr (b4 + 7 + 2 * q') (wQNext q')])
  let gs4 := gs4_head ++ gs4_q
  -- Batch 5 (K * W * 7 gates)
  let gs5 : List RawGate := (List.range K).flatMap (fun i =>
    (List.range W).flatMap (fun p =>
      let bh := b5 + (i * W + p) * 7
      let hcur := L.2.1[i * W + p]?.getD 0
      let gLeft := if decide (p + 1 + 1 ≤ W) then gAnd (L.2.1[i * W + (p + 1)]?.getD 0) (wMove i 0) else gF
      let gRight := if decide (1 ≤ p) then gAnd (L.2.1[i * W + (p - 1)]?.getD 0) (wMove i 2) else gF
      [gAnd L.1.1.1 hcur,
       gAnd hcur (wMove i 1),
       gLeft,
       gRight,
       gOr bh (bh + 1),
       gOr (bh + 2) (bh + 3),
       gOr (bh + 4) (bh + 5)]))
  -- Batch 6 (K * W * (3 + 3 * A) gates)
  let gs6 : List RawGate := (List.range K).flatMap (fun i =>
    (List.range W).flatMap (fun p =>
      let bc := b6 + (i * W + p) * (3 + 3 * A)
      let hcur := L.2.1[i * W + p]?.getD 0
      let pre := [gNot hcur, gOr L.1.1.1 bc, gAnd hcur wNotH]
      let cells := (List.range A).flatMap (fun a =>
        let ba := bc + 3 + 3 * a
        [gAnd (bc + 2) (wWrite i a),
         gAnd (bc + 1) (L.2.2[(i * W + p) * A + a]?.getD 0),
         gOr ba (ba + 1)])
      pre ++ cells))
  gs0 ++ gs1 ++ gs2 ++ gs3 ++ gs4 ++ gs5 ++ gs6

def clNextLayer (M : TM) (E W b0 : ℕ) : Layer :=
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let cOr := 3 + S + K * A + 3 * K
  let b4 := b0 + 3 + K * A * (2 * W + 1) + E * (K + 3) + cOr * (E + 1)
  let b5 := b4 + (7 + 2 * S)
  let b6 := b5 + K * W * 7
  let wQ' := (List.range S).map (fun q' => b4 + 7 + 2 * q' + 1)
  let wHead' := (List.range K).flatMap (fun i =>
    (List.range W).map (fun p => b5 + (i * W + p) * 7 + 6))
  let wCell' := (List.range K).flatMap (fun i =>
    (List.range W).flatMap (fun p =>
      (List.range A).map (fun a => b6 + (i * W + p) * (3 + 3 * A) + 3 + 3 * a + 2)))
  (((b4, (b4 + 2, b4 + 6)), wQ'), (wHead', wCell'))

def clStepState (M : TM) (entries : List CLEntry) (n W : ℕ) (acc : List RawGate × Layer) :
    List RawGate × Layer :=
  let b0 := n + acc.1.length
  (acc.1 ++ clStepGates M entries W b0 acc.2, clNextLayer M entries.length W b0)

noncomputable def unrollTM (M : TM) (n : ℕ) (pref : List Bool) (fuel : List Bool)
    (gs0 : List RawGate) : List RawGate × ℕ :=
  let T := fuel.length
  let W := 2 * T + 1
  let bInit := n + gs0.length
  let initAcc : List RawGate × Layer := (gs0 ++ clInitGates n, clInitLayer M n pref T bInit)
  let entries := clEntries M
  let finalAcc := fuel.foldl (fun acc _ => clStepState M entries n W acc) initAcc
  (finalAcc.1, finalAcc.2.1.1.2.2)

/-! ### 3D. Validity and Correctness of `unrollTM` -/

lemma clReadBlock_length (W : ℕ) (L : Layer) (A b1 ia : ℕ) :
    (clReadBlock W L A b1 ia).length = 2 * W + 1 := by
  simp [clReadBlock, orChainGates_length]; omega

lemma clStepGates_length (M : TM) (entries : List CLEntry) (W b0 : ℕ) (L : Layer) :
    (clStepGates M entries W b0 L).length = stepGateCount M entries.length W := by
  unfold clStepGates stepGateCount
  dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil, orChainGates_length,
    List.length_map, List.length_range]
  rw [flatMap_constLen_length _ _ (2 * W + 1) (fun _ _ => clReadBlock_length ..),
    flatMap_constLen_length _ _ (M.tapes + 1 + 3) (fun _ _ => by simp [andChainGates_length]),
    flatMap_constLen_length _ _ (entries.length + 1) (fun _ _ => by simp [orChainGates_length]),
    flatMap_constLen_length _ _ ((M.symbols + 3) * (entries.length + 1)) (fun _ _ => by
      rw [flatMap_constLen_length _ _ (entries.length + 1) (fun _ _ => by simp [orChainGates_length]),
        List.length_range]),
    flatMap_constLen_length _ _ (3 * (entries.length + 1)) (fun _ _ => by
      rw [flatMap_constLen_length _ _ (entries.length + 1) (fun _ _ => by simp [orChainGates_length]),
        List.length_range]),
    flatMap_constLen_length _ _ 2 (fun _ _ => rfl),
    flatMap_constLen_length _ _ (W * 7) (fun _ _ => by
      rw [flatMap_constLen_length _ _ 7 (fun _ _ => rfl), List.length_range]),
    flatMap_constLen_length _ _ (W * (3 + 3 * (M.symbols + 3))) (fun _ _ => by
      rw [flatMap_constLen_length _ _ (3 + 3 * (M.symbols + 3)) (fun _ _ => by
        rw [List.length_append, flatMap_constLen_length _ _ 3 (fun _ _ => rfl), List.length_range]
        simp; omega), List.length_range])]
  simp only [List.length_range]
  ring

def LayerBounds (M : TM) (W bound : ℕ) (L : Layer) : Prop :=
  L.1.1.1 < bound ∧ L.1.1.2.1 < bound ∧ L.1.1.2.2 < bound ∧
  L.1.2.length = M.states + 1 ∧ (∀ w ∈ L.1.2, w < bound) ∧
  L.2.1.length = (M.tapes + 1) * W ∧ (∀ w ∈ L.2.1, w < bound) ∧
  L.2.2.length = (M.tapes + 1) * W * (M.symbols + 3) ∧ (∀ w ∈ L.2.2, w < bound)

lemma validRawGates_flatMap_blocks {n Lblk : ℕ} {gs : List RawGate} {N : ℕ}
    {blk : ℕ → List RawGate}
    (hgs : ValidRawGates n gs)
    (hlen : ∀ idx < N, (blk idx).length = Lblk)
    (hwf : ∀ idx < N, ∀ rg ∈ blk idx, WellFormedRaw rg)
    (href : ∀ (idx : ℕ) (hidx : idx < N) (j : ℕ) (hj : j < Lblk),
      ∀ a ∈ ((blk idx)[j]'(by rw [hlen idx hidx]; exact hj)).2,
        a < n + gs.length + idx * Lblk + j) :
    ValidRawGates n (gs ++ (List.range N).flatMap blk) := by
  apply validRawGates_append hgs
  · intro rg hrg
    rw [List.mem_flatMap] at hrg
    obtain ⟨idx, hidx, hm⟩ := hrg
    exact hwf idx (List.mem_range.mp hidx) rg hm
  · intro pos hpos a ha
    have hflatLen : ((List.range N).flatMap blk).length = N * Lblk := by
      rw [flatMap_constLen_length _ _ Lblk (fun i hi => hlen i (List.mem_range.mp hi)),
        List.length_range]
    have hpos' : pos < N * Lblk := hflatLen ▸ hpos
    have hLpos : 0 < Lblk := by
      by_contra h0; push Not at h0
      have : Lblk = 0 := by omega
      rw [this, Nat.mul_zero] at hpos'; omega
    let idx := pos / Lblk
    let j := pos % Lblk
    have hidx : idx < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj : j < Lblk := Nat.mod_lt pos hLpos
    have hdecomp : pos = idx * Lblk + j := by
      have hdm := Nat.div_add_mod pos Lblk
      rw [Nat.mul_comm] at hdm
      exact hdm.symm
    have hget : ((List.range N).flatMap blk)[pos]? = (blk idx)[j]? := by
      rw [hdecomp]; exact flatMap_range_getElem? N Lblk blk hlen hidx hj
    have hge1 : ((List.range N).flatMap blk)[pos]? = some (((List.range N).flatMap blk)[pos]) :=
      List.getElem?_eq_getElem hpos
    have hge2 : (blk idx)[j]? = some ((blk idx)[j]'(by rw [hlen idx hidx]; exact hj)) :=
      List.getElem?_eq_getElem (by rw [hlen idx hidx]; exact hj)
    rw [hge1, hge2, Option.some.injEq] at hget
    rw [hget] at ha
    have hlt := href idx hidx j hj a ha
    omega

lemma evalRawWires_subblock {gs pre blk post : List RawGate} {inp : List Bool}
    {j : ℕ} (hj : j < blk.length) :
    (evalRawWires (gs ++ (pre ++ blk ++ post)) inp)[inp.length + gs.length + pre.length + j]?.getD false =
      (evalRawWires ((gs ++ pre) ++ blk) inp)[inp.length + (gs ++ pre).length + j]?.getD false := by
  have hassoc : gs ++ (pre ++ blk ++ post) = ((gs ++ pre) ++ blk) ++ post := by
    simp [List.append_assoc]
  rw [hassoc, evalRawWires_prefix ((gs ++ pre) ++ blk) post inp _ (by simp; omega)]
  simp only [List.length_append, Nat.add_assoc]

lemma evalRawWires_single_in_append {gs pre : List RawGate} {rg : RawGate} {post : List RawGate}
    {inp : List Bool} :
    (evalRawWires (gs ++ (pre ++ [rg] ++ post)) inp)[inp.length + gs.length + pre.length]?.getD false =
      (rawToGate rg).eval (evalRawWires (gs ++ pre) inp) := by
  have h := evalRawWires_subblock (gs := gs) (pre := pre) (blk := [rg]) (post := post)
    (inp := inp) (j := 0) (by simp)
  rw [Nat.add_zero] at h
  rw [h, Nat.add_zero, evalRawWires_snoc]

lemma validRawGates_singleton_append {n : ℕ} {gs : List RawGate} {rg : RawGate}
    (hgs : ValidRawGates n gs) (hwf : WellFormedRaw rg)
    (href : ∀ a ∈ rg.2, a < n + gs.length) : ValidRawGates n (gs ++ [rg]) :=
  validRawGates_append hgs (fun x hx => by simp at hx; subst hx; exact hwf)
    (fun i hi a ha => by
      simp only [List.length_singleton] at hi
      have : i = 0 := by omega
      subst this; simpa using href a ha)

lemma clInitGates_valid (n : ℕ) (gs0 : List RawGate) (h0 : ValidRawGates n gs0) :
    ValidRawGates n (gs0 ++ clInitGates n) := by
  apply validRawGates_append h0
  · intro rg hrg
    simp only [clInitGates, List.mem_cons, List.mem_map] at hrg
    rcases hrg with rfl | rfl | ⟨j, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
  · intro i hi a ha
    cases i with
    | zero => simp [clInitGates, gF] at ha
    | succ i1 =>
      cases i1 with
      | zero => simp [clInitGates, gT] at ha
      | succ j =>
        simp only [clInitGates, List.length_cons, List.length_map, List.length_range] at hi
        simp only [clInitGates, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          gNot, List.mem_singleton] at ha
        omega

lemma clInitLayer_bounds (M : TM) (n : ℕ) (pref : List Bool) (T : ℕ) (b0 : ℕ) :
    LayerBounds M (2 * T + 1) (b0 + (n + 2)) (clInitLayer M n pref T b0) := by
  unfold LayerBounds clInitLayer
  dsimp only
  refine ⟨by omega, by omega, by omega, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨_, _, rfl⟩ := hw; split_ifs <;> omega
  · rw [flatMap_constLen_length _ _ (2 * T + 1) (fun _ _ => by simp), List.length_range]
  · intro w hw; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨_, _, _, _, rfl⟩ := hw; split_ifs <;> omega
  · rw [flatMap_constLen_length _ _ ((2 * T + 1) * (M.symbols + 3)) (fun _ _ => by
      rw [flatMap_constLen_length _ _ (M.symbols + 3) (fun _ _ => by simp), List.length_range]),
      List.length_range, Nat.mul_assoc]
  · intro w hw; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨_, _, p, _, a, _, rfl⟩ := hw
    split_ifs <;> simp_all <;> omega

lemma clNextLayer_bounds (M : TM) (E W b0 : ℕ) :
    LayerBounds M W (b0 + stepGateCount M E W) (clNextLayer M E W b0) := by
  unfold LayerBounds clNextLayer stepGateCount
  dsimp only
  have h1 : 0 < M.states + 1 := Nat.succ_pos _
  have h2 : 0 < M.tapes + 1 := Nat.succ_pos _
  have h3 : 0 < M.symbols + 3 := Nat.succ_pos _
  refine ⟨by omega, by omega, by omega, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨q', hq', rfl⟩ := hw; omega
  · rw [flatMap_constLen_length _ _ W (fun _ _ => by simp), List.length_range]
  · intro w hw; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, p, hp, rfl⟩ := hw
    have hip : i * W + p + 1 ≤ (M.tapes + 1) * W := by
      calc i * W + p + 1 ≤ i * W + W := by omega
        _ = (i + 1) * W := by rw [Nat.succ_mul]
        _ ≤ (M.tapes + 1) * W := Nat.mul_le_mul_right W (by omega)
    have hmul : (i * W + p) * 7 + 7 ≤ (M.tapes + 1) * W * 7 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 7 hip
    omega
  · rw [flatMap_constLen_length _ _ (W * (M.symbols + 3)) (fun _ _ => by
      rw [flatMap_constLen_length _ _ (M.symbols + 3) (fun _ _ => by simp), List.length_range]),
      List.length_range, Nat.mul_assoc]
  · intro w hw; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, p, hp, a, ha, rfl⟩ := hw
    have hip : i * W + p + 1 ≤ (M.tapes + 1) * W := by
      calc i * W + p + 1 ≤ i * W + W := by omega
        _ = (i + 1) * W := by rw [Nat.succ_mul]
        _ ≤ (M.tapes + 1) * W := Nat.mul_le_mul_right W (by omega)
    have hmul : (i * W + p) * (3 + 3 * (M.symbols + 3)) + (3 + 3 * (M.symbols + 3)) ≤
        (M.tapes + 1) * W * (3 + 3 * (M.symbols + 3)) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hip
    omega

lemma clStepGates_valid_46 (M : TM) (entries : List CLEntry) (n W b0 : ℕ) (L : Layer)
    (gs3 : List RawGate)
    (hV3_m : ValidRawGates n gs3)
    (hLB : LayerBounds M W b0 L)
    (hLen3 : n + gs3.length =
      b0 + 3 + (M.tapes + 1) * (M.symbols + 3) * (2 * W + 1) + entries.length * (M.tapes + 1 + 3) +
        (3 + (M.states + 1) + (M.tapes + 1) * (M.symbols + 3) + 3 * (M.tapes + 1)) * (entries.length + 1)) :
    let S := M.states + 1
    let K := M.tapes + 1
    let A := M.symbols + 3
    let E := entries.length
    let b1 := b0 + 3
    let b2 := b1 + K * A * (2 * W + 1)
    let b3 := b2 + E * (K + 3)
    let cOr := 3 + S + K * A + 3 * K
    let b4 := b3 + cOr * (E + 1)
    let b5 := b4 + (7 + 2 * S)
    let b6 := b5 + K * W * 7
    let wNowHalt := b3 + E
    let wEmit0 := b3 + (E + 1) + E
    let wEmit1 := b3 + 2 * (E + 1) + E
    let wQNext := fun q' => b3 + (3 + q') * (E + 1) + E
    let wWrite := fun i a => b3 + (3 + S + i * A + a) * (E + 1) + E
    let wMove := fun i d => b3 + (3 + S + K * A + i * 3 + d) * (E + 1) + E
    let gs4_head : List RawGate :=
      [gOr L.1.1.1 wNowHalt, gOr wEmit0 wEmit1, gOr L.1.1.2.1 (b4 + 1),
       gAnd L.1.1.2.1 L.1.1.2.2, gNot L.1.1.2.1, gAnd (b4 + 4) wEmit1, gOr (b4 + 3) (b4 + 5)]
    let gs4_q : List RawGate := (List.range S).flatMap (fun q' =>
      [gAnd L.1.1.1 (L.1.2[q']?.getD 0), gOr (b4 + 7 + 2 * q') (wQNext q')])
    let gs5_blk : List RawGate := (List.range K).flatMap (fun i =>
      (List.range W).flatMap (fun p =>
        let bh := b5 + (i * W + p) * 7
        let hcur := L.2.1[i * W + p]?.getD 0
        let gLeft := if decide (p + 1 + 1 ≤ W) then gAnd (L.2.1[i * W + (p + 1)]?.getD 0) (wMove i 0) else gF
        let gRight := if decide (1 ≤ p) then gAnd (L.2.1[i * W + (p - 1)]?.getD 0) (wMove i 2) else gF
        [gAnd L.1.1.1 hcur, gAnd hcur (wMove i 1), gLeft, gRight,
         gOr bh (bh + 1), gOr (bh + 2) (bh + 3), gOr (bh + 4) (bh + 5)]))
    let gs6_blk : List RawGate := (List.range K).flatMap (fun i =>
      (List.range W).flatMap (fun p =>
        let bc := b6 + (i * W + p) * (3 + 3 * A)
        let hcur := L.2.1[i * W + p]?.getD 0
        ([gNot hcur, gOr L.1.1.1 bc, gAnd hcur (b0 + 2)]) ++
          (List.range A).flatMap (fun a =>
            let ba := bc + 3 + 3 * a
            [gAnd (bc + 2) (wWrite i a), gAnd (bc + 1) (L.2.2[(i * W + p) * A + a]?.getD 0),
             gOr ba (ba + 1)])))
    ValidRawGates n ((((gs3 ++ gs4_head) ++ gs4_q) ++ gs5_blk) ++ gs6_blk) := by
  intro S K A E b1 b2 b3 cOr b4 b5 b6 wNowHalt wEmit0 wEmit1 wQNext wWrite wMove
    gs4_head gs4_q gs5_blk gs6_blk
  have hLgetQ : ∀ (q' : ℕ), L.1.2[q']?.getD 0 < b0 := fun q' => by
    cases hg : L.1.2[q']? with
    | none => simp only [Option.getD_none]; have := hLB.1; omega
    | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.1 w (List.mem_of_getElem? hg)
  have hLgetH : ∀ (idx : ℕ), L.2.1[idx]?.getD 0 < b0 := fun idx => by
    cases hg : L.2.1[idx]? with
    | none => simp only [Option.getD_none]; have := hLB.1; omega
    | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.2.2.1 w (List.mem_of_getElem? hg)
  have hLgetC : ∀ (idx : ℕ), L.2.2[idx]?.getD 0 < b0 := fun idx => by
    cases hg : L.2.2[idx]? with
    | none => simp only [Option.getD_none]; have := hLB.1; omega
    | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.2.2.2.2 w (List.mem_of_getElem? hg)
  have hLen3' : n + gs3.length = b4 := hLen3
  have hV4h : ValidRawGates n (gs3 ++ gs4_head) := by
    apply validRawGates_append hV3_m
    · intro rg hrg; simp only [gs4_head, List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
    · intro i hi a ha
      rw [hLen3']
      have h3lt4 : b3 + 2 * (E + 1) + E < b4 := by
        dsimp only [b4, cOr]
        have : 3 * (E + 1) ≤ (3 + S + K * A + 3 * K) * (E + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hNH : wNowHalt < b4 := by dsimp only [wNowHalt]; omega
      have hE0 : wEmit0 < b4 := by dsimp only [wEmit0]; omega
      have hE1 : wEmit1 < b4 := by dsimp only [wEmit1]; omega
      have h0lt4 : b0 ≤ b4 := by dsimp only [b4, b3, b2, b1]; omega
      have hL1 := hLB.1; have hL2 := hLB.2.1; have hL3 := hLB.2.2.1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by simp [gs4_head] at hi; omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [gs4_head, List.getElem_cons_succ, List.getElem_cons_zero, gOr, gAnd, gNot,
          List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> omega)
  have hLen4h : n + (gs3 ++ gs4_head).length = b4 + 7 := by
    simp only [List.length_append, gs4_head, List.length_cons, List.length_nil]; omega
  have hV4q : ValidRawGates n ((gs3 ++ gs4_head) ++ gs4_q) := by
    apply validRawGates_flatMap_blocks (Lblk := 2) hV4h (fun _ _ => rfl)
    · intro q' _ rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
    · intro q' hq' j hj a ha
      rw [hLen4h]
      have h0lt4 : b0 ≤ b4 := by dsimp only [b4, b3, b2, b1]; omega
      have hQlt4 : wQNext q' < b4 := by
        dsimp only [wQNext, b4, cOr]
        have : (3 + q' + 1) * (E + 1) ≤ (3 + S + K * A + 3 * K) * (E + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      have hL1 := hLB.1; have hLq := hLgetQ q'
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        (simp only [List.getElem_cons_succ, List.getElem_cons_zero, gOr, gAnd,
          List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> omega)
  have hLen4 : n + ((gs3 ++ gs4_head) ++ gs4_q).length = b5 := by
    rw [List.length_append, show gs4_q.length = S * 2 by
      dsimp only [gs4_q]; rw [flatMap_constLen_length _ _ 2 (fun _ _ => rfl), List.length_range]]
    dsimp only [b5]; omega
  -- Helper for Batch 5
  have hV5_gen : ∀ (cur4 : List RawGate), ValidRawGates n cur4 → n + cur4.length = b5 →
      ValidRawGates n (cur4 ++ gs5_blk) := by
    intro cur4 hcur4 hlen4
    have hMoveLt : ∀ i < K, ∀ d < 3, wMove i d < b5 := by
      intro i hi d hd
      have h1 : (3 + S + K * A + i * 3 + d + 1) * (E + 1) ≤ cOr * (E + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [cOr]; omega)
      rw [Nat.succ_mul] at h1
      dsimp only [wMove, b5, b4]; omega
    have h0lt5 : b0 ≤ b5 := by dsimp only [b5, b4, b3, b2, b1]; omega
    let f5 : ℕ → List RawGate := fun i =>
      (List.range W).flatMap (fun p =>
        let bh := b5 + (i * W + p) * 7
        let hcur := L.2.1[i * W + p]?.getD 0
        let gLeft := if decide (p + 1 + 1 ≤ W) then gAnd (L.2.1[i * W + (p + 1)]?.getD 0) (wMove i 0) else gF
        let gRight := if decide (1 ≤ p) then gAnd (L.2.1[i * W + (p - 1)]?.getD 0) (wMove i 2) else gF
        [gAnd L.1.1.1 hcur, gAnd hcur (wMove i 1), gLeft, gRight,
         gOr bh (bh + 1), gOr (bh + 2) (bh + 3), gOr (bh + 4) (bh + 5)])
    have hloop : ∀ (k0 : ℕ) (hk0 : k0 ≤ K), ValidRawGates n (cur4 ++ (List.range k0).flatMap f5) := by
      intro k0
      induction k0 with
      | zero => intro _; simpa using hcur4
      | succ k0 ih =>
        intro hk0
        rw [List.range_succ (n := k0), List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ← List.append_assoc]
        have hpre := ih (by omega)
        have hpreLen : n + (cur4 ++ (List.range k0).flatMap f5).length = b5 + k0 * W * 7 := by
          rw [List.length_append, flatMap_constLen_length _ _ (W * 7) (fun _ _ => by
            dsimp only [f5]
            rw [flatMap_constLen_length _ _ 7 (fun _ _ => rfl), List.length_range]),
            List.length_range, ← Nat.mul_assoc]
          omega
        dsimp only [f5]
        apply validRawGates_flatMap_blocks (Lblk := 7) hpre (fun _ _ => rfl)
        · intro p _ rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
          rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
          · split_ifs; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))); exact Or.inl rfl
          · split_ifs; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))); exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
        · intro p hp j hj a ha
          rw [hpreLen]
          have hL1 := hLB.1; have hH0 := hLgetH (k0 * W + p)
          have hH1 := hLgetH (k0 * W + (p + 1)); have hH2 := hLgetH (k0 * W + (p - 1))
          have hm0 := hMoveLt k0 (by omega) 0 (by omega)
          have hm1 := hMoveLt k0 (by omega) 1 (by omega)
          have hm2 := hMoveLt k0 (by omega) 2 (by omega)
          have hadd : b5 + k0 * W * 7 + p * 7 = b5 + (k0 * W + p) * 7 := by ring
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [List.getElem_cons_zero, gAnd, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero, gAnd, List.mem_cons,
              List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha
            split_ifs at ha
            · simp only [gAnd, List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl <;> omega
            · simp [gF] at ha
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha
            split_ifs at ha
            · simp only [gAnd, List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl <;> omega
            · simp [gF] at ha
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero, gOr, List.mem_cons,
              List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero, gOr, List.mem_cons,
              List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero, gOr, List.mem_cons,
              List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
    exact hloop K le_rfl
  have hV5 := hV5_gen _ hV4q hLen4
  have hLen5 : n + (((gs3 ++ gs4_head) ++ gs4_q) ++ gs5_blk).length = b6 := by
    rw [List.length_append, show gs5_blk.length = K * W * 7 by
      dsimp only [gs5_blk]
      rw [flatMap_constLen_length _ _ (W * 7) (fun _ _ => by
        rw [flatMap_constLen_length _ _ 7 (fun _ _ => rfl), List.length_range]),
        List.length_range, ← Nat.mul_assoc]]
    dsimp only [b6]; omega
  -- Helper for Batch 6
  have hV6_gen : ∀ (cur5 : List RawGate), ValidRawGates n cur5 → n + cur5.length = b6 →
      ValidRawGates n (cur5 ++ gs6_blk) := by
    intro cur5 hcur5 hlen5
    have hWriteLt : ∀ i < K, ∀ a < A, wWrite i a < b6 := by
      intro i hi a ha
      have h1 : i * A + a + 1 ≤ K * A := by
        calc i * A + a + 1 ≤ i * A + A := by omega
          _ = (i + 1) * A := by rw [Nat.succ_mul]
          _ ≤ K * A := Nat.mul_le_mul_right A (by omega)
      have h2 : (3 + S + i * A + a + 1) * (E + 1) ≤ cOr * (E + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [cOr]; omega)
      rw [Nat.succ_mul] at h2
      dsimp only [wWrite, b6, b5, b4]; omega
    have h0lt6 : b0 + 2 < b6 := by dsimp only [b6, b5, b4, b3, b2, b1]; omega
    let f6 : ℕ → List RawGate := fun i =>
      (List.range W).flatMap (fun p =>
        let bc := b6 + (i * W + p) * (3 + 3 * A)
        let hcur := L.2.1[i * W + p]?.getD 0
        ([gNot hcur, gOr L.1.1.1 bc, gAnd hcur (b0 + 2)]) ++
          (List.range A).flatMap (fun a =>
            let ba := bc + 3 + 3 * a
            [gAnd (bc + 2) (wWrite i a), gAnd (bc + 1) (L.2.2[(i * W + p) * A + a]?.getD 0),
             gOr ba (ba + 1)]))
    have hloop6 : ∀ (k0 : ℕ) (hk0 : k0 ≤ K), ValidRawGates n (cur5 ++ (List.range k0).flatMap f6) := by
      intro k0
      induction k0 with
      | zero => intro _; simpa using hcur5
      | succ k0 ih =>
        intro hk0
        rw [List.range_succ (n := k0), List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ← List.append_assoc]
        have hpre := ih (by omega)
        have hpreLen : n + (cur5 ++ (List.range k0).flatMap f6).length = b6 + k0 * W * (3 + 3 * A) := by
          rw [List.length_append, flatMap_constLen_length _ _ (W * (3 + 3 * A)) (fun _ _ => by
            dsimp only [f6]
            rw [flatMap_constLen_length _ _ (3 + 3 * A) (fun _ _ => by
              rw [List.length_append, flatMap_constLen_length _ _ 3 (fun _ _ => rfl), List.length_range]
              simp; omega), List.length_range]), List.length_range, ← Nat.mul_assoc]
          omega
        dsimp only [f6]
        apply validRawGates_flatMap_blocks (Lblk := 3 + 3 * A) hpre (fun _ _ => by
          rw [List.length_append, flatMap_constLen_length _ _ 3 (fun _ _ => rfl), List.length_range]
          simp; omega)
        · intro p _ rg hrg
          rcases List.mem_append.mp hrg with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
          · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h2
            obtain ⟨a, _, rfl | rfl | rfl⟩ := h2
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
        · intro p hp j hj x hx
          rw [hpreLen]
          have hadd : b6 + k0 * W * (3 + 3 * A) + p * (3 + 3 * A) = b6 + (k0 * W + p) * (3 + 3 * A) := by ring
          have hL1 := hLB.1; have hH := hLgetH (k0 * W + p)
          by_cases hj3 : j < 3
          · rw [List.getElem_append_left (by simp; omega)] at hx
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
            · simp only [List.getElem_cons_zero, gNot, List.mem_singleton] at hx; omega
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero, gOr, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> omega
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero, gAnd, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> omega
          · rw [List.getElem_append_right (by simp; omega)] at hx
            simp only [List.length_cons, List.length_nil] at hx
            let j' := j - 3
            have hj' : j' < 3 * A := by omega
            let a := j' / 3
            let r := j' % 3
            have haA : a < A := Nat.div_lt_of_lt_mul (by omega)
            have hr3 : r < 3 := Nat.mod_lt j' (by omega)
            have hdec : j' = a * 3 + r := by have := Nat.div_add_mod j' 3; omega
            have hge := flatMap_range_getElem? A 3 (fun a =>
                let bc := b6 + (k0 * W + p) * (3 + 3 * A)
                let ba := bc + 3 + 3 * a
                [gAnd (bc + 2) (wWrite k0 a),
                 gAnd (bc + 1) (L.2.2[(k0 * W + p) * A + a]?.getD 0),
                 gOr ba (ba + 1)]) (fun _ _ => rfl) haA hr3
            have hj'len : j' < ((List.range A).flatMap (fun a =>
                let bc := b6 + (k0 * W + p) * (3 + 3 * A)
                let ba := bc + 3 + 3 * a
                [gAnd (bc + 2) (wWrite k0 a),
                 gAnd (bc + 1) (L.2.2[(k0 * W + p) * A + a]?.getD 0),
                 gOr ba (ba + 1)])).length := by
              rw [flatMap_constLen_length _ _ 3 (fun _ _ => rfl), List.length_range]; omega
            rw [← hdec, List.getElem?_eq_getElem hj'len, List.getElem?_eq_getElem (by simp; omega),
              Option.some.injEq] at hge
            change x ∈ (((List.range A).flatMap _)[j']'hj'len).2 at hx
            rw [hge] at hx
            have hW := hWriteLt k0 (by omega) a haA
            have hC := hLgetC ((k0 * W + p) * A + a)
            rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr <;>
              (simp only [hr, List.getElem_cons_succ, List.getElem_cons_zero, gAnd, gOr,
                List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega)
    exact hloop6 K le_rfl
  exact hV6_gen _ hV5 hLen5

lemma clStepGates_valid (M : TM) (entries : List CLEntry) (n W : ℕ) (gs : List RawGate) (L : Layer)
    (hgs : ValidRawGates n gs) (hLB : LayerBounds M W (n + gs.length) L)
    (hEnt : ∀ ent ∈ entries, ∀ x ∈ ent.1.1.2, x < M.symbols + 3) :
    ValidRawGates n (gs ++ clStepGates M entries W (n + gs.length) L) := by
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let E := entries.length
  let b0 := n + gs.length
  let b1 := b0 + 3
  let b2 := b1 + K * A * (2 * W + 1)
  let b3 := b2 + E * (K + 3)
  let cOr := 3 + S + K * A + 3 * K
  let b4 := b3 + cOr * (E + 1)
  let b5 := b4 + (7 + 2 * S)
  let b6 := b5 + K * W * 7
  have hLgetQ : ∀ (q' : ℕ), L.1.2[q']?.getD 0 < b0 := fun q' => by
    cases hg : L.1.2[q']? with
    | none => simp only [Option.getD_none]; have := hLB.1; omega
    | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.1 w (List.mem_of_getElem? hg)
  have hLgetH : ∀ (idx : ℕ), L.2.1[idx]?.getD 0 < b0 := fun idx => by
    cases hg : L.2.1[idx]? with
    | none => simp only [Option.getD_none]; have := hLB.1; omega
    | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.2.2.1 w (List.mem_of_getElem? hg)
  have hLgetC : ∀ (idx : ℕ), L.2.2[idx]?.getD 0 < b0 := fun idx => by
    cases hg : L.2.2[idx]? with
    | none => simp only [Option.getD_none]; have := hLB.1; omega
    | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.2.2.2.2 w (List.mem_of_getElem? hg)
  unfold clStepGates
  dsimp only
  simp only [← List.append_assoc]
  -- Batch 0
  have hV0 : ValidRawGates n (gs ++ [gF, gT, gNot L.1.1.1]) := by
    apply validRawGates_append hgs
    · intro rg hrg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · intro i hi a ha
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by simp at hi; omega) with rfl | rfl | rfl
      · simp [gF] at ha
      · simp [gT] at ha
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero, gNot, List.mem_singleton] at ha
        have := hLB.1; omega
  have hLen0 : (gs ++ [gF, gT, gNot L.1.1.1]).length = gs.length + 3 := by simp
  -- Batch 1
  have hV1 : ValidRawGates n ((gs ++ [gF, gT, gNot L.1.1.1]) ++
      (List.range (K * A)).flatMap (clReadBlock W L A b1)) := by
    apply validRawGates_flatMap_blocks hV0 (fun _ _ => clReadBlock_length ..)
    · intro ia _ rg hrg
      unfold clReadBlock at hrg
      rcases List.mem_append.mp hrg with hm | hm
      · simp only [List.mem_map] at hm; obtain ⟨p, _, rfl⟩ := hm
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
      · simp only [orChainGates, List.mem_cons, List.mem_map] at hm
        rcases hm with rfl | ⟨j, _, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
    · intro ia hia j hj a ha
      unfold clReadBlock at ha
      by_cases hjW : j < W
      · rw [List.getElem_append_left (by simp; omega)] at ha
        simp only [List.getElem_map, List.getElem_range, gAnd, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        rcases ha with rfl | rfl
        · have := hLgetH (ia / A * W + j); rw [hLen0]; omega
        · have := hLgetC ((ia / A * W + j) * A + ia % A); rw [hLen0]; omega
      · have hge := List.getElem?_append_right (l₁ := (List.range W).map (fun p =>
            gAnd (L.2.1[ia / A * W + p]?.getD 0) (L.2.2[(ia / A * W + p) * A + ia % A]?.getD 0)))
          (l₂ := orChainGates (b1 + ia * (2 * W + 1) + W)
            ((List.range W).map (fun p => b1 + ia * (2 * W + 1) + p))) (i := j) (by simp; omega)
        have hjlt : j < (clReadBlock W L A b1 ia).length := by rw [clReadBlock_length]; exact hj
        have hlen1 : ((List.range W).map (fun p =>
            gAnd (L.2.1[ia / A * W + p]?.getD 0) (L.2.2[(ia / A * W + p) * A + ia % A]?.getD 0))).length = W := by simp
        rw [hlen1] at hge
        have hge2 : (clReadBlock W L A b1 ia)[j]? = some (clReadBlock W L A b1 ia)[j] :=
          List.getElem?_eq_getElem hjlt
        have hmem : a ∈ ((orChainGates (b1 + ia * (2 * W + 1) + W)
            ((List.range W).map (fun p => b1 + ia * (2 * W + 1) + p)))[j - W]'(by simp [orChainGates_length]; omega)).2 := by
          have hge3 : (clReadBlock W L A b1 ia)[j]? =
              (orChainGates (b1 + ia * (2 * W + 1) + W)
                ((List.range W).map (fun p => b1 + ia * (2 * W + 1) + p)))[j - W]? := hge
          rw [hge2, List.getElem?_eq_getElem (by simp [orChainGates_length]; omega), Option.some.injEq] at hge3
          have ha' : a ∈ (clReadBlock W L A b1 ia)[j].2 := ha
          rwa [hge3] at ha'
        by_cases h0 : j = W
        · subst h0; simp [orChainGates, gF] at hmem
        · have hkW : j - W - 1 < W := by omega
          have hgetOr : (orChainGates (b1 + ia * (2 * W + 1) + W)
              ((List.range W).map (fun p => b1 + ia * (2 * W + 1) + p)))[j - W]'(by simp [orChainGates_length]; omega) =
              gOr (b1 + ia * (2 * W + 1) + W + (j - W - 1)) (b1 + ia * (2 * W + 1) + (j - W - 1)) := by
            have hidx : j - W = (j - W - 1) + 1 := by omega
            have hq := List.getElem?_eq_getElem (l := orChainGates (b1 + ia * (2 * W + 1) + W)
                ((List.range W).map (fun p => b1 + ia * (2 * W + 1) + p))) (i := j - W)
                (by simp [orChainGates_length]; omega)
            have hq1 : (orChainGates (b1 + ia * (2 * W + 1) + W)
                ((List.range W).map (fun p => b1 + ia * (2 * W + 1) + p)))[j - W]? =
                (orChainGates (b1 + ia * (2 * W + 1) + W)
                ((List.range W).map (fun p => b1 + ia * (2 * W + 1) + p)))[(j - W - 1) + 1]? :=
              congrArg _ hidx
            rw [hq1] at hq
            simp only [orChainGates, List.getElem?_cons_succ, List.getElem?_map, List.length_map,
              List.length_range, List.getElem?_range hkW, Option.map_some, Option.getD_some,
              Option.some.injEq] at hq
            simpa [orChainGates] using hq.symm
          rw [hgetOr] at hmem
          simp only [gOr, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · rw [hLen0]; dsimp only [b1, b0]; omega
          · rw [hLen0]; dsimp only [b1, b0]; omega
  set gs1 := (gs ++ [gF, gT, gNot L.1.1.1]) ++ (List.range (K * A)).flatMap (clReadBlock W L A b1)
  have hLen1 : n + gs1.length = b2 := by
    simp only [gs1, List.length_append, hLen0, flatMap_constLen_length _ _ (2 * W + 1)
      (fun _ _ => clReadBlock_length ..), List.length_range, b2, b1, b0]
    omega
  -- Batch 2
  have hV2 : ValidRawGates n (gs1 ++ (List.range E).flatMap (fun e =>
      let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
      let inWires := (b0 + 2) :: (L.1.2[ent.1.1.1]?.getD 0) ::
        (List.range K).map (fun i => b1 + (i * A + ent.1.1.2[i]?.getD 0) * (2 * W + 1) + 2 * W)
      andChainGates (b2 + e * (K + 3)) inWires)) := by
    apply validRawGates_flatMap_blocks (Lblk := K + 3) hV1 (fun _ _ => by simp [andChainGates_length])
    · intro e _ rg hrg
      simp only [andChainGates, List.mem_cons, List.mem_map] at hrg
      rcases hrg with rfl | ⟨j, _, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
    · intro e he j hj a ha
      cases j with
      | zero => simp [andChainGates, gT] at ha
      | succ k =>
        simp only [andChainGates, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          gAnd, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · rw [hLen1]; omega
        · rw [hLen1]
          cases k with
          | zero => simp only [List.getElem?_cons_zero, Option.getD_some]; dsimp only [b2, b1, b0]; omega
          | succ k1 =>
            cases k1 with
            | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              have := hLgetQ (entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))).1.1.1
              dsimp only [b2, b1, b0]; omega
            | succ i =>
              have hiK : i < K := by omega
              simp only [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hiK,
                Option.map_some, Option.getD_some]
              have hsymA : (entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))).1.1.2[i]?.getD 0 < A := by
                have heE : e < entries.length := he
                rw [List.getElem?_eq_getElem heE, Option.getD_some]
                cases hgi : entries[e].1.1.2[i]? with
                | none => simp only [Option.getD_none]; dsimp only [A]; omega
                | some sym =>
                  rw [Option.getD_some]
                  exact hEnt entries[e] (List.getElem_mem heE) sym (List.mem_of_getElem? hgi)
              have hia : i * A + (entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))).1.1.2[i]?.getD 0 + 1 ≤ K * A := by
                calc i * A + _ + 1 ≤ i * A + A := by omega
                  _ = (i + 1) * A := by rw [Nat.succ_mul]
                  _ ≤ K * A := Nat.mul_le_mul_right A (by omega)
              have hmul : (i * A + (entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))).1.1.2[i]?.getD 0) * (2 * W + 1) + (2 * W + 1) ≤
                  K * A * (2 * W + 1) := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hia
              dsimp only [b2, b1, b0]; omega
  set gs2 := gs1 ++ (List.range E).flatMap (fun e =>
      let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
      let inWires := (b0 + 2) :: (L.1.2[ent.1.1.1]?.getD 0) ::
        (List.range K).map (fun i => b1 + (i * A + ent.1.1.2[i]?.getD 0) * (2 * W + 1) + 2 * W)
      andChainGates (b2 + e * (K + 3)) inWires)
  have hLen2 : n + gs2.length = b3 := by
    dsimp only [gs2]
    rw [List.length_append, flatMap_constLen_length _ _ (K + 3)
      (fun _ _ => by simp [andChainGates_length]), List.length_range]
    dsimp only [b3]; omega
  -- Helper for Batch 3 OR-chains
  have hOrPredValid : ∀ (cur : List RawGate) (slot : ℕ) (pred : CLEntry → Bool),
      ValidRawGates n cur → n + cur.length = b3 + slot * (E + 1) →
      ValidRawGates n (cur ++ orChainGates (b3 + slot * (E + 1))
        ((List.range E).map (fun e =>
          let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
          if pred ent then b2 + e * (K + 3) + (K + 2) else b0))) := by
    intro cur slot pred hcur hlenCur
    rw [← hlenCur]
    have hv := orChainGates_valid n cur ((List.range E).map (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        if pred ent then b2 + e * (K + 3) + (K + 2) else b0)) (by
      intro w hw
      simp only [List.mem_map, List.mem_range] at hw
      obtain ⟨e, he, rfl⟩ := hw
      rw [hlenCur]
      split_ifs
      · have hmul : (e + 1) * (K + 3) ≤ E * (K + 3) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hmul
        dsimp only [b3, b2, b1, b0]; omega
      · dsimp only [b3, b2, b1, b0]; omega)
    exact validRawGates_append hcur hv.1 hv.2
  have hOrPredRange : ∀ (cur : List RawGate) (N baseSlot : ℕ) (pred : ℕ → CLEntry → Bool),
      ValidRawGates n cur → n + cur.length = b3 + baseSlot * (E + 1) →
      ValidRawGates n (cur ++ (List.range N).flatMap (fun idx =>
        orChainGates (b3 + (baseSlot + idx) * (E + 1))
          ((List.range E).map (fun e =>
            let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
            if pred idx ent then b2 + e * (K + 3) + (K + 2) else b0)))) := by
    intro cur N baseSlot pred hcur hlenCur
    induction N generalizing cur baseSlot pred with
    | zero => simpa using hcur
    | succ N ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ← List.append_assoc]
      have hpre := ih cur baseSlot pred hcur hlenCur
      have hpreLen : n + (cur ++ (List.range N).flatMap (fun idx =>
          orChainGates (b3 + (baseSlot + idx) * (E + 1))
            ((List.range E).map (fun e =>
              let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
              if pred idx ent then b2 + e * (K + 3) + (K + 2) else b0)))).length =
          b3 + (baseSlot + N) * (E + 1) := by
        rw [List.length_append, flatMap_constLen_length _ _ (E + 1)
          (fun _ _ => by simp [orChainGates_length]), List.length_range]
        rw [Nat.add_mul]; omega
      exact hOrPredValid _ (baseSlot + N) (pred N) hpre hpreLen
  -- Batch 3: 6 sub-parts
  set gs3_0 := gs2 ++ orChainGates (b3 + 0 * (E + 1))
    ((List.range E).map (fun e =>
      let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
      if ent.1.2.1 then b2 + e * (K + 3) + (K + 2) else b0))
  have hV3_0 : ValidRawGates n gs3_0 := hOrPredValid gs2 0 (fun ent => ent.1.2.1) hV2 (by simpa using hLen2)
  have hLen3_0 : n + gs3_0.length = b3 + 1 * (E + 1) := by
    dsimp only [gs3_0]; simp only [List.length_append, orChainGates_length, List.length_map, List.length_range]; omega
  set gs3_1 := gs3_0 ++ orChainGates (b3 + 1 * (E + 1))
    ((List.range E).map (fun e =>
      let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
      if !ent.1.2.1 && ent.2.2.1 then b2 + e * (K + 3) + (K + 2) else b0))
  have hV3_1 : ValidRawGates n gs3_1 := hOrPredValid gs3_0 1 (fun ent => !ent.1.2.1 && ent.2.2.1) hV3_0 hLen3_0
  have hLen3_1 : n + gs3_1.length = b3 + 2 * (E + 1) := by
    dsimp only [gs3_1]; simp only [List.length_append, orChainGates_length, List.length_map, List.length_range]; omega
  set gs3_2 := gs3_1 ++ orChainGates (b3 + 2 * (E + 1))
    ((List.range E).map (fun e =>
      let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
      if !ent.1.2.1 && ent.2.2.2 then b2 + e * (K + 3) + (K + 2) else b0))
  have hV3_2 : ValidRawGates n gs3_2 := hOrPredValid gs3_1 2 (fun ent => !ent.1.2.1 && ent.2.2.2) hV3_1 hLen3_1
  have hLen3_2 : n + gs3_2.length = b3 + 3 * (E + 1) := by
    dsimp only [gs3_2]; simp only [List.length_append, orChainGates_length, List.length_map, List.length_range]; omega
  set gs3_q := gs3_2 ++ (List.range S).flatMap (fun q' =>
    orChainGates (b3 + (3 + q') * (E + 1))
      ((List.range E).map (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        if !ent.1.2.1 && decide (ent.1.2.2 = q') then b2 + e * (K + 3) + (K + 2) else b0)))
  have hV3_q : ValidRawGates n gs3_q :=
    hOrPredRange gs3_2 S 3 (fun q' ent => !ent.1.2.1 && decide (ent.1.2.2 = q')) hV3_2 hLen3_2
  have hLen3_q : n + gs3_q.length = b3 + (3 + S) * (E + 1) := by
    dsimp only [gs3_q]
    rw [List.length_append, flatMap_constLen_length _ _ (E + 1) (fun _ _ => by simp [orChainGates_length]),
      List.length_range]
    have : (3 + S) * (E + 1) = 3 * (E + 1) + S * (E + 1) := by ring
    omega
  -- Batch 3w: nested K × A
  set f3w : ℕ → List RawGate := fun i =>
    (List.range A).flatMap (fun a =>
      orChainGates (b3 + (3 + S + i * A + a) * (E + 1))
        ((List.range E).map (fun e =>
          let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
          if !ent.1.2.1 && decide (ent.2.1.1[i]?.getD 0 = a) then b2 + e * (K + 3) + (K + 2) else b0)))
  set gs3_w := gs3_q ++ (List.range K).flatMap f3w
  have hV3_w : ValidRawGates n gs3_w := by
    have hloop : ∀ (k0 : ℕ) (cur : List RawGate), ValidRawGates n cur →
        n + cur.length = b3 + (3 + S) * (E + 1) →
        ValidRawGates n (cur ++ (List.range k0).flatMap f3w) := by
      intro k0
      induction k0 with
      | zero => intro cur hc _; simpa using hc
      | succ k0 ih =>
        intro cur hc hcl
        rw [List.range_succ (n := k0), List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ← List.append_assoc]
        have hpre := ih cur hc hcl
        have hpreLen : n + (cur ++ (List.range k0).flatMap f3w).length =
            b3 + (3 + S + k0 * A) * (E + 1) := by
          rw [List.length_append, flatMap_constLen_length _ _ (A * (E + 1)) (fun _ _ => by
            dsimp only [f3w]
            rw [flatMap_constLen_length _ _ (E + 1) (fun _ _ => by simp [orChainGates_length]),
              List.length_range]), List.length_range]
          have : (3 + S + k0 * A) * (E + 1) = (3 + S) * (E + 1) + k0 * (A * (E + 1)) := by ring
          omega
        exact hOrPredRange _ A (3 + S + k0 * A)
          (fun a ent => !ent.1.2.1 && decide (ent.2.1.1[k0]?.getD 0 = a)) hpre hpreLen
    exact hloop K gs3_q hV3_q hLen3_q
  have hLen3_w : n + gs3_w.length = b3 + (3 + S + K * A) * (E + 1) := by
    dsimp only [gs3_w, f3w]
    rw [List.length_append, flatMap_constLen_length _ _ (A * (E + 1)) (fun _ _ => by
      rw [flatMap_constLen_length _ _ (E + 1) (fun _ _ => by simp [orChainGates_length]),
        List.length_range]), List.length_range]
    have : (3 + S + K * A) * (E + 1) = (3 + S) * (E + 1) + K * (A * (E + 1)) := by ring
    omega
  -- Batch 3m: nested K × 3
  set f3m : ℕ → List RawGate := fun i =>
    (List.range 3).flatMap (fun d =>
      orChainGates (b3 + (3 + S + K * A + i * 3 + d) * (E + 1))
        ((List.range E).map (fun e =>
          let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
          if !ent.1.2.1 && decide (ent.2.1.2[i]?.getD 0 = d) then b2 + e * (K + 3) + (K + 2) else b0)))
  set gs3 := gs3_w ++ (List.range K).flatMap f3m
  have hV3_m : ValidRawGates n gs3 := by
    have hloop : ∀ (k0 : ℕ) (cur : List RawGate), ValidRawGates n cur →
        n + cur.length = b3 + (3 + S + K * A) * (E + 1) →
        ValidRawGates n (cur ++ (List.range k0).flatMap f3m) := by
      intro k0
      induction k0 with
      | zero => intro cur hc _; simpa using hc
      | succ k0 ih =>
        intro cur hc hcl
        rw [List.range_succ (n := k0), List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ← List.append_assoc]
        have hpre := ih cur hc hcl
        have hpreLen : n + (cur ++ (List.range k0).flatMap f3m).length =
            b3 + (3 + S + K * A + k0 * 3) * (E + 1) := by
          rw [List.length_append, flatMap_constLen_length _ _ (3 * (E + 1)) (fun _ _ => by
            dsimp only [f3m]
            rw [flatMap_constLen_length _ _ (E + 1) (fun _ _ => by simp [orChainGates_length]),
              List.length_range]), List.length_range]
          have : (3 + S + K * A + k0 * 3) * (E + 1) = (3 + S + K * A) * (E + 1) + k0 * (3 * (E + 1)) := by ring
          omega
        exact hOrPredRange _ 3 (3 + S + K * A + k0 * 3)
          (fun d ent => !ent.1.2.1 && decide (ent.2.1.2[k0]?.getD 0 = d)) hpre hpreLen
    exact hloop K gs3_w hV3_w hLen3_w
  have hLen3 : n + gs3.length = b4 := by
    dsimp only [gs3, f3m]
    rw [List.length_append, flatMap_constLen_length _ _ (3 * (E + 1)) (fun _ _ => by
      rw [flatMap_constLen_length _ _ (E + 1) (fun _ _ => by simp [orChainGates_length]),
        List.length_range]), List.length_range]
    dsimp only [b4, cOr]
    have : (3 + S + K * A + 3 * K) * (E + 1) = (3 + S + K * A) * (E + 1) + K * (3 * (E + 1)) := by ring
    omega
  exact clStepGates_valid_46 M entries n W b0 L gs3 hV3_m hLB hLen3

/-! ### 3E. Evaluation Correctness of `unrollTM` -/

inductive RunState (M : TM)
  | running (cfg : Config M)
  | halted (out : List Bool)

def stepRun (M : TM) : RunState M → RunState M
  | .halted out => .halted out
  | .running s =>
    match M.table s.q (fun i => s.cells i (s.head i)) false with
    | .halt => .halted s.revOutput.reverse
    | .step next wr mv out => .running {
        q := next
        head := fun i => match mv i with
          | .left => s.head i - 1
          | .stay => s.head i
          | .right => s.head i + 1
        cells := fun i j => if j = s.head i then wr i else s.cells i j
        revOutput := out.toList ++ s.revOutput }

lemma stepRun_iterate_halted (M : TM) (t : ℕ) (out : List Bool) :
    (stepRun M)^[t] (.halted out) = .halted out := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, stepRun, ih]

lemma sim_eq_some_to_stepRun (M : TM) :
    ∀ (t : ℕ) (s : Config M) (out : List Bool),
      sim M t (fun _ => false) s = some out →
      (stepRun M)^[t] (.running s) = .halted out
  | 0, _, _, h => by simp [sim] at h
  | t + 1, s, out, h => by
    simp only [sim] at h
    rw [Function.iterate_succ_apply]
    dsimp only [stepRun]
    cases htab : M.table s.q (fun i => s.cells i (s.head i)) false with
    | halt =>
      rw [htab] at h
      simp only [Option.some.injEq] at h
      subst h
      exact stepRun_iterate_halted M t s.revOutput.reverse
    | step next wr mv o =>
      rw [htab] at h
      exact sim_eq_some_to_stepRun M t _ out h

lemma stepRun_head_bound (M : TM) (w : List Bool) :
    ∀ (t : ℕ) (cfg : Config M),
      (stepRun M)^[t] (.running (initial M w)) = .running cfg →
      ∀ i, -(t : ℤ) ≤ cfg.head i ∧ cfg.head i ≤ t
  | 0, cfg, h => by
    simp only [Function.iterate_zero, id_eq, RunState.running.injEq] at h
    subst h
    intro i; simp [initial]
  | t + 1, cfg, h => by
    rw [Function.iterate_succ_apply'] at h
    cases hprev : (stepRun M)^[t] (.running (initial M w)) with
    | halted out => rw [hprev] at h; simp [stepRun] at h
    | running s =>
      rw [hprev] at h
      have ih := stepRun_head_bound M w t s hprev
      dsimp only [stepRun] at h
      cases htab : M.table s.q (fun i => s.cells i (s.head i)) false with
      | halt => rw [htab] at h; simp at h
      | step next wr mv o =>
        rw [htab] at h
        simp only [RunState.running.injEq] at h
        subst h
        intro i
        have hi := ih i
        have hmv : mv i = .left ∨ mv i = .stay ∨ mv i = .right := by cases mv i <;> simp
        rcases hmv with hm | hm | hm <;> simp only [hm] <;> omega

lemma clEntries_syms_lt (M : TM) :
    ∀ ent ∈ clEntries M, ∀ x ∈ ent.1.1.2, x < M.symbols + 3 := by
  intro ent hent x hx
  unfold clEntries at hent
  rw [List.mem_map] at hent
  obtain ⟨⟨q, syms⟩, _, rfl⟩ := hent
  dsimp only at hx
  cases htab : M.table q syms false <;>
    (rw [htab] at hx; simp only [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact (syms i).isLt)

def clEntryOf (M : TM) (p : Fin (M.states + 1) × (Fin (M.tapes + 1) → Fin (M.symbols + 3))) :
    CLEntry :=
  let symsL := (List.finRange (M.tapes + 1)).map (fun i => (p.2 i).val)
  match M.table p.1 p.2 false with
  | .halt => (((p.1.val, symsL), (true, 0)), (([], []), (false, false)))
  | .step next wr mv out =>
    (((p.1.val, symsL), (false, next.val)),
     (((List.finRange (M.tapes + 1)).map (fun i => (wr i).val),
       (List.finRange (M.tapes + 1)).map (fun i => moveCode (mv i))),
      (decide (out = some false), decide (out = some true))))

lemma clEntries_eq_map_clEntryOf (M : TM) :
    clEntries M =
      (Finset.univ : Finset (Fin (M.states + 1) × (Fin (M.tapes + 1) → Fin (M.symbols + 3)))).toList.map
        (clEntryOf M) := rfl

lemma finRange_map_getElem? {m : ℕ} {α : Type*} (f : Fin m → α) (i : Fin m) :
    ((List.finRange m).map f)[i.val]? = some (f i) := by
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simp)]
  simp [List.getElem_finRange]

lemma clEntryOf_key (M : TM) (p : Fin (M.states + 1) × (Fin (M.tapes + 1) → Fin (M.symbols + 3))) :
    (clEntryOf M p).1.1.1 = p.1.val ∧
    ∀ i : Fin (M.tapes + 1), (clEntryOf M p).1.1.2[i.val]?.getD 0 = (p.2 i).val := by
  unfold clEntryOf
  cases M.table p.1 p.2 false <;>
    refine ⟨rfl, fun i => by rw [finRange_map_getElem?]; rfl⟩

lemma clEntries_unique_match (M : TM) (q : Fin (M.states + 1))
    (syms : Fin (M.tapes + 1) → Fin (M.symbols + 3)) :
    ∃ e0 < (clEntries M).length,
      (clEntries M)[e0]?.getD (((0, []), (true, 0)), (([], []), (false, false))) =
        clEntryOf M (q, syms) ∧
      ∀ e < (clEntries M).length,
        let ent := (clEntries M)[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        (ent.1.1.1 = q.val ∧ ∀ i : Fin (M.tapes + 1), ent.1.1.2[i.val]?.getD 0 = (syms i).val) ↔
          e = e0 := by
  let U := (Finset.univ : Finset (Fin (M.states + 1) × (Fin (M.tapes + 1) → Fin (M.symbols + 3)))).toList
  have hmem : (q, syms) ∈ U := Finset.mem_toList.mpr (Finset.mem_univ _)
  obtain ⟨e0, he0U, hUget⟩ := List.getElem_of_mem hmem
  have hlen : (clEntries M).length = U.length := List.length_map ..
  have he0 : e0 < (clEntries M).length := by omega
  refine ⟨e0, he0, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem he0, Option.getD_some]
    change (U.map (clEntryOf M))[e0]'(by rw [List.length_map]; exact he0U) = clEntryOf M (q, syms)
    rw [List.getElem_map, hUget]
  · intro e he
    have heU : e < U.length := by omega
    have hent : (clEntries M)[e]?.getD (((0, []), (true, 0)), (([], []), (false, false))) =
        clEntryOf M U[e] := by
      rw [List.getElem?_eq_getElem he, Option.getD_some]
      change (U.map (clEntryOf M))[e]'(by rw [List.length_map]; exact heU) = clEntryOf M U[e]
      rw [List.getElem_map]
    dsimp only
    rw [hent]
    constructor
    · intro ⟨hqEq, hsymsEq⟩
      have hkey := clEntryOf_key M U[e]
      have hpairEq : U[e] = (q, syms) := by
        apply Prod.ext
        · exact Fin.ext (hkey.1.symm.trans hqEq)
        · funext i
          exact Fin.ext ((hkey.2 i).symm.trans (hsymsEq i))
      have hnodup : U.Nodup := Finset.nodup_toList _
      exact (List.Nodup.getElem_inj_iff hnodup).mp (hpairEq.trans hUget.symm)
    · intro hEq
      subst hEq
      rw [hUget]
      exact clEntryOf_key M (q, syms)

lemma evalRawWires_valid_at {gs : List RawGate} {inp : List Bool}
    (hv : ValidRawGates inp.length gs) {idx : ℕ} (hi : idx < gs.length) :
    (evalRawWires gs inp)[inp.length + idx]?.getD false =
      (rawToGate gs[idx]).eval (evalRawWires gs inp) := by
  rw [evalRawWires_at gs inp idx hi]
  have hwf := hv.1 gs[idx] (List.getElem_mem hi)
  have href := hv.2 idx hi
  have hpref : ∀ a < inp.length + idx,
      (evalRawWires (gs.take idx) inp)[a]?.getD false = (evalRawWires gs inp)[a]?.getD false := by
    intro a ha
    have hsp : gs = gs.take idx ++ gs.drop idx := (List.take_append_drop idx gs).symm
    conv_rhs => rw [hsp]
    rw [evalRawWires_prefix _ _ _ _ (by rw [List.length_take_of_le (by omega)]; exact ha)]
  rcases hwf with h | h | ⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h⟩
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h, eval_gNot, eval_gNot, hpref a (href a (by rw [h]; simp [gNot]))]
  · rw [h, eval_gAnd, eval_gAnd,
      hpref a (href a (by rw [h]; simp [gAnd])),
      hpref b (href b (by rw [h]; simp [gAnd]))]
  · rw [h, eval_gOr, eval_gOr,
      hpref a (href a (by rw [h]; simp [gOr])),
      hpref b (href b (by rw [h]; simp [gOr]))]

lemma evalRawWires_valid_at_getElem? {gs : List RawGate} {inp : List Bool}
    (hv : ValidRawGates inp.length gs) {idx : ℕ} {rg : RawGate} (hget : gs[idx]? = some rg) :
    (evalRawWires gs inp)[inp.length + idx]?.getD false =
      (rawToGate rg).eval (evalRawWires gs inp) := by
  have hi : idx < gs.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hget
    cases hget
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hget
  rw [← hget]
  exact evalRawWires_valid_at hv hi

lemma list_any_congr_mem {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

lemma list_all_congr_mem {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

lemma evalRawWires_orChain_in {pre post : List RawGate} {ws : List ℕ} {inp : List Bool}
    (hws : ∀ w ∈ ws, w < inp.length + pre.length) :
    let gs' := pre ++ orChainGates (inp.length + pre.length) ws ++ post
    (evalRawWires gs' inp)[inp.length + pre.length + ws.length]?.getD false =
      ws.any (fun w => (evalRawWires gs' inp)[w]?.getD false) := by
  intro gs'
  have h1 := evalRawWires_prefix (pre ++ orChainGates (inp.length + pre.length) ws) post inp
    (inp.length + pre.length + ws.length) (by simp [orChainGates_length]; omega)
  rw [h1, orChainGates_eval pre ws inp hws]
  apply list_any_congr_mem
  intro w hw
  have hwlt := hws w hw
  have h2 := evalRawWires_prefix pre (orChainGates (inp.length + pre.length) ws ++ post) inp w hwlt
  rw [← List.append_assoc] at h2
  exact h2.symm

lemma evalRawWires_andChain_in {pre post : List RawGate} {ws : List ℕ} {inp : List Bool}
    (hws : ∀ w ∈ ws, w < inp.length + pre.length) :
    let gs' := pre ++ andChainGates (inp.length + pre.length) ws ++ post
    (evalRawWires gs' inp)[inp.length + pre.length + ws.length]?.getD false =
      ws.all (fun w => (evalRawWires gs' inp)[w]?.getD false) := by
  intro gs'
  have h1 := evalRawWires_prefix (pre ++ andChainGates (inp.length + pre.length) ws) post inp
    (inp.length + pre.length + ws.length) (by simp [andChainGates_length]; omega)
  rw [h1, andChainGates_eval pre ws inp hws]
  apply list_all_congr_mem
  intro w hw
  have hwlt := hws w hw
  have h2 := evalRawWires_prefix pre (andChainGates (inp.length + pre.length) ws ++ post) inp w hwlt
  rw [← List.append_assoc] at h2
  exact h2.symm

def RepLayer (M : TM) (T : ℕ) (gs : List RawGate) (inp : List Bool) (L : Layer)
    (st : RunState M) : Prop :=
  let env := evalRawWires gs inp
  let W := 2 * T + 1
  let A := M.symbols + 3
  match st with
  | .halted out =>
    env[L.1.1.1]?.getD false = true ∧
    env[L.1.1.2.1]?.getD false = !out.isEmpty ∧
    env[L.1.1.2.2]?.getD false = out.head?.getD false
  | .running cfg =>
    env[L.1.1.1]?.getD false = false ∧
    env[L.1.1.2.1]?.getD false = !cfg.revOutput.isEmpty ∧
    env[L.1.1.2.2]?.getD false = cfg.revOutput.reverse.head?.getD false ∧
    (∀ q : Fin (M.states + 1),
      env[L.1.2[q.val]?.getD 0]?.getD false = decide (cfg.q = q)) ∧
    (∀ (i : Fin (M.tapes + 1)) (p : ℕ), p < W →
      env[L.2.1[i.val * W + p]?.getD 0]?.getD false = decide ((p : ℤ) = cfg.head i + T)) ∧
    (∀ (i : Fin (M.tapes + 1)) (p : ℕ) (a : Fin (M.symbols + 3)), p < W →
      env[L.2.2[(i.val * W + p) * A + a.val]?.getD 0]?.getD false =
        decide (cfg.cells i ((p : ℤ) - T) = a))

lemma clInitLayer_spec (M : TM) (n : ℕ) (pref : List Bool) (T : ℕ)
    (gs0 : List RawGate) (h0 : ValidRawGates n gs0) (x : Cube n) :
    RepLayer M T (gs0 ++ clInitGates n) (List.ofFn x)
      (clInitLayer M n pref T (n + gs0.length))
      (.running (initial M (pref ++ List.ofFn x))) := by
  let inp := List.ofFn x
  have hinpLen : inp.length = n := List.length_ofFn
  let gs1 := gs0 ++ clInitGates n
  have hV1 : ValidRawGates inp.length gs1 := by rw [hinpLen]; exact clInitGates_valid n gs0 h0
  let b0 := n + gs0.length
  let env := evalRawWires gs1 inp
  have hF : env[b0]?.getD false = false := by
    have hg : gs1[gs0.length]? = some gF := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have h := evalRawWires_valid_at_getElem? hV1 hg
    rw [hinpLen] at h; exact h
  have hT : env[b0 + 1]?.getD false = true := by
    have hg : gs1[gs0.length + 1]? = some gT := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
    have h := evalRawWires_valid_at_getElem? hV1 hg
    rw [hinpLen, ← Nat.add_assoc] at h; exact h
  have hInp : ∀ (idx : ℕ) (hidx : idx < n), env[idx]?.getD false = inp[idx]'(by omega) := fun idx hidx =>
    evalRawWires_input gs1 inp idx (by omega)
  have hNotInp : ∀ (idx : ℕ) (hidx : idx < n), env[b0 + 2 + idx]?.getD false = !(inp[idx]'(by omega)) := by
    intro idx hidx
    have hg : gs1[gs0.length + (idx + 2)]? = some (gNot idx) := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simp [clInitGates, List.getElem?_map, List.getElem?_range hidx]
    have h := evalRawWires_valid_at_getElem? hV1 hg
    rw [show inp.length + (gs0.length + (idx + 2)) = b0 + 2 + idx by omega] at h
    rw [h, eval_gNot, hInp idx hidx]
  unfold RepLayer clInitLayer
  dsimp only [initial]
  refine ⟨hF, hF, hF, ?_, ?_, ?_⟩
  · intro q
    rw [List.getElem?_map, List.getElem?_range q.isLt, Option.map_some, Option.getD_some]
    by_cases hq : q.val = 0
    · rw [if_pos (by simp [hq]), hT]
      have : (0 : Fin (M.states + 1)) = q := Fin.ext hq.symm
      simp [this]
    · rw [if_neg (by simp [hq]), hF]
      have : (0 : Fin (M.states + 1)) ≠ q := fun h => hq (congrArg Fin.val h).symm
      simp [this]
  · intro i p hp
    have hget := flatMap_range_getElem? (M.tapes + 1) (2 * T + 1)
      (fun _ => (List.range (2 * T + 1)).map (fun p => if decide (p = T) then b0 + 1 else b0))
      (fun _ _ => by simp) i.isLt hp
    rw [hget, List.getElem?_map, List.getElem?_range hp, Option.map_some, Option.getD_some]
    by_cases hpT : p = T
    · subst hpT; simp only [decide_true, ↓reduceIte, Int.zero_add]; exact hT
    · rw [if_neg (by simp [hpT])]
      change env[b0]?.getD false = decide ((p : ℤ) = 0 + (T : ℤ))
      rw [hF]
      simp [hpT]
  · intro i p a hp
    let W := 2 * T + 1
    let A := M.symbols + 3
    have hget1 := flatMap_range_getElem? (M.tapes + 1) (W * A)
      (fun i0 => (List.range W).flatMap (fun p0 => (List.range A).map (fun a0 =>
        if decide (i0 = 0) && decide (T ≤ p0) then
          let pos := p0 - T
          if decide (pos + 1 ≤ pref.length) then
            let sym := if pref[pos]?.getD false then 2 else 1
            if decide (a0 = sym) then b0 + 1 else b0
          else if decide (pos + 1 ≤ pref.length + n) then
            let idx := pos - pref.length
            if decide (a0 = 1) then b0 + 2 + idx
            else if decide (a0 = 2) then idx
            else b0
          else
            if decide (a0 = 0) then b0 + 1 else b0
        else
          if decide (a0 = 0) then b0 + 1 else b0)))
      (fun _ _ => by
        rw [flatMap_constLen_length _ _ A (fun _ _ => by simp), List.length_range])
      i.isLt (show p * A + a.val < W * A by
        calc p * A + a.val < p * A + A := by omega
          _ = (p + 1) * A := by rw [Nat.succ_mul]
          _ ≤ W * A := Nat.mul_le_mul_right A (by omega))
    have hget2 := flatMap_range_getElem? W A
      (fun p0 => (List.range A).map (fun a0 =>
        if decide (i.val = 0) && decide (T ≤ p0) then
          let pos := p0 - T
          if decide (pos + 1 ≤ pref.length) then
            let sym := if pref[pos]?.getD false then 2 else 1
            if decide (a0 = sym) then b0 + 1 else b0
          else if decide (pos + 1 ≤ pref.length + n) then
            let idx := pos - pref.length
            if decide (a0 = 1) then b0 + 2 + idx
            else if decide (a0 = 2) then idx
            else b0
          else
            if decide (a0 = 0) then b0 + 1 else b0
        else
          if decide (a0 = 0) then b0 + 1 else b0))
      (fun _ _ => by simp) hp a.isLt
    have hidxEq : (i.val * W + p) * A + a.val = i.val * (W * A) + (p * A + a.val) := by ring
    rw [hidxEq, hget1, hget2, List.getElem?_map, List.getElem?_range a.isLt, Option.map_some,
      Option.getD_some]
    by_cases hi0 : i.val = 0 ∧ T ≤ p
    · have hiFin : i = 0 := Fin.ext hi0.1
      have hpGe : (p : ℤ) - T ≥ 0 := by omega
      have htoNat : ((p : ℤ) - T).toNat = p - T := by omega
      rw [if_pos (by simp [hi0.1, hi0.2])]
      simp only [hiFin, hpGe, and_self, ↓reduceIte, htoNat]
      let pos := p - T
      by_cases hpos1 : pos < pref.length
      · rw [if_pos (by simp; omega)]
        rw [List.getElem?_append_left hpos1, List.getElem?_eq_getElem hpos1, Option.getD_some]
        cases hpref : pref[pos]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases ha1 : a.val = 1
          · rw [if_pos (by simp [ha1]), hT]
            have : (1 : Fin (M.symbols + 3)) = a := Fin.ext (by simp [ha1])
            simp [this]
          · rw [if_neg (by simp [ha1]), hF]
            have : (1 : Fin (M.symbols + 3)) ≠ a := fun h => ha1 (by
              have := congrArg Fin.val h; simp at this; omega)
            simp [this]
        · simp only [↓reduceIte]
          by_cases ha2 : a.val = 2
          · rw [if_pos (by simp [ha2]), hT]
            have : (2 : Fin (M.symbols + 3)) = a := Fin.ext (by simp [Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega), ha2])
            simp [this]
          · rw [if_neg (by simp [ha2]), hF]
            have : (2 : Fin (M.symbols + 3)) ≠ a := fun h => ha2 (by
              have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega)] at this; omega)
            simp [this]
      · rw [if_neg (by simp; omega)]
        by_cases hpos2 : pos < pref.length + n
        · rw [if_pos (by simp; omega)]
          have hidxLt : pos - pref.length < n := by omega
          have hgetP : (pref ++ List.ofFn x)[pos]? = some (inp[pos - pref.length]'(by omega)) := by
            rw [List.getElem?_append_right (by omega)]
            exact List.getElem?_eq_getElem (by rw [hinpLen]; exact hidxLt)
          rw [hgetP]
          by_cases ha1 : a.val = 1
          · rw [if_pos (by simp [ha1]), hNotInp (pos - pref.length) hidxLt]
            cases hbit : inp[pos - pref.length]'(by omega)
            · have : (1 : Fin (M.symbols + 3)) = a := Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < M.symbols + 3 by omega), ha1])
              simp [this]
            · have : (2 : Fin (M.symbols + 3)) ≠ a := fun h => by
                have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega)] at this; omega
              simp [this]
          · rw [if_neg (by simp [ha1])]
            by_cases ha2 : a.val = 2
            · rw [if_pos (by simp [ha2]), hInp (pos - pref.length) hidxLt]
              cases hbit : inp[pos - pref.length]'(by omega)
              · have : (1 : Fin (M.symbols + 3)) ≠ a := fun h => by
                  have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (show 1 < M.symbols + 3 by omega)] at this; omega
                simp [this]
              · have : (2 : Fin (M.symbols + 3)) = a := Fin.ext (by simp [Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega), ha2])
                simp [this]
            · rw [if_neg (by simp [ha2]), hF]
              cases hbit : inp[pos - pref.length]'(by omega)
              · have : (1 : Fin (M.symbols + 3)) ≠ a := fun h => ha1 (by
                  have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (show 1 < M.symbols + 3 by omega)] at this; omega)
                simp [this]
              · have : (2 : Fin (M.symbols + 3)) ≠ a := fun h => ha2 (by
                  have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega)] at this; omega)
                simp [this]
        · rw [if_neg (by simp; omega)]
          have hgetNone : (pref ++ List.ofFn x)[pos]? = none :=
            List.getElem?_eq_none (by simp [List.length_ofFn]; omega)
          rw [hgetNone]
          by_cases ha0 : a.val = 0
          · rw [if_pos (by simp [ha0]), hT]
            have : (0 : Fin (M.symbols + 3)) = a := Fin.ext ha0.symm
            simp [this]
          · rw [if_neg (by simp [ha0]), hF]
            have : (0 : Fin (M.symbols + 3)) ≠ a := fun h => ha0 (congrArg Fin.val h).symm
            simp [this]
    · have hnot : ¬(i = 0 ∧ (p : ℤ) - T ≥ 0) := by
        intro ⟨h1, h2⟩; exact hi0 ⟨congrArg Fin.val h1, by omega⟩
      have hcond : (decide (i.val = 0) && decide (T ≤ p)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; tauto
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, if_neg hnot]
      by_cases ha0 : a.val = 0
      · rw [if_pos (by simp [ha0]), hT]
        have : (0 : Fin (M.symbols + 3)) = a := Fin.ext ha0.symm
        simp [this]
      · rw [if_neg (by simp [ha0]), hF]
        have : (0 : Fin (M.symbols + 3)) ≠ a := fun h => ha0 (congrArg Fin.val h).symm
        simp [this]

lemma list_any_range_eq_unique {E e0 : ℕ} (he0 : e0 < E) (P : ℕ → Bool) :
    (List.range E).any (fun e => P e && decide (e = e0)) = P e0 := by
  by_cases hP : P e0 = true
  · rw [hP, List.any_eq_true]
    exact ⟨e0, List.mem_range.mpr he0, by simp [hP]⟩
  · have hPf : P e0 = false := Bool.eq_false_iff.mpr hP
    rw [hPf]
    apply Bool.eq_false_iff.mpr
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨e, _, he⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    rw [he.2, hPf] at he
    exact Bool.false_ne_true he.1

lemma clStepState_spec (M : TM) (T : ℕ) (gs : List RawGate) (inp : List Bool) (L : Layer)
    (st : RunState M)
    (hgs : ValidRawGates inp.length gs)
    (hLB : LayerBounds M (2 * T + 1) (inp.length + gs.length) L)
    (hRep : RepLayer M T gs inp L st)
    (hHead : ∀ cfg, st = .running cfg → ∀ i, 1 ≤ cfg.head i + T ∧ cfg.head i + T < (2 * T : ℤ)) :
    let entries := clEntries M
    let b0 := inp.length + gs.length
    RepLayer M T (gs ++ clStepGates M entries (2 * T + 1) b0 L) inp
      (clNextLayer M entries.length (2 * T + 1) b0) (stepRun M st) := by
  let entries := clEntries M
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let E := entries.length
  let W := 2 * T + 1
  let b0 := inp.length + gs.length
  let b1 := b0 + 3
  let b2 := b1 + K * A * (2 * W + 1)
  let b3 := b2 + E * (K + 3)
  let cOr := 3 + S + K * A + 3 * K
  let b4 := b3 + cOr * (E + 1)
  let b5 := b4 + (7 + 2 * S)
  let b6 := b5 + K * W * 7
  let readWire := fun i a => b1 + (i * A + a) * (2 * W + 1) + 2 * W
  let fireWire := fun e => b2 + e * (K + 3) + (K + 2)
  let wNowHalt := b3 + E
  let wEmit0 := b3 + (E + 1) + E
  let wEmit1 := b3 + 2 * (E + 1) + E
  let wQNext := fun q' => b3 + (3 + q') * (E + 1) + E
  let wWrite := fun i a => b3 + (3 + S + i * A + a) * (E + 1) + E
  let wMove := fun i d => b3 + (3 + S + K * A + i * 3 + d) * (E + 1) + E
  -- Name the 7 batches of clStepGates
  let sg0 : List RawGate := [gF, gT, gNot L.1.1.1]
  let sg1 : List RawGate := (List.range (K * A)).flatMap (clReadBlock W L A b1)
  let sg2 : List RawGate := (List.range E).flatMap (fun e =>
    let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
    let inWires := (b0 + 2) :: (L.1.2[ent.1.1.1]?.getD 0) ::
      (List.range K).map (fun i => readWire i (ent.1.1.2[i]?.getD 0))
    andChainGates (b2 + e * (K + 3)) inWires)
  let orOfPred := fun (slot : ℕ) (pred : CLEntry → Bool) =>
    orChainGates (b3 + slot * (E + 1))
      ((List.range E).map (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        if pred ent then fireWire e else b0))
  let sg3_0 := orOfPred 0 (fun ent => ent.1.2.1)
  let sg3_1 := orOfPred 1 (fun ent => !ent.1.2.1 && ent.2.2.1)
  let sg3_2 := orOfPred 2 (fun ent => !ent.1.2.1 && ent.2.2.2)
  let sg3_q := (List.range S).flatMap (fun q' =>
    orOfPred (3 + q') (fun ent => !ent.1.2.1 && decide (ent.1.2.2 = q')))
  let sg3_w := (List.range K).flatMap (fun i =>
    (List.range A).flatMap (fun a =>
      orOfPred (3 + S + i * A + a) (fun ent => !ent.1.2.1 && decide (ent.2.1.1[i]?.getD 0 = a))))
  let sg3_m := (List.range K).flatMap (fun i =>
    (List.range 3).flatMap (fun d =>
      orOfPred (3 + S + K * A + i * 3 + d) (fun ent => !ent.1.2.1 && decide (ent.2.1.2[i]?.getD 0 = d))))
  let sg3 := sg3_0 ++ sg3_1 ++ sg3_2 ++ sg3_q ++ sg3_w ++ sg3_m
  let sg4_head : List RawGate :=
    [gOr L.1.1.1 wNowHalt,
     gOr wEmit0 wEmit1,
     gOr L.1.1.2.1 (b4 + 1),
     gAnd L.1.1.2.1 L.1.1.2.2,
     gNot L.1.1.2.1,
     gAnd (b4 + 4) wEmit1,
     gOr (b4 + 3) (b4 + 5)]
  let sg4_q : List RawGate := (List.range S).flatMap (fun q' =>
    [gAnd L.1.1.1 (L.1.2[q']?.getD 0), gOr (b4 + 7 + 2 * q') (wQNext q')])
  let sg4 := sg4_head ++ sg4_q
  let sg5 : List RawGate := (List.range K).flatMap (fun i =>
    (List.range W).flatMap (fun p =>
      let bh := b5 + (i * W + p) * 7
      let hcur := L.2.1[i * W + p]?.getD 0
      let gLeft := if decide (p + 1 + 1 ≤ W) then gAnd (L.2.1[i * W + (p + 1)]?.getD 0) (wMove i 0) else gF
      let gRight := if decide (1 ≤ p) then gAnd (L.2.1[i * W + (p - 1)]?.getD 0) (wMove i 2) else gF
      [gAnd L.1.1.1 hcur,
       gAnd hcur (wMove i 1),
       gLeft,
       gRight,
       gOr bh (bh + 1),
       gOr (bh + 2) (bh + 3),
       gOr (bh + 4) (bh + 5)]))
  let sg6 : List RawGate := (List.range K).flatMap (fun i =>
    (List.range W).flatMap (fun p =>
      let bc := b6 + (i * W + p) * (3 + 3 * A)
      let hcur := L.2.1[i * W + p]?.getD 0
      let pre := [gNot hcur, gOr L.1.1.1 bc, gAnd hcur (b0 + 2)]
      let cells := (List.range A).flatMap (fun a =>
        let ba := bc + 3 + 3 * a
        [gAnd (bc + 2) (wWrite i a),
         gAnd (bc + 1) (L.2.2[(i * W + p) * A + a]?.getD 0),
         gOr ba (ba + 1)])
      pre ++ cells))
  let gs' := gs ++ clStepGates M entries W b0 L
  have hgs'Eq : gs' = gs ++ (sg0 ++ sg1 ++ sg2 ++ sg3 ++ sg4 ++ sg5 ++ sg6) := rfl
  have hV' : ValidRawGates inp.length gs' :=
    clStepGates_valid M entries inp.length W gs L hgs hLB (clEntries_syms_lt M)
  let env := evalRawWires gs inp
  let env' := evalRawWires gs' inp
  have hEnvOld : ∀ w < b0, env'[w]?.getD false = env[w]?.getD false := fun w hw =>
    evalRawWires_prefix gs (clStepGates M entries W b0 L) inp w hw
  have hLen0 : sg0.length = 3 := rfl
  have hLen1 : sg1.length = K * A * (2 * W + 1) := by
    dsimp only [sg1]
    rw [flatMap_constLen_length _ _ (2 * W + 1) (fun _ _ => clReadBlock_length ..), List.length_range]
  have hLen2 : sg2.length = E * (K + 3) := by
    dsimp only [sg2]
    rw [flatMap_constLen_length _ _ (K + 3) (fun _ _ => by simp [andChainGates_length]), List.length_range]
  have hLen3_0 : sg3_0.length = E + 1 := by simp [sg3_0, orOfPred, orChainGates_length]
  have hLen3_1 : sg3_1.length = E + 1 := by simp [sg3_1, orOfPred, orChainGates_length]
  have hLen3_2 : sg3_2.length = E + 1 := by simp [sg3_2, orOfPred, orChainGates_length]
  have hLen3_q : sg3_q.length = S * (E + 1) := by
    dsimp only [sg3_q, orOfPred]
    rw [flatMap_constLen_length _ _ (E + 1) (fun _ _ => by simp [orChainGates_length]), List.length_range]
  have hLen3_w : sg3_w.length = K * A * (E + 1) := by
    dsimp only [sg3_w, orOfPred]
    rw [flatMap_constLen_length _ _ (A * (E + 1)) (fun _ _ => by
      rw [flatMap_constLen_length _ _ (E + 1) (fun _ _ => by simp [orChainGates_length]),
        List.length_range]), List.length_range, Nat.mul_assoc]
  have hLen3_m : sg3_m.length = 3 * K * (E + 1) := by
    dsimp only [sg3_m, orOfPred]
    rw [flatMap_constLen_length _ _ (3 * (E + 1)) (fun _ _ => by
      rw [flatMap_constLen_length _ _ (E + 1) (fun _ _ => by simp [orChainGates_length]),
        List.length_range]), List.length_range]
    ring
  have hLen3 : sg3.length = cOr * (E + 1) := by
    dsimp only [sg3, cOr]
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_append, hLen3_0, hLen3_1, hLen3_2, hLen3_q, hLen3_w, hLen3_m]
    ring
  have hLen4h : sg4_head.length = 7 := rfl
  have hLen4q : sg4_q.length = 2 * S := by
    dsimp only [sg4_q]
    rw [flatMap_constLen_length _ _ 2 (fun _ _ => rfl), List.length_range, Nat.mul_comm]
  have hLen4 : sg4.length = 7 + 2 * S := by simp [sg4, hLen4h, hLen4q]
  have hLen5 : sg5.length = K * W * 7 := by
    dsimp only [sg5]
    rw [flatMap_constLen_length _ _ (W * 7) (fun _ _ => by
      rw [flatMap_constLen_length _ _ 7 (fun _ _ => rfl), List.length_range]),
      List.length_range, Nat.mul_assoc]
  -- Helper: lookup gate at offset `off` inside a segment `pre ++ seg ++ post` of `gs'`
  have hEvalAt : ∀ (pre seg post : List RawGate) (k : ℕ) (rg : RawGate),
      gs' = pre ++ seg ++ post → seg[k]? = some rg →
      env'[inp.length + pre.length + k]?.getD false = (rawToGate rg).eval env' := by
    intro pre seg post k rg hsp hget
    have hk : k < seg.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have hgsGet : gs'[pre.length + k]? = some rg := by
      rw [hsp, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]
      exact hget
    have h := evalRawWires_valid_at_getElem? hV' hgsGet
    rwa [← Nat.add_assoc] at h
  -- Batch 0
  have hWF : env'[b0]?.getD false = false := by
    have h := hEvalAt gs sg0 (sg1 ++ sg2 ++ sg3 ++ sg4 ++ sg5 ++ sg6) 0 gF
      (by simp [hgs'Eq, List.append_assoc]) rfl
    simpa [b0, eval_gF] using h
  have hWNotH : env'[b0 + 2]?.getD false = !(env[L.1.1.1]?.getD false) := by
    have h := hEvalAt gs sg0 (sg1 ++ sg2 ++ sg3 ++ sg4 ++ sg5 ++ sg6) 2 (gNot L.1.1.1)
      (by simp [hgs'Eq, List.append_assoc]) rfl
    rw [eval_gNot, hEnvOld L.1.1.1 hLB.1] at h
    exact h
  -- Batch 1: readWire i a
  have hRead : ∀ (i : Fin K) (a : Fin A),
      env'[readWire i.val a.val]?.getD false =
        (List.range W).any (fun p =>
          env[L.2.1[i.val * W + p]?.getD 0]?.getD false &&
          env[L.2.2[(i.val * W + p) * A + a.val]?.getD 0]?.getD false) := by
    intro i a
    let ia := i.val * A + a.val
    have hia : ia < K * A := by
      calc i.val * A + a.val < i.val * A + A := by omega
        _ = (i.val + 1) * A := by rw [Nat.succ_mul]
        _ ≤ K * A := Nat.mul_le_mul_right A (by omega)
    have hdiv : ia / A = i.val := by
      dsimp only [ia]
      rw [Nat.mul_comm i.val A, Nat.mul_add_div (show 0 < A by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
    have hmod : ia % A = a.val := by
      dsimp only [ia]
      rw [Nat.mul_comm i.val A, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
    obtain ⟨pre1, post1, hsp1, hlenPre1⟩ :=
      flatMap_range_split (K * A) (2 * W + 1) (clReadBlock W L A b1)
        (fun _ _ => clReadBlock_length ..) hia
    let ands := (List.range W).map (fun p =>
      gAnd (L.2.1[i.val * W + p]?.getD 0) (L.2.2[(i.val * W + p) * A + a.val]?.getD 0))
    have hBlkEq : clReadBlock W L A b1 ia =
        ands ++ orChainGates (b1 + ia * (2 * W + 1) + W)
          ((List.range W).map (fun p => b1 + ia * (2 * W + 1) + p)) := by
      unfold clReadBlock
      simp only [hdiv, hmod, ands]
    let preOr := gs ++ sg0 ++ pre1 ++ ands
    let postOr := post1 ++ sg2 ++ sg3 ++ sg4 ++ sg5 ++ sg6
    have hlenOr : inp.length + preOr.length = b1 + ia * (2 * W + 1) + W := by
      simp only [preOr, List.length_append, hLen0, hlenPre1, ands, List.length_map,
        List.length_range, b1, b0]; omega
    have hspOr : gs' = preOr ++ orChainGates (inp.length + preOr.length)
        ((List.range W).map (fun p => b1 + ia * (2 * W + 1) + p)) ++ postOr := by
      rw [hlenOr, hgs'Eq]
      change gs ++ (sg0 ++ (List.range (K * A)).flatMap (clReadBlock W L A b1) ++ sg2 ++ sg3 ++ sg4 ++ sg5 ++ sg6) = _
      rw [hsp1, hBlkEq]
      simp only [preOr, postOr, List.append_assoc]
    have hor := evalRawWires_orChain_in (pre := preOr) (post := postOr)
      (ws := (List.range W).map (fun p => b1 + ia * (2 * W + 1) + p)) (inp := inp) (by
        intro w hw; simp only [List.mem_map, List.mem_range] at hw
        obtain ⟨p, hp, rfl⟩ := hw; omega)
    dsimp only at hor
    rw [← hspOr, hlenOr, List.length_map, List.length_range] at hor
    have hrwEq : b1 + ia * (2 * W + 1) + W + W = readWire i.val a.val := by
      dsimp only [readWire, ia]; omega
    rw [hrwEq, List.any_map] at hor
    change (evalRawWires gs' inp)[readWire i.val a.val]?.getD false = _
    rw [hor]
    apply list_any_congr_mem
    intro p hp
    rw [List.mem_range] at hp
    have hgetAnd : ands[p]? = some (gAnd (L.2.1[i.val * W + p]?.getD 0)
        (L.2.2[(i.val * W + p) * A + a.val]?.getD 0)) := by
      simp [ands, List.getElem?_map, List.getElem?_range hp]
    have hEv := hEvalAt (gs ++ sg0 ++ pre1) ands
      (orChainGates (b1 + ia * (2 * W + 1) + W)
        ((List.range W).map (fun p => b1 + ia * (2 * W + 1) + p)) ++ postOr)
      p _ (by
        rw [hgs'Eq]
        change gs ++ (sg0 ++ (List.range (K * A)).flatMap (clReadBlock W L A b1) ++ sg2 ++ sg3 ++ sg4 ++ sg5 ++ sg6) = _
        rw [hsp1, hBlkEq]
        simp only [postOr, List.append_assoc]) hgetAnd
    have hpreLen : inp.length + (gs ++ sg0 ++ pre1).length + p = b1 + ia * (2 * W + 1) + p := by
      simp only [List.length_append, hLen0, hlenPre1, b1, b0]; omega
    rw [hpreLen, eval_gAnd] at hEv
    have hHlt : L.2.1[i.val * W + p]?.getD 0 < b0 := by
      cases hg : L.2.1[i.val * W + p]? with
      | none => simp only [Option.getD_none]; have := hLB.1; omega
      | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.2.2.1 w (List.mem_of_getElem? hg)
    have hClt : L.2.2[(i.val * W + p) * A + a.val]?.getD 0 < b0 := by
      cases hg : L.2.2[(i.val * W + p) * A + a.val]? with
      | none => simp only [Option.getD_none]; have := hLB.1; omega
      | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.2.2.2.2 w (List.mem_of_getElem? hg)
    simp only [Function.comp_apply]
    rw [hEv, hEnvOld _ hHlt, hEnvOld _ hClt]
  -- Batch 2: fireWire e
  have hFire : ∀ e < E,
      let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
      env'[fireWire e]?.getD false =
        (!(env[L.1.1.1]?.getD false) &&
         env[L.1.2[ent.1.1.1]?.getD 0]?.getD false &&
         (List.range K).all (fun i => env'[readWire i (ent.1.1.2[i]?.getD 0)]?.getD false)) := by
    intro e he ent
    obtain ⟨pre2, post2, hsp2, hlenPre2⟩ :=
      flatMap_range_split E (K + 3) (fun e' =>
        let ent' := entries[e']?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        let inWires := (b0 + 2) :: (L.1.2[ent'.1.1.1]?.getD 0) ::
          (List.range K).map (fun i => readWire i (ent'.1.1.2[i]?.getD 0))
        andChainGates (b2 + e' * (K + 3)) inWires)
        (fun _ _ => by simp [andChainGates_length]) he
    let preAnd := gs ++ sg0 ++ sg1 ++ pre2
    let postAnd := post2 ++ sg3 ++ sg4 ++ sg5 ++ sg6
    let inWires := (b0 + 2) :: (L.1.2[ent.1.1.1]?.getD 0) ::
      (List.range K).map (fun i => readWire i (ent.1.1.2[i]?.getD 0))
    have hlenAnd : inp.length + preAnd.length = b2 + e * (K + 3) := by
      simp only [preAnd, List.length_append, hLen0, hLen1, hlenPre2, b2, b1, b0]; omega
    have hspAnd : gs' = preAnd ++ andChainGates (inp.length + preAnd.length) inWires ++ postAnd := by
      rw [hlenAnd, hgs'Eq]
      change gs ++ (sg0 ++ sg1 ++ (List.range E).flatMap _ ++ sg3 ++ sg4 ++ sg5 ++ sg6) = _
      rw [hsp2]
      simp only [preAnd, postAnd, inWires, ent, List.append_assoc]
    have hQlt : L.1.2[ent.1.1.1]?.getD 0 < b0 := by
      cases hg : L.1.2[ent.1.1.1]? with
      | none => simp only [Option.getD_none]; have := hLB.1; omega
      | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.1 w (List.mem_of_getElem? hg)
    have hwsLt : ∀ w ∈ inWires, w < inp.length + preAnd.length := by
      intro w hw
      rw [hlenAnd]
      simp only [inWires, List.mem_cons, List.mem_map, List.mem_range] at hw
      rcases hw with rfl | rfl | ⟨i, hiK, rfl⟩
      · dsimp only [b2, b1, b0]; omega
      · dsimp only [b2, b1, b0]; omega
      · have hsymA : ent.1.1.2[i]?.getD 0 < A := by
          dsimp only [ent]
          rw [List.getElem?_eq_getElem he, Option.getD_some]
          cases hgi : entries[e].1.1.2[i]? with
          | none => simp only [Option.getD_none]; dsimp only [A]; omega
          | some sym =>
            rw [Option.getD_some]
            exact clEntries_syms_lt M entries[e] (List.getElem_mem he) sym (List.mem_of_getElem? hgi)
        have hia : i * A + ent.1.1.2[i]?.getD 0 + 1 ≤ K * A := by
          calc i * A + _ + 1 ≤ i * A + A := by omega
            _ = (i + 1) * A := by rw [Nat.succ_mul]
            _ ≤ K * A := Nat.mul_le_mul_right A (by omega)
        have hmul : (i * A + ent.1.1.2[i]?.getD 0) * (2 * W + 1) + (2 * W + 1) ≤
            K * A * (2 * W + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hia
        dsimp only [readWire, b2, b1, b0]; omega
    have hand := evalRawWires_andChain_in (pre := preAnd) (post := postAnd) (ws := inWires)
      (inp := inp) hwsLt
    dsimp only at hand
    rw [← hspAnd, hlenAnd] at hand
    have hlenIn : inWires.length = K + 2 := by simp [inWires]
    rw [hlenIn] at hand
    change env'[fireWire e]?.getD false = _
    rw [show fireWire e = b2 + e * (K + 3) + (K + 2) from rfl]
    change (evalRawWires gs' inp)[b2 + e * (K + 3) + (K + 2)]?.getD false = _
    rw [hand]
    simp only [inWires, List.all_cons, List.all_map, Function.comp_def, Bool.and_assoc]
    change (env'[b0 + 2]?.getD false && (env'[L.1.2[ent.1.1.1]?.getD 0]?.getD false && _)) = _
    rw [hWNotH, hEnvOld _ hQlt]
  -- Batch 3 helper: any orOfPred block at slot
  have hOrPredEval : ∀ (slot : ℕ) (pred : CLEntry → Bool) (pre post : List RawGate),
      gs' = pre ++ orOfPred slot pred ++ post →
      inp.length + pre.length = b3 + slot * (E + 1) →
      env'[b3 + slot * (E + 1) + E]?.getD false =
        (List.range E).any (fun e =>
          let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
          pred ent && env'[fireWire e]?.getD false) := by
    intro slot pred pre post hsp hpreLen
    let ws := (List.range E).map (fun e =>
      let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
      if pred ent then fireWire e else b0)
    have hwsLt : ∀ w ∈ ws, w < inp.length + pre.length := by
      intro w hw
      rw [hpreLen]
      simp only [ws, List.mem_map, List.mem_range] at hw
      obtain ⟨e, he, rfl⟩ := hw
      split_ifs
      · have hmul : (e + 1) * (K + 3) ≤ E * (K + 3) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at hmul
        dsimp only [fireWire, b3, b2, b1, b0]; omega
      · dsimp only [b3, b2, b1, b0]; omega
    have hor := evalRawWires_orChain_in (pre := pre) (post := post) (ws := ws) (inp := inp) hwsLt
    dsimp only at hor
    have hsp' : gs' = pre ++ orChainGates (inp.length + pre.length) ws ++ post := by
      rw [hpreLen]; exact hsp
    rw [← hsp', hpreLen, show ws.length = E by simp [ws]] at hor
    change (evalRawWires gs' inp)[b3 + slot * (E + 1) + E]?.getD false = _
    rw [hor, List.any_map]
    apply list_any_congr_mem
    intro e _
    simp only [Function.comp_apply]
    change env'[if pred (entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))) = true
      then fireWire e else b0]?.getD false = _
    split_ifs with hp
    · simp [hp]
    · simp [hp, hWF]
  -- Evaluate the 6 sub-batches of Batch 3
  have hNowHalt : env'[wNowHalt]?.getD false =
      (List.range E).any (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        ent.1.2.1 && env'[fireWire e]?.getD false) := by
    have h := hOrPredEval 0 (fun ent => ent.1.2.1) (gs ++ sg0 ++ sg1 ++ sg2)
      (sg3_1 ++ sg3_2 ++ sg3_q ++ sg3_w ++ sg3_m ++ sg4 ++ sg5 ++ sg6)
      (by simp only [hgs'Eq, sg3, sg3_0, List.append_assoc])
      (by simp only [List.length_append, hLen0, hLen1, hLen2, b3, b2, b1, b0]; omega)
    simpa [wNowHalt] using h
  have hEmit0 : env'[wEmit0]?.getD false =
      (List.range E).any (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        (!ent.1.2.1 && ent.2.2.1) && env'[fireWire e]?.getD false) := by
    have h := hOrPredEval 1 (fun ent => !ent.1.2.1 && ent.2.2.1) (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3_0)
      (sg3_2 ++ sg3_q ++ sg3_w ++ sg3_m ++ sg4 ++ sg5 ++ sg6)
      (by simp only [hgs'Eq, sg3, sg3_1, List.append_assoc])
      (by simp only [List.length_append, hLen0, hLen1, hLen2, hLen3_0, b3, b2, b1, b0]; omega)
    simpa [wEmit0] using h
  have hEmit1 : env'[wEmit1]?.getD false =
      (List.range E).any (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        (!ent.1.2.1 && ent.2.2.2) && env'[fireWire e]?.getD false) := by
    have h := hOrPredEval 2 (fun ent => !ent.1.2.1 && ent.2.2.2)
      (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3_0 ++ sg3_1)
      (sg3_q ++ sg3_w ++ sg3_m ++ sg4 ++ sg5 ++ sg6)
      (by simp only [hgs'Eq, sg3, sg3_2, List.append_assoc])
      (by simp only [List.length_append, hLen0, hLen1, hLen2, hLen3_0, hLen3_1, b3, b2, b1, b0]; omega)
    simpa [wEmit1] using h
  have hQNext : ∀ q' < S, env'[wQNext q']?.getD false =
      (List.range E).any (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        (!ent.1.2.1 && decide (ent.1.2.2 = q')) && env'[fireWire e]?.getD false) := by
    intro q' hq'
    obtain ⟨pq, qpost, hspq, hlenpq⟩ := flatMap_range_split S (E + 1)
      (fun q0 => orOfPred (3 + q0) (fun ent => !ent.1.2.1 && decide (ent.1.2.2 = q0)))
      (fun _ _ => by simp [orOfPred, orChainGates_length]) hq'
    exact hOrPredEval (3 + q') (fun ent => !ent.1.2.1 && decide (ent.1.2.2 = q'))
      (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3_0 ++ sg3_1 ++ sg3_2 ++ pq)
      (qpost ++ sg3_w ++ sg3_m ++ sg4 ++ sg5 ++ sg6)
      (by simp only [hgs'Eq, sg3, sg3_q, hspq, List.append_assoc])
      (by simp only [List.length_append, hLen0, hLen1, hLen2, hLen3_0, hLen3_1, hLen3_2, hlenpq,
            b3, b2, b1, b0]; ring)
  have hWrite : ∀ i < K, ∀ a < A, env'[wWrite i a]?.getD false =
      (List.range E).any (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        (!ent.1.2.1 && decide (ent.2.1.1[i]?.getD 0 = a)) && env'[fireWire e]?.getD false) := by
    intro i hi a ha
    obtain ⟨pw1, postw1, hspw1, hlenpw1⟩ := flatMap_range_split K (A * (E + 1))
      (fun i0 => (List.range A).flatMap (fun a0 =>
        orOfPred (3 + S + i0 * A + a0) (fun ent => !ent.1.2.1 && decide (ent.2.1.1[i0]?.getD 0 = a0))))
      (fun _ _ => by
        rw [flatMap_constLen_length _ _ (E + 1) (fun _ _ => by simp [orOfPred, orChainGates_length]),
          List.length_range]) hi
    obtain ⟨pw2, postw2, hspw2, hlenpw2⟩ := flatMap_range_split A (E + 1)
      (fun a0 => orOfPred (3 + S + i * A + a0) (fun ent => !ent.1.2.1 && decide (ent.2.1.1[i]?.getD 0 = a0)))
      (fun _ _ => by simp [orOfPred, orChainGates_length]) ha
    exact hOrPredEval (3 + S + i * A + a) (fun ent => !ent.1.2.1 && decide (ent.2.1.1[i]?.getD 0 = a))
      (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3_0 ++ sg3_1 ++ sg3_2 ++ sg3_q ++ pw1 ++ pw2)
      (postw2 ++ postw1 ++ sg3_m ++ sg4 ++ sg5 ++ sg6)
      (by simp only [hgs'Eq, sg3, sg3_w, hspw1, hspw2, List.append_assoc])
      (by simp only [List.length_append, hLen0, hLen1, hLen2, hLen3_0, hLen3_1, hLen3_2, hLen3_q,
            hlenpw1, hlenpw2, b3, b2, b1, b0]; ring)
  have hMove : ∀ i < K, ∀ d < 3, env'[wMove i d]?.getD false =
      (List.range E).any (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        (!ent.1.2.1 && decide (ent.2.1.2[i]?.getD 0 = d)) && env'[fireWire e]?.getD false) := by
    intro i hi d hd
    obtain ⟨pm1, postm1, hspm1, hlenpm1⟩ := flatMap_range_split K (3 * (E + 1))
      (fun i0 => (List.range 3).flatMap (fun d0 =>
        orOfPred (3 + S + K * A + i0 * 3 + d0) (fun ent => !ent.1.2.1 && decide (ent.2.1.2[i0]?.getD 0 = d0))))
      (fun _ _ => by
        rw [flatMap_constLen_length _ _ (E + 1) (fun _ _ => by simp [orOfPred, orChainGates_length]),
          List.length_range]) hi
    obtain ⟨pm2, postm2, hspm2, hlenpm2⟩ := flatMap_range_split 3 (E + 1)
      (fun d0 => orOfPred (3 + S + K * A + i * 3 + d0) (fun ent => !ent.1.2.1 && decide (ent.2.1.2[i]?.getD 0 = d0)))
      (fun _ _ => by simp [orOfPred, orChainGates_length]) hd
    exact hOrPredEval (3 + S + K * A + i * 3 + d) (fun ent => !ent.1.2.1 && decide (ent.2.1.2[i]?.getD 0 = d))
      (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3_0 ++ sg3_1 ++ sg3_2 ++ sg3_q ++ sg3_w ++ pm1 ++ pm2)
      (postm2 ++ postm1 ++ sg4 ++ sg5 ++ sg6)
      (by simp only [hgs'Eq, sg3, sg3_m, hspm1, hspm2, List.append_assoc])
      (by simp only [List.length_append, hLen0, hLen1, hLen2, hLen3_0, hLen3_1, hLen3_2, hLen3_q,
            hLen3_w, hlenpm1, hlenpm2, b3, b2, b1, b0]; ring)
  -- Batch 4head evaluations (b4, b4+2, b4+6)
  have hPre4 : inp.length + (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3).length = b4 := by
    simp only [List.length_append, hLen0, hLen1, hLen2, hLen3, b4, b3, b2, b1, b0]; omega
  have hB4_0 : env'[b4]?.getD false = (env[L.1.1.1]?.getD false || env'[wNowHalt]?.getD false) := by
    have h := hEvalAt (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3) sg4_head (sg4_q ++ sg5 ++ sg6) 0
      (gOr L.1.1.1 wNowHalt) (by simp only [hgs'Eq, sg4, List.append_assoc]) rfl
    rw [hPre4, Nat.add_zero, eval_gOr, hEnvOld L.1.1.1 hLB.1] at h; exact h
  have hB4_1 : env'[b4 + 1]?.getD false = (env'[wEmit0]?.getD false || env'[wEmit1]?.getD false) := by
    have h := hEvalAt (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3) sg4_head (sg4_q ++ sg5 ++ sg6) 1
      (gOr wEmit0 wEmit1) (by simp only [hgs'Eq, sg4, List.append_assoc]) rfl
    rw [hPre4, eval_gOr] at h; exact h
  have hB4_2 : env'[b4 + 2]?.getD false =
      (env[L.1.1.2.1]?.getD false || (env'[wEmit0]?.getD false || env'[wEmit1]?.getD false)) := by
    have h := hEvalAt (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3) sg4_head (sg4_q ++ sg5 ++ sg6) 2
      (gOr L.1.1.2.1 (b4 + 1)) (by simp only [hgs'Eq, sg4, List.append_assoc]) rfl
    rw [hPre4, eval_gOr, hEnvOld L.1.1.2.1 hLB.2.1, hB4_1] at h; exact h
  have hB4_3 : env'[b4 + 3]?.getD false =
      (env[L.1.1.2.1]?.getD false && env[L.1.1.2.2]?.getD false) := by
    have h := hEvalAt (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3) sg4_head (sg4_q ++ sg5 ++ sg6) 3
      (gAnd L.1.1.2.1 L.1.1.2.2) (by simp only [hgs'Eq, sg4, List.append_assoc]) rfl
    rw [hPre4, eval_gAnd, hEnvOld L.1.1.2.1 hLB.2.1, hEnvOld L.1.1.2.2 hLB.2.2.1] at h; exact h
  have hB4_4 : env'[b4 + 4]?.getD false = !(env[L.1.1.2.1]?.getD false) := by
    have h := hEvalAt (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3) sg4_head (sg4_q ++ sg5 ++ sg6) 4
      (gNot L.1.1.2.1) (by simp only [hgs'Eq, sg4, List.append_assoc]) rfl
    rw [hPre4, eval_gNot, hEnvOld L.1.1.2.1 hLB.2.1] at h; exact h
  have hB4_5 : env'[b4 + 5]?.getD false =
      (!(env[L.1.1.2.1]?.getD false) && env'[wEmit1]?.getD false) := by
    have h := hEvalAt (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3) sg4_head (sg4_q ++ sg5 ++ sg6) 5
      (gAnd (b4 + 4) wEmit1) (by simp only [hgs'Eq, sg4, List.append_assoc]) rfl
    rw [hPre4, eval_gAnd, hB4_4] at h; exact h
  have hB4_6 : env'[b4 + 6]?.getD false =
      ((env[L.1.1.2.1]?.getD false && env[L.1.1.2.2]?.getD false) ||
       (!(env[L.1.1.2.1]?.getD false) && env'[wEmit1]?.getD false)) := by
    have h := hEvalAt (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3) sg4_head (sg4_q ++ sg5 ++ sg6) 6
      (gOr (b4 + 3) (b4 + 5)) (by simp only [hgs'Eq, sg4, List.append_assoc]) rfl
    rw [hPre4, eval_gOr, hB4_3, hB4_5] at h; exact h
  -- Batch 4q evaluation
  have hB4_q : ∀ q' < S, env'[b4 + 7 + 2 * q' + 1]?.getD false =
      ((env[L.1.1.1]?.getD false && env[L.1.2[q']?.getD 0]?.getD false) ||
       env'[wQNext q']?.getD false) := by
    intro q' hq'
    obtain ⟨pq, postq, hspq, hlenpq⟩ := flatMap_range_split S 2
      (fun q0 => [gAnd L.1.1.1 (L.1.2[q0]?.getD 0), gOr (b4 + 7 + 2 * q0) (wQNext q0)])
      (fun _ _ => rfl) hq'
    have hlenBase : inp.length + (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3 ++ sg4_head ++ pq).length =
        b4 + 7 + 2 * q' := by
      simp only [List.length_append, hLen0, hLen1, hLen2, hLen3, hLen4h, hlenpq, b4, b3, b2, b1, b0]
      omega
    have h0 := hEvalAt (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3 ++ sg4_head ++ pq)
      [gAnd L.1.1.1 (L.1.2[q']?.getD 0), gOr (b4 + 7 + 2 * q') (wQNext q')]
      (postq ++ sg5 ++ sg6) 0 (gAnd L.1.1.1 (L.1.2[q']?.getD 0))
      (by simp only [hgs'Eq, sg4, sg4_q, hspq, List.append_assoc]) rfl
    have hQlt : L.1.2[q']?.getD 0 < b0 := by
      cases hg : L.1.2[q']? with
      | none => simp only [Option.getD_none]; have := hLB.1; omega
      | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.1 w (List.mem_of_getElem? hg)
    rw [hlenBase, Nat.add_zero, eval_gAnd, hEnvOld L.1.1.1 hLB.1, hEnvOld _ hQlt] at h0
    have h1 := hEvalAt (gs ++ sg0 ++ sg1 ++ sg2 ++ sg3 ++ sg4_head ++ pq)
      [gAnd L.1.1.1 (L.1.2[q']?.getD 0), gOr (b4 + 7 + 2 * q') (wQNext q')]
      (postq ++ sg5 ++ sg6) 1 (gOr (b4 + 7 + 2 * q') (wQNext q'))
      (by simp only [hgs'Eq, sg4, sg4_q, hspq, List.append_assoc]) rfl
    rw [hlenBase, eval_gOr, h0] at h1
    exact h1
  -- Batch 5 evaluation
  have hB5 : ∀ i < K, ∀ p < W, env'[b5 + (i * W + p) * 7 + 6]?.getD false =
      (((env[L.1.1.1]?.getD false && env[L.2.1[i * W + p]?.getD 0]?.getD false) ||
        (env[L.2.1[i * W + p]?.getD 0]?.getD false && env'[wMove i 1]?.getD false)) ||
       ((if decide (p + 1 + 1 ≤ W) then env[L.2.1[i * W + (p + 1)]?.getD 0]?.getD false && env'[wMove i 0]?.getD false else false) ||
        (if decide (1 ≤ p) then env[L.2.1[i * W + (p - 1)]?.getD 0]?.getD false && env'[wMove i 2]?.getD false else false))) := by
    intro i hi p hp
    obtain ⟨p5a, post5a, hsp5a, hlen5a⟩ := flatMap_range_split K (W * 7)
      (fun i0 => (List.range W).flatMap (fun p0 =>
        let bh := b5 + (i0 * W + p0) * 7
        let hcur := L.2.1[i0 * W + p0]?.getD 0
        let gLeft := if decide (p0 + 1 + 1 ≤ W) then gAnd (L.2.1[i0 * W + (p0 + 1)]?.getD 0) (wMove i0 0) else gF
        let gRight := if decide (1 ≤ p0) then gAnd (L.2.1[i0 * W + (p0 - 1)]?.getD 0) (wMove i0 2) else gF
        [gAnd L.1.1.1 hcur, gAnd hcur (wMove i0 1), gLeft, gRight,
         gOr bh (bh + 1), gOr (bh + 2) (bh + 3), gOr (bh + 4) (bh + 5)]))
      (fun _ _ => by rw [flatMap_constLen_length _ _ 7 (fun _ _ => rfl), List.length_range]) hi
    obtain ⟨p5b, post5b, hsp5b, hlen5b⟩ := flatMap_range_split W 7
      (fun p0 =>
        let bh := b5 + (i * W + p0) * 7
        let hcur := L.2.1[i * W + p0]?.getD 0
        let gLeft := if decide (p0 + 1 + 1 ≤ W) then gAnd (L.2.1[i * W + (p0 + 1)]?.getD 0) (wMove i 0) else gF
        let gRight := if decide (1 ≤ p0) then gAnd (L.2.1[i * W + (p0 - 1)]?.getD 0) (wMove i 2) else gF
        [gAnd L.1.1.1 hcur, gAnd hcur (wMove i 1), gLeft, gRight,
         gOr bh (bh + 1), gOr (bh + 2) (bh + 3), gOr (bh + 4) (bh + 5)])
      (fun _ _ => rfl) hp
    let pre5 := gs ++ sg0 ++ sg1 ++ sg2 ++ sg3 ++ sg4 ++ p5a ++ p5b
    let post5 := post5b ++ post5a ++ sg6
    let bh := b5 + (i * W + p) * 7
    let hcur := L.2.1[i * W + p]?.getD 0
    let gLeft := if decide (p + 1 + 1 ≤ W) then gAnd (L.2.1[i * W + (p + 1)]?.getD 0) (wMove i 0) else gF
    let gRight := if decide (1 ≤ p) then gAnd (L.2.1[i * W + (p - 1)]?.getD 0) (wMove i 2) else gF
    let blk := [gAnd L.1.1.1 hcur, gAnd hcur (wMove i 1), gLeft, gRight,
      gOr bh (bh + 1), gOr (bh + 2) (bh + 3), gOr (bh + 4) (bh + 5)]
    have hspBlk : gs' = pre5 ++ blk ++ post5 := by
      simp only [pre5, post5, blk, bh, hcur, gLeft, gRight, hgs'Eq, sg5, hsp5a, hsp5b, List.append_assoc]
    have hlenPre5 : inp.length + pre5.length = bh := by
      simp only [pre5, bh, List.length_append, hLen0, hLen1, hLen2, hLen3, hLen4, hlen5a, hlen5b,
        b5, b4, b3, b2, b1, b0]; ring
    have hHlt : ∀ idx : ℕ, L.2.1[idx]?.getD 0 < b0 := fun idx => by
      cases hg : L.2.1[idx]? with
      | none => simp only [Option.getD_none]; have := hLB.1; omega
      | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.2.2.1 w (List.mem_of_getElem? hg)
    have he0 : env'[bh]?.getD false = (env[L.1.1.1]?.getD false && env[hcur]?.getD false) := by
      have h := hEvalAt pre5 blk post5 0 _ hspBlk rfl
      rw [hlenPre5, Nat.add_zero, eval_gAnd, hEnvOld L.1.1.1 hLB.1, hEnvOld hcur (hHlt _)] at h; exact h
    have he1 : env'[bh + 1]?.getD false = (env[hcur]?.getD false && env'[wMove i 1]?.getD false) := by
      have h := hEvalAt pre5 blk post5 1 _ hspBlk rfl
      rw [hlenPre5, eval_gAnd, hEnvOld hcur (hHlt _)] at h; exact h
    have he2 : env'[bh + 2]?.getD false =
        (if decide (p + 1 + 1 ≤ W) then env[L.2.1[i * W + (p + 1)]?.getD 0]?.getD false && env'[wMove i 0]?.getD false else false) := by
      have h := hEvalAt pre5 blk post5 2 gLeft hspBlk rfl
      rw [hlenPre5] at h
      dsimp only [gLeft] at h
      split_ifs at h ⊢
      · rw [eval_gAnd, hEnvOld _ (hHlt _)] at h; exact h
      · exact h
    have he3 : env'[bh + 3]?.getD false =
        (if decide (1 ≤ p) then env[L.2.1[i * W + (p - 1)]?.getD 0]?.getD false && env'[wMove i 2]?.getD false else false) := by
      have h := hEvalAt pre5 blk post5 3 gRight hspBlk rfl
      rw [hlenPre5] at h
      dsimp only [gRight] at h
      split_ifs at h ⊢
      · rw [eval_gAnd, hEnvOld _ (hHlt _)] at h; exact h
      · exact h
    have he4 : env'[bh + 4]?.getD false = (env'[bh]?.getD false || env'[bh + 1]?.getD false) := by
      have h := hEvalAt pre5 blk post5 4 (gOr bh (bh + 1)) hspBlk rfl
      rw [hlenPre5, eval_gOr] at h; exact h
    have he5 : env'[bh + 5]?.getD false = (env'[bh + 2]?.getD false || env'[bh + 3]?.getD false) := by
      have h := hEvalAt pre5 blk post5 5 (gOr (bh + 2) (bh + 3)) hspBlk rfl
      rw [hlenPre5, eval_gOr] at h; exact h
    have he6 : env'[bh + 6]?.getD false = (env'[bh + 4]?.getD false || env'[bh + 5]?.getD false) := by
      have h := hEvalAt pre5 blk post5 6 (gOr (bh + 4) (bh + 5)) hspBlk rfl
      rw [hlenPre5, eval_gOr] at h; exact h
    rw [he6, he4, he5, he0, he1, he2, he3]
  -- Batch 6 evaluation
  have hB6 : ∀ i < K, ∀ p < W, ∀ a < A,
      env'[b6 + (i * W + p) * (3 + 3 * A) + 3 + 3 * a + 2]?.getD false =
        (((env[L.2.1[i * W + p]?.getD 0]?.getD false && !(env[L.1.1.1]?.getD false)) &&
          env'[wWrite i a]?.getD false) ||
         ((env[L.1.1.1]?.getD false || !(env[L.2.1[i * W + p]?.getD 0]?.getD false)) &&
          env[L.2.2[(i * W + p) * A + a]?.getD 0]?.getD false)) := by
    intro i hi p hp a ha
    obtain ⟨p6a, post6a, hsp6a, hlen6a⟩ := flatMap_range_split K (W * (3 + 3 * A))
      (fun i0 => (List.range W).flatMap (fun p0 =>
        let bc := b6 + (i0 * W + p0) * (3 + 3 * A)
        let hcur := L.2.1[i0 * W + p0]?.getD 0
        [gNot hcur, gOr L.1.1.1 bc, gAnd hcur (b0 + 2)] ++
          (List.range A).flatMap (fun a0 =>
            let ba := bc + 3 + 3 * a0
            [gAnd (bc + 2) (wWrite i0 a0),
             gAnd (bc + 1) (L.2.2[(i0 * W + p0) * A + a0]?.getD 0),
             gOr ba (ba + 1)])))
      (fun _ _ => by
        rw [flatMap_constLen_length _ _ (3 + 3 * A) (fun _ _ => by
          rw [List.length_append, flatMap_constLen_length _ _ 3 (fun _ _ => rfl), List.length_range]
          simp; omega), List.length_range]) hi
    obtain ⟨p6b, post6b, hsp6b, hlen6b⟩ := flatMap_range_split W (3 + 3 * A)
      (fun p0 =>
        let bc := b6 + (i * W + p0) * (3 + 3 * A)
        let hcur := L.2.1[i * W + p0]?.getD 0
        [gNot hcur, gOr L.1.1.1 bc, gAnd hcur (b0 + 2)] ++
          (List.range A).flatMap (fun a0 =>
            let ba := bc + 3 + 3 * a0
            [gAnd (bc + 2) (wWrite i a0),
             gAnd (bc + 1) (L.2.2[(i * W + p0) * A + a0]?.getD 0),
             gOr ba (ba + 1)]))
      (fun _ _ => by
        rw [List.length_append, flatMap_constLen_length _ _ 3 (fun _ _ => rfl), List.length_range]
        simp; omega) hp
    obtain ⟨p6c, post6c, hsp6c, hlen6c⟩ := flatMap_range_split A 3
      (fun a0 =>
        let bc := b6 + (i * W + p) * (3 + 3 * A)
        let ba := bc + 3 + 3 * a0
        [gAnd (bc + 2) (wWrite i a0),
         gAnd (bc + 1) (L.2.2[(i * W + p) * A + a0]?.getD 0),
         gOr ba (ba + 1)])
      (fun _ _ => rfl) ha
    let bc := b6 + (i * W + p) * (3 + 3 * A)
    let ba := bc + 3 + 3 * a
    let hcur := L.2.1[i * W + p]?.getD 0
    let pre6 := gs ++ sg0 ++ sg1 ++ sg2 ++ sg3 ++ sg4 ++ sg5 ++ p6a ++ p6b
    let preCell := [gNot hcur, gOr L.1.1.1 bc, gAnd hcur (b0 + 2)]
    let cellBlk := [gAnd (bc + 2) (wWrite i a),
      gAnd (bc + 1) (L.2.2[(i * W + p) * A + a]?.getD 0), gOr ba (ba + 1)]
    have hspPre : gs' = pre6 ++ preCell ++ (p6c ++ cellBlk ++ post6c ++ post6b ++ post6a) := by
      simp only [pre6, preCell, cellBlk, bc, ba, hcur, hgs'Eq, sg6, hsp6a, hsp6b, hsp6c,
        List.append_assoc]
    have hspCell : gs' = (pre6 ++ preCell ++ p6c) ++ cellBlk ++ (post6c ++ post6b ++ post6a) := by
      simp only [hspPre, List.append_assoc]
    have hlenPre6 : inp.length + pre6.length = bc := by
      simp only [pre6, bc, List.length_append, hLen0, hLen1, hLen2, hLen3, hLen4, hLen5,
        hlen6a, hlen6b, b6, b5, b4, b3, b2, b1, b0]; ring
    have hlenPreC : inp.length + (pre6 ++ preCell ++ p6c).length = ba := by
      simp only [List.length_append, preCell, List.length_cons, List.length_nil, hlen6c, ba]
      omega
    have hHlt : hcur < b0 := by
      dsimp only [hcur]
      cases hg : L.2.1[i * W + p]? with
      | none => simp only [Option.getD_none]; have := hLB.1; omega
      | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.2.2.1 w (List.mem_of_getElem? hg)
    have hClt : L.2.2[(i * W + p) * A + a]?.getD 0 < b0 := by
      cases hg : L.2.2[(i * W + p) * A + a]? with
      | none => simp only [Option.getD_none]; have := hLB.1; omega
      | some w => rw [Option.getD_some]; exact hLB.2.2.2.2.2.2.2.2 w (List.mem_of_getElem? hg)
    have hc0 : env'[bc]?.getD false = !(env[hcur]?.getD false) := by
      have h := hEvalAt pre6 preCell _ 0 (gNot hcur) hspPre rfl
      rw [hlenPre6, Nat.add_zero, eval_gNot, hEnvOld hcur hHlt] at h; exact h
    have hc1 : env'[bc + 1]?.getD false = (env[L.1.1.1]?.getD false || !(env[hcur]?.getD false)) := by
      have h := hEvalAt pre6 preCell _ 1 (gOr L.1.1.1 bc) hspPre rfl
      rw [hlenPre6, eval_gOr, hEnvOld L.1.1.1 hLB.1, hc0] at h; exact h
    have hc2 : env'[bc + 2]?.getD false = (env[hcur]?.getD false && !(env[L.1.1.1]?.getD false)) := by
      have h := hEvalAt pre6 preCell _ 2 (gAnd hcur (b0 + 2)) hspPre rfl
      rw [hlenPre6, eval_gAnd, hEnvOld hcur hHlt, hWNotH] at h; exact h
    have ha0 : env'[ba]?.getD false = (env'[bc + 2]?.getD false && env'[wWrite i a]?.getD false) := by
      have h := hEvalAt (pre6 ++ preCell ++ p6c) cellBlk _ 0 _ hspCell rfl
      rw [hlenPreC, Nat.add_zero, eval_gAnd] at h; exact h
    have ha1 : env'[ba + 1]?.getD false =
        (env'[bc + 1]?.getD false && env[L.2.2[(i * W + p) * A + a]?.getD 0]?.getD false) := by
      have h := hEvalAt (pre6 ++ preCell ++ p6c) cellBlk _ 1 _ hspCell rfl
      rw [hlenPreC, eval_gAnd, hEnvOld _ hClt] at h; exact h
    have ha2 : env'[ba + 2]?.getD false = (env'[ba]?.getD false || env'[ba + 1]?.getD false) := by
      have h := hEvalAt (pre6 ++ preCell ++ p6c) cellBlk _ 2 (gOr ba (ba + 1)) hspCell rfl
      rw [hlenPreC, eval_gOr] at h; exact h
    rw [ha2, ha0, ha1, hc1, hc2]
  -- Now split on `st`
  cases st with
  | halted out =>
    rcases hRep with ⟨hH, hHas, hFirst⟩
    have hFireAll : ∀ e < E, env'[fireWire e]?.getD false = false := fun e he => by
      rw [hFire e he, hH]; rfl
    have hNH : env'[wNowHalt]?.getD false = false := by
      rw [hNowHalt]; apply Bool.eq_false_iff.mpr; intro h
      rw [List.any_eq_true] at h; obtain ⟨e, he, h2⟩ := h
      rw [List.mem_range] at he; rw [hFireAll e he] at h2; simp at h2
    have hE0 : env'[wEmit0]?.getD false = false := by
      rw [hEmit0]; apply Bool.eq_false_iff.mpr; intro h
      rw [List.any_eq_true] at h; obtain ⟨e, he, h2⟩ := h
      rw [List.mem_range] at he; rw [hFireAll e he] at h2; simp at h2
    have hE1 : env'[wEmit1]?.getD false = false := by
      rw [hEmit1]; apply Bool.eq_false_iff.mpr; intro h
      rw [List.any_eq_true] at h; obtain ⟨e, he, h2⟩ := h
      rw [List.mem_range] at he; rw [hFireAll e he] at h2; simp at h2
    dsimp only [stepRun, RepLayer, clNextLayer]
    refine ⟨?_, ?_, ?_⟩
    · change env'[b4]?.getD false = true
      rw [hB4_0, hH]; rfl
    · change env'[b4 + 2]?.getD false = !out.isEmpty
      rw [hB4_2, hHas, hE0, hE1]; simp
    · change env'[b4 + 6]?.getD false = out.head?.getD false
      rw [hB4_6, hHas, hFirst, hE1]
      cases out <;> simp
  | running cfg =>
    rcases hRep with ⟨hH, hHas, hFirst, hQ, hHd, hCl⟩
    have hHdBnd := hHead cfg rfl
    let syms : Fin K → Fin A := fun i => cfg.cells i (cfg.head i)
    -- Show readWire evaluates to `decide (syms i = a)`
    have hReadVal : ∀ (i : Fin K) (a : Fin A),
        env'[readWire i.val a.val]?.getD false = decide (syms i = a) := by
      intro i a
      rw [hRead i a]
      have hhi := hHdBnd i
      let p0 := (cfg.head i + T).toNat
      have hp0W : p0 < W := by dsimp only [p0, W]; omega
      have hp0Eq : (p0 : ℤ) = cfg.head i + T := by dsimp only [p0]; omega
      have hp0Sub : (p0 : ℤ) - T = cfg.head i := by omega
      by_cases hsa : syms i = a
      · rw [decide_eq_true hsa, List.any_eq_true]
        refine ⟨p0, List.mem_range.mpr hp0W, ?_⟩
        rw [hHd i p0 hp0W, hCl i p0 a hp0W, hp0Eq]
        simp [syms, hsa]
      · rw [decide_eq_false hsa]
        apply Bool.eq_false_iff.mpr
        intro h
        rw [List.any_eq_true] at h
        obtain ⟨p, hp, hpv⟩ := h
        rw [List.mem_range] at hp
        rw [hHd i p hp, hCl i p a hp] at hpv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpv
        have hsub : (p : ℤ) - T = cfg.head i := by omega
        rw [hsub] at hpv
        exact hsa hpv.2
    -- Unique matching transition entry `e0`
    obtain ⟨e0, he0E, he0Eq, he0Uniq⟩ := clEntries_unique_match M cfg.q syms
    have hFireVal : ∀ e < E, env'[fireWire e]?.getD false = decide (e = e0) := by
      intro e he
      rw [hFire e he, hH]
      let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
      have hentSymLt : ∀ i < K, ent.1.1.2[i]?.getD 0 < A := fun i _ => by
        dsimp only [ent]
        rw [List.getElem?_eq_getElem he, Option.getD_some]
        cases hgi : entries[e].1.1.2[i]? with
        | none => simp only [Option.getD_none]; dsimp only [A]; omega
        | some sym =>
          rw [Option.getD_some]
          exact clEntries_syms_lt M entries[e] (List.getElem_mem he) sym (List.mem_of_getElem? hgi)
      have hentQLt : ent.1.1.1 < S := by
        dsimp only [ent]
        rw [List.getElem?_eq_getElem he, Option.getD_some]
        have hmem : entries[e] ∈ clEntries M := List.getElem_mem he
        rw [clEntries_eq_map_clEntryOf, List.mem_map] at hmem
        obtain ⟨p, _, hpEq⟩ := hmem
        rw [← hpEq, (clEntryOf_key M p).1]
        exact p.1.isLt
      have hQev : env[L.1.2[ent.1.1.1]?.getD 0]?.getD false = decide (cfg.q.val = ent.1.1.1) := by
        have h := hQ ⟨ent.1.1.1, hentQLt⟩
        simpa [Fin.ext_iff] using h
      have hAllEv : (List.range K).all (fun i => env'[readWire i (ent.1.1.2[i]?.getD 0)]?.getD false) =
          decide (∀ i : Fin K, (syms i).val = ent.1.1.2[i.val]?.getD 0) := by
        by_cases hall : ∀ i : Fin K, (syms i).val = ent.1.1.2[i.val]?.getD 0
        · rw [decide_eq_true hall, List.all_eq_true]
          intro i hi
          rw [List.mem_range] at hi
          have h := hReadVal ⟨i, hi⟩ ⟨ent.1.1.2[i]?.getD 0, hentSymLt i hi⟩
          rw [h, decide_eq_true (Fin.ext (hall ⟨i, hi⟩))]
        · rw [decide_eq_false hall]
          apply Bool.eq_false_iff.mpr
          intro h
          rw [List.all_eq_true] at h
          apply hall
          intro i
          have hi := h i.val (List.mem_range.mpr i.isLt)
          rw [hReadVal i ⟨ent.1.1.2[i.val]?.getD 0, hentSymLt i.val i.isLt⟩, decide_eq_true_eq] at hi
          exact congrArg Fin.val hi
      change (!false && env[L.1.2[ent.1.1.1]?.getD 0]?.getD false &&
        (List.range K).all (fun i => env'[readWire i (ent.1.1.2[i]?.getD 0)]?.getD false)) = decide (e = e0)
      rw [hQev, hAllEv]
      simp only [Bool.not_false, Bool.true_and]
      have hiff := he0Uniq e he
      by_cases hee0 : e = e0
      · rw [decide_eq_true hee0]
        have hmt := hiff.mpr hee0
        rw [decide_eq_true hmt.1.symm, decide_eq_true (fun i => (hmt.2 i).symm)]; rfl
      · rw [decide_eq_false hee0]
        apply Bool.eq_false_iff.mpr
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hee0 (hiff.mp ⟨h.1.symm, fun i => (h.2 i).symm⟩)
    -- Helper: collapse any Batch 3 OR-chain to `pred (clEntryOf M (cfg.q, syms))`
    have hCollapse : ∀ (pred : CLEntry → Bool),
        (List.range E).any (fun e =>
          let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
          pred ent && env'[fireWire e]?.getD false) = pred (clEntryOf M (cfg.q, syms)) := by
      intro pred
      have hcongr : (List.range E).any (fun e =>
          let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
          pred ent && env'[fireWire e]?.getD false) =
          (List.range E).any (fun e =>
            pred (entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))) && decide (e = e0)) := by
        apply list_any_congr_mem
        intro e he
        rw [List.mem_range] at he
        rw [hFireVal e he]
      rw [hcongr, list_any_range_eq_unique he0E, he0Eq]
    have hNH : env'[wNowHalt]?.getD false = (clEntryOf M (cfg.q, syms)).1.2.1 := by
      rw [hNowHalt]; exact hCollapse (fun ent => ent.1.2.1)
    have hE0 : env'[wEmit0]?.getD false =
        (!(clEntryOf M (cfg.q, syms)).1.2.1 && (clEntryOf M (cfg.q, syms)).2.2.1) := by
      rw [hEmit0]; exact hCollapse (fun ent => !ent.1.2.1 && ent.2.2.1)
    have hE1 : env'[wEmit1]?.getD false =
        (!(clEntryOf M (cfg.q, syms)).1.2.1 && (clEntryOf M (cfg.q, syms)).2.2.2) := by
      rw [hEmit1]; exact hCollapse (fun ent => !ent.1.2.1 && ent.2.2.2)
    have hQN : ∀ q' < S, env'[wQNext q']?.getD false =
        (!(clEntryOf M (cfg.q, syms)).1.2.1 && decide ((clEntryOf M (cfg.q, syms)).1.2.2 = q')) :=
      fun q' hq' => by rw [hQNext q' hq']; exact hCollapse (fun ent => !ent.1.2.1 && decide (ent.1.2.2 = q'))
    have hWr : ∀ i < K, ∀ a < A, env'[wWrite i a]?.getD false =
        (!(clEntryOf M (cfg.q, syms)).1.2.1 && decide ((clEntryOf M (cfg.q, syms)).2.1.1[i]?.getD 0 = a)) :=
      fun i hi a ha => by
        rw [hWrite i hi a ha]
        exact hCollapse (fun ent => !ent.1.2.1 && decide (ent.2.1.1[i]?.getD 0 = a))
    have hMv : ∀ i < K, ∀ d < 3, env'[wMove i d]?.getD false =
        (!(clEntryOf M (cfg.q, syms)).1.2.1 && decide ((clEntryOf M (cfg.q, syms)).2.1.2[i]?.getD 0 = d)) :=
      fun i hi d hd => by
        rw [hMove i hi d hd]
        exact hCollapse (fun ent => !ent.1.2.1 && decide (ent.2.1.2[i]?.getD 0 = d))
    -- Now split on `M.table cfg.q syms false`
    dsimp only [stepRun]
    cases htab : M.table cfg.q syms false with
    | halt =>
      have hentVal : clEntryOf M (cfg.q, syms) =
          (((cfg.q.val, (List.finRange K).map (fun i => (syms i).val)), (true, 0)),
           (([], []), (false, false))) := by
        unfold clEntryOf; rw [htab]
      dsimp only [RepLayer, clNextLayer]
      refine ⟨?_, ?_, ?_⟩
      · change env'[b4]?.getD false = true
        rw [hB4_0, hH, hNH, hentVal]; rfl
      · change env'[b4 + 2]?.getD false = !cfg.revOutput.reverse.isEmpty
        rw [hB4_2, hHas, hE0, hE1, hentVal]
        cases cfg.revOutput <;> simp
      · change env'[b4 + 6]?.getD false = cfg.revOutput.reverse.head?.getD false
        rw [hB4_6, hHas, hFirst, hE1, hentVal]
        cases cfg.revOutput <;> simp
    | step next wr mv out =>
      have hentVal : clEntryOf M (cfg.q, syms) =
          (((cfg.q.val, (List.finRange K).map (fun i => (syms i).val)), (false, next.val)),
           (((List.finRange K).map (fun i => (wr i).val),
             (List.finRange K).map (fun i => moveCode (mv i))),
            (decide (out = some false), decide (out = some true)))) := by
        unfold clEntryOf; rw [htab]
      dsimp only [RepLayer, clNextLayer]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- wHalted'
        change env'[b4]?.getD false = false
        rw [hB4_0, hH, hNH, hentVal]; rfl
      · -- wHasOut'
        change env'[b4 + 2]?.getD false = !(out.toList ++ cfg.revOutput).isEmpty
        rw [hB4_2, hHas, hE0, hE1, hentVal]
        cases out with
        | none => cases cfg.revOutput <;> simp
        | some b => cases b <;> cases cfg.revOutput <;> simp
      · -- wFirstOut'
        change env'[b4 + 6]?.getD false = (out.toList ++ cfg.revOutput).reverse.head?.getD false
        rw [hB4_6, hHas, hFirst, hE1, hentVal]
        cases hrev : cfg.revOutput with
        | nil =>
          cases out with
          | none => simp
          | some b => cases b <;> simp
        | cons r0 rs =>
          have hne : (r0 :: rs).reverse ≠ [] := by simp
          cases out with
          | none => simp
          | some b =>
            cases hrev2 : (r0 :: rs).reverse with
            | nil => exact absurd hrev2 hne
            | cons h0 hs =>
              cases b <;> simp [hrev2]
      · -- wQ'
        intro q
        rw [List.getElem?_map, List.getElem?_range q.isLt, Option.map_some, Option.getD_some]
        change env'[b4 + 7 + 2 * q.val + 1]?.getD false = decide (next = q)
        rw [hB4_q q.val q.isLt, hH, hQN q.val q.isLt, hentVal]
        simp [Fin.ext_iff]
      · -- wHead'
        intro i p hp
        have hget1 := flatMap_range_getElem? K W
          (fun i0 => (List.range W).map (fun p0 => b5 + (i0 * W + p0) * 7 + 6))
          (fun _ _ => by simp) i.isLt hp
        rw [hget1, List.getElem?_map, List.getElem?_range hp, Option.map_some, Option.getD_some]
        change env'[b5 + (i.val * W + p) * 7 + 6]?.getD false = _
        rw [hB5 i.val i.isLt p hp, hH, hHd i p hp]
        have hMvI : ∀ d < 3, env'[wMove i.val d]?.getD false = decide (moveCode (mv i) = d) := by
          intro d hd
          rw [hMv i.val i.isLt d hd, hentVal]
          dsimp only
          rw [finRange_map_getElem? (fun j => moveCode (mv j)) i]
          simp
        rw [hMvI 0 (by omega), hMvI 1 (by omega), hMvI 2 (by omega)]
        clear hMvI
        have hhi := hHdBnd i
        have hmvCases : mv i = .left ∨ mv i = .stay ∨ mv i = .right := by cases mv i <;> simp
        rcases hmvCases with hmv | hmv | hmv
        · simp only [hmv]
          rw [show decide (moveCode .left = 0) = true from rfl,
              show decide (moveCode .left = 1) = false from rfl,
              show decide (moveCode .left = 2) = false from rfl]
          simp only [Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false,
            ite_self]
          by_cases hle : p + 1 + 1 ≤ W
          · rw [if_pos (by simp [hle]), hHd i (p + 1) (by omega)]
            simp only [decide_eq_decide]; omega
          · rw [if_neg (by simp [hle])]
            have : (p : ℤ) ≠ cfg.head i - 1 + T := by dsimp only [W] at hle; omega
            simp [this]
        · simp only [hmv]
          rw [show decide (moveCode .stay = 0) = false from rfl,
              show decide (moveCode .stay = 1) = true from rfl,
              show decide (moveCode .stay = 2) = false from rfl]
          simp only [Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false,
            ite_self]
        · simp only [hmv]
          rw [show decide (moveCode .right = 0) = false from rfl,
              show decide (moveCode .right = 1) = false from rfl,
              show decide (moveCode .right = 2) = true from rfl]
          simp only [Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false,
            ite_self]
          by_cases hle : 1 ≤ p
          · rw [if_pos (by simp [hle]), hHd i (p - 1) (by omega)]
            simp only [decide_eq_decide]; omega
          · rw [if_neg (by simp [hle])]
            have : (p : ℤ) ≠ cfg.head i + 1 + T := by omega
            simp [this]
      · -- wCell'
        intro i p a hp
        have hget1 := flatMap_range_getElem? K (W * A)
          (fun i0 => (List.range W).flatMap (fun p0 => (List.range A).map (fun a0 =>
            b6 + (i0 * W + p0) * (3 + 3 * A) + 3 + 3 * a0 + 2)))
          (fun _ _ => by
            rw [flatMap_constLen_length _ _ A (fun _ _ => by simp), List.length_range])
          i.isLt (show p * A + a.val < W * A by
            calc p * A + a.val < p * A + A := by omega
              _ = (p + 1) * A := by rw [Nat.succ_mul]
              _ ≤ W * A := Nat.mul_le_mul_right A (by omega))
        have hget2 := flatMap_range_getElem? W A
          (fun p0 => (List.range A).map (fun a0 =>
            b6 + (i.val * W + p0) * (3 + 3 * A) + 3 + 3 * a0 + 2))
          (fun _ _ => by simp) hp a.isLt
        have hidxEq : (i.val * W + p) * A + a.val = i.val * (W * A) + (p * A + a.val) := by ring
        rw [hidxEq, hget1, hget2, List.getElem?_map, List.getElem?_range a.isLt, Option.map_some,
          Option.getD_some]
        change env'[b6 + (i.val * W + p) * (3 + 3 * A) + 3 + 3 * a.val + 2]?.getD false = _
        rw [hB6 i.val i.isLt p hp a.val a.isLt, hH, hHd i p hp, hCl i p a hp]
        have hWrIA : env'[wWrite i.val a.val]?.getD false = decide (wr i = a) := by
          rw [hWr i.val i.isLt a.val a.isLt, hentVal]
          dsimp only
          rw [finRange_map_getElem? (fun j => (wr j).val) i]
          simp [Fin.ext_iff]
        rw [hWrIA]
        by_cases hpos : (p : ℤ) - T = cfg.head i
        · have hpEq : (p : ℤ) = cfg.head i + T := by omega
          simp [hpEq]
        · have hpNe : (p : ℤ) ≠ cfg.head i + T := by omega
          simp [hpNe, hpos]

lemma unrollTM_spec (M : TM) (n : ℕ) (pref : List Bool) (fuel : List Bool)
    (gs0 : List RawGate) (h0 : ValidRawGates n gs0) :
    let res := unrollTM M n pref fuel gs0
    ValidRawGates n res.1 ∧
    (∃ suf, res.1 = gs0 ++ suf) ∧
    res.1.length = gs0.length + (n + 2) + fuel.length * stepGateCount M (clEntries M).length (2 * fuel.length + 1) ∧
    res.2 < n + res.1.length ∧
    ∀ (x : Cube n) (out : List Bool),
      det M (pref ++ List.ofFn x) fuel.length = some out →
      (evalRawWires res.1 (List.ofFn x))[res.2]?.getD false = out.head?.getD false := by
  let T := fuel.length
  let W := 2 * T + 1
  let entries := clEntries M
  let bInit := n + gs0.length
  let initAcc : List RawGate × Layer := (gs0 ++ clInitGates n, clInitLayer M n pref T bInit)
  have hInv : ∀ (done : List Bool) (hd : done.length ≤ T),
      let acc := done.foldl (fun a _ => clStepState M entries n W a) initAcc
      ValidRawGates n acc.1 ∧
      (∃ suf, acc.1 = gs0 ++ suf) ∧
      acc.1.length = gs0.length + (n + 2) + done.length * stepGateCount M entries.length W ∧
      LayerBounds M W (n + acc.1.length) acc.2 ∧
      ∀ (x : Cube n), RepLayer M T acc.1 (List.ofFn x) acc.2
        ((stepRun M)^[done.length] (.running (initial M (pref ++ List.ofFn x)))) := by
    intro done
    induction done using List.reverseRecOn with
    | nil =>
      intro _
      dsimp only [List.foldl_nil, initAcc, List.length_nil, Nat.zero_mul, Nat.add_zero]
      refine ⟨clInitGates_valid n gs0 h0, ⟨clInitGates n, rfl⟩, ?_, ?_, ?_⟩
      · rw [List.length_append, clInitGates_length]; omega
      · rw [List.length_append, clInitGates_length, ← Nat.add_assoc]
        exact clInitLayer_bounds M n pref T bInit
      · intro x
        simpa [Function.iterate_zero] using clInitLayer_spec M n pref T gs0 h0 x
    | append_singleton prefD b ih =>
      intro hd
      have hdPrev : prefD.length < T := by simp at hd; omega
      obtain ⟨hV, ⟨suf, hEq⟩, hLen, hLB, hRep⟩ := ih (by omega)
      set acc := prefD.foldl (fun a _ => clStepState M entries n W a) initAcc
      have hFold : (prefD ++ [b]).foldl (fun a _ => clStepState M entries n W a) initAcc =
          clStepState M entries n W acc := by simp [acc]
      rw [hFold]
      dsimp only [clStepState]
      refine ⟨clStepGates_valid M entries n W acc.1 acc.2 hV hLB (clEntries_syms_lt M),
        ⟨suf ++ clStepGates M entries W (n + acc.1.length) acc.2, by rw [hEq, List.append_assoc]⟩,
        ?_, ?_, ?_⟩
      · rw [List.length_append, clStepGates_length, hLen, List.length_append, List.length_singleton,
          Nat.succ_mul]
        omega
      · rw [List.length_append, clStepGates_length, ← Nat.add_assoc]
        exact clNextLayer_bounds M entries.length W (n + acc.1.length)
      · intro x
        rw [List.length_append, List.length_singleton, Function.iterate_succ_apply']
        have hxLen : (List.ofFn x).length = n := List.length_ofFn
        have hStep := clStepState_spec M T acc.1 (List.ofFn x) acc.2
          ((stepRun M)^[prefD.length] (.running (initial M (pref ++ List.ofFn x))))
          (by rw [hxLen]; exact hV)
          (by rw [hxLen]; exact hLB)
          (hRep x)
          (fun cfg hcfg i => by
            have hb := stepRun_head_bound M (pref ++ List.ofFn x) prefD.length cfg hcfg i
            omega)
        simpa [hxLen, W, entries] using hStep
  obtain ⟨hV, hSuf, hLen, hLB, hRep⟩ := hInv fuel le_rfl
  dsimp only [unrollTM]
  refine ⟨hV, hSuf, hLen, hLB.2.2.1, ?_⟩
  intro x out hdet
  have hrun := sim_eq_some_to_stepRun M fuel.length (initial M (pref ++ List.ofFn x)) out hdet
  have hr := hRep x
  rw [hrun] at hr
  exact hr.2.2

/-! ### 3F. Polynomial-Time Cook-Levin Unroller and Conjunction Circuit Compiler -/

lemma bitEncode_nat_len_le (x : ℕ) : (bitEncode x).length ≤ x := by
  rw [bitEncode_nat_eq]
  exact encodeNat_length_le_of_lt_two_pow x x Nat.lt_two_pow_self

lemma bitEncode_list_len_le {α : Type} [BitstringEncoding α] (xs : List α) (B : ℕ)
    (hB : ∀ x ∈ xs, (bitEncode x).length ≤ B) :
    (bitEncode xs).length ≤ (2 * B + 1) * xs.length := by
  induction xs with
  | nil => simp [bitEncode_list_nil]
  | cons a rest ih =>
    rw [bitEncode_list_cons, List.length_append, length_delimit, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have hr := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    nlinarith

lemma bitEncode_list_length_le {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_list_nil]
  | cons a rest ih =>
    rw [bitEncode_list_cons, List.length_append, length_delimit, List.length_cons]
    omega

lemma bitEncode_rawGate_bound (rg : RawGate) (B : ℕ) (hwf : WellFormedRaw rg)
    (href : ∀ a ∈ rg.2, a ≤ B) :
    (bitEncode rg).length ≤ 4 * B + 11 := by
  have h1 : (bitEncode rg.1).length ≤ 4 := by
    have htag : rg.1 ≤ 4 := by
      rcases hwf with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [gF, gT, gNot, gAnd, gOr]
    exact le_trans (bitEncode_nat_len_le rg.1) htag
  have h2len : rg.2.length ≤ 2 := by
    rcases hwf with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [gF, gT, gNot, gAnd, gOr]
  have h2 : (bitEncode rg.2).length ≤ (2 * B + 1) * 2 :=
    le_trans (bitEncode_listNat_bound rg.2 B (fun a ha => le_trans (bitEncode_nat_len_le a) (href a ha)))
      (Nat.mul_le_mul_left _ h2len)
  rw [FPBridge.bitEncode_pair_len]
  omega

lemma bitEncode_layer_bound (M : TM) (W B : ℕ) (L : Layer) (hLB : LayerBounds M W B L) :
    let S := M.states + 1
    let K := M.tapes + 1
    let A := M.symbols + 3
    (bitEncode L).length ≤ 16 * (2 * B + 1) * (S + K * W + K * W * A + 10) := by
  rcases L with ⟨⟨⟨w1, w2, w3⟩, wQ⟩, wH, wC⟩
  intro S K A
  have h1 := le_trans (bitEncode_nat_len_le w1) (le_of_lt hLB.1)
  have h2 := le_trans (bitEncode_nat_len_le w2) (le_of_lt hLB.2.1)
  have h3 := le_trans (bitEncode_nat_len_le w3) (le_of_lt hLB.2.2.1)
  have hQ : (bitEncode wQ).length ≤ (2 * B + 1) * S := by
    dsimp only [S]; rw [← hLB.2.2.2.1]
    exact bitEncode_listNat_bound wQ B (fun w hw => le_trans (bitEncode_nat_len_le w) (le_of_lt (hLB.2.2.2.2.1 w hw)))
  have hH : (bitEncode wH).length ≤ (2 * B + 1) * (K * W) := by
    dsimp only [K]; rw [← hLB.2.2.2.2.2.1]
    exact bitEncode_listNat_bound wH B (fun w hw => le_trans (bitEncode_nat_len_le w) (le_of_lt (hLB.2.2.2.2.2.2.1 w hw)))
  have hC : (bitEncode wC).length ≤ (2 * B + 1) * (K * W * A) := by
    dsimp only [K, A]; rw [← hLB.2.2.2.2.2.2.2.1]
    exact bitEncode_listNat_bound wC B (fun w hw => le_trans (bitEncode_nat_len_le w) (le_of_lt (hLB.2.2.2.2.2.2.2.2 w hw)))
  simp only [FPBridge.bitEncode_pair_len]
  nlinarith

lemma validRawGates_replicate_gF (n k : ℕ) : ValidRawGates n (List.replicate k gF) := by
  refine ⟨fun rg hrg => ?_, fun i hi a ha => ?_⟩
  · rw [List.mem_replicate] at hrg; exact Or.inl hrg.2
  · rw [List.getElem_replicate] at ha; simp [gF] at ha

lemma clStepGates_wf_and_bound (M : TM) (W n k : ℕ) (L : Layer)
    (hLB : LayerBounds M W (n + k) L) :
    let step := clStepGates M (clEntries M) W (n + k) L
    ∀ rg ∈ step, WellFormedRaw rg ∧ ∀ a ∈ rg.2, a < n + k + stepGateCount M (clEntries M).length W := by
  let dummy := List.replicate k gF
  have hlen : dummy.length = k := List.length_replicate
  have hV := clStepGates_valid M (clEntries M) n W dummy L (validRawGates_replicate_gF n k)
    (by rwa [hlen]) (clEntries_syms_lt M)
  rw [hlen] at hV
  intro step rg hrg
  refine ⟨hV.1 rg (List.mem_append_right _ hrg), ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrg
  intro a ha
  have hkj : k + j < (dummy ++ step).length := by rw [List.length_append, hlen]; omega
  have hget : (dummy ++ step)[k + j]'hkj = step[j]'hj := by
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  have hlt := hV.2 (k + j) hkj a (by rwa [hget])
  have hstLen : step.length = stepGateCount M (clEntries M).length W := clStepGates_length ..
  omega

lemma isPolyTime_gNot : IsPolyTime gNot :=
  isPolyTime_pair (isPolyTime_const 2) isPolyTime_singleton

lemma isPolyTime_gAnd : IsPolyTime (fun p : ℕ × ℕ => gAnd p.1 p.2) :=
  isPolyTime_pair (isPolyTime_const 3)
    (combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_cons)

lemma isPolyTime_gOr : IsPolyTime (fun p : ℕ × ℕ => gOr p.1 p.2) :=
  isPolyTime_pair (isPolyTime_const 4)
    (combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_cons)

lemma isPolyTime_clInitGates :
    IsPolyTime (fun nUnary : List Bool => clInitGates nUnary.length) :=
  combineP (isPolyTime_const gF)
    (combineP (isPolyTime_const gT)
      (isPolyTime_comp isPolyTime_listIndices (isPolyTime_map isPolyTime_gNot))
      isPolyTime_cons)
    isPolyTime_cons

lemma isPolyTime_range2T1 :
    IsPolyTime (fun fuel : List Bool => List.range (2 * fuel.length + 1)) := by
  have heq : (fun fuel : List Bool => List.range (2 * fuel.length + 1)) =
      (fun fuel : List Bool => List.range (false :: (fuel ++ fuel)).length) :=
    funext (fun f => by congr 1; simp; omega)
  rw [heq]
  exact isPolyTime_comp (f := fun fuel : List Bool => false :: (fuel ++ fuel))
    (g := fun xs : List Bool => List.range xs.length)
    (combineP (isPolyTime_const false) (combineP isPolyTime_id isPolyTime_id isPolyTime_append) isPolyTime_cons)
    isPolyTime_listIndices

lemma isPolyTime_clInitLayer (M : TM) :
    IsPolyTime (fun p : (List Bool × List Bool) × (List Bool × ℕ) =>
      clInitLayer M p.1.1.length p.1.2 p.2.1.length p.2.2) := by
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  -- Type alias for input
  let α := (List Bool × List Bool) × (List Bool × ℕ)
  have hN : IsPolyTime (fun p : α => p.1.1.length) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_listLength
  have hPref : IsPolyTime (fun p : α => p.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hPrefLen : IsPolyTime (fun p : α => p.1.2.length) :=
    isPolyTime_comp hPref isPolyTime_listLength
  have hT : IsPolyTime (fun p : α => p.2.1.length) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_listLength
  have hRangeW : IsPolyTime (fun p : α => List.range (2 * p.2.1.length + 1)) :=
    isPolyTime_comp (f := fun p : α => p.2.1) (g := fun fuel : List Bool => List.range (2 * fuel.length + 1))
      (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_range2T1
  have hB0 : IsPolyTime (fun p : α => p.2.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hWT : IsPolyTime (fun p : α => p.2.2 + 1) :=
    combineP hB0 (isPolyTime_const 1) isPolyTime_addNat
  have hWQ : IsPolyTime (fun p : α =>
      (List.range S).map (fun s => if decide (s = 0) then p.2.2 + 1 else p.2.2)) :=
    isPolyTime_mapCtx (isPolyTime_const (List.range S))
      (isPolyTime_ite
        (combineP isPolyTime_snd (isPolyTime_const 0) isPolyTime_eqNat)
        (isPolyTime_comp isPolyTime_fst hWT)
        (isPolyTime_comp isPolyTime_fst hB0))
  have hWHead : IsPolyTime (fun p : α =>
      (List.range K).flatMap (fun _ =>
        (List.range (2 * p.2.1.length + 1)).map (fun q =>
          if decide (q = p.2.1.length) then p.2.2 + 1 else p.2.2))) :=
    isPolyTime_flatMapCtx (isPolyTime_const (List.range K))
      (isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst hRangeW)
        (isPolyTime_ite
          (combineP isPolyTime_snd (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hT) isPolyTime_eqNat)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hWT)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hB0)))
  -- Cell body takes (((p, i), p0), a)
  let γ := ((α × ℕ) × ℕ) × ℕ
  have hP : IsPolyTime (fun q : γ => q.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have hI : IsPolyTime (fun q : γ => q.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
  have hP0 : IsPolyTime (fun q : γ => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hA : IsPolyTime (fun q : γ => q.2) := isPolyTime_snd
  have hPos : IsPolyTime (fun q : γ => q.1.2 - q.1.1.1.2.1.length) :=
    combineP hP0 (isPolyTime_comp hP hT) isPolyTime_subNat
  have hPos1 : IsPolyTime (fun q : γ => (q.1.2 - q.1.1.1.2.1.length) + 1) :=
    combineP hPos (isPolyTime_const 1) isPolyTime_addNat
  have hSym : IsPolyTime (fun q : γ =>
      if (q.1.1.1.1.2[q.1.2 - q.1.1.1.2.1.length]?.getD false) then (2 : ℕ) else 1) :=
    isPolyTime_ite
      (combineP (isPolyTime_comp hP hPref) hPos (isPolyTime_listGetD false))
      (isPolyTime_const 2) (isPolyTime_const 1)
  have hIdx : IsPolyTime (fun q : γ => (q.1.2 - q.1.1.1.2.1.length) - q.1.1.1.1.2.length) :=
    combineP hPos (isPolyTime_comp hP hPrefLen) isPolyTime_subNat
  have hB0q : IsPolyTime (fun q : γ => q.1.1.1.2.2) :=
    isPolyTime_comp (f := fun q : γ => q.1.1.1) (g := fun p : α => p.2.2) hP hB0
  have hWTq : IsPolyTime (fun q : γ => q.1.1.1.2.2 + 1) :=
    combineP hB0q (isPolyTime_const 1) isPolyTime_addNat
  have hBlank : IsPolyTime (fun q : γ =>
      if decide (q.2 = 0) then q.1.1.1.2.2 + 1 else q.1.1.1.2.2) :=
    isPolyTime_ite
      (combineP hA (isPolyTime_const 0) isPolyTime_eqNat)
      hWTq hB0q
  have hCellBody : IsPolyTime (fun q : γ =>
      if decide (q.1.1.2 = 0) && decide (q.1.1.1.2.1.length ≤ q.1.2) then
        let pos := q.1.2 - q.1.1.1.2.1.length
        if decide (pos + 1 ≤ q.1.1.1.1.2.length) then
          let sym := if q.1.1.1.1.2[pos]?.getD false then 2 else 1
          if decide (q.2 = sym) then q.1.1.1.2.2 + 1 else q.1.1.1.2.2
        else if decide (pos + 1 ≤ q.1.1.1.1.2.length + q.1.1.1.1.1.length) then
          let idx := pos - q.1.1.1.1.2.length
          if decide (q.2 = 1) then q.1.1.1.2.2 + 2 + idx
          else if decide (q.2 = 2) then idx
          else q.1.1.1.2.2
        else
          if decide (q.2 = 0) then q.1.1.1.2.2 + 1 else q.1.1.1.2.2
      else
        if decide (q.2 = 0) then q.1.1.1.2.2 + 1 else q.1.1.1.2.2) :=
    isPolyTime_ite
      (combineP (combineP hI (isPolyTime_const 0) isPolyTime_eqNat)
        (combineP (isPolyTime_comp hP hT) hP0 isPolyTime_leNat) isPolyTime_and)
      (isPolyTime_ite
        (combineP hPos1 (isPolyTime_comp hP hPrefLen) isPolyTime_leNat)
        (isPolyTime_ite (combineP hA hSym isPolyTime_eqNat) hWTq hB0q)
        (isPolyTime_ite
          (combineP hPos1 (combineP (isPolyTime_comp hP hPrefLen) (isPolyTime_comp hP hN) isPolyTime_addNat) isPolyTime_leNat)
          (isPolyTime_ite (combineP hA (isPolyTime_const 1) isPolyTime_eqNat)
            (combineP (combineP hB0q (isPolyTime_const 2) isPolyTime_addNat) hIdx isPolyTime_addNat)
            (isPolyTime_ite (combineP hA (isPolyTime_const 2) isPolyTime_eqNat) hIdx hB0q))
          hBlank))
      hBlank
  have hWCell : IsPolyTime (fun p : α =>
      (List.range K).flatMap (fun i =>
        (List.range (2 * p.2.1.length + 1)).flatMap (fun p0 =>
          (List.range A).map (fun a =>
            if decide (i = 0) && decide (p.2.1.length ≤ p0) then
              let pos := p0 - p.2.1.length
              if decide (pos + 1 ≤ p.1.2.length) then
                let sym := if p.1.2[pos]?.getD false then 2 else 1
                if decide (a = sym) then p.2.2 + 1 else p.2.2
              else if decide (pos + 1 ≤ p.1.2.length + p.1.1.length) then
                let idx := pos - p.1.2.length
                if decide (a = 1) then p.2.2 + 2 + idx
                else if decide (a = 2) then idx
                else p.2.2
              else
                if decide (a = 0) then p.2.2 + 1 else p.2.2
            else
              if decide (a = 0) then p.2.2 + 1 else p.2.2)))) :=
    isPolyTime_flatMapCtx (isPolyTime_const (List.range K))
      (isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst hRangeW)
        (isPolyTime_mapCtx (isPolyTime_const (List.range A)) hCellBody))
  exact isPolyTime_pair
    (isPolyTime_pair (isPolyTime_pair hB0 (isPolyTime_pair hB0 hB0)) hWQ)
    (isPolyTime_pair hWHead hWCell)

lemma isPolyTime_clNextLayer (M : TM) (E : ℕ) :
    IsPolyTime (fun p : List Bool × ℕ => clNextLayer M E (2 * p.1.length + 1) p.2) := by
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let cOr := 3 + S + K * A + 3 * K
  have hW : IsPolyTime (fun p : List Bool × ℕ => 2 * p.1.length + 1) :=
    combineP (combineP (isPolyTime_const 2) (isPolyTime_comp isPolyTime_fst isPolyTime_listLength) isPolyTime_mulNat)
      (isPolyTime_const 1) isPolyTime_addNat
  have hRangeW : IsPolyTime (fun p : List Bool × ℕ => List.range (2 * p.1.length + 1)) :=
    isPolyTime_comp (f := fun p : List Bool × ℕ => p.1) (g := fun fuel : List Bool => List.range (2 * fuel.length + 1))
      isPolyTime_fst isPolyTime_range2T1
  have hB4 : IsPolyTime (fun p : List Bool × ℕ =>
      p.2 + 3 + K * A * (2 * (2 * p.1.length + 1) + 1) + E * (K + 3) + cOr * (E + 1)) :=
    combineP
      (combineP
        (combineP (combineP isPolyTime_snd (isPolyTime_const 3) isPolyTime_addNat)
          (combineP (isPolyTime_const (K * A))
            (combineP (combineP (isPolyTime_const 2) hW isPolyTime_mulNat) (isPolyTime_const 1) isPolyTime_addNat)
            isPolyTime_mulNat)
          isPolyTime_addNat)
        (isPolyTime_const (E * (K + 3))) isPolyTime_addNat)
      (isPolyTime_const (cOr * (E + 1))) isPolyTime_addNat
  have hB5 : IsPolyTime (fun p : List Bool × ℕ =>
      (p.2 + 3 + K * A * (2 * (2 * p.1.length + 1) + 1) + E * (K + 3) + cOr * (E + 1)) + (7 + 2 * S)) :=
    combineP hB4 (isPolyTime_const (7 + 2 * S)) isPolyTime_addNat
  have hB6 : IsPolyTime (fun p : List Bool × ℕ =>
      (p.2 + 3 + K * A * (2 * (2 * p.1.length + 1) + 1) + E * (K + 3) + cOr * (E + 1)) + (7 + 2 * S) +
        K * (2 * p.1.length + 1) * 7) :=
    combineP hB5
      (combineP (combineP (isPolyTime_const K) hW isPolyTime_mulNat) (isPolyTime_const 7) isPolyTime_mulNat)
      isPolyTime_addNat
  have hWQ : IsPolyTime (fun p : List Bool × ℕ =>
      let b4 := p.2 + 3 + K * A * (2 * (2 * p.1.length + 1) + 1) + E * (K + 3) + cOr * (E + 1)
      (List.range S).map (fun q' => b4 + 7 + 2 * q' + 1)) :=
    isPolyTime_mapCtx (isPolyTime_const (List.range S))
      (combineP
        (combineP (combineP (isPolyTime_comp isPolyTime_fst hB4) (isPolyTime_const 7) isPolyTime_addNat)
          (combineP (isPolyTime_const 2) isPolyTime_snd isPolyTime_mulNat) isPolyTime_addNat)
        (isPolyTime_const 1) isPolyTime_addNat)
  have hWH : IsPolyTime (fun p : List Bool × ℕ =>
      let W := 2 * p.1.length + 1
      let b5 := p.2 + 3 + K * A * (2 * W + 1) + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S)
      (List.range K).flatMap (fun i =>
        (List.range W).map (fun pos => b5 + (i * W + pos) * 7 + 6))) :=
    isPolyTime_flatMapCtx (isPolyTime_const (List.range K))
      (isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst hRangeW)
        (combineP
          (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hB5)
            (combineP
              (combineP
                (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
                  (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hW) isPolyTime_mulNat)
                isPolyTime_snd isPolyTime_addNat)
              (isPolyTime_const 7) isPolyTime_mulNat)
            isPolyTime_addNat)
          (isPolyTime_const 6) isPolyTime_addNat))
  have hWC : IsPolyTime (fun p : List Bool × ℕ =>
      let W := 2 * p.1.length + 1
      let b6 := p.2 + 3 + K * A * (2 * W + 1) + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S) + K * W * 7
      (List.range K).flatMap (fun i =>
        (List.range W).flatMap (fun pos =>
          (List.range A).map (fun a => b6 + (i * W + pos) * (3 + 3 * A) + 3 + 3 * a + 2)))) := by
    let γ := (((List Bool × ℕ) × ℕ) × ℕ) × ℕ
    have hP : IsPolyTime (fun q : γ => q.1.1.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
    have hI : IsPolyTime (fun q : γ => q.1.1.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
    have hPos : IsPolyTime (fun q : γ => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hA : IsPolyTime (fun q : γ => q.2) := isPolyTime_snd
    exact isPolyTime_flatMapCtx (isPolyTime_const (List.range K))
      (isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst hRangeW)
        (isPolyTime_mapCtx (isPolyTime_const (List.range A))
          (combineP
            (combineP
              (combineP
                (combineP (isPolyTime_comp hP hB6)
                  (combineP
                    (combineP (combineP hI (isPolyTime_comp hP hW) isPolyTime_mulNat) hPos isPolyTime_addNat)
                    (isPolyTime_const (3 + 3 * A)) isPolyTime_mulNat)
                  isPolyTime_addNat)
                (isPolyTime_const 3) isPolyTime_addNat)
              (combineP (isPolyTime_const 3) hA isPolyTime_mulNat) isPolyTime_addNat)
            (isPolyTime_const 2) isPolyTime_addNat)))
  exact isPolyTime_pair
    (isPolyTime_pair
      (isPolyTime_pair hB4
        (isPolyTime_pair (combineP hB4 (isPolyTime_const 2) isPolyTime_addNat)
          (combineP hB4 (isPolyTime_const 6) isPolyTime_addNat)))
      hWQ)
    (isPolyTime_pair hWH hWC)

lemma isPolyTime_clStepGates (M : TM) (entries : List CLEntry) :
    IsPolyTime (fun p : (List Bool × ℕ) × Layer =>
      clStepGates M entries (2 * p.1.1.length + 1) p.1.2 p.2) := by
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let E := entries.length
  let cOr := 3 + S + K * A + 3 * K
  let α := (List Bool × ℕ) × Layer
  have hFuel : IsPolyTime (fun p : α => p.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hB0 : IsPolyTime (fun p : α => p.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hL : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
  have hL_H : IsPolyTime (fun p : α => p.2.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hL isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hL_Has : IsPolyTime (fun p : α => p.2.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hL isPolyTime_fst) isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hL_First : IsPolyTime (fun p : α => p.2.1.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hL isPolyTime_fst) isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
  have hL_Q : IsPolyTime (fun p : α => p.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp hL isPolyTime_fst) isPolyTime_snd
  have hL_Hd : IsPolyTime (fun p : α => p.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp hL isPolyTime_snd) isPolyTime_fst
  have hL_Cl : IsPolyTime (fun p : α => p.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp hL isPolyTime_snd) isPolyTime_snd
  have hW : IsPolyTime (fun p : α => 2 * p.1.1.length + 1) :=
    combineP (combineP (isPolyTime_const 2) (isPolyTime_comp hFuel isPolyTime_listLength) isPolyTime_mulNat)
      (isPolyTime_const 1) isPolyTime_addNat
  have h2W1 : IsPolyTime (fun p : α => 2 * (2 * p.1.1.length + 1) + 1) :=
    combineP (combineP (isPolyTime_const 2) hW isPolyTime_mulNat) (isPolyTime_const 1) isPolyTime_addNat
  have hRangeW : IsPolyTime (fun p : α => List.range (2 * p.1.1.length + 1)) :=
    isPolyTime_comp (f := fun p : α => p.1.1) (g := fun fuel : List Bool => List.range (2 * fuel.length + 1))
      hFuel isPolyTime_range2T1
  have hB1 : IsPolyTime (fun p : α => p.1.2 + 3) :=
    combineP hB0 (isPolyTime_const 3) isPolyTime_addNat
  have hB2 : IsPolyTime (fun p : α => p.1.2 + 3 + K * A * (2 * (2 * p.1.1.length + 1) + 1)) :=
    combineP hB1 (combineP (isPolyTime_const (K * A)) h2W1 isPolyTime_mulNat) isPolyTime_addNat
  have hB3 : IsPolyTime (fun p : α => p.1.2 + 3 + K * A * (2 * (2 * p.1.1.length + 1) + 1) + E * (K + 3)) :=
    combineP hB2 (isPolyTime_const (E * (K + 3))) isPolyTime_addNat
  have hB4 : IsPolyTime (fun p : α =>
      p.1.2 + 3 + K * A * (2 * (2 * p.1.1.length + 1) + 1) + E * (K + 3) + cOr * (E + 1)) :=
    combineP hB3 (isPolyTime_const (cOr * (E + 1))) isPolyTime_addNat
  have hB5 : IsPolyTime (fun p : α =>
      p.1.2 + 3 + K * A * (2 * (2 * p.1.1.length + 1) + 1) + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S)) :=
    combineP hB4 (isPolyTime_const (7 + 2 * S)) isPolyTime_addNat
  have hB6 : IsPolyTime (fun p : α =>
      p.1.2 + 3 + K * A * (2 * (2 * p.1.1.length + 1) + 1) + E * (K + 3) + cOr * (E + 1) +
        (7 + 2 * S) + K * (2 * p.1.1.length + 1) * 7) :=
    combineP hB5
      (combineP (combineP (isPolyTime_const K) hW isPolyTime_mulNat) (isPolyTime_const 7) isPolyTime_mulNat)
      isPolyTime_addNat
  -- Batch 0
  have hG0 : IsPolyTime (fun p : α => [gF, gT, gNot p.2.1.1.1]) :=
    combineP (isPolyTime_const gF)
      (combineP (isPolyTime_const gT)
        (isPolyTime_comp (isPolyTime_comp hL_H isPolyTime_gNot) isPolyTime_singleton) isPolyTime_cons)
      isPolyTime_cons
  -- Batch 1
  have hG1 : IsPolyTime (fun p : α =>
      (List.range (K * A)).flatMap (clReadBlock (2 * p.1.1.length + 1) p.2 A (p.1.2 + 3))) := by
    let β := α × ℕ
    have hIA : IsPolyTime (fun q : β => q.2) := isPolyTime_snd
    have hBase : IsPolyTime (fun q : β => (q.1.1.2 + 3) + q.2 * (2 * (2 * q.1.1.1.length + 1) + 1)) :=
      combineP (isPolyTime_comp isPolyTime_fst hB1)
        (combineP hIA (isPolyTime_comp isPolyTime_fst h2W1) isPolyTime_mulNat) isPolyTime_addNat
    have hAnds : IsPolyTime (fun q : β =>
        let W := 2 * q.1.1.1.length + 1
        (List.range W).map (fun pos =>
          gAnd (q.1.2.2.1[q.2 / A * W + pos]?.getD 0) (q.1.2.2.2[(q.2 / A * W + pos) * A + q.2 % A]?.getD 0))) := by
      let γ := β × ℕ
      have hIdx : IsPolyTime (fun r : γ =>
          r.1.2 / A * (2 * r.1.1.1.1.length + 1) + r.2) :=
        combineP
          (combineP (combineP (isPolyTime_comp isPolyTime_fst hIA) (isPolyTime_const A) isPolyTime_divNat)
            (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hW) isPolyTime_mulNat)
          isPolyTime_snd isPolyTime_addNat
      have hCIdx : IsPolyTime (fun r : γ =>
          (r.1.2 / A * (2 * r.1.1.1.1.length + 1) + r.2) * A + r.1.2 % A) :=
        combineP (combineP hIdx (isPolyTime_const A) isPolyTime_mulNat)
          (combineP (isPolyTime_comp isPolyTime_fst hIA) (isPolyTime_const A) isPolyTime_modNat) isPolyTime_addNat
      exact isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst hRangeW)
        (combineP
          (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hL_Hd) hIdx (isPolyTime_listGetD 0))
          (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hL_Cl) hCIdx (isPolyTime_listGetD 0))
          isPolyTime_gAnd)
    have hOrC : IsPolyTime (fun q : β =>
        let W := 2 * q.1.1.1.length + 1
        let b := (q.1.1.2 + 3) + q.2 * (2 * W + 1)
        orChainGates (b + W) ((List.range W).map (fun pos => b + pos))) :=
      combineP
        (combineP hBase (isPolyTime_comp isPolyTime_fst hW) isPolyTime_addNat)
        (isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst hRangeW)
          (combineP (isPolyTime_comp isPolyTime_fst hBase) isPolyTime_snd isPolyTime_addNat))
        isPolyTime_orChainGates
    exact isPolyTime_flatMapCtx (isPolyTime_const (List.range (K * A)))
      (combineP hAnds hOrC isPolyTime_append)
  -- Batch 2
  have hG2 : IsPolyTime (fun p : α =>
      let W := 2 * p.1.1.length + 1
      let b1 := p.1.2 + 3
      let b2 := b1 + K * A * (2 * W + 1)
      (List.range E).flatMap (fun e =>
        let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        let inWires := (p.1.2 + 2) :: (p.2.1.2[ent.1.1.1]?.getD 0) ::
          (List.range K).map (fun i => b1 + (i * A + ent.1.1.2[i]?.getD 0) * (2 * W + 1) + 2 * W)
        andChainGates (b2 + e * (K + 3)) inWires)) := by
    let β := α × ℕ
    have hEnt : IsPolyTime (fun q : β =>
        entries[q.2]?.getD (((0, []), (true, 0)), (([], []), (false, false)))) :=
      combineP (isPolyTime_const entries) isPolyTime_snd
        (isPolyTime_listGetD (((0, []), (true, 0)), (([], []), (false, false))))
    have hEntQ : IsPolyTime (fun q : β => (entries[q.2]?.getD (((0, []), (true, 0)), (([], []), (false, false)))).1.1.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hEnt isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
    have hEntS : IsPolyTime (fun q : β => (entries[q.2]?.getD (((0, []), (true, 0)), (([], []), (false, false)))).1.1.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hEnt isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
    have hReads : IsPolyTime (fun q : β =>
        let W := 2 * q.1.1.1.length + 1
        let b1 := q.1.1.2 + 3
        let ent := entries[q.2]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        (List.range K).map (fun i => b1 + (i * A + ent.1.1.2[i]?.getD 0) * (2 * W + 1) + 2 * W)) :=
      isPolyTime_mapCtx (isPolyTime_const (List.range K))
        (combineP
          (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hB1)
            (combineP
              (combineP (combineP isPolyTime_snd (isPolyTime_const A) isPolyTime_mulNat)
                (combineP (isPolyTime_comp isPolyTime_fst hEntS) isPolyTime_snd (isPolyTime_listGetD 0)) isPolyTime_addNat)
              (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) h2W1) isPolyTime_mulNat)
            isPolyTime_addNat)
          (combineP (isPolyTime_const 2) (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hW) isPolyTime_mulNat)
          isPolyTime_addNat)
    have hInW : IsPolyTime (fun q : β =>
        let W := 2 * q.1.1.1.length + 1
        let b1 := q.1.1.2 + 3
        let ent := entries[q.2]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
        (q.1.1.2 + 2) :: (q.1.2.1.2[ent.1.1.1]?.getD 0) ::
          (List.range K).map (fun i => b1 + (i * A + ent.1.1.2[i]?.getD 0) * (2 * W + 1) + 2 * W)) :=
      combineP
        (combineP (isPolyTime_comp isPolyTime_fst hB0) (isPolyTime_const 2) isPolyTime_addNat)
        (combineP
          (combineP (isPolyTime_comp isPolyTime_fst hL_Q) hEntQ (isPolyTime_listGetD 0))
          hReads isPolyTime_cons)
        isPolyTime_cons
    exact isPolyTime_flatMapCtx (isPolyTime_const (List.range E))
      (combineP
        (combineP (isPolyTime_comp isPolyTime_fst hB2)
          (combineP isPolyTime_snd (isPolyTime_const (K + 3)) isPolyTime_mulNat) isPolyTime_addNat)
        hInW isPolyTime_andChainGates)
  -- Helper for Batch 3: given `slot : α → ℕ` and `pred : α × CLEntry → Bool` both polytime
  have hOrPredP : ∀ {δ : Type} [BitstringEncoding δ] (proj : δ → α)
      (hproj : IsPolyTime proj) (slot : δ → ℕ) (hslot : IsPolyTime slot)
      (pred : δ × CLEntry → Bool) (hpred : IsPolyTime pred),
      IsPolyTime (fun d : δ =>
        let p := proj d
        let W := 2 * p.1.1.length + 1
        let b2 := p.1.2 + 3 + K * A * (2 * W + 1)
        let b3 := b2 + E * (K + 3)
        orChainGates (b3 + slot d * (E + 1))
          ((List.range E).map (fun e =>
            let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
            if pred (d, ent) then b2 + e * (K + 3) + (K + 2) else p.1.2))) := by
    intro δ _ proj hproj slot hslot pred hpred
    have hEnt : IsPolyTime (fun q : δ × ℕ =>
        entries[q.2]?.getD (((0, []), (true, 0)), (([], []), (false, false)))) :=
      combineP (isPolyTime_const entries) isPolyTime_snd
        (isPolyTime_listGetD (((0, []), (true, 0)), (([], []), (false, false))))
    have hFireE : IsPolyTime (fun q : δ × ℕ =>
        let p := proj q.1
        (p.1.2 + 3 + K * A * (2 * (2 * p.1.1.length + 1) + 1)) + q.2 * (K + 3) + (K + 2)) :=
      combineP
        (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hproj) hB2)
          (combineP isPolyTime_snd (isPolyTime_const (K + 3)) isPolyTime_mulNat) isPolyTime_addNat)
        (isPolyTime_const (K + 2)) isPolyTime_addNat
    exact combineP
      (combineP (isPolyTime_comp hproj hB3)
        (combineP hslot (isPolyTime_const (E + 1)) isPolyTime_mulNat) isPolyTime_addNat)
      (isPolyTime_mapCtx (isPolyTime_const (List.range E))
        (isPolyTime_ite
          (isPolyTime_comp (isPolyTime_pair isPolyTime_fst hEnt) hpred)
          hFireE (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hproj) hB0)))
      isPolyTime_orChainGates
  -- Batch 3
  have hEntHalt : IsPolyTime (fun e : CLEntry => e.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hEntNotH : IsPolyTime (fun e : CLEntry => !e.1.2.1) :=
    isPolyTime_comp hEntHalt isPolyTime_not
  have hG3_0 := hOrPredP id isPolyTime_id (fun _ => 0) (isPolyTime_const 0)
    (fun q : α × CLEntry => q.2.1.2.1)
    (isPolyTime_comp (f := fun q : α × CLEntry => q.2) (g := fun e : CLEntry => e.1.2.1)
      isPolyTime_snd hEntHalt)
  have hG3_1 := hOrPredP id isPolyTime_id (fun _ => 1) (isPolyTime_const 1)
    (fun q : α × CLEntry => !q.2.1.2.1 && q.2.2.2.1)
    (combineP (isPolyTime_comp isPolyTime_snd hEntNotH)
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd) isPolyTime_fst)
      isPolyTime_and)
  have hG3_2 := hOrPredP id isPolyTime_id (fun _ => 2) (isPolyTime_const 2)
    (fun q : α × CLEntry => !q.2.1.2.1 && q.2.2.2.2)
    (combineP (isPolyTime_comp isPolyTime_snd hEntNotH)
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd) isPolyTime_snd)
      isPolyTime_and)
  have hG3_q : IsPolyTime (fun p : α =>
      let W := 2 * p.1.1.length + 1
      let b2 := p.1.2 + 3 + K * A * (2 * W + 1)
      let b3 := b2 + E * (K + 3)
      (List.range S).flatMap (fun q' =>
        orChainGates (b3 + (3 + q') * (E + 1))
          ((List.range E).map (fun e =>
            let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
            if !ent.1.2.1 && decide (ent.1.2.2 = q') then b2 + e * (K + 3) + (K + 2) else p.1.2)))) :=
    isPolyTime_flatMapCtx (isPolyTime_const (List.range S))
      (hOrPredP Prod.fst isPolyTime_fst
        (fun q : α × ℕ => 3 + q.2) (combineP (isPolyTime_const 3) isPolyTime_snd isPolyTime_addNat)
        (fun r : (α × ℕ) × CLEntry => !r.2.1.2.1 && decide (r.2.1.2.2 = r.1.2))
        (combineP (isPolyTime_comp isPolyTime_snd hEntNotH)
          (combineP
            (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_snd) isPolyTime_snd)
            (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_eqNat)
          isPolyTime_and))
  have hG3_w : IsPolyTime (fun p : α =>
      let W := 2 * p.1.1.length + 1
      let b2 := p.1.2 + 3 + K * A * (2 * W + 1)
      let b3 := b2 + E * (K + 3)
      (List.range K).flatMap (fun i =>
        (List.range A).flatMap (fun a =>
          orChainGates (b3 + (3 + S + i * A + a) * (E + 1))
            ((List.range E).map (fun e =>
              let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
              if !ent.1.2.1 && decide (ent.2.1.1[i]?.getD 0 = a) then b2 + e * (K + 3) + (K + 2) else p.1.2))))) :=
    isPolyTime_flatMapCtx (isPolyTime_const (List.range K))
      (isPolyTime_flatMapCtx (isPolyTime_const (List.range A))
        (hOrPredP (fun q : (α × ℕ) × ℕ => q.1.1) (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
          (fun q : (α × ℕ) × ℕ => 3 + S + q.1.2 * A + q.2)
          (combineP
            (combineP (isPolyTime_const (3 + S))
              (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) (isPolyTime_const A) isPolyTime_mulNat)
              isPolyTime_addNat)
            isPolyTime_snd isPolyTime_addNat)
          (fun r : ((α × ℕ) × ℕ) × CLEntry => !r.2.1.2.1 && decide (r.2.2.1.1[r.1.1.2]?.getD 0 = r.1.2))
          (combineP (isPolyTime_comp isPolyTime_snd hEntNotH)
            (combineP
              (combineP
                (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst) isPolyTime_fst)
                (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) (isPolyTime_listGetD 0))
              (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_eqNat)
            isPolyTime_and)))
  have hG3_m : IsPolyTime (fun p : α =>
      let W := 2 * p.1.1.length + 1
      let b2 := p.1.2 + 3 + K * A * (2 * W + 1)
      let b3 := b2 + E * (K + 3)
      (List.range K).flatMap (fun i =>
        (List.range 3).flatMap (fun d =>
          orChainGates (b3 + (3 + S + K * A + i * 3 + d) * (E + 1))
            ((List.range E).map (fun e =>
              let ent := entries[e]?.getD (((0, []), (true, 0)), (([], []), (false, false)))
              if !ent.1.2.1 && decide (ent.2.1.2[i]?.getD 0 = d) then b2 + e * (K + 3) + (K + 2) else p.1.2))))) :=
    isPolyTime_flatMapCtx (isPolyTime_const (List.range K))
      (isPolyTime_flatMapCtx (isPolyTime_const (List.range 3))
        (hOrPredP (fun q : (α × ℕ) × ℕ => q.1.1) (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
          (fun q : (α × ℕ) × ℕ => 3 + S + K * A + q.1.2 * 3 + q.2)
          (combineP
            (combineP (isPolyTime_const (3 + S + K * A))
              (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) (isPolyTime_const 3) isPolyTime_mulNat)
              isPolyTime_addNat)
            isPolyTime_snd isPolyTime_addNat)
          (fun r : ((α × ℕ) × ℕ) × CLEntry => !r.2.1.2.1 && decide (r.2.2.1.2[r.1.1.2]?.getD 0 = r.1.2))
          (combineP (isPolyTime_comp isPolyTime_snd hEntNotH)
            (combineP
              (combineP
                (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst) isPolyTime_snd)
                (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) (isPolyTime_listGetD 0))
              (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_eqNat)
            isPolyTime_and)))
  have hG3 := combineP (combineP (combineP (combineP (combineP hG3_0 hG3_1 isPolyTime_append)
    hG3_2 isPolyTime_append) hG3_q isPolyTime_append) hG3_w isPolyTime_append) hG3_m isPolyTime_append
  -- Batch 4
  have hNowH : IsPolyTime (fun p : α =>
      (p.1.2 + 3 + K * A * (2 * (2 * p.1.1.length + 1) + 1) + E * (K + 3)) + E) :=
    combineP hB3 (isPolyTime_const E) isPolyTime_addNat
  have hEm0 : IsPolyTime (fun p : α =>
      (p.1.2 + 3 + K * A * (2 * (2 * p.1.1.length + 1) + 1) + E * (K + 3)) + (E + 1) + E) :=
    combineP (combineP hB3 (isPolyTime_const (E + 1)) isPolyTime_addNat) (isPolyTime_const E) isPolyTime_addNat
  have hEm1 : IsPolyTime (fun p : α =>
      (p.1.2 + 3 + K * A * (2 * (2 * p.1.1.length + 1) + 1) + E * (K + 3)) + 2 * (E + 1) + E) :=
    combineP (combineP hB3 (isPolyTime_const (2 * (E + 1))) isPolyTime_addNat) (isPolyTime_const E) isPolyTime_addNat
  have hG4_h : IsPolyTime (fun p : α =>
      let W := 2 * p.1.1.length + 1
      let b3 := p.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3)
      let b4 := b3 + cOr * (E + 1)
      [gOr p.2.1.1.1 (b3 + E),
       gOr (b3 + (E + 1) + E) (b3 + 2 * (E + 1) + E),
       gOr p.2.1.1.2.1 (b4 + 1),
       gAnd p.2.1.1.2.1 p.2.1.1.2.2,
       gNot p.2.1.1.2.1,
       gAnd (b4 + 4) (b3 + 2 * (E + 1) + E),
       gOr (b4 + 3) (b4 + 5)]) :=
    combineP (combineP hL_H hNowH isPolyTime_gOr)
      (combineP (combineP hEm0 hEm1 isPolyTime_gOr)
        (combineP (combineP hL_Has (combineP hB4 (isPolyTime_const 1) isPolyTime_addNat) isPolyTime_gOr)
          (combineP (combineP hL_Has hL_First isPolyTime_gAnd)
            (combineP (isPolyTime_comp hL_Has isPolyTime_gNot)
              (combineP (combineP (combineP hB4 (isPolyTime_const 4) isPolyTime_addNat) hEm1 isPolyTime_gAnd)
                (isPolyTime_comp
                  (combineP (combineP hB4 (isPolyTime_const 3) isPolyTime_addNat)
                    (combineP hB4 (isPolyTime_const 5) isPolyTime_addNat) isPolyTime_gOr)
                  isPolyTime_singleton) isPolyTime_cons)
              isPolyTime_cons) isPolyTime_cons) isPolyTime_cons) isPolyTime_cons) isPolyTime_cons
  have hG4_q : IsPolyTime (fun p : α =>
      let W := 2 * p.1.1.length + 1
      let b3 := p.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3)
      let b4 := b3 + cOr * (E + 1)
      (List.range S).flatMap (fun q' =>
        [gAnd p.2.1.1.1 (p.2.1.2[q']?.getD 0), gOr (b4 + 7 + 2 * q') (b3 + (3 + q') * (E + 1) + E)])) :=
    isPolyTime_flatMapCtx (isPolyTime_const (List.range S))
      (combineP
        (combineP (isPolyTime_comp isPolyTime_fst hL_H)
          (combineP (isPolyTime_comp isPolyTime_fst hL_Q) isPolyTime_snd (isPolyTime_listGetD 0)) isPolyTime_gAnd)
        (isPolyTime_comp
          (combineP
            (combineP (combineP (isPolyTime_comp isPolyTime_fst hB4) (isPolyTime_const 7) isPolyTime_addNat)
              (combineP (isPolyTime_const 2) isPolyTime_snd isPolyTime_mulNat) isPolyTime_addNat)
            (combineP
              (combineP (isPolyTime_comp isPolyTime_fst hB3)
                (combineP (combineP (isPolyTime_const 3) isPolyTime_snd isPolyTime_addNat)
                  (isPolyTime_const (E + 1)) isPolyTime_mulNat) isPolyTime_addNat)
              (isPolyTime_const E) isPolyTime_addNat)
            isPolyTime_gOr)
          isPolyTime_singleton)
        isPolyTime_cons)
  have hG4 := combineP hG4_h hG4_q isPolyTime_append
  -- Batch 5
  have hG5 : IsPolyTime (fun p : α =>
      let W := 2 * p.1.1.length + 1
      let b3 := p.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3)
      let b5 := b3 + cOr * (E + 1) + (7 + 2 * S)
      (List.range K).flatMap (fun i =>
        (List.range W).flatMap (fun pos =>
          let bh := b5 + (i * W + pos) * 7
          let hcur := p.2.2.1[i * W + pos]?.getD 0
          let gLeft := if decide (pos + 1 + 1 ≤ W) then
            gAnd (p.2.2.1[i * W + (pos + 1)]?.getD 0) (b3 + (3 + S + K * A + i * 3 + 0) * (E + 1) + E) else gF
          let gRight := if decide (1 ≤ pos) then
            gAnd (p.2.2.1[i * W + (pos - 1)]?.getD 0) (b3 + (3 + S + K * A + i * 3 + 2) * (E + 1) + E) else gF
          [gAnd p.2.1.1.1 hcur,
           gAnd hcur (b3 + (3 + S + K * A + i * 3 + 1) * (E + 1) + E),
           gLeft, gRight, gOr bh (bh + 1), gOr (bh + 2) (bh + 3), gOr (bh + 4) (bh + 5)]))) := by
    let γ := (α × ℕ) × ℕ
    have hP : IsPolyTime (fun q : γ => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hI : IsPolyTime (fun q : γ => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hPos : IsPolyTime (fun q : γ => q.2) := isPolyTime_snd
    have hIW : IsPolyTime (fun q : γ => q.1.2 * (2 * q.1.1.1.1.length + 1)) :=
      combineP hI (isPolyTime_comp hP hW) isPolyTime_mulNat
    have hBH : IsPolyTime (fun q : γ =>
        let W := 2 * q.1.1.1.1.length + 1
        let b5 := q.1.1.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S)
        b5 + (q.1.2 * W + q.2) * 7) :=
      combineP (isPolyTime_comp hP hB5)
        (combineP (combineP hIW hPos isPolyTime_addNat) (isPolyTime_const 7) isPolyTime_mulNat) isPolyTime_addNat
    have hHCur : IsPolyTime (fun q : γ => q.1.1.2.2.1[q.1.2 * (2 * q.1.1.1.1.length + 1) + q.2]?.getD 0) :=
      combineP (isPolyTime_comp hP hL_Hd) (combineP hIW hPos isPolyTime_addNat) (isPolyTime_listGetD 0)
    have hMv : ∀ d : ℕ, IsPolyTime (fun q : γ =>
        let b3 := q.1.1.1.2 + 3 + K * A * (2 * (2 * q.1.1.1.1.length + 1) + 1) + E * (K + 3)
        b3 + (3 + S + K * A + q.1.2 * 3 + d) * (E + 1) + E) := fun d =>
      combineP
        (combineP (isPolyTime_comp hP hB3)
          (combineP
            (combineP (combineP (isPolyTime_const (3 + S + K * A))
              (combineP hI (isPolyTime_const 3) isPolyTime_mulNat) isPolyTime_addNat)
              (isPolyTime_const d) isPolyTime_addNat)
            (isPolyTime_const (E + 1)) isPolyTime_mulNat) isPolyTime_addNat)
        (isPolyTime_const E) isPolyTime_addNat
    have hGL : IsPolyTime (fun q : γ =>
        let W := 2 * q.1.1.1.1.length + 1
        let b3 := q.1.1.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3)
        if decide (q.2 + 1 + 1 ≤ W) then
          gAnd (q.1.1.2.2.1[q.1.2 * W + (q.2 + 1)]?.getD 0) (b3 + (3 + S + K * A + q.1.2 * 3 + 0) * (E + 1) + E)
        else gF) :=
      isPolyTime_ite
        (combineP (combineP (combineP hPos (isPolyTime_const 1) isPolyTime_addNat) (isPolyTime_const 1) isPolyTime_addNat)
          (isPolyTime_comp hP hW) isPolyTime_leNat)
        (combineP
          (combineP (isPolyTime_comp hP hL_Hd)
            (combineP hIW (combineP hPos (isPolyTime_const 1) isPolyTime_addNat) isPolyTime_addNat)
            (isPolyTime_listGetD 0))
          (hMv 0) isPolyTime_gAnd)
        (isPolyTime_const gF)
    have hGR : IsPolyTime (fun q : γ =>
        let W := 2 * q.1.1.1.1.length + 1
        let b3 := q.1.1.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3)
        if decide (1 ≤ q.2) then
          gAnd (q.1.1.2.2.1[q.1.2 * W + (q.2 - 1)]?.getD 0) (b3 + (3 + S + K * A + q.1.2 * 3 + 2) * (E + 1) + E)
        else gF) :=
      isPolyTime_ite
        (combineP (isPolyTime_const 1) hPos isPolyTime_leNat)
        (combineP
          (combineP (isPolyTime_comp hP hL_Hd)
            (combineP hIW (combineP hPos (isPolyTime_const 1) isPolyTime_subNat) isPolyTime_addNat)
            (isPolyTime_listGetD 0))
          (hMv 2) isPolyTime_gAnd)
        (isPolyTime_const gF)
    exact isPolyTime_flatMapCtx (isPolyTime_const (List.range K))
      (isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst hRangeW)
        (combineP (combineP (isPolyTime_comp hP hL_H) hHCur isPolyTime_gAnd)
          (combineP (combineP hHCur (hMv 1) isPolyTime_gAnd)
            (combineP hGL
              (combineP hGR
                (combineP (combineP hBH (combineP hBH (isPolyTime_const 1) isPolyTime_addNat) isPolyTime_gOr)
                  (combineP
                    (combineP (combineP hBH (isPolyTime_const 2) isPolyTime_addNat)
                      (combineP hBH (isPolyTime_const 3) isPolyTime_addNat) isPolyTime_gOr)
                    (isPolyTime_comp
                      (combineP (combineP hBH (isPolyTime_const 4) isPolyTime_addNat)
                        (combineP hBH (isPolyTime_const 5) isPolyTime_addNat) isPolyTime_gOr)
                      isPolyTime_singleton) isPolyTime_cons)
                  isPolyTime_cons) isPolyTime_cons) isPolyTime_cons) isPolyTime_cons) isPolyTime_cons))
  -- Batch 6
  have hG6 : IsPolyTime (fun p : α =>
      let W := 2 * p.1.1.length + 1
      let b3 := p.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3)
      let b6 := b3 + cOr * (E + 1) + (7 + 2 * S) + K * W * 7
      (List.range K).flatMap (fun i =>
        (List.range W).flatMap (fun pos =>
          let bc := b6 + (i * W + pos) * (3 + 3 * A)
          let hcur := p.2.2.1[i * W + pos]?.getD 0
          [gNot hcur, gOr p.2.1.1.1 bc, gAnd hcur (p.1.2 + 2)] ++
            (List.range A).flatMap (fun a =>
              let ba := bc + 3 + 3 * a
              [gAnd (bc + 2) (b3 + (3 + S + i * A + a) * (E + 1) + E),
               gAnd (bc + 1) (p.2.2.2[(i * W + pos) * A + a]?.getD 0),
               gOr ba (ba + 1)])))) := by
    let γ := (α × ℕ) × ℕ
    have hP : IsPolyTime (fun q : γ => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hI : IsPolyTime (fun q : γ => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hPos : IsPolyTime (fun q : γ => q.2) := isPolyTime_snd
    have hIWPos : IsPolyTime (fun q : γ => q.1.2 * (2 * q.1.1.1.1.length + 1) + q.2) :=
      combineP (combineP hI (isPolyTime_comp hP hW) isPolyTime_mulNat) hPos isPolyTime_addNat
    have hBC : IsPolyTime (fun q : γ =>
        let W := 2 * q.1.1.1.1.length + 1
        let b6 := q.1.1.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S) + K * W * 7
        b6 + (q.1.2 * W + q.2) * (3 + 3 * A)) :=
      combineP (isPolyTime_comp hP hB6)
        (combineP hIWPos (isPolyTime_const (3 + 3 * A)) isPolyTime_mulNat) isPolyTime_addNat
    have hHCur : IsPolyTime (fun q : γ => q.1.1.2.2.1[q.1.2 * (2 * q.1.1.1.1.length + 1) + q.2]?.getD 0) :=
      combineP (isPolyTime_comp hP hL_Hd) hIWPos (isPolyTime_listGetD 0)
    have hPre : IsPolyTime (fun q : γ =>
        let W := 2 * q.1.1.1.1.length + 1
        let b6 := q.1.1.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S) + K * W * 7
        let bc := b6 + (q.1.2 * W + q.2) * (3 + 3 * A)
        let hcur := q.1.1.2.2.1[q.1.2 * W + q.2]?.getD 0
        [gNot hcur, gOr q.1.1.2.1.1.1 bc, gAnd hcur (q.1.1.1.2 + 2)]) :=
      combineP (isPolyTime_comp hHCur isPolyTime_gNot)
        (combineP (combineP (isPolyTime_comp hP hL_H) hBC isPolyTime_gOr)
          (isPolyTime_comp
            (combineP hHCur (combineP (isPolyTime_comp hP hB0) (isPolyTime_const 2) isPolyTime_addNat) isPolyTime_gAnd)
            isPolyTime_singleton) isPolyTime_cons) isPolyTime_cons
    have hCells : IsPolyTime (fun q : γ =>
        let W := 2 * q.1.1.1.1.length + 1
        let b3 := q.1.1.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3)
        let b6 := b3 + cOr * (E + 1) + (7 + 2 * S) + K * W * 7
        let bc := b6 + (q.1.2 * W + q.2) * (3 + 3 * A)
        (List.range A).flatMap (fun a =>
          let ba := bc + 3 + 3 * a
          [gAnd (bc + 2) (b3 + (3 + S + q.1.2 * A + a) * (E + 1) + E),
           gAnd (bc + 1) (q.1.1.2.2.2[(q.1.2 * W + q.2) * A + a]?.getD 0),
           gOr ba (ba + 1)])) := by
      let δ := γ × ℕ
      have hBC' : IsPolyTime (fun r : δ =>
          let W := 2 * r.1.1.1.1.1.length + 1
          let b6 := r.1.1.1.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S) + K * W * 7
          b6 + (r.1.1.2 * W + r.1.2) * (3 + 3 * A)) :=
        isPolyTime_comp isPolyTime_fst hBC
      have hBA : IsPolyTime (fun r : δ =>
          let W := 2 * r.1.1.1.1.1.length + 1
          let b6 := r.1.1.1.1.2 + 3 + K * A * (2 * W + 1) + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S) + K * W * 7
          b6 + (r.1.1.2 * W + r.1.2) * (3 + 3 * A) + 3 + 3 * r.2) :=
        combineP (combineP hBC' (isPolyTime_const 3) isPolyTime_addNat)
          (combineP (isPolyTime_const 3) isPolyTime_snd isPolyTime_mulNat) isPolyTime_addNat
      have hWr : IsPolyTime (fun r : δ =>
          let b3 := r.1.1.1.1.2 + 3 + K * A * (2 * (2 * r.1.1.1.1.1.length + 1) + 1) + E * (K + 3)
          b3 + (3 + S + r.1.1.2 * A + r.2) * (E + 1) + E) :=
        combineP
          (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hP) hB3)
            (combineP
              (combineP
                (combineP (isPolyTime_const (3 + S))
                  (combineP (isPolyTime_comp isPolyTime_fst hI) (isPolyTime_const A) isPolyTime_mulNat)
                  isPolyTime_addNat)
                isPolyTime_snd isPolyTime_addNat)
              (isPolyTime_const (E + 1)) isPolyTime_mulNat) isPolyTime_addNat)
          (isPolyTime_const E) isPolyTime_addNat
      exact isPolyTime_flatMapCtx (isPolyTime_const (List.range A))
        (combineP (combineP (combineP hBC' (isPolyTime_const 2) isPolyTime_addNat) hWr isPolyTime_gAnd)
          (combineP
            (combineP (combineP hBC' (isPolyTime_const 1) isPolyTime_addNat)
              (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hP) hL_Cl)
                (combineP (combineP (isPolyTime_comp isPolyTime_fst hIWPos) (isPolyTime_const A) isPolyTime_mulNat)
                  isPolyTime_snd isPolyTime_addNat)
                (isPolyTime_listGetD 0)) isPolyTime_gAnd)
            (isPolyTime_comp (combineP hBA (combineP hBA (isPolyTime_const 1) isPolyTime_addNat) isPolyTime_gOr)
              isPolyTime_singleton) isPolyTime_cons) isPolyTime_cons)
    exact isPolyTime_flatMapCtx (isPolyTime_const (List.range K))
      (isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst hRangeW)
        (combineP hPre hCells isPolyTime_append))
  exact combineP (combineP (combineP (combineP (combineP (combineP hG0 hG1 isPolyTime_append)
    hG2 isPolyTime_append) hG3 isPolyTime_append) hG4 isPolyTime_append) hG5 isPolyTime_append) hG6 isPolyTime_append

noncomputable def cstepOf (M : TM) : ℕ :=
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let E := (clEntries M).length
  3 + K * A * 6 + E * (K + 3) + (3 + S + K * A + 3 * K) * (E + 1) +
    (7 + 2 * S) + K * 3 * 7 + K * 3 * (3 + 3 * A) + 10

lemma stepGateCount_le_cstepOf (M : TM) (T : ℕ) :
    stepGateCount M (clEntries M).length (2 * T + 1) ≤ cstepOf M * (T + 1) := by
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let E := (clEntries M).length
  let cOr := 3 + S + K * A + 3 * K
  have h1 : 2 * (2 * T + 1) + 1 ≤ 6 * (T + 1) := by omega
  have h2 : 2 * T + 1 ≤ 3 * (T + 1) := by omega
  have hKA : K * A * (2 * (2 * T + 1) + 1) ≤ K * A * 6 * (T + 1) := by
    rw [Nat.mul_assoc (K * A) 6 (T + 1)]; exact Nat.mul_le_mul_left (K * A) h1
  have hKW7 : K * (2 * T + 1) * 7 ≤ K * 3 * 7 * (T + 1) := by
    calc K * (2 * T + 1) * 7 = K * 7 * (2 * T + 1) := by ring
      _ ≤ K * 7 * (3 * (T + 1)) := Nat.mul_le_mul_left _ h2
      _ = K * 3 * 7 * (T + 1) := by ring
  have hKWA : K * (2 * T + 1) * (3 + 3 * A) ≤ K * 3 * (3 + 3 * A) * (T + 1) := by
    calc K * (2 * T + 1) * (3 + 3 * A) = K * (3 + 3 * A) * (2 * T + 1) := by ring
      _ ≤ K * (3 + 3 * A) * (3 * (T + 1)) := Nat.mul_le_mul_left _ h2
      _ = K * 3 * (3 + 3 * A) * (T + 1) := by ring
  have hConst : 3 + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S) ≤
      (3 + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S)) * (T + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos T)
  change 3 + K * A * (2 * (2 * T + 1) + 1) + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S) +
      K * (2 * T + 1) * 7 + K * (2 * T + 1) * (3 + 3 * A) ≤
    (3 + K * A * 6 + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S) + K * 3 * 7 +
      K * 3 * (3 + 3 * A) + 10) * (T + 1)
  have hsum : (3 + K * A * 6 + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S) + K * 3 * 7 +
      K * 3 * (3 + 3 * A) + 10) * (T + 1) =
      (3 + E * (K + 3) + cOr * (E + 1) + (7 + 2 * S)) * (T + 1) + K * A * 6 * (T + 1) +
      K * 3 * 7 * (T + 1) + K * 3 * (3 + 3 * A) * (T + 1) + 10 * (T + 1) := by ring
  rw [hsum]; omega

lemma unrollTM_fold_bound (M : TM) :
    let entries := clEntries M
    let S := M.states + 1
    let K := M.tapes + 1
    let A := M.symbols + 3
    let Cstep := cstepOf M
    let α := ((List Bool × List Bool) × List Bool) × List RawGate
    let initFn : α → List RawGate × Layer := fun p =>
      (p.2 ++ clInitGates p.1.1.1.length,
       clInitLayer M p.1.1.1.length p.1.1.2 p.1.2.length (p.1.1.1.length + p.2.length))
    let stepFn : (α × (List RawGate × Layer)) × Bool → List RawGate × Layer := fun q =>
      clStepState M entries q.1.1.1.1.1.length (2 * q.1.1.1.2.length + 1) q.1.2
    let Pbound : Polynomial ℕ :=
      Polynomial.C (200 * (Cstep + 1) ^ 2 * (S + K * A + K + 20)) * (Polynomial.X + Polynomial.C 2) ^ 4
    ∀ (a : α) (done rem : List Bool),
      (bitEncode (done.foldl (fun b g => stepFn ((a, b), g)) (initFn a))).length ≤
        Pbound.eval (bitEncode (a, done ++ rem)).length := by
  intro entries S K A Cstep α initFn stepFn Pbound a done rem
  rcases a with ⟨⟨⟨nU, pref⟩, fuel⟩, gs0⟩
  let E := entries.length
  let n := nU.length
  let T := fuel.length
  let W := 2 * T + 1
  let N := (bitEncode ((((nU, pref), fuel), gs0), done ++ rem)).length
  have hALe : (bitEncode (((nU, pref), fuel), gs0)).length ≤ N := by
    dsimp only [N]
    conv_rhs => rw [FPBridge.bitEncode_pair_len]
    omega
  have hDoneLe : done.length ≤ N := by
    have h1 : (done ++ rem).length ≤ (bitEncode (done ++ rem)).length := bitEncode_list_length_le _
    dsimp only [N]; rw [FPBridge.bitEncode_pair_len]; simp at h1; omega
  have hNLe : n ≤ N := by
    have h1 : n ≤ (bitEncode nU).length := bitEncode_list_length_le _
    have h2 : (bitEncode nU).length ≤ (bitEncode (((nU, pref), fuel), gs0)).length := by
      simp only [FPBridge.bitEncode_pair_len]; omega
    omega
  have hTLe : T ≤ N := by
    have h1 : T ≤ (bitEncode fuel).length := bitEncode_list_length_le _
    have h2 : (bitEncode fuel).length ≤ (bitEncode (((nU, pref), fuel), gs0)).length := by
      simp only [FPBridge.bitEncode_pair_len]; omega
    omega
  have hGs0Bit : (bitEncode gs0).length ≤ N := by
    have h1 : (bitEncode gs0).length ≤ (bitEncode (((nU, pref), fuel), gs0)).length := by
      simp only [FPBridge.bitEncode_pair_len]; omega
    omega
  have hGs0Len : gs0.length ≤ N := le_trans (bitEncode_list_length_le gs0) hGs0Bit
  have hInv : ∀ (d : List Bool),
      let acc := d.foldl (fun b g => stepFn (((((nU, pref), fuel), gs0), b), g)) (initFn (((nU, pref), fuel), gs0))
      ∃ suf : List RawGate,
        acc.1 = gs0 ++ suf ∧
        suf.length = (n + 2) + d.length * stepGateCount M E W ∧
        (∀ rg ∈ suf, WellFormedRaw rg ∧ ∀ w ∈ rg.2, w < n + acc.1.length) ∧
        LayerBounds M W (n + acc.1.length) acc.2 := by
    intro d
    induction d using List.reverseRecOn with
    | nil =>
      dsimp only [List.foldl_nil, initFn, List.length_nil, Nat.zero_mul, Nat.add_zero]
      refine ⟨clInitGates n, rfl, by rw [clInitGates_length]; simp, ?_, ?_⟩
      · intro rg hrg
        simp only [clInitGates, List.mem_cons, List.mem_map, List.mem_range] at hrg
        rcases hrg with rfl | rfl | ⟨j, hj, rfl⟩
        · exact ⟨Or.inl rfl, by simp [gF]⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp [gT]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)), fun w hw => by
            simp [gNot] at hw; subst hw; omega⟩
      · rw [List.length_append, clInitGates_length, ← Nat.add_assoc]
        exact clInitLayer_bounds M n pref T (n + gs0.length)
    | append_singleton prefD b ih =>
      obtain ⟨suf, hEq, hLen, hWf, hLB⟩ := ih
      set acc := prefD.foldl (fun acc' g => stepFn (((((nU, pref), fuel), gs0), acc'), g)) (initFn (((nU, pref), fuel), gs0))
      have hFold : (prefD ++ [b]).foldl (fun acc' g => stepFn (((((nU, pref), fuel), gs0), acc'), g)) (initFn (((nU, pref), fuel), gs0)) =
          clStepState M entries n W acc := by
        simp only [acc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hFold]
      dsimp only [clStepState]
      have hNew := clStepGates_wf_and_bound M W n acc.1.length acc.2 hLB
      refine ⟨suf ++ clStepGates M entries W (n + acc.1.length) acc.2,
        by rw [hEq, List.append_assoc], ?_, ?_, ?_⟩
      · rw [List.length_append, clStepGates_length, hLen, List.length_append, List.length_singleton,
          Nat.succ_mul]; dsimp only [E]; omega
      · intro rg hrg
        rw [List.length_append, clStepGates_length]
        rcases List.mem_append.mp hrg with h1 | h2
        · obtain ⟨hw1, hb1⟩ := hWf rg h1
          exact ⟨hw1, fun w hw => by have := hb1 w hw; omega⟩
        · exact ⟨(hNew rg h2).1, fun w hw => by have := (hNew rg h2).2 w hw; dsimp only [entries]; omega⟩
      · rw [List.length_append, clStepGates_length, ← Nat.add_assoc]
        exact clNextLayer_bounds M E W (n + acc.1.length)
  obtain ⟨suf, hEq, hLen, hWf, hLB⟩ := hInv done
  set acc := done.foldl (fun b g => stepFn (((((nU, pref), fuel), gs0), b), g)) (initFn (((nU, pref), fuel), gs0))
  have hC10 : 10 ≤ Cstep := by dsimp only [Cstep, cstepOf]; omega
  have hSC : stepGateCount M E W ≤ Cstep * (T + 1) := stepGateCount_le_cstepOf M T
  have hSufLen : suf.length ≤ Cstep * (N + 2) ^ 2 := by
    have h1 : done.length * stepGateCount M E W ≤ N * (Cstep * (N + 1)) := by
      calc done.length * stepGateCount M E W
          ≤ N * (Cstep * (T + 1)) := Nat.mul_le_mul hDoneLe hSC
        _ ≤ N * (Cstep * (N + 1)) := Nat.mul_le_mul_left N (Nat.mul_le_mul_left Cstep (by omega))
    have h2 : n + 2 ≤ Cstep * (N + 2) := by
      have : 1 * (N + 2) ≤ Cstep * (N + 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h3 : N * (Cstep * (N + 1)) + Cstep * (N + 2) ≤ Cstep * (N + 2) ^ 2 := by
      have h5 : N * (N + 1) + (N + 2) ≤ (N + 2) ^ 2 := by nlinarith
      calc N * (Cstep * (N + 1)) + Cstep * (N + 2)
          = Cstep * (N * (N + 1) + (N + 2)) := by ring
        _ ≤ Cstep * (N + 2) ^ 2 := Nat.mul_le_mul_left Cstep h5
    omega
  have hTot : n + acc.1.length ≤ (Cstep + 1) * (N + 2) ^ 2 := by
    rw [hEq, List.length_append]
    have h1 : n + gs0.length ≤ (N + 2) ^ 2 := by
      have : (N + 2) ^ 2 = N * N + 4 * N + 4 := by ring
      omega
    have h2 : (Cstep + 1) * (N + 2) ^ 2 = Cstep * (N + 2) ^ 2 + (N + 2) ^ 2 := by ring
    omega
  have hSufBit : (bitEncode suf).length ≤ (8 * (n + acc.1.length) + 23) * suf.length := by
    have h1 := bitEncode_list_len_le suf (4 * (n + acc.1.length) + 11) (fun rg hrg => by
      obtain ⟨hw, hb⟩ := hWf rg hrg
      exact bitEncode_rawGate_bound rg (n + acc.1.length) hw (fun w hw => le_of_lt (hb w hw)))
    have h2 : 2 * (4 * (n + acc.1.length) + 11) + 1 = 8 * (n + acc.1.length) + 23 := by omega
    rwa [h2] at h1
  have hGsBit : (bitEncode acc.1).length ≤ N + (8 * (n + acc.1.length) + 23) * suf.length := by
    conv_lhs => rw [hEq, bitEncode_list_append, List.length_append]
    omega
  have hLayBit := bitEncode_layer_bound M W (n + acc.1.length) acc.2 hLB
  have hAccBit : (bitEncode acc).length = 2 * (bitEncode acc.1).length + 1 + (bitEncode acc.2).length :=
    FPBridge.bitEncode_pair_len acc.1 acc.2
  have hEvalP : Pbound.eval N =
      200 * (Cstep + 1) ^ 2 * (S + K * A + K + 20) * (N + 2) ^ 4 := by
    dsimp only [Pbound]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
  change (bitEncode acc).length ≤ Pbound.eval N
  rw [hAccBit, hEvalP]
  have h1N2 : 1 ≤ (N + 2) ^ 2 := Nat.one_le_pow 2 (N + 2) (by omega)
  have h4N2 : 4 ≤ (N + 2) ^ 2 := by
    have : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hB1 : 2 * (n + acc.1.length) + 1 ≤ 3 * (Cstep + 1) * (N + 2) ^ 2 := by
    have h1 : 1 * 1 ≤ (Cstep + 1) * (N + 2) ^ 2 := Nat.mul_le_mul (by omega) h1N2
    have h3 : 3 * (Cstep + 1) * (N + 2) ^ 2 = 3 * ((Cstep + 1) * (N + 2) ^ 2) := by ring
    omega
  have hW1 : W ≤ 2 * (N + 2) := by dsimp only [W]; omega
  have hLay2 : S + K * W + K * W * A + 10 ≤ (S + K * A + K + 20) * (2 * (N + 2)) := by
    have hkw : K * W + K * W * A = (K + K * A) * W := by ring
    have hkwLe : (K + K * A) * W ≤ (K + K * A) * (2 * (N + 2)) := Nat.mul_le_mul_left _ hW1
    have hS10 : S + 10 ≤ (S + 20) * (2 * (N + 2)) := by
      have : (S + 20) * 1 ≤ (S + 20) * (2 * (N + 2)) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hdist : (S + K * A + K + 20) * (2 * (N + 2)) =
        (S + 20) * (2 * (N + 2)) + (K + K * A) * (2 * (N + 2)) := by ring
    omega
  have hLay3 : (bitEncode acc.2).length ≤
      96 * (Cstep + 1) * (S + K * A + K + 20) * (N + 2) ^ 3 := by
    calc (bitEncode acc.2).length
        ≤ 16 * (2 * (n + acc.1.length) + 1) * (S + K * W + K * W * A + 10) := hLayBit
      _ ≤ 16 * (3 * (Cstep + 1) * (N + 2) ^ 2) * ((S + K * A + K + 20) * (2 * (N + 2))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 hB1) hLay2
      _ = 96 * (Cstep + 1) * (S + K * A + K + 20) * (N + 2) ^ 3 := by ring
  have hSuf2 : (8 * (n + acc.1.length) + 23) * suf.length ≤
      9 * (Cstep + 1) ^ 2 * (N + 2) ^ 4 := by
    have h23 : 23 ≤ (Cstep + 1) * (N + 2) ^ 2 := by
      have : 11 * 4 ≤ (Cstep + 1) * (N + 2) ^ 2 := Nat.mul_le_mul (by omega) h4N2
      omega
    have h9 : 9 * (Cstep + 1) * (N + 2) ^ 2 = 9 * ((Cstep + 1) * (N + 2) ^ 2) := by ring
    have h8 : 8 * (n + acc.1.length) + 23 ≤ 9 * (Cstep + 1) * (N + 2) ^ 2 := by omega
    calc (8 * (n + acc.1.length) + 23) * suf.length
        ≤ (9 * (Cstep + 1) * (N + 2) ^ 2) * (Cstep * (N + 2) ^ 2) := Nat.mul_le_mul h8 hSufLen
      _ ≤ (9 * (Cstep + 1) * (N + 2) ^ 2) * ((Cstep + 1) * (N + 2) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 9 * (Cstep + 1) ^ 2 * (N + 2) ^ 4 := by ring
  let Mbig := (Cstep + 1) ^ 2 * (S + K * A + K + 20) * (N + 2) ^ 4
  have hLay4 : 96 * (Cstep + 1) * (S + K * A + K + 20) * (N + 2) ^ 3 ≤ 96 * Mbig := by
    have hcu : (N + 2) ^ 3 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hsq : Cstep + 1 ≤ (Cstep + 1) ^ 2 := Nat.le_self_pow (by decide) _
    have h1 : (Cstep + 1) * (S + K * A + K + 20) ≤ (Cstep + 1) ^ 2 * (S + K * A + K + 20) :=
      Nat.mul_le_mul_right _ hsq
    have h2 : (Cstep + 1) * (S + K * A + K + 20) * (N + 2) ^ 3 ≤ Mbig :=
      Nat.mul_le_mul h1 hcu
    calc 96 * (Cstep + 1) * (S + K * A + K + 20) * (N + 2) ^ 3
        = 96 * ((Cstep + 1) * (S + K * A + K + 20) * (N + 2) ^ 3) := by ring
      _ ≤ 96 * Mbig := Nat.mul_le_mul_left 96 h2
  have hSuf3 : 2 * (9 * (Cstep + 1) ^ 2 * (N + 2) ^ 4) ≤ 18 * Mbig := by
    have h1 : (Cstep + 1) ^ 2 * 1 ≤ (Cstep + 1) ^ 2 * (S + K * A + K + 20) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (Cstep + 1) ^ 2 * (N + 2) ^ 4 ≤ Mbig := by
      have : (Cstep + 1) ^ 2 * 1 * (N + 2) ^ 4 ≤ Mbig := Nat.mul_le_mul_right _ h1
      simpa using this
    have h3 : 2 * (9 * (Cstep + 1) ^ 2 * (N + 2) ^ 4) = 18 * ((Cstep + 1) ^ 2 * (N + 2) ^ 4) := by ring
    omega
  have hN4 : 2 * N + 1 ≤ 2 * Mbig := by
    have hNle4 : 2 * N + 1 ≤ 2 * (N + 2) ^ 4 := by
      have : N + 2 ≤ (N + 2) ^ 4 := Nat.le_self_pow (by decide) _
      omega
    have h0 : 1 * 1 ≤ (Cstep + 1) ^ 2 * (S + K * A + K + 20) :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) (by omega)
    have h1 : 1 * (N + 2) ^ 4 ≤ Mbig := Nat.mul_le_mul_right _ (by omega)
    omega
  have hRHS : 200 * (Cstep + 1) ^ 2 * (S + K * A + K + 20) * (N + 2) ^ 4 = 200 * Mbig := by
    dsimp only [Mbig]; ring
  rw [hRHS]; omega

lemma isPolyTime_unrollTM (M : TM) :
    IsPolyTime (fun p : ((List Bool × List Bool) × List Bool) × List RawGate =>
      unrollTM M p.1.1.1.length p.1.1.2 p.1.2 p.2) := by
  let entries := clEntries M
  let E := entries.length
  let S := M.states + 1
  let K := M.tapes + 1
  let A := M.symbols + 3
  let α := ((List Bool × List Bool) × List Bool) × List RawGate
  let initFn : α → List RawGate × Layer := fun p =>
    (p.2 ++ clInitGates p.1.1.1.length,
     clInitLayer M p.1.1.1.length p.1.1.2 p.1.2.length (p.1.1.1.length + p.2.length))
  let stepFn : (α × (List RawGate × Layer)) × Bool → List RawGate × Layer := fun q =>
    clStepState M entries q.1.1.1.1.1.length (2 * q.1.1.1.2.length + 1) q.1.2
  have hInit : IsPolyTime initFn := by
    have hBInit : IsPolyTime (fun p : α => p.1.1.1.length + p.2.length) :=
      combineP (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_listLength)
        (isPolyTime_comp isPolyTime_snd isPolyTime_listLength) isPolyTime_addNat
    exact isPolyTime_pair
      (combineP isPolyTime_snd
        (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_clInitGates)
        isPolyTime_append)
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) hBInit))
        (isPolyTime_clInitLayer M))
  have hStep : IsPolyTime stepFn := by
    let β := (α × (List RawGate × Layer)) × Bool
    have hFuel : IsPolyTime (fun q : β => q.1.1.1.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
    have hAcc : IsPolyTime (fun q : β => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hGs : IsPolyTime (fun q : β => q.1.2.1) := isPolyTime_comp hAcc isPolyTime_fst
    have hLay : IsPolyTime (fun q : β => q.1.2.2) := isPolyTime_comp hAcc isPolyTime_snd
    have hB0 : IsPolyTime (fun q : β => q.1.1.1.1.1.length + q.1.2.1.length) :=
      combineP
        (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst) isPolyTime_fst) isPolyTime_listLength)
        (isPolyTime_comp hGs isPolyTime_listLength) isPolyTime_addNat
    exact isPolyTime_pair
      (combineP hGs
        (isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hFuel hB0) hLay) (isPolyTime_clStepGates M entries))
        isPolyTime_append)
      (isPolyTime_comp (isPolyTime_pair hFuel hB0) (isPolyTime_clNextLayer M E))
  let Pbound : Polynomial ℕ :=
    Polynomial.C (200 * (cstepOf M + 1) ^ 2 * (S + K * A + K + 20)) * (Polynomial.X + Polynomial.C 2) ^ 4
  have hFold := isPolyTime_foldlCtx hInit hStep Pbound (unrollTM_fold_bound M)
  exact isPolyTime_comp
    (isPolyTime_comp (isPolyTime_pair isPolyTime_id (isPolyTime_comp isPolyTime_fst isPolyTime_snd)) hFold)
    (isPolyTime_pair isPolyTime_fst
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_fst) isPolyTime_snd) isPolyTime_snd))

/-- Single step of `compileConjBC`. -/
noncomputable def compileConjStep (Mf : TM) (Bf kf : ℕ) (Mt : TM) (Bt kt : ℕ)
    (nUnary : List Bool) (st : List RawGate × List ℕ) (ku : Bool × List Bool) :
    List RawGate × List ℕ :=
  let pref := frame ku.2 ++ nUnary ++ [false]
  let dummy := pref ++ nUnary
  let res := if ku.1 then
      unrollTM Mt nUnary.length pref (polyFuel Bt kt dummy) st.1
    else
      unrollTM Mf nUnary.length pref (polyFuel Bf kf dummy) st.1
  (res.1, st.2 ++ [res.2])

/-- Compile a list of `(k, u)` pairs into the `BC.code` of a circuit computing the conjunction
`⋀_{(k, u) ∈ chosen} (G k (tuple [u, x])).head?.getD false`. -/
noncomputable def compileConjBC (Mf : TM) (Bf kf : ℕ) (Mt : TM) (Bt kt : ℕ)
    (nUnary : List Bool) (chosen : List (Bool × List Bool)) : List Bool :=
  let acc := chosen.foldl (compileConjStep Mf Bf kf Mt Bt kt nUnary) ([], [])
  let bOut := nUnary.length + acc.1.length
  let gsFinal := acc.1 ++ andChainGates bOut acc.2
  encodeRawBC nUnary.length gsFinal [bOut + acc.2.length]

lemma compileConjBC_spec (G : Bool → List Bool → List Bool)
    (Mf : TM) (Bf kf : ℕ) (hMf : ∀ w, det Mf w (polyBound Bf kf w.length) = some (G false w))
    (Mt : TM) (Bt kt : ℕ) (hMt : ∀ w, det Mt w (polyBound Bt kt w.length) = some (G true w))
    (n : ℕ) (chosen : List (Bool × List Bool)) :
    ∃ h : BC, h.valid ∧ h.inputs = n ∧ h.outputs.length = 1 ∧
      h.code = compileConjBC Mf Bf kf Mt Bt kt (unary n) chosen ∧
      ∀ x : Cube n, prediction h x = true ↔
        ∀ j < chosen.length,
          let ku := chosen[j]?.getD (false, [])
          (G ku.1 (tuple [ku.2, List.ofFn x])).head?.getD false = true := by
  have hunLen : (unary n).length = n := List.length_replicate
  have hInv : ∀ (cs : List (Bool × List Bool)),
      let acc := cs.foldl (compileConjStep Mf Bf kf Mt Bt kt (unary n)) ([], [])
      ValidRawGates n acc.1 ∧
      acc.2.length = cs.length ∧
      (∀ w ∈ acc.2, w < n + acc.1.length) ∧
      ∀ (x : Cube n) (j : ℕ) (hj : j < cs.length),
        (evalRawWires acc.1 (List.ofFn x))[acc.2[j]?.getD 0]?.getD false =
          (G cs[j].1 (tuple [cs[j].2, List.ofFn x])).head?.getD false := by
    intro cs
    induction cs using List.reverseRecOn with
    | nil =>
      refine ⟨validRawGates_nil n, rfl, by simp, fun _ _ hj => by simp at hj⟩
    | append_singleton prefC ku ih =>
      obtain ⟨hV, hLen, hOutLt, hEval⟩ := ih
      set acc := prefC.foldl (compileConjStep Mf Bf kf Mt Bt kt (unary n)) ([], [])
      have hFold : (prefC ++ [ku]).foldl (compileConjStep Mf Bf kf Mt Bt kt (unary n)) ([], []) =
          compileConjStep Mf Bf kf Mt Bt kt (unary n) acc ku := by simp [acc]
      rw [hFold]
      dsimp only [compileConjStep]
      rw [hunLen]
      let pref := frame ku.2 ++ unary n ++ [false]
      let dummy := pref ++ unary n
      have hPrefEq : ∀ x : Cube n, pref ++ List.ofFn x = tuple [ku.2, List.ofFn x] := fun x => by
        simp only [pref, tuple, List.flatMap_cons, List.flatMap_nil, List.append_nil, frame,
          unary, List.length_ofFn, List.append_assoc]
      have hDummyLen : ∀ x : Cube n, dummy.length = (pref ++ List.ofFn x).length := fun x => by
        simp [dummy, unary, List.length_ofFn]
      cases hku : ku.1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hU := unrollTM_spec Mf n pref (polyFuel Bf kf dummy) acc.1 hV
        obtain ⟨hV', ⟨suf, hSuf⟩, _, hOutLt', hEv'⟩ := hU
        set res := unrollTM Mf n pref (polyFuel Bf kf dummy) acc.1
        refine ⟨hV', by simp [hLen], ?_, ?_⟩
        · intro w hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · have := hOutLt w h1; rw [hSuf, List.length_append]; omega
          · exact hOutLt'
        · intro x j hj
          have hxLen : (List.ofFn x).length = n := List.length_ofFn
          by_cases hlt : j < prefC.length
          · have h1 : (acc.2 ++ [res.2])[j]? = acc.2[j]? := List.getElem?_append_left (by omega)
            have h2 : (prefC ++ [ku])[j]'hj = prefC[j]'hlt := List.getElem_append_left hlt
            rw [h1, h2]
            have hwLt : acc.2[j]?.getD 0 < (List.ofFn x).length + acc.1.length := by
              rw [hxLen, List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact hOutLt _ (List.getElem_mem (by omega))
            rw [hSuf, evalRawWires_prefix acc.1 suf (List.ofFn x) _ hwLt]
            exact hEval x j hlt
          · have hjEq : j = prefC.length := by simp at hj; omega
            subst hjEq
            have h1 : (acc.2 ++ [res.2])[prefC.length]? = some res.2 := by
              rw [List.getElem?_append_right (by omega), hLen, Nat.sub_self, List.getElem?_cons_zero]
            have h2 : (prefC ++ [ku])[prefC.length]'hj = ku := by
              rw [List.getElem_append_right le_rfl]; simp
            rw [h1, Option.getD_some, h2]
            have hdet : det Mf (pref ++ List.ofFn x) (polyFuel Bf kf dummy).length =
                some (G false (tuple [ku.2, List.ofFn x])) := by
              rw [polyFuel_length, hDummyLen x, hPrefEq x]
              exact hMf (tuple [ku.2, List.ofFn x])
            rw [hEv' x _ hdet, hku]
      | true =>
        simp only [↓reduceIte]
        have hU := unrollTM_spec Mt n pref (polyFuel Bt kt dummy) acc.1 hV
        obtain ⟨hV', ⟨suf, hSuf⟩, _, hOutLt', hEv'⟩ := hU
        set res := unrollTM Mt n pref (polyFuel Bt kt dummy) acc.1
        refine ⟨hV', by simp [hLen], ?_, ?_⟩
        · intro w hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · have := hOutLt w h1; rw [hSuf, List.length_append]; omega
          · exact hOutLt'
        · intro x j hj
          have hxLen : (List.ofFn x).length = n := List.length_ofFn
          by_cases hlt : j < prefC.length
          · have h1 : (acc.2 ++ [res.2])[j]? = acc.2[j]? := List.getElem?_append_left (by omega)
            have h2 : (prefC ++ [ku])[j]'hj = prefC[j]'hlt := List.getElem_append_left hlt
            rw [h1, h2]
            have hwLt : acc.2[j]?.getD 0 < (List.ofFn x).length + acc.1.length := by
              rw [hxLen, List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact hOutLt _ (List.getElem_mem (by omega))
            rw [hSuf, evalRawWires_prefix acc.1 suf (List.ofFn x) _ hwLt]
            exact hEval x j hlt
          · have hjEq : j = prefC.length := by simp at hj; omega
            subst hjEq
            have h1 : (acc.2 ++ [res.2])[prefC.length]? = some res.2 := by
              rw [List.getElem?_append_right (by omega), hLen, Nat.sub_self, List.getElem?_cons_zero]
            have h2 : (prefC ++ [ku])[prefC.length]'hj = ku := by
              rw [List.getElem_append_right le_rfl]; simp
            rw [h1, Option.getD_some, h2]
            have hdet : det Mt (pref ++ List.ofFn x) (polyFuel Bt kt dummy).length =
                some (G true (tuple [ku.2, List.ofFn x])) := by
              rw [polyFuel_length, hDummyLen x, hPrefEq x]
              exact hMt (tuple [ku.2, List.ofFn x])
            rw [hEv' x _ hdet, hku]
  obtain ⟨hV, hLen, hOutLt, hEval⟩ := hInv chosen
  set acc := chosen.foldl (compileConjStep Mf Bf kf Mt Bt kt (unary n)) ([], [])
  let bOut := n + acc.1.length
  let gsFinal := acc.1 ++ andChainGates bOut acc.2
  have hAndV := andChainGates_valid n acc.1 acc.2 hOutLt
  have hVFinal : ValidRawGates n gsFinal := validRawGates_append hV hAndV.1 hAndV.2
  let h : BC := BC.mk n (gsFinal.map rawToGate) [bOut + acc.2.length]
  refine ⟨h, ?_, rfl, rfl, ?_, ?_⟩
  · exact validRawGates_to_BC hVFinal (fun j hj => by
      simp only [List.mem_singleton] at hj; subst hj
      simp only [gsFinal, List.length_append, andChainGates_length, bOut]; omega)
  · have hcode := (encodeRawBC_eq_code n gsFinal [bOut + acc.2.length] hVFinal.1).symm
    change h.code = encodeRawBC (unary n).length
      (acc.1 ++ andChainGates ((unary n).length + acc.1.length) acc.2)
      [(unary n).length + acc.1.length + acc.2.length]
    rw [hunLen]
    exact hcode
  · intro x
    have hxLen : (List.ofFn x).length = n := List.length_ofFn
    have hPred : prediction h x =
        (evalRawWires gsFinal (List.ofFn x))[(List.ofFn x).length + acc.1.length + acc.2.length]?.getD false := by
      simp only [prediction, BC.run, h, List.map_cons, List.map_nil, List.head?_cons,
        Option.getD_some, evalRawWires, bOut, hxLen]
    rw [hPred, show gsFinal = acc.1 ++ andChainGates ((List.ofFn x).length + acc.1.length) acc.2 by
      simp [gsFinal, bOut, hxLen],
      andChainGates_eval acc.1 acc.2 (List.ofFn x) (by simpa [hxLen] using hOutLt),
      List.all_eq_true]
    constructor
    · intro hall j hj
      have hjA : j < acc.2.length := by omega
      have hmem : acc.2[j] ∈ acc.2 := List.getElem_mem hjA
      have h1 := hall acc.2[j] hmem
      have h2 := hEval x j hj
      rw [List.getElem?_eq_getElem hjA, Option.getD_some] at h2
      have hgetJ : chosen[j]?.getD (false, []) = chosen[j] := by
        rw [List.getElem?_eq_getElem hj, Option.getD_some]
      dsimp only
      rw [hgetJ, ← h2]
      exact h1
    · intro hall w hw
      obtain ⟨j, hjA, rfl⟩ := List.getElem_of_mem hw
      have hj : j < chosen.length := by omega
      have h1 := hall j hj
      rw [List.getElem?_eq_getElem hj, Option.getD_some] at h1
      have h2 := hEval x j hj
      rw [List.getElem?_eq_getElem hjA, Option.getD_some] at h2
      rw [h2]; exact h1

lemma compileConjBC_fold_bound (Mf : TM) (Bf kf : ℕ) (Mt : TM) (Bt kt : ℕ) :
    let Cmax : ℕ := max (cstepOf Mf) (cstepOf Mt) + 1
    let Bmax : ℕ := max Bf Bt + 1
    let kmax : ℕ := max kf kt
    let D : ℕ := 2 * kmax + 4
    let C0 : ℕ := 50 * Cmax * (Bmax * 5 ^ kmax + 1) ^ 2
    let Pbound : Polynomial ℕ := Polynomial.C (100 * (C0 + 1) ^ 2) * (Polynomial.X + Polynomial.C 2) ^ (2 * D)
    ∀ (nUnary : List Bool) (done rem : List (Bool × List Bool)),
      (bitEncode (done.foldl (compileConjStep Mf Bf kf Mt Bt kt nUnary) ([], []))).length ≤
        Pbound.eval (bitEncode (nUnary, done ++ rem)).length := by
  intro Cmax Bmax kmax D C0 Pbound nUnary done rem
  let n := nUnary.length
  let N := (bitEncode (nUnary, done ++ rem)).length
  have hNLe : n ≤ N := by
    have h1 : n ≤ (bitEncode nUnary).length := bitEncode_list_length_le _
    dsimp only [N]; rw [FPBridge.bitEncode_pair_len]; omega
  have hDoneLe : done.length ≤ N := by
    have h1 : (done ++ rem).length ≤ (bitEncode (done ++ rem)).length := bitEncode_list_length_le _
    dsimp only [N]; rw [FPBridge.bitEncode_pair_len]; simp at h1; omega
  have hElemU : ∀ ku ∈ done, ku.2.length ≤ N := by
    intro ku hku
    have hmem : ku ∈ done ++ rem := List.mem_append_left rem hku
    have hkuLe : (bitEncode ku).length ≤ (bitEncode (done ++ rem)).length := by
      have hgen : ∀ (xs : List (Bool × List Bool)), ku ∈ xs → (bitEncode ku).length ≤ (bitEncode xs).length := by
        intro xs
        induction xs with
        | nil => intro h; cases h
        | cons a rest ih =>
          intro h
          rw [bitEncode_list_cons, List.length_append, length_delimit]
          rcases List.mem_cons.mp h with rfl | hr
          · omega
          · have := ih hr; omega
      exact hgen (done ++ rem) hmem
    have hu1 : ku.2.length ≤ (bitEncode ku.2).length := bitEncode_list_length_le _
    have hu2 : (bitEncode ku.2).length ≤ (bitEncode ku).length := by rw [FPBridge.bitEncode_pair_len]; omega
    dsimp only [N]; rw [FPBridge.bitEncode_pair_len]; omega
  let Tmax : ℕ := Bmax * (5 * (N + 2)) ^ kmax
  let Smax : ℕ := (N + 2) + Cmax * (Tmax + 1) ^ 2
  have hInv : ∀ (d : List (Bool × List Bool)), (∀ ku ∈ d, ku.2.length ≤ N) →
      let acc := d.foldl (compileConjStep Mf Bf kf Mt Bt kt nUnary) ([], [])
      ValidRawGates n acc.1 ∧
      acc.1.length ≤ d.length * Smax ∧
      acc.2.length = d.length ∧
      ∀ w ∈ acc.2, w < n + acc.1.length := by
    intro d
    induction d using List.reverseRecOn with
    | nil => intro _; exact ⟨validRawGates_nil n, by simp, rfl, by simp⟩
    | append_singleton prefD ku ih =>
      intro hdu
      have hpreU : ∀ x ∈ prefD, x.2.length ≤ N := fun x hx => hdu x (List.mem_append_left _ hx)
      have hkuU : ku.2.length ≤ N := hdu ku (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨hV, hGLen, hOLen, hOLt⟩ := ih hpreU
      set acc := prefD.foldl (compileConjStep Mf Bf kf Mt Bt kt nUnary) ([], [])
      have hFold : (prefD ++ [ku]).foldl (compileConjStep Mf Bf kf Mt Bt kt nUnary) ([], []) =
          compileConjStep Mf Bf kf Mt Bt kt nUnary acc ku := by simp [acc]
      rw [hFold]
      dsimp only [compileConjStep]
      let pref := frame ku.2 ++ nUnary ++ [false]
      let dummy := pref ++ nUnary
      have hDummyLe : dummy.length + 1 ≤ 5 * (N + 2) := by
        simp only [dummy, pref, frame, List.length_append, List.length_replicate,
          List.length_singleton]
        omega
      have hStepBound : ∀ (M : TM) (B k : ℕ), cstepOf M ≤ Cmax → B ≤ Bmax → k ≤ kmax →
          let res := unrollTM M n pref (polyFuel B k dummy) acc.1
          ValidRawGates n res.1 ∧
          res.1.length ≤ (prefD.length + 1) * Smax ∧
          res.2 < n + res.1.length ∧
          acc.1.length ≤ res.1.length := by
        intro M B k hCM hBM hkM
        have hU := unrollTM_spec M n pref (polyFuel B k dummy) acc.1 hV
        obtain ⟨hV', ⟨suf, hSuf⟩, hLen', hOut', _⟩ := hU
        have hTle : (polyFuel B k dummy).length ≤ Tmax := by
          rw [polyFuel_length, polyBound]
          have h1 : (dummy.length + 1) ^ k ≤ (5 * (N + 2)) ^ k := Nat.pow_le_pow_left hDummyLe k
          have h2 : (5 * (N + 2)) ^ k ≤ (5 * (N + 2)) ^ kmax :=
            Nat.pow_le_pow_right (by omega) hkM
          exact Nat.mul_le_mul hBM (le_trans h1 h2)
        have hAdd : (n + 2) + (polyFuel B k dummy).length *
            stepGateCount M (clEntries M).length (2 * (polyFuel B k dummy).length + 1) ≤ Smax := by
          have hsc := stepGateCount_le_cstepOf M (polyFuel B k dummy).length
          have h1 : (polyFuel B k dummy).length * stepGateCount M (clEntries M).length (2 * (polyFuel B k dummy).length + 1) ≤
              Tmax * (Cmax * (Tmax + 1)) := by
            calc (polyFuel B k dummy).length * stepGateCount M (clEntries M).length (2 * (polyFuel B k dummy).length + 1)
                ≤ Tmax * (cstepOf M * ((polyFuel B k dummy).length + 1)) := Nat.mul_le_mul hTle hsc
              _ ≤ Tmax * (Cmax * (Tmax + 1)) :=
                  Nat.mul_le_mul_left Tmax (Nat.mul_le_mul hCM (by omega))
          have h2 : Tmax * (Cmax * (Tmax + 1)) ≤ Cmax * (Tmax + 1) ^ 2 := by
            calc Tmax * (Cmax * (Tmax + 1)) = Cmax * (Tmax * (Tmax + 1)) := by ring
              _ ≤ Cmax * ((Tmax + 1) * (Tmax + 1)) := Nat.mul_le_mul_left Cmax (Nat.mul_le_mul_right _ (by omega))
              _ = Cmax * (Tmax + 1) ^ 2 := by ring
          dsimp only [Smax]; omega
        refine ⟨hV', ?_, hOut', by rw [hSuf, List.length_append]; omega⟩
        rw [hLen', Nat.succ_mul prefD.length Smax]; omega
      cases hku1 : ku.1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hV', hL', hO', hLe'⟩ := hStepBound Mf Bf kf (by dsimp only [Cmax]; omega)
          (by dsimp only [Bmax]; omega) (by dsimp only [kmax]; omega)
        refine ⟨hV', ?_, by simp [hOLen], ?_⟩
        · rw [List.length_append, List.length_singleton]; exact hL'
        · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · have hlt := hOLt w h1
            change w < n + (unrollTM Mf n pref (polyFuel Bf kf dummy) acc.1).1.length
            omega
          · exact hO'
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hV', hL', hO', hLe'⟩ := hStepBound Mt Bt kt (by dsimp only [Cmax]; omega)
          (by dsimp only [Bmax]; omega) (by dsimp only [kmax]; omega)
        refine ⟨hV', ?_, by simp [hOLen], ?_⟩
        · rw [List.length_append, List.length_singleton]; exact hL'
        · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · have hlt := hOLt w h1
            change w < n + (unrollTM Mt n pref (polyFuel Bt kt dummy) acc.1).1.length
            omega
          · exact hO'
  obtain ⟨hV, hGLen, hOLen, hOLt⟩ := hInv done hElemU
  set acc := done.foldl (compileConjStep Mf Bf kf Mt Bt kt nUnary) ([], [])
  have hCmax1 : 1 ≤ Cmax := by dsimp only [Cmax]; omega
  have hBpow1 : 1 ≤ (Bmax * 5 ^ kmax + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hC01 : 50 ≤ C0 := by
    dsimp only [C0]
    calc 50 = 50 * 1 * 1 := by ring
      _ ≤ 50 * Cmax * (Bmax * 5 ^ kmax + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 50 hCmax1) hBpow1
  have hTmaxLe : Tmax + 1 ≤ (Bmax * 5 ^ kmax + 1) * (N + 2) ^ kmax := by
    dsimp only [Tmax]
    rw [Nat.mul_pow, ← Nat.mul_assoc]
    have h1 : 1 ≤ (N + 2) ^ kmax := Nat.one_le_pow _ _ (by omega)
    have h2 : (Bmax * 5 ^ kmax + 1) * (N + 2) ^ kmax = Bmax * 5 ^ kmax * (N + 2) ^ kmax + (N + 2) ^ kmax := by ring
    omega
  have hSmaxLe : Smax ≤ C0 * (N + 2) ^ (2 * kmax + 2) := by
    have h1 : (Tmax + 1) ^ 2 ≤ ((Bmax * 5 ^ kmax + 1) * (N + 2) ^ kmax) ^ 2 :=
      Nat.pow_le_pow_left hTmaxLe 2
    rw [Nat.mul_pow, ← Nat.pow_mul, show kmax * 2 = 2 * kmax by ring] at h1
    have h2 : (N + 2) ^ (2 * kmax) ≤ (N + 2) ^ (2 * kmax + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : N + 2 ≤ (N + 2) ^ (2 * kmax + 2) := by
      calc N + 2 = (N + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (N + 2) ^ (2 * kmax + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : Cmax * (Tmax + 1) ^ 2 ≤ Cmax * (Bmax * 5 ^ kmax + 1) ^ 2 * (N + 2) ^ (2 * kmax + 2) := by
      calc Cmax * (Tmax + 1) ^ 2
          ≤ Cmax * ((Bmax * 5 ^ kmax + 1) ^ 2 * (N + 2) ^ (2 * kmax)) := Nat.mul_le_mul_left Cmax h1
        _ = Cmax * (Bmax * 5 ^ kmax + 1) ^ 2 * (N + 2) ^ (2 * kmax) := by ring
        _ ≤ Cmax * (Bmax * 5 ^ kmax + 1) ^ 2 * (N + 2) ^ (2 * kmax + 2) := Nat.mul_le_mul_left _ h2
    have h5 : N + 2 ≤ Cmax * (Bmax * 5 ^ kmax + 1) ^ 2 * (N + 2) ^ (2 * kmax + 2) := by
      calc N + 2 ≤ 1 * (N + 2) ^ (2 * kmax + 2) := by simpa using h3
        _ ≤ Cmax * (Bmax * 5 ^ kmax + 1) ^ 2 * (N + 2) ^ (2 * kmax + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hCmax1 hBpow1)
    have h6 : C0 * (N + 2) ^ (2 * kmax + 2) =
        50 * (Cmax * (Bmax * 5 ^ kmax + 1) ^ 2 * (N + 2) ^ (2 * kmax + 2)) := by dsimp only [C0]; ring
    dsimp only [Smax]; omega
  let Gmax := C0 * (N + 2) ^ D
  have hTot : n + acc.1.length ≤ Gmax := by
    have h1 : acc.1.length ≤ N * (C0 * (N + 2) ^ (2 * kmax + 2)) :=
      le_trans hGLen (Nat.mul_le_mul hDoneLe hSmaxLe)
    have hPow : (N + 2) * (N + 2) ^ (2 * kmax + 2) ≤ (N + 2) ^ D := by
      dsimp only [D]
      rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hN1 : N ≤ C0 * (N + 2) ^ (2 * kmax + 2) := by
      have hN2 : N + 2 ≤ (N + 2) ^ (2 * kmax + 2) := by
        calc N + 2 = (N + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (N + 2) ^ (2 * kmax + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have : 1 * (N + 2) ^ (2 * kmax + 2) ≤ C0 * (N + 2) ^ (2 * kmax + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    dsimp only [Gmax]
    calc n + acc.1.length
        ≤ N + N * (C0 * (N + 2) ^ (2 * kmax + 2)) := by omega
      _ ≤ C0 * (N + 2) ^ (2 * kmax + 2) + N * (C0 * (N + 2) ^ (2 * kmax + 2)) := by omega
      _ = (N + 1) * (C0 * (N + 2) ^ (2 * kmax + 2)) := by ring
      _ ≤ (N + 2) * (C0 * (N + 2) ^ (2 * kmax + 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = C0 * ((N + 2) * (N + 2) ^ (2 * kmax + 2)) := by ring
      _ ≤ C0 * (N + 2) ^ D := Nat.mul_le_mul_left C0 hPow
  have hGsBit : (bitEncode acc.1).length ≤ (8 * Gmax + 23) * Gmax := by
    have h1 : (bitEncode acc.1).length ≤ (2 * (4 * Gmax + 11) + 1) * acc.1.length := by
      apply bitEncode_list_len_le
      intro rg hrg
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrg
      exact bitEncode_rawGate_bound acc.1[j] Gmax (hV.1 acc.1[j] hrg)
        (fun w hw => le_trans (le_of_lt (hV.2 j hj w hw)) (by omega))
    have h2 : 2 * (4 * Gmax + 11) + 1 = 8 * Gmax + 23 := by omega
    rw [h2] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (by omega))
  have hOutsBit : (bitEncode acc.2).length ≤ (2 * Gmax + 1) * Gmax := by
    have h1 : (bitEncode acc.2).length ≤ (2 * Gmax + 1) * acc.2.length :=
      bitEncode_listNat_bound acc.2 Gmax (fun w hw => le_trans (bitEncode_nat_len_le w) (le_trans (le_of_lt (hOLt w hw)) hTot))
    have h2 : acc.2.length ≤ Gmax := by
      have hNleD : N + 2 ≤ (N + 2) ^ D := by
        calc N + 2 = (N + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (N + 2) ^ D := Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
      have h3 : 1 * (N + 2) ^ D ≤ C0 * (N + 2) ^ D := Nat.mul_le_mul_right _ (by omega)
      dsimp only [Gmax]; omega
    exact le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hEvalP : Pbound.eval N = 100 * (C0 + 1) ^ 2 * (N + 2) ^ (2 * D) := by
    dsimp only [Pbound]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
  have hAccBit : (bitEncode acc).length = 2 * (bitEncode acc.1).length + 1 + (bitEncode acc.2).length :=
    FPBridge.bitEncode_pair_len acc.1 acc.2
  change (bitEncode acc).length ≤ Pbound.eval N
  rw [hAccBit, hEvalP]
  have hGsq : Gmax ^ 2 ≤ (C0 + 1) ^ 2 * (N + 2) ^ (2 * D) := by
    dsimp only [Gmax]
    rw [Nat.mul_pow, ← Nat.pow_mul, show D * 2 = 2 * D by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
  have hG1 : 1 ≤ Gmax := by
    dsimp only [Gmax]
    have : 1 * 1 ≤ C0 * (N + 2) ^ D := Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ (by omega))
    omega
  have hGlin : Gmax ≤ Gmax ^ 2 := Nat.le_self_pow (by decide) _
  have hL1 : (8 * Gmax + 23) * Gmax ≤ 31 * Gmax ^ 2 := by
    have : (8 * Gmax + 23) * Gmax = 8 * Gmax ^ 2 + 23 * Gmax := by ring
    omega
  have hL2 : (2 * Gmax + 1) * Gmax ≤ 3 * Gmax ^ 2 := by
    have : (2 * Gmax + 1) * Gmax = 2 * Gmax ^ 2 + Gmax := by ring
    omega
  have hRHS : 100 * (C0 + 1) ^ 2 * (N + 2) ^ (2 * D) = 100 * ((C0 + 1) ^ 2 * (N + 2) ^ (2 * D)) := by ring
  rw [hRHS]; omega

lemma isPolyTime_compileConjBC (Mf : TM) (Bf kf : ℕ) (Mt : TM) (Bt kt : ℕ) :
    IsPolyTime (fun p : List Bool × List (Bool × List Bool) =>
      compileConjBC Mf Bf kf Mt Bt kt p.1 p.2) := by
  let stepC : (List Bool × (List RawGate × List ℕ)) × (Bool × List Bool) → List RawGate × List ℕ :=
    fun q => compileConjStep Mf Bf kf Mt Bt kt q.1.1 q.1.2 q.2
  have hStep : IsPolyTime stepC := by
    let γ := (List Bool × (List RawGate × List ℕ)) × (Bool × List Bool)
    have hNU : IsPolyTime (fun q : γ => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hGs : IsPolyTime (fun q : γ => q.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
    have hOuts : IsPolyTime (fun q : γ => q.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
    have hK : IsPolyTime (fun q : γ => q.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
    have hU : IsPolyTime (fun q : γ => q.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
    have hPref : IsPolyTime (fun q : γ => frame q.2.2 ++ q.1.1 ++ [false]) :=
      combineP (combineP (isPolyTime_comp hU isPolyTime_frame) hNU isPolyTime_append)
        (isPolyTime_const [false]) isPolyTime_append
    have hDummy : IsPolyTime (fun q : γ => (frame q.2.2 ++ q.1.1 ++ [false]) ++ q.1.1) :=
      combineP hPref hNU isPolyTime_append
    have hResT : IsPolyTime (fun q : γ =>
        unrollTM Mt q.1.1.length (frame q.2.2 ++ q.1.1 ++ [false])
          (polyFuel Bt kt ((frame q.2.2 ++ q.1.1 ++ [false]) ++ q.1.1)) q.1.2.1) :=
      isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_pair (isPolyTime_pair hNU hPref) (isPolyTime_comp hDummy (isPolyTime_polyFuel Bt kt)))
          hGs)
        (isPolyTime_unrollTM Mt)
    have hResF : IsPolyTime (fun q : γ =>
        unrollTM Mf q.1.1.length (frame q.2.2 ++ q.1.1 ++ [false])
          (polyFuel Bf kf ((frame q.2.2 ++ q.1.1 ++ [false]) ++ q.1.1)) q.1.2.1) :=
      isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_pair (isPolyTime_pair hNU hPref) (isPolyTime_comp hDummy (isPolyTime_polyFuel Bf kf)))
          hGs)
        (isPolyTime_unrollTM Mf)
    have hRes := isPolyTime_ite hK hResT hResF
    exact isPolyTime_pair (isPolyTime_comp hRes isPolyTime_fst)
      (combineP hOuts (isPolyTime_comp (isPolyTime_comp hRes isPolyTime_snd) isPolyTime_singleton) isPolyTime_append)
  let Cmax : ℕ := max (cstepOf Mf) (cstepOf Mt) + 1
  let Bmax : ℕ := max Bf Bt + 1
  let kmax : ℕ := max kf kt
  let D : ℕ := 2 * kmax + 4
  let C0 : ℕ := 50 * Cmax * (Bmax * 5 ^ kmax + 1) ^ 2
  let Pbound : Polynomial ℕ := Polynomial.C (100 * (C0 + 1) ^ 2) * (Polynomial.X + Polynomial.C 2) ^ (2 * D)
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ([], [])) hStep Pbound
    (compileConjBC_fold_bound Mf Bf kf Mt Bt kt)
  have hN : IsPolyTime (fun p : List Bool × List (Bool × List Bool) => p.1.length) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_listLength
  have hGs : IsPolyTime (fun p : List Bool × List (Bool × List Bool) =>
      (p.2.foldl (compileConjStep Mf Bf kf Mt Bt kt p.1) ([], [])).1) :=
    isPolyTime_comp hFold isPolyTime_fst
  have hOuts : IsPolyTime (fun p : List Bool × List (Bool × List Bool) =>
      (p.2.foldl (compileConjStep Mf Bf kf Mt Bt kt p.1) ([], [])).2) :=
    isPolyTime_comp hFold isPolyTime_snd
  have hBOut : IsPolyTime (fun p : List Bool × List (Bool × List Bool) =>
      p.1.length + (p.2.foldl (compileConjStep Mf Bf kf Mt Bt kt p.1) ([], [])).1.length) :=
    combineP hN (isPolyTime_comp hGs isPolyTime_listLength) isPolyTime_addNat
  have hGsFinal : IsPolyTime (fun p : List Bool × List (Bool × List Bool) =>
      let acc := p.2.foldl (compileConjStep Mf Bf kf Mt Bt kt p.1) ([], [])
      acc.1 ++ andChainGates (p.1.length + acc.1.length) acc.2) :=
    combineP hGs (combineP hBOut hOuts isPolyTime_andChainGates) isPolyTime_append
  have hOutWire : IsPolyTime (fun p : List Bool × List (Bool × List Bool) =>
      let acc := p.2.foldl (compileConjStep Mf Bf kf Mt Bt kt p.1) ([], [])
      [p.1.length + acc.1.length + acc.2.length]) :=
    isPolyTime_comp (combineP hBOut (isPolyTime_comp hOuts isPolyTime_listLength) isPolyTime_addNat)
      isPolyTime_singleton
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hN hGsFinal) hOutWire) isPolyTime_encodeRawBC

end OMA.TwoHalfH3.CookLevin

/-! ## Part 4: Self-Delimiting Parser, Greedy Round Loop, Coin Split, and `OMA.solution` -/

namespace OMA.TwoHalfH3.Learner

open Computability
open OMA.TwoHalfH3.PT OMA.TwoHalfH3.PT.BitstringEncoding
open OMA.TwoHalfH3.PT.ComplexityTheory OMA.TwoHalfH3.PT.PolyTimeLib OMA.TwoHalfH3.PT.PolyTimeRatLib
open OMA.TwoHalfH3.PolyBridge OMA.TwoHalfH3.FPBridge OMA.TwoHalfH3.CookLevin
open OMA.S_g_learn_two_halfspaces_distribution_free

/-! ### 4A. Self-Delimiting `unframe`, `filterRange`, `sliceList`, `findRoot9`, `countBool` -/

def unframeStep (st : (ℕ × ℕ) × (List Bool × List Bool)) (b : Bool) :
    (ℕ × ℕ) × (List Bool × List Bool) :=
  if decide (st.1.1 = 0) then
    if b then ((0, st.1.2 + 1), st.2)
    else if decide (st.1.2 = 0) then ((2, 0), st.2)
    else ((1, st.1.2), st.2)
  else if decide (st.1.1 = 1) then
    if decide (st.1.2 = 1) then ((2, 0), (st.2.1 ++ [b], st.2.2))
    else ((1, st.1.2 - 1), (st.2.1 ++ [b], st.2.2))
  else
    ((2, 0), (st.2.1, st.2.2 ++ [b]))

def unframe (w : List Bool) : List Bool × List Bool :=
  (w.foldl unframeStep ((0, 0), ([], []))).2

lemma unframe_foldl_rep_true (k : ℕ) (r : ℕ) (h t : List Bool) :
    (List.replicate k true).foldl unframeStep ((0, r), (h, t)) = ((0, r + k), (h, t)) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [unframeStep, decide_true, ↓reduceIte]
    rw [ih (r + 1)]
    congr 2; omega

lemma unframe_foldl_mode1 (xs : List Bool) (h t : List Bool) (hne : xs ≠ []) :
    xs.foldl unframeStep ((1, xs.length), (h, t)) = ((2, 0), (h ++ xs, t)) := by
  induction xs generalizing h with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    rw [List.foldl_cons]
    cases rest with
    | nil =>
      simp [unframeStep]
    | cons b2 rest2 =>
      have hlen : (b :: b2 :: rest2).length = (b2 :: rest2).length + 1 := rfl
      have hne1 : ¬ ((b2 :: rest2).length + 1 = 1) := by simp
      simp only [unframeStep, hlen, show decide (1 = 0) = false from rfl,
        decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        hne1, Nat.add_sub_cancel]
      rw [ih (h ++ [b]) (List.cons_ne_nil b2 rest2)]
      simp [List.append_assoc]

lemma unframe_foldl_mode2 (xs : List Bool) (h t : List Bool) :
    xs.foldl unframeStep ((2, 0), (h, t)) = ((2, 0), (h, t ++ xs)) := by
  induction xs generalizing t with
  | nil => simp
  | cons b rest ih =>
    rw [List.foldl_cons]
    simp only [unframeStep, show decide (2 = 0) = false from rfl,
      show decide (2 = 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [ih (t ++ [b])]
    simp [List.append_assoc]

lemma unframe_frame_append (x rest : List Bool) :
    unframe (frame x ++ rest) = (x, rest) := by
  unfold unframe frame
  rw [List.append_assoc, List.append_assoc, List.foldl_append, unframe_foldl_rep_true,
    Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [unframeStep, decide_true, ↓reduceIte, Bool.false_eq_true]
  cases hx : x with
  | nil =>
    simp only [List.length_nil, decide_true, ↓reduceIte, List.nil_append]
    rw [unframe_foldl_mode2]; simp
  | cons b bs =>
    have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    have hlen0 : ¬ ((b :: bs).length = 0) := by simp
    simp only [hlen0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.foldl_append, unframe_foldl_mode1 (b :: bs) [] [] hne, List.nil_append,
      unframe_foldl_mode2, List.nil_append]

lemma isPolyTime_unframe : IsPolyTime unframe := by
  have hStep : IsPolyTime (fun p : (Bool × ((ℕ × ℕ) × (List Bool × List Bool))) × Bool =>
      unframeStep p.1.2 p.2) := by
    let α := (Bool × ((ℕ × ℕ) × (List Bool × List Bool))) × Bool
    have hSt : IsPolyTime (fun p : α => p.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hM : IsPolyTime (fun p : α => p.1.2.1.1) :=
      isPolyTime_comp (isPolyTime_comp hSt isPolyTime_fst) isPolyTime_fst
    have hR : IsPolyTime (fun p : α => p.1.2.1.2) :=
      isPolyTime_comp (isPolyTime_comp hSt isPolyTime_fst) isPolyTime_snd
    have hPair : IsPolyTime (fun p : α => p.1.2.2) := isPolyTime_comp hSt isPolyTime_snd
    have hHd : IsPolyTime (fun p : α => p.1.2.2.1) := isPolyTime_comp hPair isPolyTime_fst
    have hTl : IsPolyTime (fun p : α => p.1.2.2.2) := isPolyTime_comp hPair isPolyTime_snd
    have hB : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
    have hBS : IsPolyTime (fun p : α => [p.2]) := isPolyTime_comp hB isPolyTime_singleton
    exact isPolyTime_ite (combineP hM (isPolyTime_const 0) isPolyTime_eqNat)
      (isPolyTime_ite hB
        (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 0) (combineP hR (isPolyTime_const 1) isPolyTime_addNat)) hPair)
        (isPolyTime_ite (combineP hR (isPolyTime_const 0) isPolyTime_eqNat)
          (isPolyTime_pair (isPolyTime_const (2, 0)) hPair)
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) hR) hPair)))
      (isPolyTime_ite (combineP hM (isPolyTime_const 1) isPolyTime_eqNat)
        (isPolyTime_ite (combineP hR (isPolyTime_const 1) isPolyTime_eqNat)
          (isPolyTime_pair (isPolyTime_const (2, 0)) (isPolyTime_pair (combineP hHd hBS isPolyTime_append) hTl))
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) (combineP hR (isPolyTime_const 1) isPolyTime_subNat))
            (isPolyTime_pair (combineP hHd hBS isPolyTime_append) hTl)))
        (isPolyTime_pair (isPolyTime_const (2, 0)) (isPolyTime_pair hHd (combineP hTl hBS isPolyTime_append))))
  let Pbound : Polynomial ℕ := Polynomial.C 40 * (Polynomial.X + Polynomial.C 2)
  have hBound : ∀ (u : Bool) (done rem : List Bool),
      (bitEncode (done.foldl (fun b g => unframeStep b g) ((0, 0), ([], [])))).length ≤
        Pbound.eval (bitEncode (u, done ++ rem)).length := by
    intro u done rem
    have hInv : ∀ (d : List Bool),
        let st := d.foldl unframeStep ((0, 0), ([], []))
        st.1.1 ≤ 2 ∧ st.1.2 ≤ d.length ∧ st.2.1.length + st.2.2.length ≤ d.length := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp
      | append_singleton prefD b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
        generalize hst : prefD.foldl unframeStep ((0, 0), ([], [])) = st at ih ⊢
        unfold unframeStep
        split_ifs <;> simp <;> omega
    obtain ⟨hm, hr, hht⟩ := hInv done
    set st := done.foldl unframeStep ((0, 0), ([], []))
    have hN : done.length ≤ (bitEncode (u, done ++ rem)).length := by
      have h1 : (done ++ rem).length ≤ (bitEncode (done ++ rem)).length := bitEncode_list_length_le _
      rw [FPBridge.bitEncode_pair_len]; simp at h1; omega
    have hmB : (bitEncode st.1.1).length ≤ 2 := le_trans (bitEncode_nat_len_le _) hm
    have hrB : (bitEncode st.1.2).length ≤ done.length := le_trans (bitEncode_nat_len_le _) hr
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
    (f := fun w : List Bool => w.foldl unframeStep ((0, 0), ([], [])))
    (g := Prod.snd)
    (combineP (isPolyTime_const false) isPolyTime_id hFold)
    isPolyTime_snd

def filterRange (u : List Bool) (k : ℕ) : List ℕ :=
  (List.range u.length).flatMap (fun i => if decide (i + 1 ≤ k) then [i] else [])

lemma filterRange_eq_range (u : List Bool) (k : ℕ) (hk : k ≤ u.length) :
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
              intro i hi; rw [List.mem_range] at hi; simp [show i + 1 ≤ m + 1 + 1 by omega, show i + 1 ≤ m + 1 by omega]
            rw [this, ihm]
        exact hself N
  exact hgen u.length hk

lemma filterRange_length_le (u : List Bool) (k : ℕ) : (filterRange u k).length ≤ u.length := by
  unfold filterRange
  have hgen : ∀ (xs : List ℕ), (xs.flatMap (fun i => if decide (i + 1 ≤ k) then [i] else [])).length ≤ xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega
  exact le_trans (hgen (List.range u.length)) (by simp)

lemma isPolyTime_filterRange : IsPolyTime (fun p : List Bool × ℕ => filterRange p.1 p.2) :=
  isPolyTime_flatMapCtx
    (isPolyTime_comp (f := fun p : List Bool × ℕ => p.1) (g := fun xs : List Bool => List.range xs.length)
      isPolyTime_fst isPolyTime_listIndices)
    (isPolyTime_ite
      (combineP (combineP isPolyTime_snd (isPolyTime_const 1) isPolyTime_addNat)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_leNat)
      (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
      (isPolyTime_const []))

def sliceList (w : List Bool) (start : ℕ) (idx : List ℕ) : List Bool :=
  idx.map (fun t => w[start + t]?.getD false)

lemma sliceList_length (w : List Bool) (start : ℕ) (idx : List ℕ) :
    (sliceList w start idx).length = idx.length := List.length_map ..

lemma isPolyTime_sliceList :
    IsPolyTime (fun p : (List Bool × ℕ) × List ℕ => sliceList p.1.1 p.1.2 p.2) :=
  isPolyTime_mapCtx isPolyTime_snd
    (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
      (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        isPolyTime_snd isPolyTime_addNat)
      (isPolyTime_listGetD false))

def findRoot9 (input : List Bool) (m : ℕ) : ℕ :=
  ((List.range (false :: input).length).flatMap (fun c =>
    let c3 := c * c * c
    if decide (c3 * c3 * c3 = m) then [c] else [])).headD 0

lemma findRoot9_pow9 (input : List Bool) (r : ℕ) (hr : r ≤ input.length) :
    findRoot9 input (r ^ 9) = r := by
  unfold findRoot9
  have hpow : ∀ c : ℕ, c * c * c * (c * c * c) * (c * c * c) = c ^ 9 := fun c => by ring
  have huniq : ∀ c : ℕ, c ^ 9 = r ^ 9 ↔ c = r := fun c => by
    constructor
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (Nat.pow_lt_pow_left hlt (by decide : 9 ≠ 0)) h
      · exact ne_of_gt (Nat.pow_lt_pow_left hgt (by decide : 9 ≠ 0)) h
    · intro h; subst h; rfl
  have hgen : ∀ (N : ℕ), r < N →
      (List.range N).flatMap (fun c =>
        let c3 := c * c * c
        if decide (c3 * c3 * c3 = r ^ 9) then [c] else []) = [r] := by
    intro N
    induction N with
    | zero => intro h; omega
    | succ N ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      dsimp only
      simp only [hpow N, huniq N]
      by_cases hlt : r < N
      · rw [ih hlt, if_neg (by simp; omega), List.append_nil]
      · have hEq : r = N := by omega
        subst hEq
        rw [if_pos (by simp)]
        have hEmpty : (List.range r).flatMap (fun c =>
            let c3 := c * c * c
            if decide (c3 * c3 * c3 = r ^ 9) then [c] else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro c hc
          rw [List.mem_range] at hc
          dsimp only
          simp only [hpow c, huniq c]
          rw [if_neg (by simp; omega)]
        rw [hEmpty, List.nil_append]
  rw [hgen (false :: input).length (by simp; omega)]
  rfl

lemma isPolyTime_findRoot9 : IsPolyTime (fun p : List Bool × ℕ => findRoot9 p.1 p.2) := by
  have hIdx : IsPolyTime (fun p : List Bool × ℕ => List.range (false :: p.1).length) :=
    isPolyTime_comp (f := fun p : List Bool × ℕ => false :: p.1)
      (g := fun xs : List Bool => List.range xs.length)
      (combineP (isPolyTime_const false) isPolyTime_fst isPolyTime_cons)
      isPolyTime_listIndices
  have hC3 : IsPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2 * q.2 * q.2) :=
    combineP (combineP isPolyTime_snd isPolyTime_snd isPolyTime_mulNat) isPolyTime_snd isPolyTime_mulNat
  have hC9 : IsPolyTime (fun q : (List Bool × ℕ) × ℕ =>
      let c3 := q.2 * q.2 * q.2; c3 * c3 * c3) :=
    combineP (combineP hC3 hC3 isPolyTime_mulNat) hC3 isPolyTime_mulNat
  exact isPolyTime_comp
    (isPolyTime_flatMapCtx hIdx
      (isPolyTime_ite
        (combineP hC9 (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_eqNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_const [])))
    (isPolyTime_headD 0)

def countBool (bs : List Bool) : ℕ :=
  (bs.map (fun b => if b then 1 else 0)).sum

lemma countBool_eq_countP (bs : List Bool) : countBool bs = bs.countP id := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold countBool at ih ⊢
    cases b
    · simp [ih]
    · simp [ih]; omega

lemma isPolyTime_countBool : IsPolyTime countBool := by
  have hmap : IsPolyTime (fun bs : List Bool => bs.map (fun b => if b then (1 : ℕ) else 0)) :=
    isPolyTime_map (isPolyTime_ite isPolyTime_id (isPolyTime_const 1) (isPolyTime_const 0))
  exact isPolyTime_comp (f := fun bs : List Bool => bs.map (fun b => if b then (1 : ℕ) else 0))
    (g := List.sum) hmap isPolyTime_listSum

lemma isPolyTime_powConst (b : ℕ) : IsPolyTime (fun t : ℕ => t ^ b) := by
  induction b with
  | zero => exact isPolyTime_const 1
  | succ b ih =>
    have heq : (fun t : ℕ => t ^ (b + 1)) = (fun t : ℕ => t ^ b * t) :=
      funext (fun t => Nat.pow_succ t b)
    rw [heq]
    exact combineP ih isPolyTime_id isPolyTime_mulNat

lemma isPolyTime_polyBoundNat (A b : ℕ) : IsPolyTime (fun r : ℕ => polyBound A b r) :=
  combineP (isPolyTime_const A)
    (isPolyTime_comp (combineP isPolyTime_id (isPolyTime_const 1) isPolyTime_addNat)
      (isPolyTime_powConst b))
    isPolyTime_mulNat

/-! ### 4B. Greedy Round Verification, Learner Sampler, and `IsPolyTime` -/

def evalCand (G : Bool → List Bool → List Bool) (cand : Bool × List Bool) (x : List Bool) : Bool :=
  (G cand.1 (tuple [cand.2, x])).head?.getD false

def isOkCand (G : Bool → List Bool → List Bool) (examples : List (List Bool × Bool))
    (r3 r6 : ℕ) (mask : List Bool) (cand : Bool × List Bool) : Bool :=
  let preds := examples.map (fun ex => evalCand G cand ex.1)
  let mIdx := List.range examples.length
  let cPos := mIdx.all (fun i => !(examples[i]?.getD ([], false)).2 || preds[i]?.getD false)
  let nCard := countBool (mIdx.map (fun i => !(examples[i]?.getD ([], false)).2 && mask[i]?.getD false))
  let keepCard := countBool (mIdx.map (fun i =>
    !(examples[i]?.getD ([], false)).2 && mask[i]?.getD false && preds[i]?.getD false))
  let cNonempty := decide (nCard = 0) || decide (keepCard + 1 ≤ nCard)
  let cLarge := !(decide (r6 ≤ nCard)) || decide (keepCard + r3 ≤ nCard)
  cPos && cNonempty && cLarge

def greedyStep (F G : Bool → List Bool → List Bool) (trainNB : List Bool)
    (examples : List (List Bool × Bool)) (r3 r6 : ℕ) (rIdx : List ℕ) (seeds : List (List Bool))
    (st : List (Bool × List Bool) × List Bool) : List (Bool × List Bool) × List Bool :=
  let mask := st.2
  let cands := ([false, true]).flatMap (fun k =>
    seeds.map (fun sd =>
      let s := F k (tuple [trainNB, mask, sd])
      (k, sliceList s 0 rIdx)))
  let good := cands.flatMap (fun cand =>
    if isOkCand G examples r3 r6 mask cand then [cand] else [])
  let chosen := good.headD (false, rIdx.map (fun _ => false))
  let mIdx := List.range examples.length
  let mask' := mIdx.map (fun i =>
    mask[i]?.getD false && evalCand G chosen (examples[i]?.getD ([], false)).1)
  (st.1 ++ [chosen], mask')

lemma greedyStep_fst (F G : Bool → List Bool → List Bool) (trainNB : List Bool)
    (examples : List (List Bool × Bool)) (r3 r6 : ℕ) (rIdx : List ℕ) (seeds : List (List Bool))
    (st : List (Bool × List Bool) × List Bool) :
    (greedyStep F G trainNB examples r3 r6 rIdx seeds st).1 =
      st.1 ++ [((([false, true]).flatMap (fun k =>
        seeds.map (fun sd => (k, sliceList (F k (tuple [trainNB, st.2, sd])) 0 rIdx)))).flatMap
        (fun cand => if isOkCand G examples r3 r6 st.2 cand then [cand] else [])).headD
        (false, rIdx.map (fun _ => false))] := rfl

lemma isPolyTime_evalCand {G : Bool → List Bool → List Bool} (hG : ∀ k, IsPolyTime (G k)) :
    IsPolyTime (fun p : (Bool × List Bool) × List Bool => evalCand G p.1 p.2) := by
  have hTup : IsPolyTime (fun p : (Bool × List Bool) × List Bool => tuple [p.1.2, p.2]) :=
    isPolyTime_comp
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_cons)
      isPolyTime_tuple
  have heq : (fun p : (Bool × List Bool) × List Bool => evalCand G p.1 p.2) =
      (fun x => (if x.1.1 = true then G true (tuple [x.1.2, x.2]) else G false (tuple [x.1.2, x.2])).headD false) :=
    funext (fun x => by cases hx : x.1.1 <;> simp [hx, evalCand, List.headD_eq_head?_getD])
  rw [heq]
  exact isPolyTime_comp
    (isPolyTime_ite (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_comp hTup (hG true))
      (isPolyTime_comp hTup (hG false)))
    (isPolyTime_headD false)

lemma isPolyTime_isOkCand {G : Bool → List Bool → List Bool} (hG : ∀ k, IsPolyTime (G k)) :
    IsPolyTime (fun p : (((List (List Bool × Bool) × ℕ) × ℕ) × List Bool) × (Bool × List Bool) =>
      isOkCand G p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  let α := (((List (List Bool × Bool) × ℕ) × ℕ) × List Bool) × (Bool × List Bool)
  have hExs : IsPolyTime (fun p : α => p.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hR3 : IsPolyTime (fun p : α => p.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hR6 : IsPolyTime (fun p : α => p.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
  have hMask : IsPolyTime (fun p : α => p.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hCand : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
  have hPreds : IsPolyTime (fun p : α => p.1.1.1.1.map (fun ex => evalCand G p.2 ex.1)) :=
    isPolyTime_mapCtx hExs
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hCand)
          (isPolyTime_comp isPolyTime_snd isPolyTime_fst))
        (isPolyTime_evalCand hG))
  have hMIdx : IsPolyTime (fun p : α => List.range p.1.1.1.1.length) :=
    isPolyTime_comp (f := fun p : α => p.1.1.1.1)
      (g := fun xs : List (List Bool × Bool) => List.range xs.length)
      hExs isPolyTime_listIndices
  let β := (α × List Bool) × ℕ
  have hExY : IsPolyTime (fun q : β => (q.1.1.1.1.1.1[q.2]?.getD ([], false)).2) :=
    isPolyTime_comp
      (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hExs)
        isPolyTime_snd (isPolyTime_listGetD ([], false)))
      isPolyTime_snd
  have hNotY : IsPolyTime (fun q : β => !(q.1.1.1.1.1.1[q.2]?.getD ([], false)).2) :=
    isPolyTime_comp hExY isPolyTime_not
  have hPrI : IsPolyTime (fun q : β => q.1.2[q.2]?.getD false) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd (isPolyTime_listGetD false)
  have hMkI : IsPolyTime (fun q : β => q.1.1.1.2[q.2]?.getD false) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hMask)
      isPolyTime_snd (isPolyTime_listGetD false)
  have hWithPreds : IsPolyTime (fun p : α × List Bool =>
      let mIdx := List.range p.1.1.1.1.1.length
      let cPos := mIdx.all (fun i => !(p.1.1.1.1.1[i]?.getD ([], false)).2 || p.2[i]?.getD false)
      let nCard := countBool (mIdx.map (fun i => !(p.1.1.1.1.1[i]?.getD ([], false)).2 && p.1.1.2[i]?.getD false))
      let keepCard := countBool (mIdx.map (fun i =>
        !(p.1.1.1.1.1[i]?.getD ([], false)).2 && p.1.1.2[i]?.getD false && p.2[i]?.getD false))
      let cNonempty := decide (nCard = 0) || decide (keepCard + 1 ≤ nCard)
      let cLarge := !(decide (p.1.1.1.2 ≤ nCard)) || decide (keepCard + p.1.1.1.1.2 ≤ nCard)
      cPos && cNonempty && cLarge) := by
    have hMI : IsPolyTime (fun p : α × List Bool => List.range p.1.1.1.1.1.length) :=
      isPolyTime_comp (f := Prod.fst) (g := fun p : α => List.range p.1.1.1.1.length) isPolyTime_fst hMIdx
    have hCPos : IsPolyTime (fun p : α × List Bool =>
        (List.range p.1.1.1.1.1.length).all (fun i => !(p.1.1.1.1.1[i]?.getD ([], false)).2 || p.2[i]?.getD false)) := by
      have h1 := isPolyTime_allCtx hMI (combineP hNotY hPrI isPolyTime_or)
      have heq : (fun p : α × List Bool =>
          (List.range p.1.1.1.1.1.length).all (fun i => !(p.1.1.1.1.1[i]?.getD ([], false)).2 || p.2[i]?.getD false)) =
          (fun p : α × List Bool =>
            listAll ((List.range p.1.1.1.1.1.length).map (fun i => !(p.1.1.1.1.1[i]?.getD ([], false)).2 || p.2[i]?.getD false))) :=
        funext (fun p => by unfold listAll; rw [listAll_foldl_eq, Bool.true_and, List.all_map]; rfl)
      rw [heq]; exact h1
    have hNCard := isPolyTime_comp
      (isPolyTime_mapCtx hMI (combineP hNotY hMkI isPolyTime_and)) isPolyTime_countBool
    have hKCard := isPolyTime_comp
      (isPolyTime_mapCtx hMI (combineP (combineP hNotY hMkI isPolyTime_and) hPrI isPolyTime_and))
      isPolyTime_countBool
    have hCNonempty := combineP
      (combineP hNCard (isPolyTime_const 0) isPolyTime_eqNat)
      (combineP (combineP hKCard (isPolyTime_const 1) isPolyTime_addNat) hNCard isPolyTime_leNat)
      isPolyTime_or
    have hCLarge := combineP
      (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst hR6) hNCard isPolyTime_leNat) isPolyTime_not)
      (combineP (combineP hKCard (isPolyTime_comp isPolyTime_fst hR3) isPolyTime_addNat) hNCard isPolyTime_leNat)
      isPolyTime_or
    exact combineP (combineP hCPos hCNonempty isPolyTime_and) hCLarge isPolyTime_and
  exact isPolyTime_comp (isPolyTime_pair isPolyTime_id hPreds) hWithPreds

abbrev GreedyCtx :=
  (((List Bool × List (List Bool × Bool)) × (ℕ × ℕ)) × (List ℕ × List (List Bool)))

lemma isPolyTime_greedyStep {F G : Bool → List Bool → List Bool}
    (hF : ∀ k, IsPolyTime (F k)) (hG : ∀ k, IsPolyTime (G k)) :
    IsPolyTime (fun q : (GreedyCtx × (List (Bool × List Bool) × List Bool)) × ℕ =>
      greedyStep F G q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2.1 q.1.1.2.2 q.1.2) := by
  let γ := (GreedyCtx × (List (Bool × List Bool) × List Bool)) × ℕ
  have hCtx : IsPolyTime (fun q : γ => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hTrain : IsPolyTime (fun q : γ => q.1.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hExs : IsPolyTime (fun q : γ => q.1.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hR3 : IsPolyTime (fun q : γ => q.1.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hR6 : IsPolyTime (fun q : γ => q.1.1.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
  have hRIdx : IsPolyTime (fun q : γ => q.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_snd) isPolyTime_fst
  have hSeeds : IsPolyTime (fun q : γ => q.1.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_snd) isPolyTime_snd
  have hCh : IsPolyTime (fun q : γ => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hMask : IsPolyTime (fun q : γ => q.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  -- Build cands
  have hCands : IsPolyTime (fun q : γ =>
      ([false, true]).flatMap (fun k =>
        q.1.1.2.2.map (fun sd =>
          let s := F k (tuple [q.1.1.1.1.1, q.1.2.2, sd])
          (k, sliceList s 0 q.1.1.2.1)))) := by
    let δ := (γ × Bool) × List Bool
    have hQ : IsPolyTime (fun r : δ => r.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hK : IsPolyTime (fun r : δ => r.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hSd : IsPolyTime (fun r : δ => r.2) := isPolyTime_snd
    have hTup3 : IsPolyTime (fun r : δ => tuple [r.1.1.1.1.1.1.1, r.1.1.1.2.2, r.2]) :=
      isPolyTime_comp
        (combineP (isPolyTime_comp hQ hTrain)
          (combineP (isPolyTime_comp hQ hMask) (isPolyTime_comp hSd isPolyTime_singleton) isPolyTime_cons)
          isPolyTime_cons)
        isPolyTime_tuple
    have hFk : IsPolyTime (fun r : δ => F r.1.2 (tuple [r.1.1.1.1.1.1.1, r.1.1.1.2.2, r.2])) := by
      have heq : (fun r : δ => F r.1.2 (tuple [r.1.1.1.1.1.1.1, r.1.1.1.2.2, r.2])) =
          (fun r : δ => if r.1.2 = true then F true (tuple [r.1.1.1.1.1.1.1, r.1.1.1.2.2, r.2])
            else F false (tuple [r.1.1.1.1.1.1.1, r.1.1.1.2.2, r.2])) :=
        funext (fun r => by cases r.1.2 <;> rfl)
      rw [heq]
      exact isPolyTime_ite hK (isPolyTime_comp hTup3 (hF true)) (isPolyTime_comp hTup3 (hF false))
    have hSlice : IsPolyTime (fun r : δ =>
        sliceList (F r.1.2 (tuple [r.1.1.1.1.1.1.1, r.1.1.1.2.2, r.2])) 0 r.1.1.1.1.2.1) :=
      isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hFk (isPolyTime_const 0)) (isPolyTime_comp hQ hRIdx))
        isPolyTime_sliceList
    exact isPolyTime_flatMapCtx (isPolyTime_const [false, true])
      (isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst hSeeds)
        (isPolyTime_pair hK hSlice))
  -- Filter good candidates
  have hGood : IsPolyTime (fun q : γ =>
      (([false, true]).flatMap (fun k =>
        q.1.1.2.2.map (fun sd =>
          let s := F k (tuple [q.1.1.1.1.1, q.1.2.2, sd])
          (k, sliceList s 0 q.1.1.2.1)))).flatMap (fun cand =>
        if isOkCand G q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2.2 cand then [cand] else [])) :=
    isPolyTime_flatMapCtx hCands
      (isPolyTime_ite
        (isPolyTime_comp
          (isPolyTime_pair
            (isPolyTime_pair
              (isPolyTime_pair (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hExs)
                (isPolyTime_comp isPolyTime_fst hR3))
                (isPolyTime_comp isPolyTime_fst hR6))
              (isPolyTime_comp isPolyTime_fst hMask))
            isPolyTime_snd)
          (isPolyTime_isOkCand hG))
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_const []))
  -- Chosen = good.headD (false, rIdx.map (fun _ => false))
  have hDefault : IsPolyTime (fun q : γ => (false, q.1.1.2.1.map (fun _ => false))) :=
    isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_comp hRIdx (isPolyTime_map (isPolyTime_const false)))
  have hChosenIf : IsPolyTime (fun q : γ =>
      let cands := ([false, true]).flatMap (fun k =>
        q.1.1.2.2.map (fun sd =>
          let s := F k (tuple [q.1.1.1.1.1, q.1.2.2, sd])
          (k, sliceList s 0 q.1.1.2.1)))
      let good := cands.flatMap (fun cand =>
        if isOkCand G q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2.2 cand then [cand] else [])
      if good.isEmpty then (false, q.1.1.2.1.map (fun _ => false)) else good.headD (false, [])) :=
    isPolyTime_ite (isPolyTime_comp hGood isPolyTime_isEmpty) hDefault
      (isPolyTime_comp hGood (isPolyTime_headD (false, [])))
  have hChosenEq : ∀ (q : γ),
      (let cands := ([false, true]).flatMap (fun k =>
        q.1.1.2.2.map (fun sd =>
          let s := F k (tuple [q.1.1.1.1.1, q.1.2.2, sd])
          (k, sliceList s 0 q.1.1.2.1)))
      let good := cands.flatMap (fun cand =>
        if isOkCand G q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2.2 cand then [cand] else [])
      good.headD (false, q.1.1.2.1.map (fun _ => false))) =
      (let cands := ([false, true]).flatMap (fun k =>
        q.1.1.2.2.map (fun sd =>
          let s := F k (tuple [q.1.1.1.1.1, q.1.2.2, sd])
          (k, sliceList s 0 q.1.1.2.1)))
      let good := cands.flatMap (fun cand =>
        if isOkCand G q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2.2 cand then [cand] else [])
      if good.isEmpty then (false, q.1.1.2.1.map (fun _ => false)) else good.headD (false, [])) := by
    intro q; dsimp only; cases _ : List.flatMap _ _ <;> rfl
  have hChosen' : IsPolyTime (fun q : γ =>
      let cands := ([false, true]).flatMap (fun k =>
        q.1.1.2.2.map (fun sd =>
          let s := F k (tuple [q.1.1.1.1.1, q.1.2.2, sd])
          (k, sliceList s 0 q.1.1.2.1)))
      let good := cands.flatMap (fun cand =>
        if isOkCand G q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2.2 cand then [cand] else [])
      good.headD (false, q.1.1.2.1.map (fun _ => false))) := by
    have heq := funext hChosenEq
    rw [heq]; exact hChosenIf
  have hMask' : IsPolyTime (fun q : γ =>
      let chosen :=
        let cands := ([false, true]).flatMap (fun k =>
          q.1.1.2.2.map (fun sd =>
            let s := F k (tuple [q.1.1.1.1.1, q.1.2.2, sd])
            (k, sliceList s 0 q.1.1.2.1)))
        let good := cands.flatMap (fun cand =>
          if isOkCand G q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2.2 cand then [cand] else [])
        good.headD (false, q.1.1.2.1.map (fun _ => false))
      (List.range q.1.1.1.1.2.length).map (fun i =>
        q.1.2.2[i]?.getD false && evalCand G chosen (q.1.1.1.1.2[i]?.getD ([], false)).1)) :=
    isPolyTime_mapCtx
      (isPolyTime_comp (f := fun q : γ => q.1.1.1.1.2)
        (g := fun xs : List (List Bool × Bool) => List.range xs.length) hExs isPolyTime_listIndices)
      (combineP
        (combineP (isPolyTime_comp isPolyTime_fst hMask) isPolyTime_snd (isPolyTime_listGetD false))
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hChosen')
            (isPolyTime_comp
              (combineP (isPolyTime_comp isPolyTime_fst hExs) isPolyTime_snd (isPolyTime_listGetD ([], false)))
              isPolyTime_fst))
          (isPolyTime_evalCand hG))
        isPolyTime_and)
  exact isPolyTime_pair
    (combineP hCh (isPolyTime_comp hChosen' isPolyTime_singleton) isPolyTime_append)
    hMask'

lemma greedy_fold_bound (F G : Bool → List Bool → List Bool) :
    let Pbound : Polynomial ℕ := Polynomial.C 100 * (Polynomial.X + Polynomial.C 2) ^ 2
    ∀ (ctx : GreedyCtx) (done rem : List ℕ),
      (bitEncode (done.foldl
        (fun st _ => greedyStep F G ctx.1.1.1 ctx.1.1.2 ctx.1.2.1 ctx.1.2.2 ctx.2.1 ctx.2.2 st)
        ([], ctx.1.1.2.map (fun _ => true)))).length ≤
        Pbound.eval (bitEncode (ctx, done ++ rem)).length := by
  intro Pbound ctx done rem
  rcases ctx with ⟨⟨⟨trainNB, exs⟩, r3, r6⟩, rIdx, seeds⟩
  let N := (bitEncode (((((trainNB, exs), (r3, r6)), (rIdx, seeds)), done ++ rem))).length
  have hDoneLe : done.length ≤ N := by
    have h1 : (done ++ rem).length ≤ (bitEncode (done ++ rem)).length := bitEncode_list_length_le _
    dsimp only [N]; rw [FPBridge.bitEncode_pair_len]; simp at h1; omega
  have hExsLe : exs.length ≤ N := by
    have h1 : exs.length ≤ (bitEncode exs).length := bitEncode_list_length_le _
    dsimp only [N]; simp only [FPBridge.bitEncode_pair_len]; omega
  have hRIdxLe : rIdx.length ≤ N := by
    have h1 : rIdx.length ≤ (bitEncode rIdx).length := bitEncode_list_length_le _
    dsimp only [N]; simp only [FPBridge.bitEncode_pair_len]; omega
  have hInv : ∀ (d : List ℕ),
      let st := d.foldl (fun s _ => greedyStep F G trainNB exs r3 r6 rIdx seeds s)
        ([], exs.map (fun _ => true))
      st.1.length = d.length ∧
      (∀ ku ∈ st.1, ku.2.length = rIdx.length) ∧
      st.2.length = exs.length := by
    intro d
    induction d using List.reverseRecOn with
    | nil => simp
    | append_singleton prefD x ih =>
      obtain ⟨hl, hu, hm⟩ := ih
      set st0 := prefD.foldl (fun s _ => greedyStep F G trainNB exs r3 r6 rIdx seeds s)
        ([], exs.map (fun _ => true))
      have hFold : (prefD ++ [x]).foldl (fun s _ => greedyStep F G trainNB exs r3 r6 rIdx seeds s)
          ([], exs.map (fun _ => true)) = greedyStep F G trainNB exs r3 r6 rIdx seeds st0 := by
        simp [st0]
      rw [hFold]
      dsimp only [greedyStep]
      refine ⟨by rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, hl], ?_, by simp⟩
      intro ku hku
      simp only [List.mem_append, List.mem_singleton] at hku
      rcases hku with h1 | rfl
      · exact hu ku h1
      · set good := (([false, true]).flatMap (fun k =>
            seeds.map (fun sd => (k, sliceList (F k (tuple [trainNB, st0.2, sd])) 0 rIdx)))).flatMap
            (fun cand => if isOkCand G exs r3 r6 st0.2 cand then [cand] else [])
        cases hgood : good with
        | nil => simp
        | cons g0 gs =>
          have hmem : g0 ∈ good := by rw [hgood]; exact List.mem_cons_self ..
          simp only [good, List.mem_flatMap, List.mem_map] at hmem
          obtain ⟨cand, ⟨k, _, sd, _, rfl⟩, hcond⟩ := hmem
          split_ifs at hcond
          · simp only [List.mem_singleton] at hcond; subst hcond; exact sliceList_length ..
          · simp at hcond
  obtain ⟨hl, hu, hm⟩ := hInv done
  set st := done.foldl (fun s _ => greedyStep F G trainNB exs r3 r6 rIdx seeds s)
    ([], exs.map (fun _ => true))
  have hChBit : (bitEncode st.1).length ≤ (6 * N + 7) * N := by
    have h1 : (bitEncode st.1).length ≤ (2 * (3 * N + 3) + 1) * st.1.length := by
      apply bitEncode_list_len_le
      intro ku hku
      rcases ku with ⟨k0, u0⟩
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_bool_len, FPBridge.bitEncode_listBool_len]
      have hlen := hu (k0, u0) hku; dsimp only at hlen; omega
    have h2 : 2 * (3 * N + 3) + 1 = 6 * N + 7 := by omega
    rw [h2] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (by omega))
  have hMkBit : (bitEncode st.2).length ≤ 3 * N := by
    rw [FPBridge.bitEncode_listBool_len]; omega
  have hAccBit : (bitEncode st).length = 2 * (bitEncode st.1).length + 1 + (bitEncode st.2).length :=
    FPBridge.bitEncode_pair_len st.1 st.2
  have hEvalP : Pbound.eval N = 100 * (N + 2) ^ 2 := by
    dsimp only [Pbound]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
  change (bitEncode st).length ≤ Pbound.eval N
  rw [hAccBit, hEvalP]
  have hquad : 2 * ((6 * N + 7) * N) + 1 + 3 * N ≤ 100 * (N + 2) ^ 2 := by nlinarith
  omega

def parseLearnerInput (A b : ℕ) (ic : List Bool × List Bool) :
    (List Bool × GreedyCtx) × List ℕ :=
  let p0 := unframe ic.1
  let params := p0.1
  let rows := (unframe p0.2).1
  let p1 := unframe params
  let nUnary := p1.1
  let bUnary := (unframe p1.2).1
  let trainNB := tuple [tuple [nUnary, bUnary], rows]
  let n := nUnary.length
  let m := rows.length / (n + 1)
  let r := findRoot9 ic.1 m
  let r3 := r * r * r
  let r6 := r3 * r3
  let r9 := r6 * r3
  let nIdx := List.range nUnary.length
  let mIdx := filterRange ic.1 m
  let rIdx := filterRange ic.1 r
  let examples := mIdx.map (fun i =>
    (sliceList rows (i * (n + 1)) nIdx, rows[i * (n + 1) + n]?.getD false))
  let s := polyBound A b r
  let sIdx := filterRange ic.2 s
  let seeds := (filterRange ic.1 (r9 + 4)).map (fun j => sliceList ic.2 (j * s) sIdx)
  let rounds := filterRange ic.1 (2 * r6)
  ((nUnary, (((trainNB, examples), (r3, r6)), (rIdx, seeds))), rounds)

lemma isPolyTime_parseLearnerInput (A b : ℕ) :
    IsPolyTime (parseLearnerInput A b) := by
  let α := List Bool × List Bool
  have hIn : IsPolyTime (fun ic : α => ic.1) := isPolyTime_fst
  have hCoins : IsPolyTime (fun ic : α => ic.2) := isPolyTime_snd
  have hP0 : IsPolyTime (fun ic : α => unframe ic.1) := isPolyTime_comp hIn isPolyTime_unframe
  have hParams : IsPolyTime (fun ic : α => (unframe ic.1).1) := isPolyTime_comp hP0 isPolyTime_fst
  have hRows : IsPolyTime (fun ic : α => (unframe (unframe ic.1).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hP0 isPolyTime_snd) isPolyTime_unframe) isPolyTime_fst
  have hP1 : IsPolyTime (fun ic : α => unframe (unframe ic.1).1) := isPolyTime_comp hParams isPolyTime_unframe
  have hNU : IsPolyTime (fun ic : α => (unframe (unframe ic.1).1).1) := isPolyTime_comp hP1 isPolyTime_fst
  have hBU : IsPolyTime (fun ic : α => (unframe (unframe (unframe ic.1).1).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hP1 isPolyTime_snd) isPolyTime_unframe) isPolyTime_fst
  have hTrainNB : IsPolyTime (fun ic : α =>
      tuple [tuple [(unframe (unframe ic.1).1).1, (unframe (unframe (unframe ic.1).1).2).1],
        (unframe (unframe ic.1).2).1]) :=
    isPolyTime_comp
      (combineP
        (isPolyTime_comp (combineP hNU (isPolyTime_comp hBU isPolyTime_singleton) isPolyTime_cons) isPolyTime_tuple)
        (isPolyTime_comp hRows isPolyTime_singleton) isPolyTime_cons)
      isPolyTime_tuple
  have hN : IsPolyTime (fun ic : α => (unframe (unframe ic.1).1).1.length) :=
    isPolyTime_comp hNU isPolyTime_listLength
  have hN1 : IsPolyTime (fun ic : α => (unframe (unframe ic.1).1).1.length + 1) :=
    combineP hN (isPolyTime_const 1) isPolyTime_addNat
  have hM : IsPolyTime (fun ic : α =>
      (unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1)) :=
    combineP (isPolyTime_comp hRows isPolyTime_listLength) hN1 isPolyTime_divNat
  have hR : IsPolyTime (fun ic : α =>
      findRoot9 ic.1 ((unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1))) :=
    combineP hIn hM isPolyTime_findRoot9
  have hR3 : IsPolyTime (fun ic : α =>
      let r := findRoot9 ic.1 ((unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1))
      r * r * r) :=
    combineP (combineP hR hR isPolyTime_mulNat) hR isPolyTime_mulNat
  have hR6 : IsPolyTime (fun ic : α =>
      let r := findRoot9 ic.1 ((unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1))
      (r * r * r) * (r * r * r)) :=
    combineP hR3 hR3 isPolyTime_mulNat
  have hR9 : IsPolyTime (fun ic : α =>
      let r := findRoot9 ic.1 ((unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1))
      ((r * r * r) * (r * r * r)) * (r * r * r)) :=
    combineP hR6 hR3 isPolyTime_mulNat
  have hNIdx : IsPolyTime (fun ic : α => List.range (unframe (unframe ic.1).1).1.length) :=
    isPolyTime_comp (f := fun ic : α => (unframe (unframe ic.1).1).1)
      (g := fun xs : List Bool => List.range xs.length) hNU isPolyTime_listIndices
  have hMIdx : IsPolyTime (fun ic : α =>
      filterRange ic.1 ((unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1))) :=
    combineP hIn hM isPolyTime_filterRange
  have hRIdx : IsPolyTime (fun ic : α =>
      filterRange ic.1 (findRoot9 ic.1 ((unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1)))) :=
    combineP hIn hR isPolyTime_filterRange
  have hExs : IsPolyTime (fun ic : α =>
      let rows := (unframe (unframe ic.1).2).1
      let nUnary := (unframe (unframe ic.1).1).1
      let n := nUnary.length
      let m := rows.length / (n + 1)
      (filterRange ic.1 m).map (fun i =>
        (sliceList rows (i * (n + 1)) (List.range nUnary.length), rows[i * (n + 1) + n]?.getD false))) :=
    isPolyTime_mapCtx hMIdx
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_pair
            (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hRows)
              (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst hN1) isPolyTime_mulNat))
            (isPolyTime_comp isPolyTime_fst hNIdx))
          isPolyTime_sliceList)
        (combineP (isPolyTime_comp isPolyTime_fst hRows)
          (combineP (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst hN1) isPolyTime_mulNat)
            (isPolyTime_comp isPolyTime_fst hN) isPolyTime_addNat)
          (isPolyTime_listGetD false)))
  have hS : IsPolyTime (fun ic : α =>
      polyBound A b (findRoot9 ic.1 ((unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1)))) :=
    isPolyTime_comp hR (isPolyTime_polyBoundNat A b)
  have hSIdx : IsPolyTime (fun ic : α =>
      filterRange ic.2 (polyBound A b (findRoot9 ic.1 ((unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1))))) :=
    combineP hCoins hS isPolyTime_filterRange
  have hSeeds : IsPolyTime (fun ic : α =>
      let r := findRoot9 ic.1 ((unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1))
      let r3 := r * r * r
      let r9 := (r3 * r3) * r3
      let s := polyBound A b r
      (filterRange ic.1 (r9 + 4)).map (fun j => sliceList ic.2 (j * s) (filterRange ic.2 s))) :=
    isPolyTime_mapCtx (combineP hIn (combineP hR9 (isPolyTime_const 4) isPolyTime_addNat) isPolyTime_filterRange)
      (isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hCoins)
            (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst hS) isPolyTime_mulNat))
          (isPolyTime_comp isPolyTime_fst hSIdx))
        isPolyTime_sliceList)
  have hRounds : IsPolyTime (fun ic : α =>
      let r := findRoot9 ic.1 ((unframe (unframe ic.1).2).1.length / ((unframe (unframe ic.1).1).1.length + 1))
      let r3 := r * r * r
      filterRange ic.1 (2 * (r3 * r3))) :=
    combineP hIn (combineP (isPolyTime_const 2) hR6 isPolyTime_mulNat) isPolyTime_filterRange
  exact isPolyTime_pair
    (isPolyTime_pair hNU
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hTrainNB hExs) (isPolyTime_pair hR3 hR6))
        (isPolyTime_pair hRIdx hSeeds)))
    hRounds

noncomputable def runParsedLearner (F G : Bool → List Bool → List Bool)
    (Mf : TM) (Bf kf : ℕ) (Mt : TM) (Bt kt : ℕ)
    (p : (List Bool × GreedyCtx) × List ℕ) : List Bool :=
  let nUnary := p.1.1
  let ctx := p.1.2
  let rounds := p.2
  let finalSt := rounds.foldl
    (fun st _ => greedyStep F G ctx.1.1.1 ctx.1.1.2 ctx.1.2.1 ctx.1.2.2 ctx.2.1 ctx.2.2 st)
    ([], ctx.1.1.2.map (fun _ => true))
  compileConjBC Mf Bf kf Mt Bt kt nUnary finalSt.1

lemma isPolyTime_runParsedLearner {F G : Bool → List Bool → List Bool}
    (hF : ∀ k, IsPolyTime (F k)) (hG : ∀ k, IsPolyTime (G k))
    (Mf : TM) (Bf kf : ℕ) (Mt : TM) (Bt kt : ℕ) :
    IsPolyTime (runParsedLearner F G Mf Bf kf Mt Bt kt) := by
  have hInitSt : IsPolyTime (fun ctx : GreedyCtx => ([], ctx.1.1.2.map (fun _ => true))) :=
    isPolyTime_pair (isPolyTime_const ([] : List (Bool × List Bool)))
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        (isPolyTime_map (isPolyTime_const true)))
  let Pbound : Polynomial ℕ := Polynomial.C 100 * (Polynomial.X + Polynomial.C 2) ^ 2
  have hFold := isPolyTime_foldlCtx hInitSt (isPolyTime_greedyStep hF hG) Pbound
    (greedy_fold_bound F G)
  have hChosen : IsPolyTime (fun p : (List Bool × GreedyCtx) × List ℕ =>
      (p.2.foldl
        (fun st _ => greedyStep F G p.1.2.1.1.1 p.1.2.1.1.2 p.1.2.1.2.1 p.1.2.1.2.2 p.1.2.2.1 p.1.2.2.2 st)
        ([], p.1.2.1.1.2.map (fun _ => true))).1) :=
    isPolyTime_comp
      (isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) hFold)
      isPolyTime_fst
  exact isPolyTime_comp
    (f := fun p : (List Bool × GreedyCtx) × List ℕ =>
      (p.1.1, (p.2.foldl
        (fun st _ => greedyStep F G p.1.2.1.1.1 p.1.2.1.1.2 p.1.2.1.2.1 p.1.2.1.2.2 p.1.2.2.1 p.1.2.2.2 st)
        ([], p.1.2.1.1.2.map (fun _ => true))).1))
    (g := fun q : List Bool × List (Bool × List Bool) => compileConjBC Mf Bf kf Mt Bt kt q.1 q.2)
    (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hChosen)
    (isPolyTime_compileConjBC Mf Bf kf Mt Bt kt)

noncomputable def learnerFun (F G : Bool → List Bool → List Bool)
    (Mf : TM) (Bf kf : ℕ) (Mt : TM) (Bt kt : ℕ) (A b : ℕ)
    (input coins : List Bool) : List Bool :=
  runParsedLearner F G Mf Bf kf Mt Bt kt (parseLearnerInput A b (input, coins))

lemma isPolyTime_learnerTuple {F G : Bool → List Bool → List Bool}
    (hF : ∀ k, IsPolyTime (F k)) (hG : ∀ k, IsPolyTime (G k))
    (Mf : TM) (Bf kf : ℕ) (Mt : TM) (Bt kt : ℕ) (A b : ℕ) :
    IsPolyTime (fun z : List Bool =>
      let p := unframe z
      learnerFun F G Mf Bf kf Mt Bt kt A b p.1 (unframe p.2).1) := by
  have hLearner : IsPolyTime (fun ic : List Bool × List Bool =>
      learnerFun F G Mf Bf kf Mt Bt kt A b ic.1 ic.2) := by
    have hEq : (fun ic : List Bool × List Bool => learnerFun F G Mf Bf kf Mt Bt kt A b ic.1 ic.2) =
        fun ic => runParsedLearner F G Mf Bf kf Mt Bt kt (parseLearnerInput A b ic) := by
      funext ⟨a, c⟩; rfl
    rw [hEq]
    exact isPolyTime_comp (isPolyTime_parseLearnerInput A b)
      (isPolyTime_runParsedLearner hF hG Mf Bf kf Mt Bt kt)
  have hOut : IsPolyTime (fun z : List Bool =>
      ((unframe z).1, (unframe (unframe z).2).1)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_unframe isPolyTime_fst)
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_unframe isPolyTime_snd) isPolyTime_unframe) isPolyTime_fst)
  exact isPolyTime_comp
    (f := fun z : List Bool => ((unframe z).1, (unframe (unframe z).2).1))
    (g := fun ic : List Bool × List Bool => learnerFun F G Mf Bf kf Mt Bt kt A b ic.1 ic.2)
    hOut hLearner

/-! ### 4C. Semantic Correctness of Parsing, Greedy Selection, and Coin Splitting -/

lemma unframe_tuple2 (a b : List Bool) :
    let p := unframe (tuple [a, b])
    p.1 = a ∧ (unframe p.2).1 = b := by
  have h1 : tuple [a, b] = frame a ++ (frame b ++ []) := by simp [tuple]
  dsimp only
  rw [h1, unframe_frame_append, unframe_frame_append]
  exact ⟨rfl, rfl⟩

lemma unframe_tuple3 (a b c : List Bool) :
    let p := unframe (tuple [a, b, c])
    p.1 = a ∧ (unframe p.2).1 = b := by
  have h1 : tuple [a, b, c] = frame a ++ (frame b ++ frame c) := by simp [tuple]
  dsimp only
  rw [h1, unframe_frame_append, unframe_frame_append]
  exact ⟨rfl, rfl⟩

lemma list_ofFn_eq_map_range {m : ℕ} {α : Type*} (f : Fin m → α) (d : α) :
    List.ofFn f = (List.range m).map (fun j => if hj : j < m then f ⟨j, hj⟩ else d) := by
  apply List.ext_getElem
  · simp [List.length_ofFn]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp [List.getElem_ofFn, hi1]

lemma trainingRows_eq_flatMap {n m : ℕ} (f : Cube n → Bool) (xs : Fin m → Cube n) :
    (List.ofFn (fun j => (List.ofFn (xs j)) ++ [f (xs j)])).flatten =
      (List.range m).flatMap (fun j =>
        if hj : j < m then List.ofFn (xs ⟨j, hj⟩) ++ [f (xs ⟨j, hj⟩)] else []) := by
  rw [list_ofFn_eq_map_range _ [], List.flatten_eq_flatMap, List.flatMap_map]
  rfl

lemma trainingRows_length {n m : ℕ} (f : Cube n → Bool) (xs : Fin m → Cube n) :
    ((List.ofFn (fun i => (List.ofFn (xs i)) ++ [f (xs i)])).flatten).length = m * (n + 1) := by
  rw [trainingRows_eq_flatMap, flatMap_constLen_length _ _ (n + 1) (fun j hj => by
    rw [List.mem_range] at hj; simp [hj, List.length_ofFn]), List.length_range]

lemma trainingRows_getElem? {n m : ℕ} (f : Cube n → Bool) (xs : Fin m → Cube n)
    (i : Fin m) :
    let rows := (List.ofFn (fun j => (List.ofFn (xs j)) ++ [f (xs j)])).flatten
    sliceList rows (i.val * (n + 1)) (List.range n) = List.ofFn (xs i) ∧
    rows[i.val * (n + 1) + n]?.getD false = f (xs i) := by
  intro rows
  have hrowEq : rows = (List.range m).flatMap (fun j =>
      if hj : j < m then List.ofFn (xs ⟨j, hj⟩) ++ [f (xs ⟨j, hj⟩)] else []) :=
    trainingRows_eq_flatMap f xs
  have hblkLen : ∀ j < m,
      (if hj : j < m then List.ofFn (xs ⟨j, hj⟩) ++ [f (xs ⟨j, hj⟩)] else []).length = n + 1 := by
    intro j hj; simp [hj, List.length_ofFn]
  constructor
  · apply List.ext_getElem
    · simp [sliceList, List.length_ofFn]
    · intro t ht1 ht2
      simp only [sliceList, List.length_map, List.length_range] at ht1
      simp only [sliceList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [hrowEq, flatMap_range_getElem? m (n + 1) _ hblkLen i.isLt (by omega)]
      rw [dif_pos i.isLt, List.getElem?_append_left (by rw [List.length_ofFn]; exact ht1),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact ht1), List.getElem_ofFn,
        Option.getD_some]
  · rw [hrowEq, flatMap_range_getElem? m (n + 1) _ hblkLen i.isLt (by omega)]
    rw [dif_pos i.isLt, List.getElem?_append_right (by rw [List.length_ofFn]),
      List.length_ofFn, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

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

lemma isOkCand_iff {n r : ℕ} (G : Bool → List Bool → List Bool)
    (f : Cube n → Bool) (xs : Fin (r ^ 9) → Cube n)
    (mask : Cube (r ^ 9)) (v : Bool × Cube r) :
    let examples := (List.range (r ^ 9)).map (fun i =>
      if hi : i < r ^ 9 then (List.ofFn (xs ⟨i, hi⟩), f (xs ⟨i, hi⟩)) else ([], false))
    let g := fun (u : Bool × Cube r) (x : Cube n) =>
      (G u.1 (tuple [List.ofFn u.2, List.ofFn x])).head?.getD false
    let N := Finset.univ.filter (fun i : Fin (r ^ 9) => f (xs i) = false ∧ mask i = true)
    isOkCand G examples (r * r * r) ((r * r * r) * (r * r * r)) (List.ofFn mask) (v.1, List.ofFn v.2) = true ↔
      (∀ i, f (xs i) = true → g v (xs i) = true) ∧
      (N.Nonempty → (N.filter (fun i => g v (xs i) = true)).card < N.card) ∧
      (r ^ 6 ≤ N.card → (N.filter (fun i => g v (xs i) = true)).card + r ^ 3 ≤ N.card) := by
  intro examples g N
  unfold isOkCand
  have hExLen : examples.length = r ^ 9 := by simp [examples]
  have hExGet : ∀ i : Fin (r ^ 9), examples[i.val]?.getD ([], false) = (List.ofFn (xs i), f (xs i)) := by
    intro i; simp [examples, i.isLt]
  have hMkGet : ∀ i : Fin (r ^ 9), (List.ofFn mask)[i.val]?.getD false = mask i := by
    intro i; rw [List.getElem?_eq_getElem (by simp [List.length_ofFn, i.isLt]), List.getElem_ofFn, Option.getD_some]
  have hPrGet : ∀ i : Fin (r ^ 9),
      (examples.map (fun ex => evalCand G (v.1, List.ofFn v.2) ex.1))[i.val]?.getD false = g v (xs i) := by
    intro i
    rw [List.getElem?_map]
    have hge : examples[i.val]? = some (List.ofFn (xs i), f (xs i)) := by
      simp [examples, i.isLt]
    rw [hge, Option.map_some, Option.getD_some]
    rfl
  -- Check `cPos`
  have hcPos : (List.range examples.length).all (fun i =>
      !(examples[i]?.getD ([], false)).2 ||
        (examples.map (fun ex => evalCand G (v.1, List.ofFn v.2) ex.1))[i]?.getD false) = true ↔
      ∀ i : Fin (r ^ 9), f (xs i) = true → g v (xs i) = true := by
    rw [hExLen, List.all_eq_true]
    constructor
    · intro h i hfi
      have hi := h i.val (List.mem_range.mpr i.isLt)
      rw [hExGet i, hPrGet i, hfi] at hi
      simpa using hi
    · intro h i hi
      rw [List.mem_range] at hi
      rw [hExGet ⟨i, hi⟩, hPrGet ⟨i, hi⟩]
      cases hfi : f (xs ⟨i, hi⟩)
      · simp
      · simp [h ⟨i, hi⟩ hfi]
  -- Check `nCard`
  have hnCard : countBool ((List.range examples.length).map (fun i =>
      !(examples[i]?.getD ([], false)).2 && (List.ofFn mask)[i]?.getD false)) = N.card := by
    rw [hExLen]
    have hmap : (List.range (r ^ 9)).map (fun i =>
        !(examples[i]?.getD ([], false)).2 && (List.ofFn mask)[i]?.getD false) =
        (List.range (r ^ 9)).map (fun i =>
          if hi : i < r ^ 9 then (!(f (xs ⟨i, hi⟩)) && mask ⟨i, hi⟩) else false) := by
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      rw [dif_pos hi, hExGet ⟨i, hi⟩, hMkGet ⟨i, hi⟩]
    rw [hmap, countBool_fin_eq_card (P := fun i : Fin (r ^ 9) => !(f (xs i)) && mask i)]
    congr 1; ext i; simp [N, Bool.and_eq_true]
  -- Check `keepCard`
  have hkeepCard : countBool ((List.range examples.length).map (fun i =>
      !(examples[i]?.getD ([], false)).2 && (List.ofFn mask)[i]?.getD false &&
        (examples.map (fun ex => evalCand G (v.1, List.ofFn v.2) ex.1))[i]?.getD false)) =
      (N.filter (fun i => g v (xs i) = true)).card := by
    rw [hExLen]
    have hmap : (List.range (r ^ 9)).map (fun i =>
        !(examples[i]?.getD ([], false)).2 && (List.ofFn mask)[i]?.getD false &&
          (examples.map (fun ex => evalCand G (v.1, List.ofFn v.2) ex.1))[i]?.getD false) =
        (List.range (r ^ 9)).map (fun i =>
          if hi : i < r ^ 9 then (!(f (xs ⟨i, hi⟩)) && mask ⟨i, hi⟩ && g v (xs ⟨i, hi⟩)) else false) := by
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      rw [dif_pos hi, hExGet ⟨i, hi⟩, hMkGet ⟨i, hi⟩, hPrGet ⟨i, hi⟩]
    rw [hmap, countBool_fin_eq_card (P := fun i : Fin (r ^ 9) => !(f (xs i)) && mask i && g v (xs i))]
    congr 1; ext i; simp [N, Bool.and_eq_true, and_assoc]
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, hcPos, hnCard, hkeepCard]
  have hr3 : r * r * r = r ^ 3 := by ring
  have hr6 : (r * r * r) * (r * r * r) = r ^ 6 := by ring
  rw [hr6, hr3]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    ← Finset.card_pos]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun hpos => ?_, fun hge => ?_⟩
    · rcases h2 with h0 | hlt; omega; omega
    · rcases h3 with hlt | hle; exact absurd hge hlt; exact hle
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · by_cases h0 : N.card = 0
      · exact Or.inl h0
      · right; have := h2 (by omega); omega
    · by_cases hge : r ^ 6 ≤ N.card
      · exact Or.inr (h3 hge)
      · exact Or.inl hge

def makeCoinSplit (m s tot : ℕ) (hle : m * s ≤ tot) :
    Cube tot ≃ (Fin m → Cube s) × Cube (tot - m * s) where
  toFun coins :=
    (fun j t => coins ⟨j.val * s + t.val, by
      have h1 : j.val * s + t.val < (j.val + 1) * s := by rw [Nat.succ_mul]; omega
      have h2 : (j.val + 1) * s ≤ m * s := Nat.mul_le_mul_right s (by omega)
      omega⟩,
     fun u => coins ⟨m * s + u.val, by omega⟩)
  invFun p := fun idx =>
    if h : idx.val < m * s then
      have hs : 0 < s := by
        by_contra h0
        have : s = 0 := by omega
        subst this; simp at h
      p.1 ⟨idx.val / s, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
        ⟨idx.val % s, Nat.mod_lt idx.val hs⟩
    else
      p.2 ⟨idx.val - m * s, by omega⟩
  left_inv coins := by
    funext idx
    dsimp only
    split_ifs with h
    · have hs : 0 < s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        rw [hs0, Nat.mul_zero] at h; omega
      congr 1; apply Fin.ext; dsimp only
      have hdm := Nat.div_add_mod idx.val s
      rw [Nat.mul_comm] at hdm; exact hdm
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    apply Prod.ext
    · funext j t
      have hlt : j.val * s + t.val < m * s := by
        have h1 : j.val * s + t.val < (j.val + 1) * s := by rw [Nat.succ_mul]; omega
        have h2 : (j.val + 1) * s ≤ m * s := Nat.mul_le_mul_right s (by omega)
        omega
      dsimp only
      rw [dif_pos hlt]
      have hs : 0 < s := by omega
      have hdiv : (j.val * s + t.val) / s = j.val := by
        rw [Nat.mul_comm j.val s, Nat.mul_add_div hs, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
      have hmod : (j.val * s + t.val) % s = t.val := by
        rw [Nat.mul_comm j.val s, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      exact congrArg₂ p1 (Fin.ext hdiv) (Fin.ext hmod)
    · funext u
      dsimp only
      rw [dif_neg (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega

end OMA.TwoHalfH3.Learner

/-! ## Part 5: Final Theorem `OMA.solution` -/

open OMA.S_g_learn_two_halfspaces_distribution_free
open OMA.TwoHalfH3.FPBridge OMA.TwoHalfH3.CookLevin OMA.TwoHalfH3.Learner in
theorem OMA.solution : OMA.R_g_learn_two_halfspaces_distribution_free_R1.H3 := by
  intro F G A b hF hG
  have hFp : ∀ k, OMA.TwoHalfH3.PT.ComplexityTheory.IsPolyTime (F k) := fun k => isPolyTime_of_FP (hF k)
  have hGp : ∀ k, OMA.TwoHalfH3.PT.ComplexityTheory.IsPolyTime (G k) := fun k => isPolyTime_of_FP (hG k)
  obtain ⟨Mf, Bf, kf, hMf⟩ := hG false
  obtain ⟨Mt, Bt, kt, hMt⟩ := hG true
  let L : Sampler := ⟨A + 1, b + 1, learnerFun F G Mf Bf kf Mt Bt kt A b⟩
  refine ⟨L, ?_, ?_⟩
  · -- fastSampler L
    let Fsam : Word → Word := fun z =>
      let p := unframe z
      learnerFun F G Mf Bf kf Mt Bt kt A b p.1 (unframe p.2).1
    refine ⟨Fsam, FP_of_isPolyTime (isPolyTime_learnerTuple hFp hGp Mf Bf kf Mt Bt kt A b), ?_⟩
    intro x r _
    dsimp only [Fsam, L]
    obtain ⟨h1, h2⟩ := unframe_tuple2 x r
    rw [h1, h2]
  · -- Correctness for every valid (n, B, r, e, f, xs)
    intro n B r e hn hr f xs input g
    let params := tuple [unary n, unary B, encRat e]
    let rows := (List.ofFn (fun i => (List.ofFn (xs i)) ++ [f (xs i)])).flatten
    have hRowsLen : rows.length = r ^ 9 * (n + 1) := trainingRows_length f xs
    have hInEq : input = tuple [params, rows] := rfl
    have hInLen : r ^ 9 * (n + 1) ≤ input.length := by
      rw [hInEq]
      simp only [tuple, frame, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, List.length_replicate, List.length_singleton]
      omega
    have hr9_ge4 : 4 ≤ r ^ 9 := by
      calc 4 ≤ r := hr
        _ = r ^ 1 := (Nat.pow_one r).symm
        _ ≤ r ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
    have hr_le_r9 : r ≤ r ^ 9 := by
      calc r = r ^ 1 := (Nat.pow_one r).symm
        _ ≤ r ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
    have h2r9_le : 2 * r ^ 9 ≤ input.length := by
      have : r ^ 9 * 2 ≤ r ^ 9 * (n + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hr6_le : 2 * r ^ 6 ≤ r ^ 9 := by
      have h1 : 2 ≤ r ^ 3 := by
        have : 4 ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hr 3
        omega
      have h2 : 2 * r ^ 6 ≤ r ^ 3 * r ^ 6 := Nat.mul_le_mul_right _ h1
      have h3 : r ^ 3 * r ^ 6 = r ^ 9 := by ring
      omega
    -- Coin budget check: `(r^9 + 4) * polyBound A b r ≤ randLen L input`
    have hCoinsLe : (r ^ 9 + 4) * polyBound A b r ≤ randLen L input := by
      dsimp only [randLen, L, polyBound]
      have h1 : r ^ 9 + 4 ≤ input.length + 1 := by omega
      have h2 : (r + 1) ^ b ≤ (input.length + 1) ^ b := Nat.pow_le_pow_left (by omega) b
      calc (r ^ 9 + 4) * (A * (r + 1) ^ b)
          = A * ((r ^ 9 + 4) * (r + 1) ^ b) := by ring
        _ ≤ A * ((input.length + 1) * (input.length + 1) ^ b) :=
            Nat.mul_le_mul_left A (Nat.mul_le_mul h1 h2)
        _ = A * (input.length + 1) ^ (b + 1) := by rw [Nat.pow_succ']
        _ ≤ (A + 1) * (input.length + 1) ^ (b + 1) := Nat.mul_le_mul_right _ (by omega)
    let s := polyBound A b r
    let d := randLen L input - (r ^ 9 + 4) * s
    let split := makeCoinSplit (r ^ 9 + 4) s (randLen L input) hCoinsLe
    refine ⟨d, split, ?_⟩
    intro coins
    -- Unpack `learnerFun` on `(input, List.ofFn coins)`
    have hUnfIn := unframe_tuple2 params rows
    have hUnfP := unframe_tuple3 (unary n) (unary B) (encRat e)
    have hNuLen : (unary n).length = n := List.length_replicate
    have hDiv : rows.length / (n + 1) = r ^ 9 := by
      rw [hRowsLen, Nat.mul_div_cancel _ (Nat.succ_pos n)]
    have hRoot : findRoot9 input (r ^ 9) = r := findRoot9_pow9 input r (by omega)
    have hr3Eq : r * r * r = r ^ 3 := by ring
    have hr6Eq : (r * r * r) * (r * r * r) = r ^ 6 := by ring
    have hr9Eq : ((r * r * r) * (r * r * r)) * (r * r * r) = r ^ 9 := by ring
    have hMIdx : filterRange input (r ^ 9) = List.range (r ^ 9) := filterRange_eq_range input (r ^ 9) (by omega)
    have hRIdx : filterRange input r = List.range r := filterRange_eq_range input r (by omega)
    have hSIdx : filterRange (List.ofFn coins) s = List.range s := by
      apply filterRange_eq_range
      rw [List.length_ofFn]
      have h1 : 1 * s ≤ (r ^ 9 + 4) * s := Nat.mul_le_mul_right s (by omega)
      have h2 : (r ^ 9 + 4) * s ≤ randLen L input := hCoinsLe
      simp only [one_mul] at h1; omega
    have hSeedIdx : filterRange input (r ^ 9 + 4) = List.range (r ^ 9 + 4) :=
      filterRange_eq_range input (r ^ 9 + 4) (by omega)
    have hRndIdx : filterRange input (2 * r ^ 6) = List.range (2 * r ^ 6) :=
      filterRange_eq_range input (2 * r ^ 6) (by omega)
    let examples := (List.range (r ^ 9)).map (fun i =>
      (sliceList rows (i * (n + 1)) (List.range n), rows[i * (n + 1) + n]?.getD false))
    have hExsEq : examples = (List.range (r ^ 9)).map (fun i =>
        if hi : i < r ^ 9 then (List.ofFn (xs ⟨i, hi⟩), f (xs ⟨i, hi⟩)) else ([], false)) := by
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      rw [dif_pos hi]
      obtain ⟨h1, h2⟩ := trainingRows_getElem? f xs ⟨i, hi⟩
      exact Prod.ext h1 h2
    let seeds := (List.range (r ^ 9 + 4)).map (fun j => sliceList (List.ofFn coins) (j * s) (List.range s))
    have hSeedGet : ∀ j : Fin (r ^ 9 + 4),
        seeds[j.val]?.getD [] = List.ofFn ((split coins).1 j) := by
      intro j
      simp only [seeds, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
      apply List.ext_getElem
      · simp [sliceList, List.length_ofFn]
      · intro t ht1 ht2
        simp only [sliceList, List.length_map, List.length_range] at ht1
        simp only [sliceList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hlt : j.val * s + t < randLen L input := by
          have h1 : j.val * s + t < (j.val + 1) * s := by rw [Nat.succ_mul]; omega
          have h2 : (j.val + 1) * s ≤ (r ^ 9 + 4) * s := Nat.mul_le_mul_right s (by omega)
          have h3 : (r ^ 9 + 4) * s ≤ randLen L input := hCoinsLe
          omega
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn,
          Option.getD_some]
        rfl
    let trainNB := trainingInput (tuple [unary n, unary B]) f xs
    let stepG := fun (st : List (Bool × List Bool) × List Bool) (_ : ℕ) =>
      greedyStep F G trainNB examples (r * r * r) ((r * r * r) * (r * r * r)) (List.range r) seeds st
    let initSt : List (Bool × List Bool) × List Bool := ([], examples.map (fun _ => true))
    -- Invariant for the `t`-prefix of rounds
    have hRoundInv : ∀ t : ℕ,
        let st := (List.range t).foldl stepG initSt
        st.1.length = t ∧
        (∀ ku ∈ st.1, ku.2.length = r) ∧
        st.2 = List.ofFn (fun i : Fin (r ^ 9) =>
          decide (∀ j ∈ Finset.range t,
            let ku := st.1[j]?.getD (false, [])
            (G ku.1 (tuple [ku.2, List.ofFn (xs i)])).head?.getD false = true)) := by
      intro t
      induction t with
      | zero =>
        dsimp only [List.range_zero, List.foldl_nil, initSt]
        refine ⟨rfl, by simp, ?_⟩
        apply List.ext_getElem
        · simp [examples]
        · intro i hi1 hi2; simp
      | succ t ih =>
        obtain ⟨hl, hu, hmk⟩ := ih
        set st := (List.range t).foldl stepG initSt
        have hFold : (List.range (t + 1)).foldl stepG initSt = stepG st t := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hFold]
        dsimp only [stepG, greedyStep]
        set cands := ([false, true]).flatMap (fun k =>
          seeds.map (fun sd => (k, sliceList (F k (tuple [trainNB, st.2, sd])) 0 (List.range r))))
        set good := cands.flatMap (fun cand =>
          if isOkCand G examples (r * r * r) ((r * r * r) * (r * r * r)) st.2 cand then [cand] else [])
        set ch := good.headD (false, (List.range r).map (fun _ => false))
        have hChLen : ch.2.length = r := by
          dsimp only [ch]
          cases hgood : good with
          | nil => simp
          | cons g0 gs =>
            have hmem : g0 ∈ good := by rw [hgood]; exact List.mem_cons_self ..
            simp only [good, cands, List.mem_flatMap, List.mem_map] at hmem
            obtain ⟨cand, ⟨k, _, sd, _, rfl⟩, hc⟩ := hmem
            split_ifs at hc
            · simp only [List.mem_singleton] at hc; subst hc
              simp [sliceList_length]
            · simp at hc
        refine ⟨by simp [hl], ?_, ?_⟩
        · intro ku hku
          simp only [List.mem_append, List.mem_singleton] at hku
          rcases hku with h1 | rfl
          · exact hu ku h1
          · exact hChLen
        · apply List.ext_getElem
          · simp [examples, List.length_ofFn]
          · intro i hi1 hi2
            simp only [List.length_map, List.length_range, examples] at hi1
            have hiR9 : i < r ^ 9 := hi1
            simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
            rw [hmk, List.getElem?_eq_getElem (by simp [List.length_ofFn, hiR9]), List.getElem_ofFn,
              Option.getD_some]
            have hExI : examples[i]?.getD ([], false) = (List.ofFn (xs ⟨i, hiR9⟩), f (xs ⟨i, hiR9⟩)) := by
              rw [hExsEq]; simp [hiR9]
            rw [hExI]
            dsimp only [evalCand]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_range]
            constructor
            · intro ⟨hprev, hnow⟩ j hj
              by_cases hjt : j < t
              · have hget : (st.1 ++ [ch])[j]? = st.1[j]? := List.getElem?_append_left (by omega)
                rw [hget]; exact hprev j hjt
              · have hjEq : j = t := by omega
                rw [hjEq]
                have hget : (st.1 ++ [ch])[t]? = some ch := by
                  rw [List.getElem?_append_right (by omega), hl, Nat.sub_self, List.getElem?_cons_zero]
                rw [hget, Option.getD_some]; exact hnow
            · intro hall
              refine ⟨fun j hjt => ?_, ?_⟩
              · have hget : (st.1 ++ [ch])[j]? = st.1[j]? := List.getElem?_append_left (by omega)
                have := hall j (by omega)
                rwa [hget] at this
              · have hget : (st.1 ++ [ch])[t]? = some ch := by
                  rw [List.getElem?_append_right (by omega), hl, Nat.sub_self, List.getElem?_cons_zero]
                have := hall t (by omega)
                rwa [hget, Option.getD_some] at this
    -- Final chosen list and circuit
    set finalSt := (List.range (2 * r ^ 6)).foldl stepG initSt
    have hFinalEq : L.sample input (List.ofFn coins) =
        compileConjBC Mf Bf kf Mt Bt kt (unary n) finalSt.1 := by
      dsimp only [L, learnerFun, runParsedLearner, parseLearnerInput]
      have hU1 : (unframe input).1 = params := hUnfIn.1
      have hU2 : (unframe (unframe input).2).1 = rows := hUnfIn.2
      have hU3 : (unframe params).1 = unary n := hUnfP.1
      have hU4 : (unframe (unframe params).2).1 = unary B := hUnfP.2
      rw [hU1, hU2, hU3, hU4, hNuLen, hDiv, hRoot, hr9Eq, hr6Eq, hr3Eq,
        hMIdx, hRIdx, hSIdx, hSeedIdx, hRndIdx]
      congr 1
      change (((List.range (2 * r ^ 6)).foldl
        (fun st _ => greedyStep F G trainNB examples (r ^ 3) (r ^ 6) (List.range r) seeds st) initSt).1) = finalSt.1
      dsimp only [finalSt, stepG]
      rw [hr6Eq, hr3Eq]
    obtain ⟨hFinLen, hFinU, _⟩ := hRoundInv (2 * r ^ 6)
    change finalSt.1.length = 2 * r ^ 6 at hFinLen
    obtain ⟨h, hValid, hIn, hOutLen, hCode, hPred⟩ :=
      compileConjBC_spec G Mf Bf kf hMf Mt Bt kt hMt n finalSt.1
    let c : ℕ → Bool × Cube r := fun j =>
      let ku := finalSt.1[j]?.getD (false, [])
      (ku.1, fun idx => ku.2[idx.val]?.getD false)
    have hcList : ∀ j < 2 * r ^ 6,
        let ku := finalSt.1[j]?.getD (false, [])
        List.ofFn (c j).2 = ku.2 := by
      intro j hj
      have hjL : j < finalSt.1.length := by rw [hFinLen]; exact hj
      have hkuLen : (finalSt.1[j]?.getD (false, [])).2.length = r := by
        rw [List.getElem?_eq_getElem hjL, Option.getD_some]
        exact hFinU _ (List.getElem_mem hjL)
      apply List.ext_getElem
      · simp [List.length_ofFn, hkuLen]
      · intro idx hi1 hi2
        simp only [List.length_ofFn] at hi1
        simp only [c, List.getElem_ofFn]
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    -- Prefix preservation: for `t ≤ 2 * r ^ 6`, `((List.range t).foldl stepG initSt).1 = finalSt.1.take t`
    have hTakeEq : ∀ t ≤ 2 * r ^ 6,
        ((List.range t).foldl stepG initSt).1 = finalSt.1.take t := by
      intro t ht
      have hsp : List.range (2 * r ^ 6) = List.range t ++ (List.range (2 * r ^ 6 - t)).map (fun k => t + k) := by
        apply List.ext_getElem
        · simp; omega
        · intro idx hi1 hi2
          by_cases hlt : idx < t
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]; simp; omega
      have hSuf : ∀ (l : List ℕ) (st0 : List (Bool × List Bool) × List Bool),
          ∃ suf, (l.foldl stepG st0).1 = st0.1 ++ suf := by
        intro l
        induction l using List.reverseRecOn with
        | nil => intro st0; exact ⟨[], by simp⟩
        | append_singleton pL x ih =>
          intro st0
          obtain ⟨suf, hsuf⟩ := ih st0
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact ⟨suf ++ [_], by rw [show (stepG (pL.foldl stepG st0) x).1 = _ from greedyStep_fst .., hsuf, List.append_assoc]⟩
      obtain ⟨suf, hsuf⟩ := hSuf ((List.range (2 * r ^ 6 - t)).map (fun k => t + k))
        ((List.range t).foldl stepG initSt)
      have hEq : finalSt.1 = ((List.range t).foldl stepG initSt).1 ++ suf := by
        dsimp only [finalSt]
        rw [hsp, List.foldl_append]
        exact hsuf
      rw [hEq, List.take_left' (hRoundInv t).1]
    refine ⟨c, h, hValid, hIn, hOutLen, hCode.trans hFinalEq.symm, ?_, ?_⟩
    · -- Conjunction semantics
      intro x
      rw [hPred x, hFinLen]
      constructor
      · intro hall j hj
        rw [Finset.mem_range] at hj
        have h1 := hall j hj
        dsimp only [g, c]
        rwa [hcList j hj]
      · intro hall j hj
        have h1 := hall j (Finset.mem_range.mpr hj)
        dsimp only [g, c] at h1
        rwa [hcList j hj] at h1
    · -- Greedy optimality at every round `t < 2 * r ^ 6`
      intro t ht mask N ok k j hOkCand
      obtain ⟨hStLen, _, hStMask⟩ := hRoundInv t
      have hStTake := hTakeEq t (by omega)
      have hStNext := hTakeEq (t + 1) (by omega)
      have hFoldNext : (List.range (t + 1)).foldl stepG initSt =
          stepG ((List.range t).foldl stepG initSt) t := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range t).foldl stepG initSt = st at hStLen hStMask hStTake hFoldNext
      -- Show `st.2 = List.ofFn mask`
      have hMaskEq : st.2 = List.ofFn mask := by
        rw [hStMask]
        apply congrArg List.ofFn
        funext i
        dsimp only [mask, g]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro hall j0 hj0
          have hj0Lt : j0 < t := Finset.mem_range.mp hj0
          have h1 := hall j0 hj0
          have hget : st.1[j0]? = finalSt.1[j0]? := by
            rw [hStTake, List.getElem?_take_of_lt hj0Lt]
          rw [hget] at h1
          have hcl := hcList j0 (by omega)
          dsimp only [c]
          rwa [hcl]
        · intro hall j0 hj0
          have hj0Lt : j0 < t := Finset.mem_range.mp hj0
          have h1 := hall j0 hj0
          have hget : st.1[j0]? = finalSt.1[j0]? := by
            rw [hStTake, List.getElem?_take_of_lt hj0Lt]
          rw [hget]
          have hcl := hcList j0 (by omega)
          dsimp only [c] at h1
          rwa [hcl] at h1
      -- Show `c t` equals the candidate chosen at round `t`
      have hGetT : finalSt.1[t]? = some
          ((((([false, true]).flatMap (fun k' =>
            seeds.map (fun sd => (k', sliceList (F k' (tuple [trainNB, st.2, sd])) 0 (List.range r))))).flatMap
            (fun cand => if isOkCand G examples (r * r * r) ((r * r * r) * (r * r * r)) st.2 cand then [cand] else [])).headD
            (false, (List.range r).map (fun _ => false)))) := by
        have h1 : (finalSt.1.take (t + 1))[t]? = finalSt.1[t]? :=
          List.getElem?_take_of_lt (Nat.lt_succ_self t)
        rw [← h1, ← hStNext, hFoldNext, show (stepG st t).1 = _ from greedyStep_fst ..,
          List.getElem?_append_right (by rw [hStLen]), hStLen, Nat.sub_self, List.getElem?_cons_zero]
      -- The passing candidate `(k, u)` from `(k, j)` is in `good`!
      let sOut := F k (tuple [trainNB, List.ofFn mask, List.ofFn ((split coins).1 j)])
      let uCand : Cube r := fun idx => sOut[idx.val]?.getD false
      have hSliceU : sliceList sOut 0 (List.range r) = List.ofFn uCand := by
        apply List.ext_getElem
        · simp [sliceList, List.length_ofFn]
        · intro idx hi1 hi2
          simp [sliceList, uCand]
      have hCandMem : (k, List.ofFn uCand) ∈
          ([false, true]).flatMap (fun k' =>
            seeds.map (fun sd => (k', sliceList (F k' (tuple [trainNB, st.2, sd])) 0 (List.range r)))) := by
        rw [List.mem_flatMap]
        refine ⟨k, by cases k <;> simp, ?_⟩
        rw [List.mem_map]
        refine ⟨List.ofFn ((split coins).1 j), ?_, ?_⟩
        · rw [← hSeedGet j, List.getElem?_eq_getElem (by simp [seeds, j.isLt]), Option.getD_some]
          exact List.getElem_mem (by simp [seeds, j.isLt])
        · rw [hMaskEq]; exact Prod.ext rfl hSliceU
      have hCandOk : isOkCand G examples (r * r * r) ((r * r * r) * (r * r * r)) st.2 (k, List.ofFn uCand) = true := by
        rw [hMaskEq, hExsEq]
        exact (isOkCand_iff G f xs mask (k, uCand)).mpr hOkCand
      set good := (([false, true]).flatMap (fun k' =>
            seeds.map (fun sd => (k', sliceList (F k' (tuple [trainNB, st.2, sd])) 0 (List.range r))))).flatMap
            (fun cand => if isOkCand G examples (r * r * r) ((r * r * r) * (r * r * r)) st.2 cand then [cand] else [])
      have hGoodMem : (k, List.ofFn uCand) ∈ good := by
        rw [List.mem_flatMap]
        exact ⟨(k, List.ofFn uCand), hCandMem, by rw [if_pos hCandOk]; exact List.mem_singleton_self _⟩
      cases hGoodEq : good with
      | nil => rw [hGoodEq] at hGoodMem; cases hGoodMem
      | cons g0 gs =>
        have hg0Mem : g0 ∈ good := by rw [hGoodEq]; exact List.mem_cons_self ..
        have hg0Ok : isOkCand G examples (r * r * r) ((r * r * r) * (r * r * r)) st.2 g0 = true := by
          rw [List.mem_flatMap] at hg0Mem
          obtain ⟨cand, _, hcond⟩ := hg0Mem
          split_ifs at hcond with hok
          · simp only [List.mem_singleton] at hcond; subst hcond; exact hok
          · simp at hcond
        have hctEq : (c t).1 = g0.1 ∧ List.ofFn (c t).2 = g0.2 := by
          have h1 := hcList t ht
          rw [hGetT, hGoodEq, List.headD_cons, Option.getD_some] at h1
          refine ⟨?_, h1⟩
          dsimp only [c]
          rw [hGetT, hGoodEq, List.headD_cons, Option.getD_some]
        have hctOk : isOkCand G examples (r * r * r) ((r * r * r) * (r * r * r)) (List.ofFn mask)
            ((c t).1, List.ofFn (c t).2) = true := by
          rw [hctEq.1, hctEq.2, ← hMaskEq]; exact hg0Ok
        rw [hExsEq] at hctOk
        exact (isOkCand_iff G f xs mask (c t)).mp hctOk



