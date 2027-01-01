import OMAReductions.R_cqa_primary_key_dichotomy_R1
import Mathlib

/-!
Polynomial-Time Bounded Fixed-Point Evaluation Over Finite Relational Tables

Proves `OMA.R_cqa_primary_key_dichotomy_R1.H2`:
For fixed schema `(n, ar)`, fixed width bound `k`, and any first-order / bounded-subset
fixed-point formula `A` built from the 12 inductive constructors, the iterated least
fixed-point test `step^[(D.card + 1)^k] (fun _ => False) ∅` is decidable in polynomial
time both directly on encoded databases (`encFactList`) and in certificate mode on
`pairEnc w c` (accepting malformed databases).

Architecture:
- Part 1: `PolyTimeLib` (MIT, Formal Conjectures / Robert Thomas Collins / @istamenkovic)
  wrapped in `OMA.CqaPKH2.PT`, plus `RawBits` <-> `List Bool` TM2 bridge for Mathlib
  `Computability.encodingList Bool` and `Computability.encodingBoolBool`.
- Part 2: General `PolyTimeLib` list/equality/filter/dedup/submask/power-list combinators.
- Part 3: Linear-time streaming parsers for `pairEnc` and `encFactList` with `emitState`
  round-trip soundness and exact arity validation.
- Part 4: Bitmask representation of subsets of `D`, inductive `HasPolyEval` closure over
  all 12 constructors of `A` (including `Satisfies` via association-list matching and
  bounded subsets via `subMasks`).
- Part 5: Iterated fixed-point evaluator via `isPolyTime_foldlCtx` (with `B = Polynomial.X`),
  deciders for both `InP` languages, and `theorem OMA.solution`.
-/

-- Step cqa-primary-key-dichotomy.R1.H2: hypothesis H2 of reduction cqa-primary-key-dichotomy.R1
-- Credit: @fullstackzach

namespace OMA.CqaPKH2.PT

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
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩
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
  }⟩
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
  }⟩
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
  }⟩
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
  }⟩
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
  }⟩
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
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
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
  }⟩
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
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let C : FoldData := ⟨F.tm,G.tm,F.inputAlphabet,F.outputAlphabet,G.inputAlphabet,G.outputAlphabet⟩
  let P := Polynomial.X + F.time * Polynomial.C (maxPushes F.tm)
  refine ⟨{
    tm := C.pipeTM
    inputAlphabet := F.inputAlphabet
    outputAlphabet := G.outputAlphabet
    time := F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P
    outputsFun := fun x => ?_
  }⟩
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
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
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
            time := 1, outputsFun := fun b => ⟨⟨1,?_⟩,by simp⟩ }⟩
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
  }⟩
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
  }⟩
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
  }⟩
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
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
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
theorem isPolyTime_intToNat : IsPolyTime Int.toNat :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intNegToNat : IsPolyTime (fun z : ℤ => (-z).toNat) :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intFromPair : IsPolyTime (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => (p.1 - p.2, p.2 - p.1)) :=
    isPolyTime_pair isPolyTime_subNat
      (combineP isPolyTime_snd isPolyTime_fst isPolyTime_subNat)
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro ⟨a, b⟩
  change bitEncode ((((a : ℤ) - (b : ℤ)).toNat, (-((a : ℤ) - (b : ℤ))).toNat)) =
    bitEncode (a - b, b - a)
  congr 1; ext <;> dsimp only <;> omega
theorem isPolyTime_natToInt : IsPolyTime (fun n : ℕ => (n : ℤ)) := by
  have h1 : IsPolyTime (fun n : ℕ => (n, (0 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (0 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro n
  change bitEncode (((n : ℤ).toNat, (-(n : ℤ)).toNat)) = bitEncode (n, (0 : ℕ))
  congr 1; ext <;> dsimp only <;> omega
theorem isPolyTime_negInt : IsPolyTime (fun z : ℤ => -z) := by
  have h1 : IsPolyTime (fun z : ℤ => ((-z).toNat, z.toNat)) :=
    isPolyTime_pair isPolyTime_intNegToNat isPolyTime_intToNat
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((-z).toNat, (-(-z)).toNat)) = bitEncode ((-z).toNat, z.toNat)
  rw [neg_neg]
theorem isPolyTime_addInt : IsPolyTime (fun p : ℤ × ℤ => p.1 + p.2) := by
  have hPos : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + p.2.toNat) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat)
      isPolyTime_addNat
  have hNeg : IsPolyTime (fun p : ℤ × ℤ => (-p.1).toNat + (-p.2).toNat) :=
    combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat)
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) :=
    combineP hPos hNeg isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) =
      (fun p : ℤ × ℤ => p.1 + p.2) := by
    funext ⟨a, b⟩; omega
  exact heq ▸ h1
theorem isPolyTime_subInt : IsPolyTime (fun p : ℤ × ℤ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => p.1 + (-p.2)) :=
    combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negInt)
      isPolyTime_addInt
  have heq : (fun p : ℤ × ℤ => p.1 + (-p.2)) = (fun p : ℤ × ℤ => p.1 - p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1
theorem isPolyTime_mulInt : IsPolyTime (fun p : ℤ × ℤ => p.1 * p.2) := by
  let aPos : ℤ × ℤ → ℕ := fun p => p.1.toNat
  let aNeg : ℤ × ℤ → ℕ := fun p => (-p.1).toNat
  let bPos : ℤ × ℤ → ℕ := fun p => p.2.toNat
  let bNeg : ℤ × ℤ → ℕ := fun p => (-p.2).toNat
  have haPos : IsPolyTime aPos := isPolyTime_comp isPolyTime_fst isPolyTime_intToNat
  have haNeg : IsPolyTime aNeg :=
    isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat
  have hbPos : IsPolyTime bPos := isPolyTime_comp isPolyTime_snd isPolyTime_intToNat
  have hbNeg : IsPolyTime bNeg :=
    isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat
  have hPP : IsPolyTime (fun p => aPos p * bPos p) := combineP haPos hbPos isPolyTime_mulNat
  have hNN : IsPolyTime (fun p => aNeg p * bNeg p) := combineP haNeg hbNeg isPolyTime_mulNat
  have hPN : IsPolyTime (fun p => aPos p * bNeg p) := combineP haPos hbNeg isPolyTime_mulNat
  have hNP : IsPolyTime (fun p => aNeg p * bPos p) := combineP haNeg hbPos isPolyTime_mulNat
  have hPos : IsPolyTime (fun p => aPos p * bPos p + aNeg p * bNeg p) :=
    combineP hPP hNN isPolyTime_addNat
  have hNeg : IsPolyTime (fun p => aPos p * bNeg p + aNeg p * bPos p) :=
    combineP hPN hNP isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) :=
    combineP hPos hNeg isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) =
      (fun p : ℤ × ℤ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.toNat : ℤ) - ((-a).toNat : ℤ) := by omega
    have hb : b = (b.toNat : ℤ) - ((-b).toNat : ℤ) := by omega
    conv_rhs => rw [ha, hb]
    push_cast [aPos, aNeg, bPos, bNeg]
    ring
  exact heq ▸ h1
theorem isPolyTime_intNatAbs : IsPolyTime Int.natAbs := by
  have h1 : IsPolyTime (fun z : ℤ => z.toNat + (-z).toNat) :=
    combineP isPolyTime_intToNat isPolyTime_intNegToNat isPolyTime_addNat
  have heq : (fun z : ℤ => z.toNat + (-z).toNat) = Int.natAbs := by
    funext z; omega
  exact heq ▸ h1
theorem isPolyTime_ratNum : IsPolyTime Rat.num :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_ratDen : IsPolyTime Rat.den :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intCastRat : IsPolyTime (fun z : ℤ => (z : ℚ)) := by
  have h1 : IsPolyTime (fun z : ℤ => (z, (1 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (1 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((z : ℚ).num, (z : ℚ).den)) = bitEncode (z, (1 : ℕ))
  simp
theorem isPolyTime_natToRat : IsPolyTime (fun n : ℕ => (n : ℚ)) :=
  isPolyTime_comp (f := fun n : ℕ => (n : ℤ)) (g := fun z : ℤ => (z : ℚ))
    isPolyTime_natToInt isPolyTime_intCastRat
theorem isPolyTime_negRat : IsPolyTime (fun q : ℚ => -q) := by
  have h1 : IsPolyTime (fun q : ℚ => (-q.num, q.den)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_ratNum isPolyTime_negInt) isPolyTime_ratDen
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro q
  change bitEncode (((-q).num, (-q).den)) = bitEncode (-q.num, q.den)
  simp
private lemma rat_div_nat_num_den (z : ℤ) (d : ℕ) (hd : d ≠ 0) :
    let g := Nat.gcd z.natAbs d
    let qNum : ℤ := if (-z).toNat = 0 then ((z.toNat / g : ℕ) : ℤ) else -(((-z).toNat / g : ℕ) : ℤ)
    let qDen : ℕ := d / g
    ((z : ℚ) / (d : ℚ)).num = qNum ∧ ((z : ℚ) / (d : ℚ)).den = qDen := by
  rw [← Rat.mkRat_eq_div, Rat.num_mkRat, Rat.den_mkRat, Nat.gcd_comm d, if_neg hd, if_neg hd]
  refine ⟨?_,rfl⟩
  by_cases h : 0 ≤ z
  · have hz : z = (z.toNat : ℤ) := by omega
    simp [show (-z).toNat = 0 by omega]
    conv_lhs => lhs; rw [hz]
    simp
  · have hz : z = -(((-z).toNat : ℕ) : ℤ) := by omega
    have abs : (-z).toNat = z.natAbs := by omega
    have dvd : ((z.natAbs.gcd d : ℕ) : ℤ) ∣ (((-z).toNat : ℕ) : ℤ) := by
      exact_mod_cast (abs ▸ Nat.gcd_dvd_left z.natAbs d : z.natAbs.gcd d ∣ (-z).toNat)
    simp [show (-z).toNat ≠ 0 by omega]
    conv_lhs => lhs; rw [hz]
    rw [Int.neg_ediv_of_dvd dvd]
    simp

theorem isPolyTime_divIntRat : IsPolyTime (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) := by
  let gFn : ℤ × ℕ → ℕ := fun p => Nat.gcd p.1.natAbs p.2
  have hgFn : IsPolyTime gFn :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intNatAbs) isPolyTime_snd
      isPolyTime_gcdNat
  have hCondD0 : IsPolyTime (fun p : ℤ × ℕ => decide (p.2 = 0)) :=
    combineP isPolyTime_snd (isPolyTime_const 0) isPolyTime_eqNat
  have hCondNeg : IsPolyTime (fun p : ℤ × ℕ => decide ((-p.1).toNat = 0)) :=
    combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_const 0)
      isPolyTime_eqNat
  have hPosNum : IsPolyTime (fun p : ℤ × ℕ => ((p.1.toNat / gFn p : ℕ) : ℤ)) :=
    isPolyTime_comp (f := fun p : ℤ × ℕ => p.1.toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat) hgFn
        isPolyTime_divNat)
      isPolyTime_natToInt
  have hNegNum : IsPolyTime (fun p : ℤ × ℕ => -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_comp
      (isPolyTime_comp (f := fun p : ℤ × ℕ => (-p.1).toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
        (combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
            hgFn
          isPolyTime_divNat)
        isPolyTime_natToInt)
      isPolyTime_negInt
  have hNum : IsPolyTime (fun p : ℤ × ℕ =>
      if decide (p.2 = 0) then (0 : ℤ)
      else if decide ((-p.1).toNat = 0) then ((p.1.toNat / gFn p : ℕ) : ℤ)
      else -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (0 : ℤ)) (isPolyTime_ite hCondNeg hPosNum hNegNum)
  have hDen : IsPolyTime (fun p : ℤ × ℕ => if decide (p.2 = 0) then (1 : ℕ) else p.2 / gFn p) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (1 : ℕ))
      (combineP isPolyTime_snd hgFn isPolyTime_divNat)
  refine isPolyTime_of_bitEncode_eq_cod (isPolyTime_pair hNum hDen) ?_
  intro ⟨z, d⟩
  change bitEncode (((z : ℚ) / (d : ℚ)).num, ((z : ℚ) / (d : ℚ)).den) = bitEncode _
  by_cases hd : d = 0
  · subst hd; simp
  · obtain ⟨hn, hd'⟩ := rat_div_nat_num_den z d hd
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, hn, hd', gFn, decide_eq_true_eq]
theorem isPolyTime_subRat : IsPolyTime (fun p : ℚ × ℚ => p.1 - p.2) := by
  have hAnum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have hBnum : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ)) :=
    combineP hAnum hBnum isPolyTime_subInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)
      isPolyTime_mulNat
  have h1 := combineP hNum hDen isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ) : ℤ) : ℚ) /
        ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 - p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    conv_rhs => rw [ha, hb]
    push_cast
    field_simp
  exact heq ▸ h1
theorem isPolyTime_mulRat : IsPolyTime (fun p : ℚ × ℚ => p.1 * p.2) := by
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * p.2.num) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
      isPolyTime_mulInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)
      isPolyTime_mulNat
  have h1 := combineP hNum hDen isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * p.2.num : ℤ) : ℚ) / ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    conv_rhs => rw [ha, hb]
    push_cast
    ring
  exact heq ▸ h1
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
end PolyTimeRatLib

end
end OMA.CqaPKH2.PT

/-! ## Part 1B: Bridge to `OMA.S_cqa_primary_key_dichotomy` (`InP`, `PolyReduces`) -/

namespace OMA.CqaPKH2.PolyBridge

open Computability Turing StateTransition OMA.CqaPKH2.PT
open OMA.CqaPKH2.PT.BitstringEncoding
open OMA.CqaPKH2.PT.ComplexityTheory
open OMA.CqaPKH2.PT.PolyTimeLib
open OMA.CqaPKH2.PT.PolyTimeRatLib

private structure RawBits where
  val : List Bool

private instance : BitstringEncoding RawBits where
  encode x := x.val
  decode l := some ⟨l⟩
  decode_encode _ := rfl

lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := rfl

lemma bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair, List.length_append, length_delimit]

lemma bitEncode_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode a).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

lemma bitEncode_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode b).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

lemma bitEncode_listBool_len (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, bitEncode_bool_len, ih, List.length_cons]
    omega

lemma bitEncode_list_len_le {α : Type} [BitstringEncoding α] (xs : List α) (M : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ M) :
    (bitEncode xs).length ≤ xs.length * (2 * M + 1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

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
  }⟩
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

private theorem isPolyTime_listBoolToRaw : IsPolyTime (fun l : List Bool => RawBits.mk l) := by
  refine ⟨{
    tm := listBoolToRawTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun s => ?_
  }⟩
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
  rw [List.length_reverse, bitEncode_listBool_len]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem isPolyTime_of_tm2Bool {f : List Bool → Bool}
    (hf : Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode f)) :
    IsPolyTime f := by
  rcases hf with ⟨M⟩
  have hfRaw : IsPolyTime (fun x : RawBits => f x.val) :=
    ⟨{
      tm := M.tm
      inputAlphabet := M.inputAlphabet
      outputAlphabet := M.outputAlphabet
      time := M.time
      outputsFun := fun x => M.outputsFun x.val
    }⟩
  exact isPolyTime_comp (f := fun l : List Bool => RawBits.mk l)
    (g := fun x : RawBits => f x.val) isPolyTime_listBoolToRaw hfRaw

theorem tm2Bool_of_isPolyTime {f : List Bool → Bool} (hf : IsPolyTime f) :
    Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode f) := by
  have hcomp : IsPolyTime (fun x : RawBits => f x.val) :=
    isPolyTime_comp isPolyTime_rawToListBool hf
  rcases hcomp with ⟨M⟩
  exact ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun s => M.outputsFun ⟨s⟩
  }⟩

theorem isPolyTime_of_tm2List {f : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode f)) :
    IsPolyTime f := by
  rcases hf with ⟨M⟩
  have hfRaw : IsPolyTime (fun x : RawBits => RawBits.mk (f x.val)) :=
    ⟨{
      tm := M.tm
      inputAlphabet := M.inputAlphabet
      outputAlphabet := M.outputAlphabet
      time := M.time
      outputsFun := fun x => M.outputsFun x.val
    }⟩
  have h1 : IsPolyTime (fun l : List Bool => RawBits.mk (f l)) :=
    isPolyTime_comp (f := fun l : List Bool => RawBits.mk l)
      (g := fun x : RawBits => RawBits.mk (f x.val)) isPolyTime_listBoolToRaw hfRaw
  exact isPolyTime_comp (f := fun l : List Bool => RawBits.mk (f l))
    (g := fun x : RawBits => x.val) h1 isPolyTime_rawToListBool

theorem tm2List_of_isPolyTime {f : List Bool → List Bool} (hf : IsPolyTime f) :
    Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode f) := by
  have hcomp : IsPolyTime (fun x : RawBits => RawBits.mk (f x.val)) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_rawToListBool hf) isPolyTime_listBoolToRaw
  rcases hcomp with ⟨M⟩
  exact ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun s => M.outputsFun ⟨s⟩
  }⟩

end OMA.CqaPKH2.PolyBridge

/-! ## Part 2: General `PolyTimeLib` List, Equality, Filter, Dedup, and Submask Combinators -/

namespace OMA.CqaPKH2.Impl

open Computability
open OMA.CqaPKH2.PT OMA.CqaPKH2.PT.BitstringEncoding
open OMA.CqaPKH2.PT.ComplexityTheory OMA.CqaPKH2.PT.PolyTimeLib OMA.CqaPKH2.PT.PolyTimeRatLib
open OMA.CqaPKH2.PolyBridge
open OMA.S_cqa_primary_key_dichotomy

abbrev RawTerm := ℕ × List ℕ
abbrev Mask := List Bool
abbrev Env := List Mask × Mask
abbrev EvalCtx := (List RawTerm × Env) × List Mask

def termToRaw {n : ℕ} (t : Term n) : RawTerm := (t.1.val, t.2)

lemma termToRaw_inj {n : ℕ} {t₁ t₂ : Term n} (h : termToRaw t₁ = termToRaw t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨r₁, a₁⟩
  rcases t₂ with ⟨r₂, a₂⟩
  simp only [termToRaw, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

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

lemma bitEncode_filter_length_le {α : Type} [BitstringEncoding α] (p : α → Bool) (xs : List α) :
    (bitEncode (xs.filter p)).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons, bitEncode_list_cons, List.length_append]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, bitEncode_list_cons, List.length_append]; omega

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

lemma filter_eq_flatMap_ite {α : Type} (p : α → Bool) (xs : List α) :
    xs.filter p = xs.flatMap (fun x => if p x then [x] else []) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filter_cons, List.flatMap_cons, ih]
    cases p a <;> simp

lemma isPolyTime_filterCtx {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Bool}
    (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => (f x).filter (fun b => p (x, b))) := by
  have hfm : IsPolyTime (fun x => (f x).flatMap (fun b => if p (x, b) then [b] else [])) :=
    isPolyTime_flatMapCtx hf
      (isPolyTime_ite hp (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) (isPolyTime_const []))
  have heq : (fun x => (f x).flatMap (fun b => if p (x, b) then [b] else [])) =
      (fun x => (f x).filter (fun b => p (x, b))) := by
    funext x; exact (filter_eq_flatMap_ite _ _).symm
  exact heq ▸ hfm

lemma isPolyTime_eqBool : IsPolyTime (fun p : Bool × Bool => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => (p.1 && p.2) || (!p.1 && !p.2)) :=
    combineP isPolyTime_and
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_not)
        (isPolyTime_comp isPolyTime_snd isPolyTime_not) isPolyTime_and)
      isPolyTime_or
  have heq : (fun p : Bool × Bool => (p.1 && p.2) || (!p.1 && !p.2)) =
      (fun p : Bool × Bool => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩; cases a <;> cases b <;> rfl
  exact heq ▸ h1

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

lemma isPolyTime_eqListBool : IsPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2)) :=
  isPolyTime_listEq false isPolyTime_eqBool

lemma isPolyTime_eqListNat : IsPolyTime (fun p : List ℕ × List ℕ => decide (p.1 = p.2)) :=
  isPolyTime_listEq 0 isPolyTime_eqNat

lemma isPolyTime_eqRawTerm : IsPolyTime (fun p : RawTerm × RawTerm => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : RawTerm × RawTerm =>
      decide (p.1.1 = p.2.1) && decide (p.1.2 = p.2.2)) :=
    combineP
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
        (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_eqNat)
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_eqListNat)
      isPolyTime_and
  have heq : (fun p : RawTerm × RawTerm => decide (p.1.1 = p.2.1) && decide (p.1.2 = p.2.2)) =
      (fun p : RawTerm × RawTerm => decide (p.1 = p.2)) := by
    funext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
    apply Bool.eq_iff_iff.mpr
    simp
  exact heq ▸ h1

def listMemMask (m : Mask) (ms : List Mask) : Bool :=
  listAny (ms.map (fun w => decide (w = m)))

lemma listMemMask_eq_true (m : Mask) (ms : List Mask) :
    listMemMask m ms = true ↔ m ∈ ms := by
  simp only [listMemMask, listAny_eq_true, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact hw
  · intro hm; exact ⟨m, hm, rfl⟩

lemma isPolyTime_listMemMask : IsPolyTime (fun p : Mask × List Mask => listMemMask p.1 p.2) :=
  isPolyTime_anyCtx isPolyTime_snd
    (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_eqListBool)

def dedupRaw (xs : List RawTerm) : List RawTerm :=
  (List.range xs.length).flatMap (fun i =>
    let x := xs[i]?.getD (0, [])
    if listAny ((List.range xs.length).map (fun j =>
        decide (j + 1 ≤ i) && decide (xs[j]?.getD (0, []) = x)))
    then [] else [x])

lemma isPolyTime_dedupRaw : IsPolyTime dedupRaw := by
  have hEarlier : IsPolyTime (fun q : (List RawTerm × ℕ) × ℕ =>
      decide (q.2 + 1 ≤ q.1.2) &&
        decide (q.1.1[q.2]?.getD (0, []) = q.1.1[q.1.2]?.getD (0, []))) := by
    have hlt : IsPolyTime (fun q : (List RawTerm × ℕ) × ℕ => decide (q.2 + 1 ≤ q.1.2)) :=
      combineP
        (combineP isPolyTime_snd (isPolyTime_const 1) isPolyTime_addNat)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_leNat
    have heq : IsPolyTime (fun q : (List RawTerm × ℕ) × ℕ =>
        decide (q.1.1[q.2]?.getD (0, []) = q.1.1[q.1.2]?.getD (0, []))) :=
      combineP
        (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
          (isPolyTime_listGetD (0, [])))
        (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
          (isPolyTime_comp isPolyTime_fst isPolyTime_snd) (isPolyTime_listGetD (0, [])))
        isPolyTime_eqRawTerm
    exact combineP hlt heq isPolyTime_and
  have hCond : IsPolyTime (fun p : List RawTerm × ℕ =>
      listAny ((List.range p.1.length).map (fun j =>
        decide (j + 1 ≤ p.2) && decide (p.1[j]?.getD (0, []) = p.1[p.2]?.getD (0, []))))) :=
    isPolyTime_anyCtx (isPolyTime_comp isPolyTime_fst isPolyTime_listIndices) hEarlier
  have hElem : IsPolyTime (fun p : List RawTerm × ℕ => [p.1[p.2]?.getD (0, [])]) :=
    isPolyTime_comp (isPolyTime_listGetD (0, [])) isPolyTime_singleton
  exact isPolyTime_flatMapCtx isPolyTime_listIndices
    (isPolyTime_ite hCond (isPolyTime_const []) hElem)

lemma mem_dedupRaw (xs : List RawTerm) (x : RawTerm) :
    x ∈ dedupRaw xs ↔ x ∈ xs := by
  classical
  simp only [dedupRaw, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hmem⟩
    split_ifs at hmem with hdup
    · simp at hmem
    · simp only [List.mem_singleton] at hmem
      rw [hmem, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
  · intro hx
    obtain ⟨i0, hi0, hget0⟩ := List.getElem_of_mem hx
    have hex : ∃ i, ∃ hi : i < xs.length, xs[i] = x := ⟨i0, hi0, hget0⟩
    let i := Nat.find hex
    have hi' : i < xs.length := (Nat.find_spec hex).1
    have hget' : xs[i] = x := (Nat.find_spec hex).2
    refine ⟨i, hi', ?_⟩
    have hnot : ¬ (listAny ((List.range xs.length).map (fun j =>
        decide (j + 1 ≤ i) && decide (xs[j]?.getD (0, []) = xs[i]?.getD (0, [])))) = true) := by
      rw [listAny_eq_true, List.mem_map]
      rintro ⟨j, hj, hcond⟩
      simp only [List.mem_range] at hj
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hi', Option.getD_some, hget'] at hcond
      exact Nat.find_min hex (show j < i by omega) ⟨hj, hcond.2⟩
    rw [if_neg hnot, List.mem_singleton, List.getElem?_eq_getElem hi', Option.getD_some, hget']

lemma nodup_dedupRaw (xs : List RawTerm) : (dedupRaw xs).Nodup := by
  unfold dedupRaw
  have hgen : ∀ (idxList : List ℕ), idxList.Nodup → (∀ i ∈ idxList, i < xs.length) →
      (idxList.flatMap (fun i =>
        let x := xs[i]?.getD (0, [])
        if listAny ((List.range xs.length).map (fun j =>
            decide (j + 1 ≤ i) && decide (xs[j]?.getD (0, []) = x)))
        then [] else [x])).Nodup := by
    intro idxList hnd hlt
    induction idxList with
    | nil => simp
    | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      have hrest := ih hnd.2 (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
      split_ifs with hdup
      · simpa using hrest
      · rw [List.singleton_append, List.nodup_cons]
        refine ⟨?_, hrest⟩
        intro hmem
        simp only [List.mem_flatMap] at hmem
        obtain ⟨j, hj, hmj⟩ := hmem
        split_ifs at hmj with hdupj
        · simp at hmj
        · simp only [List.mem_singleton] at hmj
          have hi : i < xs.length := hlt i (List.mem_cons_self ..)
          have hjlt : j < xs.length := hlt j (List.mem_cons_of_mem _ hj)
          have hne : i ≠ j := fun heq => hnd.1 (heq ▸ hj)
          rcases Nat.lt_or_gt_of_ne hne with hltij | hltji
          · apply hdupj
            rw [listAny_eq_true, List.mem_map]
            refine ⟨i, List.mem_range.mpr hi, ?_⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, hmj⟩
          · apply hdup
            rw [listAny_eq_true, List.mem_map]
            refine ⟨j, List.mem_range.mpr hjlt, ?_⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, hmj.symm⟩
  exact hgen (List.range xs.length) List.nodup_range (fun i hi => List.mem_range.mp hi)

def setBit (mask : Mask) (idx : ℕ) : Mask :=
  (List.range mask.length).map (fun j => if decide (j = idx) then true else mask[j]?.getD false)

lemma setBit_length (mask : Mask) (idx : ℕ) : (setBit mask idx).length = mask.length := by
  simp [setBit]

lemma setBit_getD (mask : Mask) (idx j : ℕ) (hj : j < mask.length) :
    (setBit mask idx)[j]?.getD false = (decide (j = idx) || mask[j]?.getD false) := by
  simp only [setBit, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  by_cases h : j = idx <;> simp [h]

lemma isPolyTime_setBit : IsPolyTime (fun p : Mask × ℕ => setBit p.1 p.2) :=
  isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_listIndices)
    (isPolyTime_ite
      (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_eqNat)
      (isPolyTime_const true)
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
        (isPolyTime_listGetD false)))

def singletonMask (base : Mask) (idx : ℕ) : Mask :=
  (List.range base.length).map (fun j => decide (j = idx))

lemma singletonMask_length (base : Mask) (idx : ℕ) :
    (singletonMask base idx).length = base.length := by
  simp [singletonMask]

lemma singletonMask_getD (base : Mask) (idx j : ℕ) (hj : j < base.length) :
    (singletonMask base idx)[j]?.getD false = decide (j = idx) := by
  simp [singletonMask, List.getElem?_range hj]

lemma isPolyTime_singletonMask : IsPolyTime (fun p : Mask × ℕ => singletonMask p.1 p.2) :=
  isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_listIndices)
    (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_eqNat)

def subMasks (base : Mask) : ℕ → List Mask
  | 0 => [base.map (fun _ => false)]
  | r + 1 =>
    (subMasks base r).flatMap (fun m =>
      m :: (List.range base.length).flatMap (fun idx =>
        if base[idx]?.getD false then [setBit m idx] else []))

lemma isPolyTime_subMasks (r : ℕ) : IsPolyTime (fun base : Mask => subMasks base r) := by
  induction r with
  | zero =>
    exact isPolyTime_comp (isPolyTime_map (isPolyTime_const false)) isPolyTime_singleton
  | succ r ih =>
    have hAdd : IsPolyTime (fun p : Mask × Mask =>
        (List.range p.1.length).flatMap (fun idx =>
          if p.1[idx]?.getD false then [setBit p.2 idx] else [])) :=
      isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_listIndices)
        (isPolyTime_ite
          (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
            (isPolyTime_listGetD false))
          (isPolyTime_comp
            (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
            (isPolyTime_comp isPolyTime_setBit isPolyTime_singleton))
          (isPolyTime_const []))
    exact isPolyTime_flatMapCtx ih (combineP isPolyTime_snd hAdd isPolyTime_cons)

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
  | succ r ih =>
    exact isPolyTime_flatMapCtx isPolyTime_id (isPolyTime_comp isPolyTime_fst ih)

/-! ## Part 3: Streaming Polynomial-Time Parsers for `pairEnc` and `encFactList` -/

/-! ### 3A. `ofBitsLE` in `IsPolyTime` and `Nat.bits` equivalence -/

def ofBitsLEStep (acc : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (acc.1 + if b then acc.2 else 0, 2 * acc.2)

lemma ofBitsLEStep_foldl (bs : List Bool) (v p : ℕ) :
    bs.foldl ofBitsLEStep (v, p) = (v + p * ofBitsLE bs, p * 2 ^ bs.length) := by
  induction bs generalizing v p with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    simp only [List.foldl_cons, ofBitsLEStep, ih, ofBitsLE, List.length_cons, Nat.pow_succ]
    cases b <;> (ext <;> simp <;> ring)

lemma ofBitsLE_eq_foldl (bs : List Bool) :
    ofBitsLE bs = (bs.foldl ofBitsLEStep (0, 1)).1 := by
  rw [ofBitsLEStep_foldl]; simp

lemma encodeNat_len_le_pow (n k : ℕ) (h : n < 2 ^ k) : (encodeNat n).length ≤ k :=
  encodeNat_length_le_of_lt_two_pow n k h

lemma isPolyTime_ofBitsLE : IsPolyTime ofBitsLE := by
  have hstep : IsPolyTime (fun q : (Bool × (ℕ × ℕ)) × Bool => ofBitsLEStep q.1.2 q.2) := by
    have h1 : IsPolyTime (fun q : (Bool × (ℕ × ℕ)) × Bool =>
        q.1.2.1 + if q.2 then q.1.2.2 else 0) :=
      combineP
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_ite isPolyTime_snd
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          (isPolyTime_const 0))
        isPolyTime_addNat
    have h2 : IsPolyTime (fun q : (Bool × (ℕ × ℕ)) × Bool => 2 * q.1.2.2) :=
      combineP (isPolyTime_const 2)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        isPolyTime_mulNat
    exact isPolyTime_pair h1 h2
  have hfold := isPolyTime_foldlCtx (init := fun _ : Bool => ((0 : ℕ), (1 : ℕ)))
    (isPolyTime_const (0, 1)) hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 10) (by
      intro a done rem
      change (bitEncode (done.foldl ofBitsLEStep (0, 1))).length ≤ _
      rw [ofBitsLEStep_foldl, zero_add, one_mul, one_mul, bitEncode_pair_len, bitEncode_nat_eq,
        bitEncode_nat_eq]
      have h1 : (encodeNat (ofBitsLE done)).length ≤ done.length :=
        encodeNat_len_le_pow _ _ (ofBitsLE_lt_two_pow done)
      have h2 : (encodeNat (2 ^ done.length)).length ≤ done.length + 1 :=
        encodeNat_len_le_pow _ _ (by rw [Nat.pow_succ]; have := Nat.two_pow_pos done.length; omega)
      have h3 : done.length ≤ (bitEncode (a, done ++ rem)).length := by
        rw [bitEncode_pair_len, bitEncode_listBool_len, List.length_append]
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hrun : IsPolyTime (fun bs : List Bool => (bs.foldl ofBitsLEStep (0, 1)).1) :=
    isPolyTime_comp (combineP (isPolyTime_const false) isPolyTime_id hfold) isPolyTime_fst
  have heq : (fun bs : List Bool => (bs.foldl ofBitsLEStep (0, 1)).1) = ofBitsLE := by
    funext bs; exact (ofBitsLE_eq_foldl bs).symm
  exact heq ▸ hrun

lemma ofBitsLE_natBits (m : ℕ) : ofBitsLE (Nat.bits m) = m := by
  induction m using Nat.binaryRec with
  | zero => simp [ofBitsLE]
  | bit b m ih =>
    by_cases hbm : b = false ∧ m = 0
    · rcases hbm with ⟨rfl, rfl⟩; simp [ofBitsLE]
    · rw [Nat.bits_append_bit m b (fun hm => by cases b; exact absurd ⟨rfl, hm⟩ hbm; rfl)]
      simp only [ofBitsLE, ih]
      cases b
      · simp [Nat.bit]
      · simp [Nat.bit]; omega

lemma natBits_canonical (m : ℕ) : Nat.bits m = [] ∨ (Nat.bits m).getLast? = some true := by
  induction m using Nat.binaryRec with
  | zero => left; simp
  | bit b m ih =>
    by_cases hbm : b = false ∧ m = 0
    · rcases hbm with ⟨rfl, rfl⟩; left; simp
    · rw [Nat.bits_append_bit m b (fun hm => by cases b; exact absurd ⟨rfl, hm⟩ hbm; rfl)]
      rcases ih with hm0 | hmlast
      · have hm : m = 0 := by
          have := ofBitsLE_natBits m
          rw [hm0, ofBitsLE] at this
          exact this.symm
        have hb : b = true := by
          cases b with
          | false => exact absurd ⟨rfl, hm⟩ hbm
          | true => rfl
        right; simp [hm0, hb]
      · right
        cases hnb : Nat.bits m with
        | nil => rw [hnb] at hmlast; cases hmlast
        | cons x xs =>
          rw [hnb] at hmlast
          exact hmlast

lemma natBits_eq_encodeNat (m : ℕ) : Nat.bits m = encodeNat m :=
  ofBitsLE_inj_canonical (natBits_canonical m) (encodeNat_canonical m)
    (by rw [ofBitsLE_natBits, ofBitsLE_encodeNat])

def noTrailingFalse (bs : List Bool) : Bool :=
  decide (bs.length = 0) || bs[bs.length - 1]?.getD false

lemma noTrailingFalse_eq_true (bs : List Bool) :
    noTrailingFalse bs = true ↔ bs = [] ∨ bs.getLast? = some true := by
  unfold noTrailingFalse
  cases bs with
  | nil => simp
  | cons b xs =>
    simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
      Bool.false_or, Nat.add_sub_cancel]
    have hlt : xs.length < (b :: xs).length := by simp
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [List.getLast?_eq_getElem?]
    simp only [List.length_cons, Nat.add_sub_cancel, List.getElem?_eq_getElem hlt, Option.some.injEq]
    simp

lemma isPolyTime_noTrailingFalse : IsPolyTime noTrailingFalse :=
  combineP
    (combineP isPolyTime_listLength (isPolyTime_const 0) isPolyTime_eqNat)
    (combineP isPolyTime_id
      (combineP isPolyTime_listLength (isPolyTime_const 1) isPolyTime_subNat)
      (isPolyTime_listGetD false))
    isPolyTime_or

lemma natBits_ofBitsLE_of_noTrailingFalse {bs : List Bool} (h : noTrailingFalse bs = true) :
    Nat.bits (ofBitsLE bs) = bs := by
  rw [natBits_eq_encodeNat]
  exact encodeNat_eq_of_ofBitsLE ((noTrailingFalse_eq_true bs).mp h) rfl

/-! ### 3B. Streaming Parser for `pairEnc` -/

abbrev PairParseState := ℕ × (List Bool × List Bool)

def stepPairEnc (st : PairParseState) (b : Bool) : PairParseState :=
  if decide (st.1 = 0) then
    if b then (1, st.2) else (2, st.2)
  else if decide (st.1 = 1) then
    (0, (st.2.1 ++ [b], st.2.2))
  else
    (2, (st.2.1, st.2.2 ++ [b]))

def parsePairEnc (z : List Bool) : PairParseState :=
  z.foldl stepPairEnc (0, ([], []))

lemma parsePairEnc_pairEnc (w c : List Bool) :
    parsePairEnc (pairEnc w c) = (2, (w, c)) := by
  unfold parsePairEnc pairEnc
  rw [List.foldl_append]
  have hw : ∀ (xs acc : List Bool),
      (xs.flatMap (fun b => [true, b])).foldl stepPairEnc (0, (acc, [])) =
        (0, (acc ++ xs, [])) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons b xs ih =>
      intro acc
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons,
        stepPairEnc, decide_true, ↓reduceIte, Nat.one_ne_zero, decide_false, Bool.false_eq_true]
      rw [ih (acc ++ [b]), List.append_assoc, List.singleton_append]
  have hc : ∀ (cs w0 acc : List Bool),
      cs.foldl stepPairEnc (2, (w0, acc)) = (2, (w0, acc ++ cs)) := by
    intro cs
    induction cs with
    | nil => intro w0 acc; simp
    | cons b cs ih =>
      intro w0 acc
      simp only [List.foldl_cons, stepPairEnc, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih w0 (acc ++ [b]), List.append_assoc, List.singleton_append]
  rw [hw w [], List.nil_append, List.foldl_cons]
  simp only [stepPairEnc, decide_true, ↓reduceIte, Bool.false_eq_true]
  rw [hc c w [], List.nil_append]

def emitPairState (st : PairParseState) : List Bool :=
  if st.1 = 0 then st.2.1.flatMap (fun b => [true, b])
  else if st.1 = 1 then st.2.1.flatMap (fun b => [true, b]) ++ [true]
  else pairEnc st.2.1 st.2.2

lemma emitPairState_step (st : PairParseState) (b : Bool)
    (hmode : st.1 ≤ 2) (hc0 : st.1 ≤ 1 → st.2.2 = []) :
    (stepPairEnc st b).1 ≤ 2 ∧
    ((stepPairEnc st b).1 ≤ 1 → (stepPairEnc st b).2.2 = []) ∧
    emitPairState (stepPairEnc st b) = emitPairState st ++ [b] := by
  rcases st with ⟨m, w, c⟩
  dsimp only at hmode hc0
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl | rfl
  · have hc : c = [] := hc0 (by omega)
    subst hc
    cases b <;> simp [stepPairEnc, emitPairState, pairEnc]
  · have hc : c = [] := hc0 (by omega)
    subst hc
    simp [stepPairEnc, emitPairState, List.flatMap_append, List.append_assoc]
  · simp [stepPairEnc, emitPairState, pairEnc, List.append_assoc]

lemma parsePairEnc_sound (z : List Bool) :
    (parsePairEnc z).1 ≤ 2 ∧ emitPairState (parsePairEnc z) = z := by
  unfold parsePairEnc
  have hgen : ∀ (xs : List Bool) (st : PairParseState),
      st.1 ≤ 2 → (st.1 ≤ 1 → st.2.2 = []) →
      (xs.foldl stepPairEnc st).1 ≤ 2 ∧
        emitPairState (xs.foldl stepPairEnc st) = emitPairState st ++ xs := by
    intro xs
    induction xs with
    | nil => intro st h _; simp [h]
    | cons b xs ih =>
      intro st h hc0
      simp only [List.foldl_cons]
      have hst := emitPairState_step st b h hc0
      have hrec := ih (stepPairEnc st b) hst.1 hst.2.1
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2, hst.2.2, List.append_assoc, List.singleton_append]
  have h := hgen z (0, ([], [])) (by omega) (fun _ => rfl)
  simpa [emitPairState] using h

lemma parsePairEnc_mode2_iff (z : List Bool) :
    (parsePairEnc z).1 = 2 ↔ ∃ w c, pairEnc w c = z := by
  constructor
  · intro hm
    have hs := (parsePairEnc_sound z).2
    simp only [emitPairState, hm, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      ↓reduceIte] at hs
    exact ⟨(parsePairEnc z).2.1, (parsePairEnc z).2.2, hs⟩
  · rintro ⟨w, c, rfl⟩
    rw [parsePairEnc_pairEnc]

lemma parsePairEnc_pairEnc_unique {w₁ c₁ w₂ c₂ : List Bool}
    (h : pairEnc w₁ c₁ = pairEnc w₂ c₂) : w₁ = w₂ ∧ c₁ = c₂ := by
  have h1 := congrArg parsePairEnc h
  rw [parsePairEnc_pairEnc, parsePairEnc_pairEnc] at h1
  simp only [Prod.mk.injEq, true_and] at h1
  exact h1

lemma isPolyTime_parsePairEnc : IsPolyTime parsePairEnc := by
  have hstep : IsPolyTime (fun q : (Bool × PairParseState) × Bool => stepPairEnc q.1.2 q.2) := by
    have hst : IsPolyTime (fun q : (Bool × PairParseState) × Bool => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hm : IsPolyTime (fun q : (Bool × PairParseState) × Bool => q.1.2.1) :=
      isPolyTime_comp hst isPolyTime_fst
    have hw : IsPolyTime (fun q : (Bool × PairParseState) × Bool => q.1.2.2.1) :=
      isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_fst
    have hc : IsPolyTime (fun q : (Bool × PairParseState) × Bool => q.1.2.2.2) :=
      isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_snd
    have hbList : IsPolyTime (fun q : (Bool × PairParseState) × Bool => [q.2]) :=
      isPolyTime_comp isPolyTime_snd isPolyTime_singleton
    exact isPolyTime_ite
      (combineP hm (isPolyTime_const 0) isPolyTime_eqNat)
      (isPolyTime_ite isPolyTime_snd
        (isPolyTime_pair (isPolyTime_const 1) (isPolyTime_comp hst isPolyTime_snd))
        (isPolyTime_pair (isPolyTime_const 2) (isPolyTime_comp hst isPolyTime_snd)))
      (isPolyTime_ite
        (combineP hm (isPolyTime_const 1) isPolyTime_eqNat)
        (isPolyTime_pair (isPolyTime_const 0)
          (isPolyTime_pair (combineP hw hbList isPolyTime_append) hc))
        (isPolyTime_pair (isPolyTime_const 2)
          (isPolyTime_pair hw (combineP hc hbList isPolyTime_append))))
  have hlen : ∀ (xs : List Bool) (st : PairParseState), st.1 ≤ 2 →
      (xs.foldl stepPairEnc st).1 ≤ 2 ∧
        (xs.foldl stepPairEnc st).2.1.length + (xs.foldl stepPairEnc st).2.2.length ≤
          st.2.1.length + st.2.2.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro st h; simp [h]
    | cons b xs ih =>
      intro st h
      simp only [List.foldl_cons, List.length_cons]
      have hst1 : (stepPairEnc st b).1 ≤ 2 := by
        rcases st with ⟨m, w, c⟩
        dsimp only [stepPairEnc]; split_ifs <;> omega
      have hrec := ih (stepPairEnc st b) hst1
      refine ⟨hrec.1, ?_⟩
      have hstepLen : (stepPairEnc st b).2.1.length + (stepPairEnc st b).2.2.length ≤
          st.2.1.length + st.2.2.length + 1 := by
        rcases st with ⟨m, w, c⟩
        dsimp only [stepPairEnc]
        split_ifs <;> simp <;> omega
      omega
  have hfold := isPolyTime_foldlCtx (init := fun _ : Bool => ((0 : ℕ), (([] : List Bool), ([] : List Bool))))
    (isPolyTime_const (0, ([], []))) hstep
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 20) (by
      intro a done rem
      change (bitEncode (done.foldl stepPairEnc (0, ([], [])))).length ≤ _
      have hl : (done.foldl stepPairEnc (0, ([], []))).1 ≤ 2 ∧
          (done.foldl stepPairEnc (0, ([], []))).2.1.length +
            (done.foldl stepPairEnc (0, ([], []))).2.2.length ≤ done.length := by
        simpa using hlen done (0, ([], [])) (by omega)
      generalize hr : done.foldl stepPairEnc (0, ([], [])) = r at hl ⊢
      rcases r with ⟨rm, rw_, rc_⟩
      dsimp only at hl ⊢
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_len, bitEncode_listBool_len,
        bitEncode_nat_eq]
      have hmLen : (encodeNat rm).length ≤ 2 :=
        encodeNat_len_le_pow rm 2 (by omega)
      have hdone : done.length ≤ (bitEncode (a, done ++ rem)).length := by
        rw [bitEncode_pair_len, bitEncode_listBool_len, List.length_append]; omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  exact combineP (isPolyTime_const false) isPolyTime_id hfold

/-! ### 3C. Streaming Parser for `encFactList` -/

abbrev FactParseState := ℕ × ((List RawTerm × ℕ) × (List ℕ × List Bool))

def fpMode (st : FactParseState) : ℕ := st.1
def fpFacts (st : FactParseState) : List RawTerm := st.2.1.1
def fpRel (st : FactParseState) : ℕ := st.2.1.2
def fpArgs (st : FactParseState) : List ℕ := st.2.2.1
def fpBits (st : FactParseState) : List Bool := st.2.2.2

def fpInit : FactParseState := (0, (([], 0), ([], [])))
def fpErr : FactParseState := (6, (([], 0), ([], [])))

def stepFactList (st : FactParseState) (b : Bool) : FactParseState :=
  let m := st.1
  let fs := st.2.1.1
  let r := st.2.1.2
  let args := st.2.2.1
  let bs := st.2.2.2
  if decide (m = 0) then
    if b then (1, ((fs, 0), ([], []))) else (5, ((fs, 0), ([], [])))
  else if decide (m = 1) then
    if b then (2, ((fs, 0), ([], bs)))
    else if noTrailingFalse bs then (3, ((fs, ofBitsLE bs), ([], [])))
    else fpErr
  else if decide (m = 2) then
    (1, ((fs, 0), ([], bs ++ [b])))
  else if decide (m = 3) then
    if b then (4, ((fs, r), (args, [])))
    else (0, ((fs ++ [(r, args)], 0), ([], [])))
  else if decide (m = 4) then
    if b then (7, ((fs, r), (args, bs)))
    else if noTrailingFalse bs then (3, ((fs, r), (args ++ [ofBitsLE bs], [])))
    else fpErr
  else if decide (m = 7) then
    (4, ((fs, r), (args, bs ++ [b])))
  else
    fpErr

def parseFactList (w : List Bool) : FactParseState :=
  w.foldl stepFactList fpInit

def encRawFact (f : RawTerm) : List Bool :=
  encNat f.1 ++ encNatList f.2

def encRawFactList (fs : List RawTerm) : List Bool :=
  fs.flatMap (fun f => true :: encRawFact f) ++ [false]

lemma encFactList_eq_encRawFactList {n : ℕ} (l : List (Term n)) :
    encFactList l = encRawFactList (l.map termToRaw) := by
  simp only [encFactList, encRawFactList, encFact, encRawFact, termToRaw, List.flatMap_map]

def emitFactState (st : FactParseState) : List Bool :=
  let pref := st.2.1.1.flatMap (fun f => true :: encRawFact f)
  let bitsEnc := st.2.2.2.flatMap (fun b => [true, b])
  let argsEnc := st.2.2.1.flatMap (fun m => true :: encNat m)
  if st.1 = 0 then pref
  else if st.1 = 1 then pref ++ [true] ++ bitsEnc
  else if st.1 = 2 then pref ++ [true] ++ bitsEnc ++ [true]
  else if st.1 = 3 then pref ++ [true] ++ encNat st.2.1.2 ++ argsEnc
  else if st.1 = 4 then pref ++ [true] ++ encNat st.2.1.2 ++ argsEnc ++ [true] ++ bitsEnc
  else if st.1 = 7 then pref ++ [true] ++ encNat st.2.1.2 ++ argsEnc ++ [true] ++ bitsEnc ++ [true]
  else if st.1 = 5 then pref ++ [false]
  else []

lemma encNat_ofBitsLE_of_noTrailingFalse {bs : List Bool} (h : noTrailingFalse bs = true) :
    encNat (ofBitsLE bs) = bs.flatMap (fun b => [true, b]) ++ [false] := by
  simp only [encNat, natBits_ofBitsLE_of_noTrailingFalse h]

lemma emitFactState_step (st : FactParseState) (b : Bool)
    (hok : (stepFactList st b).1 ≠ 6) :
    st.1 ≠ 6 ∧ emitFactState (stepFactList st b) = emitFactState st ++ [b] := by
  rcases st with ⟨m, ⟨fs, r⟩, ⟨args, bs⟩⟩
  unfold stepFactList at hok ⊢
  dsimp only at hok ⊢
  by_cases h0 : m = 0
  · subst h0
    cases b <;> simp [emitFactState]
  · by_cases h1 : m = 1
    · subst h1
      cases b with
      | true => simp [emitFactState, List.append_assoc]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, decide_false,
          decide_true] at hok ⊢
        by_cases hnt : noTrailingFalse bs = true
        · simp only [hnt, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          simp only [emitFactState, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, List.flatMap_nil,
            List.append_nil, encNat_ofBitsLE_of_noTrailingFalse hnt, List.append_assoc]
        · simp only [hnt, fpErr] at hok
          exact absurd rfl hok
    · by_cases h2 : m = 2
      · subst h2
        refine ⟨by omega, ?_⟩
        simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, decide_false,
          Bool.false_eq_true, decide_true, ↓reduceIte, emitFactState, show (1 : ℕ) ≠ 0 by omega,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.append_assoc, List.cons_append, List.nil_append]
      · by_cases h3 : m = 3
        · subst h3
          refine ⟨by omega, ?_⟩
          cases b with
          | true =>
            simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, decide_false, Bool.false_eq_true, decide_true,
              ↓reduceIte, emitFactState, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
              show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, List.flatMap_nil,
              List.append_nil, List.append_assoc]
          | false =>
            simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, decide_false, Bool.false_eq_true, decide_true,
              ↓reduceIte, emitFactState, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, encRawFact, encNatList, List.cons_append,
              List.nil_append, List.append_assoc]
        · by_cases h4 : m = 4
          · subst h4
            cases b with
            | true =>
              refine ⟨by omega, ?_⟩
              simp only [show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
                show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, decide_false,
                Bool.false_eq_true, decide_true, ↓reduceIte, emitFactState,
                show (7 : ℕ) ≠ 0 by omega, show (7 : ℕ) ≠ 1 by omega,
                show (7 : ℕ) ≠ 2 by omega, show (7 : ℕ) ≠ 3 by omega,
                show (7 : ℕ) ≠ 4 by omega, List.append_assoc]
            | false =>
              simp only [show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
                show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, decide_false,
                Bool.false_eq_true, decide_true, ↓reduceIte] at hok ⊢
              by_cases hnt : noTrailingFalse bs = true
              · simp only [hnt, ↓reduceIte]
                refine ⟨by omega, ?_⟩
                simp only [emitFactState, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
                  show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
                  show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte,
                  List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  encNat_ofBitsLE_of_noTrailingFalse hnt, List.cons_append, List.nil_append,
                  List.append_assoc]
              · simp only [hnt, fpErr] at hok
                exact absurd rfl hok
          · by_cases h7 : m = 7
            · subst h7
              refine ⟨by omega, ?_⟩
              simp only [show (7 : ℕ) ≠ 0 by omega, show (7 : ℕ) ≠ 1 by omega,
                show (7 : ℕ) ≠ 2 by omega, show (7 : ℕ) ≠ 3 by omega,
                show (7 : ℕ) ≠ 4 by omega, decide_false, Bool.false_eq_true, decide_true,
                ↓reduceIte, emitFactState, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
                show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
                List.nil_append, List.append_assoc]
            · simp only [h0, h1, h2, h3, h4, h7, decide_false, Bool.false_eq_true, ↓reduceIte,
                fpErr] at hok
              exact absurd rfl hok

lemma parseFactList_sound (w : List Bool) (hok : (parseFactList w).1 ≠ 6) :
    emitFactState (parseFactList w) = w := by
  unfold parseFactList
  have hgen : ∀ (xs : List Bool) (st : FactParseState),
      (xs.foldl stepFactList st).1 ≠ 6 →
      st.1 ≠ 6 ∧ emitFactState (xs.foldl stepFactList st) = emitFactState st ++ xs := by
    intro xs
    induction xs with
    | nil => intro st h; exact ⟨h, by simp⟩
    | cons b xs ih =>
      intro st h
      simp only [List.foldl_cons] at h ⊢
      have hrec := ih (stepFactList st b) h
      have hst := emitFactState_step st b hrec.1
      refine ⟨hst.1, ?_⟩
      rw [hrec.2, hst.2, List.append_assoc, List.singleton_append]
  have h := (hgen w fpInit hok).2
  simpa [emitFactState, fpInit] using h

lemma parseFactList_encRawFactList (fs : List RawTerm) :
    parseFactList (encRawFactList fs) = (5, ((fs, 0), ([], []))) := by
  unfold parseFactList encRawFactList
  have hBitsRel : ∀ (bs acc : List Bool) (ps : List RawTerm),
      (bs.flatMap (fun b => [true, b])).foldl stepFactList (1, ((ps, 0), ([], acc))) =
        (1, ((ps, 0), ([], acc ++ bs))) := by
    intro bs
    induction bs with
    | nil => intro acc ps; simp
    | cons b bs ih =>
      intro acc ps
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons,
        stepFactList, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, decide_false, Bool.false_eq_true, decide_true, ↓reduceIte]
      rw [ih (acc ++ [b]) ps, List.append_assoc, List.singleton_append]
  have hBitsArg : ∀ (bs acc : List Bool) (ps : List RawTerm) (r : ℕ) (args : List ℕ),
      (bs.flatMap (fun b => [true, b])).foldl stepFactList (4, ((ps, r), (args, acc))) =
        (4, ((ps, r), (args, acc ++ bs))) := by
    intro bs
    induction bs with
    | nil => intro acc ps r args; simp
    | cons b bs ih =>
      intro acc ps r args
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons,
        stepFactList, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega,
        show (7 : ℕ) ≠ 0 by omega, show (7 : ℕ) ≠ 1 by omega,
        show (7 : ℕ) ≠ 2 by omega, show (7 : ℕ) ≠ 3 by omega,
        show (7 : ℕ) ≠ 4 by omega, decide_false, Bool.false_eq_true, decide_true, ↓reduceIte]
      rw [ih (acc ++ [b]) ps r args, List.append_assoc, List.singleton_append]
  have hNatRel : ∀ (m : ℕ) (ps : List RawTerm),
      (encNat m).foldl stepFactList (1, ((ps, 0), ([], []))) = (3, ((ps, m), ([], []))) := by
    intro m ps
    simp only [encNat, List.foldl_append, hBitsRel, List.nil_append, List.foldl_cons,
      List.foldl_nil, stepFactList, show (1 : ℕ) ≠ 0 by omega, decide_false, Bool.false_eq_true,
      decide_true, ↓reduceIte]
    have hnt : noTrailingFalse (Nat.bits m) = true :=
      (noTrailingFalse_eq_true _).mpr (natBits_canonical m)
    simp only [hnt, ↓reduceIte, ofBitsLE_natBits]
  have hNatArg : ∀ (m : ℕ) (ps : List RawTerm) (r : ℕ) (args : List ℕ),
      (encNat m).foldl stepFactList (4, ((ps, r), (args, []))) =
        (3, ((ps, r), (args ++ [m], []))) := by
    intro m ps r args
    simp only [encNat, List.foldl_append, hBitsArg, List.nil_append, List.foldl_cons,
      List.foldl_nil, stepFactList, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
      show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, decide_false, Bool.false_eq_true,
      decide_true, ↓reduceIte]
    have hnt : noTrailingFalse (Nat.bits m) = true :=
      (noTrailingFalse_eq_true _).mpr (natBits_canonical m)
    simp only [hnt, ↓reduceIte, ofBitsLE_natBits]
  have hNatList : ∀ (ms : List ℕ) (ps : List RawTerm) (r : ℕ) (args : List ℕ),
      (ms.flatMap (fun m => true :: encNat m)).foldl stepFactList (3, ((ps, r), (args, []))) =
        (3, ((ps, r), (args ++ ms, []))) := by
    intro ms
    induction ms with
    | nil => intro ps r args; simp
    | cons m ms ih =>
      intro ps r args
      simp only [List.flatMap_cons, List.cons_append, List.foldl_cons, List.foldl_append,
        stepFactList, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, decide_false, Bool.false_eq_true, decide_true, ↓reduceIte]
      rw [hNatArg, ih, List.append_assoc, List.singleton_append]
  have hFacts : ∀ (gs ps : List RawTerm),
      (gs.flatMap (fun f => true :: encRawFact f)).foldl stepFactList (0, ((ps, 0), ([], []))) =
        (0, ((ps ++ gs, 0), ([], []))) := by
    intro gs
    induction gs with
    | nil => intro ps; simp
    | cons f gs ih =>
      intro ps
      rcases f with ⟨r, ms⟩
      simp only [List.flatMap_cons]
      rw [encRawFact, encNatList]
      simp only [List.cons_append, List.foldl_cons, List.foldl_append, stepFactList,
        decide_true, ↓reduceIte]
      rw [hNatRel, hNatList, List.nil_append]
      simp only [List.foldl_nil, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, decide_false, Bool.false_eq_true,
        decide_true, ↓reduceIte]
      rw [ih (ps ++ [(r, ms)]), List.append_assoc, List.singleton_append]
  rw [List.foldl_append]
  change ((fs.flatMap (fun f => true :: encRawFact f)).foldl stepFactList (0, (([], 0), ([], []))) |>
    fun st => [false].foldl stepFactList st) = _
  rw [hFacts fs [], List.nil_append]
  simp [stepFactList]

def fpPot (st : FactParseState) : ℕ :=
  (bitEncode st.2.1.1).length + 4 * (bitEncode st.2.1.2).length +
    2 * (bitEncode st.2.2.1).length + 2 * (bitEncode st.2.2.2).length

lemma fpPot_step (st : FactParseState) (b : Bool) :
    (stepFactList st b).1 ≤ 7 ∧ fpPot (stepFactList st b) ≤ fpPot st + 6 := by
  rcases st with ⟨m, ⟨fs, r⟩, ⟨args, bs⟩⟩
  unfold stepFactList fpPot
  dsimp only
  have hZero : (bitEncode (0 : ℕ)).length = 0 := rfl
  have hNilRaw : (bitEncode ([] : List RawTerm)).length = 0 := rfl
  have hNilNat : (bitEncode ([] : List ℕ)).length = 0 := rfl
  have hNilBool : (bitEncode ([] : List Bool)).length = 0 := rfl
  have hOfBits : (bitEncode (ofBitsLE bs)).length ≤ bs.length := by
    rw [bitEncode_nat_eq]
    exact encodeNat_len_le_pow _ _ (ofBitsLE_lt_two_pow bs)
  have hBsLen : (bitEncode bs).length = 3 * bs.length := bitEncode_listBool_len bs
  have hBsApp : (bitEncode (bs ++ [b])).length = (bitEncode bs).length + 3 := by
    rw [bitEncode_list_append, List.length_append, bitEncode_listBool_len [b], List.length_singleton]
  have hFsApp : (bitEncode (fs ++ [(r, args)])).length =
      (bitEncode fs).length + 4 * (bitEncode r).length + 2 * (bitEncode args).length + 3 := by
    rw [bitEncode_list_append, List.length_append, bitEncode_list_cons, bitEncode_list_nil,
      List.append_nil, length_delimit, bitEncode_pair_len]
    omega
  have hArgsApp : (bitEncode (args ++ [ofBitsLE bs])).length =
      (bitEncode args).length + 2 * (bitEncode (ofBitsLE bs)).length + 1 := by
    rw [bitEncode_list_append, List.length_append, bitEncode_list_cons, bitEncode_list_nil,
      List.append_nil, length_delimit]
    omega
  split_ifs <;> simp only [fpErr, hZero, hNilRaw, hNilNat, hNilBool, hBsApp, hFsApp, hArgsApp] <;>
    omega

lemma bitEncode_fp_le_pot (st : FactParseState) (hm : st.1 ≤ 7) :
    (bitEncode st).length ≤ 8 * fpPot st + 40 := by
  rcases st with ⟨m, ⟨fs, r⟩, ⟨args, bs⟩⟩
  dsimp only [fpPot] at hm ⊢
  rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
    bitEncode_nat_eq]
  have hmLen : (encodeNat m).length ≤ 3 := encodeNat_len_le_pow m 3 (by omega)
  omega

lemma isPolyTime_parseFactList : IsPolyTime parseFactList := by
  have hstep : IsPolyTime (fun q : (Bool × FactParseState) × Bool => stepFactList q.1.2 q.2) := by
    have hst : IsPolyTime (fun q : (Bool × FactParseState) × Bool => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hm : IsPolyTime (fun q : (Bool × FactParseState) × Bool => q.1.2.1) :=
      isPolyTime_comp hst isPolyTime_fst
    have hfs : IsPolyTime (fun q : (Bool × FactParseState) × Bool => q.1.2.2.1.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_fst)
        isPolyTime_fst
    have hr : IsPolyTime (fun q : (Bool × FactParseState) × Bool => q.1.2.2.1.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_fst)
        isPolyTime_snd
    have hargs : IsPolyTime (fun q : (Bool × FactParseState) × Bool => q.1.2.2.2.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_snd)
        isPolyTime_fst
    have hbs : IsPolyTime (fun q : (Bool × FactParseState) × Bool => q.1.2.2.2.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_snd)
        isPolyTime_snd
    have hbList : IsPolyTime (fun q : (Bool × FactParseState) × Bool => [q.2]) :=
      isPolyTime_comp isPolyTime_snd isPolyTime_singleton
    have hbsApp : IsPolyTime (fun q : (Bool × FactParseState) × Bool => q.1.2.2.2.2 ++ [q.2]) :=
      combineP hbs hbList isPolyTime_append
    have hnt : IsPolyTime (fun q : (Bool × FactParseState) × Bool => noTrailingFalse q.1.2.2.2.2) :=
      isPolyTime_comp hbs isPolyTime_noTrailingFalse
    have hofb : IsPolyTime (fun q : (Bool × FactParseState) × Bool => ofBitsLE q.1.2.2.2.2) :=
      isPolyTime_comp hbs isPolyTime_ofBitsLE
    have hmk : ∀ (pm : (Bool × FactParseState) × Bool → ℕ)
        (pfs : (Bool × FactParseState) × Bool → List RawTerm)
        (pr : (Bool × FactParseState) × Bool → ℕ)
        (pargs : (Bool × FactParseState) × Bool → List ℕ)
        (pbs : (Bool × FactParseState) × Bool → List Bool),
        IsPolyTime pm → IsPolyTime pfs → IsPolyTime pr → IsPolyTime pargs → IsPolyTime pbs →
        IsPolyTime (fun q => (pm q, ((pfs q, pr q), (pargs q, pbs q)))) := by
      intro pm pfs pr pargs pbs h1 h2 h3 h4 h5
      exact isPolyTime_pair h1 (isPolyTime_pair (isPolyTime_pair h2 h3) (isPolyTime_pair h4 h5))
    have hfsApp : IsPolyTime (fun q : (Bool × FactParseState) × Bool =>
        q.1.2.2.1.1 ++ [(q.1.2.2.1.2, q.1.2.2.2.1)]) :=
      combineP hfs (isPolyTime_comp (isPolyTime_pair hr hargs) isPolyTime_singleton) isPolyTime_append
    have hargsApp : IsPolyTime (fun q : (Bool × FactParseState) × Bool =>
        q.1.2.2.2.1 ++ [ofBitsLE q.1.2.2.2.2]) :=
      combineP hargs (isPolyTime_comp hofb isPolyTime_singleton) isPolyTime_append
    exact isPolyTime_ite (combineP hm (isPolyTime_const 0) isPolyTime_eqNat)
      (isPolyTime_ite isPolyTime_snd
        (hmk _ _ _ _ _ (isPolyTime_const 1) hfs (isPolyTime_const 0) (isPolyTime_const []) (isPolyTime_const []))
        (hmk _ _ _ _ _ (isPolyTime_const 5) hfs (isPolyTime_const 0) (isPolyTime_const []) (isPolyTime_const [])))
      (isPolyTime_ite (combineP hm (isPolyTime_const 1) isPolyTime_eqNat)
        (isPolyTime_ite isPolyTime_snd
          (hmk _ _ _ _ _ (isPolyTime_const 2) hfs (isPolyTime_const 0) (isPolyTime_const []) hbs)
          (isPolyTime_ite hnt
            (hmk _ _ _ _ _ (isPolyTime_const 3) hfs hofb (isPolyTime_const []) (isPolyTime_const []))
            (isPolyTime_const fpErr)))
        (isPolyTime_ite (combineP hm (isPolyTime_const 2) isPolyTime_eqNat)
          (hmk _ _ _ _ _ (isPolyTime_const 1) hfs (isPolyTime_const 0) (isPolyTime_const []) hbsApp)
          (isPolyTime_ite (combineP hm (isPolyTime_const 3) isPolyTime_eqNat)
            (isPolyTime_ite isPolyTime_snd
              (hmk _ _ _ _ _ (isPolyTime_const 4) hfs hr hargs (isPolyTime_const []))
              (hmk _ _ _ _ _ (isPolyTime_const 0) hfsApp (isPolyTime_const 0) (isPolyTime_const []) (isPolyTime_const [])))
            (isPolyTime_ite (combineP hm (isPolyTime_const 4) isPolyTime_eqNat)
              (isPolyTime_ite isPolyTime_snd
                (hmk _ _ _ _ _ (isPolyTime_const 7) hfs hr hargs hbs)
                (isPolyTime_ite hnt
                  (hmk _ _ _ _ _ (isPolyTime_const 3) hfs hr hargsApp (isPolyTime_const []))
                  (isPolyTime_const fpErr)))
              (isPolyTime_ite (combineP hm (isPolyTime_const 7) isPolyTime_eqNat)
                (hmk _ _ _ _ _ (isPolyTime_const 4) hfs hr hargs hbsApp)
                (isPolyTime_const fpErr))))))
  have hbound : ∀ (xs : List Bool) (st : FactParseState), st.1 ≤ 7 →
      (xs.foldl stepFactList st).1 ≤ 7 ∧
        fpPot (xs.foldl stepFactList st) ≤ fpPot st + 6 * xs.length := by
    intro xs
    induction xs with
    | nil => intro st h; simp [h]
    | cons b xs ih =>
      intro st h
      simp only [List.foldl_cons, List.length_cons]
      have hs := fpPot_step st b
      have hrec := ih (stepFactList st b) hs.1
      exact ⟨hrec.1, by omega⟩
  have hfold := isPolyTime_foldlCtx (init := fun _ : Bool => fpInit)
    (isPolyTime_const fpInit) hstep
    (Polynomial.C 48 * Polynomial.X + Polynomial.C 40) (by
      intro a done rem
      change (bitEncode (done.foldl stepFactList fpInit)).length ≤ _
      have hb := hbound done fpInit (by simp [fpInit])
      have hinitPot : fpPot fpInit = 0 := rfl
      have hle := bitEncode_fp_le_pot (done.foldl stepFactList fpInit) hb.1
      have hdone : done.length ≤ (bitEncode (a, done ++ rem)).length := by
        rw [bitEncode_pair_len, bitEncode_listBool_len, List.length_append]; omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  exact combineP (isPolyTime_const false) isPolyTime_id hfold

def checkArity (n : ℕ) (ar : Fin n → ℕ) (fs : List RawTerm) : Bool :=
  let arList := (List.finRange n).map ar
  listAll (fs.map (fun f => decide (f.1 + 1 ≤ n) && decide (f.2.length = arList[f.1]?.getD 0)))

lemma isPolyTime_checkArity (n : ℕ) (ar : Fin n → ℕ) : IsPolyTime (checkArity n ar) := by
  let arList : List ℕ := (List.finRange n).map ar
  exact isPolyTime_allCtx isPolyTime_id
    (combineP
      (combineP
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_const 1) isPolyTime_addNat)
        (isPolyTime_const n) isPolyTime_leNat)
      (combineP
        (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_listLength)
        (combineP (isPolyTime_const arList) (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
          (isPolyTime_listGetD 0))
        isPolyTime_eqNat)
      isPolyTime_and)

lemma checkArity_iff (n : ℕ) (ar : Fin n → ℕ) (fs : List RawTerm) :
    checkArity n ar fs = true ↔
      ∃ l : List (Term n), (∀ v ∈ l, v.2.length = ar v.1) ∧ l.map termToRaw = fs := by
  unfold checkArity
  rw [listAll_eq_true]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hall
    induction fs with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons f rest ih =>
      have hf := hall f (List.mem_cons_self ..)
      have hlt : f.1 < n := by omega
      have har : f.2.length = ar ⟨f.1, hlt⟩ := by
        have h2 := hf.2
        have hget : ((List.finRange n).map ar)[f.1]? = some (ar ⟨f.1, hlt⟩) := by
          rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_map, List.getElem_finRange]
          rfl
        rw [hget, Option.getD_some] at h2
        exact h2
      obtain ⟨l, hl, hmap⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      refine ⟨(⟨f.1, hlt⟩, f.2) :: l, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact har
        · exact hl v hv'
      · simp [termToRaw, hmap]
  · rintro ⟨l, hl, rfl⟩
    intro f hf
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
    refine ⟨by simp only [termToRaw]; have := v.1.isLt; omega, ?_⟩
    have hget : ((List.finRange n).map ar)[v.1.val]? = some (ar v.1) := by
      rw [List.getElem?_eq_getElem (by simp [v.1.isLt]), List.getElem_map, List.getElem_finRange]
      rfl
    rw [termToRaw, hget, Option.getD_some]
    exact hl v hv

def validRaw (n : ℕ) (ar : Fin n → ℕ) (w : List Bool) : Bool :=
  let st := parseFactList w
  decide (st.1 = 5) && checkArity n ar st.2.1.1

lemma isPolyTime_validRaw (n : ℕ) (ar : Fin n → ℕ) : IsPolyTime (validRaw n ar) :=
  combineP
    (combineP (isPolyTime_comp isPolyTime_parseFactList isPolyTime_fst) (isPolyTime_const 5)
      isPolyTime_eqNat)
    (isPolyTime_comp
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_parseFactList isPolyTime_snd)
        isPolyTime_fst) isPolyTime_fst)
      (isPolyTime_checkArity n ar))
    isPolyTime_and

lemma validRaw_iff (n : ℕ) (ar : Fin n → ℕ) (w : List Bool) :
    validRaw n ar w = true ↔
      ∃ l : List (Term n), (∀ v ∈ l, v.2.length = ar v.1) ∧ encFactList l = w := by
  unfold validRaw
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkArity_iff]
  constructor
  · rintro ⟨hmode, l, hvalid, hmap⟩
    refine ⟨l, hvalid, ?_⟩
    have hsound := parseFactList_sound w (by omega)
    simp only [emitFactState, hmode, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega,
      show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega,
      show (5 : ℕ) ≠ 7 by omega, ↓reduceIte] at hsound
    rw [encFactList_eq_encRawFactList, hmap]
    exact hsound
  · rintro ⟨l, hvalid, rfl⟩
    rw [encFactList_eq_encRawFactList, parseFactList_encRawFactList]
    exact ⟨rfl, l, hvalid, rfl⟩

lemma parseFactList_of_encFactList {n : ℕ} (l : List (Term n)) :
    (parseFactList (encFactList l)).2.1.1 = l.map termToRaw := by
  rw [encFactList_eq_encRawFactList, parseFactList_encRawFactList]

/-! ## Part 4: Bitmask Representation and Inductive `HasPolyEval` for All 12 Constructors -/

def ValidDB (n : ℕ) (Dlist : List RawTerm) (D : Finset (Term n)) : Prop :=
  Dlist.Nodup ∧ (∀ r ∈ Dlist, r.1 < n) ∧ (∀ t : Term n, termToRaw t ∈ Dlist ↔ t ∈ D)

def RepMask (n : ℕ) (Dlist : List RawTerm) (m : Mask) (E : Finset (Term n)) : Prop :=
  m.length = Dlist.length ∧
  (∀ t ∈ E, termToRaw t ∈ Dlist) ∧
  (∀ (i : ℕ) (hi : i < Dlist.length) (t : Term n), Dlist[i] = termToRaw t →
    (m[i]?.getD false = true ↔ t ∈ E))

def RepEnv (n : ℕ) (Dlist : List RawTerm) (env : Env) (e : ℕ → Finset (Term n)) : Prop :=
  ∀ i : ℕ, RepMask n Dlist (env.1[i]?.getD env.2) (e i)

def RepW (n : ℕ) (Dlist : List RawTerm) (Wlist : List Mask) (W : Finset (Term n) → Prop) : Prop :=
  (∀ m ∈ Wlist, m.length = Dlist.length) ∧
  (∀ (m : Mask) (E : Finset (Term n)), RepMask n Dlist m E → (m ∈ Wlist ↔ W E))

lemma ValidDB.length_eq_card {n : ℕ} {Dlist : List RawTerm} {D : Finset (Term n)}
    (hDB : ValidDB n Dlist D) : Dlist.length = D.card := by
  have hbij : D.image termToRaw = Dlist.toFinset := by
    ext r
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact (hDB.2.2 t).mpr ht
    · intro hr
      have hlt := hDB.2.1 r hr
      refine ⟨(⟨r.1, hlt⟩, r.2), (hDB.2.2 _).mp hr, rfl⟩
  have hcard1 : (D.image termToRaw).card = D.card :=
    Finset.card_image_of_injective D (fun _ _ h => termToRaw_inj h)
  rw [← hcard1, hbij, List.toFinset_card_of_nodup hDB.1]

lemma repMask_eq_iff {n : ℕ} {Dlist : List RawTerm} {D : Finset (Term n)}
    (hDB : ValidDB n Dlist D) {m₁ m₂ : Mask} {E₁ E₂ : Finset (Term n)}
    (h₁ : RepMask n Dlist m₁ E₁) (h₂ : RepMask n Dlist m₂ E₂) :
    m₁ = m₂ ↔ E₁ = E₂ := by
  constructor
  · intro heq
    subst heq
    ext t
    constructor
    · intro ht1
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (h₁.2.1 t ht1)
      exact (h₂.2.2 i hi t hget).mp ((h₁.2.2 i hi t hget).mpr ht1)
    · intro ht2
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (h₂.2.1 t ht2)
      exact (h₁.2.2 i hi t hget).mp ((h₂.2.2 i hi t hget).mpr ht2)
  · intro heq
    subst heq
    apply List.ext_getElem (h₁.1.trans h₂.1.symm)
    intro i hi1 hi2
    have hi : i < Dlist.length := h₁.1 ▸ hi1
    have hlt := hDB.2.1 Dlist[i] (List.getElem_mem hi)
    let t : Term n := (⟨Dlist[i].1, hlt⟩, Dlist[i].2)
    have ht : Dlist[i] = termToRaw t := rfl
    have b1 := h₁.2.2 i hi t ht
    have b2 := h₂.2.2 i hi t ht
    simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some] at b1 b2
    exact Bool.eq_iff_iff.mpr (b1.trans b2.symm)

lemma repMask_subset_union_iff {n : ℕ} {Dlist : List RawTerm} {D : Finset (Term n)}
    (hDB : ValidDB n Dlist D) {m₁ m₂ m₃ : Mask} {E₁ E₂ E₃ : Finset (Term n)}
    (h₁ : RepMask n Dlist m₁ E₁) (h₂ : RepMask n Dlist m₂ E₂) (h₃ : RepMask n Dlist m₃ E₃) :
    (∀ i < Dlist.length, m₁[i]?.getD false = true →
      m₂[i]?.getD false = true ∨ m₃[i]?.getD false = true) ↔ E₁ ⊆ E₂ ∪ E₃ := by
  constructor
  · intro hall t ht1
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (h₁.2.1 t ht1)
    have hm1 := (h₁.2.2 i hi t hget).mpr ht1
    rcases hall i hi hm1 with hm2 | hm3
    · exact Finset.mem_union_left _ ((h₂.2.2 i hi t hget).mp hm2)
    · exact Finset.mem_union_right _ ((h₃.2.2 i hi t hget).mp hm3)
  · intro hsub i hi hm1
    have hlt := hDB.2.1 Dlist[i] (List.getElem_mem hi)
    let t : Term n := (⟨Dlist[i].1, hlt⟩, Dlist[i].2)
    have ht : Dlist[i] = termToRaw t := rfl
    have ht1 : t ∈ E₁ := (h₁.2.2 i hi t ht).mp hm1
    rcases Finset.mem_union.mp (hsub ht1) with ht2 | ht3
    · left; exact (h₂.2.2 i hi t ht).mpr ht2
    · right; exact (h₃.2.2 i hi t ht).mpr ht3

lemma repEnv_push {n : ℕ} {Dlist : List RawTerm} {env : Env} {e : ℕ → Finset (Term n)}
    {m : Mask} {x : Finset (Term n)}
    (hm : RepMask n Dlist m x) (he : RepEnv n Dlist env e) :
    RepEnv n Dlist (m :: env.1, env.2) (fun i => if i = 0 then x else e (i - 1)) := by
  intro i
  cases i with
  | zero => simpa using hm
  | succ j => simpa using he j

def maskElems (Dlist : List RawTerm) (m : Mask) : List RawTerm :=
  (List.range Dlist.length).flatMap (fun i =>
    if m[i]?.getD false then [Dlist[i]?.getD (0, [])] else [])

lemma isPolyTime_maskElems : IsPolyTime (fun p : List RawTerm × Mask => maskElems p.1 p.2) :=
  isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_listIndices)
    (isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
        (isPolyTime_listGetD false))
      (isPolyTime_comp
        (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
          (isPolyTime_listGetD (0, [])))
        isPolyTime_singleton)
      (isPolyTime_const []))

lemma mem_maskElems {n : ℕ} {Dlist : List RawTerm} {D : Finset (Term n)}
    (hDB : ValidDB n Dlist D) {m : Mask} {E : Finset (Term n)} (hm : RepMask n Dlist m E) :
    (∀ r ∈ maskElems Dlist m, r.1 < n) ∧
    (∀ t : Term n, termToRaw t ∈ maskElems Dlist m ↔ t ∈ E) := by
  constructor
  · intro r hr
    simp only [maskElems, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨i, hi, hmem⟩ := hr
    split_ifs at hmem with hb
    · simp only [List.mem_singleton, List.getElem?_eq_getElem hi, Option.getD_some] at hmem
      rw [hmem]; exact hDB.2.1 _ (List.getElem_mem hi)
    · simp at hmem
  · intro t
    simp only [maskElems, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨i, hi, hmem⟩
      split_ifs at hmem with hb
      · simp only [List.mem_singleton, List.getElem?_eq_getElem hi, Option.getD_some] at hmem
        exact (hm.2.2 i hi t hmem.symm).mp hb
      · simp at hmem
    · intro ht
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (hm.2.1 t ht)
      refine ⟨i, hi, ?_⟩
      have hb := (hm.2.2 i hi t hget).mpr ht
      simp only [hb, ↓reduceIte, List.mem_singleton, List.getElem?_eq_getElem hi, Option.getD_some,
        hget]

/-! ### 4A. `Satisfies q (e i)` evaluator -/

def lookupBind (σ : List (ℕ × ℕ)) (v : ℕ) : Bool × ℕ :=
  σ.foldl (fun acc p => if !acc.1 && decide (p.1 = v) then (true, p.2) else acc) (false, 0)

def ConsistentBind (σ : List (ℕ × ℕ)) : Prop :=
  ∀ x y₁ y₂, (x, y₁) ∈ σ → (x, y₂) ∈ σ → y₁ = y₂

def ValidBind (σ : List (ℕ × ℕ)) (μ : ℕ → ℕ) : Prop :=
  ∀ p ∈ σ, μ p.1 = p.2

lemma lookupBind_foldl_true (σ : List (ℕ × ℕ)) (v c : ℕ) :
    σ.foldl (fun acc p => if !acc.1 && decide (p.1 = v) then (true, p.2) else acc) (true, c) =
      (true, c) := by
  induction σ with
  | nil => rfl
  | cons p rest ih => simpa using ih

lemma lookupBind_spec (σ : List (ℕ × ℕ)) (v : ℕ) :
    ((lookupBind σ v).1 = true → (v, (lookupBind σ v).2) ∈ σ) ∧
    ((lookupBind σ v).1 = false → ∀ c, (v, c) ∉ σ) := by
  unfold lookupBind
  induction σ with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, Bool.not_false, Bool.true_and]
    by_cases hp : p.1 = v
    · simp only [hp, decide_true, ↓reduceIte, lookupBind_foldl_true]
      refine ⟨fun _ => ?_, fun h => by cases h⟩
      rcases p with ⟨x, y⟩
      dsimp only at hp ⊢
      subst hp
      exact List.mem_cons_self ..
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => List.mem_cons_of_mem _ (ih.1 h), fun h c hc => ?_⟩
      rcases List.mem_cons.mp hc with heq | hmem
      · exact hp (congrArg Prod.fst heq).symm
      · exact ih.2 h c hmem

lemma lookupBind_eq_of_consistent {σ : List (ℕ × ℕ)} (hC : ConsistentBind σ) {v c : ℕ}
    (hm : (v, c) ∈ σ) : lookupBind σ v = (true, c) := by
  have hs := lookupBind_spec σ v
  cases h1 : (lookupBind σ v).1 with
  | false => exact absurd hm (hs.2 h1 c)
  | true =>
    have hm2 := hs.1 h1
    have heq := hC v (lookupBind σ v).2 c hm2 hm
    exact Prod.ext h1 heq

lemma exists_validBind_of_consistent {σ : List (ℕ × ℕ)} (hC : ConsistentBind σ) :
    ∃ μ : ℕ → ℕ, ValidBind σ μ := by
  refine ⟨fun v => (lookupBind σ v).2, ?_⟩
  intro p hp
  rcases p with ⟨v, c⟩
  have h := lookupBind_eq_of_consistent hC hp
  simp [h]

lemma isPolyTime_lookupBind : IsPolyTime (fun q : List (ℕ × ℕ) × ℕ => lookupBind q.1 q.2) := by
  have hstep : IsPolyTime (fun q : (ℕ × (Bool × ℕ)) × (ℕ × ℕ) =>
      if !q.1.2.1 && decide (q.2.1 = q.1.1) then (true, q.2.2) else q.1.2) :=
    isPolyTime_ite
      (combineP
        (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
          isPolyTime_fst) isPolyTime_not)
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
          (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_eqNat)
        isPolyTime_and)
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp isPolyTime_snd isPolyTime_snd))
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have hinv : ∀ (xs : List (ℕ × ℕ)) (v : ℕ) (acc : Bool × ℕ),
      let r := xs.foldl (fun a p => if !a.1 && decide (p.1 = v) then (true, p.2) else a) acc
      r.2 = acc.2 ∨ ∃ x, (x, r.2) ∈ xs := by
    intro xs v
    induction xs with
    | nil => intro acc; left; rfl
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases ih (if !acc.1 && decide (p.1 = v) then (true, p.2) else acc) with h | ⟨x, hx⟩
      · rw [h]
        split_ifs
        · right; exact ⟨p.1, List.mem_cons_self ..⟩
        · left; rfl
      · right; exact ⟨x, List.mem_cons_of_mem _ hx⟩
  have hlenMem : ∀ (xs : List (ℕ × ℕ)) (x y : ℕ), (x, y) ∈ xs →
      (bitEncode y).length ≤ (bitEncode xs).length := by
    intro xs x y hm
    induction xs with
    | nil => cases hm
    | cons p rest ih =>
      simp only [bitEncode_list_cons, List.length_append, length_delimit]
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [bitEncode_pair_len]; omega
      · have := ih hm'; omega
  have hfold := isPolyTime_foldlCtx (init := fun _ : ℕ => (false, (0 : ℕ)))
    (isPolyTime_const (false, 0)) hstep
    (Polynomial.X + Polynomial.C 10) (by
      intro a done rem
      change (bitEncode (done.foldl
        (fun acc p => if !acc.1 && decide (p.1 = a) then (true, p.2) else acc) (false, 0))).length ≤ _
      have hi := hinv done a (false, 0)
      dsimp only at hi
      generalize hr : done.foldl
        (fun acc p => if !acc.1 && decide (p.1 = a) then (true, p.2) else acc) (false, 0) = r at hi ⊢
      rw [bitEncode_pair_len, bitEncode_bool_len]
      have h2 : (bitEncode r.2).length ≤ (bitEncode (a, done ++ rem)).length := by
        rcases hi with h0 | ⟨x, hx⟩
        · rw [h0]; exact Nat.zero_le _
        · have h1 := hlenMem (done ++ rem) x r.2 (List.mem_append_left rem hx)
          rw [bitEncode_pair_len]; omega
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega)
  exact combineP isPolyTime_snd isPolyTime_fst hfold

def matchVarsAux (idx : ℕ) : List ℕ → List ℕ → List (ℕ × ℕ) → Bool × List (ℕ × ℕ)
  | [], _, σ => (true, σ)
  | v :: vs, vals, σ =>
    let c := vals[idx]?.getD 0
    let lu := lookupBind σ v
    if lu.1 then
      if decide (lu.2 = c) then matchVarsAux (idx + 1) vs vals σ else (false, [])
    else
      matchVarsAux (idx + 1) vs vals ((v, c) :: σ)

def matchVars (vars : List ℕ) (vals : List ℕ) (σ : List (ℕ × ℕ)) : Bool × List (ℕ × ℕ) :=
  if decide (vals.length = vars.length) then matchVarsAux 0 vars vals σ else (false, [])

lemma isPolyTime_matchVarsAux (idx : ℕ) (vars : List ℕ) :
    IsPolyTime (fun p : List ℕ × List (ℕ × ℕ) => matchVarsAux idx vars p.1 p.2) := by
  induction vars generalizing idx with
  | nil =>
    exact isPolyTime_pair (isPolyTime_const true) isPolyTime_snd
  | cons v vs ih =>
    have hc : IsPolyTime (fun p : List ℕ × List (ℕ × ℕ) => p.1[idx]?.getD 0) :=
      combineP isPolyTime_fst (isPolyTime_const idx) (isPolyTime_listGetD 0)
    have hlu : IsPolyTime (fun p : List ℕ × List (ℕ × ℕ) => lookupBind p.2 v) :=
      combineP isPolyTime_snd (isPolyTime_const v) isPolyTime_lookupBind
    have hlu1 : IsPolyTime (fun p : List ℕ × List (ℕ × ℕ) => (lookupBind p.2 v).1) :=
      isPolyTime_comp hlu isPolyTime_fst
    have hlu2 : IsPolyTime (fun p : List ℕ × List (ℕ × ℕ) => (lookupBind p.2 v).2) :=
      isPolyTime_comp hlu isPolyTime_snd
    have hrec1 : IsPolyTime (fun p : List ℕ × List (ℕ × ℕ) => matchVarsAux (idx + 1) vs p.1 p.2) :=
      ih (idx + 1)
    have hcons : IsPolyTime (fun p : List ℕ × List (ℕ × ℕ) => (v, p.1[idx]?.getD 0) :: p.2) :=
      combineP (isPolyTime_pair (isPolyTime_const v) hc) isPolyTime_snd isPolyTime_cons
    have hrec2 : IsPolyTime (fun p : List ℕ × List (ℕ × ℕ) =>
        matchVarsAux (idx + 1) vs p.1 ((v, p.1[idx]?.getD 0) :: p.2)) :=
      isPolyTime_comp (isPolyTime_pair isPolyTime_fst hcons) (ih (idx + 1))
    exact isPolyTime_ite hlu1
      (isPolyTime_ite (combineP hlu2 hc isPolyTime_eqNat) hrec1 (isPolyTime_const (false, [])))
      hrec2

lemma isPolyTime_matchVars (vars : List ℕ) :
    IsPolyTime (fun p : List ℕ × List (ℕ × ℕ) => matchVars vars p.1 p.2) :=
  isPolyTime_ite
    (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_listLength) (isPolyTime_const vars.length)
      isPolyTime_eqNat)
    (isPolyTime_matchVarsAux 0 vars)
    (isPolyTime_const (false, []))

lemma matchVarsAux_sound (idx : ℕ) (vars vals : List ℕ) (σ : List (ℕ × ℕ))
    (hC : ConsistentBind σ) (hlen : idx + vars.length ≤ vals.length)
    (hok : (matchVarsAux idx vars vals σ).1 = true) :
    ConsistentBind (matchVarsAux idx vars vals σ).2 ∧
    (∀ p ∈ σ, p ∈ (matchVarsAux idx vars vals σ).2) ∧
    (∀ (j : ℕ) (hj : j < vars.length), (vars[j], vals[idx + j]'(by omega)) ∈ (matchVarsAux idx vars vals σ).2) := by
  induction vars generalizing idx σ with
  | nil =>
    exact ⟨hC, fun _ h => h, fun j hj => by simp at hj⟩
  | cons v vs ih =>
    simp only [matchVarsAux] at hok ⊢
    have hi : idx < vals.length := by simp at hlen; omega
    have hget : vals[idx]?.getD 0 = vals[idx] := by
      simp [List.getElem?_eq_getElem hi]
    cases hlu1 : (lookupBind σ v).1 with
    | true =>
      simp only [hlu1, ↓reduceIte] at hok ⊢
      by_cases heq : (lookupBind σ v).2 = vals[idx]?.getD 0
      · simp only [heq, decide_true, ↓reduceIte] at hok ⊢
        have hrec := ih (idx + 1) σ hC (by simp at hlen; omega) hok
        refine ⟨hrec.1, hrec.2.1, ?_⟩
        intro j hj
        cases j with
        | zero =>
          have hm := (lookupBind_spec σ v).1 hlu1
          rw [heq, hget] at hm
          simpa using hrec.2.1 _ hm
        | succ j' =>
          have := hrec.2.2 j' (by simp at hj; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
    | false =>
      simp only [hlu1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hC' : ConsistentBind ((v, vals[idx]?.getD 0) :: σ) := by
        intro x y₁ y₂ h1 h2
        rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
        · exact (Prod.mk.inj (h1'.trans h2'.symm)).2
        · have hx : x = v := (Prod.mk.inj h1').1
          subst hx
          exact absurd h2' ((lookupBind_spec σ x).2 hlu1 y₂)
        · have hx : x = v := (Prod.mk.inj h2').1
          subst hx
          exact absurd h1' ((lookupBind_spec σ x).2 hlu1 y₁)
        · exact hC x y₁ y₂ h1' h2'
      have hrec := ih (idx + 1) ((v, vals[idx]?.getD 0) :: σ) hC' (by simp at hlen; omega) hok
      refine ⟨hrec.1, fun p hp => hrec.2.1 p (List.mem_cons_of_mem _ hp), ?_⟩
      intro j hj
      cases j with
      | zero =>
        have hm := hrec.2.1 (v, vals[idx]?.getD 0) (List.mem_cons_self ..)
        simpa [hget] using hm
      | succ j' =>
        have := hrec.2.2 j' (by simp at hj; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this

lemma matchVarsAux_complete (idx : ℕ) (vars vals : List ℕ) (σ : List (ℕ × ℕ)) (μ : ℕ → ℕ)
    (hV : ValidBind σ μ) (hlen : idx + vars.length ≤ vals.length)
    (hmap : ∀ (j : ℕ) (hj : j < vars.length), μ vars[j] = vals[idx + j]'(by omega)) :
    (matchVarsAux idx vars vals σ).1 = true ∧ ValidBind (matchVarsAux idx vars vals σ).2 μ := by
  induction vars generalizing idx σ with
  | nil => exact ⟨rfl, hV⟩
  | cons v vs ih =>
    simp only [matchVarsAux]
    have hi : idx < vals.length := by simp at hlen; omega
    have hget : vals[idx]?.getD 0 = vals[idx] := by simp [List.getElem?_eq_getElem hi]
    have hv : μ v = vals[idx] := by
      have h0 := hmap 0 (by simp)
      simpa using h0
    have hmap' : ∀ (j : ℕ) (hj : j < vs.length), μ vs[j] = vals[idx + 1 + j]'(by simp at hlen; omega) := by
      intro j hj
      have := hmap (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    cases hlu1 : (lookupBind σ v).1 with
    | true =>
      simp only [↓reduceIte]
      have hm := (lookupBind_spec σ v).1 hlu1
      have heq : (lookupBind σ v).2 = vals[idx]?.getD 0 := by
        rw [hget, ← hv]; exact (hV _ hm).symm
      simp only [heq, decide_true, ↓reduceIte]
      exact ih (idx + 1) σ hV (by simp at hlen; omega) hmap'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hV' : ValidBind ((v, vals[idx]?.getD 0) :: σ) μ := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hget]; exact hv
        · exact hV p hp'
      exact ih (idx + 1) ((v, vals[idx]?.getD 0) :: σ) hV' (by simp at hlen; omega) hmap'

lemma matchVars_sound (vars vals : List ℕ) (σ : List (ℕ × ℕ))
    (hC : ConsistentBind σ) (hok : (matchVars vars vals σ).1 = true) :
    ConsistentBind (matchVars vars vals σ).2 ∧
    (∀ p ∈ σ, p ∈ (matchVars vars vals σ).2) ∧
    (∀ μ, ValidBind (matchVars vars vals σ).2 μ → vars.map μ = vals) := by
  unfold matchVars at hok ⊢
  by_cases hlen : vals.length = vars.length
  · simp only [hlen, decide_true, ↓reduceIte] at hok ⊢
    have hs := matchVarsAux_sound 0 vars vals σ hC (by omega) hok
    refine ⟨hs.1, hs.2.1, ?_⟩
    intro μ hV
    apply List.ext_getElem (by simp [hlen])
    intro j hj1 hj2
    have hm := hs.2.2 j (by simpa using hj1)
    have hval := hV _ hm
    simpa using hval
  · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte] at hok

lemma matchVars_complete (vars vals : List ℕ) (σ : List (ℕ × ℕ)) (μ : ℕ → ℕ)
    (hV : ValidBind σ μ) (hmap : vars.map μ = vals) :
    (matchVars vars vals σ).1 = true ∧ ValidBind (matchVars vars vals σ).2 μ := by
  unfold matchVars
  have hlen : vals.length = vars.length := by rw [← hmap, List.length_map]
  simp only [hlen, decide_true, ↓reduceIte]
  apply matchVarsAux_complete 0 vars vals σ μ hV (by omega)
  intro j hj
  have hget := congrArg (fun l : List ℕ => l[j]?) hmap
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (show j < vals.length by omega), Option.map_some,
    Option.some.injEq] at hget
  simpa using hget

def checkSat {n : ℕ} : List (Term n) → List RawTerm → List (ℕ × ℕ) → Bool
  | [], _, _ => true
  | A :: rest, E, σ =>
    listAny (E.map (fun t =>
      if decide (t.1 = A.1.val) then
        let mr := matchVars A.2 t.2 σ
        if mr.1 then checkSat rest E mr.2 else false
      else false))

lemma isPolyTime_checkSat {n : ℕ} (q : List (Term n)) :
    IsPolyTime (fun p : List RawTerm × List (ℕ × ℕ) => checkSat q p.1 p.2) := by
  induction q with
  | nil => exact isPolyTime_const true
  | cons A rest ih =>
    have hRelEq : IsPolyTime (fun q : (List RawTerm × List (ℕ × ℕ)) × RawTerm =>
        decide (q.2.1 = A.1.val)) :=
      combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_const A.1.val)
        isPolyTime_eqNat
    have hMR : IsPolyTime (fun q : (List RawTerm × List (ℕ × ℕ)) × RawTerm =>
        matchVars A.2 q.2.2 q.1.2) :=
      isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
          (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
        (isPolyTime_matchVars A.2)
    have hRec : IsPolyTime (fun q : (List RawTerm × List (ℕ × ℕ)) × RawTerm =>
        checkSat rest q.1.1 (matchVars A.2 q.2.2 q.1.2).2) :=
      isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
          (isPolyTime_comp hMR isPolyTime_snd))
        ih
    exact isPolyTime_anyCtx isPolyTime_fst
      (isPolyTime_ite hRelEq
        (isPolyTime_ite (isPolyTime_comp hMR isPolyTime_fst) hRec (isPolyTime_const false))
        (isPolyTime_const false))

lemma checkSat_iff {n : ℕ} (q : List (Term n)) (E : List RawTerm) (r : Finset (Term n))
    (_hE1 : ∀ x ∈ E, x.1 < n) (hE2 : ∀ t : Term n, termToRaw t ∈ E ↔ t ∈ r)
    (σ : List (ℕ × ℕ)) (hC : ConsistentBind σ) :
    checkSat q E σ = true ↔ ∃ μ : ℕ → ℕ, ValidBind σ μ ∧ ∀ A ∈ q, (A.1, A.2.map μ) ∈ r := by
  induction q generalizing σ with
  | nil =>
    simp only [checkSat, List.not_mem_nil, false_implies, implies_true, and_true, true_iff]
    exact exists_validBind_of_consistent hC
  | cons A rest ih =>
    simp only [checkSat, listAny_eq_true, List.mem_map]
    constructor
    · rintro ⟨t, htE, hcond⟩
      split_ifs at hcond with hrel hmr
      · simp only [decide_eq_true_eq] at hrel
        have hs := matchVars_sound A.2 t.2 σ hC hmr
        obtain ⟨μ, hV', hrest⟩ := (ih (matchVars A.2 t.2 σ).2 hs.1).mp hcond
        refine ⟨μ, fun p hp => hV' p (hs.2.1 p hp), ?_⟩
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · have hmap := hs.2.2 μ hV'
          have hraw : termToRaw (B.1, B.2.map μ) = t := by
            rcases t with ⟨tr, tv⟩
            dsimp only at hrel hmap
            simp [termToRaw, hrel, hmap]
          exact (hE2 _).mp (hraw ▸ htE)
        · exact hrest B hB'
    · rintro ⟨μ, hV, hall⟩
      have hA : (A.1, A.2.map μ) ∈ r := hall A (List.mem_cons_self ..)
      have htE : termToRaw (A.1, A.2.map μ) ∈ E := (hE2 _).mpr hA
      refine ⟨termToRaw (A.1, A.2.map μ), htE, ?_⟩
      simp only [termToRaw, decide_true, ↓reduceIte]
      have hmc := matchVars_complete A.2 (A.2.map μ) σ μ hV rfl
      simp only [hmc.1, ↓reduceIte]
      have hC' : ConsistentBind (matchVars A.2 (A.2.map μ) σ).2 :=
        (matchVars_sound A.2 (A.2.map μ) σ hC hmc.1).1
      exact (ih _ hC').mpr ⟨μ, hmc.2, fun B hB => hall B (List.mem_cons_of_mem _ hB)⟩

/-! ### 4B. `KeyEqual` evaluator -/

def optGetEq (a b : List ℕ) (pos : ℕ) : Bool :=
  if decide (pos + 1 ≤ a.length) then
    decide (pos + 1 ≤ b.length) && decide (a[pos]?.getD 0 = b[pos]?.getD 0)
  else
    !decide (pos + 1 ≤ b.length)

lemma optGetEq_iff (a b : List ℕ) (pos : ℕ) :
    optGetEq a b pos = true ↔ a[pos]? = b[pos]? := by
  unfold optGetEq
  by_cases ha : pos < a.length <;> by_cases hb : pos < b.length
  · have ha1 : pos + 1 ≤ a.length := by omega
    have hb1 : pos + 1 ≤ b.length := by omega
    simp only [ha1, hb1, decide_true, ↓reduceIte, Bool.true_and, decide_eq_true_eq,
      List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some, Option.some.injEq]
  · have ha1 : pos + 1 ≤ a.length := by omega
    have hb1 : ¬ (pos + 1 ≤ b.length) := by omega
    simp [ha1, hb1, List.getElem?_eq_getElem ha, List.getElem?_eq_none (show b.length ≤ pos by omega)]
  · have ha1 : ¬ (pos + 1 ≤ a.length) := by omega
    have hb1 : pos + 1 ≤ b.length := by omega
    simp [ha1, hb1, List.getElem?_eq_none (show a.length ≤ pos by omega), List.getElem?_eq_getElem hb]
  · have ha1 : ¬ (pos + 1 ≤ a.length) := by omega
    have hb1 : ¬ (pos + 1 ≤ b.length) := by omega
    simp [ha1, hb1, List.getElem?_eq_none (show a.length ≤ pos by omega),
      List.getElem?_eq_none (show b.length ≤ pos by omega)]

lemma isPolyTime_optGetEq : IsPolyTime (fun p : (List ℕ × List ℕ) × ℕ => optGetEq p.1.1 p.1.2 p.2) := by
  have hp1 : IsPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.2 + 1) :=
    combineP isPolyTime_snd (isPolyTime_const 1) isPolyTime_addNat
  have ha : IsPolyTime (fun p : (List ℕ × List ℕ) × ℕ => decide (p.2 + 1 ≤ p.1.1.length)) :=
    combineP hp1 (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_listLength)
      isPolyTime_leNat
  have hb : IsPolyTime (fun p : (List ℕ × List ℕ) × ℕ => decide (p.2 + 1 ≤ p.1.2.length)) :=
    combineP hp1 (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_listLength)
      isPolyTime_leNat
  have heq : IsPolyTime (fun p : (List ℕ × List ℕ) × ℕ =>
      decide (p.1.1[p.2]?.getD 0 = p.1.2[p.2]?.getD 0)) :=
    combineP
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd (isPolyTime_listGetD 0))
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd (isPolyTime_listGetD 0))
      isPolyTime_eqNat
  exact isPolyTime_ite ha (combineP hb heq isPolyTime_and) (isPolyTime_comp hb isPolyTime_not)

noncomputable def keyEqRaw {n : ℕ} (key : Fin n → Finset ℕ) (u v : RawTerm) : Bool :=
  let keyList := (List.finRange n).map (fun r => (key r).toList)
  decide (u.1 = v.1) && listAll ((keyList[u.1]?.getD []).map (fun pos => optGetEq u.2 v.2 pos))

lemma isPolyTime_keyEqRaw {n : ℕ} (key : Fin n → Finset ℕ) :
    IsPolyTime (fun p : RawTerm × RawTerm => keyEqRaw key p.1 p.2) := by
  let keyList : List (List ℕ) := (List.finRange n).map (fun r => (key r).toList)
  have hRel : IsPolyTime (fun p : RawTerm × RawTerm => decide (p.1.1 = p.2.1)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_eqNat
  have hKeys : IsPolyTime (fun p : RawTerm × RawTerm => keyList[p.1.1]?.getD []) :=
    combineP (isPolyTime_const keyList) (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_listGetD [])
  have hOpt : IsPolyTime (fun q : (RawTerm × RawTerm) × ℕ => optGetEq q.1.1.2 q.1.2.2 q.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_pair
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
        isPolyTime_snd)
      isPolyTime_optGetEq
  exact combineP hRel (isPolyTime_allCtx hKeys hOpt) isPolyTime_and

lemma keyEqRaw_iff {n : ℕ} (key : Fin n → Finset ℕ) (u v : Term n) :
    keyEqRaw key (termToRaw u) (termToRaw v) = true ↔ KeyEqual key u v := by
  unfold keyEqRaw KeyEqual
  simp only [termToRaw, Bool.and_eq_true, listAll_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, optGetEq_iff]
  have hget : ((List.finRange n).map (fun r => (key r).toList))[u.1.val]? = some (key u.1).toList := by
    rw [List.getElem?_eq_getElem (by simp [u.1.isLt]), List.getElem_map, List.getElem_finRange]
    rfl
  rw [hget, Option.getD_some]
  simp only [Finset.mem_toList, Fin.ext_iff]
  exact and_congr_left (fun _ => decide_eq_true_iff)

/-! ### 4C. `subMasks` soundness and completeness -/

lemma subMasks_sound {n : ℕ} {Dlist : List RawTerm} {D : Finset (Term n)}
    (hDB : ValidDB n Dlist D) {base : Mask} {E : Finset (Term n)}
    (hBase : RepMask n Dlist base E) (r : ℕ) :
    ∀ m ∈ subMasks base r, ∃ s : Finset (Term n), s ⊆ E ∧ s.card ≤ r ∧ RepMask n Dlist m s := by
  induction r with
  | zero =>
    intro m hm
    simp only [subMasks, List.mem_singleton] at hm
    subst hm
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    refine ⟨by simp [hBase.1], by simp, ?_⟩
    intro i hi t _
    have hi' : i < base.length := hBase.1 ▸ hi
    simp [hi']
  | succ r ih =>
    intro m hm
    simp only [subMasks, List.mem_flatMap, List.mem_cons] at hm
    rcases hm with ⟨m0, hm0, rfl | hmAdd⟩
    · obtain ⟨s, hsE, hsc, hrm⟩ := ih m hm0
      exact ⟨s, hsE, by omega, hrm⟩
    · simp only [List.mem_range] at hmAdd
      obtain ⟨idx, hidx, hmem⟩ := hmAdd
      split_ifs at hmem with hb
      · simp only [List.mem_singleton] at hmem
        subst hmem
        obtain ⟨s, hsE, hsc, hrm⟩ := ih m0 hm0
        have hidxD : idx < Dlist.length := hBase.1 ▸ hidx
        have hlt := hDB.2.1 Dlist[idx] (List.getElem_mem hidxD)
        let x : Term n := (⟨Dlist[idx].1, hlt⟩, Dlist[idx].2)
        have hxRaw : Dlist[idx] = termToRaw x := rfl
        have hxE : x ∈ E := (hBase.2.2 idx hidxD x hxRaw).mp hb
        refine ⟨insert x s, Finset.insert_subset hxE hsE,
          (Finset.card_insert_le x s).trans (by omega), ?_⟩
        refine ⟨by rw [setBit_length, hrm.1], ?_, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | hts
          · exact hBase.2.1 x hxE
          · exact hrm.2.1 t hts
        · intro j hj t hjt
          rw [setBit_getD m0 idx j (hrm.1.symm ▸ hj)]
          simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, hrm.2.2 j hj t hjt]
          constructor
          · rintro (rfl | hts)
            · left; exact termToRaw_inj (hjt.symm.trans hxRaw)
            · right; exact hts
          · rintro (rfl | hts)
            · left
              have hnodup := hDB.1
              exact (List.Nodup.getElem_inj_iff hnodup).mp (hjt.trans hxRaw.symm)
            · right; exact hts
      · simp at hmem

lemma subMasks_complete {n : ℕ} {Dlist : List RawTerm} {D : Finset (Term n)}
    (hDB : ValidDB n Dlist D) {base : Mask} {E : Finset (Term n)}
    (hBase : RepMask n Dlist base E) (r : ℕ) :
    ∀ s : Finset (Term n), s ⊆ E → s.card ≤ r →
      ∃ m ∈ subMasks base r, RepMask n Dlist m s := by
  induction r with
  | zero =>
    intro s hsE hsc
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hsc)
    subst hs0
    refine ⟨base.map (fun _ => false), by simp [subMasks], ?_⟩
    refine ⟨by simp [hBase.1], by simp, ?_⟩
    intro i hi t _
    have hi' : i < base.length := hBase.1 ▸ hi
    simp [hi']
  | succ r ih =>
    intro s hsE hsc
    by_cases hempty : s = ∅
    · subst hempty
      obtain ⟨m0, hm0, hrm0⟩ := ih ∅ (Finset.empty_subset _) (by simp)
      refine ⟨m0, ?_, hrm0⟩
      simp only [subMasks, List.mem_flatMap, List.mem_cons]
      exact ⟨m0, hm0, Or.inl rfl⟩
    · obtain ⟨x, hxs⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let s' := s.erase x
      have hs'E : s' ⊆ E := (Finset.erase_subset x s).trans hsE
      have hs'c : s'.card ≤ r := by
        have hce : s'.card = s.card - 1 := Finset.card_erase_of_mem hxs
        omega
      obtain ⟨m0, hm0, hrm0⟩ := ih s' hs'E hs'c
      have hxE : x ∈ E := hsE hxs
      obtain ⟨idx, hidxD, hxRaw⟩ := List.getElem_of_mem (hBase.2.1 x hxE)
      have hb : base[idx]?.getD false = true := (hBase.2.2 idx hidxD x hxRaw).mpr hxE
      refine ⟨setBit m0 idx, ?_, ?_⟩
      · simp only [subMasks, List.mem_flatMap, List.mem_cons]
        refine ⟨m0, hm0, Or.inr ?_⟩
        simp only [List.mem_range]
        refine ⟨idx, hBase.1.symm ▸ hidxD, ?_⟩
        simp [hb]
      · refine ⟨by rw [setBit_length, hrm0.1], fun t ht => hBase.2.1 t (hsE ht), ?_⟩
        intro j hj t hjt
        rw [setBit_getD m0 idx j (hrm0.1.symm ▸ hj)]
        simp only [Bool.or_eq_true, decide_eq_true_eq, hrm0.2.2 j hj t hjt, s', Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hts⟩)
          · have : t = x := termToRaw_inj (hjt.symm.trans hxRaw)
            subst this; exact hxs
          · exact hts
        · intro hts
          by_cases htx : t = x
          · subst htx
            left
            exact (List.Nodup.getElem_inj_iff hDB.1).mp (hjt.trans hxRaw.symm)
          · right; exact ⟨htx, hts⟩

/-! ### 4D. Inductive `HasPolyEval` for all 12 constructors of `A` -/

def HasPolyEval (n _k : ℕ)
    (P : (ℕ → Finset (Term n)) → (Finset (Term n) → Prop) → Prop) : Prop :=
  ∃ f : EvalCtx → Bool, IsPolyTime f ∧
    ∀ (Dlist : List RawTerm) (D : Finset (Term n)) (env : Env) (e : ℕ → Finset (Term n))
      (Wlist : List Mask) (W : Finset (Term n) → Prop),
      ValidDB n Dlist D →
      RepEnv n Dlist env e →
      RepW n Dlist Wlist W →
      (f ((Dlist, env), Wlist) = true ↔ P e W)

lemma isPolyTime_envGet (i : ℕ) :
    IsPolyTime (fun ctx : EvalCtx => ctx.1.2.1[i]?.getD ctx.1.2.2) := by
  have h1 : IsPolyTime (fun ctx : EvalCtx => ctx.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have h2 : IsPolyTime (fun ctx : EvalCtx => ctx.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hIn : IsPolyTime (fun ctx : EvalCtx => decide (i + 1 ≤ ctx.1.2.1.length)) :=
    combineP (isPolyTime_const (i + 1)) (isPolyTime_comp h1 isPolyTime_listLength) isPolyTime_leNat
  have hAt : IsPolyTime (fun ctx : EvalCtx => ctx.1.2.1[i]?.getD []) :=
    combineP h1 (isPolyTime_const i) (isPolyTime_listGetD [])
  have hite := isPolyTime_ite hIn hAt h2
  have heq : (fun ctx : EvalCtx =>
      if decide (i + 1 ≤ ctx.1.2.1.length) then ctx.1.2.1[i]?.getD [] else ctx.1.2.2) =
      (fun ctx : EvalCtx => ctx.1.2.1[i]?.getD ctx.1.2.2) := by
    funext ⟨⟨Dlist, pref, defVal⟩, Wlist⟩
    by_cases hi : i < pref.length
    · have hi1 : i + 1 ≤ pref.length := by omega
      simp [hi1, List.getElem?_eq_getElem hi]
    · have hi1 : ¬ (i + 1 ≤ pref.length) := by omega
      simp [hi1, List.getElem?_eq_none (show pref.length ≤ i by omega)]
  exact heq ▸ hite

lemma hasPolyEval_satisfies (n k : ℕ) (q : List (Term n)) (i : ℕ) :
    HasPolyEval n k (fun e _ => Satisfies q (e i)) := by
  let f : EvalCtx → Bool := fun ctx =>
    checkSat q (maskElems ctx.1.1 (ctx.1.2.1[i]?.getD ctx.1.2.2)) []
  refine ⟨f, ?_, ?_⟩
  · have hE : IsPolyTime (fun ctx : EvalCtx => maskElems ctx.1.1 (ctx.1.2.1[i]?.getD ctx.1.2.2)) :=
      combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) (isPolyTime_envGet i)
        isPolyTime_maskElems
    exact isPolyTime_comp (isPolyTime_pair hE (isPolyTime_const [])) (isPolyTime_checkSat q)
  · intro Dlist D env e Wlist W hDB hEnv _
    have hm := mem_maskElems hDB (hEnv i)
    exact (checkSat_iff q _ (e i) hm.1 hm.2 [] (fun _ _ _ h => by cases h)).trans (by
      simp [Satisfies, ValidBind])

lemma hasPolyEval_keyEqual (n k : ℕ) (key : Fin n → Finset ℕ) (i j : ℕ) :
    HasPolyEval n k (fun e _ => ∀ u ∈ e i, ∀ v ∈ e j, KeyEqual key u v) := by
  let f : EvalCtx → Bool := fun ctx =>
    let Ei := maskElems ctx.1.1 (ctx.1.2.1[i]?.getD ctx.1.2.2)
    let Ej := maskElems ctx.1.1 (ctx.1.2.1[j]?.getD ctx.1.2.2)
    listAll (Ei.map (fun u => listAll (Ej.map (fun v => keyEqRaw key u v))))
  refine ⟨f, ?_, ?_⟩
  · have hEi : IsPolyTime (fun ctx : EvalCtx => maskElems ctx.1.1 (ctx.1.2.1[i]?.getD ctx.1.2.2)) :=
      combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) (isPolyTime_envGet i)
        isPolyTime_maskElems
    have hEj : IsPolyTime (fun ctx : EvalCtx => maskElems ctx.1.1 (ctx.1.2.1[j]?.getD ctx.1.2.2)) :=
      combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) (isPolyTime_envGet j)
        isPolyTime_maskElems
    have hInner : IsPolyTime (fun p : EvalCtx × RawTerm =>
        listAll ((maskElems p.1.1.1 (p.1.1.2.1[j]?.getD p.1.1.2.2)).map
          (fun v => keyEqRaw key p.2 v))) :=
      isPolyTime_allCtx (isPolyTime_comp isPolyTime_fst hEj)
        (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
          (isPolyTime_keyEqRaw key))
    exact isPolyTime_allCtx hEi hInner
  · intro Dlist D env e Wlist W hDB hEnv _
    have hmi := mem_maskElems hDB (hEnv i)
    have hmj := mem_maskElems hDB (hEnv j)
    dsimp only [f]
    simp only [listAll_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro hall u hu v hv
      exact (keyEqRaw_iff key u v).mp (hall _ ((hmi.2 u).mpr hu) _ ((hmj.2 v).mpr hv))
    · intro hall ru hru rv hrv
      let u : Term n := (⟨ru.1, hmi.1 ru hru⟩, ru.2)
      let v : Term n := (⟨rv.1, hmj.1 rv hrv⟩, rv.2)
      have hu : u ∈ e i := (hmi.2 u).mp hru
      have hv : v ∈ e j := (hmj.2 v).mp hrv
      exact (keyEqRaw_iff key u v).mpr (hall u hu v hv)

lemma hasPolyEval_eq (n k : ℕ) (i j : ℕ) :
    HasPolyEval n k (fun e _ => e i = e j) := by
  refine ⟨fun ctx => decide (ctx.1.2.1[i]?.getD ctx.1.2.2 = ctx.1.2.1[j]?.getD ctx.1.2.2), ?_, ?_⟩
  · exact combineP (isPolyTime_envGet i) (isPolyTime_envGet j) isPolyTime_eqListBool
  · intro Dlist D env e Wlist W hDB hEnv _
    simp only [decide_eq_true_eq]
    exact repMask_eq_iff hDB (hEnv i) (hEnv j)

lemma hasPolyEval_subset_union (n k : ℕ) (i j l : ℕ) :
    HasPolyEval n k (fun e _ => e i ⊆ e j ∪ e l) := by
  let f : EvalCtx → Bool := fun ctx =>
    let mi := ctx.1.2.1[i]?.getD ctx.1.2.2
    let mj := ctx.1.2.1[j]?.getD ctx.1.2.2
    let ml := ctx.1.2.1[l]?.getD ctx.1.2.2
    listAll ((List.range ctx.1.1.length).map (fun idx =>
      !mi[idx]?.getD false || mj[idx]?.getD false || ml[idx]?.getD false))
  refine ⟨f, ?_, ?_⟩
  · have hIdx : IsPolyTime (fun ctx : EvalCtx => List.range ctx.1.1.length) :=
      isPolyTime_comp (f := fun ctx : EvalCtx => ctx.1.1)
        (g := fun xs : List RawTerm => List.range xs.length)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_listIndices
    have hgi : IsPolyTime (fun q : EvalCtx × ℕ => (q.1.1.2.1[i]?.getD q.1.1.2.2)[q.2]?.getD false) :=
      combineP (isPolyTime_comp isPolyTime_fst (isPolyTime_envGet i)) isPolyTime_snd
        (isPolyTime_listGetD false)
    have hgj : IsPolyTime (fun q : EvalCtx × ℕ => (q.1.1.2.1[j]?.getD q.1.1.2.2)[q.2]?.getD false) :=
      combineP (isPolyTime_comp isPolyTime_fst (isPolyTime_envGet j)) isPolyTime_snd
        (isPolyTime_listGetD false)
    have hgl : IsPolyTime (fun q : EvalCtx × ℕ => (q.1.1.2.1[l]?.getD q.1.1.2.2)[q.2]?.getD false) :=
      combineP (isPolyTime_comp isPolyTime_fst (isPolyTime_envGet l)) isPolyTime_snd
        (isPolyTime_listGetD false)
    exact isPolyTime_allCtx hIdx
      (combineP (combineP (isPolyTime_comp hgi isPolyTime_not) hgj isPolyTime_or) hgl isPolyTime_or)
  · intro Dlist D env e Wlist W hDB hEnv _
    dsimp only [f]
    rw [listAll_eq_true]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    have hiff := repMask_subset_union_iff hDB (hEnv i) (hEnv j) (hEnv l)
    rw [← hiff]
    constructor
    · intro hall idx hidx hm1
      have h := hall idx hidx
      rw [hm1] at h
      simpa using h
    · intro hall idx hidx
      cases hm1 : (env.1[i]?.getD env.2)[idx]?.getD false
      · simp
      · rcases hall idx hidx hm1 with h2 | h3
        · simp [h2]
        · simp [h3]

lemma hasPolyEval_W (n k : ℕ) (i : ℕ) :
    HasPolyEval n k (fun e W => W (e i)) := by
  refine ⟨fun ctx => listMemMask (ctx.1.2.1[i]?.getD ctx.1.2.2) ctx.2, ?_, ?_⟩
  · exact combineP (isPolyTime_envGet i) isPolyTime_snd isPolyTime_listMemMask
  · intro Dlist D env e Wlist W _ hEnv hW
    rw [listMemMask_eq_true]
    exact hW.2 _ _ (hEnv i)

lemma hasPolyEval_and (n k : ℕ) {P Q} (hP : HasPolyEval n k P) (hQ : HasPolyEval n k Q) :
    HasPolyEval n k (fun e W => P e W ∧ Q e W) := by
  obtain ⟨fP, hPT, hPs⟩ := hP
  obtain ⟨fQ, hQT, hQs⟩ := hQ
  refine ⟨fun ctx => fP ctx && fQ ctx, combineP hPT hQT isPolyTime_and, ?_⟩
  intro Dlist D env e Wlist W hDB hEnv hW
  simp [hPs Dlist D env e Wlist W hDB hEnv hW, hQs Dlist D env e Wlist W hDB hEnv hW]

lemma hasPolyEval_imp (n k : ℕ) {P Q} (hP : HasPolyEval n k P) (hQ : HasPolyEval n k Q) :
    HasPolyEval n k (fun e W => P e W → Q e W) := by
  obtain ⟨fP, hPT, hPs⟩ := hP
  obtain ⟨fQ, hQT, hQs⟩ := hQ
  refine ⟨fun ctx => !fP ctx || fQ ctx,
    combineP (isPolyTime_comp hPT isPolyTime_not) hQT isPolyTime_or, ?_⟩
  intro Dlist D env e Wlist W hDB hEnv hW
  have hp := hPs Dlist D env e Wlist W hDB hEnv hW
  have hq := hQs Dlist D env e Wlist W hDB hEnv hW
  cases hfP : fP ((Dlist, env), Wlist) <;> cases hfQ : fQ ((Dlist, env), Wlist) <;> simp_all

lemma hasPolyEval_or (n k : ℕ) {P Q} (hP : HasPolyEval n k P) (hQ : HasPolyEval n k Q) :
    HasPolyEval n k (fun e W => P e W ∨ Q e W) := by
  obtain ⟨fP, hPT, hPs⟩ := hP
  obtain ⟨fQ, hQT, hQs⟩ := hQ
  refine ⟨fun ctx => fP ctx || fQ ctx, combineP hPT hQT isPolyTime_or, ?_⟩
  intro Dlist D env e Wlist W hDB hEnv hW
  simp [hPs Dlist D env e Wlist W hDB hEnv hW, hQs Dlist D env e Wlist W hDB hEnv hW]

lemma hasPolyEval_not (n k : ℕ) {P} (hP : HasPolyEval n k P) :
    HasPolyEval n k (fun e W => ¬P e W) := by
  obtain ⟨fP, hPT, hPs⟩ := hP
  refine ⟨fun ctx => !fP ctx, isPolyTime_comp hPT isPolyTime_not, ?_⟩
  intro Dlist D env e Wlist W hDB hEnv hW
  have hp := hPs Dlist D env e Wlist W hDB hEnv hW
  cases hfP : fP ((Dlist, env), Wlist) <;> simp_all

lemma repMask_singleton {n : ℕ} {Dlist : List RawTerm} {D : Finset (Term n)}
    (hDB : ValidDB n Dlist D) {base : Mask} (hblen : base.length = Dlist.length)
    {idx : ℕ} (hidx : idx < Dlist.length) {x : Term n} (hx : Dlist[idx] = termToRaw x) :
    RepMask n Dlist (singletonMask base idx) {x} := by
  refine ⟨by rw [singletonMask_length, hblen], ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_singleton] at ht
    subst ht
    rw [← hx]; exact List.getElem_mem hidx
  · intro j hj t hjt
    rw [singletonMask_getD base idx j (by omega)]
    simp only [decide_eq_true_eq, Finset.mem_singleton]
    constructor
    · rintro rfl; exact termToRaw_inj (hjt.symm.trans hx)
    · rintro rfl; exact (List.Nodup.getElem_inj_iff hDB.1).mp (hjt.trans hx.symm)

lemma hasPolyEval_forall (n k : ℕ) (i : ℕ) {P} (hP : HasPolyEval n k P) :
    HasPolyEval n k (fun e W => ∀ x ∈ e i, P (fun j => if j = 0 then {x} else e (j - 1)) W) := by
  obtain ⟨fP, hPT, hPs⟩ := hP
  let f : EvalCtx → Bool := fun ctx =>
    let mi := ctx.1.2.1[i]?.getD ctx.1.2.2
    listAll ((List.range ctx.1.1.length).map (fun idx =>
      !mi[idx]?.getD false || fP ((ctx.1.1, (singletonMask mi idx :: ctx.1.2.1, ctx.1.2.2)), ctx.2)))
  refine ⟨f, ?_, ?_⟩
  · have hIdx : IsPolyTime (fun ctx : EvalCtx => List.range ctx.1.1.length) :=
      isPolyTime_comp (f := fun ctx : EvalCtx => ctx.1.1)
        (g := fun xs : List RawTerm => List.range xs.length)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_listIndices
    have hmi : IsPolyTime (fun q : EvalCtx × ℕ => q.1.1.2.1[i]?.getD q.1.1.2.2) :=
      isPolyTime_comp isPolyTime_fst (isPolyTime_envGet i)
    have hbit : IsPolyTime (fun q : EvalCtx × ℕ => (q.1.1.2.1[i]?.getD q.1.1.2.2)[q.2]?.getD false) :=
      combineP hmi isPolyTime_snd (isPolyTime_listGetD false)
    have hsing : IsPolyTime (fun q : EvalCtx × ℕ =>
        singletonMask (q.1.1.2.1[i]?.getD q.1.1.2.2) q.2) :=
      combineP hmi isPolyTime_snd isPolyTime_singletonMask
    have hD : IsPolyTime (fun q : EvalCtx × ℕ => q.1.1.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
    have hPref : IsPolyTime (fun q : EvalCtx × ℕ => q.1.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        isPolyTime_fst
    have hDef : IsPolyTime (fun q : EvalCtx × ℕ => q.1.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        isPolyTime_snd
    have hW : IsPolyTime (fun q : EvalCtx × ℕ => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hpush : IsPolyTime (fun q : EvalCtx × ℕ =>
        ((q.1.1.1, (singletonMask (q.1.1.2.1[i]?.getD q.1.1.2.2) q.2 :: q.1.1.2.1, q.1.1.2.2)), q.1.2)) :=
      isPolyTime_pair (isPolyTime_pair hD (isPolyTime_pair (combineP hsing hPref isPolyTime_cons) hDef)) hW
    exact isPolyTime_allCtx hIdx
      (combineP (isPolyTime_comp hbit isPolyTime_not) (isPolyTime_comp hpush hPT) isPolyTime_or)
  · intro Dlist D env e Wlist W hDB hEnv hW
    dsimp only [f]
    rw [listAll_eq_true]
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro hall x hx
      obtain ⟨idx, hidx, hxRaw⟩ := List.getElem_of_mem ((hEnv i).2.1 x hx)
      have hb := ((hEnv i).2.2 idx hidx x hxRaw).mpr hx
      have h := hall idx hidx
      rw [hb] at h
      simp only [Bool.not_true, Bool.false_or] at h
      have hsing := repMask_singleton hDB (hEnv i).1 hidx hxRaw
      exact (hPs Dlist D _ _ Wlist W hDB (repEnv_push hsing hEnv) hW).mp h
    · intro hall idx hidx
      cases hb : (env.1[i]?.getD env.2)[idx]?.getD false
      · simp
      · simp only [Bool.not_true, Bool.false_or]
        have hlt := hDB.2.1 Dlist[idx] (List.getElem_mem hidx)
        let x : Term n := (⟨Dlist[idx].1, hlt⟩, Dlist[idx].2)
        have hxRaw : Dlist[idx] = termToRaw x := rfl
        have hx : x ∈ e i := ((hEnv i).2.2 idx hidx x hxRaw).mp hb
        have hsing := repMask_singleton hDB (hEnv i).1 hidx hxRaw
        exact (hPs Dlist D _ _ Wlist W hDB (repEnv_push hsing hEnv) hW).mpr (hall x hx)

lemma hasPolyEval_exists (n k : ℕ) (i : ℕ) {P} (hP : HasPolyEval n k P) :
    HasPolyEval n k (fun e W => ∃ x ∈ e i, P (fun j => if j = 0 then {x} else e (j - 1)) W) := by
  obtain ⟨fP, hPT, hPs⟩ := hP
  let f : EvalCtx → Bool := fun ctx =>
    let mi := ctx.1.2.1[i]?.getD ctx.1.2.2
    listAny ((List.range ctx.1.1.length).map (fun idx =>
      mi[idx]?.getD false && fP ((ctx.1.1, (singletonMask mi idx :: ctx.1.2.1, ctx.1.2.2)), ctx.2)))
  refine ⟨f, ?_, ?_⟩
  · have hIdx : IsPolyTime (fun ctx : EvalCtx => List.range ctx.1.1.length) :=
      isPolyTime_comp (f := fun ctx : EvalCtx => ctx.1.1)
        (g := fun xs : List RawTerm => List.range xs.length)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_listIndices
    have hmi : IsPolyTime (fun q : EvalCtx × ℕ => q.1.1.2.1[i]?.getD q.1.1.2.2) :=
      isPolyTime_comp isPolyTime_fst (isPolyTime_envGet i)
    have hbit : IsPolyTime (fun q : EvalCtx × ℕ => (q.1.1.2.1[i]?.getD q.1.1.2.2)[q.2]?.getD false) :=
      combineP hmi isPolyTime_snd (isPolyTime_listGetD false)
    have hsing : IsPolyTime (fun q : EvalCtx × ℕ =>
        singletonMask (q.1.1.2.1[i]?.getD q.1.1.2.2) q.2) :=
      combineP hmi isPolyTime_snd isPolyTime_singletonMask
    have hD : IsPolyTime (fun q : EvalCtx × ℕ => q.1.1.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
    have hPref : IsPolyTime (fun q : EvalCtx × ℕ => q.1.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        isPolyTime_fst
    have hDef : IsPolyTime (fun q : EvalCtx × ℕ => q.1.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        isPolyTime_snd
    have hW : IsPolyTime (fun q : EvalCtx × ℕ => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hpush : IsPolyTime (fun q : EvalCtx × ℕ =>
        ((q.1.1.1, (singletonMask (q.1.1.2.1[i]?.getD q.1.1.2.2) q.2 :: q.1.1.2.1, q.1.1.2.2)), q.1.2)) :=
      isPolyTime_pair (isPolyTime_pair hD (isPolyTime_pair (combineP hsing hPref isPolyTime_cons) hDef)) hW
    exact isPolyTime_anyCtx hIdx (combineP hbit (isPolyTime_comp hpush hPT) isPolyTime_and)
  · intro Dlist D env e Wlist W hDB hEnv hW
    dsimp only [f]
    rw [listAny_eq_true]
    simp only [List.mem_map, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨idx, hidx, hb, hf⟩
      have hlt := hDB.2.1 Dlist[idx] (List.getElem_mem hidx)
      let x : Term n := (⟨Dlist[idx].1, hlt⟩, Dlist[idx].2)
      have hxRaw : Dlist[idx] = termToRaw x := rfl
      have hx : x ∈ e i := ((hEnv i).2.2 idx hidx x hxRaw).mp hb
      have hsing := repMask_singleton hDB (hEnv i).1 hidx hxRaw
      exact ⟨x, hx, (hPs Dlist D _ _ Wlist W hDB (repEnv_push hsing hEnv) hW).mp hf⟩
    · rintro ⟨x, hx, hPx⟩
      obtain ⟨idx, hidx, hxRaw⟩ := List.getElem_of_mem ((hEnv i).2.1 x hx)
      have hb := ((hEnv i).2.2 idx hidx x hxRaw).mpr hx
      have hsing := repMask_singleton hDB (hEnv i).1 hidx hxRaw
      exact ⟨idx, hidx, hb, (hPs Dlist D _ _ Wlist W hDB (repEnv_push hsing hEnv) hW).mpr hPx⟩

lemma hasPolyEval_exists_sub (n k : ℕ) (i : ℕ) {P} (hP : HasPolyEval n k P) :
    HasPolyEval n k (fun e W =>
      ∃ s ⊆ e i, s.card ≤ k ∧ P (fun j => if j = 0 then s else e (j - 1)) W) := by
  obtain ⟨fP, hPT, hPs⟩ := hP
  let f : EvalCtx → Bool := fun ctx =>
    let mi := ctx.1.2.1[i]?.getD ctx.1.2.2
    listAny ((subMasks mi k).map (fun sm =>
      fP ((ctx.1.1, (sm :: ctx.1.2.1, ctx.1.2.2)), ctx.2)))
  refine ⟨f, ?_, ?_⟩
  · have hSub : IsPolyTime (fun ctx : EvalCtx => subMasks (ctx.1.2.1[i]?.getD ctx.1.2.2) k) :=
      isPolyTime_comp (isPolyTime_envGet i) (isPolyTime_subMasks k)
    have hD : IsPolyTime (fun q : EvalCtx × Mask => q.1.1.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
    have hPref : IsPolyTime (fun q : EvalCtx × Mask => q.1.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        isPolyTime_fst
    have hDef : IsPolyTime (fun q : EvalCtx × Mask => q.1.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        isPolyTime_snd
    have hW : IsPolyTime (fun q : EvalCtx × Mask => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hPush : IsPolyTime (fun q : EvalCtx × Mask =>
        ((q.1.1.1, (q.2 :: q.1.1.2.1, q.1.1.2.2)), q.1.2)) :=
      isPolyTime_pair (isPolyTime_pair hD (isPolyTime_pair (combineP isPolyTime_snd hPref isPolyTime_cons) hDef)) hW
    exact isPolyTime_anyCtx hSub (isPolyTime_comp hPush hPT)
  · intro Dlist D env e Wlist W hDB hEnv hW
    dsimp only [f]
    rw [listAny_eq_true]
    simp only [List.mem_map]
    constructor
    · rintro ⟨sm, hsm, hf⟩
      obtain ⟨s, hsE, hsc, hrm⟩ := subMasks_sound hDB (hEnv i) k sm hsm
      exact ⟨s, hsE, hsc, (hPs Dlist D _ _ Wlist W hDB (repEnv_push hrm hEnv) hW).mp hf⟩
    · rintro ⟨s, hsE, hsc, hPsat⟩
      obtain ⟨sm, hsm, hrm⟩ := subMasks_complete hDB (hEnv i) k s hsE hsc
      exact ⟨sm, hsm, (hPs Dlist D _ _ Wlist W hDB (repEnv_push hrm hEnv) hW).mpr hPsat⟩

/-! ## Part 5: Iterated Fixed-Point Evaluator, Both `InP` Languages, and `OMA.solution` -/

abbrev LoopCtx := (List RawTerm × (Mask × Mask)) × List Mask

def stepWList (fA : EvalCtx → Bool) (ctx : LoopCtx) (Wlist : List Mask) : List Mask :=
  ctx.2.filter (fun m =>
    listMemMask m Wlist || fA ((ctx.1.1, ([ctx.1.2.1, ctx.1.2.2], m)), Wlist))

lemma isPolyTime_stepWList {fA : EvalCtx → Bool} (hfA : IsPolyTime fA) :
    IsPolyTime (fun q : LoopCtx × List Mask => stepWList fA q.1 q.2) := by
  have hMem : IsPolyTime (fun r : (LoopCtx × List Mask) × Mask => listMemMask r.2 r.1.2) :=
    combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_listMemMask
  have hEvalArg : IsPolyTime (fun r : (LoopCtx × List Mask) × Mask =>
      ((r.1.1.1.1, ([r.1.1.1.2.1, r.1.1.1.2.2], r.2)), r.1.2)) := by
    have hCtx : IsPolyTime (fun r : (LoopCtx × List Mask) × Mask => r.1.1) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hD : IsPolyTime (fun r : (LoopCtx × List Mask) × Mask => r.1.1.1.1) :=
      isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst
    have hMD : IsPolyTime (fun r : (LoopCtx × List Mask) × Mask => r.1.1.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_snd)
        isPolyTime_fst
    have hMC : IsPolyTime (fun r : (LoopCtx × List Mask) × Mask => r.1.1.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_snd)
        isPolyTime_snd
    have hPref : IsPolyTime (fun r : (LoopCtx × List Mask) × Mask =>
        [r.1.1.1.2.1, r.1.1.1.2.2]) :=
      combineP hMD (isPolyTime_comp hMC isPolyTime_singleton) isPolyTime_cons
    exact isPolyTime_pair
      (isPolyTime_pair hD (isPolyTime_pair hPref isPolyTime_snd))
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  exact isPolyTime_filterCtx (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
    (combineP hMem (isPolyTime_comp hEvalArg hfA) isPolyTime_or)

def evalTest (fA : EvalCtx → Bool) (k : ℕ) (lRaw cRaw : List RawTerm) : Bool :=
  let Dlist := dedupRaw lRaw
  let maskD := Dlist.map (fun _ => true)
  let maskC := Dlist.map (fun r => listAny (cRaw.map (fun x => decide (x = r))))
  let maskEmpty := Dlist.map (fun _ => false)
  let allSmall := subMasks maskD k
  let iters := powList (false :: maskD) k
  let ctx : LoopCtx := ((Dlist, (maskD, maskC)), allSmall)
  let Wfinal := iters.foldl (fun Wlist _ => stepWList fA ctx Wlist) []
  listMemMask maskEmpty Wfinal

lemma isPolyTime_evalTest {fA : EvalCtx → Bool} (hfA : IsPolyTime fA) (k : ℕ) :
    IsPolyTime (fun p : List RawTerm × List RawTerm => evalTest fA k p.1 p.2) := by
  have hDlist : IsPolyTime (fun p : List RawTerm × List RawTerm => dedupRaw p.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_dedupRaw
  have hMaskD : IsPolyTime (fun p : List RawTerm × List RawTerm => (dedupRaw p.1).map (fun _ => true)) :=
    isPolyTime_comp hDlist (isPolyTime_map (isPolyTime_const true))
  have hMaskC : IsPolyTime (fun p : List RawTerm × List RawTerm =>
      (dedupRaw p.1).map (fun r => listAny (p.2.map (fun x => decide (x = r))))) :=
    isPolyTime_mapCtx hDlist
      (isPolyTime_anyCtx (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_eqRawTerm))
  have hMaskEmpty : IsPolyTime (fun p : List RawTerm × List RawTerm =>
      (dedupRaw p.1).map (fun _ => false)) :=
    isPolyTime_comp hDlist (isPolyTime_map (isPolyTime_const false))
  have hAllSmall : IsPolyTime (fun p : List RawTerm × List RawTerm =>
      subMasks ((dedupRaw p.1).map (fun _ => true)) k) :=
    isPolyTime_comp hMaskD (isPolyTime_subMasks k)
  have hIters : IsPolyTime (fun p : List RawTerm × List RawTerm =>
      powList (false :: (dedupRaw p.1).map (fun _ => true)) k) :=
    isPolyTime_comp (combineP (isPolyTime_const false) hMaskD isPolyTime_cons)
      (isPolyTime_powList k)
  have hCtx : IsPolyTime (fun p : List RawTerm × List RawTerm =>
      (((dedupRaw p.1, ((dedupRaw p.1).map (fun _ => true),
        (dedupRaw p.1).map (fun r => listAny (p.2.map (fun x => decide (x = r)))))),
        subMasks ((dedupRaw p.1).map (fun _ => true)) k) : LoopCtx)) :=
    isPolyTime_pair (isPolyTime_pair hDlist (isPolyTime_pair hMaskD hMaskC)) hAllSmall
  have hStep : IsPolyTime (fun q : (LoopCtx × List Mask) × Bool => stepWList fA q.1.1 q.1.2) :=
    isPolyTime_comp isPolyTime_fst (isPolyTime_stepWList hfA)
  have hFold := isPolyTime_foldlCtx (init := fun _ : LoopCtx => ([] : List Mask))
    (isPolyTime_const ([] : List Mask)) hStep Polynomial.X (by
      intro a done rem
      change (bitEncode (done.foldl (fun Wlist _ => stepWList fA a Wlist) [])).length ≤ _
      have hsub : (bitEncode (done.foldl (fun Wlist _ => stepWList fA a Wlist) [])).length ≤
          (bitEncode a.2).length := by
        cases hdone : done.reverse with
        | nil =>
          have : done = [] := List.reverse_eq_nil_iff.mp hdone
          subst this; simp [bitEncode_list_nil]
        | cons last pref =>
          have hdeq : done = pref.reverse ++ [last] := by
            rw [← List.reverse_reverse done, hdone, List.reverse_cons]
          rw [hdeq, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact bitEncode_filter_length_le _ a.2
      have ha : (bitEncode a.2).length ≤ (bitEncode (a, done ++ rem)).length := by
        rw [bitEncode_pair_len, bitEncode_pair_len]; omega
      simpa only [Polynomial.eval_X] using hsub.trans ha)
  have hWfinal := combineP hCtx hIters hFold
  exact combineP hMaskEmpty hWfinal isPolyTime_listMemMask

lemma evalTest_iff {n k : ℕ}
    {A : (ℕ → Finset (Term n)) → (Finset (Term n) → Prop) → Prop}
    {fA : EvalCtx → Bool}
    (hfAs : ∀ (Dlist : List RawTerm) (D : Finset (Term n)) (env : Env) (e : ℕ → Finset (Term n))
      (Wlist : List Mask) (W : Finset (Term n) → Prop),
      ValidDB n Dlist D → RepEnv n Dlist env e → RepW n Dlist Wlist W →
      (fA ((Dlist, env), Wlist) = true ↔ A e W))
    (l : List (Term n)) (C : Finset (Term n)) (cRaw : List RawTerm)
    (hCsub : C ⊆ l.toFinset)
    (hcRaw : ∀ t : Term n, termToRaw t ∈ cRaw ↔ t ∈ C) :
    evalTest fA k (l.map termToRaw) cRaw = true ↔
      (fun (W : Finset (Term n) → Prop) S =>
        W S ∨ S ⊆ l.toFinset ∧ S.card ≤ k ∧
          A (fun i => if i = 0 then l.toFinset else
              (fun j => if j = 0 then C else S) (i - 1)) W)^[(l.toFinset.card + 1) ^ k]
        (fun _ => False) ∅ := by
  let D := l.toFinset
  let Dlist := dedupRaw (l.map termToRaw)
  let maskD := Dlist.map (fun _ => true)
  let maskC := Dlist.map (fun r => listAny (cRaw.map (fun x => decide (x = r))))
  let maskEmpty := Dlist.map (fun _ => false)
  let allSmall := subMasks maskD k
  let ctx : LoopCtx := ((Dlist, (maskD, maskC)), allSmall)
  let step : (Finset (Term n) → Prop) → (Finset (Term n) → Prop) := fun W S =>
    W S ∨ S ⊆ D ∧ S.card ≤ k ∧
      A (fun i => if i = 0 then D else (fun j => if j = 0 then C else S) (i - 1)) W
  have hDB : ValidDB n Dlist D := by
    refine ⟨nodup_dedupRaw _, ?_, ?_⟩
    · intro r hr
      rw [mem_dedupRaw] at hr
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
      exact t.1.isLt
    · intro t
      rw [mem_dedupRaw]
      simp only [List.mem_map, List.mem_toFinset, D]
      exact ⟨fun ⟨s, hs, hst⟩ => (termToRaw_inj hst) ▸ hs, fun ht => ⟨t, ht, rfl⟩⟩
  have hMaskD : RepMask n Dlist maskD D := by
    refine ⟨by simp [maskD], fun t ht => (hDB.2.2 t).mpr ht, ?_⟩
    intro i hi t hget
    simp only [maskD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some, true_iff]
    exact (hDB.2.2 t).mp (hget ▸ List.getElem_mem hi)
  have hMaskC : RepMask n Dlist maskC C := by
    refine ⟨by simp [maskC], fun t ht => (hDB.2.2 t).mpr (hCsub ht), ?_⟩
    intro i hi t hget
    simp only [maskC, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some, listAny_eq_true, List.mem_map, decide_eq_true_eq, hget]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hcRaw t).mp hx
    · intro ht; exact ⟨termToRaw t, (hcRaw t).mpr ht, rfl⟩
  have hMaskEmpty : RepMask n Dlist maskEmpty ∅ := by
    refine ⟨by simp [maskEmpty], by simp, ?_⟩
    intro i hi t _
    simp [maskEmpty, hi]
  have hStepRep : ∀ (Wlist : List Mask) (W : Finset (Term n) → Prop),
      RepW n Dlist Wlist W → (∀ S, W S → S ⊆ D ∧ S.card ≤ k) →
      RepW n Dlist (stepWList fA ctx Wlist) (step W) ∧
        (∀ S, step W S → S ⊆ D ∧ S.card ≤ k) := by
    intro Wlist W hW hSmall
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro m hm
      simp only [stepWList, List.mem_filter] at hm
      obtain ⟨_, _, _, hrm⟩ := subMasks_sound hDB hMaskD k m hm.1
      exact hrm.1
    · intro m S hrmS
      simp only [stepWList, List.mem_filter, Bool.or_eq_true, listMemMask_eq_true]
      have hEnvS : RepEnv n Dlist ([maskD, maskC], m)
          (fun i => if i = 0 then D else (fun j => if j = 0 then C else S) (i - 1)) :=
        repEnv_push hMaskD (repEnv_push hMaskC (env := ([], m)) (fun _ => hrmS))
      have hfAiff := hfAs Dlist D _ _ Wlist W hDB hEnvS hW
      have hInAll : m ∈ allSmall ↔ S ⊆ D ∧ S.card ≤ k := by
        constructor
        · intro hmA
          obtain ⟨S', hS'D, hS'c, hrm'⟩ := subMasks_sound hDB hMaskD k m hmA
          have hEq : S' = S := (repMask_eq_iff hDB hrm' hrmS).mp rfl
          subst hEq
          exact ⟨hS'D, hS'c⟩
        · rintro ⟨hSD, hSc⟩
          obtain ⟨m', hm'A, hrm'⟩ := subMasks_complete hDB hMaskD k S hSD hSc
          have hEq : m' = m := (repMask_eq_iff hDB hrm' hrmS).mpr rfl
          exact hEq ▸ hm'A
      rw [hInAll, hW.2 m S hrmS, hfAiff]
      constructor
      · rintro ⟨⟨hSD, hSc⟩, hWS | hAS⟩
        · exact Or.inl hWS
        · exact Or.inr ⟨hSD, hSc, hAS⟩
      · rintro (hWS | ⟨hSD, hSc, hAS⟩)
        · exact ⟨hSmall S hWS, Or.inl hWS⟩
        · exact ⟨⟨hSD, hSc⟩, Or.inr hAS⟩
    · intro S hS
      rcases hS with hWS | ⟨hSD, hSc, _⟩
      · exact hSmall S hWS
      · exact ⟨hSD, hSc⟩
  have hIter : ∀ (ts : List Bool) (Wlist : List Mask) (W : Finset (Term n) → Prop),
      RepW n Dlist Wlist W → (∀ S, W S → S ⊆ D ∧ S.card ≤ k) →
      RepW n Dlist (ts.foldl (fun acc _ => stepWList fA ctx acc) Wlist) (step^[ts.length] W) := by
    intro ts
    induction ts with
    | nil => intro Wlist W hW _; simpa using hW
    | cons _ rest ih =>
      intro Wlist W hW hSmall
      simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      have h1 := hStepRep Wlist W hW hSmall
      exact ih _ _ h1.1 h1.2
  have hLen : (powList (false :: maskD) k).length = (D.card + 1) ^ k := by
    rw [powList_length, List.length_cons, show maskD.length = Dlist.length by simp [maskD],
      hDB.length_eq_card]
  have hInitW : RepW n Dlist [] (fun _ => False) := ⟨by simp, fun _ _ _ => by simp⟩
  have hFinalW := hIter (powList (false :: maskD) k) [] (fun _ => False) hInitW (fun _ h => h.elim)
  rw [hLen] at hFinalW
  change listMemMask maskEmpty ((powList (false :: maskD) k).foldl (fun acc _ => stepWList fA ctx acc) []) = true ↔ _
  rw [listMemMask_eq_true]
  exact hFinalW.2 maskEmpty ∅ hMaskEmpty

def filterByMask (fs : List RawTerm) (bs : List Bool) : List RawTerm :=
  (List.range fs.length).flatMap (fun i =>
    if bs[i]?.getD false then [fs[i]?.getD (0, [])] else [])

lemma isPolyTime_filterByMask :
    IsPolyTime (fun p : List RawTerm × List Bool => filterByMask p.1 p.2) :=
  isPolyTime_flatMapCtx
    (isPolyTime_comp (g := fun xs : List RawTerm => List.range xs.length) isPolyTime_fst
      isPolyTime_listIndices)
    (isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
        (isPolyTime_listGetD false))
      (isPolyTime_comp
        (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
          (isPolyTime_listGetD (0, [])))
        isPolyTime_singleton)
      (isPolyTime_const []))

lemma mem_filterByMask {n : ℕ} (l : List (Term n)) (bs : List Bool) (hclen : bs.length = l.length) :
    ∀ t : Term n, termToRaw t ∈ filterByMask (l.map termToRaw) bs ↔
      t ∈ (((l.zip bs).filter Prod.snd).map Prod.fst).toFinset := by
  intro t
  simp only [filterByMask, List.length_map, List.mem_flatMap, List.mem_range, List.mem_toFinset,
    List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨i, hi, hmem⟩
    split_ifs at hmem with hci
    · simp only [List.mem_singleton, List.getElem?_eq_getElem (show i < (l.map termToRaw).length by simp [hi]),
        Option.getD_some, List.getElem_map] at hmem
      have ht : t = l[i] := termToRaw_inj hmem
      have hci' : bs[i]'(by omega) = true := by
        simpa [List.getElem?_eq_getElem (show i < bs.length by omega)] using hci
      refine ⟨(l[i], bs[i]'(by omega)), ⟨?_, hci'⟩, ht.symm⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hclen, hi], by simp⟩
    · simp at hmem
  · rintro ⟨⟨x, b⟩, ⟨hzip, hb⟩, rfl⟩
    rw [List.mem_iff_getElem] at hzip
    obtain ⟨i, hi, hget⟩ := hzip
    simp only [List.length_zip, hclen, min_self] at hi
    simp only [List.getElem_zip, Prod.mk.injEq] at hget
    rcases hget with ⟨hx, hcb⟩
    refine ⟨i, hi, ?_⟩
    have hci : bs[i]?.getD false = true := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hcb]; exact hb
    simp only [hci, ↓reduceIte, List.mem_singleton,
      List.getElem?_eq_getElem (show i < (l.map termToRaw).length by simp [hi]),
      Option.getD_some, List.getElem_map, hx]

lemma filtered_subset_toFinset {n : ℕ} (l : List (Term n)) (bs : List Bool) :
    (((l.zip bs).filter Prod.snd).map Prod.fst).toFinset ⊆ l.toFinset := by
  intro t ht
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at ht ⊢
  obtain ⟨⟨x, b⟩, ⟨hzip, _⟩, rfl⟩ := ht
  exact (List.of_mem_zip hzip).1

theorem h2_proof : OMA.R_cqa_primary_key_dichotomy_R1.H2 := by
  dsimp only [OMA.R_cqa_primary_key_dichotomy_R1.H2]
  intro n ar k A hA
  have hPolyA : HasPolyEval n k A :=
    hA (HasPolyEval n k)
      (fun q i => hasPolyEval_satisfies n k q i)
      (fun key i j => hasPolyEval_keyEqual n k key i j)
      (fun i j => hasPolyEval_eq n k i j)
      (fun i j l => hasPolyEval_subset_union n k i j l)
      (fun i => hasPolyEval_W n k i)
      (fun _ _ hP hQ => hasPolyEval_and n k hP hQ)
      (fun _ _ hP hQ => hasPolyEval_imp n k hP hQ)
      (fun _ _ hP hQ => hasPolyEval_or n k hP hQ)
      (fun _ hP => hasPolyEval_not n k hP)
      (fun i _ hP => hasPolyEval_forall n k i hP)
      (fun i _ hP => hasPolyEval_exists n k i hP)
      (fun i _ hP => hasPolyEval_exists_sub n k i hP)
  obtain ⟨fA, hfAT, hfAs⟩ := hPolyA
  constructor
  · -- First language: direct database evaluation
    let dec1 : List Bool → Bool := fun w =>
      validRaw n ar w && evalTest fA k (parseFactList w).2.1.1 []
    have hPT1 : IsPolyTime dec1 :=
      combineP (isPolyTime_validRaw n ar)
        (isPolyTime_comp
          (isPolyTime_pair
            (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_parseFactList isPolyTime_snd)
              isPolyTime_fst) isPolyTime_fst)
            (isPolyTime_const []))
          (isPolyTime_evalTest hfAT k))
        isPolyTime_and
    refine ⟨dec1, tm2Bool_of_isPolyTime hPT1, ?_⟩
    intro w
    change (∃ l, ((∀ v ∈ l, v.2.length = ar v.1) ∧ encFactList l = w) ∧ _) ↔ dec1 w = true
    dsimp only [dec1]
    rw [Bool.and_eq_true, validRaw_iff]
    constructor
    · rintro ⟨l, ⟨hval, rfl⟩, htest⟩
      refine ⟨⟨l, hval, rfl⟩, ?_⟩
      rw [parseFactList_of_encFactList]
      exact (evalTest_iff hfAs l ∅ [] (Finset.empty_subset _) (fun _ => by simp)).mpr htest
    · rintro ⟨⟨l, hval, rfl⟩, heval⟩
      rw [parseFactList_of_encFactList] at heval
      exact ⟨l, ⟨hval, rfl⟩,
        (evalTest_iff hfAs l ∅ [] (Finset.empty_subset _) (fun _ => by simp)).mp heval⟩
  · -- Second language: certificate mode on `pairEnc w c`
    let dec2 : List Bool → Bool := fun z =>
      let p := parsePairEnc z
      let w := p.2.1
      let c := p.2.2
      let fs := (parseFactList w).2.1.1
      decide (p.1 = 2) &&
        (!validRaw n ar w ||
          (decide (c.length = fs.length) && evalTest fA k fs (filterByMask fs c)))
    have hPT2 : IsPolyTime dec2 := by
      have hp : IsPolyTime parsePairEnc := isPolyTime_parsePairEnc
      have hp1 : IsPolyTime (fun z => (parsePairEnc z).1) := isPolyTime_comp hp isPolyTime_fst
      have hw : IsPolyTime (fun z => (parsePairEnc z).2.1) :=
        isPolyTime_comp (isPolyTime_comp hp isPolyTime_snd) isPolyTime_fst
      have hc : IsPolyTime (fun z => (parsePairEnc z).2.2) :=
        isPolyTime_comp (isPolyTime_comp hp isPolyTime_snd) isPolyTime_snd
      have hfs : IsPolyTime (fun z => (parseFactList (parsePairEnc z).2.1).2.1.1) :=
        isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hw isPolyTime_parseFactList)
            isPolyTime_snd) isPolyTime_fst)
          isPolyTime_fst
      have hval : IsPolyTime (fun z => validRaw n ar (parsePairEnc z).2.1) :=
        isPolyTime_comp hw (isPolyTime_validRaw n ar)
      have hclen : IsPolyTime (fun z =>
          decide ((parsePairEnc z).2.2.length = (parseFactList (parsePairEnc z).2.1).2.1.1.length)) :=
        combineP (isPolyTime_comp hc isPolyTime_listLength)
          (isPolyTime_comp hfs isPolyTime_listLength) isPolyTime_eqNat
      have hfilt : IsPolyTime (fun z =>
          filterByMask (parseFactList (parsePairEnc z).2.1).2.1.1 (parsePairEnc z).2.2) :=
        combineP hfs hc isPolyTime_filterByMask
      have heval : IsPolyTime (fun z =>
          evalTest fA k (parseFactList (parsePairEnc z).2.1).2.1.1
            (filterByMask (parseFactList (parsePairEnc z).2.1).2.1.1 (parsePairEnc z).2.2)) :=
        combineP hfs hfilt (isPolyTime_evalTest hfAT k)
      exact combineP
        (combineP hp1 (isPolyTime_const 2) isPolyTime_eqNat)
        (combineP (isPolyTime_comp hval isPolyTime_not) (combineP hclen heval isPolyTime_and)
          isPolyTime_or)
        isPolyTime_and
    refine ⟨dec2, tm2Bool_of_isPolyTime hPT2, ?_⟩
    intro z
    change (∃ w c, pairEnc w c = z ∧
      (¬(∃ l, (∀ v ∈ l, v.2.length = ar v.1) ∧ encFactList l = w) ∨
        ∃ l, ((∀ v ∈ l, v.2.length = ar v.1) ∧ encFactList l = w) ∧
          c.length = l.length ∧ _)) ↔ dec2 z = true
    dsimp only [dec2]
    rw [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨w, c, rfl, hbody⟩
      rw [parsePairEnc_pairEnc]
      refine ⟨rfl, ?_⟩
      rcases hbody with hinvalid | ⟨l, ⟨hval, rfl⟩, hclen, htest⟩
      · have hvf : validRaw n ar w = false := by
          cases hv : validRaw n ar w
          · rfl
          · exact absurd ((validRaw_iff n ar w).mp hv) hinvalid
        simp [hvf]
      · rw [Bool.or_eq_true]
        right
        rw [parseFactList_of_encFactList, Bool.and_eq_true, decide_eq_true_eq, List.length_map]
        refine ⟨hclen, ?_⟩
        exact (evalTest_iff hfAs l (((l.zip c).filter Prod.snd).map Prod.fst).toFinset
          (filterByMask (l.map termToRaw) c)
          (filtered_subset_toFinset l c)
          (mem_filterByMask l c hclen)).mpr htest
    · rintro ⟨hmode, hor⟩
      obtain ⟨w, c, rfl⟩ := (parsePairEnc_mode2_iff z).mp hmode
      rw [parsePairEnc_pairEnc] at hor
      refine ⟨w, c, rfl, ?_⟩
      rw [Bool.or_eq_true] at hor
      rcases hor with hnotv | hvalid
      · left
        intro hvalidW
        have hvt := (validRaw_iff n ar w).mpr hvalidW
        rw [hvt] at hnotv
        cases hnotv
      · by_cases hvalidW : ∃ l, (∀ v ∈ l, v.2.length = ar v.1) ∧ encFactList l = w
        · right
          obtain ⟨l, hval, rfl⟩ := hvalidW
          rw [parseFactList_of_encFactList, Bool.and_eq_true, decide_eq_true_eq,
            List.length_map] at hvalid
          refine ⟨l, ⟨hval, rfl⟩, hvalid.1, ?_⟩
          exact (evalTest_iff hfAs l (((l.zip c).filter Prod.snd).map Prod.fst).toFinset
            (filterByMask (l.map termToRaw) c)
            (filtered_subset_toFinset l c)
            (mem_filterByMask l c hvalid.1)).mp hvalid.2
        · left; exact hvalidW

end OMA.CqaPKH2.Impl

theorem OMA.solution : OMA.R_cqa_primary_key_dichotomy_R1.H2 :=
  OMA.CqaPKH2.Impl.h2_proof

