-- Credit: @CainMinami
import OMAReductions.R_g_learn_two_halfspaces_distribution_free_R1_H1_R1
import Mathlib

/-!
# Polynomial-Time Multiplicative-Weights Boosting Wrapper for `R1.H1.R1.H2`

Proves `OMA.R_g_learn_two_halfspaces_distribution_free_R1_H1_R1.H2`:
Given polynomial-time routines `U` and `V` (`FP`), constructs polynomial-time
`F` and `G` (`FP`) implementing `s^4` rounds of exact-integer multiplicative-weights
boosting over singletons, 3-conjunctions, and `(U, V)` trials, packing the threshold
`M` and fixed-width hypothesis records into `a : Cube r`.

Attribution: Parts 1-2 adapt the MIT-licensed finite-alphabet `PolyTimeLib`
(Formal Conjectures / Robert Thomas Collins / @istamenkovic) and the `FP <-> IsPolyTime`
multitape TM simulation bridge / self-delimiting framing helpers from `R1.H3` (@fullstackzach).
-/

/-! ## Part 1: Finite-Alphabet Polynomial-Time TM2 Library -/
-- PolyTime TM2 library: Formal Conjectures, Robert Thomas Collins (MIT), and @istamenkovic
-- Adapted here to carry `∀ k, Finite (m.tm.Γ k)` through every combinator.

namespace OMA.TwoHalfH1R1H2.PT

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

end OMA.TwoHalfH1R1H2.PT

/-! ## Part 3: Bridge from `IsPolyTime` to `PolyTimeBool` + Extra Combinators -/

namespace OMA.TwoHalfH1R1H2.PolyBridge

open Computability Turing StateTransition OMA.TwoHalfH1R1H2.PT
open OMA.TwoHalfH1R1H2.PT.BitstringEncoding
open OMA.TwoHalfH1R1H2.PT.ComplexityTheory
open OMA.TwoHalfH1R1H2.PT.PolyTimeLib
open OMA.TwoHalfH1R1H2.PT.PolyTimeRatLib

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

end OMA.TwoHalfH1R1H2.PolyBridge

/-! ## Part 2: Exact Two-Way Simulation Bridge `FP ↔ IsPolyTime` -/

namespace OMA.TwoHalfH1R1H2.FPBridge

open Computability Turing StateTransition
open OMA.TwoHalfH1R1H2.PT OMA.TwoHalfH1R1H2.PT.BitstringEncoding
open OMA.TwoHalfH1R1H2.PT.ComplexityTheory OMA.TwoHalfH1R1H2.PT.PolyTimeLib OMA.TwoHalfH1R1H2.PT.PolyTimeRatLib
open OMA.TwoHalfH1R1H2.PolyBridge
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

end OMA.TwoHalfH1R1H2.FPBridge



/-! ## Part 3A: Shared Encoding, Parsing, and List Utilities -/

namespace OMA.TwoHalfH1R1H2.Helpers

open Computability
open OMA.TwoHalfH1R1H2.PT OMA.TwoHalfH1R1H2.PT.BitstringEncoding
open OMA.TwoHalfH1R1H2.PT.ComplexityTheory OMA.TwoHalfH1R1H2.PT.PolyTimeLib OMA.TwoHalfH1R1H2.PT.PolyTimeRatLib
open OMA.TwoHalfH1R1H2.PolyBridge OMA.TwoHalfH1R1H2.FPBridge
open OMA.S_g_learn_two_halfspaces_distribution_free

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

end OMA.TwoHalfH1R1H2.Helpers

/-! ## Part 3B: Boosting Algorithm (`boostF`, `boostG`) and `IsPolyTime` Proofs -/

namespace OMA.TwoHalfH1R1H2.Boost

open Computability
open OMA.TwoHalfH1R1H2.PT OMA.TwoHalfH1R1H2.PT.BitstringEncoding
open OMA.TwoHalfH1R1H2.PT.ComplexityTheory OMA.TwoHalfH1R1H2.PT.PolyTimeLib OMA.TwoHalfH1R1H2.PT.PolyTimeRatLib
open OMA.TwoHalfH1R1H2.PolyBridge OMA.TwoHalfH1R1H2.FPBridge OMA.TwoHalfH1R1H2.Helpers
open OMA.S_g_learn_two_halfspaces_distribution_free

lemma bitEncode_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p.1).length ≤ (bitEncode p).length := by
  rcases p with ⟨a, b⟩
  dsimp only; rw [FPBridge.bitEncode_pair_len a b]; omega

lemma bitEncode_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p.2).length ≤ (bitEncode p).length := by
  rcases p with ⟨a, b⟩
  dsimp only; rw [FPBridge.bitEncode_pair_len a b]; omega

/-! ### Floor 6th Root, Unary Padded Encoding, List Max, Candidate Selection -/

def findRoot6 (u : List Bool) (r : ℕ) : ℕ :=
  ((List.range (false :: u).length).flatMap (fun c =>
    let c3 := c * c * c
    let c6 := c3 * c3
    let c1 := c + 1
    let c13 := c1 * c1 * c1
    let c16 := c13 * c13
    if decide (c6 ≤ r) && decide (r < c16) then [c] else [])).headD 0

lemma isPolyTime_findRoot6 : IsPolyTime (fun p : List Bool × ℕ => findRoot6 p.1 p.2) := by
  have hIdx : IsPolyTime (fun p : List Bool × ℕ => List.range (false :: p.1).length) :=
    isPolyTime_comp (f := fun p : List Bool × ℕ => false :: p.1)
      (g := fun xs : List Bool => List.range xs.length)
      (combineP (isPolyTime_const false) isPolyTime_fst isPolyTime_cons)
      isPolyTime_listIndices
  let γ := (List Bool × ℕ) × ℕ
  have hC : IsPolyTime (fun q : γ => q.2) := isPolyTime_snd
  have hR : IsPolyTime (fun q : γ => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hC3 : IsPolyTime (fun q : γ => q.2 * q.2 * q.2) :=
    combineP (combineP hC hC isPolyTime_mulNat) hC isPolyTime_mulNat
  have hC6 : IsPolyTime (fun q : γ => (q.2 * q.2 * q.2) * (q.2 * q.2 * q.2)) :=
    combineP hC3 hC3 isPolyTime_mulNat
  have hC1 : IsPolyTime (fun q : γ => q.2 + 1) := combineP hC (isPolyTime_const 1) isPolyTime_addNat
  have hC13 : IsPolyTime (fun q : γ => (q.2 + 1) * (q.2 + 1) * (q.2 + 1)) :=
    combineP (combineP hC1 hC1 isPolyTime_mulNat) hC1 isPolyTime_mulNat
  have hC16 : IsPolyTime (fun q : γ =>
      ((q.2 + 1) * (q.2 + 1) * (q.2 + 1)) * ((q.2 + 1) * (q.2 + 1) * (q.2 + 1))) :=
    combineP hC13 hC13 isPolyTime_mulNat
  have hCond : IsPolyTime (fun q : γ =>
      decide ((q.2 * q.2 * q.2) * (q.2 * q.2 * q.2) ≤ q.1.2) &&
      decide (q.1.2 < ((q.2 + 1) * (q.2 + 1) * (q.2 + 1)) * ((q.2 + 1) * (q.2 + 1) * (q.2 + 1)))) :=
    combineP (combineP hC6 hR isPolyTime_leNat) (combineP hR hC16 isPolyTime_ltNat) isPolyTime_and
  exact isPolyTime_comp
    (isPolyTime_flatMapCtx hIdx
      (isPolyTime_ite hCond (isPolyTime_comp hC isPolyTime_singleton) (isPolyTime_const [])))
    (isPolyTime_headD 0)

def encUnaryPad (idx : List ℕ) (k : ℕ) : List Bool :=
  idx.map (fun i => decide (i < k))

lemma isPolyTime_encUnaryPad : IsPolyTime (fun p : List ℕ × ℕ => encUnaryPad p.1 p.2) :=
  isPolyTime_mapCtx isPolyTime_fst
    (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_ltNat)

def listMax (xs : List ℕ) : ℕ :=
  xs.foldl max 0

lemma foldl_max_zero_or_mem (xs : List ℕ) (init : ℕ) :
    xs.foldl max init = init ∨ xs.foldl max init ∈ xs := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    rw [List.foldl_cons]
    rcases ih (max init a) with h | h
    · rw [h]
      by_cases hle : init ≤ a
      · right; rw [max_eq_right hle]; exact List.mem_cons_self ..
      · left; exact max_eq_left (by omega)
    · exact Or.inr (List.mem_cons_of_mem _ h)

lemma isPolyTime_listMax : IsPolyTime listMax := by
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × ℕ => max q.1.2 q.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_maxNat
  let Pbound : Polynomial ℕ := Polynomial.X
  have hB : ∀ (a : Bool) (done rem : List ℕ),
      (bitEncode (done.foldl (fun b g => max b g) 0)).length ≤
        Pbound.eval (bitEncode (a, done ++ rem)).length := by
    intro a done rem
    have hEq : done.foldl (fun b g => max b g) 0 = done.foldl max 0 := rfl
    rw [hEq, Polynomial.eval_X]
    rcases foldl_max_zero_or_mem done 0 with h0 | hmem
    · rw [h0]; simp [bitEncode_nat_eq, encodeNat_zero]
    · exact le_trans (elem_bitEncode_le_list_bitEncode (xs := done ++ rem) (List.mem_append_left rem hmem))
        (bitEncode_snd_le (a, done ++ rem))
  have hFold := isPolyTime_foldlCtx (α := Bool) (β := ℕ) (γ := ℕ)
    (isPolyTime_const 0) hStep Pbound hB
  exact combineP (isPolyTime_const false) isPolyTime_id hFold

abbrev Cand := (ℕ × Bool) × (List Bool × ((ℕ × ℕ) × ℕ))

def defaultCand : Cand := ((0, false), ([], ((0, 0), 0)))

def pickBestStep (acc item : Cand × ℕ) : Cand × ℕ :=
  if decide (acc.2 < item.2) then item else acc

def pickBest (xs : List (Cand × ℕ)) : Cand :=
  (xs.foldl pickBestStep (xs.headD (defaultCand, 0))).1

lemma foldl_pickBest_init_or_mem (xs : List (Cand × ℕ)) (init : Cand × ℕ) :
    xs.foldl pickBestStep init = init ∨ xs.foldl pickBestStep init ∈ xs := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    rw [List.foldl_cons]
    rcases ih (pickBestStep init a) with h | h
    · rw [h]
      unfold pickBestStep
      split_ifs
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

lemma isPolyTime_pickBest : IsPolyTime pickBest := by
  have hStep : IsPolyTime (fun q : ((Cand × ℕ) × (Cand × ℕ)) × (Cand × ℕ) =>
      pickBestStep q.1.2 q.2) := by
    let α := ((Cand × ℕ) × (Cand × ℕ)) × (Cand × ℕ)
    have hAcc : IsPolyTime (fun q : α => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hIt : IsPolyTime (fun q : α => q.2) := isPolyTime_snd
    exact isPolyTime_ite
      (combineP (isPolyTime_comp hAcc isPolyTime_snd) (isPolyTime_comp hIt isPolyTime_snd) isPolyTime_ltNat)
      hIt hAcc
  let Pbound : Polynomial ℕ := Polynomial.X
  have hB : ∀ (a : Cand × ℕ) (done rem : List (Cand × ℕ)),
      (bitEncode (done.foldl (fun b g => pickBestStep b g) a)).length ≤
        Pbound.eval (bitEncode (a, done ++ rem)).length := by
    intro a done rem
    have hEq : done.foldl (fun b g => pickBestStep b g) a = done.foldl pickBestStep a := rfl
    rw [hEq, Polynomial.eval_X]
    rcases foldl_pickBest_init_or_mem done a with h0 | hmem
    · rw [h0]; exact bitEncode_fst_le (a, done ++ rem)
    · exact le_trans (elem_bitEncode_le_list_bitEncode (xs := done ++ rem) (List.mem_append_left rem hmem))
        (bitEncode_snd_le (a, done ++ rem))
  have hFold := isPolyTime_foldlCtx (α := Cand × ℕ) (β := Cand × ℕ) (γ := Cand × ℕ)
    isPolyTime_id hStep Pbound hB
  unfold pickBest
  exact isPolyTime_comp
    (f := fun xs : List (Cand × ℕ) => xs.foldl pickBestStep (xs.headD (defaultCand, 0)))
    (g := Prod.fst)
    (combineP (isPolyTime_headD (defaultCand, 0)) isPolyTime_id hFold)
    isPolyTime_fst

/-! ### Candidate Evaluation, Fixed-Width Encoding/Decoding, and `boostG` -/

def evalCandRaw (V : List Bool → List Bool) (c : Cand) (x : List Bool) : Bool :=
  let raw :=
    if decide (c.1.1 = 0) then decide (x = c.2.1)
    else if decide (c.1.1 = 1) then
      x[c.2.2.1.1]?.getD false && x[c.2.2.1.2]?.getD false && x[c.2.2.2]?.getD false
    else
      (V (tuple [c.2.1, x])).headD false
  if c.1.2 then !raw else raw

lemma isPolyTime_evalCandRaw {V : List Bool → List Bool} (hV : IsPolyTime V) :
    IsPolyTime (fun p : Cand × List Bool => evalCandRaw V p.1 p.2) := by
  let α := Cand × List Bool
  have hTag : IsPolyTime (fun p : α => p.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have hPol : IsPolyTime (fun p : α => p.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
  have hW : IsPolyTime (fun p : α => p.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hT : IsPolyTime (fun p : α => p.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hJ : IsPolyTime (fun p : α => p.1.2.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp hT isPolyTime_fst) isPolyTime_fst
  have hK : IsPolyTime (fun p : α => p.1.2.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp hT isPolyTime_fst) isPolyTime_snd
  have hL : IsPolyTime (fun p : α => p.1.2.2.2) :=
    isPolyTime_comp hT isPolyTime_snd
  have hX : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
  have h0 : IsPolyTime (fun p : α => decide (p.2 = p.1.2.1)) :=
    combineP hX hW isPolyTime_eqListBool
  have h1 : IsPolyTime (fun p : α =>
      p.2[p.1.2.2.1.1]?.getD false && p.2[p.1.2.2.1.2]?.getD false && p.2[p.1.2.2.2]?.getD false) :=
    combineP
      (combineP (combineP hX hJ (isPolyTime_listGetD false))
        (combineP hX hK (isPolyTime_listGetD false)) isPolyTime_and)
      (combineP hX hL (isPolyTime_listGetD false)) isPolyTime_and
  have h2 : IsPolyTime (fun p : α => (V (tuple [p.1.2.1, p.2])).headD false) :=
    isPolyTime_comp
      (isPolyTime_comp
        (isPolyTime_comp (combineP hW (isPolyTime_comp hX isPolyTime_singleton) isPolyTime_cons)
          isPolyTime_tuple)
        hV)
      (isPolyTime_headD false)
  have hRaw := isPolyTime_ite (combineP hTag (isPolyTime_const 0) isPolyTime_eqNat) h0
    (isPolyTime_ite (combineP hTag (isPolyTime_const 1) isPolyTime_eqNat) h1 h2)
  exact isPolyTime_ite hPol (isPolyTime_comp hRaw isPolyTime_not) hRaw

def encCand (sIdx : List ℕ) (c : Cand) : List Bool :=
  let zPad := sIdx.map (fun _ => false)
  let tag : List Bool := [decide (c.1.1 = 2), decide (c.1.1 = 1), c.1.2]
  let payload :=
    if decide (c.1.1 = 1) then
      encUnaryPad sIdx c.2.2.1.1 ++ encUnaryPad sIdx c.2.2.1.2 ++ encUnaryPad sIdx c.2.2.2
    else
      sliceList c.2.1 0 sIdx ++ zPad ++ zPad
  tag ++ payload

lemma isPolyTime_encCand : IsPolyTime (fun p : List ℕ × Cand => encCand p.1 p.2) := by
  let α := List ℕ × Cand
  have hS : IsPolyTime (fun p : α => p.1) := isPolyTime_fst
  have hC : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
  have hTag : IsPolyTime (fun p : α => p.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp hC isPolyTime_fst) isPolyTime_fst
  have hPol : IsPolyTime (fun p : α => p.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp hC isPolyTime_fst) isPolyTime_snd
  have hW : IsPolyTime (fun p : α => p.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp hC isPolyTime_snd) isPolyTime_fst
  have hT : IsPolyTime (fun p : α => p.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp hC isPolyTime_snd) isPolyTime_snd
  have hJ : IsPolyTime (fun p : α => p.2.2.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp hT isPolyTime_fst) isPolyTime_fst
  have hK : IsPolyTime (fun p : α => p.2.2.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp hT isPolyTime_fst) isPolyTime_snd
  have hL : IsPolyTime (fun p : α => p.2.2.2.2) :=
    isPolyTime_comp hT isPolyTime_snd
  have hZ : IsPolyTime (fun p : α => p.1.map (fun _ => false)) :=
    isPolyTime_comp hS (isPolyTime_map (isPolyTime_const false))
  have hTagL : IsPolyTime (fun p : α => [decide (p.2.1.1 = 2), decide (p.2.1.1 = 1), p.2.1.2]) :=
    combineP (combineP hTag (isPolyTime_const 2) isPolyTime_eqNat)
      (combineP (combineP hTag (isPolyTime_const 1) isPolyTime_eqNat)
        (isPolyTime_comp hPol isPolyTime_singleton) isPolyTime_cons)
      isPolyTime_cons
  have hPay1 : IsPolyTime (fun p : α =>
      encUnaryPad p.1 p.2.2.2.1.1 ++ encUnaryPad p.1 p.2.2.2.1.2 ++ encUnaryPad p.1 p.2.2.2.2) :=
    combineP
      (combineP (combineP hS hJ isPolyTime_encUnaryPad) (combineP hS hK isPolyTime_encUnaryPad) isPolyTime_append)
      (combineP hS hL isPolyTime_encUnaryPad) isPolyTime_append
  have hPay0 : IsPolyTime (fun p : α =>
      sliceList p.2.2.1 0 p.1 ++ p.1.map (fun _ => false) ++ p.1.map (fun _ => false)) :=
    combineP
      (combineP (combineP (isPolyTime_pair hW (isPolyTime_const 0)) hS isPolyTime_sliceList) hZ isPolyTime_append)
      hZ isPolyTime_append
  have hPay := isPolyTime_ite (combineP hTag (isPolyTime_const 1) isPolyTime_eqNat) hPay1 hPay0
  exact combineP hTagL hPay isPolyTime_append

def decCand (s : ℕ) (nIdx sIdx : List ℕ) (bits : List Bool) : Cand :=
  let b0 := bits[0]?.getD false
  let b1 := bits[1]?.getD false
  let pol := bits[2]?.getD false
  if b0 then
    ((2, pol), (sliceList bits 3 sIdx, ((0, 0), 0)))
  else if b1 then
    let j := countBool (sliceList bits 3 sIdx)
    let k := countBool (sliceList bits (3 + s) sIdx)
    let l := countBool (sliceList bits (3 + 2 * s) sIdx)
    ((1, pol), ([], ((j, k), l)))
  else
    ((0, pol), (sliceList bits 3 nIdx, ((0, 0), 0)))

lemma isPolyTime_decCand :
    IsPolyTime (fun p : ((ℕ × (List ℕ × List ℕ)) × List Bool) =>
      decCand p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let α := (ℕ × (List ℕ × List ℕ)) × List Bool
  have hS : IsPolyTime (fun p : α => p.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hNIdx : IsPolyTime (fun p : α => p.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hSIdx : IsPolyTime (fun p : α => p.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hBits : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
  have hB0 : IsPolyTime (fun p : α => p.2[0]?.getD false) :=
    combineP hBits (isPolyTime_const 0) (isPolyTime_listGetD false)
  have hB1 : IsPolyTime (fun p : α => p.2[1]?.getD false) :=
    combineP hBits (isPolyTime_const 1) (isPolyTime_listGetD false)
  have hPol : IsPolyTime (fun p : α => p.2[2]?.getD false) :=
    combineP hBits (isPolyTime_const 2) (isPolyTime_listGetD false)
  have hS3 : IsPolyTime (fun p : α => sliceList p.2 3 p.1.2.2) :=
    combineP (isPolyTime_pair hBits (isPolyTime_const 3)) hSIdx isPolyTime_sliceList
  have hC2 : IsPolyTime (fun p : α => ((2, p.2[2]?.getD false), (sliceList p.2 3 p.1.2.2, ((0, 0), 0)))) :=
    isPolyTime_pair (isPolyTime_pair (isPolyTime_const 2) hPol)
      (isPolyTime_pair hS3 (isPolyTime_const ((0, 0), 0)))
  have hJ : IsPolyTime (fun p : α => countBool (sliceList p.2 3 p.1.2.2)) :=
    isPolyTime_comp (g := countBool) hS3 isPolyTime_countBool
  have hK : IsPolyTime (fun p : α => countBool (sliceList p.2 (3 + p.1.1) p.1.2.2)) :=
    isPolyTime_comp (g := countBool)
      (combineP (isPolyTime_pair hBits (combineP (isPolyTime_const 3) hS isPolyTime_addNat))
        hSIdx isPolyTime_sliceList)
      isPolyTime_countBool
  have hL : IsPolyTime (fun p : α => countBool (sliceList p.2 (3 + 2 * p.1.1) p.1.2.2)) :=
    isPolyTime_comp (g := countBool)
      (combineP
        (isPolyTime_pair hBits
          (combineP (isPolyTime_const 3) (combineP (isPolyTime_const 2) hS isPolyTime_mulNat) isPolyTime_addNat))
        hSIdx isPolyTime_sliceList)
      isPolyTime_countBool
  have hC1 : IsPolyTime (fun p : α =>
      ((1, p.2[2]?.getD false), (([] : List Bool), ((countBool (sliceList p.2 3 p.1.2.2),
        countBool (sliceList p.2 (3 + p.1.1) p.1.2.2)),
        countBool (sliceList p.2 (3 + 2 * p.1.1) p.1.2.2))))) :=
    isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) hPol)
      (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair (isPolyTime_pair hJ hK) hL))
  have hC0 : IsPolyTime (fun p : α => ((0, p.2[2]?.getD false), (sliceList p.2 3 p.1.2.1, ((0, 0), 0)))) :=
    isPolyTime_pair (isPolyTime_pair (isPolyTime_const 0) hPol)
      (isPolyTime_pair
        (combineP (isPolyTime_pair hBits (isPolyTime_const 3)) hNIdx isPolyTime_sliceList)
        (isPolyTime_const ((0, 0), 0)))
  exact isPolyTime_ite hB0 hC2 (isPolyTime_ite hB1 hC1 hC0)

def boostG (V : List Bool → List Bool) (w : List Bool) : List Bool :=
  let p0 := unframe w
  let aWord := p0.1
  let xWord := (unframe p0.2).1
  let r := aWord.length
  let n := xWord.length
  let s := findRoot6 aWord r
  let s2 := s * s
  let s4 := s2 * s2
  let recLen := 3 * s + 3
  let sIdx := filterRange aWord s
  let nIdx := List.range n
  let s4Idx := filterRange aWord s4
  let recIdx := filterRange aWord recLen
  let M := countBool (sliceList aWord 0 s4Idx)
  let votes := countBool (s4Idx.map (fun t =>
    evalCandRaw V (decCand s nIdx sIdx (sliceList aWord (s4 + t * recLen) recIdx)) xWord))
  [decide (votes ≤ M)]

lemma isPolyTime_boostG {V : List Bool → List Bool} (hV : IsPolyTime V) :
    IsPolyTime (boostG V) := by
  have hP0 : IsPolyTime (fun w : List Bool => unframe w) := isPolyTime_unframe
  have hA : IsPolyTime (fun w : List Bool => (unframe w).1) := isPolyTime_comp hP0 isPolyTime_fst
  have hX : IsPolyTime (fun w : List Bool => (unframe (unframe w).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hP0 isPolyTime_snd) isPolyTime_unframe) isPolyTime_fst
  have hR : IsPolyTime (fun w : List Bool => (unframe w).1.length) :=
    isPolyTime_comp hA isPolyTime_listLength
  have hS : IsPolyTime (fun w : List Bool => findRoot6 (unframe w).1 (unframe w).1.length) :=
    combineP hA hR isPolyTime_findRoot6
  have hS2 : IsPolyTime (fun w : List Bool =>
      let s := findRoot6 (unframe w).1 (unframe w).1.length; s * s) :=
    combineP hS hS isPolyTime_mulNat
  have hS4 : IsPolyTime (fun w : List Bool =>
      let s := findRoot6 (unframe w).1 (unframe w).1.length; (s * s) * (s * s)) :=
    combineP hS2 hS2 isPolyTime_mulNat
  have hRecLen : IsPolyTime (fun w : List Bool =>
      3 * findRoot6 (unframe w).1 (unframe w).1.length + 3) :=
    combineP (combineP (isPolyTime_const 3) hS isPolyTime_mulNat) (isPolyTime_const 3) isPolyTime_addNat
  have hSIdx : IsPolyTime (fun w : List Bool =>
      filterRange (unframe w).1 (findRoot6 (unframe w).1 (unframe w).1.length)) :=
    combineP hA hS isPolyTime_filterRange
  have hNIdx : IsPolyTime (fun w : List Bool => List.range (unframe (unframe w).2).1.length) :=
    isPolyTime_comp (f := fun w : List Bool => (unframe (unframe w).2).1)
      (g := fun xs : List Bool => List.range xs.length) hX isPolyTime_listIndices
  have hS4Idx : IsPolyTime (fun w : List Bool =>
      let s := findRoot6 (unframe w).1 (unframe w).1.length
      filterRange (unframe w).1 ((s * s) * (s * s))) :=
    combineP hA hS4 isPolyTime_filterRange
  have hRecIdx : IsPolyTime (fun w : List Bool =>
      filterRange (unframe w).1 (3 * findRoot6 (unframe w).1 (unframe w).1.length + 3)) :=
    combineP hA hRecLen isPolyTime_filterRange
  have hM : IsPolyTime (fun w : List Bool =>
      let s := findRoot6 (unframe w).1 (unframe w).1.length
      countBool (sliceList (unframe w).1 0 (filterRange (unframe w).1 ((s * s) * (s * s))))) :=
    isPolyTime_comp (g := countBool)
      (combineP (isPolyTime_pair hA (isPolyTime_const 0)) hS4Idx isPolyTime_sliceList)
      isPolyTime_countBool
  have hVotesList : IsPolyTime (fun w : List Bool =>
      let p0 := unframe w
      let aWord := p0.1
      let xWord := (unframe p0.2).1
      let s := findRoot6 aWord aWord.length
      let s4 := (s * s) * (s * s)
      let recLen := 3 * s + 3
      let sIdx := filterRange aWord s
      let nIdx := List.range xWord.length
      let s4Idx := filterRange aWord s4
      let recIdx := filterRange aWord recLen
      s4Idx.map (fun t =>
        evalCandRaw V (decCand s nIdx sIdx (sliceList aWord (s4 + t * recLen) recIdx)) xWord)) := by
    have hF : IsPolyTime (fun q : List Bool × ℕ => q.1) := isPolyTime_fst
    have hT : IsPolyTime (fun q : List Bool × ℕ => q.2) := isPolyTime_snd
    have hSlice : IsPolyTime (fun q : List Bool × ℕ =>
        let aWord := (unframe q.1).1
        let s := findRoot6 aWord aWord.length
        sliceList aWord ((s * s) * (s * s) + q.2 * (3 * s + 3))
          (filterRange aWord (3 * s + 3))) :=
      combineP
        (isPolyTime_pair (isPolyTime_comp hF hA)
          (combineP (isPolyTime_comp hF hS4)
            (combineP hT (isPolyTime_comp hF hRecLen) isPolyTime_mulNat)
            isPolyTime_addNat))
        (isPolyTime_comp hF hRecIdx)
        isPolyTime_sliceList
    have hDec : IsPolyTime (fun q : List Bool × ℕ =>
        let aWord := (unframe q.1).1
        let xWord := (unframe (unframe q.1).2).1
        let s := findRoot6 aWord aWord.length
        decCand s (List.range xWord.length) (filterRange aWord s)
          (sliceList aWord ((s * s) * (s * s) + q.2 * (3 * s + 3))
            (filterRange aWord (3 * s + 3)))) :=
      isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_pair (isPolyTime_comp hF hS)
            (isPolyTime_pair (isPolyTime_comp hF hNIdx) (isPolyTime_comp hF hSIdx)))
          hSlice)
        isPolyTime_decCand
    exact isPolyTime_mapCtx hS4Idx
      (isPolyTime_comp (isPolyTime_pair hDec (isPolyTime_comp hF hX)) (isPolyTime_evalCandRaw hV))
  have hVotes : IsPolyTime (fun w : List Bool =>
      let p0 := unframe w
      let aWord := p0.1
      let xWord := (unframe p0.2).1
      let s := findRoot6 aWord aWord.length
      let s4 := (s * s) * (s * s)
      let recLen := 3 * s + 3
      let sIdx := filterRange aWord s
      let nIdx := List.range xWord.length
      let s4Idx := filterRange aWord s4
      let recIdx := filterRange aWord recLen
      countBool (s4Idx.map (fun t =>
        evalCandRaw V (decCand s nIdx sIdx (sliceList aWord (s4 + t * recLen) recIdx)) xWord))) :=
    isPolyTime_comp (g := countBool) hVotesList isPolyTime_countBool
  unfold boostG
  exact isPolyTime_comp (g := fun b : Bool => [b])
    (combineP hVotes hM isPolyTime_leNat) isPolyTime_singleton

/-! ### Multiplicative-Weights Round Loop `boostStep` and `boostF` -/

abbrev BoostCtx :=
  (((List Bool × List Bool) × List (List Bool × Bool)) ×
   ((List ℕ × List ℕ) × (List ℕ × List ℕ))) ×
  ((ℕ × ℕ) × List (List Bool))

abbrev BoostState := (List Cand × List ℕ) × List ℕ

def initBoostState (ctx : BoostCtx) : BoostState :=
  (([], ctx.1.2.1.1.map (fun _ => 1)), ctx.1.2.1.1.map (fun _ => 0))

lemma isPolyTime_initBoostState : IsPolyTime initBoostState := by
  have hMIdx : IsPolyTime (fun ctx : BoostCtx => ctx.1.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst) isPolyTime_fst
  exact isPolyTime_pair
    (isPolyTime_pair (isPolyTime_const ([] : List Cand)) (isPolyTime_comp hMIdx (isPolyTime_map (isPolyTime_const 1))))
    (isPolyTime_comp hMIdx (isPolyTime_map (isPolyTime_const 0)))

def scoreCand (V : List Bool → List Bool)
    (examples : List (List Bool × Bool)) (mask : List Bool) (mIdx : List ℕ)
    (weights : List ℕ) (wTot nCard : ℕ) (c : Cand) : ℕ :=
  let preds := examples.map (fun ex => evalCandRaw V c ex.1)
  let nHit := countBool (mIdx.map (fun i =>
    !(examples[i]?.getD ([], false)).2 && mask[i]?.getD false && preds[i]?.getD false))
  let pHitW := (mIdx.map (fun i =>
    if (examples[i]?.getD ([], false)).2 && preds[i]?.getD false then weights[i]?.getD 0 else 0)).sum
  nHit * wTot + (wTot - pHitW) * nCard

abbrev ScoreCtx := ((List (List Bool × Bool) × List Bool) × (List ℕ × List ℕ)) × (ℕ × ℕ)

lemma isPolyTime_scoreCand {V : List Bool → List Bool} (hV : IsPolyTime V) :
    IsPolyTime (fun p : ScoreCtx × Cand =>
      scoreCand V p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2) := by
  let α := ScoreCtx × Cand
  have hEx : IsPolyTime (fun p : α => p.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hMk : IsPolyTime (fun p : α => p.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hMIdx : IsPolyTime (fun p : α => p.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hW : IsPolyTime (fun p : α => p.1.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
  have hWTot : IsPolyTime (fun p : α => p.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hNCard : IsPolyTime (fun p : α => p.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hC : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
  have hPreds : IsPolyTime (fun p : α => p.1.1.1.1.map (fun ex => evalCandRaw V p.2 ex.1)) :=
    isPolyTime_mapCtx hEx
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hC) (isPolyTime_comp isPolyTime_snd isPolyTime_fst))
        (isPolyTime_evalCandRaw hV))
  have hNHit : IsPolyTime (fun p : α =>
      let preds := p.1.1.1.1.map (fun ex => evalCandRaw V p.2 ex.1)
      countBool (p.1.1.2.1.map (fun i =>
        !(p.1.1.1.1[i]?.getD ([], false)).2 && p.1.1.1.2[i]?.getD false && preds[i]?.getD false))) :=
    isPolyTime_comp (g := countBool)
      (isPolyTime_mapCtx hMIdx
        (combineP
          (combineP
            (isPolyTime_comp
              (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst hEx) isPolyTime_snd
                (isPolyTime_listGetD ([], false))) isPolyTime_snd)
              isPolyTime_not)
            (combineP (isPolyTime_comp isPolyTime_fst hMk) isPolyTime_snd (isPolyTime_listGetD false))
            isPolyTime_and)
          (combineP (isPolyTime_comp isPolyTime_fst hPreds) isPolyTime_snd (isPolyTime_listGetD false))
          isPolyTime_and))
      isPolyTime_countBool
  have hPHitW : IsPolyTime (fun p : α =>
      let preds := p.1.1.1.1.map (fun ex => evalCandRaw V p.2 ex.1)
      (p.1.1.2.1.map (fun i =>
        if (p.1.1.1.1[i]?.getD ([], false)).2 && preds[i]?.getD false then p.1.1.2.2[i]?.getD 0 else 0)).sum) :=
    isPolyTime_comp (g := List.sum)
      (isPolyTime_mapCtx hMIdx
        (isPolyTime_ite
          (combineP
            (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst hEx) isPolyTime_snd
              (isPolyTime_listGetD ([], false))) isPolyTime_snd)
            (combineP (isPolyTime_comp isPolyTime_fst hPreds) isPolyTime_snd (isPolyTime_listGetD false))
            isPolyTime_and)
          (combineP (isPolyTime_comp isPolyTime_fst hW) isPolyTime_snd (isPolyTime_listGetD 0))
          (isPolyTime_const 0)))
      isPolyTime_listSum
  exact combineP
    (combineP hNHit hWTot isPolyTime_mulNat)
    (combineP (combineP hWTot hPHitW isPolyTime_subNat) hNCard isPolyTime_mulNat)
    isPolyTime_addNat

def buildCands (U : List Bool → List Bool) (ctx : BoostCtx) (mVecWord : List Bool) : List Cand :=
  let trainNB := ctx.1.1.1.1
  let mask := ctx.1.1.1.2
  let examples := ctx.1.1.2
  let nIdx := ctx.1.2.1.2
  let sIdx := ctx.1.2.2.1
  let seeds := ctx.2.2
  let singCands : List Cand := examples.flatMap (fun ex =>
    [((0, false), (ex.1, ((0, 0), 0))), ((0, true), (ex.1, ((0, 0), 0)))])
  let conjCands : List Cand := nIdx.flatMap (fun j =>
    nIdx.flatMap (fun k =>
      nIdx.flatMap (fun l =>
        [((1, false), ([], ((j, k), l))), ((1, true), ([], ((j, k), l)))])))
  let uvCands : List Cand := seeds.flatMap (fun y =>
    let v := U (tuple [trainNB, mask, mVecWord, y])
    let u := sliceList v 0 sIdx
    [((2, false), (u, ((0, 0), 0))), ((2, true), (u, ((0, 0), 0)))])
  singCands ++ conjCands ++ uvCands

lemma isPolyTime_buildCands {U : List Bool → List Bool} (hU : IsPolyTime U) :
    IsPolyTime (fun p : BoostCtx × List Bool => buildCands U p.1 p.2) := by
  let α := BoostCtx × List Bool
  have hTr : IsPolyTime (fun p : α => p.1.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hMk : IsPolyTime (fun p : α => p.1.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hEx : IsPolyTime (fun p : α => p.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hNIdx : IsPolyTime (fun p : α => p.1.1.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst) isPolyTime_snd
  have hSIdx : IsPolyTime (fun p : α => p.1.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hSeeds : IsPolyTime (fun p : α => p.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hMVec : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
  have hSing : IsPolyTime (fun p : α =>
      p.1.1.1.2.flatMap (fun ex =>
        [((0, false), (ex.1, ((0, 0), 0))), ((0, true), (ex.1, ((0, 0), 0)))])) :=
    isPolyTime_flatMapCtx hEx
      (combineP
        (isPolyTime_pair (isPolyTime_const (0, false))
          (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_const ((0, 0), 0))))
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_const (0, true))
            (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_const ((0, 0), 0))))
          isPolyTime_singleton)
        isPolyTime_cons)
  have hConj : IsPolyTime (fun p : α =>
      p.1.1.2.1.2.flatMap (fun j =>
        p.1.1.2.1.2.flatMap (fun k =>
          p.1.1.2.1.2.flatMap (fun l =>
            [((1, false), (([] : List Bool), ((j, k), l))), ((1, true), (([] : List Bool), ((j, k), l)))])))) := by
    let β := ((α × ℕ) × ℕ) × ℕ
    have hJ : IsPolyTime (fun q : β => q.1.1.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
    have hK : IsPolyTime (fun q : β => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hL : IsPolyTime (fun q : β => q.2) := isPolyTime_snd
    have hJKL : IsPolyTime (fun q : β => ((q.1.1.2, q.1.2), q.2)) :=
      isPolyTime_pair (isPolyTime_pair hJ hK) hL
    have hInner := combineP
      (isPolyTime_pair (isPolyTime_const (1, false)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) hJKL))
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_const (1, true)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) hJKL))
        isPolyTime_singleton)
      isPolyTime_cons
    exact isPolyTime_flatMapCtx hNIdx
      (isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst hNIdx)
        (isPolyTime_flatMapCtx (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hNIdx) hInner))
  have hUV : IsPolyTime (fun p : α =>
      p.1.2.2.flatMap (fun y =>
        let v := U (tuple [p.1.1.1.1.1, p.1.1.1.1.2, p.2, y])
        let u := sliceList v 0 p.1.1.2.2.1
        [((2, false), (u, ((0, 0), 0))), ((2, true), (u, ((0, 0), 0)))])) := by
    have hArg : IsPolyTime (fun q : α × List Bool =>
        tuple [q.1.1.1.1.1.1, q.1.1.1.1.1.2, q.1.2, q.2]) :=
      isPolyTime_comp
        (combineP (isPolyTime_comp isPolyTime_fst hTr)
          (combineP (isPolyTime_comp isPolyTime_fst hMk)
            (combineP (isPolyTime_comp isPolyTime_fst hMVec)
              (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_cons)
            isPolyTime_cons)
          isPolyTime_cons)
        isPolyTime_tuple
    have hUOut : IsPolyTime (fun q : α × List Bool =>
        sliceList (U (tuple [q.1.1.1.1.1.1, q.1.1.1.1.1.2, q.1.2, q.2])) 0 q.1.1.1.2.2.1) :=
      combineP (isPolyTime_pair (isPolyTime_comp hArg hU) (isPolyTime_const 0))
        (isPolyTime_comp isPolyTime_fst hSIdx) isPolyTime_sliceList
    exact isPolyTime_flatMapCtx hSeeds
      (combineP
        (isPolyTime_pair (isPolyTime_const (2, false)) (isPolyTime_pair hUOut (isPolyTime_const ((0, 0), 0))))
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_const (2, true)) (isPolyTime_pair hUOut (isPolyTime_const ((0, 0), 0))))
          isPolyTime_singleton)
        isPolyTime_cons)
  exact combineP (combineP hSing hConj isPolyTime_append) hUV isPolyTime_append

def boostStep (U V : List Bool → List Bool) (ctx : BoostCtx) (st : BoostState) : BoostState :=
  let mask := ctx.1.1.1.2
  let examples := ctx.1.1.2
  let mIdx := ctx.1.2.1.1
  let s := ctx.2.1.1
  let r10 := ctx.2.1.2
  let chosen := st.1.1
  let weights := st.1.2
  let counts := st.2
  let wTot : ℕ := (mIdx.map (fun i =>
    if (examples[i]?.getD ([], false)).2 then weights[i]?.getD 0 else 0)).sum
  let nCard := countBool (mIdx.map (fun i =>
    !(examples[i]?.getD ([], false)).2 && mask[i]?.getD false))
  let mVecWord := (mIdx.map (fun i =>
    if (examples[i]?.getD ([], false)).2 then (weights[i]?.getD 0 * r10) / wTot + 1 else 1)).flatMap encNat
  let cands := buildCands U ctx mVecWord
  let scored := cands.map (fun c => (c, scoreCand V examples mask mIdx weights wTot nCard c))
  let best := pickBest scored
  let bestPreds := examples.map (fun ex => evalCandRaw V best ex.1)
  let weights' := mIdx.map (fun i =>
    (weights[i]?.getD 0) * (if bestPreds[i]?.getD false then s + 1 else s))
  let counts' := mIdx.map (fun i =>
    (counts[i]?.getD 0) + (if bestPreds[i]?.getD false then 1 else 0))
  ((chosen ++ [best], weights'), counts')

lemma isPolyTime_boostStep {U V : List Bool → List Bool} (hU : IsPolyTime U) (hV : IsPolyTime V) :
    IsPolyTime (fun q : (BoostCtx × BoostState) × ℕ => boostStep U V q.1.1 q.1.2) := by
  let γ := (BoostCtx × BoostState) × ℕ
  have hCtx : IsPolyTime (fun q : γ => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hSt : IsPolyTime (fun q : γ => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hMk : IsPolyTime (fun q : γ => q.1.1.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hEx : IsPolyTime (fun q : γ => q.1.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hMIdx : IsPolyTime (fun q : γ => q.1.1.1.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_snd) isPolyTime_fst) isPolyTime_fst
  have hS : IsPolyTime (fun q : γ => q.1.1.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_snd) isPolyTime_fst) isPolyTime_fst
  have hR10 : IsPolyTime (fun q : γ => q.1.1.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_snd) isPolyTime_fst) isPolyTime_snd
  have hCh : IsPolyTime (fun q : γ => q.1.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp hSt isPolyTime_fst) isPolyTime_fst
  have hW : IsPolyTime (fun q : γ => q.1.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp hSt isPolyTime_fst) isPolyTime_snd
  have hCnt : IsPolyTime (fun q : γ => q.1.2.2) := isPolyTime_comp hSt isPolyTime_snd
  have hWTot : IsPolyTime (fun q : γ =>
      (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then q.1.2.1.2[i]?.getD 0 else (0 : ℕ))).sum) :=
    isPolyTime_comp (g := List.sum)
      (isPolyTime_mapCtx hMIdx
        (isPolyTime_ite
          (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst hEx) isPolyTime_snd
            (isPolyTime_listGetD ([], false))) isPolyTime_snd)
          (combineP (isPolyTime_comp isPolyTime_fst hW) isPolyTime_snd (isPolyTime_listGetD 0))
          (isPolyTime_const 0)))
      isPolyTime_listSum
  have hNCard : IsPolyTime (fun q : γ =>
      countBool (q.1.1.1.2.1.1.map (fun i =>
        !(q.1.1.1.1.2[i]?.getD ([], false)).2 && q.1.1.1.1.1.2[i]?.getD false))) :=
    isPolyTime_comp (g := countBool)
      (isPolyTime_mapCtx hMIdx
        (combineP
          (isPolyTime_comp
            (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst hEx) isPolyTime_snd
              (isPolyTime_listGetD ([], false))) isPolyTime_snd)
            isPolyTime_not)
          (combineP (isPolyTime_comp isPolyTime_fst hMk) isPolyTime_snd (isPolyTime_listGetD false))
          isPolyTime_and))
      isPolyTime_countBool
  have hMVec : IsPolyTime (fun q : γ =>
      let wTot : ℕ := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then q.1.2.1.2[i]?.getD 0 else 0)).sum
      (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then
          (q.1.2.1.2[i]?.getD 0 * q.1.1.2.1.2) / wTot + 1
        else 1)).flatMap encNat) :=
    isPolyTime_flatMapCtx
      (isPolyTime_mapCtx hMIdx
        (isPolyTime_ite
          (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst hEx) isPolyTime_snd
            (isPolyTime_listGetD ([], false))) isPolyTime_snd)
          (combineP
            (combineP
              (combineP
                (combineP (isPolyTime_comp isPolyTime_fst hW) isPolyTime_snd (isPolyTime_listGetD 0))
                (isPolyTime_comp isPolyTime_fst hR10) isPolyTime_mulNat)
              (isPolyTime_comp isPolyTime_fst hWTot) isPolyTime_divNat)
            (isPolyTime_const 1) isPolyTime_addNat)
          (isPolyTime_const 1)))
      (isPolyTime_comp isPolyTime_snd isPolyTime_encNat)
  have hCands : IsPolyTime (fun q : γ =>
      let wTot : ℕ := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then q.1.2.1.2[i]?.getD 0 else 0)).sum
      let mVecWord := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then
          (q.1.2.1.2[i]?.getD 0 * q.1.1.2.1.2) / wTot + 1
        else 1)).flatMap encNat
      buildCands U q.1.1 mVecWord) :=
    combineP hCtx hMVec (isPolyTime_buildCands hU)
  have hSCtx : IsPolyTime (fun q : γ =>
      let wTot : ℕ := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then q.1.2.1.2[i]?.getD 0 else 0)).sum
      let nCard := countBool (q.1.1.1.2.1.1.map (fun i =>
        !(q.1.1.1.1.2[i]?.getD ([], false)).2 && q.1.1.1.1.1.2[i]?.getD false))
      ((((q.1.1.1.1.2, q.1.1.1.1.1.2), (q.1.1.1.2.1.1, q.1.2.1.2)), (wTot, nCard)) : ScoreCtx)) :=
    isPolyTime_pair
      (isPolyTime_pair (isPolyTime_pair hEx hMk) (isPolyTime_pair hMIdx hW))
      (isPolyTime_pair hWTot hNCard)
  have hScored : IsPolyTime (fun q : γ =>
      let wTot : ℕ := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then q.1.2.1.2[i]?.getD 0 else 0)).sum
      let nCard := countBool (q.1.1.1.2.1.1.map (fun i =>
        !(q.1.1.1.1.2[i]?.getD ([], false)).2 && q.1.1.1.1.1.2[i]?.getD false))
      let mVecWord := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then
          (q.1.2.1.2[i]?.getD 0 * q.1.1.2.1.2) / wTot + 1
        else 1)).flatMap encNat
      (buildCands U q.1.1 mVecWord).map (fun c =>
        (c, scoreCand V q.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.2.1.2 wTot nCard c))) :=
    isPolyTime_mapCtx hCands
      (isPolyTime_pair isPolyTime_snd
        (combineP (isPolyTime_comp isPolyTime_fst hSCtx) isPolyTime_snd (isPolyTime_scoreCand hV)))
  have hBest : IsPolyTime (fun q : γ =>
      let wTot : ℕ := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then q.1.2.1.2[i]?.getD 0 else 0)).sum
      let nCard := countBool (q.1.1.1.2.1.1.map (fun i =>
        !(q.1.1.1.1.2[i]?.getD ([], false)).2 && q.1.1.1.1.1.2[i]?.getD false))
      let mVecWord := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then
          (q.1.2.1.2[i]?.getD 0 * q.1.1.2.1.2) / wTot + 1
        else 1)).flatMap encNat
      pickBest ((buildCands U q.1.1 mVecWord).map (fun c =>
        (c, scoreCand V q.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.2.1.2 wTot nCard c)))) :=
    isPolyTime_comp (g := pickBest) hScored isPolyTime_pickBest
  have hBestPreds : IsPolyTime (fun q : γ =>
      let wTot : ℕ := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then q.1.2.1.2[i]?.getD 0 else 0)).sum
      let nCard := countBool (q.1.1.1.2.1.1.map (fun i =>
        !(q.1.1.1.1.2[i]?.getD ([], false)).2 && q.1.1.1.1.1.2[i]?.getD false))
      let mVecWord := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then
          (q.1.2.1.2[i]?.getD 0 * q.1.1.2.1.2) / wTot + 1
        else 1)).flatMap encNat
      let best := pickBest ((buildCands U q.1.1 mVecWord).map (fun c =>
        (c, scoreCand V q.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.2.1.2 wTot nCard c)))
      q.1.1.1.1.2.map (fun ex => evalCandRaw V best ex.1)) :=
    isPolyTime_mapCtx hEx
      (isPolyTime_comp
        (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hBest) (isPolyTime_comp isPolyTime_snd isPolyTime_fst))
        (isPolyTime_evalCandRaw hV))
  have hW' : IsPolyTime (fun q : γ =>
      let wTot : ℕ := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then q.1.2.1.2[i]?.getD 0 else 0)).sum
      let nCard := countBool (q.1.1.1.2.1.1.map (fun i =>
        !(q.1.1.1.1.2[i]?.getD ([], false)).2 && q.1.1.1.1.1.2[i]?.getD false))
      let mVecWord := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then
          (q.1.2.1.2[i]?.getD 0 * q.1.1.2.1.2) / wTot + 1
        else 1)).flatMap encNat
      let best := pickBest ((buildCands U q.1.1 mVecWord).map (fun c =>
        (c, scoreCand V q.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.2.1.2 wTot nCard c)))
      let bestPreds := q.1.1.1.1.2.map (fun ex => evalCandRaw V best ex.1)
      q.1.1.1.2.1.1.map (fun i =>
        (q.1.2.1.2[i]?.getD 0) * (if bestPreds[i]?.getD false then q.1.1.2.1.1 + 1 else q.1.1.2.1.1))) :=
    isPolyTime_mapCtx hMIdx
      (combineP
        (combineP (isPolyTime_comp isPolyTime_fst hW) isPolyTime_snd (isPolyTime_listGetD 0))
        (isPolyTime_ite
          (combineP (isPolyTime_comp isPolyTime_fst hBestPreds) isPolyTime_snd (isPolyTime_listGetD false))
          (combineP (isPolyTime_comp isPolyTime_fst hS) (isPolyTime_const 1) isPolyTime_addNat)
          (isPolyTime_comp isPolyTime_fst hS))
        isPolyTime_mulNat)
  have hCnt' : IsPolyTime (fun q : γ =>
      let wTot : ℕ := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then q.1.2.1.2[i]?.getD 0 else 0)).sum
      let nCard := countBool (q.1.1.1.2.1.1.map (fun i =>
        !(q.1.1.1.1.2[i]?.getD ([], false)).2 && q.1.1.1.1.1.2[i]?.getD false))
      let mVecWord := (q.1.1.1.2.1.1.map (fun i =>
        if (q.1.1.1.1.2[i]?.getD ([], false)).2 then
          (q.1.2.1.2[i]?.getD 0 * q.1.1.2.1.2) / wTot + 1
        else 1)).flatMap encNat
      let best := pickBest ((buildCands U q.1.1 mVecWord).map (fun c =>
        (c, scoreCand V q.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.2.1.2 wTot nCard c)))
      let bestPreds := q.1.1.1.1.2.map (fun ex => evalCandRaw V best ex.1)
      q.1.1.1.2.1.1.map (fun i =>
        (q.1.2.2[i]?.getD 0) + (if bestPreds[i]?.getD false then 1 else 0))) :=
    isPolyTime_mapCtx hMIdx
      (combineP
        (combineP (isPolyTime_comp isPolyTime_fst hCnt) isPolyTime_snd (isPolyTime_listGetD 0))
        (isPolyTime_ite
          (combineP (isPolyTime_comp isPolyTime_fst hBestPreds) isPolyTime_snd (isPolyTime_listGetD false))
          (isPolyTime_const 1) (isPolyTime_const 0))
        isPolyTime_addNat)
  exact isPolyTime_pair
    (isPolyTime_pair (combineP hCh (isPolyTime_comp hBest isPolyTime_singleton) isPolyTime_append) hW')
    hCnt'

lemma bitEncode_cand_bound_of_buildCands (U : List Bool → List Bool) (ctx : BoostCtx)
    (mVecWord : List Bool) (c : Cand) (hc : c = defaultCand ∨ c ∈ buildCands U ctx mVecWord) :
    (bitEncode c).length ≤ 20 * (bitEncode ctx).length + 30 := by
  set N := (bitEncode ctx).length
  have hExB : (bitEncode ctx.1.1.2).length ≤ N :=
    le_trans (bitEncode_snd_le ctx.1.1) (le_trans (bitEncode_fst_le ctx.1) (bitEncode_fst_le ctx))
  have hNIdxB : (bitEncode ctx.1.2.1.2).length ≤ N :=
    le_trans (bitEncode_snd_le ctx.1.2.1) (le_trans (bitEncode_fst_le ctx.1.2)
      (le_trans (bitEncode_snd_le ctx.1) (bitEncode_fst_le ctx)))
  have hSIdxB : (bitEncode ctx.1.2.2.1).length ≤ N :=
    le_trans (bitEncode_fst_le ctx.1.2.2) (le_trans (bitEncode_snd_le ctx.1.2)
      (le_trans (bitEncode_snd_le ctx.1) (bitEncode_fst_le ctx)))
  have h0len : (bitEncode (0 : ℕ)).length = 0 := rfl
  have h1len : (bitEncode (1 : ℕ)).length = 1 := by decide
  have h2len : (bitEncode (2 : ℕ)).length = 2 := by decide
  have hNilLen : (bitEncode ([] : List Bool)).length = 0 := rfl
  have hZeroTrip : (bitEncode (((0 : ℕ), (0 : ℕ)), (0 : ℕ))).length = 3 := by
    rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len, h0len]
  rcases hc with rfl | hmem
  · unfold defaultCand
    rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len,
      h0len, FPBridge.bitEncode_bool_len, hNilLen, hZeroTrip]
    omega
  · unfold buildCands at hmem
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (⟨ex, hex, hEq⟩ | ⟨j, hj, k, hk, l, hl, hEq⟩) | ⟨y, _, hEq⟩
    · have hexLen : (bitEncode ex.1).length ≤ N :=
        le_trans (bitEncode_fst_le ex) (le_trans (elem_bitEncode_le_list_bitEncode hex) hExB)
      rcases hEq with rfl | rfl <;>
        (rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len,
          h0len, FPBridge.bitEncode_bool_len, hZeroTrip]; omega)
    · have hjLen : (bitEncode j).length ≤ N := le_trans (elem_bitEncode_le_list_bitEncode hj) hNIdxB
      have hkLen : (bitEncode k).length ≤ N := le_trans (elem_bitEncode_le_list_bitEncode hk) hNIdxB
      have hlLen : (bitEncode l).length ≤ N := le_trans (elem_bitEncode_le_list_bitEncode hl) hNIdxB
      rcases hEq with rfl | rfl <;>
        (rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len,
          FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len, h1len, FPBridge.bitEncode_bool_len,
          hNilLen]; omega)
    · have huLen : (bitEncode (sliceList (U (tuple [ctx.1.1.1.1, ctx.1.1.1.2, mVecWord, y])) 0 ctx.1.2.2.1)).length ≤ 3 * N := by
        rw [FPBridge.bitEncode_listBool_len, sliceList_length]
        have h1 := bitEncode_list_length_le ctx.1.2.2.1
        omega
      rcases hEq with rfl | rfl <;>
        (rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len,
          h2len, FPBridge.bitEncode_bool_len, hZeroTrip]; omega)

lemma boostFold_bound (U V : List Bool → List Bool) :
    let Pbound : Polynomial ℕ := Polynomial.C 300 * (Polynomial.X + Polynomial.C 2) ^ 3
    ∀ (ctx : BoostCtx) (done rem : List ℕ),
      (bitEncode (done.foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx))).length ≤
        Pbound.eval (bitEncode (ctx, done ++ rem)).length := by
  intro Pbound ctx done rem
  set N := (bitEncode (ctx, done ++ rem)).length
  have hCtxLe : (bitEncode ctx).length ≤ N := bitEncode_fst_le (ctx, done ++ rem)
  have hDoneLe : done.length ≤ N := by
    have h1 := bitEncode_list_length_le (done ++ rem)
    rw [List.length_append] at h1
    have h2 := bitEncode_snd_le (ctx, done ++ rem)
    dsimp only at h2; omega
  have hMIdxLe : ctx.1.2.1.1.length ≤ N := by
    have h1 := bitEncode_list_length_le ctx.1.2.1.1
    have h2 : (bitEncode ctx.1.2.1.1).length ≤ (bitEncode ctx).length :=
      le_trans (bitEncode_fst_le ctx.1.2.1) (le_trans (bitEncode_fst_le ctx.1.2)
        (le_trans (bitEncode_snd_le ctx.1) (bitEncode_fst_le ctx)))
    omega
  have hSBitLe : (bitEncode ctx.2.1.1).length ≤ N :=
    le_trans (bitEncode_fst_le ctx.2.1) (le_trans (bitEncode_fst_le ctx.2)
      (le_trans (bitEncode_snd_le ctx) hCtxLe))
  have hInv : ∀ (pref : List ℕ),
      let st := pref.foldl (fun s _ => boostStep U V ctx s) (initBoostState ctx)
      st.1.1.length = pref.length ∧
      (∀ c ∈ st.1.1, (bitEncode c).length ≤ 20 * N + 30) ∧
      st.1.2.length = ctx.1.2.1.1.length ∧
      (∀ w ∈ st.1.2, w ≤ (ctx.2.1.1 + 1) ^ pref.length) ∧
      st.2.length = ctx.1.2.1.1.length ∧
      (∀ k ∈ st.2, k ≤ pref.length) := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
      simp only [List.foldl_nil, initBoostState, List.length_nil, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.length_map, List.mem_map, pow_zero, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, le_refl, true_and]
    | append_singleton pref x ih =>
      obtain ⟨hCL, hCB, hWL, hWB, hKL, hKB⟩ := ih
      set st0 := pref.foldl (fun s _ => boostStep U V ctx s) (initBoostState ctx)
      have hFold : (pref ++ [x]).foldl (fun s _ => boostStep U V ctx s) (initBoostState ctx) =
          boostStep U V ctx st0 := by simp [st0]
      rw [hFold]
      dsimp only [boostStep]
      refine ⟨by simp [hCL], ?_, by simp, ?_, by simp, ?_⟩
      · intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc1 | rfl
        · exact hCB c hc1
        · set mVec := (ctx.1.2.1.1.map (fun i =>
            if (ctx.1.1.2[i]?.getD ([], false)).2 then
              (st0.1.2[i]?.getD 0 * ctx.2.1.2) /
                (ctx.1.2.1.1.map (fun j => if (ctx.1.1.2[j]?.getD ([], false)).2 then st0.1.2[j]?.getD 0 else 0)).sum + 1
            else 1)).flatMap encNat
          set scored := (buildCands U ctx mVec).map (fun c =>
            (c, scoreCand V ctx.1.1.2 ctx.1.1.1.2 ctx.1.2.1.1 st0.1.2
              (ctx.1.2.1.1.map (fun j => if (ctx.1.1.2[j]?.getD ([], false)).2 then st0.1.2[j]?.getD 0 else 0)).sum
              (countBool (ctx.1.2.1.1.map (fun j => !(ctx.1.1.2[j]?.getD ([], false)).2 && ctx.1.1.1.2[j]?.getD false))) c))
          have hmem : pickBest scored = defaultCand ∨ pickBest scored ∈ buildCands U ctx mVec := by
            unfold pickBest
            rcases foldl_pickBest_init_or_mem scored (scored.headD (defaultCand, 0)) with h0 | h1
            · rw [h0]
              cases hs : scored with
              | nil => left; rfl
              | cons a as =>
                right
                have ha : a ∈ scored := by rw [hs]; exact List.mem_cons_self ..
                simp only [scored, List.mem_map] at ha
                obtain ⟨c0, hc0, rfl⟩ := ha
                exact hc0
            · simp only [scored, List.mem_map] at h1
              obtain ⟨c0, hc0, hEq⟩ := h1
              right; rw [← hEq]; exact hc0
          exact le_trans (bitEncode_cand_bound_of_buildCands U ctx mVec _ hmem) (by omega)
      · intro w hw
        simp only [List.mem_map] at hw
        obtain ⟨i, _, rfl⟩ := hw
        have hw0 : st0.1.2[i]?.getD 0 ≤ (ctx.2.1.1 + 1) ^ pref.length := by
          cases hg : st0.1.2[i]? with
          | none => simp
          | some v =>
            simp only [Option.getD_some]
            exact hWB v (List.mem_of_getElem? hg)
        have hf : ∀ b : Bool, (if b then ctx.2.1.1 + 1 else ctx.2.1.1) ≤ ctx.2.1.1 + 1 := fun b => by cases b <;> simp
        rw [List.length_append, List.length_singleton, pow_succ]
        exact Nat.mul_le_mul hw0 (hf _)
      · intro k hk
        simp only [List.mem_map] at hk
        obtain ⟨i, _, rfl⟩ := hk
        have hk0 : st0.2[i]?.getD 0 ≤ pref.length := by
          cases hg : st0.2[i]? with
          | none => simp
          | some v =>
            simp only [Option.getD_some]
            exact hKB v (List.mem_of_getElem? hg)
        rw [List.length_append, List.length_singleton]
        split_ifs <;> omega
  obtain ⟨hCL, hCB, hWL, hWB, hKL, hKB⟩ := hInv done
  set st := done.foldl (fun s _ => boostStep U V ctx s) (initBoostState ctx)
  have hChBit : (bitEncode st.1.1).length ≤ (40 * N + 61) * N := by
    have h1 := bitEncode_list_len_le st.1.1 (20 * N + 30) hCB
    have h2 : 2 * (20 * N + 30) + 1 = 40 * N + 61 := by omega
    rw [h2] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (by omega))
  have hWBitElem : ∀ w ∈ st.1.2, (bitEncode w).length ≤ N * (N + 1) + 1 := by
    intro w hw
    have hle := hWB w hw
    rw [bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    have hs : ctx.2.1.1 + 1 < 2 ^ ((encodeNat ctx.2.1.1).length + 1) := by
      have h := ofBitsLE_lt_two_pow (encodeNat ctx.2.1.1)
      rw [ofBitsLE_encodeNat] at h
      have h1 : 1 ≤ 2 ^ (encodeNat ctx.2.1.1).length := Nat.one_le_pow _ _ (by decide)
      rw [Nat.pow_succ]; omega
    have hpow : (ctx.2.1.1 + 1) ^ done.length ≤ 2 ^ (done.length * ((encodeNat ctx.2.1.1).length + 1)) := by
      calc (ctx.2.1.1 + 1) ^ done.length
          ≤ (2 ^ ((encodeNat ctx.2.1.1).length + 1)) ^ done.length := Nat.pow_le_pow_left (le_of_lt hs) _
        _ = 2 ^ (((encodeNat ctx.2.1.1).length + 1) * done.length) := (Nat.pow_mul ..).symm
        _ = 2 ^ (done.length * ((encodeNat ctx.2.1.1).length + 1)) := by rw [Nat.mul_comm]
    have hexp : done.length * ((encodeNat ctx.2.1.1).length + 1) ≤ N * (N + 1) := by
      have hsb : (encodeNat ctx.2.1.1).length ≤ N := hSBitLe
      exact Nat.mul_le_mul hDoneLe (by omega)
    have hpow2 : 2 ^ (done.length * ((encodeNat ctx.2.1.1).length + 1)) ≤ 2 ^ (N * (N + 1)) :=
      Nat.pow_le_pow_right (by decide) hexp
    have hlt : 2 ^ (N * (N + 1)) < 2 ^ (N * (N + 1) + 1) := by
      rw [Nat.pow_succ]
      have : 1 ≤ 2 ^ (N * (N + 1)) := Nat.one_le_pow _ _ (by decide)
      omega
    omega
  have hWBit : (bitEncode st.1.2).length ≤ (2 * (N * (N + 1) + 1) + 1) * N := by
    have h1 := bitEncode_list_len_le st.1.2 (N * (N + 1) + 1) hWBitElem
    exact le_trans h1 (Nat.mul_le_mul_left _ (by omega))
  have hKBit : (bitEncode st.2).length ≤ (2 * N + 1) * N := by
    have h1 := bitEncode_list_len_le st.2 N (fun k hk => le_trans (bitEncode_nat_len_le k) (le_trans (hKB k hk) hDoneLe))
    exact le_trans h1 (Nat.mul_le_mul_left _ (by omega))
  have hStBit : (bitEncode st).length =
      2 * (2 * (bitEncode st.1.1).length + 1 + (bitEncode st.1.2).length) + 1 + (bitEncode st.2).length := by
    rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len]
  have hEvalP : Pbound.eval N = 300 * (N + 2) ^ 3 := by
    dsimp only [Pbound]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
  change (bitEncode st).length ≤ Pbound.eval N
  rw [hStBit, hEvalP]
  nlinarith

def runBoost (U V : List Bool → List Bool) (ctx : BoostCtx) : List Bool :=
  let sIdx := ctx.1.2.2.1
  let s4Idx := ctx.1.2.2.2
  let mIdx := ctx.1.2.1.1
  let examples := ctx.1.1.2
  let stFinal := s4Idx.foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
  let chosen := stFinal.1.1
  let counts := stFinal.2
  let M := listMax (mIdx.map (fun i =>
    if (examples[i]?.getD ([], false)).2 then counts[i]?.getD 0 else 0))
  encUnaryPad s4Idx M ++ chosen.flatMap (encCand sIdx)

lemma isPolyTime_runBoost {U V : List Bool → List Bool} (hU : IsPolyTime U) (hV : IsPolyTime V) :
    IsPolyTime (runBoost U V) := by
  let Pbound : Polynomial ℕ := Polynomial.C 300 * (Polynomial.X + Polynomial.C 2) ^ 3
  have hFoldPair : IsPolyTime (fun p : BoostCtx × List ℕ =>
      p.2.foldl (fun st _ => boostStep U V p.1 st) (initBoostState p.1)) :=
    isPolyTime_foldlCtx isPolyTime_initBoostState (isPolyTime_boostStep hU hV) Pbound (boostFold_bound U V)
  have hSIdx : IsPolyTime (fun ctx : BoostCtx => ctx.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hS4Idx : IsPolyTime (fun ctx : BoostCtx => ctx.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have hMIdx : IsPolyTime (fun ctx : BoostCtx => ctx.1.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst) isPolyTime_fst
  have hEx : IsPolyTime (fun ctx : BoostCtx => ctx.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
  have hSt : IsPolyTime (fun ctx : BoostCtx =>
      ctx.1.2.2.2.foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)) :=
    combineP isPolyTime_id hS4Idx hFoldPair
  have hCh : IsPolyTime (fun ctx : BoostCtx =>
      (ctx.1.2.2.2.foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)).1.1) :=
    isPolyTime_comp (isPolyTime_comp hSt isPolyTime_fst) isPolyTime_fst
  have hCnt : IsPolyTime (fun ctx : BoostCtx =>
      (ctx.1.2.2.2.foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)).2) :=
    isPolyTime_comp hSt isPolyTime_snd
  have hM : IsPolyTime (fun ctx : BoostCtx =>
      let counts := (ctx.1.2.2.2.foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)).2
      listMax (ctx.1.2.1.1.map (fun i =>
        if (ctx.1.1.2[i]?.getD ([], false)).2 then counts[i]?.getD 0 else 0))) :=
    isPolyTime_comp (g := listMax)
      (isPolyTime_mapCtx hMIdx
        (isPolyTime_ite
          (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst hEx) isPolyTime_snd
            (isPolyTime_listGetD ([], false))) isPolyTime_snd)
          (combineP (isPolyTime_comp isPolyTime_fst hCnt) isPolyTime_snd (isPolyTime_listGetD 0))
          (isPolyTime_const 0)))
      isPolyTime_listMax
  have hLeft : IsPolyTime (fun ctx : BoostCtx =>
      let counts := (ctx.1.2.2.2.foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)).2
      let M := listMax (ctx.1.2.1.1.map (fun i =>
        if (ctx.1.1.2[i]?.getD ([], false)).2 then counts[i]?.getD 0 else 0))
      encUnaryPad ctx.1.2.2.2 M) :=
    combineP hS4Idx hM isPolyTime_encUnaryPad
  have hRight : IsPolyTime (fun ctx : BoostCtx =>
      (ctx.1.2.2.2.foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)).1.1.flatMap
        (encCand ctx.1.2.2.1)) :=
    isPolyTime_flatMapCtx hCh
      (combineP (isPolyTime_comp isPolyTime_fst hSIdx) isPolyTime_snd isPolyTime_encCand)
  unfold runBoost
  exact combineP hLeft hRight isPolyTime_append

def parseBoostInput (A b : ℕ) (w : List Bool) : BoostCtx :=
  let p0 := unframe w
  let trainNB := p0.1
  let p0r := unframe p0.2
  let mask := p0r.1
  let coins := (unframe p0r.2).1
  let q0 := unframe trainNB
  let params := q0.1
  let rows := (unframe q0.2).1
  let nUnary := (unframe params).1
  let n := nUnary.length
  let r := findRoot9 mask mask.length
  let s := findRoot6 mask r
  let r3 := r * r * r
  let r6 := r3 * r3
  let r9 := r6 * r3
  let r10 := r9 * r
  let s2 := s * s
  let s4 := s2 * s2
  let mIdx := filterRange mask r9
  let nIdx := List.range n
  let sIdx := filterRange mask s
  let s4Idx := filterRange mask s4
  let examples := mIdx.map (fun i =>
    (sliceList rows (i * (n + 1)) nIdx, rows[i * (n + 1) + n]?.getD false))
  let seedLen := polyBound A b r
  let seedIdx := filterRange coins seedLen
  let numSeeds := r * (r10 + 2)
  let seeds := (filterRange coins numSeeds).map (fun j => sliceList coins (j * seedLen) seedIdx)
  ((((trainNB, mask), examples), ((mIdx, nIdx), (sIdx, s4Idx))), ((s, r10), seeds))

lemma isPolyTime_parseBoostInput (A b : ℕ) : IsPolyTime (parseBoostInput A b) := by
  have hP0 : IsPolyTime (fun w : List Bool => unframe w) := isPolyTime_unframe
  have hTr : IsPolyTime (fun w : List Bool => (unframe w).1) := isPolyTime_comp hP0 isPolyTime_fst
  have hP0r : IsPolyTime (fun w : List Bool => unframe (unframe w).2) :=
    isPolyTime_comp (isPolyTime_comp hP0 isPolyTime_snd) isPolyTime_unframe
  have hMk : IsPolyTime (fun w : List Bool => (unframe (unframe w).2).1) :=
    isPolyTime_comp hP0r isPolyTime_fst
  have hCoins : IsPolyTime (fun w : List Bool => (unframe (unframe (unframe w).2).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hP0r isPolyTime_snd) isPolyTime_unframe) isPolyTime_fst
  have hQ0 : IsPolyTime (fun w : List Bool => unframe (unframe w).1) :=
    isPolyTime_comp hTr isPolyTime_unframe
  have hParams : IsPolyTime (fun w : List Bool => (unframe (unframe w).1).1) :=
    isPolyTime_comp hQ0 isPolyTime_fst
  have hRows : IsPolyTime (fun w : List Bool => (unframe (unframe (unframe w).1).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hQ0 isPolyTime_snd) isPolyTime_unframe) isPolyTime_fst
  have hNU : IsPolyTime (fun w : List Bool => (unframe (unframe (unframe w).1).1).1) :=
    isPolyTime_comp (isPolyTime_comp hParams isPolyTime_unframe) isPolyTime_fst
  have hN : IsPolyTime (fun w : List Bool => (unframe (unframe (unframe w).1).1).1.length) :=
    isPolyTime_comp hNU isPolyTime_listLength
  have hR : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; findRoot9 mask mask.length) :=
    combineP hMk (isPolyTime_comp hMk isPolyTime_listLength) isPolyTime_findRoot9
  have hS : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; findRoot6 mask (findRoot9 mask mask.length)) :=
    combineP hMk hR isPolyTime_findRoot6
  have hR3 : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; let r := findRoot9 mask mask.length; r * r * r) :=
    combineP (combineP hR hR isPolyTime_mulNat) hR isPolyTime_mulNat
  have hR6 : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; let r := findRoot9 mask mask.length
      (r * r * r) * (r * r * r)) :=
    combineP hR3 hR3 isPolyTime_mulNat
  have hR9 : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; let r := findRoot9 mask mask.length
      ((r * r * r) * (r * r * r)) * (r * r * r)) :=
    combineP hR6 hR3 isPolyTime_mulNat
  have hR10 : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; let r := findRoot9 mask mask.length
      (((r * r * r) * (r * r * r)) * (r * r * r)) * r) :=
    combineP hR9 hR isPolyTime_mulNat
  have hS2 : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; let s := findRoot6 mask (findRoot9 mask mask.length); s * s) :=
    combineP hS hS isPolyTime_mulNat
  have hS4 : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; let s := findRoot6 mask (findRoot9 mask mask.length)
      (s * s) * (s * s)) :=
    combineP hS2 hS2 isPolyTime_mulNat
  have hMIdx : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; let r := findRoot9 mask mask.length
      filterRange mask (((r * r * r) * (r * r * r)) * (r * r * r))) :=
    combineP hMk hR9 isPolyTime_filterRange
  have hNIdx : IsPolyTime (fun w : List Bool =>
      List.range (unframe (unframe (unframe w).1).1).1.length) :=
    isPolyTime_comp (f := fun w : List Bool => (unframe (unframe (unframe w).1).1).1)
      (g := fun xs : List Bool => List.range xs.length) hNU isPolyTime_listIndices
  have hSIdx : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1
      filterRange mask (findRoot6 mask (findRoot9 mask mask.length))) :=
    combineP hMk hS isPolyTime_filterRange
  have hS4Idx : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; let s := findRoot6 mask (findRoot9 mask mask.length)
      filterRange mask ((s * s) * (s * s))) :=
    combineP hMk hS4 isPolyTime_filterRange
  have hEx : IsPolyTime (fun w : List Bool =>
      let rows := (unframe (unframe (unframe w).1).2).1
      let n := (unframe (unframe (unframe w).1).1).1.length
      let mask := (unframe (unframe w).2).1
      let r := findRoot9 mask mask.length
      let mIdx := filterRange mask (((r * r * r) * (r * r * r)) * (r * r * r))
      let nIdx := List.range n
      mIdx.map (fun i => (sliceList rows (i * (n + 1)) nIdx, rows[i * (n + 1) + n]?.getD false))) := by
    have hPos : IsPolyTime (fun q : List Bool × ℕ =>
        q.2 * ((unframe (unframe (unframe q.1).1).1).1.length + 1)) :=
      combineP isPolyTime_snd
        (combineP (isPolyTime_comp isPolyTime_fst hN) (isPolyTime_const 1) isPolyTime_addNat)
        isPolyTime_mulNat
    exact isPolyTime_mapCtx hMIdx
      (isPolyTime_pair
        (combineP (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hRows) hPos)
          (isPolyTime_comp isPolyTime_fst hNIdx) isPolyTime_sliceList)
        (combineP (isPolyTime_comp isPolyTime_fst hRows)
          (combineP hPos (isPolyTime_comp isPolyTime_fst hN) isPolyTime_addNat)
          (isPolyTime_listGetD false)))
  have hSeedLen : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1
      polyBound A b (findRoot9 mask mask.length)) :=
    isPolyTime_comp (g := fun r => polyBound A b r) hR (isPolyTime_polyBoundNat A b)
  have hSeedIdx : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1
      let coins := (unframe (unframe (unframe w).2).2).1
      filterRange coins (polyBound A b (findRoot9 mask mask.length))) :=
    combineP hCoins hSeedLen isPolyTime_filterRange
  have hNumSeeds : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1; let r := findRoot9 mask mask.length
      let r10 := (((r * r * r) * (r * r * r)) * (r * r * r)) * r
      r * (r10 + 2)) :=
    combineP hR (combineP hR10 (isPolyTime_const 2) isPolyTime_addNat) isPolyTime_mulNat
  have hSeeds : IsPolyTime (fun w : List Bool =>
      let mask := (unframe (unframe w).2).1
      let coins := (unframe (unframe (unframe w).2).2).1
      let r := findRoot9 mask mask.length
      let r10 := (((r * r * r) * (r * r * r)) * (r * r * r)) * r
      let seedLen := polyBound A b r
      let seedIdx := filterRange coins seedLen
      (filterRange coins (r * (r10 + 2))).map (fun j => sliceList coins (j * seedLen) seedIdx)) :=
    isPolyTime_mapCtx (combineP hCoins hNumSeeds isPolyTime_filterRange)
      (combineP
        (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hCoins)
          (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst hSeedLen) isPolyTime_mulNat))
        (isPolyTime_comp isPolyTime_fst hSeedIdx)
        isPolyTime_sliceList)
  exact isPolyTime_pair
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hTr hMk) hEx)
      (isPolyTime_pair (isPolyTime_pair hMIdx hNIdx) (isPolyTime_pair hSIdx hS4Idx)))
    (isPolyTime_pair (isPolyTime_pair hS hR10) hSeeds)

def boostF (U V : List Bool → List Bool) (A b : ℕ) (w : List Bool) : List Bool :=
  runBoost U V (parseBoostInput A b w)

lemma isPolyTime_boostF {U V : List Bool → List Bool} (hU : IsPolyTime U) (hV : IsPolyTime V)
    (A b : ℕ) : IsPolyTime (boostF U V A b) :=
  isPolyTime_comp (f := parseBoostInput A b) (g := runBoost U V)
    (isPolyTime_parseBoostInput A b) (isPolyTime_runBoost hU hV)

end OMA.TwoHalfH1R1H2.Boost

/-! ## Part 4: Semantic Correctness and Final Proof `OMA.solution` -/

namespace OMA.TwoHalfH1R1H2.Sem

open Finset
open OMA.TwoHalfH1R1H2.PT OMA.TwoHalfH1R1H2.PT.BitstringEncoding
open OMA.TwoHalfH1R1H2.PT.ComplexityTheory OMA.TwoHalfH1R1H2.PT.PolyTimeLib OMA.TwoHalfH1R1H2.PT.PolyTimeRatLib
open OMA.TwoHalfH1R1H2.PolyBridge OMA.TwoHalfH1R1H2.FPBridge OMA.TwoHalfH1R1H2.Helpers
open OMA.TwoHalfH1R1H2.Boost
open OMA.S_g_learn_two_halfspaces_distribution_free

/-! ### Arithmetic, Root, List, and `pickBest` Lemmas -/

lemma headD_eq_head?_getD {α : Type*} (l : List α) (d : α) :
    l.headD d = l.head?.getD d := by
  cases l <;> rfl

lemma exists_sixth_root (r : ℕ) : ∃ s : ℕ, s ^ 6 ≤ r ∧ r < (s + 1) ^ 6 := by
  induction r with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ r ih =>
    obtain ⟨s, hs1, hs2⟩ := ih
    by_cases h : (s + 1) ^ 6 ≤ r + 1
    · refine ⟨s + 1, h, ?_⟩
      have hinc : (s + 1) ^ 6 < (s + 1 + 1) ^ 6 := Nat.pow_lt_pow_left (by omega) (by decide)
      omega
    · exact ⟨s, by omega, by omega⟩

lemma findRoot6_spec (u : List Bool) (r s : ℕ)
    (h1 : s ^ 6 ≤ r) (h2 : r < (s + 1) ^ 6) (h3 : s ≤ u.length) :
    findRoot6 u r = s := by
  unfold findRoot6
  have hpow : ∀ c : ℕ, c * c * c * (c * c * c) = c ^ 6 := fun c => by ring
  have huniq : ∀ c : ℕ, (c ^ 6 ≤ r ∧ r < (c + 1) ^ 6) ↔ c = s := fun c => by
    constructor
    · rintro ⟨hc1, hc2⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (c + 1) ^ 6 ≤ s ^ 6 := Nat.pow_le_pow_left (by omega) 6
        omega
      · have : (s + 1) ^ 6 ≤ c ^ 6 := Nat.pow_le_pow_left (by omega) 6
        omega
    · rintro rfl; exact ⟨h1, h2⟩
  have hgen : ∀ (N : ℕ), s < N →
      (List.range N).flatMap (fun c =>
        let c3 := c * c * c
        let c6 := c3 * c3
        let c1 := c + 1
        let c13 := c1 * c1 * c1
        let c16 := c13 * c13
        if decide (c6 ≤ r) && decide (r < c16) then [c] else []) = [s] := by
    intro N
    induction N with
    | zero => intro h; omega
    | succ N ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      dsimp only
      have hcond : (decide (N * N * N * (N * N * N) ≤ r) &&
          decide (r < (N + 1) * (N + 1) * (N + 1) * ((N + 1) * (N + 1) * (N + 1)))) = true ↔ N = s := by
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hpow N, hpow (N + 1), huniq N]
      by_cases hlt : s < N
      · rw [ih hlt, if_neg (by rw [hcond]; omega), List.append_nil]
      · have hEq : s = N := by omega
        subst hEq
        rw [if_pos (hcond.mpr rfl)]
        have hEmpty : (List.range s).flatMap (fun c =>
            let c3 := c * c * c
            let c6 := c3 * c3
            let c1 := c + 1
            let c13 := c1 * c1 * c1
            let c16 := c13 * c13
            if decide (c6 ≤ r) && decide (r < c16) then [c] else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro c hc
          rw [List.mem_range] at hc
          dsimp only
          have hcc : (decide (c * c * c * (c * c * c) ≤ r) &&
              decide (r < (c + 1) * (c + 1) * (c + 1) * ((c + 1) * (c + 1) * (c + 1)))) = true ↔ c = s := by
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hpow c, hpow (c + 1), huniq c]
          rw [if_neg (by rw [hcc]; omega)]
        rw [hEmpty, List.nil_append]
  rw [hgen (false :: u).length (by simp; omega)]
  rfl

lemma encUnaryPad_length (idx : List ℕ) (k : ℕ) : (encUnaryPad idx k).length = idx.length :=
  List.length_map ..

lemma countBool_append (a b : List Bool) : countBool (a ++ b) = countBool a + countBool b := by
  simp [countBool, List.map_append, List.sum_append]

lemma countBool_encUnaryPad (m k : ℕ) (hk : k ≤ m) :
    countBool (encUnaryPad (List.range m) k) = k := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    unfold encUnaryPad at ih ⊢
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, countBool_append]
    by_cases hkm : k ≤ m
    · have hm : ¬ (m < k) := by omega
      rw [ih k hkm]; simp [countBool, hm]
    · have hEq : k = m + 1 := by omega
      subst hEq
      have hsub : (List.range m).map (fun i => decide (i < m + 1)) =
          (List.range m).map (fun i => decide (i < m)) := by
        apply List.map_congr_left
        intro i hi; rw [List.mem_range] at hi; simp [hi, show i < m + 1 by omega]
      rw [hsub, ih m le_rfl]
      simp [countBool]

lemma countBool_range_eq_card (p : ℕ → Bool) (k : ℕ) :
    countBool ((List.range k).map p) = ((Finset.range k).filter (fun j => p j = true)).card := by
  induction k with
  | zero => simp [countBool]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, countBool_append, ih,
      Finset.range_add_one, Finset.filter_insert]
    cases hp : p k
    · simp [countBool]
    · rw [if_pos rfl, Finset.card_insert_of_notMem (by simp)]
      simp [countBool]

lemma le_foldl_max_init (xs : List ℕ) (init : ℕ) : init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact le_refl _
  | cons a rest ih =>
    rw [List.foldl_cons]
    exact le_trans (le_max_left init a) (ih (max init a))

lemma le_foldl_max_of_mem {xs : List ℕ} {init x : ℕ} (hx : x ∈ xs) : x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons a rest ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right init x) (le_foldl_max_init rest (max init x))
    · exact ih hmem

lemma le_listMax_of_mem {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : x ≤ listMax xs :=
  le_foldl_max_of_mem hx

lemma listMax_le {xs : List ℕ} {b : ℕ} (h : ∀ x ∈ xs, x ≤ b) : listMax xs ≤ b := by
  rcases foldl_max_zero_or_mem xs 0 with h0 | hmem
  · unfold listMax; rw [h0]; exact Nat.zero_le b
  · exact h _ hmem

lemma listMax_eq_zero_or_mem (xs : List ℕ) : listMax xs = 0 ∨ listMax xs ∈ xs :=
  foldl_max_zero_or_mem xs 0

lemma foldl_pickBest_ge_init (xs : List (Cand × ℕ)) (init : Cand × ℕ) :
    init.2 ≤ (xs.foldl pickBestStep init).2 := by
  induction xs generalizing init with
  | nil => exact le_refl _
  | cons a rest ih =>
    rw [List.foldl_cons]
    have h1 : init.2 ≤ (pickBestStep init a).2 := by
      unfold pickBestStep; split_ifs with h
      · simp at h; omega
      · exact le_refl _
    exact le_trans h1 (ih (pickBestStep init a))

lemma foldl_pickBest_ge_mem {xs : List (Cand × ℕ)} {init q : Cand × ℕ} (hq : q ∈ xs) :
    q.2 ≤ (xs.foldl pickBestStep init).2 := by
  induction xs generalizing init with
  | nil => simp at hq
  | cons a rest ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hq with rfl | hmem
    · have h1 : q.2 ≤ (pickBestStep init q).2 := by
        unfold pickBestStep; split_ifs with h
        · exact le_refl _
        · simp at h; omega
      exact le_trans h1 (foldl_pickBest_ge_init rest (pickBestStep init q))
    · exact ih hmem

lemma pickBest_spec {xs : List (Cand × ℕ)} (hne : xs ≠ []) :
    ∃ p ∈ xs, p.1 = pickBest xs ∧ ∀ q ∈ xs, q.2 ≤ p.2 := by
  set res := xs.foldl pickBestStep (xs.headD (defaultCand, 0))
  have hmem : res ∈ xs := by
    rcases foldl_pickBest_init_or_mem xs (xs.headD (defaultCand, 0)) with h0 | h1
    · rw [show res = xs.headD (defaultCand, 0) from h0]
      cases xs with
      | nil => exact absurd rfl hne
      | cons a rest => exact List.mem_cons_self ..
    · exact h1
  exact ⟨res, hmem, rfl, fun q hq => foldl_pickBest_ge_mem hq⟩

lemma unframe_tuple3_full (a b c : List Bool) :
    let p0 := unframe (tuple [a, b, c])
    let p0r := unframe p0.2
    p0.1 = a ∧ p0r.1 = b ∧ (unframe p0r.2).1 = c := by
  have h1 : tuple [a, b, c] = frame a ++ (frame b ++ (frame c ++ [])) := by simp [tuple]
  dsimp only
  rw [h1, unframe_frame_append, unframe_frame_append, unframe_frame_append]
  exact ⟨rfl, rfl, rfl⟩

lemma sliceList_eq_of_getElem? (w target : List Bool) (start : ℕ)
    (h : ∀ t < target.length, w[start + t]?.getD false = target[t]?.getD false) :
    sliceList w start (List.range target.length) = target := by
  apply List.ext_getElem
  · simp [sliceList]
  · intro t ht1 ht2
    simp only [sliceList, List.getElem_map, List.getElem_range]
    have ht := h t ht2
    rw [List.getElem?_eq_getElem ht2, Option.getD_some] at ht
    exact ht

lemma sliceList_of_append_mid (pre mid suf : List Bool) :
    sliceList (pre ++ mid ++ suf) pre.length (List.range mid.length) = mid := by
  apply sliceList_eq_of_getElem?
  intro t ht
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left ht]

lemma ofFn_injective {n : ℕ} : Function.Injective (List.ofFn : Cube n → List Bool) := by
  intro x y h
  funext i
  have hi : i.val < (List.ofFn x).length := by simp [List.length_ofFn]
  have heq := congrArg (fun l => l[i.val]?) h
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rw [← h]; exact hi)] at heq
  simp only [List.getElem_ofFn, Option.some.injEq] at heq
  exact heq

/-! ### Candidate Well-Formedness and Encoding Round-Trip `decCand_encCand` -/

def ValidCand (n s : ℕ) (c : Cand) : Prop :=
  (c.1.1 = 0 ∧ c.2.1.length = n ∧ c.2.2 = ((0, 0), 0)) ∨
  (c.1.1 = 1 ∧ c.2.1 = [] ∧ c.2.2.1.1 < n ∧ c.2.2.1.2 < n ∧ c.2.2.2 < n) ∨
  (c.1.1 = 2 ∧ c.2.1.length = s ∧ c.2.2 = ((0, 0), 0))

lemma encCand_length (sIdx : List ℕ) (c : Cand) :
    (encCand sIdx c).length = 3 * sIdx.length + 3 := by
  unfold encCand
  dsimp only
  split_ifs <;> simp [encUnaryPad_length, sliceList_length] <;> omega

lemma decCand_encCand {n s : ℕ} (hns : n ≤ s) {c : Cand} (hc : ValidCand n s c) :
    decCand s (List.range n) (List.range s) (encCand (List.range s) c) = c := by
  rcases c with ⟨⟨tag, pol⟩, ⟨w, ⟨⟨j, k⟩, l⟩⟩⟩
  rcases hc with ⟨rfl, hwlen, htrip⟩ | ⟨rfl, hw, hj, hk, hl⟩ | ⟨rfl, hwlen, htrip⟩
  · -- tag = 0 (singleton)
    simp only at hwlen htrip
    rcases Prod.mk.inj htrip with ⟨hjk, rfl⟩
    rcases Prod.mk.inj hjk with ⟨rfl, rfl⟩
    unfold encCand decCand
    dsimp only
    simp only [show decide (0 = 2) = false from rfl, show decide (0 = 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    congr 1; congr 1
    rw [← hwlen]
    apply sliceList_eq_of_getElem?
    intro t ht
    rw [hwlen] at ht
    have hts : t < s := by omega
    have h1 : (false :: false :: pol :: (sliceList w 0 (List.range s) ++
        (List.range s).map (fun _ => false) ++ (List.range s).map (fun _ => false)))[3 + t]? =
        (sliceList w 0 (List.range s) ++ (List.range s).map (fun _ => false) ++
        (List.range s).map (fun _ => false))[t]? := by
      rw [show 3 + t = t + 1 + 1 + 1 by omega]
      rfl
    rw [h1, List.append_assoc, List.getElem?_append_left (by simp [sliceList_length, hts]),
      List.getElem?_eq_getElem (by simp [sliceList_length, hts])]
    simp [sliceList]
  · -- tag = 1 (3-conjunction)
    simp only at hw hj hk hl
    subst hw
    unfold encCand decCand
    dsimp only
    simp only [show decide (1 = 2) = false from rfl, decide_true,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    set ej := encUnaryPad (List.range s) j
    set ek := encUnaryPad (List.range s) k
    set el := encUnaryPad (List.range s) l
    have hlj : ej.length = s := by simp [ej, encUnaryPad_length]
    have hlk : ek.length = s := by simp [ek, encUnaryPad_length]
    have hll : el.length = s := by simp [el, encUnaryPad_length]
    have hdrop : ∀ u : List Bool, ∀ t : ℕ, (false :: true :: pol :: u)[3 + t]? = u[t]? := by
      intro u t; rw [show 3 + t = t + 1 + 1 + 1 by omega]; rfl
    have hs1 : sliceList (false :: true :: pol :: (ej ++ ek ++ el)) 3 (List.range s) = ej := by
      have hr : List.range s = List.range ej.length := by rw [hlj]
      rw [hr]; apply sliceList_eq_of_getElem?; intro t ht
      rw [hdrop, List.append_assoc, List.getElem?_append_left ht]
    have hs2 : sliceList (false :: true :: pol :: (ej ++ ek ++ el)) (3 + s) (List.range s) = ek := by
      have hr : List.range s = List.range ek.length := by rw [hlk]
      rw [hr]; apply sliceList_eq_of_getElem?; intro t ht
      rw [show 3 + s + t = 3 + (s + t) by omega, hdrop, List.append_assoc,
        List.getElem?_append_right (by omega), hlj, Nat.add_sub_cancel_left,
        List.getElem?_append_left ht]
    have hs3 : sliceList (false :: true :: pol :: (ej ++ ek ++ el)) (3 + 2 * s) (List.range s) = el := by
      have hr : List.range s = List.range el.length := by rw [hll]
      rw [hr]; apply sliceList_eq_of_getElem?; intro t ht
      rw [show 3 + 2 * s + t = 3 + (2 * s + t) by omega, hdrop,
        List.getElem?_append_right (by simp [hlj, hlk]; omega),
        List.length_append, hlj, hlk, show 2 * s + t - (s + s) = t by omega]
    change ((1, pol), ([], ((countBool (sliceList (false :: true :: pol :: (ej ++ ek ++ el)) 3 (List.range s)),
      countBool (sliceList (false :: true :: pol :: (ej ++ ek ++ el)) (3 + s) (List.range s))),
      countBool (sliceList (false :: true :: pol :: (ej ++ ek ++ el)) (3 + 2 * s) (List.range s))))) = _
    rw [hs1, hs2, hs3, countBool_encUnaryPad s j (by omega), countBool_encUnaryPad s k (by omega),
      countBool_encUnaryPad s l (by omega)]
  · -- tag = 2 (weak learner V)
    simp only at hwlen htrip
    rcases Prod.mk.inj htrip with ⟨hjk, rfl⟩
    rcases Prod.mk.inj hjk with ⟨rfl, rfl⟩
    unfold encCand decCand
    dsimp only
    simp only [decide_true, show decide (2 = 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    congr 1; congr 1
    rw [← hwlen]
    apply sliceList_eq_of_getElem?
    intro t ht
    rw [hwlen] at ht
    have h1 : (true :: false :: pol :: (sliceList w 0 (List.range s) ++
        (List.range s).map (fun _ => false) ++ (List.range s).map (fun _ => false)))[3 + t]? =
        (sliceList w 0 (List.range s) ++ (List.range s).map (fun _ => false) ++
        (List.range s).map (fun _ => false))[t]? := by
      rw [show 3 + t = t + 1 + 1 + 1 by omega]
      rfl
    rw [hwlen, h1, List.append_assoc, List.getElem?_append_left (by simp [sliceList_length, ht]),
      List.getElem?_eq_getElem (by simp [sliceList_length, ht])]
    simp [sliceList]

lemma validCand_of_mem_buildCands {U : List Bool → List Bool} {ctx : BoostCtx}
    {mVecWord : List Bool} {n s : ℕ}
    (hEx : ∀ ex ∈ ctx.1.1.2, ex.1.length = n)
    (hNIdx : ctx.1.2.1.2 = List.range n)
    (hSIdx : ctx.1.2.2.1 = List.range s)
    {c : Cand} (hc : c ∈ buildCands U ctx mVecWord) :
    ValidCand n s c := by
  unfold buildCands at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (⟨ex, hex, hEq⟩ | ⟨j, hj, k, hk, l, hl, hEq⟩) | ⟨y, _, hEq⟩
  · rcases hEq with rfl | rfl <;> exact Or.inl ⟨rfl, hEx ex hex, rfl⟩
  · rw [hNIdx, List.mem_range] at hj hk hl
    rcases hEq with rfl | rfl <;> exact Or.inr (Or.inl ⟨rfl, rfl, hj, hk, hl⟩)
  · rcases hEq with rfl | rfl <;>
      exact Or.inr (Or.inr ⟨rfl, by rw [sliceList_length, hSIdx, List.length_range], rfl⟩)

/-! ### Exact Weight, Floor, and `D` Score Correspondence -/

lemma sum_map_range_fin {m : ℕ} (g : Fin m → ℕ) :
    ((List.range m).map (fun i => if hi : i < m then g ⟨i, hi⟩ else 0)).sum = ∑ i : Fin m, g i := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      ((List.range k).map (fun i => if hi : i < m then g ⟨i, hi⟩ else 0)).sum =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), g i := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, ih (by omega)]
      have hsplit : Finset.univ.filter (fun i : Fin m => i.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m => i.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          by_cases hjk : j.val < k
          · exact Or.inr hjk
          · exact Or.inl (Fin.ext (by dsimp only; omega))
        · rintro (rfl | hjk)
          · simp
          · omega
      have hkm : k < m := by omega
      rw [hsplit, Finset.sum_insert (by simp), dif_pos hkm, add_comm]
  have hfull := hgen m le_rfl
  have heq : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
    ext i; simp
  rwa [heq] at hfull

lemma weight_real_eq {s t c : ℕ} (hs : 0 < s) (hct : c ≤ t) :
    (1 + 1 / (s : ℝ)) ^ c = (((s + 1) ^ c * s ^ (t - c) : ℕ) : ℝ) / (s : ℝ) ^ t := by
  have hsr : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 : ℝ) + 1 / (s : ℝ) = ((s : ℝ) + 1) / (s : ℝ) := by field_simp
  rw [h1, div_pow, div_eq_div_iff (pow_ne_zero c hsr) (pow_ne_zero t hsr)]
  push_cast
  calc ((s : ℝ) + 1) ^ c * (s : ℝ) ^ t
      = ((s : ℝ) + 1) ^ c * ((s : ℝ) ^ (t - c) * (s : ℝ) ^ c) := by
        rw [← pow_add, Nat.sub_add_cancel hct]
    _ = ((s : ℝ) + 1) ^ c * (s : ℝ) ^ (t - c) * (s : ℝ) ^ c := by ring

lemma nat_floor_div_real (a b : ℕ) (hb : 0 < b) : ⌊(a : ℝ) / (b : ℝ)⌋₊ = a / b := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hbr : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbr, div_lt_iff₀ hbr]
  have h1 : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have h2 : a < (a / b + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul]
    have hdm := Nat.div_add_mod a b
    have hml := Nat.mod_lt a hb
    rw [Nat.mul_comm] at hdm; omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma m_floor_eq {m s t r : ℕ} (hs : 0 < s) (P : Finset (Fin m))
    (W : Fin m → ℕ) (w : Fin m → ℝ)
    (hw : ∀ i ∈ P, w i = (W i : ℝ) / (s : ℝ) ^ t)
    (hwTotPos : 0 < ∑ j ∈ P, W j) {i : Fin m} (hi : i ∈ P) :
    ⌊w i * (r : ℝ) ^ 10 / (∑ j ∈ P, w j)⌋₊ = (W i * r ^ 10) / (∑ j ∈ P, W j) := by
  have hst : (s : ℝ) ^ t ≠ 0 := pow_ne_zero t (Nat.cast_ne_zero.mpr (by omega))
  have hsum : ∑ j ∈ P, w j = ((∑ j ∈ P, W j : ℕ) : ℝ) / (s : ℝ) ^ t := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun j hj => hw j hj)
  have hfrac : w i * (r : ℝ) ^ 10 / (∑ j ∈ P, w j) =
      ((W i * r ^ 10 : ℕ) : ℝ) / ((∑ j ∈ P, W j : ℕ) : ℝ) := by
    rw [hw i hi, hsum]
    push_cast
    field_simp
  rw [hfrac]
  exact nat_floor_div_real (W i * r ^ 10) (∑ j ∈ P, W j) hwTotPos

lemma D_not {n m : ℕ} (xs : Fin m → Cube n) (P N : Finset (Fin m))
    (hP : P.Nonempty) (hN : N.Nonempty) (w : Fin m → ℝ)
    (hwPos : ∀ i ∈ P, 0 < w i) (h : Cube n → Bool) :
    let D := fun g : Cube n → Bool =>
      (∑ i ∈ N, if g (xs i) then (1 : ℝ) else 0) / N.card -
      (∑ i ∈ P, if g (xs i) then w i else 0) / (∑ i ∈ P, w i)
    D (fun x => !h x) = - D h := by
  intro D
  have hNne : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hN).ne'
  have hWpos : 0 < ∑ i ∈ P, w i := Finset.sum_pos hwPos hP
  have hWne : (∑ i ∈ P, w i) ≠ 0 := hWpos.ne'
  have hNsum : (∑ i ∈ N, if (!h (xs i)) = true then (1 : ℝ) else 0) =
      (N.card : ℝ) - ∑ i ∈ N, if h (xs i) = true then (1 : ℝ) else 0 := by
    have hadd : (∑ i ∈ N, if (!h (xs i)) = true then (1 : ℝ) else 0) +
        (∑ i ∈ N, if h (xs i) = true then (1 : ℝ) else 0) = (N.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      trans (∑ _i ∈ N, (1 : ℝ))
      · apply Finset.sum_congr rfl
        intro i _; cases h (xs i) <;> simp
      · simp
    linarith
  have hPsum : (∑ i ∈ P, if (!h (xs i)) = true then w i else 0) =
      (∑ i ∈ P, w i) - ∑ i ∈ P, if h (xs i) = true then w i else 0 := by
    have hadd : (∑ i ∈ P, if (!h (xs i)) = true then w i else 0) +
        (∑ i ∈ P, if h (xs i) = true then w i else 0) = ∑ i ∈ P, w i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _; cases h (xs i) <;> simp
    linarith
  dsimp only [D]
  rw [hNsum, hPsum]
  field_simp
  ring

lemma evalCandRaw_neg_pol (V : List Bool → List Bool) (tag : ℕ) (w : List Bool)
    (trip : (ℕ × ℕ) × ℕ) (x : List Bool) :
    evalCandRaw V ((tag, true), (w, trip)) x = !(evalCandRaw V ((tag, false), (w, trip)) x) := by
  simp [evalCandRaw]

lemma scoreCand_real_eq {n m s t : ℕ} (hs : 0 < s) (V : List Bool → List Bool)
    (f : Cube n → Bool) (xs : Fin m → Cube n) (mask : Cube m)
    (examples : List (List Bool × Bool))
    (hExLen : examples.length = m)
    (hExGet : ∀ i : Fin m, examples[i.val]?.getD ([], false) = (List.ofFn (xs i), f (xs i)))
    (weights : List ℕ) (W : Fin m → ℕ)
    (hWGet : ∀ i : Fin m, weights[i.val]?.getD 0 = W i)
    (P N : Finset (Fin m))
    (hPdef : P = Finset.univ.filter (fun i => f (xs i) = true))
    (hNdef : N = Finset.univ.filter (fun i => f (xs i) = false ∧ mask i = true))
    (hN : N.Nonempty) (hWTotPos : 0 < ∑ i ∈ P, W i)
    (w : Fin m → ℝ) (hw : ∀ i ∈ P, w i = (W i : ℝ) / (s : ℝ) ^ t)
    (c : Cand) :
    let h := fun x : Cube n => evalCandRaw V c (List.ofFn x)
    let D := fun g : Cube n → Bool =>
      (∑ i ∈ N, if g (xs i) then (1 : ℝ) else 0) / N.card -
      (∑ i ∈ P, if g (xs i) then w i else 0) / (∑ i ∈ P, w i)
    ((scoreCand V examples (List.ofFn mask) (List.range m) weights (∑ i ∈ P, W i) N.card c : ℕ) : ℝ) =
      (N.card : ℝ) * ((∑ i ∈ P, W i : ℕ) : ℝ) * (1 + D h) := by
  intro h D
  set preds := examples.map (fun ex => evalCandRaw V c ex.1)
  have hPrGet : ∀ i : Fin m, preds[i.val]?.getD false = h (xs i) := by
    intro i
    have hi : i.val < examples.length := by rw [hExLen]; exact i.isLt
    have heq := hExGet i
    rw [List.getElem?_eq_getElem hi, Option.getD_some] at heq
    simp only [preds, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some, heq, h]
  have hMkGet : ∀ i : Fin m, (List.ofFn mask)[i.val]?.getD false = mask i := by
    intro i
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn,
      Option.getD_some]
  have hNHit : countBool ((List.range m).map (fun i =>
      !(examples[i]?.getD ([], false)).2 && (List.ofFn mask)[i]?.getD false && preds[i]?.getD false)) =
      (N.filter (fun i => h (xs i) = true)).card := by
    have hmap : (List.range m).map (fun i =>
        !(examples[i]?.getD ([], false)).2 && (List.ofFn mask)[i]?.getD false && preds[i]?.getD false) =
        (List.range m).map (fun i =>
          if hi : i < m then (!(f (xs ⟨i, hi⟩)) && mask ⟨i, hi⟩ && h (xs ⟨i, hi⟩)) else false) := by
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      rw [dif_pos hi, hExGet ⟨i, hi⟩, hMkGet ⟨i, hi⟩, hPrGet ⟨i, hi⟩]
    rw [hmap, countBool_fin_eq_card (P := fun i : Fin m => !(f (xs i)) && mask i && h (xs i))]
    congr 1; ext i; simp [hNdef, Bool.and_eq_true, and_assoc]
  have hPHitW : ((List.range m).map (fun i =>
      if (examples[i]?.getD ([], false)).2 && preds[i]?.getD false then weights[i]?.getD 0 else 0)).sum =
      ∑ i ∈ P, if h (xs i) = true then W i else 0 := by
    have hmap : (List.range m).map (fun i =>
        if (examples[i]?.getD ([], false)).2 && preds[i]?.getD false then weights[i]?.getD 0 else 0) =
        (List.range m).map (fun i =>
          if hi : i < m then (if f (xs ⟨i, hi⟩) = true ∧ h (xs ⟨i, hi⟩) = true then W ⟨i, hi⟩ else 0) else 0) := by
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      rw [dif_pos hi, hExGet ⟨i, hi⟩, hPrGet ⟨i, hi⟩, hWGet ⟨i, hi⟩]
      simp [Bool.and_eq_true]
    rw [hmap, sum_map_range_fin (g := fun i : Fin m => if f (xs i) = true ∧ h (xs i) = true then W i else 0), hPdef, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hf : f (xs i) = true <;> by_cases hh : h (xs i) = true <;> simp [hf, hh]
  have hPLe : (∑ i ∈ P, if h (xs i) = true then W i else 0) ≤ ∑ i ∈ P, W i := by
    apply Finset.sum_le_sum
    intro i _; split_ifs <;> omega
  unfold scoreCand
  dsimp only
  change (((countBool ((List.range m).map (fun i =>
      !(examples[i]?.getD ([], false)).2 && (List.ofFn mask)[i]?.getD false && preds[i]?.getD false)) *
      (∑ i ∈ P, W i) +
      ((∑ i ∈ P, W i) - ((List.range m).map (fun i =>
        if (examples[i]?.getD ([], false)).2 && preds[i]?.getD false then weights[i]?.getD 0 else 0)).sum) *
      N.card) : ℕ) : ℝ) = _
  rw [hNHit, hPHitW]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hPLe]
  have hNReal : ((N.filter (fun i => h (xs i) = true)).card : ℝ) =
      ∑ i ∈ N, if h (xs i) = true then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  have hst : (s : ℝ) ^ t ≠ 0 := pow_ne_zero t (Nat.cast_ne_zero.mpr (by omega))
  have hPReal : ((∑ i ∈ P, if h (xs i) = true then W i else 0 : ℕ) : ℝ) / ((∑ i ∈ P, W i : ℕ) : ℝ) =
      (∑ i ∈ P, if h (xs i) = true then w i else 0) / (∑ i ∈ P, w i) := by
    have hnum : (∑ i ∈ P, if h (xs i) = true then w i else 0) =
        ((∑ i ∈ P, if h (xs i) = true then W i else 0 : ℕ) : ℝ) / (s : ℝ) ^ t := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi; split_ifs
      · exact hw i hi
      · simp
    have hden : (∑ i ∈ P, w i) = ((∑ i ∈ P, W i : ℕ) : ℝ) / (s : ℝ) ^ t := by
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl (fun i hi => hw i hi)
    rw [hnum, hden, div_div_div_cancel_right₀ hst]
  have hNne : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hN).ne'
  have hWne : ((∑ i ∈ P, W i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hWTotPos.ne'
  dsimp only [D]
  rw [← hNReal, ← hPReal]
  field_simp
  ring

/-! ### Prefix Persistence of `boostStep` Fold -/

lemma boostStep_chosen_append (U V : List Bool → List Bool) (ctx : BoostCtx)
    (l₁ l₂ : List ℕ) (init : BoostState) :
    ∃ suf : List Cand,
      ((l₁ ++ l₂).foldl (fun st _ => boostStep U V ctx st) init).1.1 =
        (l₁.foldl (fun st _ => boostStep U V ctx st) init).1.1 ++ suf := by
  rw [List.foldl_append]
  set st1 := l₁.foldl (fun st _ => boostStep U V ctx st) init
  clear_value st1
  induction l₂ generalizing st1 with
  | nil => exact ⟨[], by simp⟩
  | cons a rest ih =>
    rw [List.foldl_cons]
    obtain ⟨suf, hsuf⟩ := ih (boostStep U V ctx st1)
    refine ⟨(boostStep U V ctx st1).1.1.getLast (by simp [boostStep]) :: suf, ?_⟩
    rw [hsuf]; simp [boostStep, List.append_assoc]

lemma boostStep_fold_length (U V : List Bool → List Bool) (ctx : BoostCtx)
    (l : List ℕ) (init : BoostState) :
    (l.foldl (fun st _ => boostStep U V ctx st) init).1.1.length = init.1.1.length + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih]
    simp [boostStep]; omega

lemma boostStep_chosen_getElem?_eq (U V : List Bool → List Bool) (ctx : BoostCtx)
    {t K : ℕ} (ht : t < K) :
    let stK := (List.range K).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
    let stT := (List.range t).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
    let stT1 := (List.range (t + 1)).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
    stK.1.1[t]? = stT1.1.1[t]? ∧
    stT1.1.1 = stT.1.1 ++ [(boostStep U V ctx stT).1.1.getLast (by simp [boostStep])] ∧
    stT1.1.1[t]? = some ((boostStep U V ctx stT).1.1.getLast (by simp [boostStep])) := by
  intro stK stT stT1
  have hSplit : List.range K = List.range (t + 1) ++ (List.range (K - (t + 1))).map (fun j => t + 1 + j) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases hit : i < t + 1
      · rw [List.getElem_append_left (by simp [hit]), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range, List.getElem_map, List.getElem_range]
        omega
  have hLenT : stT.1.1.length = t := by
    simpa [stT, initBoostState] using boostStep_fold_length U V ctx (List.range t) (initBoostState ctx)
  have hStepEq : stT1 = boostStep U V ctx stT := by
    simp [stT1, stT, List.range_succ]
  have hChEq : stT1.1.1 = stT.1.1 ++ [(boostStep U V ctx stT).1.1.getLast (by simp [boostStep])] := by
    rw [hStepEq]; simp [boostStep]
  have hGetT1 : stT1.1.1[t]? = some ((boostStep U V ctx stT).1.1.getLast (by simp [boostStep])) := by
    rw [hChEq, List.getElem?_append_right (by omega), hLenT, Nat.sub_self, List.getElem?_cons_zero]
  obtain ⟨suf, hsuf⟩ := boostStep_chosen_append U V ctx (List.range (t + 1))
    ((List.range (K - (t + 1))).map (fun j => t + 1 + j)) (initBoostState ctx)
  have hStK : stK.1.1 = stT1.1.1 ++ suf := by
    simpa only [stK, stT1, hSplit] using hsuf
  have hGetK : stK.1.1[t]? = stT1.1.1[t]? := by
    rw [hStK, List.getElem?_append_left (by rw [hChEq, List.length_append, hLenT]; simp)]
  exact ⟨hGetK, hChEq, hGetT1⟩

/-! ### Coin Split Inequality Helper -/

lemma coin_split_le (A b r : ℕ) :
    let C := 3 * A + 3
    let d := b + 11
    (r * (r ^ 10 + 2)) * polyBound A b r ≤ polyBound C d r ∧
    r * (r ^ 10 + 2) ≤ polyBound C d r := by
  intro C d
  have h1 : r ≤ r + 1 := Nat.le_succ r
  have h2 : r ^ 10 + 2 ≤ 3 * (r + 1) ^ 10 := by
    have ha : r ^ 10 ≤ (r + 1) ^ 10 := Nat.pow_le_pow_left h1 10
    have hb : 1 ≤ (r + 1) ^ 10 := Nat.one_le_pow 10 (r + 1) (Nat.succ_pos r)
    omega
  have h3 : r * (r ^ 10 + 2) ≤ 3 * (r + 1) ^ 11 := by
    calc r * (r ^ 10 + 2) ≤ (r + 1) * (3 * (r + 1) ^ 10) := Nat.mul_le_mul h1 h2
      _ = 3 * (r + 1) ^ 11 := by ring
  constructor
  · unfold polyBound
    calc (r * (r ^ 10 + 2)) * (A * (r + 1) ^ b)
        ≤ (3 * (r + 1) ^ 11) * (A * (r + 1) ^ b) := Nat.mul_le_mul_right _ h3
      _ = (3 * A) * (r + 1) ^ (b + 11) := by rw [pow_add]; ring
      _ ≤ (3 * A + 3) * (r + 1) ^ (b + 11) := Nat.mul_le_mul_right _ (by omega)
  · unfold polyBound
    have hb : 1 ≤ (r + 1) ^ b := Nat.one_le_pow b (r + 1) (Nat.succ_pos r)
    calc r * (r ^ 10 + 2) ≤ 3 * (r + 1) ^ 11 := h3
      _ = 3 * (r + 1) ^ 11 * 1 := by ring
      _ ≤ 3 * (r + 1) ^ 11 * (r + 1) ^ b := Nat.mul_le_mul_left _ hb
      _ = 3 * (r + 1) ^ (b + 11) := by rw [pow_add]; ring
      _ ≤ (3 * A + 3) * (r + 1) ^ (b + 11) := Nat.mul_le_mul_right _ (by omega)


/-! ### Modular Semantic Proofs: Parsing, Round Invariant, `G`, and Round Optimality -/

structure ValidCtx {n B r s numSeeds seedLen : ℕ} (f : Cube n → Bool)
    (xs : Fin (r ^ 9) → Cube n) (mask : Cube (r ^ 9))
    (seedFn : Fin numSeeds → Cube seedLen) (ctx : BoostCtx) : Prop where
  tr : ctx.1.1.1.1 = trainingInput (tuple [unary n, unary B]) f xs
  maskEq : ctx.1.1.1.2 = List.ofFn mask
  mIdx : ctx.1.2.1.1 = List.range (r ^ 9)
  nIdx : ctx.1.2.1.2 = List.range n
  sIdx : ctx.1.2.2.1 = List.range s
  s4Idx : ctx.1.2.2.2 = List.range (s ^ 4)
  sVal : ctx.2.1.1 = s
  r10Val : ctx.2.1.2 = r ^ 10
  exLen : ctx.1.1.2.length = r ^ 9
  exGet : ∀ i : Fin (r ^ 9), ctx.1.1.2[i.val]?.getD ([], false) = (List.ofFn (xs i), f (xs i))
  exMemLen : ∀ ex ∈ ctx.1.1.2, ex.1.length = n
  seedsLen : ctx.2.2.length = numSeeds
  seedsGet : ∀ j : Fin numSeeds, ctx.2.2[j.val]?.getD [] = List.ofFn (seedFn j)

lemma parseBoostInput_eq (A b : ℕ) (w trainNB mask coins params rows nUnary : List Bool) (r s : ℕ)
    (h1 : (unframe w).1 = trainNB)
    (h2 : (unframe (unframe w).2).1 = mask)
    (h3 : (unframe (unframe (unframe w).2).2).1 = coins)
    (h4 : (unframe trainNB).1 = params)
    (h5 : (unframe (unframe trainNB).2).1 = rows)
    (h6 : (unframe params).1 = nUnary)
    (hr : findRoot9 mask mask.length = r)
    (hs : findRoot6 mask r = s) :
    parseBoostInput A b w =
      let n := nUnary.length
      let mIdx := filterRange mask (r ^ 9)
      let nIdx := List.range n
      let sIdx := filterRange mask s
      let s4Idx := filterRange mask (s ^ 4)
      let examples := mIdx.map (fun i =>
        (sliceList rows (i * (n + 1)) nIdx, rows[i * (n + 1) + n]?.getD false))
      let seedLen := polyBound A b r
      let seedIdx := filterRange coins seedLen
      let seeds := (filterRange coins (r * (r ^ 10 + 2))).map (fun j =>
        sliceList coins (j * seedLen) seedIdx)
      ((((trainNB, mask), examples), ((mIdx, nIdx), (sIdx, s4Idx))), ((s, r ^ 10), seeds)) := by
  unfold parseBoostInput
  have h1' : (unframe w).1 = trainNB := h1
  have h2' : (unframe (unframe w).2).1 = mask := h2
  have h3' : (unframe (unframe (unframe w).2).2).1 = coins := h3
  have hR9 : r * r * r * (r * r * r) * (r * r * r) = r ^ 9 := by ring
  have hR10 : r * r * r * (r * r * r) * (r * r * r) * r = r ^ 10 := by ring
  have hS4 : (s * s) * (s * s) = s ^ 4 := by ring
  dsimp only
  rw [h1', h2', h3', h4, h5, h6, hr, hs, hR9, show r ^ 9 * r = r ^ 10 by ring, hS4]

lemma parseBoostInput_valid (A b n B r s : ℕ)
    (hs1 : s ^ 6 ≤ r) (hs2 : r < (s + 1) ^ 6) (hr200 : 200 ^ 6 ≤ r)
    (f : Cube n → Bool) (xs : Fin (r ^ 9) → Cube n) (mask : Cube (r ^ 9))
    (coins : Cube (polyBound (3 * A + 3) (b + 11) r)) :
    let hCoinSplit := coin_split_le A b r
    let E := makeCoinSplit (r * (r ^ 10 + 2)) (polyBound A b r) (polyBound (3 * A + 3) (b + 11) r) hCoinSplit.1
    ValidCtx (B := B) (s := s) f xs mask (E coins).1
      (parseBoostInput A b (tuple [trainingInput (tuple [unary n, unary B]) f xs,
        List.ofFn mask, List.ofFn coins])) := by
  intro hCoinSplit E
  have hs200 : 200 ≤ s := by
    by_contra hlt; push Not at hlt
    exact (not_le_of_gt hs2) ((Nat.pow_le_pow_left hlt 6).trans hr200)
  have hsPos : 0 < s := by omega
  have hrPos : 0 < r := lt_of_lt_of_le (Nat.pow_pos hsPos) hs1
  let C := 3 * A + 3
  let d := b + 11
  let numSeeds := r * (r ^ 10 + 2)
  let seedLen := polyBound A b r
  let trainNB := trainingInput (tuple [unary n, unary B]) f xs
  let rows := (List.ofFn (fun i => (List.ofFn (xs i)) ++ [f (xs i)])).flatten
  have hUnf3 := unframe_tuple3_full trainNB (List.ofFn mask) (List.ofFn coins)
  have hUnfTr := unframe_tuple2 (tuple [unary n, unary B]) rows
  have hUnfPar := unframe_tuple2 (unary n) (unary B)
  have hMkLen : (List.ofFn mask).length = r ^ 9 := List.length_ofFn
  have hCoinsLen : (List.ofFn coins).length = polyBound C d r := List.length_ofFn
  have hrLeR9 : r ≤ r ^ 9 := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 9 := Nat.pow_le_pow_right hrPos (by decide)
  have hsLeR : s ≤ r := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 6 := Nat.pow_le_pow_right hsPos (by decide)
      _ ≤ r := hs1
  have hs4LeR : s ^ 4 ≤ r := by
    calc s ^ 4 ≤ s ^ 6 := Nat.pow_le_pow_right hsPos (by decide)
      _ ≤ r := hs1
  have hFindR : findRoot9 (List.ofFn mask) (List.ofFn mask).length = r := by
    rw [hMkLen]; exact findRoot9_pow9 (List.ofFn mask) r (by rw [hMkLen]; exact hrLeR9)
  have hFindS : findRoot6 (List.ofFn mask) r = s :=
    findRoot6_spec (List.ofFn mask) r s hs1 hs2 (by rw [hMkLen]; omega)
  have hSeedLenLeCoins : seedLen ≤ polyBound C d r := by
    have hnumPos : 1 ≤ numSeeds := by
      dsimp only [numSeeds]; nlinarith [Nat.one_le_pow 10 r hrPos]
    calc seedLen = 1 * seedLen := (Nat.one_mul _).symm
      _ ≤ numSeeds * seedLen := Nat.mul_le_mul_right _ hnumPos
      _ ≤ polyBound C d r := hCoinSplit.1
  have hParse := parseBoostInput_eq A b (tuple [trainNB, List.ofFn mask, List.ofFn coins])
    trainNB (List.ofFn mask) (List.ofFn coins) (tuple [unary n, unary B]) rows (unary n) r s
    hUnf3.1 hUnf3.2.1 hUnf3.2.2 hUnfTr.1 hUnfTr.2 hUnfPar.1 hFindR hFindS
  change ValidCtx (B := B) (s := s) f xs mask (E coins).1 (parseBoostInput A b (tuple [trainNB, List.ofFn mask, List.ofFn coins]))
  rw [hParse]
  have hULen : (unary n).length = n := List.length_replicate
  have hFR9 : filterRange (List.ofFn mask) (r ^ 9) = List.range (r ^ 9) :=
    filterRange_eq_range _ _ (by rw [hMkLen])
  have hFRS : filterRange (List.ofFn mask) s = List.range s :=
    filterRange_eq_range _ _ (by rw [hMkLen]; omega)
  have hFRS4 : filterRange (List.ofFn mask) (s ^ 4) = List.range (s ^ 4) :=
    filterRange_eq_range _ _ (by rw [hMkLen]; omega)
  have hFRSeed : filterRange (List.ofFn coins) seedLen = List.range seedLen :=
    filterRange_eq_range _ _ (by rw [hCoinsLen]; exact hSeedLenLeCoins)
  have hFRNum : filterRange (List.ofFn coins) numSeeds = List.range numSeeds :=
    filterRange_eq_range _ _ (by rw [hCoinsLen]; exact hCoinSplit.2)
  dsimp only
  rw [hULen, hFR9, hFRS, hFRS4, hFRSeed, hFRNum]
  have hExGet : ∀ i : Fin (r ^ 9),
      ((List.range (r ^ 9)).map (fun j =>
        (sliceList rows (j * (n + 1)) (List.range n), rows[j * (n + 1) + n]?.getD false)))[i.val]?.getD ([], false) =
      (List.ofFn (xs i), f (xs i)) := by
    intro i
    rw [List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
    have htr := trainingRows_getElem? f xs i
    exact Prod.ext htr.1 htr.2
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, hExGet, ?_, by simp [numSeeds], ?_⟩
  · intro ex hex
    rw [List.mem_map] at hex
    obtain ⟨idx, _, rfl⟩ := hex
    simp [sliceList_length]
  · intro j
    rw [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
    apply List.ext_getElem
    · simp [sliceList_length, List.length_ofFn, seedLen]
    · intro t ht1 ht2
      simp only [List.length_ofFn] at ht2
      simp only [sliceList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hpos : j.val * seedLen + t < polyBound C d r := by
        have h1 : j.val * seedLen + t < (j.val + 1) * seedLen := by rw [Nat.succ_mul]; omega
        have h2 : (j.val + 1) * seedLen ≤ numSeeds * seedLen := Nat.mul_le_mul_right _ (by omega)
        have h3 : numSeeds * seedLen ≤ polyBound C d r := hCoinSplit.1
        omega
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hpos), List.getElem_ofFn,
        Option.getD_some]
      rfl

lemma boost_round_inv {n B r s numSeeds seedLen : ℕ}
    (U V : List Bool → List Bool) (hrPos : 0 < r)
    (f : Cube n → Bool) (xs : Fin (r ^ 9) → Cube n) (mask : Cube (r ^ 9))
    (seedFn : Fin numSeeds → Cube seedLen) (ctx : BoostCtx)
    (hCtx : ValidCtx (B := B) (s := s) f xs mask seedFn ctx) :
    let stFinal := (List.range (s ^ 4)).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
    let H : ℕ → Cube n → Bool := fun t x => evalCandRaw V (stFinal.1.1[t]?.getD defaultCand) (List.ofFn x)
    let L : ℕ → Cube n → ℕ := fun t x => ((Finset.range t).filter (fun j => H j x = true)).card
    ∀ t ≤ s ^ 4,
      let stT := (List.range t).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
      stT.1.1.length = t ∧
      (∀ c ∈ stT.1.1, ValidCand n s c) ∧
      stT.1.2.length = r ^ 9 ∧
      (∀ i : Fin (r ^ 9), stT.1.2[i.val]?.getD 0 = (s + 1) ^ (L t (xs i)) * s ^ (t - L t (xs i))) ∧
      stT.2.length = r ^ 9 ∧
      (∀ i : Fin (r ^ 9), stT.2[i.val]?.getD 0 = L t (xs i)) := by
  intro stFinal H L t
  induction t with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil, initBoostState, List.length_nil,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.length_map, hCtx.mIdx,
      List.length_range, true_and]
    refine ⟨?_, ?_⟩
    · intro i
      rw [List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
      simp [L]
    · intro i
      rw [List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
      simp [L]
  | succ t ih =>
    intro ht1
    obtain ⟨hCL, hCV, hWL, hWG, hKL, hKG⟩ := ih (by omega)
    set stT := (List.range t).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
    set stT1 := (List.range (t + 1)).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
    have hStepEq : stT1 = boostStep U V ctx stT := by simp [stT1, stT, List.range_succ]
    have hPick := boostStep_chosen_getElem?_eq U V ctx (show t < s ^ 4 by omega)
    set best := (boostStep U V ctx stT).1.1.getLast (by simp [boostStep])
    have hBestEq : stFinal.1.1[t]?.getD defaultCand = best := by
      rw [hPick.1, hPick.2.2, Option.getD_some]
    have hBestPred : ∀ i : Fin (r ^ 9),
        (ctx.1.1.2.map (fun ex => evalCandRaw V best ex.1))[i.val]?.getD false = H t (xs i) := by
      intro i
      have hi : i.val < ctx.1.1.2.length := by rw [hCtx.exLen]; exact i.isLt
      have hg := hCtx.exGet i
      rw [List.getElem?_eq_getElem hi, Option.getD_some] at hg
      rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, hg]
      simp only [H, hBestEq]
    have hCandsNe : ∀ mVecWord : List Bool, buildCands U ctx mVecWord ≠ [] := by
      intro mVecWord hnil
      have hpos : 0 < r ^ 9 := Nat.pow_pos hrPos
      have h0lt : 0 < ctx.1.1.2.length := by rw [hCtx.exLen]; exact hpos
      have hex0 : ctx.1.1.2[0]'h0lt ∈ ctx.1.1.2 := List.getElem_mem h0lt
      have hmem : ((0, false), ((ctx.1.1.2[0]'h0lt).1, ((0, 0), 0))) ∈ buildCands U ctx mVecWord := by
        unfold buildCands
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl (Or.inl ⟨ctx.1.1.2[0]'h0lt, hex0, Or.inl rfl⟩)
      rw [hnil] at hmem; simp at hmem
    have hBestValid : ValidCand n s best := by
      dsimp only [best, boostStep]
      rw [List.getLast_append_singleton]
      set wTot := (ctx.1.2.1.1.map (fun i =>
        if (ctx.1.1.2[i]?.getD ([], false)).2 then stT.1.2[i]?.getD 0 else 0)).sum
      set mVecWord := (ctx.1.2.1.1.map (fun i =>
        if (ctx.1.1.2[i]?.getD ([], false)).2 then (stT.1.2[i]?.getD 0 * ctx.2.1.2) / wTot + 1 else 1)).flatMap encNat
      set cands := buildCands U ctx mVecWord
      set scored := cands.map (fun c => (c, scoreCand V ctx.1.1.2 ctx.1.1.1.2 ctx.1.2.1.1 stT.1.2 wTot
        (countBool (ctx.1.2.1.1.map (fun i => !(ctx.1.1.2[i]?.getD ([], false)).2 && ctx.1.1.1.2[i]?.getD false))) c))
      have hScNe : scored ≠ [] := by simp [scored, cands, hCandsNe mVecWord]
      obtain ⟨p, hpMem, hpEq, _⟩ := pickBest_spec hScNe
      rw [← hpEq]
      simp only [scored, List.mem_map] at hpMem
      obtain ⟨c0, hc0, rfl⟩ := hpMem
      exact validCand_of_mem_buildCands hCtx.exMemLen hCtx.nIdx hCtx.sIdx hc0
    have hLsucc : ∀ i : Fin (r ^ 9), L (t + 1) (xs i) = L t (xs i) + (if H t (xs i) then 1 else 0) := by
      intro i
      dsimp only [L]
      rw [Finset.range_add_one, Finset.filter_insert]
      cases hh : H t (xs i)
      · simp
      · rw [if_pos rfl, Finset.card_insert_of_notMem (by simp)]; simp
    have hLle : ∀ i : Fin (r ^ 9), L t (xs i) ≤ t := fun i =>
      le_trans (Finset.card_filter_le _ _) (by simp)
    have hBestEqDirect : (boostStep U V ctx stT).1.1 = stT.1.1 ++ [best] := by
      dsimp only [best, boostStep]; rw [List.getLast_append_singleton]
    have hBestW : ∀ i : Fin (r ^ 9),
        (boostStep U V ctx stT).1.2[i.val]?.getD 0 =
          (s + 1) ^ (L (t + 1) (xs i)) * s ^ (t + 1 - L (t + 1) (xs i)) := by
      intro i
      have hPickBest : (ctx.1.1.2.map (fun ex => evalCandRaw V
          ((boostStep U V ctx stT).1.1.getLast (by simp [boostStep])) ex.1))[i.val]?.getD false = H t (xs i) :=
        hBestPred i
      dsimp only [boostStep]
      rw [hCtx.mIdx, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
        hWG i, hCtx.sVal]
      dsimp only [boostStep] at hPickBest
      rw [List.getLast_append_singleton, hCtx.mIdx] at hPickBest
      rw [hPickBest, hLsucc i]
      have hle := hLle i
      cases hh : H t (xs i)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [show t + 1 - L t (xs i) = (t - L t (xs i)) + 1 by omega, pow_succ, mul_assoc]
      · simp only [↓reduceIte]
        rw [show t + 1 - (L t (xs i) + 1) = t - L t (xs i) by omega, pow_succ]
        ring
    have hBestCnt : ∀ i : Fin (r ^ 9),
        (boostStep U V ctx stT).2[i.val]?.getD 0 = L (t + 1) (xs i) := by
      intro i
      have hPickBest : (ctx.1.1.2.map (fun ex => evalCandRaw V
          ((boostStep U V ctx stT).1.1.getLast (by simp [boostStep])) ex.1))[i.val]?.getD false = H t (xs i) :=
        hBestPred i
      dsimp only [boostStep]
      rw [hCtx.mIdx, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
        hKG i, hLsucc i]
      dsimp only [boostStep] at hPickBest
      rw [List.getLast_append_singleton, hCtx.mIdx] at hPickBest
      rw [hPickBest]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hStepEq, hBestEqDirect, List.length_append, List.length_singleton, hCL]
    · intro c hc
      rw [hStepEq, hBestEqDirect, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc1 | rfl
      · exact hCV c hc1
      · exact hBestValid
    · rw [hStepEq]; dsimp only [boostStep]; rw [List.length_map, hCtx.mIdx, List.length_range]
    · intro i; rw [hStepEq]; exact hBestW i
    · rw [hStepEq]; dsimp only [boostStep]; rw [List.length_map, hCtx.mIdx, List.length_range]
    · intro i; rw [hStepEq]; exact hBestCnt i

lemma boost_partA_G {n B r s numSeeds seedLen : ℕ}
    (U V : List Bool → List Bool)
    (hs1 : s ^ 6 ≤ r) (hs2 : r < (s + 1) ^ 6) (hns : n ≤ s) (hs200 : 200 ≤ s)
    (f : Cube n → Bool) (xs : Fin (r ^ 9) → Cube n) (mask : Cube (r ^ 9))
    (seedFn : Fin numSeeds → Cube seedLen) (ctx : BoostCtx)
    (hCtx : ValidCtx (B := B) (s := s) f xs mask seedFn ctx)
    (hP : (Finset.univ.filter (fun i : Fin (r ^ 9) => f (xs i) = true)).Nonempty) :
    let stFinal := (List.range (s ^ 4)).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
    let H : ℕ → Cube n → Bool := fun t x => evalCandRaw V (stFinal.1.1[t]?.getD defaultCand) (List.ofFn x)
    let L : ℕ → Cube n → ℕ := fun t x => ((Finset.range t).filter (fun j => H j x = true)).card
    let a : Cube r := fun j => (runBoost U V ctx)[j.val]?.getD false
    ∀ x : Cube n, (boostG V (tuple [List.ofFn a, List.ofFn x])).head?.getD false = true ↔
      ∃ i ∈ Finset.univ.filter (fun i : Fin (r ^ 9) => f (xs i) = true),
        L (s ^ 4) x ≤ L (s ^ 4) (xs i) := by
  intro stFinal H L a x
  have hsPos : 0 < s := by omega
  have hrPos : 0 < r := lt_of_lt_of_le (Nat.pow_pos hsPos) hs1
  have hsLeR : s ≤ r := le_trans (by simpa using Nat.pow_le_pow_right hsPos (show 1 ≤ 6 by decide)) hs1
  have hs4LeR : s ^ 4 ≤ r := le_trans (Nat.pow_le_pow_right hsPos (by decide)) hs1
  have hPackLeR : s ^ 4 + s ^ 4 * (3 * s + 3) ≤ r := by
    have h1 : 3 * s + 4 ≤ s * s := by nlinarith
    have h2 : s ^ 4 + s ^ 4 * (3 * s + 3) = (3 * s + 4) * s ^ 4 := by ring
    calc s ^ 4 + s ^ 4 * (3 * s + 3) = (3 * s + 4) * s ^ 4 := h2
      _ ≤ (s * s) * s ^ 4 := Nat.mul_le_mul_right _ h1
      _ = s ^ 6 := by ring
      _ ≤ r := hs1
  have hRecLenLeR : 3 * s + 3 ≤ r := by
    have : 1 ≤ s ^ 4 := Nat.one_le_pow 4 s hsPos
    nlinarith
  have hS4pow : (s * s) * (s * s) = s ^ 4 := by ring
  obtain ⟨hChFinalLen, hChValid, _, _, _, hCntFinal⟩ :=
    boost_round_inv U V hrPos f xs mask seedFn ctx hCtx (s ^ 4) le_rfl
  set P := Finset.univ.filter (fun i : Fin (r ^ 9) => f (xs i) = true)
  set chosenFinal := stFinal.1.1
  set mList := ctx.1.2.1.1.map (fun i =>
    if (ctx.1.1.2[i]?.getD ([], false)).2 then stFinal.2[i]?.getD 0 else 0)
  set M := listMax mList
  have hMList : mList =
      (List.range (r ^ 9)).map (fun i =>
        if hi : i < r ^ 9 then (if f (xs ⟨i, hi⟩) = true then L (s ^ 4) (xs ⟨i, hi⟩) else 0) else 0) := by
    dsimp only [mList]
    rw [hCtx.mIdx]
    apply List.map_congr_left
    intro i hi; rw [List.mem_range] at hi
    rw [dif_pos hi, hCtx.exGet ⟨i, hi⟩, hCntFinal ⟨i, hi⟩]
  have hMLeS4 : M ≤ s ^ 4 := by
    apply listMax_le
    intro v hv
    rw [hMList, List.mem_map] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    rw [List.mem_range] at hi
    rw [dif_pos hi]
    split_ifs
    · exact le_trans (Finset.card_filter_le _ _) (by simp)
    · exact Nat.zero_le _
  have hMiff : ∀ k : ℕ, k ≤ M ↔ ∃ i ∈ P, k ≤ L (s ^ 4) (xs i) := by
    intro k
    constructor
    · intro hkM
      rcases listMax_eq_zero_or_mem mList with h0 | hmem
      · obtain ⟨i0, hi0⟩ := hP
        have hM0 : M = 0 := h0
        exact ⟨i0, hi0, by omega⟩
      · have hmem' : M ∈ mList := hmem
        rw [hMList, List.mem_map] at hmem'
        obtain ⟨idx, hidx, hEq⟩ := hmem'
        rw [List.mem_range] at hidx
        rw [dif_pos hidx] at hEq
        split_ifs at hEq with hf
        · refine ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, by omega⟩
        · obtain ⟨i0, hi0⟩ := hP
          exact ⟨i0, hi0, by omega⟩
    · rintro ⟨i, hiP, hki⟩
      have hf : f (xs i) = true := (Finset.mem_filter.mp hiP).2
      have hmem : L (s ^ 4) (xs i) ∈ mList := by
        rw [hMList, List.mem_map]
        exact ⟨i.val, List.mem_range.mpr i.isLt, by rw [dif_pos i.isLt, if_pos hf]⟩
      exact le_trans hki (le_listMax_of_mem hmem)
  have hZeq : runBoost U V ctx = encUnaryPad (List.range (s ^ 4)) M ++
      chosenFinal.flatMap (encCand (List.range s)) := by
    dsimp only [runBoost, M, mList, chosenFinal, stFinal]
    rw [hCtx.s4Idx, hCtx.sIdx]
  have hZlen : (runBoost U V ctx).length = s ^ 4 + s ^ 4 * (3 * s + 3) := by
    rw [hZeq, List.length_append, encUnaryPad_length, List.length_range,
      flatMap_constLen_length chosenFinal (encCand (List.range s)) (3 * s + 3)
        (fun c _ => by rw [encCand_length, List.length_range]), hChFinalLen]
  have hAget : ∀ p < (runBoost U V ctx).length,
      (List.ofFn a)[p]?.getD false = (runBoost U V ctx)[p]?.getD false := by
    intro p hp
    have hpr : p < r := by omega
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hpr), List.getElem_ofFn,
      Option.getD_some]
  have hGUnf := unframe_tuple2 (List.ofFn a) (List.ofFn x)
  have hALen : (List.ofFn a).length = r := List.length_ofFn
  have hXLen : (List.ofFn x).length = n := List.length_ofFn
  have hGFindS : findRoot6 (List.ofFn a) (List.ofFn a).length = s := by
    rw [hALen]; exact findRoot6_spec (List.ofFn a) r s hs1 hs2 (by rw [hALen]; exact hsLeR)
  have hGSliceM : sliceList (List.ofFn a) 0 (List.range (s ^ 4)) =
      encUnaryPad (List.range (s ^ 4)) M := by
    have h := sliceList_eq_of_getElem? (List.ofFn a) (encUnaryPad (List.range (s ^ 4)) M) 0 (by
      intro t ht
      rw [encUnaryPad_length, List.length_range] at ht
      rw [Nat.zero_add, hAget t (by omega), hZeq,
        List.getElem?_append_left (by rw [encUnaryPad_length, List.length_range]; exact ht)])
    rwa [encUnaryPad_length, List.length_range] at h
  have hGSliceRec : ∀ t < s ^ 4,
      sliceList (List.ofFn a) (s ^ 4 + t * (3 * s + 3)) (List.range (3 * s + 3)) =
        encCand (List.range s) (chosenFinal[t]?.getD defaultCand) := by
    intro t ht
    have hchFlat : chosenFinal.flatMap (encCand (List.range s)) =
        (List.range (s ^ 4)).flatMap (fun j => encCand (List.range s) (chosenFinal[j]?.getD defaultCand)) := by
      have hchList : chosenFinal = (List.range (s ^ 4)).map (fun j => chosenFinal[j]?.getD defaultCand) := by
        apply List.ext_getElem
        · simp [hChFinalLen]
        · intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hj1, Option.getD_some]
      conv_lhs => rw [hchList]
      rw [List.flatMap_map]
    have hCandLen : (encCand (List.range s) (chosenFinal[t]?.getD defaultCand)).length = 3 * s + 3 := by
      rw [encCand_length, List.length_range]
    have h := sliceList_eq_of_getElem? (List.ofFn a)
      (encCand (List.range s) (chosenFinal[t]?.getD defaultCand)) (s ^ 4 + t * (3 * s + 3)) (by
        intro u hu
        rw [hCandLen] at hu
        have hposLt : s ^ 4 + t * (3 * s + 3) + u < (runBoost U V ctx).length := by
          rw [hZlen]
          have h1 : t * (3 * s + 3) + u < (t + 1) * (3 * s + 3) := by
            calc t * (3 * s + 3) + u < t * (3 * s + 3) + (3 * s + 3) := by omega
              _ = (t + 1) * (3 * s + 3) := by ring
          have h2 : (t + 1) * (3 * s + 3) ≤ s ^ 4 * (3 * s + 3) := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [hAget _ hposLt, hZeq,
          List.getElem?_append_right (by rw [encUnaryPad_length, List.length_range]; omega),
          encUnaryPad_length, List.length_range,
          show s ^ 4 + t * (3 * s + 3) + u - s ^ 4 = t * (3 * s + 3) + u by omega,
          hchFlat, flatMap_range_getElem? (s ^ 4) (3 * s + 3) _
            (fun j _ => by rw [encCand_length, List.length_range]) ht hu])
    rwa [hCandLen] at h
  have hGVotes : countBool ((List.range (s ^ 4)).map (fun t =>
      evalCandRaw V (decCand s (List.range n) (List.range s)
        (sliceList (List.ofFn a) (s ^ 4 + t * (3 * s + 3)) (List.range (3 * s + 3)))) (List.ofFn x))) =
      L (s ^ 4) x := by
    have hmap : (List.range (s ^ 4)).map (fun t =>
        evalCandRaw V (decCand s (List.range n) (List.range s)
          (sliceList (List.ofFn a) (s ^ 4 + t * (3 * s + 3)) (List.range (3 * s + 3)))) (List.ofFn x)) =
        (List.range (s ^ 4)).map (fun t => H t x) := by
      apply List.map_congr_left
      intro t ht; rw [List.mem_range] at ht
      rw [hGSliceRec t ht]
      have hmem : chosenFinal[t]?.getD defaultCand ∈ chosenFinal := by
        have hlt : t < chosenFinal.length := by rw [hChFinalLen]; exact ht
        rw [List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      rw [decCand_encCand hns (hChValid _ hmem)]
    rw [hmap, countBool_range_eq_card]
  have hGVal : (boostG V (tuple [List.ofFn a, List.ofFn x])).head?.getD false =
      decide (L (s ^ 4) x ≤ M) := by
    unfold boostG
    dsimp only
    rw [hGUnf.1, hGUnf.2, hGFindS, hS4pow, hXLen,
      filterRange_eq_range _ s (by rw [hALen]; exact hsLeR),
      filterRange_eq_range _ (s ^ 4) (by rw [hALen]; exact hs4LeR),
      filterRange_eq_range _ (3 * s + 3) (by rw [hALen]; exact hRecLenLeR),
      hGSliceM, countBool_encUnaryPad (s ^ 4) M hMLeS4, hGVotes]
    rfl
  rw [hGVal, decide_eq_true_eq, hMiff]

lemma boost_partB_opt {n B r s numSeeds seedLen : ℕ}
    (U V : List Bool → List Bool)
    (hsPos : 0 < s) (hrPos : 0 < r)
    (f : Cube n → Bool) (xs : Fin (r ^ 9) → Cube n) (mask : Cube (r ^ 9))
    (seedFn : Fin numSeeds → Cube seedLen) (ctx : BoostCtx)
    (hCtx : ValidCtx (B := B) (s := s) f xs mask seedFn ctx)
    (hP : (Finset.univ.filter (fun i : Fin (r ^ 9) => f (xs i) = true)).Nonempty)
    (hN : (Finset.univ.filter (fun i : Fin (r ^ 9) => f (xs i) = false ∧ mask i = true)).Nonempty) :
    let stFinal := (List.range (s ^ 4)).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
    let H : ℕ → Cube n → Bool := fun t x => evalCandRaw V (stFinal.1.1[t]?.getD defaultCand) (List.ofFn x)
    let L : ℕ → Cube n → ℕ := fun t x => ((Finset.range t).filter (fun j => H j x = true)).card
    let P := Finset.univ.filter (fun i : Fin (r ^ 9) => f (xs i) = true)
    let N := Finset.univ.filter (fun i : Fin (r ^ 9) => f (xs i) = false ∧ mask i = true)
    ∀ t < s ^ 4,
      let c := fun i => L t (xs i)
      let w := fun i => (1 + 1 / (s : ℝ)) ^ c i
      let D := fun h : Cube n → Bool =>
        (∑ i ∈ N, if h (xs i) then (1 : ℝ) else 0) / N.card -
        (∑ i ∈ P, if h (xs i) then w i else 0) / (∑ i ∈ P, w i)
      let m := fun i => if i ∈ P then ⌊w i * r ^ 10 / (∑ j ∈ P, w j)⌋₊ + 1 else 1
      D (H t) < 3 / s →
      (∀ x, |D (fun z => decide (z = x))| < 3 / s) ∧
      (∀ j k l, |D (fun z => z j && z k && z l)| < 3 / s) ∧
      ∀ j, let y := seedFn j
           let v := U (tuple [trainingInput (tuple [unary n, unary B]) f xs,
             List.ofFn mask, vector encNat m, List.ofFn y])
           let u : Cube s := fun i => v[i.val]?.getD false
           |D (fun x => (V (tuple [List.ofFn u, List.ofFn x])).head?.getD false)| < 3 / s := by
  intro stFinal H L P N t ht cFun w D mFun hDHt
  obtain ⟨_, _, _, hWG, _, _⟩ :=
    boost_round_inv U V hrPos f xs mask seedFn ctx hCtx t (by omega)
  set stT := (List.range t).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
  set W : Fin (r ^ 9) → ℕ := fun i => (s + 1) ^ (cFun i) * s ^ (t - cFun i)
  have hLle : ∀ i : Fin (r ^ 9), cFun i ≤ t := fun i =>
    le_trans (Finset.card_filter_le _ _) (by simp)
  have hWreal : ∀ i ∈ P, w i = (W i : ℝ) / (s : ℝ) ^ t := fun i _ =>
    weight_real_eq hsPos (hLle i)
  have hWPos : ∀ i : Fin (r ^ 9), 0 < W i := fun i =>
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos s)) (Nat.pow_pos hsPos)
  have hwPos : ∀ i ∈ P, 0 < w i := fun i _ => by dsimp only [w]; positivity
  have hWTotPos : 0 < ∑ j ∈ P, W j := Finset.sum_pos (fun j _ => hWPos j) hP
  have hwTotEq : (ctx.1.2.1.1.map (fun i =>
      if (ctx.1.1.2[i]?.getD ([], false)).2 then stT.1.2[i]?.getD 0 else 0)).sum = ∑ j ∈ P, W j := by
    rw [hCtx.mIdx]
    have hmap : (List.range (r ^ 9)).map (fun i =>
        if (ctx.1.1.2[i]?.getD ([], false)).2 then stT.1.2[i]?.getD 0 else 0) =
        (List.range (r ^ 9)).map (fun i =>
          if hi : i < r ^ 9 then (if f (xs ⟨i, hi⟩) = true then W ⟨i, hi⟩ else 0) else 0) := by
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      rw [dif_pos hi, hCtx.exGet ⟨i, hi⟩, hWG ⟨i, hi⟩]
    rw [hmap, sum_map_range_fin (g := fun i : Fin (r ^ 9) => if f (xs i) = true then W i else 0),
      ← Finset.sum_filter]
  have hnCardEq : countBool (ctx.1.2.1.1.map (fun i =>
      !(ctx.1.1.2[i]?.getD ([], false)).2 && ctx.1.1.1.2[i]?.getD false)) = N.card := by
    rw [hCtx.mIdx, hCtx.maskEq]
    have hmap : (List.range (r ^ 9)).map (fun i =>
        !(ctx.1.1.2[i]?.getD ([], false)).2 && (List.ofFn mask)[i]?.getD false) =
        (List.range (r ^ 9)).map (fun i =>
          if hi : i < r ^ 9 then (!(f (xs ⟨i, hi⟩)) && mask ⟨i, hi⟩) else false) := by
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      rw [dif_pos hi, hCtx.exGet ⟨i, hi⟩,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn,
        Option.getD_some]
    rw [hmap, countBool_fin_eq_card (P := fun i : Fin (r ^ 9) => !(f (xs i)) && mask i)]
    congr 1; ext i; simp [N, Bool.and_eq_true]
  have hmVecEq : (ctx.1.2.1.1.map (fun i =>
      if (ctx.1.1.2[i]?.getD ([], false)).2 then
        (stT.1.2[i]?.getD 0 * ctx.2.1.2) /
          (ctx.1.2.1.1.map (fun j => if (ctx.1.1.2[j]?.getD ([], false)).2 then stT.1.2[j]?.getD 0 else 0)).sum + 1
      else 1)).flatMap encNat = vector encNat mFun := by
    unfold vector
    congr 1
    rw [hwTotEq, hCtx.mIdx, hCtx.r10Val, list_ofFn_eq_map_range mFun 1]
    apply List.map_congr_left
    intro i hi; rw [List.mem_range] at hi
    rw [dif_pos hi, hCtx.exGet ⟨i, hi⟩, hWG ⟨i, hi⟩]
    dsimp only [mFun]
    by_cases hf : f (xs ⟨i, hi⟩) = true
    · have hiP : ⟨i, hi⟩ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
      rw [if_pos hf, if_pos hiP, m_floor_eq hsPos P W w hWreal hWTotPos hiP]
    · have hiP : ⟨i, hi⟩ ∉ P := fun hmem => hf (Finset.mem_filter.mp hmem).2
      rw [if_neg hf, if_neg hiP]
  set best := (boostStep U V ctx stT).1.1.getLast (by simp [boostStep])
  have hPick := boostStep_chosen_getElem?_eq U V ctx ht
  have hHtEq : ∀ x : Cube n, H t x = evalCandRaw V best (List.ofFn x) := by
    intro x; dsimp only [H]; rw [hPick.1, hPick.2.2, Option.getD_some]
  have hCandsNe : buildCands U ctx (vector encNat mFun) ≠ [] := by
    intro hnil
    have hpos : 0 < r ^ 9 := Nat.pow_pos hrPos
    have h0lt : 0 < ctx.1.1.2.length := by rw [hCtx.exLen]; exact hpos
    have hex0 : ctx.1.1.2[0]'h0lt ∈ ctx.1.1.2 := List.getElem_mem h0lt
    have hmem : ((0, false), ((ctx.1.1.2[0]'h0lt).1, ((0, 0), 0))) ∈ buildCands U ctx (vector encNat mFun) := by
      unfold buildCands
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl (Or.inl ⟨ctx.1.1.2[0]'h0lt, hex0, Or.inl rfl⟩)
    rw [hnil] at hmem; simp at hmem
  have hOpt : ∀ c ∈ buildCands U ctx (vector encNat mFun),
      D (fun x => evalCandRaw V c (List.ofFn x)) ≤ D (H t) := by
    intro c hc
    set sc := fun c' => scoreCand V ctx.1.1.2 (List.ofFn mask) (List.range (r ^ 9))
      stT.1.2 (∑ j ∈ P, W j) N.card c'
    have hBestEqPick : best = pickBest ((buildCands U ctx (vector encNat mFun)).map (fun c' => (c', sc c'))) := by
      dsimp only [best, boostStep]
      rw [List.getLast_append_singleton, ← hmVecEq, hwTotEq, hnCardEq, hCtx.maskEq, hCtx.mIdx]
    have hScNe : ((buildCands U ctx (vector encNat mFun)).map (fun c' => (c', sc c'))) ≠ [] := by
      simp [hCandsNe]
    obtain ⟨p, hpMem, hpEq, hpMax⟩ := pickBest_spec hScNe
    simp only [List.mem_map] at hpMem
    obtain ⟨cBest, _, rfl⟩ := hpMem
    have hBestId : cBest = best := by rw [hBestEqPick, ← hpEq]
    have hScLe : sc c ≤ sc best := by
      rw [← hBestId]
      exact hpMax (c, sc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hScC := scoreCand_real_eq hsPos V f xs mask ctx.1.1.2 hCtx.exLen hCtx.exGet
      stT.1.2 W hWG P N rfl rfl hN hWTotPos w hWreal c
    have hScB := scoreCand_real_eq hsPos V f xs mask ctx.1.1.2 hCtx.exLen hCtx.exGet
      stT.1.2 W hWG P N rfl rfl hN hWTotPos w hWreal best
    have hScLeR : ((sc c : ℕ) : ℝ) ≤ ((sc best : ℕ) : ℝ) := Nat.cast_le.mpr hScLe
    have hFacPos : (0 : ℝ) < (N.card : ℝ) * ((∑ j ∈ P, W j : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hN)) (Nat.cast_pos.mpr hWTotPos)
    have hFnBest : (fun x : Cube n => evalCandRaw V best (List.ofFn x)) = H t :=
      funext (fun x => (hHtEq x).symm)
    have hDH : D (fun x => evalCandRaw V best (List.ofFn x)) = D (H t) := congrArg D hFnBest
    have h1 : (N.card : ℝ) * ((∑ j ∈ P, W j : ℕ) : ℝ) * (1 + D (fun x => evalCandRaw V c (List.ofFn x))) ≤
        (N.card : ℝ) * ((∑ j ∈ P, W j : ℕ) : ℝ) * (1 + D (H t)) := by
      rw [← hScC, ← hDH, ← hScB]; exact hScLeR
    have h2 := le_of_mul_le_mul_left h1 hFacPos
    linarith
  have hAbsOfPair : ∀ (tag : ℕ) (wArg : List Bool) (trip : (ℕ × ℕ) × ℕ),
      ((tag, false), (wArg, trip)) ∈ buildCands U ctx (vector encNat mFun) →
      ((tag, true), (wArg, trip)) ∈ buildCands U ctx (vector encNat mFun) →
      |D (fun x => evalCandRaw V ((tag, false), (wArg, trip)) (List.ofFn x))| < 3 / (s : ℝ) := by
    intro tag wArg trip hPos hNeg
    have h1 := lt_of_le_of_lt (hOpt _ hPos) hDHt
    have h2 := lt_of_le_of_lt (hOpt _ hNeg) hDHt
    have hEqNeg : (fun x : Cube n => evalCandRaw V ((tag, true), (wArg, trip)) (List.ofFn x)) =
        (fun x : Cube n => !(evalCandRaw V ((tag, false), (wArg, trip)) (List.ofFn x))) := by
      funext x; exact evalCandRaw_neg_pol V tag wArg trip (List.ofFn x)
    have hDnot : D (fun x => !(evalCandRaw V ((tag, false), (wArg, trip)) (List.ofFn x))) =
        - D (fun x => evalCandRaw V ((tag, false), (wArg, trip)) (List.ofFn x)) :=
      D_not xs P N hP hN w hwPos (fun x => evalCandRaw V ((tag, false), (wArg, trip)) (List.ofFn x))
    rw [hEqNeg, hDnot] at h2
    exact abs_lt.mpr ⟨by linarith, h1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hex : ∃ i : Fin (r ^ 9), xs i = x
    · obtain ⟨i, rfl⟩ := hex
      have hExMem : (List.ofFn (xs i), f (xs i)) ∈ ctx.1.1.2 := by
        have hi : i.val < ctx.1.1.2.length := by rw [hCtx.exLen]; exact i.isLt
        have hg := hCtx.exGet i
        rw [List.getElem?_eq_getElem hi, Option.getD_some] at hg
        rw [← hg]; exact List.getElem_mem hi
      have hIn : ∀ pol : Bool,
          ((0, pol), (List.ofFn (xs i), ((0, 0), 0))) ∈ buildCands U ctx (vector encNat mFun) := by
        intro pol; unfold buildCands
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        cases pol
        · exact Or.inl (Or.inl ⟨_, hExMem, Or.inl rfl⟩)
        · exact Or.inl (Or.inl ⟨_, hExMem, Or.inr rfl⟩)
      have hFnEq : (fun z : Cube n => decide (z = xs i)) =
          (fun z : Cube n => evalCandRaw V ((0, false), (List.ofFn (xs i), ((0, 0), 0))) (List.ofFn z)) := by
        funext z
        simp only [evalCandRaw, decide_true, ↓reduceIte, Bool.false_eq_true]
        exact decide_eq_decide.mpr ⟨fun h => by rw [h], fun h => ofFn_injective h⟩
      have hRes := hAbsOfPair 0 (List.ofFn (xs i)) ((0, 0), 0) (hIn false) (hIn true)
      rw [← hFnEq] at hRes; exact hRes
    · push Not at hex
      have hD0 : D (fun z => decide (z = x)) = 0 := by
        dsimp only [D]
        have h1 : ∀ i : Fin (r ^ 9), decide (xs i = x) = false := fun i => decide_eq_false (hex i)
        simp [h1]
      rw [hD0, abs_zero]
      positivity
  · intro j k l
    have hIn : ∀ pol : Bool,
        ((1, pol), ([], ((j.val, k.val), l.val))) ∈ buildCands U ctx (vector encNat mFun) := by
      intro pol; unfold buildCands
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        hCtx.nIdx, List.mem_range]
      cases pol
      · exact Or.inl (Or.inr ⟨j.val, j.isLt, k.val, k.isLt, l.val, l.isLt, Or.inl rfl⟩)
      · exact Or.inl (Or.inr ⟨j.val, j.isLt, k.val, k.isLt, l.val, l.isLt, Or.inr rfl⟩)
    have hFnEq : (fun z : Cube n => z j && z k && z l) =
        (fun z : Cube n => evalCandRaw V ((1, false), ([], ((j.val, k.val), l.val))) (List.ofFn z)) := by
      funext z
      unfold evalCandRaw
      dsimp only
      rw [show decide (1 = 0) = false from rfl, show decide (1 = 1) = true from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact k.isLt),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact l.isLt),
        List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn,
        Option.getD_some, Option.getD_some, Option.getD_some]
    have hRes := hAbsOfPair 1 [] ((j.val, k.val), l.val) (hIn false) (hIn true)
    rw [← hFnEq] at hRes; exact hRes
  · intro j
    set y := seedFn j
    set v := U (tuple [trainingInput (tuple [unary n, unary B]) f xs,
      List.ofFn mask, vector encNat mFun, List.ofFn y])
    set u : Cube s := fun i => v[i.val]?.getD false
    have hyMem : List.ofFn y ∈ ctx.2.2 := by
      have hj : j.val < ctx.2.2.length := by rw [hCtx.seedsLen]; exact j.isLt
      have hg := hCtx.seedsGet j
      rw [List.getElem?_eq_getElem hj, Option.getD_some] at hg
      rw [← hg]; exact List.getElem_mem hj
    have huEq : sliceList v 0 ctx.1.2.2.1 = List.ofFn u := by
      rw [hCtx.sIdx]
      apply List.ext_getElem
      · simp [sliceList_length, List.length_ofFn]
      · intro i hi1 hi2
        simp only [sliceList, List.getElem_map, List.getElem_range, List.getElem_ofFn, Nat.zero_add]
        rfl
    have hIn : ∀ pol : Bool,
        ((2, pol), (List.ofFn u, ((0, 0), 0))) ∈ buildCands U ctx (vector encNat mFun) := by
      intro pol; unfold buildCands
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine Or.inr ⟨List.ofFn y, hyMem, ?_⟩
      rw [hCtx.tr, hCtx.maskEq, huEq]
      cases pol
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hFnEq : (fun x : Cube n => (V (tuple [List.ofFn u, List.ofFn x])).head?.getD false) =
        (fun x : Cube n => evalCandRaw V ((2, false), (List.ofFn u, ((0, 0), 0))) (List.ofFn x)) := by
      funext x
      simp only [evalCandRaw, show decide (2 = 0) = false from rfl,
        show decide (2 = 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        headD_eq_head?_getD]
    have hRes := hAbsOfPair 2 (List.ofFn u) ((0, 0), 0) (hIn false) (hIn true)
    rw [← hFnEq] at hRes; exact hRes

end OMA.TwoHalfH1R1H2.Sem

/-! ## Part 5: Final Theorem `OMA.solution` -/

open Finset
open OMA.S_g_learn_two_halfspaces_distribution_free
open OMA.TwoHalfH1R1H2.PT OMA.TwoHalfH1R1H2.PT.ComplexityTheory
open OMA.TwoHalfH1R1H2.FPBridge OMA.TwoHalfH1R1H2.Helpers OMA.TwoHalfH1R1H2.Boost OMA.TwoHalfH1R1H2.Sem in
theorem OMA.solution : OMA.R_g_learn_two_halfspaces_distribution_free_R1_H1_R1.H2 := by
  intro U V A b hU hV
  refine ⟨boostF U V A b, boostG V, 3 * A + 3, b + 11,
    FP_of_isPolyTime (isPolyTime_boostF (isPolyTime_of_FP hU) (isPolyTime_of_FP hV) A b),
    FP_of_isPolyTime (isPolyTime_boostG (isPolyTime_of_FP hV)), ?_⟩
  intro n B r hn hnr hr200
  obtain ⟨s, hs1, hs2⟩ := exists_sixth_root r
  have hns : n ≤ s := by
    by_contra hlt; push Not at hlt
    exact (not_le_of_gt hs2) ((Nat.pow_le_pow_left hlt 6).trans hnr)
  have hs200 : 200 ≤ s := by
    by_contra hlt; push Not at hlt
    exact (not_le_of_gt hs2) ((Nat.pow_le_pow_left hlt 6).trans hr200)
  have hsPos : 0 < s := by omega
  have hrPos : 0 < r := lt_of_lt_of_le (Nat.pow_pos hsPos) hs1
  have hCoinSplit := coin_split_le A b r
  set E := makeCoinSplit (r * (r ^ 10 + 2)) (polyBound A b r) (polyBound (3 * A + 3) (b + 11) r) hCoinSplit.1
  refine ⟨s, polyBound (3 * A + 3) (b + 11) r - (r * (r ^ 10 + 2)) * polyBound A b r, hs1, hs2, E, ?_⟩
  intro f xs mask coins P N hP hN
  have hCtx := parseBoostInput_valid A b n B r s hs1 hs2 hr200 f xs mask coins
  set ctx := parseBoostInput A b (tuple [trainingInput (tuple [unary n, unary B]) f xs,
    List.ofFn mask, List.ofFn coins])
  set stFinal := (List.range (s ^ 4)).foldl (fun st _ => boostStep U V ctx st) (initBoostState ctx)
  let H : ℕ → Cube n → Bool := fun t x => evalCandRaw V (stFinal.1.1[t]?.getD defaultCand) (List.ofFn x)
  exact ⟨H,
    boost_partA_G U V hs1 hs2 hns hs200 f xs mask (E coins).1 ctx hCtx hP,
    boost_partB_opt U V hsPos hrPos f xs mask (E coins).1 ctx hCtx hP hN⟩
