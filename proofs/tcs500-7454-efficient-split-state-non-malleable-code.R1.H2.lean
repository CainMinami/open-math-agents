import OMAReductions.R_tcs500_7454_efficient_split_state_non_malleable_code_R1
import Mathlib

/-!
Split-State Non-Malleable Code Sampler, Explicit GF(2^m) Linear-Subspace Code,
and Polynomial-Time Implementation

Proves `OMA.R_tcs500_7454_efficient_split_state_non_malleable_code_R1.H2`:
Given any polynomial-time tag function `T : S k -> S k -> U k`, constructs a
polynomial-time encoder `e` (`budget e k = 7 * (k + 1)^2`) and decoder `d`
implementing an exact split-state code of codeword width `w k = k + 2 * r k + b k`
using an explicit binary extension field `GF(2^m) = GF(2^q)[Y] / (Y^(2*3^a) + Y^(3^a) + 1)`
(`q in {11, 13, 17, 19, 23, 25, 29, 31}`, `0.76 * r k < m <= r k`), an affine-subspace
sampler `(X, Y)` with exact algebraic recovery `D`, and a real-valued Walsh-Parseval
variance bound.
-/

-- Credit: @fullstackzach

/-! ## Part 1: Finite-Alphabet Polynomial-Time TM2 Library -/
-- PolyTime TM2 library: Formal Conjectures, Robert Thomas Collins (MIT), and @istamenkovic
-- Adapted here to carry `∀ k, Finite (m.tm.Γ k)` through every combinator.

namespace OMA.NMC7454H2.PT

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

end OMA.NMC7454H2.PT

/-! ## Part 3: Bridge from `IsPolyTime` to `PolyTimeBool` + Extra Combinators -/

namespace OMA.NMC7454H2.PolyBridge

open Computability Turing StateTransition OMA.NMC7454H2.PT
open OMA.NMC7454H2.PT.BitstringEncoding
open OMA.NMC7454H2.PT.ComplexityTheory
open OMA.NMC7454H2.PT.PolyTimeLib
open OMA.NMC7454H2.PT.PolyTimeRatLib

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

end OMA.NMC7454H2.PolyBridge

/-! ## Part 2: Exact Two-Way Simulation Bridge `FP ↔ IsPolyTime` -/

namespace OMA.NMC7454H2.FPBridge

open Computability Turing StateTransition
open OMA.NMC7454H2.PT OMA.NMC7454H2.PT.BitstringEncoding
open OMA.NMC7454H2.PT.ComplexityTheory OMA.NMC7454H2.PT.PolyTimeLib OMA.NMC7454H2.PT.PolyTimeRatLib
open OMA.NMC7454H2.PolyBridge
open OMA.S_tcs500_7454_efficient_split_state_non_malleable_code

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

/-! ### 2D. Exact Isomorphism between `Device`/`polyTime` and `TM`/`FP` -/

def moveOfDir : Direction → Move
  | .back => .left
  | .hold => .stay
  | .forward => .right

def dirOfMove : Move → Direction
  | .left => .back
  | .stay => .hold
  | .right => .forward

abbrev toTM (d : Device) : TM where
  states := d.q
  symbols := d.a
  tapes := d.t
  table := fun q syms _ =>
    match d.rule q syms with
    | none => .halt
    | some (q1, act, bit) =>
      .step q1 (fun i => (act i).1) (fun i => moveOfDir (act i).2) bit

def ofTM (M : TM) : Device where
  q := M.states
  t := M.tapes
  a := M.symbols
  rule := fun st syms =>
    match M.table st syms false with
    | .halt => none
    | .step next wr mv out =>
      some (next, fun i => (wr i, dirOfMove (mv i)), out)

lemma moveOfDir_pos (z : ℤ) (d : Direction) :
    (match moveOfDir d with
      | .left => z - 1
      | .stay => z
      | .right => z + 1) = z + shift d := by
  cases d <;> dsimp [moveOfDir, shift] <;> ring

lemma dirOfMove_pos (z : ℤ) (m : Move) :
    z + shift (dirOfMove m) =
      (match m with
        | .left => z - 1
        | .stay => z
        | .right => z + 1) := by
  cases m <;> dsimp [dirOfMove, shift] <;> ring

lemma rev_opt_toList_append (bit : Option Bool) (rev : List Bool) :
    (bit.toList ++ rev).reverse = rev.reverse ++ bit.toList := by
  cases bit <;> simp

lemma execute_eq_sim_toTM (d : Device) :
    ∀ (fuel : ℕ) (st : Fin (d.q + 1)) (tape : Fin (d.t + 1) → ℤ → Fin (d.a + 3))
      (out : Bits) (cfg : Config (toTM d)),
      st = cfg.q →
      (∀ i j, tape i j = cfg.cells i (cfg.head i + j)) →
      out = cfg.revOutput.reverse →
      execute d fuel st tape out = sim (toTM d) fuel (fun _ => false) cfg := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro st tape out cfg hq ht hw
    dsimp only [execute, sim]
    have h0 : (fun i => tape i 0) = (fun i => cfg.cells i (cfg.head i)) := by
      funext i; rw [ht i 0, add_zero]
    rw [hq, h0]
    cases hrule : d.rule cfg.q (fun i => cfg.cells i (cfg.head i)) with
    | none => simp [hw]
    | some val =>
      rcases val with ⟨q1, act, bit⟩
      dsimp only
      apply ih
      · rfl
      · intro i j
        dsimp only
        rw [moveOfDir_pos]
        have hidx : cfg.head i + shift (act i).2 + j = cfg.head i + (j + shift (act i).2) := by omega
        rw [hidx]
        by_cases hzero : j + shift (act i).2 = 0
        · rw [if_pos hzero, hzero, add_zero, if_pos rfl]
        · have hne : cfg.head i + (j + shift (act i).2) ≠ cfg.head i := by omega
          rw [if_neg hzero, if_neg hne, ht i (j + shift (act i).2)]
      · rw [rev_opt_toList_append, hw]

lemma execute_ofTM_eq_sim (M : TM) :
    ∀ (fuel : ℕ) (st : Fin (M.states + 1)) (tape : Fin (M.tapes + 1) → ℤ → Fin (M.symbols + 3))
      (out : Bits) (cfg : Config M),
      st = cfg.q →
      (∀ i j, tape i j = cfg.cells i (cfg.head i + j)) →
      out = cfg.revOutput.reverse →
      execute (ofTM M) fuel st tape out = sim M fuel (fun _ => false) cfg := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro st tape out cfg hq ht hw
    simp only [execute, sim, ofTM]
    have h0 : (fun i => tape i 0) = (fun i => cfg.cells i (cfg.head i)) := by
      funext i; rw [ht i 0, add_zero]
    rw [hq, h0]
    cases htab : M.table cfg.q (fun i => cfg.cells i (cfg.head i)) false with
    | halt => simp [hw]
    | step next wr mv outb =>
      dsimp only
      apply ih
      · rfl
      · intro i j
        dsimp only
        rw [← dirOfMove_pos]
        have hidx : cfg.head i + shift (dirOfMove (mv i)) + j =
            cfg.head i + (j + shift (dirOfMove (mv i))) := by omega
        rw [hidx]
        by_cases hzero : j + shift (dirOfMove (mv i)) = 0
        · rw [if_pos hzero, hzero, add_zero, if_pos rfl]
        · have hne : cfg.head i + (j + shift (dirOfMove (mv i))) ≠ cfg.head i := by omega
          rw [if_neg hzero, if_neg hne, ht i (j + shift (dirOfMove (mv i)))]
      · rw [rev_opt_toList_append, hw]

lemma loadInput_eq_initial_cells (d : Device) (x : Bits) (i : Fin (d.t + 1)) (j : ℤ) :
    loadInput d x i j = (initial (toTM d) x).cells i ((initial (toTM d) x).head i + j) := by
  dsimp only [loadInput, initial, toTM]
  rw [zero_add]
  by_cases h : i = 0 ∧ 0 ≤ j
  · have hnot : ¬ (i ≠ 0 ∨ j < 0) := by intro hc; rcases hc with h1 | h2; exact h1 h.1; omega
    rw [if_neg hnot, if_pos h]
    cases x[j.toNat]? with
    | none => rfl
    | some b => cases b <;> rfl
  · have hor : i ≠ 0 ∨ j < 0 := by
      by_cases hi : i = 0
      · right; have : ¬ (0 ≤ j) := fun hj => h ⟨hi, hj⟩; omega
      · exact Or.inl hi
    rw [if_pos hor, if_neg h]

lemma loadInput_ofTM_eq_initial_cells (M : TM) (x : Bits) (i : Fin (M.tapes + 1)) (j : ℤ) :
    loadInput (ofTM M) x i j = (initial M x).cells i ((initial M x).head i + j) := by
  dsimp only [loadInput, initial, ofTM]
  rw [zero_add]
  by_cases h : i = 0 ∧ 0 ≤ j
  · have hnot : ¬ (i ≠ 0 ∨ j < 0) := by intro hc; rcases hc with h1 | h2; exact h1 h.1; omega
    rw [if_neg hnot, if_pos h]
    cases x[j.toNat]? with
    | none => rfl
    | some b => cases b <;> rfl
  · have hor : i ≠ 0 ∨ j < 0 := by
      by_cases hi : i = 0
      · right; have : ¬ (0 ≤ j) := fun hj => h ⟨hi, hj⟩; omega
      · exact Or.inl hi
    rw [if_pos hor, if_neg h]

theorem isPolyTime_of_polyTime {f : Bits → Bits} (hf : polyTime f) : IsPolyTime f := by
  obtain ⟨d, c, e, hd⟩ := hf
  apply isPolyTime_of_FP
  refine ⟨toTM d, c, e, fun x => ?_⟩
  unfold det polyBound
  rw [← execute_eq_sim_toTM d (c * (x.length + 1) ^ e) 0 (loadInput d x) [] (initial (toTM d) x)
    rfl (loadInput_eq_initial_cells d x) rfl]
  exact hd x

theorem polyTime_of_isPolyTime {f : Bits → Bits} (hf : IsPolyTime f) : polyTime f := by
  obtain ⟨M, B, k, hM⟩ := FP_of_isPolyTime hf
  refine ⟨ofTM M, B, k, fun x => ?_⟩
  exact (execute_ofTM_eq_sim M (B * (x.length + 1) ^ k) 0 (loadInput (ofTM M) x) [] (initial M x)
    rfl (loadInput_ofTM_eq_initial_cells M x) rfl).trans (hM x)

end OMA.NMC7454H2.FPBridge


/-! ## Part 3: Explicit Extension Field `GF(2^m)` and Algebraic Irreducibility -/

namespace OMA.NMC7454H2.GF

open Polynomial
open OMA.S_tcs500_7454_efficient_split_state_non_malleable_code

/-! ### 3A. Parameters `rParam`, `bParam`, `wParam`, and Field Dimension Selection -/

def rParam (k : ℕ) : ℕ := k / Nat.sqrt (Nat.log 2 k)
def bParam (k : ℕ) : ℕ := (Nat.log 2 k) ^ 2
def wParam (k : ℕ) : ℕ := k + 2 * rParam k + bParam k

lemma rParam_le (k : ℕ) : rParam k ≤ k := Nat.div_le_self _ _

def qList : List ℕ := [11, 13, 17, 19, 23, 25, 29, 31]

def pickPow3Step (r : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if 22 * (3 * st.2) ≤ r then (st.1 + 1, 3 * st.2) else st

def pickAPow3 (r : ℕ) : ℕ × ℕ :=
  (List.replicate r true).foldl (fun st _ => pickPow3Step r st) (0, 1)

def pickQ (r s : ℕ) : ℕ :=
  if 2 * 31 * s ≤ r then 31
  else if 2 * 29 * s ≤ r then 29
  else if 2 * 25 * s ≤ r then 25
  else if 2 * 23 * s ≤ r then 23
  else if 2 * 19 * s ≤ r then 19
  else if 2 * 17 * s ≤ r then 17
  else if 2 * 13 * s ≤ r then 13
  else 11

def fieldA (r : ℕ) : ℕ := (pickAPow3 r).1
def fieldS (r : ℕ) : ℕ := (pickAPow3 r).2
def fieldQ (r : ℕ) : ℕ := pickQ r (fieldS r)
def fieldM (r : ℕ) : ℕ := fieldQ r * (2 * fieldS r)

lemma pow3_gt (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

lemma pickAPow3_foldl_inv (r : ℕ) (n : ℕ) (st : ℕ × ℕ)
    (h1 : st.2 = 3 ^ st.1) (h2 : 22 * st.2 ≤ r) :
    let res := (List.replicate n true).foldl (fun s _ => pickPow3Step r s) st
    res.2 = 3 ^ res.1 ∧ 22 * res.2 ≤ r ∧
      (st.1 + n ≥ r → r < 66 * res.2) := by
  induction n generalizing st with
  | zero =>
    simp only [List.replicate_zero, List.foldl_nil]
    refine ⟨h1, h2, fun hge => ?_⟩
    have hgt : r < 3 ^ st.1 := lt_of_le_of_lt (by omega) (pow3_gt st.1)
    rw [h1]
    omega
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    by_cases hstep : 22 * (3 * st.2) ≤ r
    · have hst : pickPow3Step r st = (st.1 + 1, 3 * st.2) := if_pos hstep
      rw [hst]
      have h1' : 3 * st.2 = 3 ^ (st.1 + 1) := by rw [h1, pow_succ, mul_comm]
      have hrec := ih (st.1 + 1, 3 * st.2) h1' hstep
      refine ⟨hrec.1, hrec.2.1, fun hge => hrec.2.2 (by omega)⟩
    · have hst : pickPow3Step r st = st := if_neg hstep
      rw [hst]
      have hfix : ∀ m, (List.replicate m true).foldl (fun s _ => pickPow3Step r s) st = st := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [List.replicate_succ, List.foldl_cons, hst]
          exact ihm
      rw [hfix n]
      exact ⟨h1, h2, fun _ => by omega⟩

lemma pickAPow3_spec {r : ℕ} (hr : 22 ≤ r) :
    fieldS r = 3 ^ fieldA r ∧ 22 * fieldS r ≤ r ∧ r < 66 * fieldS r := by
  have h := pickAPow3_foldl_inv r r (0, 1) rfl (by omega)
  exact ⟨h.1, h.2.1, h.2.2 (by omega)⟩

lemma fieldQ_mem (r : ℕ) : fieldQ r ∈ qList := by
  dsimp only [fieldQ, pickQ, qList]
  repeat' split_ifs <;> simp

lemma fieldQ_coprime_six (q : ℕ) (hq : q ∈ qList) : Nat.Coprime q 6 := by
  simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma fieldQ_coprime_two_mul_pow3 (q : ℕ) (hq : q ∈ qList) (a : ℕ) :
    Nat.Coprime q (2 * 3 ^ a) := by
  have hc := fieldQ_coprime_six q hq
  have h2 : Nat.Coprime q 2 := hc.coprime_dvd_right (by decide : 2 ∣ 6)
  have h3 : Nat.Coprime q 3 := hc.coprime_dvd_right (by decide : 3 ∣ 6)
  exact h2.mul_right (h3.pow_right a)

lemma fieldM_bounds {r : ℕ} (hr : 22 ≤ r) :
    fieldM r ≤ r ∧ 13 * r < 17 * fieldM r ∧ 22 ≤ fieldM r := by
  obtain ⟨hS, hLo, hHi⟩ := pickAPow3_spec hr
  have hsPos : 1 ≤ fieldS r := by rw [hS]; exact Nat.one_le_pow _ _ (by decide)
  dsimp only [fieldM, fieldQ, pickQ]
  split_ifs <;> omega

/-! ### 3B. Bit-Level Arithmetic over `GF(2)` and `GF(2^q)` -/

def xorBits (a b : Bits) : Bits := List.zipWith xor a b

lemma xorBits_length (a b : Bits) : (xorBits a b).length = min a.length b.length :=
  List.length_zipWith

lemma xorBits_length_eq {a b : Bits} {n : ℕ} (ha : a.length = n) (hb : b.length = n) :
    (xorBits a b).length = n := by
  rw [xorBits_length, ha, hb, min_self]

lemma xorBits_getElem {a b : Bits} {i : ℕ} (hi : i < (xorBits a b).length) :
    (xorBits a b)[i] = xor (a[i]'(by rw [xorBits_length] at hi; omega))
      (b[i]'(by rw [xorBits_length] at hi; omega)) := by
  simp [xorBits]

noncomputable def bitsToPoly : Bits → Polynomial (ZMod 2)
  | [] => 0
  | b :: bs => C (if b then (1 : ZMod 2) else 0) + X * bitsToPoly bs

lemma bitsToPoly_nil : bitsToPoly [] = 0 := rfl

lemma bitsToPoly_cons (b : Bool) (bs : Bits) :
    bitsToPoly (b :: bs) = C (if b then (1 : ZMod 2) else 0) + X * bitsToPoly bs := rfl

lemma bitsToPoly_replicate_false (n : ℕ) : bitsToPoly (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsToPoly, ih]

lemma bitsToPoly_xorBits {a b : Bits} (h : a.length = b.length) :
    bitsToPoly (xorBits a b) = bitsToPoly a + bitsToPoly b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [xorBits, bitsToPoly]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [xorBits, List.zipWith_cons_cons, bitsToPoly]
      have hih : bitsToPoly (xorBits xs ys) = bitsToPoly xs + bitsToPoly ys := ih h
      dsimp only [xorBits] at hih
      rw [hih]
      have hxy : (if xor x y then (1 : ZMod 2) else 0) =
          (if x then (1 : ZMod 2) else 0) + (if y then (1 : ZMod 2) else 0) := by
        cases x <;> cases y <;> decide
      rw [hxy, map_add]
      ring

lemma bitsToPoly_append (a b : Bits) :
    bitsToPoly (a ++ b) = bitsToPoly a + X ^ a.length * bitsToPoly b := by
  induction a with
  | nil => simp [bitsToPoly]
  | cons x xs ih =>
    simp only [List.cons_append, bitsToPoly, List.length_cons, ih, pow_succ']
    ring

lemma bitsToPoly_coeff (a : Bits) (i : ℕ) :
    (bitsToPoly a).coeff i = if a[i]?.getD false then 1 else 0 := by
  induction a generalizing i with
  | nil => simp [bitsToPoly]
  | cons x xs ih =>
    cases i with
    | zero => cases x <;> simp [bitsToPoly]
    | succ i =>
      simp only [bitsToPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih]
      rfl

lemma bitsToPoly_natDegree_lt {a : Bits} :
    bitsToPoly a = 0 ∨ (bitsToPoly a).natDegree < a.length := by
  by_cases hz : bitsToPoly a = 0
  · exact Or.inl hz
  · right
    rw [Polynomial.natDegree_lt_iff_degree_lt hz, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [bitsToPoly_coeff, List.getElem?_eq_none hm]
    rfl

lemma bitsToPoly_injective {a b : Bits} (hl : a.length = b.length)
    (heq : bitsToPoly a = bitsToPoly b) : a = b := by
  apply List.ext_getElem hl
  intro i hi1 hi2
  have hc := congrArg (fun p => p.coeff i) heq
  rw [bitsToPoly_coeff, bitsToPoly_coeff, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hc
  simp only [Option.getD_some] at hc
  cases ha : a[i] <;> cases hb : b[i] <;> simp_all

def remMask (q : ℕ) : List ℕ :=
  match q with
  | 11 => [0, 2]
  | 13 => [0, 1, 3, 4]
  | 17 => [0, 3]
  | 19 => [0, 1, 2, 5]
  | 23 => [0, 5]
  | 25 => [0, 3]
  | 29 => [0, 2]
  | 31 => [0, 3]
  | _ => [0]

def remPolyBits (q : ℕ) : Bits :=
  (List.range q).map (fun i => decide (i ∈ remMask q))

lemma remPolyBits_length (q : ℕ) : (remPolyBits q).length = q := by
  simp [remPolyBits]

noncomputable def basePoly (q : ℕ) : Polynomial (ZMod 2) :=
  X ^ q + bitsToPoly (remPolyBits q)

lemma basePoly_monic (q : ℕ) : (basePoly q).Monic := by
  unfold basePoly
  have hlt : bitsToPoly (remPolyBits q) = 0 ∨ (bitsToPoly (remPolyBits q)).natDegree < q := by
    have := bitsToPoly_natDegree_lt (a := remPolyBits q)
    simpa [remPolyBits_length] using this
  rcases hlt with h0 | hdeg
  · rw [h0, add_zero]; exact monic_X_pow q
  · exact (monic_X_pow q).add_of_left (degree_lt_degree (by simpa [natDegree_X_pow] using hdeg))

lemma basePoly_natDegree (q : ℕ) : (basePoly q).natDegree = q := by
  unfold basePoly
  have hlt : bitsToPoly (remPolyBits q) = 0 ∨ (bitsToPoly (remPolyBits q)).natDegree < q := by
    have := bitsToPoly_natDegree_lt (a := remPolyBits q)
    simpa [remPolyBits_length] using this
  rcases hlt with h0 | hdeg
  · rw [h0, add_zero, natDegree_X_pow]
  · rw [natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hdeg), natDegree_X_pow]

def xtimeBits (rem a : Bits) : Bits :=
  let top := a.getLastD false
  let shifted := false :: a.dropLast
  if top then xorBits shifted rem else shifted

lemma xtimeBits_length {rem a : Bits} {q : ℕ} (hq : 1 ≤ q) (hr : rem.length = q) (ha : a.length = q) :
    (xtimeBits rem a).length = q := by
  dsimp only [xtimeBits]
  have hsh : (false :: a.dropLast).length = q := by simp [List.length_dropLast, ha]; omega
  split_ifs
  · exact xorBits_length_eq hsh hr
  · exact hsh

lemma bitsToPoly_xtimeBits {q : ℕ} (hq : 1 ≤ q) (a : Bits) (ha : a.length = q) :
    AdjoinRoot.mk (basePoly q) (bitsToPoly (xtimeBits (remPolyBits q) a)) =
      AdjoinRoot.root (basePoly q) * AdjoinRoot.mk (basePoly q) (bitsToPoly a) := by
  have hne : a ≠ [] := by intro h; simp [h] at ha; omega
  have hsplit : a = a.dropLast ++ [a.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hlast : a.getLastD false = a.getLast hne := by
    clear hsplit ha
    induction a with
    | nil => exact (hne rfl).elim
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => exact ih (by simp)
  have hdl : a.dropLast.length = q - 1 := by simp [List.length_dropLast, ha]
  have hshL : (false :: a.dropLast).length = q := by simp [hdl]; omega
  have hpolyA : bitsToPoly a = bitsToPoly a.dropLast +
      X ^ (q - 1) * C (if a.getLast hne then (1 : ZMod 2) else 0) := by
    conv_lhs => rw [hsplit]
    rw [bitsToPoly_append, hdl]
    simp [bitsToPoly]
  have hXmul : X * bitsToPoly a = bitsToPoly (false :: a.dropLast) +
      X ^ q * C (if a.getLast hne then (1 : ZMod 2) else 0) := by
    rw [hpolyA, bitsToPoly_cons]
    have hpow : X * X ^ (q - 1) = (X : Polynomial (ZMod 2)) ^ q := by
      rw [← pow_succ', Nat.sub_add_cancel hq]
    simp only [Bool.false_eq_true, ↓reduceIte, map_zero, zero_add, mul_add]
    rw [← mul_assoc, hpow]
  have hbase0 : AdjoinRoot.mk (basePoly q) (basePoly q) = 0 := AdjoinRoot.mk_self
  have hXpow : AdjoinRoot.mk (basePoly q) (X ^ q) =
      AdjoinRoot.mk (basePoly q) (bitsToPoly (remPolyBits q)) := by
    have hsum : AdjoinRoot.mk (basePoly q) (X ^ q) +
        AdjoinRoot.mk (basePoly q) (bitsToPoly (remPolyBits q)) = 0 := by
      rw [← map_add]; exact hbase0
    have h2 : ∀ z : AdjoinRoot (basePoly q), z + z = 0 := fun z => by
      have h11 : (1 + 1 : ZMod 2) = 0 := rfl
      calc z + z = (1 + 1 : AdjoinRoot (basePoly q)) * z := by ring
        _ = AdjoinRoot.of (basePoly q) (1 + 1 : ZMod 2) * z := by simp
        _ = 0 := by rw [h11, map_zero, zero_mul]
    calc AdjoinRoot.mk (basePoly q) (X ^ q)
        = AdjoinRoot.mk (basePoly q) (X ^ q) +
            (AdjoinRoot.mk (basePoly q) (bitsToPoly (remPolyBits q)) +
             AdjoinRoot.mk (basePoly q) (bitsToPoly (remPolyBits q))) := by rw [h2, add_zero]
      _ = (AdjoinRoot.mk (basePoly q) (X ^ q) +
            AdjoinRoot.mk (basePoly q) (bitsToPoly (remPolyBits q))) +
            AdjoinRoot.mk (basePoly q) (bitsToPoly (remPolyBits q)) := by ring
      _ = AdjoinRoot.mk (basePoly q) (bitsToPoly (remPolyBits q)) := by rw [hsum, zero_add]
  dsimp only [xtimeBits]
  rw [hlast]
  cases htop : a.getLast hne
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [htop] at hXmul
    simp only [Bool.false_eq_true, ↓reduceIte, map_zero, mul_zero, add_zero] at hXmul
    rw [← hXmul, map_mul, AdjoinRoot.mk_X]
  · simp only [↓reduceIte]
    rw [htop] at hXmul
    simp only [↓reduceIte, map_one, mul_one] at hXmul
    rw [bitsToPoly_xorBits (by rw [hshL, remPolyBits_length]), map_add, ← hXpow, ← map_add, ← hXmul,
      map_mul, AdjoinRoot.mk_X]

def gfqMulBits (rem a b : Bits) : Bits :=
  (b.foldl (fun st bit =>
    let acc := if bit then xorBits st.1 st.2 else st.1
    (acc, xtimeBits rem st.2)) (List.replicate a.length false, a)).1

lemma gfqMulBits_foldl_spec {q : ℕ} (hq : 1 ≤ q) (b : Bits) :
    ∀ (acc cur : Bits), acc.length = q → cur.length = q →
      let res := b.foldl (fun st bit =>
        let acc' := if bit then xorBits st.1 st.2 else st.1
        (acc', xtimeBits (remPolyBits q) st.2)) (acc, cur)
      res.1.length = q ∧ res.2.length = q ∧
      AdjoinRoot.mk (basePoly q) (bitsToPoly res.1) =
        AdjoinRoot.mk (basePoly q) (bitsToPoly acc) +
          AdjoinRoot.mk (basePoly q) (bitsToPoly cur) * AdjoinRoot.mk (basePoly q) (bitsToPoly b) := by
  induction b with
  | nil =>
    intro acc cur hacc hcur
    simp [bitsToPoly, hacc, hcur]
  | cons bit bs ih =>
    intro acc cur hacc hcur
    simp only [List.foldl_cons]
    have hacc' : (if bit then xorBits acc cur else acc).length = q := by
      split_ifs
      · exact xorBits_length_eq hacc hcur
      · exact hacc
    have hcur' : (xtimeBits (remPolyBits q) cur).length = q :=
      xtimeBits_length hq (remPolyBits_length q) hcur
    have hrec := ih _ _ hacc' hcur'
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    rw [hrec.2.2, bitsToPoly_xtimeBits hq cur hcur, bitsToPoly_cons, map_add, map_mul, AdjoinRoot.mk_X]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, map_zero, zero_add]
      ring
    · simp only [↓reduceIte, map_one]
      rw [bitsToPoly_xorBits (by rw [hacc, hcur]), map_add]
      ring

lemma gfqMulBits_length {q : ℕ} (hq : 1 ≤ q) {a b : Bits} (ha : a.length = q) :
    (gfqMulBits (remPolyBits q) a b).length = q := by
  unfold gfqMulBits
  have h := gfqMulBits_foldl_spec hq b (List.replicate a.length false) a (by simp [ha]) ha
  exact h.1

lemma bitsToPoly_gfqMulBits {q : ℕ} (hq : 1 ≤ q) {a b : Bits} (ha : a.length = q) :
    AdjoinRoot.mk (basePoly q) (bitsToPoly (gfqMulBits (remPolyBits q) a b)) =
      AdjoinRoot.mk (basePoly q) (bitsToPoly a) * AdjoinRoot.mk (basePoly q) (bitsToPoly b) := by
  unfold gfqMulBits
  have h := gfqMulBits_foldl_spec hq b (List.replicate a.length false) a (by simp [ha]) ha
  rw [h.2.2, bitsToPoly_replicate_false, map_zero, zero_add]

/-! ### 3C. Irreducibility of All 8 Base Polynomials `basePoly q` -/

def xBits (q : ℕ) : Bits := (List.range q).map (fun i => decide (i = 1))

def oneBits (q : ℕ) : Bits := (List.range q).map (fun i => decide (i = 0))

lemma xBits_length (q : ℕ) : (xBits q).length = q := by simp [xBits]

lemma oneBits_length (q : ℕ) : (oneBits q).length = q := by simp [oneBits]

lemma bitsToPoly_xBits {q : ℕ} (hq : 2 ≤ q) : bitsToPoly (xBits q) = X := by
  ext i
  rw [bitsToPoly_coeff, coeff_X]
  by_cases hi : i < q
  · rw [List.getElem?_eq_getElem (by simp [xBits, hi])]
    simp only [xBits, List.getElem_map, List.getElem_range, Option.getD_some]
    by_cases h1 : i = 1
    · subst h1; simp
    · have hne : 1 ≠ i := fun h => h1 h.symm
      simp [h1, hne]
  · rw [List.getElem?_eq_none (by simp [xBits]; omega)]
    have hne : 1 ≠ i := by omega
    simp [hne]

lemma bitsToPoly_oneBits {q : ℕ} (hq : 1 ≤ q) : bitsToPoly (oneBits q) = 1 := by
  ext i
  rw [bitsToPoly_coeff, coeff_one]
  by_cases hi : i < q
  · rw [List.getElem?_eq_getElem (by simp [oneBits, hi])]
    simp only [oneBits, List.getElem_map, List.getElem_range, Option.getD_some]
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [h0]
  · rw [List.getElem?_eq_none (by simp [oneBits]; omega)]
    simp [show i ≠ 0 by omega]

def sqPowBits (rem x : Bits) : ℕ → Bits
  | 0 => x
  | n + 1 =>
    let y := sqPowBits rem x n
    gfqMulBits rem y y

lemma sqPowBits_spec {q : ℕ} (hq : 1 ≤ q) (x : Bits) (hx : x.length = q) (n : ℕ) :
    (sqPowBits (remPolyBits q) x n).length = q ∧
    AdjoinRoot.mk (basePoly q) (bitsToPoly (sqPowBits (remPolyBits q) x n)) =
      (AdjoinRoot.mk (basePoly q) (bitsToPoly x)) ^ (2 ^ n) := by
  induction n with
  | zero => simp [sqPowBits, hx]
  | succ n ih =>
    simp only [sqPowBits]
    refine ⟨gfqMulBits_length hq ih.1, ?_⟩
    rw [bitsToPoly_gfqMulBits hq ih.1, ih.2, pow_succ, pow_mul, sq]

lemma sqPowBits_check :
    ∀ q ∈ qList, sqPowBits (remPolyBits q) (xBits q) q = xBits q := by
  decide

lemma q25_bezout_check :
    let r5 := xorBits (sqPowBits (remPolyBits 25) (xBits 25) 5) (xBits 25)
    let v25 := (List.range 25).map (fun i => Nat.testBit 0xc8fb1d i)
    gfqMulBits (remPolyBits 25) v25 r5 = oneBits 25 := by
  decide

lemma basePoly_eval_zero_and_one (q : ℕ) (hq : q ∈ qList) :
    (basePoly q).eval 0 = 1 ∧ (basePoly q).eval 1 = 1 := by
  have heval : ∀ (l : Bits), (bitsToPoly l).eval 0 = (if l.headD false then 1 else 0) ∧
      (bitsToPoly l).eval 1 = (if l.count true % 2 = 1 then 1 else 0) := by
    intro l
    induction l with
    | nil => simp [bitsToPoly]
    | cons b bs ih =>
      constructor
      · cases b <;> simp [bitsToPoly]
      · simp only [bitsToPoly, eval_add, eval_C, eval_mul, eval_X, one_mul, ih.2, List.count_cons]
        cases b
        · simp
        · simp only [beq_self_eq_true, ↓reduceIte]
          rcases Nat.mod_two_eq_zero_or_one (bs.count true) with h | h
          · simp [Nat.add_mod, h]
          · simp [Nat.add_mod, h]; rfl
  have hcheck : ∀ q ∈ qList, 1 ≤ q ∧ (remPolyBits q).headD false = true ∧
      (remPolyBits q).count true % 2 = 0 := by decide
  obtain ⟨hq1, h0, h1⟩ := hcheck q hq
  have hq0 : q ≠ 0 := by omega
  have hev := heval (remPolyBits q)
  constructor
  · rw [basePoly, eval_add, eval_pow, eval_X, zero_pow hq0, zero_add, hev.1, h0]; rfl
  · simp only [basePoly, eval_add, eval_pow, eval_X, one_pow, hev.2, h1, Nat.zero_ne_one, ↓reduceIte,
      add_zero]

lemma basePoly_dvd_X_pow_sub_X (q : ℕ) (hq : q ∈ qList) :
    basePoly q ∣ (X ^ (2 ^ q) - X) := by
  have hq2 : 2 ≤ q := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hchk := sqPowBits_check q hq
  have hspec := sqPowBits_spec (by omega : 1 ≤ q) (xBits q) (xBits_length q) q
  have hmk : AdjoinRoot.mk (basePoly q) (X ^ (2 ^ q) - X) = 0 := by
    rw [map_sub, map_pow, AdjoinRoot.mk_X]
    have h1 := hspec.2
    rw [hchk, bitsToPoly_xBits hq2, AdjoinRoot.mk_X] at h1
    rw [← h1, sub_self]
  exact AdjoinRoot.mk_eq_zero.mp hmk

lemma pow_two_sub_one_dvd {d q : ℕ} (hd : 0 < d) (h : (2 ^ d - 1) ∣ (2 ^ q - 1)) : d ∣ q := by
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
  have hmod : ∀ n : ℕ, 2 ^ (n % d) ≡ 2 ^ n [MOD (2 ^ d - 1)] := by
    intro n
    have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    have hstep : 1 ≡ 2 ^ d [MOD (2 ^ d - 1)] :=
      (Nat.modEq_iff_dvd' h2d).mpr (dvd_refl _)
    have hpow : 1 ≡ 2 ^ (d * (n / d)) [MOD (2 ^ d - 1)] := by
      rw [pow_mul]
      simpa using hstep.pow (n / d)
    conv_rhs => rw [hdiv, pow_add]
    simpa [one_mul] using hpow.mul_right (2 ^ (n % d))
  have hq1 : 1 ≡ 2 ^ q [MOD (2 ^ d - 1)] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr h
  have hr1 : 1 ≡ 2 ^ (q % d) [MOD (2 ^ d - 1)] := hq1.trans (hmod q).symm
  have hr_dvd : (2 ^ d - 1) ∣ (2 ^ (q % d) - 1) :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp hr1
  have hr_lt : q % d < d := Nat.mod_lt q hd
  have hpow_lt : 2 ^ (q % d) < 2 ^ d := Nat.pow_lt_pow_right (by decide) hr_lt
  have hr_zero : 2 ^ (q % d) - 1 = 0 := by
    by_contra hne
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hr_dvd
    omega
  have hmod0 : q % d = 0 := by
    by_contra hne
    have hge : 2 ^ 1 ≤ 2 ^ (q % d) := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hne)
    omega
  exact Nat.dvd_of_mod_eq_zero hmod0

lemma finite_adjoinRoot_of_finite {F : Type*} [Field F] [Finite F] {g : Polynomial F} (hg : g ≠ 0) :
    Finite (AdjoinRoot g) := by
  have : Module.Finite F (AdjoinRoot g) := Module.Finite.of_basis (AdjoinRoot.powerBasis hg).basis
  exact Module.finite_of_finite F

lemma natCard_adjoinRoot {F : Type*} [Field F] [Fintype F] {g : Polynomial F} (hg : g ≠ 0) :
    Nat.card (AdjoinRoot g) = (Fintype.card F) ^ g.natDegree := by
  have : Finite (AdjoinRoot g) := finite_adjoinRoot_of_finite hg
  let _ : Fintype (AdjoinRoot g) := Fintype.ofFinite (AdjoinRoot g)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot g)]
  have hfin : Module.finrank F (AdjoinRoot g) = g.natDegree := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis hg).basis, Fintype.card_fin,
      AdjoinRoot.powerBasis_dim]
  rw [hfin]

lemma deg_dvd_of_irred_dvd {g : Polynomial (ZMod 2)} (hg : Irreducible g) {q : ℕ}
    (hdvd : g ∣ (X ^ (2 ^ q) - X)) : g.natDegree ∣ q := by
  have : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  have : Finite K := finite_adjoinRoot_of_finite hg.ne_zero
  let _ : Fintype K := Fintype.ofFinite K
  let α : K := AdjoinRoot.root g
  have hα : α ^ (2 ^ q) = α := by
    have h0 : AdjoinRoot.mk g (X ^ (2 ^ q) - X) = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
    rw [map_sub, map_pow, AdjoinRoot.mk_X] at h0
    exact sub_eq_zero.mp h0
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hadd_pow : ∀ n : ℕ, ∀ x y : K, (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]
  have hall : ∀ x : K, x ^ (2 ^ q) = x := by
    intro x
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, hadd_pow, ih₁, ih₂]
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, mul_pow, ← pow_mul,
        mul_comm k (2 ^ q), pow_mul, hα]
      have hc : (AdjoinRoot.mk g (C c)) ^ (2 ^ q) = AdjoinRoot.mk g (C c) := by
        fin_cases c
        · change (AdjoinRoot.mk g (C (0 : ZMod 2))) ^ (2 ^ q) = AdjoinRoot.mk g (C (0 : ZMod 2))
          rw [map_zero, map_zero, zero_pow (by positivity)]
        · change (AdjoinRoot.mk g (C (1 : ZMod 2))) ^ (2 ^ q) = AdjoinRoot.mk g (C (1 : ZMod 2))
          rw [map_one, map_one, one_pow]
      rw [hc]
  have hd_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hu : IsUnit g := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hc0 : g.coeff 0 ≠ 0 := by
        intro hc
        apply hg.ne_zero
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    exact hg.not_isUnit hu
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcardK : Fintype.card K = 2 ^ g.natDegree := by
    have := natCard_adjoinRoot hg.ne_zero
    rwa [Nat.card_eq_fintype_card, ZMod.card] at this
  have hcardU : Fintype.card Kˣ = 2 ^ g.natDegree - 1 := by
    rw [Fintype.card_units, hcardK]
  have hord : orderOf ζ = 2 ^ g.natDegree - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, hcardU]
  have hζpow : ζ ^ (2 ^ q - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hmul : (ζ : K) * (ζ : K) ^ (2 ^ q - 1) = (ζ : K) * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), hall (ζ : K), mul_one]
    exact mul_left_cancel₀ ζ.ne_zero hmul
  have hdvd_ord : (2 ^ g.natDegree - 1) ∣ (2 ^ q - 1) := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hζpow
  exact pow_two_sub_one_dvd hd_pos hdvd_ord

lemma irred_of_no_small_factor {F : Type*} [Field F] {P : Polynomial F}
    (hP : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (hno : ∀ g : Polynomial F, Irreducible g → g ∣ P → g.natDegree < P.natDegree → False) :
    Irreducible P := by
  have hnotu : ¬ IsUnit P := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg_irred, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hP.ne_zero
  have hgle : g.natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd hP.ne_zero
  have hgeq : g.natDegree = P.natDegree := by
    by_contra hne
    exact hno g hg_irred hg_dvd (lt_of_le_of_ne hgle hne)
  obtain ⟨c, hc⟩ := hg_dvd
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc; exact hP.ne_zero hc
  have hcd : c.natDegree = 0 := by
    have := Polynomial.natDegree_mul hg_irred.ne_zero hc0
    rw [← hc, hgeq] at this
    omega
  have hcu : IsUnit c := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hcd]
    have hc' : c.coeff 0 ≠ 0 := fun h0 => hc0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hcd, h0, map_zero])
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc')
  exact Associated.irreducible ⟨hcu.unit, by rw [hc]; simp⟩ hg_irred

theorem basePoly_irreducible (q : ℕ) (hq : q ∈ qList) : Irreducible (basePoly q) := by
  have hq1 : 1 ≤ q := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hdeg : (basePoly q).natDegree = q := basePoly_natDegree q
  apply irred_of_no_small_factor (basePoly_monic q) (by omega)
  intro g hg_irred hg_dvd hg_lt
  rw [hdeg] at hg_lt
  have hgdvd_q : g.natDegree ∣ q :=
    deg_dvd_of_irred_dvd hg_irred (hg_dvd.trans (basePoly_dvd_X_pow_sub_X q hq))
  have hgd_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hu : IsUnit g := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hc0 : g.coeff 0 ≠ 0 := fun h => hg_irred.ne_zero
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h, map_zero])
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    exact hg_irred.not_isUnit hu
  have hno_deg1 : g.natDegree ≠ 1 := by
    intro hd1
    have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hlc1 : g.coeff 1 = 1 := by
      have hne : g.coeff 1 ≠ 0 := by
        rw [← hd1]; exact Polynomial.leadingCoeff_ne_zero.mpr hg_irred.ne_zero
      exact (hZ2 (g.coeff 1)).resolve_left hne
    have hgx : g = X + C (g.coeff 0) := by
      ext i
      rcases i with _ | _ | i
      · simp [coeff_X, coeff_C]
      · simp [coeff_X, hlc1]
      · simp [coeff_X, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i + 2)]
    set b : ZMod 2 := g.coeff 0
    have hroot : (basePoly q).eval b = 0 := by
      obtain ⟨c, hc⟩ := hg_dvd
      rw [hc, eval_mul, hgx, eval_add, eval_X, eval_C]
      have hb : b + b = 0 := by
        rcases hZ2 b with h0 | h1
        · rw [h0]; rfl
        · rw [h1]; rfl
      rw [hb, zero_mul]
    have hev := basePoly_eval_zero_and_one q hq
    rcases hZ2 b with h0 | h1
    · rw [h0, hev.1] at hroot; exact absurd hroot (by decide)
    · rw [h1, hev.2] at hroot; exact absurd hroot (by decide)
  simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have : g.natDegree = 1 ∨ g.natDegree = 11 := (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hgdvd_q
    omega
  · have : g.natDegree = 1 ∨ g.natDegree = 13 := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hgdvd_q
    omega
  · have : g.natDegree = 1 ∨ g.natDegree = 17 := (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hgdvd_q
    omega
  · have : g.natDegree = 1 ∨ g.natDegree = 19 := (Nat.dvd_prime (by decide : Nat.Prime 19)).mp hgdvd_q
    omega
  · have : g.natDegree = 1 ∨ g.natDegree = 23 := (Nat.dvd_prime (by decide : Nat.Prime 23)).mp hgdvd_q
    omega
  · -- q = 25: `g.natDegree ∣ 25` and `g.natDegree < 25` and `≠ 1` gives `g.natDegree = 5`
    have hd5 : g.natDegree = 5 := by
      have hle : g.natDegree ≤ 25 := by omega
      interval_cases h : g.natDegree <;> simp_all
    have : Fact (Irreducible g) := ⟨hg_irred⟩
    let K := AdjoinRoot g
    have : Finite K := finite_adjoinRoot_of_finite hg_irred.ne_zero
    let _ : Fintype K := Fintype.ofFinite K
    let α : K := AdjoinRoot.root g
    have hcardK : Fintype.card K = 32 := by
      have := natCard_adjoinRoot hg_irred.ne_zero
      rw [Nat.card_eq_fintype_card, ZMod.card, hd5] at this
      exact this
    have hα32 : α ^ 32 = α := by
      by_cases h0 : α = 0
      · simp [h0]
      · let u : Kˣ := Units.mk0 α h0
        have hu : u ^ (Fintype.card Kˣ) = 1 := pow_card_eq_one
        have hcU : Fintype.card Kˣ = 31 := by rw [Fintype.card_units, hcardK]
        rw [hcU] at hu
        have hv : α ^ 31 = 1 := by simpa [u] using congrArg Units.val hu
        calc α ^ 32 = α ^ 31 * α := by ring
          _ = α := by rw [hv, one_mul]
    let r5 := xorBits (sqPowBits (remPolyBits 25) (xBits 25) 5) (xBits 25)
    let v25 := (List.range 25).map (fun i => Nat.testBit 0xc8fb1d i)
    have hbez : AdjoinRoot.mk (basePoly 25) (bitsToPoly v25) *
        AdjoinRoot.mk (basePoly 25) (bitsToPoly r5) = 1 := by
      rw [← bitsToPoly_gfqMulBits (by decide : 1 ≤ 25) (by simp [v25])]
      have hchk := q25_bezout_check
      dsimp only at hchk
      rw [hchk, bitsToPoly_oneBits (by decide : 1 ≤ 25), map_one]
    have hr5_mk : AdjoinRoot.mk (basePoly 25) (bitsToPoly r5) =
        AdjoinRoot.root (basePoly 25) ^ 32 + AdjoinRoot.root (basePoly 25) := by
      have hsp := sqPowBits_spec (by decide : 1 ≤ 25) (xBits 25) (xBits_length 25) 5
      dsimp only [r5]
      rw [bitsToPoly_xorBits (by rw [hsp.1, xBits_length]), map_add, hsp.2, bitsToPoly_xBits (by decide),
        AdjoinRoot.mk_X]
      rfl
    rw [hr5_mk] at hbez
    have hdvd1 : basePoly 25 ∣ (bitsToPoly v25 * (X ^ 32 + X) - 1) := by
      apply AdjoinRoot.mk_eq_zero.mp
      simp only [map_sub, map_mul, map_add, map_pow, AdjoinRoot.mk_X, map_one]
      rw [hbez, sub_self]
    have hgdvd1 : g ∣ (bitsToPoly v25 * (X ^ 32 + X) - 1) := hg_dvd.trans hdvd1
    have h0K : AdjoinRoot.mk g (bitsToPoly v25 * (X ^ 32 + X) - 1) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr hgdvd1
    simp only [map_sub, map_mul, map_add, map_pow, AdjoinRoot.mk_X, map_one] at h0K
    have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
    have hα2 : α + α = 0 := by
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      calc α + α = 2 * α := by ring
        _ = 0 := by rw [h2, zero_mul]
    rw [hα32, hα2, mul_zero, zero_sub] at h0K
    exact neg_ne_zero.mpr one_ne_zero h0K
  · have : g.natDegree = 1 ∨ g.natDegree = 29 := (Nat.dvd_prime (by decide : Nat.Prime 29)).mp hgdvd_q
    omega
  · have : g.natDegree = 1 ∨ g.natDegree = 31 := (Nat.dvd_prime (by decide : Nat.Prime 31)).mp hgdvd_q
    omega

/-! ### 3D. Cyclotomic Tower `GF(2^q)[Y] / (Y^(2*3^a) + Y^(3^a) + 1)` -/

lemma two_pow_two_mul_pow3 (a : ℕ) :
    ∃ c : ℕ, ¬ (3 ∣ c) ∧ 2 ^ (2 * 3 ^ a) = 1 + c * 3 ^ (a + 1) := by
  induction a with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ a ih =>
    obtain ⟨c, hc, heq⟩ := ih
    refine ⟨c + c ^ 2 * 3 ^ (a + 1) + c ^ 3 * 3 ^ (2 * a + 1), ?_, ?_⟩
    · intro hdvd
      have h1 : 3 ∣ c ^ 2 * 3 ^ (a + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have h2 : 3 ∣ c ^ 3 * 3 ^ (2 * a + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have h3 : 3 ∣ c ^ 2 * 3 ^ (a + 1) + c ^ 3 * 3 ^ (2 * a + 1) := dvd_add h1 h2
      have h4 : 3 ∣ c := (Nat.dvd_add_left h3).mp (by rwa [add_assoc] at hdvd)
      exact hc h4
    · have hexp : 2 * 3 ^ (a + 1) = (2 * 3 ^ a) * 3 := by ring
      rw [hexp, pow_mul, heq]
      have hpow1 : 3 ^ (a + 1 + 1) = 3 * 3 ^ (a + 1) := by rw [pow_succ']
      have hpow2 : 3 ^ (2 * a + 1) * 3 ^ (a + 1 + 1) = (3 ^ (a + 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      have hpow3 : 3 ^ (a + 1) * 3 ^ (a + 1 + 1) = 3 * (3 ^ (a + 1)) ^ 2 := by
        rw [hpow1]; ring
      calc (1 + c * 3 ^ (a + 1)) ^ 3
          = 1 + c * (3 * 3 ^ (a + 1)) + c ^ 2 * (3 * (3 ^ (a + 1)) ^ 2) +
              c ^ 3 * (3 ^ (a + 1)) ^ 3 := by ring
        _ = 1 + c * 3 ^ (a + 1 + 1) + c ^ 2 * (3 ^ (a + 1) * 3 ^ (a + 1 + 1)) +
              c ^ 3 * (3 ^ (2 * a + 1) * 3 ^ (a + 1 + 1)) := by rw [← hpow1, ← hpow3, ← hpow2]
        _ = 1 + (c + c ^ 2 * 3 ^ (a + 1) + c ^ 3 * 3 ^ (2 * a + 1)) * 3 ^ (a + 1 + 1) := by ring

lemma one_add_mul_pow_mod (x m u : ℕ) :
    (1 + x * m) ^ u ≡ 1 + u * x * m [MOD (m * m)] := by
  induction u with
  | zero => simp; rfl
  | succ u ih =>
    rw [pow_succ]
    have h1 := ih.mul_right (1 + x * m)
    have h2 : (1 + u * x * m) * (1 + x * m) = 1 + (u + 1) * x * m + u * x ^ 2 * (m * m) := by ring
    rw [h2] at h1
    have h3 : 1 + (u + 1) * x * m + u * x ^ 2 * (m * m) ≡ 1 + (u + 1) * x * m [MOD (m * m)] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    exact h1.trans h3

lemma three_pow_dvd_two_pow_sub_one (a t : ℕ) :
    3 ^ (a + 1) ∣ (2 ^ t - 1) ↔ 2 * 3 ^ a ∣ t := by
  induction a generalizing t with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, mul_one]
    have hpow4 : ∀ k : ℕ, (2 ^ 2) ^ k % 3 = 1 := fun k => by
      induction k with
      | zero => decide
      | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]; decide
    constructor
    · intro h
      have hmod : 2 ^ t % 3 = 1 := by
        have h1 : 1 ≡ 2 ^ t [MOD 3] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr h
        exact h1.symm
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k, by omega⟩
      · exfalso
        have hpow : 2 ^ (2 * k + 1) % 3 = 2 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, hpow4 k]
        rw [hpow] at hmod
        omega
    · rintro ⟨k, rfl⟩
      have h1 : 1 ≡ 2 ^ (2 * k) [MOD 3] := by
        rw [Nat.ModEq, pow_mul, hpow4 k]
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp h1
  | succ a ih =>
    obtain ⟨c, hc, heq⟩ := two_pow_two_mul_pow3 a
    constructor
    · intro hdvd
      have hdvd_prev : 3 ^ (a + 1) ∣ (2 ^ t - 1) :=
        (pow_dvd_pow 3 (by omega : a + 1 ≤ a + 2)).trans hdvd
      obtain ⟨u, rfl⟩ := (ih t).mp hdvd_prev
      rw [pow_mul, heq] at hdvd
      have hmod_mm := one_add_mul_pow_mod c (3 ^ (a + 1)) u
      have hdvd_step : 3 ^ (a + 2) ∣ 3 ^ (a + 1) * 3 ^ (a + 1) := by
        rw [← pow_add]
        exact pow_dvd_pow 3 (by omega)
      have hmod : (1 + c * 3 ^ (a + 1)) ^ u ≡ 1 + u * c * 3 ^ (a + 1) [MOD 3 ^ (a + 2)] :=
        hmod_mm.of_dvd hdvd_step
      have h1 : 1 ≡ (1 + c * 3 ^ (a + 1)) ^ u [MOD 3 ^ (a + 2)] :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow u (1 + c * 3 ^ (a + 1)) (Nat.le_add_right 1 _))).mpr hdvd
      have h2 : 1 ≡ 1 + u * c * 3 ^ (a + 1) [MOD 3 ^ (a + 2)] := h1.trans hmod
      have h3 : 3 ^ (a + 2) ∣ u * c * 3 ^ (a + 1) := by
        have := (Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).mp h2
        simpa [Nat.add_sub_cancel_left] using this
      have h4 : 3 ∣ u * c := by
        have hp : 3 ^ (a + 2) = 3 * 3 ^ (a + 1) := by rw [pow_succ']
        rw [hp] at h3
        exact (mul_dvd_mul_iff_right (by positivity : 3 ^ (a + 1) ≠ 0)).mp h3
      have h3u : 3 ∣ u := (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h4 |>.resolve_right hc
      obtain ⟨v, rfl⟩ := h3u
      exact ⟨v, by ring⟩
    · rintro ⟨v, rfl⟩
      have hexp : 2 * 3 ^ (a + 1) * v = (2 * 3 ^ a) * (3 * v) := by ring
      rw [hexp, pow_mul, heq]
      have hmod_mm := one_add_mul_pow_mod c (3 ^ (a + 1)) (3 * v)
      have hdvd_step : 3 ^ (a + 2) ∣ 3 ^ (a + 1) * 3 ^ (a + 1) := by
        rw [← pow_add]; exact pow_dvd_pow 3 (by omega)
      have hmod := hmod_mm.of_dvd hdvd_step
      have hmul : 1 + 3 * v * c * 3 ^ (a + 1) = 1 + v * c * 3 ^ (a + 2) := by
        rw [pow_succ']; ring
      rw [hmul] at hmod
      have h1 : 1 ≡ 1 + v * c * 3 ^ (a + 2) [MOD 3 ^ (a + 2)] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp (h1.trans hmod.symm)

abbrev GFq (q : ℕ) := AdjoinRoot (basePoly q)

noncomputable def cycloPoly (q a : ℕ) : Polynomial (GFq q) :=
  X ^ (2 * 3 ^ a) + X ^ (3 ^ a) + 1

lemma cycloPoly_monic (q a : ℕ) : (cycloPoly q a).Monic := by
  unfold cycloPoly
  have hs : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by decide)
  have h1 : ((X : Polynomial (GFq q)) ^ (3 ^ a) + 1).natDegree ≤ 3 ^ a := by
    calc ((X : Polynomial (GFq q)) ^ (3 ^ a) + 1).natDegree
        ≤ max ((X : Polynomial (GFq q)) ^ (3 ^ a)).natDegree (1 : Polynomial (GFq q)).natDegree :=
          natDegree_add_le _ _
      _ ≤ 3 ^ a := by simp [natDegree_X_pow_le]
  rw [add_assoc]
  by_cases h0 : (X : Polynomial (GFq q)) ^ (3 ^ a) + 1 = 0
  · rw [h0, add_zero]; exact monic_X_pow _
  · by_cases hnt : Nontrivial (GFq q)
    · have : Nontrivial (GFq q) := hnt
      have hlt : ((X : Polynomial (GFq q)) ^ (3 ^ a) + 1).degree < ((X : Polynomial (GFq q)) ^ (2 * 3 ^ a)).degree := by
        rw [degree_X_pow]
        exact lt_of_le_of_lt (degree_le_natDegree.trans (Nat.cast_le.mpr h1)) (by exact_mod_cast (by omega : 3 ^ a < 2 * 3 ^ a))
      exact (monic_X_pow _).add_of_left hlt
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have : Subsingleton (GFq q) := hnt
      exact Subsingleton.elim _ _

lemma cycloPoly_natDegree (q a : ℕ) (hq : q ∈ qList) : (cycloPoly q a).natDegree = 2 * 3 ^ a := by
  have : Fact (Irreducible (basePoly q)) := ⟨basePoly_irreducible q hq⟩
  unfold cycloPoly
  have hs : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by decide)
  have h1 : ((X : Polynomial (GFq q)) ^ (3 ^ a) + 1).natDegree ≤ 3 ^ a := by
    calc ((X : Polynomial (GFq q)) ^ (3 ^ a) + 1).natDegree
        ≤ max ((X : Polynomial (GFq q)) ^ (3 ^ a)).natDegree (1 : Polynomial (GFq q)).natDegree :=
          natDegree_add_le _ _
      _ ≤ 3 ^ a := by simp
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]

theorem cycloPoly_irreducible (q : ℕ) (hq : q ∈ qList) (a : ℕ) :
    Irreducible (cycloPoly q a) := by
  have : Fact (Irreducible (basePoly q)) := ⟨basePoly_irreducible q hq⟩
  have : Finite (GFq q) := finite_adjoinRoot_of_finite (basePoly_irreducible q hq).ne_zero
  let _ : Fintype (GFq q) := Fintype.ofFinite (GFq q)
  have hdeg : (cycloPoly q a).natDegree = 2 * 3 ^ a := cycloPoly_natDegree q a hq
  have hsPos : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by decide)
  apply irred_of_no_small_factor (cycloPoly_monic q a) (by omega)
  intro g hg_irred hg_dvd hg_lt
  rw [hdeg] at hg_lt
  have : Fact (Irreducible g) := ⟨hg_irred⟩
  let K := AdjoinRoot g
  have : Finite K := finite_adjoinRoot_of_finite hg_irred.ne_zero
  let _ : Fintype K := Fintype.ofFinite K
  let β : K := AdjoinRoot.root g
  have h0 : AdjoinRoot.mk g (cycloPoly q a) = 0 := AdjoinRoot.mk_eq_zero.mpr hg_dvd
  have hβeq : β ^ (2 * 3 ^ a) + β ^ (3 ^ a) + 1 = 0 := by
    simpa [cycloPoly, β] using h0
  have : CharP (GFq q) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GFq q)).injective 2
  have : CharP K 2 :=
    charP_of_injective_algebraMap (algebraMap (GFq q) K).injective 2
  have hadd2 : ∀ z : K, z + z = 0 := fun z => by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    calc z + z = 2 * z := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hβ3 : β ^ (3 ^ (a + 1)) = 1 := by
    have hmul : (β ^ (3 ^ a) + 1) * (β ^ (2 * 3 ^ a) + β ^ (3 ^ a) + 1) = 0 := by
      rw [hβeq, mul_zero]
    have hexp : (β ^ (3 ^ a) + 1) * (β ^ (2 * 3 ^ a) + β ^ (3 ^ a) + 1) =
        β ^ (3 ^ (a + 1)) + 1 := by
      have hp : 3 ^ (a + 1) = 3 ^ a + 2 * 3 ^ a := by rw [pow_succ']; ring
      have hp2 : 2 * 3 ^ a = 3 ^ a + 3 ^ a := by ring
      calc (β ^ (3 ^ a) + 1) * (β ^ (2 * 3 ^ a) + β ^ (3 ^ a) + 1)
          = β ^ (3 ^ a) * β ^ (2 * 3 ^ a) + (β ^ (2 * 3 ^ a) + β ^ (3 ^ a) * β ^ (3 ^ a)) +
              (β ^ (3 ^ a) + β ^ (3 ^ a)) + 1 := by ring
        _ = β ^ (3 ^ (a + 1)) + (β ^ (2 * 3 ^ a) + β ^ (2 * 3 ^ a)) +
              (β ^ (3 ^ a) + β ^ (3 ^ a)) + 1 := by rw [← pow_add, ← hp, ← pow_add, ← hp2]
        _ = β ^ (3 ^ (a + 1)) + 1 := by rw [hadd2, hadd2, add_zero, add_zero]
    rw [hexp] at hmul
    calc β ^ (3 ^ (a + 1)) = (β ^ (3 ^ (a + 1)) + 1) + 1 := by rw [add_assoc, hadd2, add_zero]
      _ = 1 := by rw [hmul, zero_add]
  have hβne : β ^ (3 ^ a) ≠ 1 := by
    intro h1
    have h2 : β ^ (2 * 3 ^ a) = 1 := by
      rw [mul_comm, pow_mul, h1, one_pow]
    rw [h2, h1] at hβeq
    have h3 : (1 : K) + 1 + 1 = 1 := by rw [hadd2, zero_add]
    rw [h3] at hβeq
    exact one_ne_zero hβeq
  have hord : orderOf β = 3 ^ (a + 1) := by
    have hdvd_ord : orderOf β ∣ 3 ^ (a + 1) := orderOf_dvd_of_pow_eq_one hβ3
    rw [Nat.dvd_prime_pow (by decide : Nat.Prime 3)] at hdvd_ord
    obtain ⟨j, hjle, hjeq⟩ := hdvd_ord
    have hjeqa : j = a + 1 := by
      by_contra hne
      have hjle' : j ≤ a := by omega
      have hdvd' : orderOf β ∣ 3 ^ a := by rw [hjeq]; exact pow_dvd_pow 3 hjle'
      exact hβne (orderOf_dvd_iff_pow_eq_one.mp hdvd')
    rw [hjeq, hjeqa]
  have hβ0 : β ≠ 0 := by
    intro h0'; rw [h0', zero_pow (by positivity)] at hβ3; exact zero_ne_one hβ3
  have hcardF : Fintype.card (GFq q) = 2 ^ q := by
    have := natCard_adjoinRoot (basePoly_irreducible q hq).ne_zero
    rwa [Nat.card_eq_fintype_card, ZMod.card, basePoly_natDegree q] at this
  have hcardK : Fintype.card K = 2 ^ (q * g.natDegree) := by
    have := natCard_adjoinRoot hg_irred.ne_zero
    rw [Nat.card_eq_fintype_card, hcardF, ← pow_mul] at this
    exact this
  let u : Kˣ := Units.mk0 β hβ0
  have hu : u ^ (2 ^ (q * g.natDegree) - 1) = 1 := by
    have h1 := pow_card_eq_one (x := u)
    rwa [Fintype.card_units, hcardK] at h1
  have hβpow : β ^ (2 ^ (q * g.natDegree) - 1) = 1 := by
    simpa [u] using congrArg Units.val hu
  have h3dvd : 3 ^ (a + 1) ∣ (2 ^ (q * g.natDegree) - 1) := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one hβpow
  have h23dvd : 2 * 3 ^ a ∣ q * g.natDegree := (three_pow_dvd_two_pow_sub_one a _).mp h3dvd
  have hdvd_d : 2 * 3 ^ a ∣ g.natDegree :=
    (fieldQ_coprime_two_mul_pow3 q hq a).symm.dvd_of_dvd_mul_left h23dvd
  have hd_pos : 0 < g.natDegree := by
    by_contra h0'; have hdeg0 : g.natDegree = 0 := by omega
    have hu' : IsUnit g := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hc0 : g.coeff 0 ≠ 0 := fun h => hg_irred.ne_zero
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h, map_zero])
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    exact hg_irred.not_isUnit hu'
  have hle := Nat.le_of_dvd hd_pos hdvd_d
  omega

/-! ### 3E. Bit-Level `GF(2^m)` Arithmetic and Field Isomorphism -/

abbrev GFm (q a : ℕ) := AdjoinRoot (cycloPoly q a)

def chunkBits (q : ℕ) (n : ℕ) (x : Bits) : List Bits :=
  (List.range n).map (fun j => (x.drop (j * q)).take q)

noncomputable def chunksToPoly (q : ℕ) : List Bits → Polynomial (GFq q)
  | [] => 0
  | c :: cs => C (AdjoinRoot.mk (basePoly q) (bitsToPoly c)) + X * chunksToPoly q cs

lemma chunksToPoly_nil (q : ℕ) : chunksToPoly q [] = 0 := rfl

lemma chunksToPoly_cons (q : ℕ) (c : Bits) (cs : List Bits) :
    chunksToPoly q (c :: cs) =
      C (AdjoinRoot.mk (basePoly q) (bitsToPoly c)) + X * chunksToPoly q cs := rfl

lemma chunksToPoly_coeff (q : ℕ) (cs : List Bits) (i : ℕ) :
    (chunksToPoly q cs).coeff i =
      match cs[i]? with
      | some c => AdjoinRoot.mk (basePoly q) (bitsToPoly c)
      | none => 0 := by
  induction cs generalizing i with
  | nil => simp [chunksToPoly]
  | cons c cs ih =>
    cases i with
    | zero => simp [chunksToPoly]
    | succ i =>
      simp only [chunksToPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih]
      rfl

noncomputable def bitsToGFm (q a : ℕ) (x : Bits) : GFm q a :=
  AdjoinRoot.mk (cycloPoly q a) (chunksToPoly q (chunkBits q (2 * 3 ^ a) x))

def gfCoeffProd (rem : Bits) (q : ℕ) (as bs : List Bits) (t : ℕ) : Bits :=
  (List.range as.length).foldl (fun acc i =>
    if i ≤ t ∧ t - i < bs.length then
      xorBits acc (gfqMulBits rem (as[i]?.getD (List.replicate q false))
        (bs[t - i]?.getD (List.replicate q false)))
    else acc) (List.replicate q false)

def gfMulBits (q s : ℕ) (a b : Bits) : Bits :=
  let rem := remPolyBits q
  let as := chunkBits q (2 * s) a
  let bs := chunkBits q (2 * s) b
  ((List.range (2 * s)).map (fun k =>
    if k < s then
      xorBits (xorBits (gfCoeffProd rem q as bs k) (gfCoeffProd rem q as bs (2 * s + k)))
        (gfCoeffProd rem q as bs (3 * s + k))
    else
      xorBits (gfCoeffProd rem q as bs k) (gfCoeffProd rem q as bs (s + k)))).flatten

def gfInvBits (q s : ℕ) (x : Bits) : Bits :=
  let m := q * (2 * s)
  ((List.range (m - 1)).foldl (fun st _ =>
    let cur' := gfMulBits q s st.2 st.2
    let acc' := gfMulBits q s st.1 cur'
    (acc', cur')) (oneBits m, x)).1

lemma gfCoeffProd_spec {q : ℕ} (hq : 1 ≤ q) (as bs : List Bits)
    (has : ∀ c ∈ as, c.length = q) (t : ℕ) :
    (gfCoeffProd (remPolyBits q) q as bs t).length = q ∧
    AdjoinRoot.mk (basePoly q) (bitsToPoly (gfCoeffProd (remPolyBits q) q as bs t)) =
      (chunksToPoly q as * chunksToPoly q bs).coeff t := by
  have hfold : ∀ (n : ℕ) (hn : n ≤ as.length),
      let r := (List.range n).foldl (fun acc i =>
        if i ≤ t ∧ t - i < bs.length then
          xorBits acc (gfqMulBits (remPolyBits q) (as[i]?.getD (List.replicate q false))
            (bs[t - i]?.getD (List.replicate q false)))
        else acc) (List.replicate q false)
      r.length = q ∧
      AdjoinRoot.mk (basePoly q) (bitsToPoly r) =
        ∑ i ∈ Finset.range n,
          if i ≤ t ∧ t - i < bs.length then
            AdjoinRoot.mk (basePoly q) (bitsToPoly (as[i]?.getD (List.replicate q false))) *
            AdjoinRoot.mk (basePoly q) (bitsToPoly (bs[t - i]?.getD (List.replicate q false)))
          else 0 := by
    intro n hn
    induction n with
    | zero =>
      simp [bitsToPoly_replicate_false]
    | succ n ih =>
      have hn' : n ≤ as.length := by omega
      have hrec := ih hn'
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ]
      split_ifs with hc
      · have han : (as[n]?.getD (List.replicate q false)).length = q := by
          rw [List.getElem?_eq_getElem (by omega)]
          exact has _ (List.getElem_mem _)
        have hmulL : (gfqMulBits (remPolyBits q) (as[n]?.getD (List.replicate q false))
            (bs[t - n]?.getD (List.replicate q false))).length = q :=
          gfqMulBits_length hq han
        refine ⟨xorBits_length_eq hrec.1 hmulL, ?_⟩
        rw [bitsToPoly_xorBits (by rw [hrec.1, hmulL]), map_add, hrec.2,
          bitsToPoly_gfqMulBits hq han]
      · refine ⟨hrec.1, ?_⟩
        rw [hrec.2, add_zero]
  have hfull := hfold as.length le_rfl
  refine ⟨hfull.1, ?_⟩
  unfold gfCoeffProd
  rw [hfull.2, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum : (∑ i ∈ Finset.range as.length,
      if i ≤ t ∧ t - i < bs.length then
        AdjoinRoot.mk (basePoly q) (bitsToPoly (as[i]?.getD (List.replicate q false))) *
        AdjoinRoot.mk (basePoly q) (bitsToPoly (bs[t - i]?.getD (List.replicate q false)))
      else 0) =
      ∑ i ∈ Finset.range (t + 1),
        (chunksToPoly q as).coeff i * (chunksToPoly q bs).coeff (t - i) := by
    have h1 : ∀ i, (if i < as.length ∧ i ≤ t ∧ t - i < bs.length then
        AdjoinRoot.mk (basePoly q) (bitsToPoly (as[i]?.getD (List.replicate q false))) *
        AdjoinRoot.mk (basePoly q) (bitsToPoly (bs[t - i]?.getD (List.replicate q false)))
      else 0) = (if i ≤ t then (chunksToPoly q as).coeff i * (chunksToPoly q bs).coeff (t - i) else 0) := by
      intro i
      rw [chunksToPoly_coeff, chunksToPoly_coeff]
      by_cases hit : i ≤ t
      · rw [if_pos hit]
        by_cases hia : i < as.length
        · by_cases hib : t - i < bs.length
          · rw [if_pos ⟨hia, hit, hib⟩, List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib]
            rfl
          · rw [if_neg (by tauto), List.getElem?_eq_none (by omega : bs.length ≤ t - i)]
            simp
        · rw [if_neg (by tauto), List.getElem?_eq_none (by omega : as.length ≤ i)]
          simp
      · rw [if_neg hit, if_neg (by tauto)]
    have hL : (∑ i ∈ Finset.range as.length,
        if i ≤ t ∧ t - i < bs.length then
          AdjoinRoot.mk (basePoly q) (bitsToPoly (as[i]?.getD (List.replicate q false))) *
          AdjoinRoot.mk (basePoly q) (bitsToPoly (bs[t - i]?.getD (List.replicate q false)))
        else 0) =
        ∑ i ∈ Finset.range (max as.length (t + 1)),
          if i < as.length ∧ i ≤ t ∧ t - i < bs.length then
            AdjoinRoot.mk (basePoly q) (bitsToPoly (as[i]?.getD (List.replicate q false))) *
            AdjoinRoot.mk (basePoly q) (bitsToPoly (bs[t - i]?.getD (List.replicate q false)))
          else 0 := by
      have hL0 : (∑ i ∈ Finset.range as.length,
          if i ≤ t ∧ t - i < bs.length then
            AdjoinRoot.mk (basePoly q) (bitsToPoly (as[i]?.getD (List.replicate q false))) *
            AdjoinRoot.mk (basePoly q) (bitsToPoly (bs[t - i]?.getD (List.replicate q false)))
          else 0) =
          ∑ i ∈ Finset.range as.length,
            if i < as.length ∧ i ≤ t ∧ t - i < bs.length then
              AdjoinRoot.mk (basePoly q) (bitsToPoly (as[i]?.getD (List.replicate q false))) *
              AdjoinRoot.mk (basePoly q) (bitsToPoly (bs[t - i]?.getD (List.replicate q false)))
            else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        simp [hi]
      rw [hL0]
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro i _ hnot
      rw [Finset.mem_range] at hnot
      rw [if_neg (by tauto)]
    have hL' : (∑ i ∈ Finset.range as.length,
        if i ≤ t ∧ t - i < bs.length then
          AdjoinRoot.mk (basePoly q) (bitsToPoly (as[i]?.getD (List.replicate q false))) *
          AdjoinRoot.mk (basePoly q) (bitsToPoly (bs[t - i]?.getD (List.replicate q false)))
        else 0) =
        ∑ i ∈ Finset.range (max as.length (t + 1)),
          if i ≤ t then (chunksToPoly q as).coeff i * (chunksToPoly q bs).coeff (t - i) else 0 := by
      rw [hL]
      apply Finset.sum_congr rfl
      intro i _
      exact h1 i
    have hR : (∑ i ∈ Finset.range (t + 1),
        (chunksToPoly q as).coeff i * (chunksToPoly q bs).coeff (t - i)) =
        ∑ i ∈ Finset.range (max as.length (t + 1)),
          if i ≤ t then (chunksToPoly q as).coeff i * (chunksToPoly q bs).coeff (t - i) else 0 := by
      symm
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right as.length (t + 1)))]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [if_pos (by omega)]
      · intro i _ hnot
        rw [Finset.mem_range] at hnot
        rw [if_neg (by omega)]
    rw [hL', hR]
  exact hsum

lemma chunkBits_length (q n : ℕ) (x : Bits) : (chunkBits q n x).length = n := by
  simp [chunkBits]

lemma chunkBits_mem_length {q n : ℕ} {x : Bits} (hx : x.length = q * n) :
    ∀ c ∈ chunkBits q n x, c.length = q := by
  intro c hc
  simp only [chunkBits, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  simp only [List.length_take, List.length_drop, hx]
  have h1 : (j + 1) * q ≤ n * q := Nat.mul_le_mul_right q hj
  rw [Nat.succ_mul] at h1
  have h2 : q * n = n * q := Nat.mul_comm q n
  omega

lemma chunkBits_flatten_eq {q n : ℕ} {cs : List Bits} (hlen : cs.length = n)
    (helem : ∀ c ∈ cs, c.length = q) :
    chunkBits q n cs.flatten = cs := by
  apply List.ext_getElem
  · simp [chunkBits, hlen]
  · intro j hj1 hj2
    simp only [chunkBits, List.length_map, List.length_range] at hj1
    simp only [chunkBits, List.getElem_map, List.getElem_range]
    have hsplit : cs = cs.take j ++ cs[j] :: cs.drop (j + 1) := by
      have h1 : cs = cs.take j ++ cs.drop j := (List.take_append_drop j cs).symm
      have h2 : cs.drop j = cs[j] :: cs.drop (j + 1) := List.drop_eq_getElem_cons hj2
      rw [← h2]; exact h1
    have hpreL : (cs.take j).flatten.length = j * q := by
      have hmap : (cs.take j).map List.length = List.replicate j q := by
        apply List.ext_getElem
        · simp [hlen]; omega
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
          exact helem _ (List.getElem_mem _)
      rw [List.length_flatten, hmap, List.sum_replicate, smul_eq_mul]
    conv_lhs => rw [hsplit, List.flatten_append, List.flatten_cons, List.drop_left' hpreL]
    have hcj : cs[j].length = q := helem _ (List.getElem_mem hj2)
    rw [List.take_left' hcj]

lemma chunkBits_xorBits {q n : ℕ} {a b : Bits} (ha : a.length = q * n) (hb : b.length = q * n) :
    chunkBits q n (xorBits a b) = List.zipWith xorBits (chunkBits q n a) (chunkBits q n b) := by
  apply List.ext_getElem
  · simp [chunkBits]
  · intro j hj1 hj2
    simp only [chunkBits, List.length_map, List.length_range] at hj1
    simp only [chunkBits, List.getElem_map, List.getElem_range, List.getElem_zipWith]
    have ha' : ((a.drop (j * q)).take q).length = q := chunkBits_mem_length ha _ (by
      simp [chunkBits]; exact ⟨j, hj1, rfl⟩)
    have hb' : ((b.drop (j * q)).take q).length = q := chunkBits_mem_length hb _ (by
      simp [chunkBits]; exact ⟨j, hj1, rfl⟩)
    have hab' : (((xorBits a b).drop (j * q)).take q).length = q :=
      chunkBits_mem_length (xorBits_length_eq ha hb) _ (by simp [chunkBits]; exact ⟨j, hj1, rfl⟩)
    apply List.ext_getElem
    · rw [hab', xorBits_length_eq ha' hb']
    · intro k hk1 hk2
      rw [hab'] at hk1
      simp only [List.getElem_take, List.getElem_drop, xorBits, List.getElem_zipWith]

lemma gfMulBits_length {q s : ℕ} (hq : 1 ≤ q) {a b : Bits} (ha : a.length = q * (2 * s)) :
    (gfMulBits q s a b).length = q * (2 * s) := by
  unfold gfMulBits
  have has := chunkBits_mem_length ha
  have helem : ∀ k ∈ List.range (2 * s),
      (if k < s then
        xorBits (xorBits (gfCoeffProd (remPolyBits q) q (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) k)
          (gfCoeffProd (remPolyBits q) q (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) (2 * s + k)))
          (gfCoeffProd (remPolyBits q) q (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) (3 * s + k))
      else
        xorBits (gfCoeffProd (remPolyBits q) q (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) k)
          (gfCoeffProd (remPolyBits q) q (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) (s + k))).length = q := by
    intro k _
    have hL := fun t => (gfCoeffProd_spec hq (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) has t).1
    split_ifs
    · exact xorBits_length_eq (xorBits_length_eq (hL k) (hL (2 * s + k))) (hL (3 * s + k))
    · exact xorBits_length_eq (hL k) (hL (s + k))
  rw [List.length_flatten]
  have hmap : ((List.range (2 * s)).map (fun k =>
      (if k < s then
        xorBits (xorBits (gfCoeffProd (remPolyBits q) q (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) k)
          (gfCoeffProd (remPolyBits q) q (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) (2 * s + k)))
          (gfCoeffProd (remPolyBits q) q (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) (3 * s + k))
      else
        xorBits (gfCoeffProd (remPolyBits q) q (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) k)
          (gfCoeffProd (remPolyBits q) q (chunkBits q (2 * s) a) (chunkBits q (2 * s) b) (s + k))).length)) =
      List.replicate (2 * s) q := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact helem k (List.mem_range.mpr (by simpa using hk1))
  rw [List.map_map]
  dsimp only [Function.comp_def]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

lemma bitsToGFm_xorBits {q a : ℕ} (_hq : q ∈ qList) {x y : Bits}
    (hx : x.length = q * (2 * 3 ^ a)) (hy : y.length = q * (2 * 3 ^ a)) :
    bitsToGFm q a (xorBits x y) = bitsToGFm q a x + bitsToGFm q a y := by
  unfold bitsToGFm
  rw [chunkBits_xorBits hx hy, ← map_add]
  congr 1
  have hlen : (chunkBits q (2 * 3 ^ a) x).length = (chunkBits q (2 * 3 ^ a) y).length := by
    simp [chunkBits]
  have hx' := chunkBits_mem_length hx
  have hy' := chunkBits_mem_length hy
  generalize chunkBits q (2 * 3 ^ a) x = xs at hlen hx' ⊢
  generalize chunkBits q (2 * 3 ^ a) y = ys at hlen hy' ⊢
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [chunksToPoly]
    | cons _ _ => simp at hlen
  | cons u us ih =>
    cases ys with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons, chunksToPoly]
      have hu : u.length = q := hx' u (by simp)
      have hv : v.length = q := hy' v (by simp)
      rw [bitsToPoly_xorBits (by rw [hu, hv]), map_add, map_add,
        ih (fun c hc => hx' c (by simp [hc])) vs hlen (fun c hc => hy' c (by simp [hc]))]
      ring

lemma bitsToGFm_gfMulBits {q a : ℕ} (hq : q ∈ qList) {x y : Bits}
    (hx : x.length = q * (2 * 3 ^ a)) (hy : y.length = q * (2 * 3 ^ a)) :
    bitsToGFm q a (gfMulBits q (3 ^ a) x y) = bitsToGFm q a x * bitsToGFm q a y := by
  have : Fact (Irreducible (basePoly q)) := ⟨basePoly_irreducible q hq⟩
  have : CharP (GFq q) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GFq q)).injective 2
  have hq1 : 1 ≤ q := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let s := 3 ^ a
  let as := chunkBits q (2 * s) x
  let bs := chunkBits q (2 * s) y
  let P : Polynomial (GFq q) := chunksToPoly q as * chunksToPoly q bs
  have has := chunkBits_mem_length hx
  have hSpec := fun t => gfCoeffProd_spec hq1 as bs has t
  let cs : List Bits := (List.range (2 * s)).map (fun k =>
    if k < s then
      xorBits (xorBits (gfCoeffProd (remPolyBits q) q as bs k)
        (gfCoeffProd (remPolyBits q) q as bs (2 * s + k)))
        (gfCoeffProd (remPolyBits q) q as bs (3 * s + k))
    else
      xorBits (gfCoeffProd (remPolyBits q) q as bs k)
        (gfCoeffProd (remPolyBits q) q as bs (s + k)))
  have hcsLen : cs.length = 2 * s := by simp [cs]
  have hcsElem : ∀ c ∈ cs, c.length = q := by
    intro c hc
    simp only [cs, List.mem_map, List.mem_range] at hc
    obtain ⟨k, _, rfl⟩ := hc
    split_ifs
    · exact xorBits_length_eq (xorBits_length_eq (hSpec k).1 (hSpec (2 * s + k)).1) (hSpec (3 * s + k)).1
    · exact xorBits_length_eq (hSpec k).1 (hSpec (s + k)).1
  have hchunks : chunkBits q (2 * s) (gfMulBits q s x y) = cs :=
    chunkBits_flatten_eq hcsLen hcsElem
  unfold bitsToGFm
  change AdjoinRoot.mk (cycloPoly q a) (chunksToPoly q (chunkBits q (2 * s) (gfMulBits q s x y))) =
    AdjoinRoot.mk (cycloPoly q a) (chunksToPoly q as) *
    AdjoinRoot.mk (cycloPoly q a) (chunksToPoly q bs)
  rw [hchunks, ← map_mul]
  change AdjoinRoot.mk (cycloPoly q a) (chunksToPoly q cs) = AdjoinRoot.mk (cycloPoly q a) P
  let Y : GFm q a := AdjoinRoot.root (cycloPoly q a)
  have hY0 : Y ^ (2 * s) + Y ^ s + 1 = 0 := by
    have hm : AdjoinRoot.mk (cycloPoly q a) (X ^ (2 * s) + X ^ s + 1) = 0 :=
      AdjoinRoot.mk_self (f := cycloPoly q a)
    simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at hm
    exact hm
  have : CharP (GFm q a) 2 := by
    have : Fact (Irreducible (cycloPoly q a)) := ⟨cycloPoly_irreducible q hq a⟩
    exact charP_of_injective_algebraMap (algebraMap (GFq q) (GFm q a)).injective 2
  have hadd2 : ∀ z : GFm q a, z + z = 0 := fun z => by
    have h2 : (2 : GFm q a) = 0 := CharP.cast_eq_zero (GFm q a) 2
    calc z + z = 2 * z := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hY2s : Y ^ (2 * s) = Y ^ s + 1 := by
    calc Y ^ (2 * s) = Y ^ (2 * s) + (Y ^ s + Y ^ s) + (1 + 1) := by rw [hadd2, hadd2]; ring
      _ = (Y ^ (2 * s) + Y ^ s + 1) + (Y ^ s + 1) := by ring
      _ = Y ^ s + 1 := by rw [hY0, zero_add]
  have hY3s : Y ^ (3 * s) = 1 := by
    have h3 : 3 * s = s + 2 * s := by omega
    rw [h3, pow_add, hY2s, mul_add, mul_one, ← pow_add, show s + s = 2 * s by omega, hY2s]
    calc (Y ^ s + 1) + Y ^ s = (Y ^ s + Y ^ s) + 1 := by ring
      _ = 1 := by rw [hadd2, zero_add]
  have hmk_sum : ∀ (f : Polynomial (GFq q)) (N : ℕ), (∀ k ≥ N, f.coeff k = 0) →
      AdjoinRoot.mk (cycloPoly q a) f =
        ∑ k ∈ Finset.range N, AdjoinRoot.of (cycloPoly q a) (f.coeff k) * Y ^ k := by
    intro f N hN
    have hf : f = ∑ k ∈ Finset.range N, C (f.coeff k) * X ^ k := by
      ext i
      rw [finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hi : i < N
      · rw [Finset.sum_ite_eq (Finset.range N) i (fun k => f.coeff k),
          if_pos (Finset.mem_range.mpr hi)]
      · rw [Finset.sum_ite_eq (Finset.range N) i (fun k => f.coeff k),
          if_neg (by simp [hi]), hN i (by omega)]
    conv_lhs => rw [hf]
    simp [map_sum, Y, AdjoinRoot.mk_C]
  have hasL : as.length = 2 * s := chunkBits_length q (2 * s) x
  have hbsL : bs.length = 2 * s := chunkBits_length q (2 * s) y
  have hcs_deg : ∀ k ≥ 2 * s, (chunksToPoly q cs).coeff k = 0 := by
    intro k hk; rw [chunksToPoly_coeff, List.getElem?_eq_none (by omega)]
  have hP_deg : ∀ k ≥ 4 * s, P.coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i < 2 * s
    · have hki : bs.length ≤ k - i := by omega
      dsimp only
      rw [chunksToPoly_coeff (cs := bs), List.getElem?_eq_none hki]
      simp
    · have hai : as.length ≤ i := by omega
      dsimp only
      rw [chunksToPoly_coeff (cs := as), List.getElem?_eq_none hai]
      simp
  rw [hmk_sum (chunksToPoly q cs) (2 * s) hcs_deg, hmk_sum P (4 * s) hP_deg]
  have h4s : ∑ k ∈ Finset.range (4 * s), AdjoinRoot.of (cycloPoly q a) (P.coeff k) * Y ^ k =
      (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) (P.coeff k) * Y ^ k) +
      (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) (P.coeff (s + k)) * Y ^ (s + k)) +
      (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) (P.coeff (2 * s + k)) * Y ^ (2 * s + k)) +
      (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) (P.coeff (3 * s + k)) * Y ^ (3 * s + k)) := by
    have hsplit : ∀ (m n : ℕ) (g : ℕ → GFm q a),
        ∑ k ∈ Finset.range (m + n), g k = (∑ k ∈ Finset.range m, g k) + ∑ k ∈ Finset.range n, g (m + k) :=
      fun m n g => Finset.sum_range_add g m n
    rw [show 4 * s = 3 * s + s by omega, hsplit (3 * s) s,
        show 3 * s = 2 * s + s by omega, hsplit (2 * s) s,
        show 2 * s = s + s by omega, hsplit s s]
  have h2s_split : ∑ k ∈ Finset.range (2 * s),
      AdjoinRoot.of (cycloPoly q a) ((chunksToPoly q cs).coeff k) * Y ^ k =
      (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) ((chunksToPoly q cs).coeff k) * Y ^ k) +
      (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) ((chunksToPoly q cs).coeff (s + k)) * Y ^ (s + k)) := by
    rw [show 2 * s = s + s by omega, Finset.sum_range_add]
  rw [h2s_split, h4s]
  have hlow : ∀ k ∈ Finset.range s,
      AdjoinRoot.of (cycloPoly q a) ((chunksToPoly q cs).coeff k) =
      AdjoinRoot.of (cycloPoly q a) (P.coeff k) +
      AdjoinRoot.of (cycloPoly q a) (P.coeff (2 * s + k)) +
      AdjoinRoot.of (cycloPoly q a) (P.coeff (3 * s + k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk2 : k < cs.length := by rw [hcsLen]; omega
    rw [chunksToPoly_coeff, List.getElem?_eq_getElem hk2]
    simp only [cs, List.getElem_map, List.getElem_range, if_pos hk]
    rw [bitsToPoly_xorBits (by rw [xorBits_length_eq (hSpec k).1 (hSpec (2 * s + k)).1, (hSpec (3 * s + k)).1]),
      bitsToPoly_xorBits (by rw [(hSpec k).1, (hSpec (2 * s + k)).1])]
    simp only [map_add, (hSpec k).2, (hSpec (2 * s + k)).2, (hSpec (3 * s + k)).2]
    rfl
  have hhi : ∀ k ∈ Finset.range s,
      AdjoinRoot.of (cycloPoly q a) ((chunksToPoly q cs).coeff (s + k)) =
      AdjoinRoot.of (cycloPoly q a) (P.coeff (s + k)) +
      AdjoinRoot.of (cycloPoly q a) (P.coeff (2 * s + k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk2 : s + k < cs.length := by rw [hcsLen]; omega
    have hnot : ¬ (s + k < s) := by omega
    rw [chunksToPoly_coeff, List.getElem?_eq_getElem hk2]
    simp only [cs, List.getElem_map, List.getElem_range, if_neg hnot]
    rw [show s + (s + k) = 2 * s + k by omega]
    rw [bitsToPoly_xorBits (by rw [(hSpec (s + k)).1, (hSpec (2 * s + k)).1])]
    simp only [map_add, (hSpec (s + k)).2, (hSpec (2 * s + k)).2]
    rfl
  calc (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) ((chunksToPoly q cs).coeff k) * Y ^ k) +
       (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) ((chunksToPoly q cs).coeff (s + k)) * Y ^ (s + k))
      = (∑ k ∈ Finset.range s, (AdjoinRoot.of (cycloPoly q a) (P.coeff k) +
          AdjoinRoot.of (cycloPoly q a) (P.coeff (2 * s + k)) +
          AdjoinRoot.of (cycloPoly q a) (P.coeff (3 * s + k))) * Y ^ k) +
        (∑ k ∈ Finset.range s, (AdjoinRoot.of (cycloPoly q a) (P.coeff (s + k)) +
          AdjoinRoot.of (cycloPoly q a) (P.coeff (2 * s + k))) * Y ^ (s + k)) := by
        congr 1
        · exact Finset.sum_congr rfl fun k hk => by rw [hlow k hk]
        · exact Finset.sum_congr rfl fun k hk => by rw [hhi k hk]
    _ = (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) (P.coeff k) * Y ^ k) +
        (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) (P.coeff (s + k)) * Y ^ (s + k)) +
        (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) (P.coeff (2 * s + k)) * Y ^ (2 * s + k)) +
        (∑ k ∈ Finset.range s, AdjoinRoot.of (cycloPoly q a) (P.coeff (3 * s + k)) * Y ^ (3 * s + k)) := by
        simp only [add_mul, Finset.sum_add_distrib]
        have h2p : ∀ k, Y ^ (2 * s + k) = Y ^ (s + k) + Y ^ k := fun k => by
          rw [pow_add, hY2s, add_mul, one_mul, ← pow_add]
        have h3p : ∀ k, Y ^ (3 * s + k) = Y ^ k := fun k => by
          rw [pow_add, hY3s, one_mul]
        simp only [h2p, h3p, mul_add, Finset.sum_add_distrib]
        ring

lemma bitsToGFm_zero (q a : ℕ) : bitsToGFm q a (List.replicate (q * (2 * 3 ^ a)) false) = 0 := by
  unfold bitsToGFm
  have hc : chunkBits q (2 * 3 ^ a) (List.replicate (q * (2 * 3 ^ a)) false) =
      List.replicate (2 * 3 ^ a) (List.replicate q false) := by
    apply List.ext_getElem
    · simp [chunkBits]
    · intro j hj1 hj2
      simp only [chunkBits, List.length_map, List.length_range] at hj1
      simp only [chunkBits, List.getElem_map, List.getElem_range, List.getElem_replicate,
        List.drop_replicate, List.take_replicate]
      have h1 : (j + 1) * q ≤ (2 * 3 ^ a) * q := Nat.mul_le_mul_right q hj1
      rw [Nat.succ_mul] at h1
      have h2 : q * (2 * 3 ^ a) = (2 * 3 ^ a) * q := Nat.mul_comm _ _
      rw [min_eq_left (by omega)]
  rw [hc]
  have hz : ∀ n, chunksToPoly q (List.replicate n (List.replicate q false)) = 0 := fun n => by
    induction n with
    | zero => simp [chunksToPoly]
    | succ n ih => simp [List.replicate_succ, chunksToPoly, bitsToPoly_replicate_false, ih]
  rw [hz, map_zero]

lemma bitsToGFm_one {q a : ℕ} (hq : q ∈ qList) :
    bitsToGFm q a (oneBits (q * (2 * 3 ^ a))) = 1 := by
  have hq1 : 1 ≤ q := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hs : 1 ≤ 2 * 3 ^ a := by have := Nat.one_le_pow a 3 (by decide); omega
  unfold bitsToGFm
  have hc : chunkBits q (2 * 3 ^ a) (oneBits (q * (2 * 3 ^ a))) =
      oneBits q :: List.replicate (2 * 3 ^ a - 1) (List.replicate q false) := by
    apply List.ext_getElem
    · simp [chunkBits]; omega
    · intro j hj1 hj2
      simp only [chunkBits, List.length_map, List.length_range] at hj1
      simp only [chunkBits, List.getElem_map, List.getElem_range]
      cases j with
      | zero =>
        simp only [zero_mul, List.drop_zero, List.getElem_cons_zero]
        apply List.ext_getElem
        · simp [oneBits]; exact Nat.le_mul_of_pos_right q (by omega)
        · intro k hk1 hk2
          simp [oneBits]
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_replicate]
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop, oneBits_length, List.length_replicate]
          have h1 : (j + 1 + 1) * q ≤ (2 * 3 ^ a) * q := Nat.mul_le_mul_right q hj1
          rw [Nat.succ_mul] at h1
          have h2 : q * (2 * 3 ^ a) = (2 * 3 ^ a) * q := Nat.mul_comm _ _
          omega
        · intro k hk1 hk2
          simp only [List.getElem_take, List.getElem_drop, oneBits, List.getElem_map, List.getElem_range,
            List.getElem_replicate]
          have hne : (j + 1) * q + k ≠ 0 := by
            have : q ≤ (j + 1) * q := Nat.le_mul_of_pos_left q (by omega)
            omega
          rw [decide_eq_false hne]
  rw [hc, chunksToPoly_cons]
  have hz : ∀ n, chunksToPoly q (List.replicate n (List.replicate q false)) = 0 := fun n => by
    induction n with
    | zero => simp [chunksToPoly]
    | succ n ih => simp [List.replicate_succ, chunksToPoly, bitsToPoly_replicate_false, ih]
  rw [hz, mul_zero, add_zero, bitsToPoly_oneBits hq1, map_one, map_one, map_one]

lemma bitsToGFm_injective {q a : ℕ} (hq : q ∈ qList) {x y : Bits}
    (hx : x.length = q * (2 * 3 ^ a)) (hy : y.length = q * (2 * 3 ^ a))
    (heq : bitsToGFm q a x = bitsToGFm q a y) : x = y := by
  have : Fact (Irreducible (basePoly q)) := ⟨basePoly_irreducible q hq⟩
  have hq1 : 1 ≤ q := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hsub0 : AdjoinRoot.mk (cycloPoly q a)
      (chunksToPoly q (chunkBits q (2 * 3 ^ a) x) - chunksToPoly q (chunkBits q (2 * 3 ^ a) y)) = 0 := by
    rw [map_sub]; exact sub_eq_zero.mpr heq
  have hdvd : cycloPoly q a ∣
      (chunksToPoly q (chunkBits q (2 * 3 ^ a) x) - chunksToPoly q (chunkBits q (2 * 3 ^ a) y)) :=
    AdjoinRoot.mk_eq_zero.mp hsub0
  have hpoly_eq : chunksToPoly q (chunkBits q (2 * 3 ^ a) x) =
      chunksToPoly q (chunkBits q (2 * 3 ^ a) y) := by
    by_contra hne
    have hsub_ne : chunksToPoly q (chunkBits q (2 * 3 ^ a) x) -
        chunksToPoly q (chunkBits q (2 * 3 ^ a) y) ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
    have hdeg_lt : (chunksToPoly q (chunkBits q (2 * 3 ^ a) x) -
        chunksToPoly q (chunkBits q (2 * 3 ^ a) y)).natDegree < 2 * 3 ^ a := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hsub_ne, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub, chunksToPoly_coeff, chunksToPoly_coeff,
        List.getElem?_eq_none (by simp [chunkBits]; omega),
        List.getElem?_eq_none (by simp [chunkBits]; omega), sub_self]
    rw [cycloPoly_natDegree q a hq] at hdeg_le
    omega
  have hchunks_eq : chunkBits q (2 * 3 ^ a) x = chunkBits q (2 * 3 ^ a) y := by
    apply List.ext_getElem
    · simp [chunkBits]
    · intro j hj1 hj2
      simp only [chunkBits, List.length_map, List.length_range] at hj1
      have hc := congrArg (fun p => p.coeff j) hpoly_eq
      rw [chunksToPoly_coeff, chunksToPoly_coeff,
        List.getElem?_eq_getElem (by simp [chunkBits, hj1]),
        List.getElem?_eq_getElem (by simp [chunkBits, hj1])] at hc
      dsimp only at hc
      have hsub1 : AdjoinRoot.mk (basePoly q)
          (bitsToPoly ((chunkBits q (2 * 3 ^ a) x)[j]) - bitsToPoly ((chunkBits q (2 * 3 ^ a) y)[j])) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hc
      have hdvd1 := AdjoinRoot.mk_eq_zero.mp hsub1
      have hl1 : ((chunkBits q (2 * 3 ^ a) x)[j]).length = q :=
        chunkBits_mem_length hx _ (List.getElem_mem _)
      have hl2 : ((chunkBits q (2 * 3 ^ a) y)[j]).length = q :=
        chunkBits_mem_length hy _ (List.getElem_mem _)
      have hbp : bitsToPoly ((chunkBits q (2 * 3 ^ a) x)[j]) =
          bitsToPoly ((chunkBits q (2 * 3 ^ a) y)[j]) := by
        by_contra hne1
        have hsub1_ne := sub_ne_zero.mpr hne1
        have hdle1 := Polynomial.natDegree_le_of_dvd hdvd1 hsub1_ne
        have hdlt1 : (bitsToPoly ((chunkBits q (2 * 3 ^ a) x)[j]) -
            bitsToPoly ((chunkBits q (2 * 3 ^ a) y)[j])).natDegree < q := by
          rw [Polynomial.natDegree_lt_iff_degree_lt hsub1_ne, Polynomial.degree_lt_iff_coeff_zero]
          intro k hk
          rw [coeff_sub, bitsToPoly_coeff, bitsToPoly_coeff,
            List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
          simp
        rw [basePoly_natDegree q] at hdle1
        omega
      exact bitsToPoly_injective (by rw [hl1, hl2]) hbp
  have hflat : ∀ z : Bits, z.length = q * (2 * 3 ^ a) → (chunkBits q (2 * 3 ^ a) z).flatten = z := by
    intro z hz
    have hflat_len : (chunkBits q (2 * 3 ^ a) z).flatten.length = z.length := by
      rw [List.length_flatten, hz]
      have hmap : (chunkBits q (2 * 3 ^ a) z).map List.length = List.replicate (2 * 3 ^ a) q := by
        apply List.ext_getElem
        · simp [chunkBits]
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_replicate]
          exact chunkBits_mem_length hz _ (List.getElem_mem _)
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
    apply List.ext_getElem hflat_len
    intro idx h1 h2
    have hqPos : 0 < q := by omega
    let j := idx / q
    let k := idx % q
    have hjlt : j < 2 * 3 ^ a := Nat.div_lt_of_lt_mul (by rwa [← hz])
    have hklt : k < q := Nat.mod_lt idx hqPos
    have hidx : idx = j * q + k := by
      have := Nat.div_add_mod idx q
      dsimp only [j, k]
      rw [Nat.mul_comm] at this; omega
    have hcs := chunkBits q (2 * 3 ^ a) z
    have hsplit : chunkBits q (2 * 3 ^ a) z =
        (chunkBits q (2 * 3 ^ a) z).take j ++
          (chunkBits q (2 * 3 ^ a) z)[j]'(by simp [chunkBits, hjlt]) ::
          (chunkBits q (2 * 3 ^ a) z).drop (j + 1) := by
      have ha' := (List.take_append_drop j (chunkBits q (2 * 3 ^ a) z)).symm
      rw [List.drop_eq_getElem_cons (by simp [chunkBits, hjlt])] at ha'
      exact ha'
    have hpreL : ((chunkBits q (2 * 3 ^ a) z).take j).flatten.length = j * q := by
      rw [List.length_flatten]
      have hmap : ((chunkBits q (2 * 3 ^ a) z).take j).map List.length = List.replicate j q := by
        apply List.ext_getElem
        · simp [chunkBits]; omega
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
          exact chunkBits_mem_length hz _ (List.getElem_mem _)
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have hcjL : ((chunkBits q (2 * 3 ^ a) z)[j]'(by simp [chunkBits, hjlt])).length = q :=
      chunkBits_mem_length hz _ (List.getElem_mem _)
    have helem_get : ((chunkBits q (2 * 3 ^ a) z).flatten)[idx]'h1 =
        ((chunkBits q (2 * 3 ^ a) z)[j]'(by simp [chunkBits, hjlt]))[k]'(by omega) := by
      have hsub := congrArg (fun l => l[idx]?) (congrArg List.flatten hsplit)
      rw [List.getElem?_eq_getElem h1, List.flatten_append, List.flatten_cons,
        List.getElem?_append_right (by rw [hpreL]; omega), hpreL,
        List.getElem?_append_left (by omega)] at hsub
      have hk_eq : idx - j * q = k := by omega
      rw [hk_eq, List.getElem?_eq_getElem (by omega)] at hsub
      exact Option.some.inj hsub
    rw [helem_get]
    simp only [chunkBits, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [← hflat x hx, ← hflat y hy, hchunks_eq]

lemma natCard_GFm {q a : ℕ} (hq : q ∈ qList) :
    Nat.card (GFm q a) = 2 ^ (q * (2 * 3 ^ a)) := by
  have : Fact (Irreducible (basePoly q)) := ⟨basePoly_irreducible q hq⟩
  have : Fact (Irreducible (cycloPoly q a)) := ⟨cycloPoly_irreducible q hq a⟩
  have : Finite (GFq q) := finite_adjoinRoot_of_finite (basePoly_irreducible q hq).ne_zero
  let _ : Fintype (GFq q) := Fintype.ofFinite (GFq q)
  have hcardF : Fintype.card (GFq q) = 2 ^ q := by
    have := natCard_adjoinRoot (basePoly_irreducible q hq).ne_zero
    rwa [Nat.card_eq_fintype_card, ZMod.card, basePoly_natDegree q] at this
  have := natCard_adjoinRoot (cycloPoly_irreducible q hq a).ne_zero
  rw [hcardF, cycloPoly_natDegree q a hq, ← pow_mul] at this
  exact this

noncomputable def blockToGFm (q a : ℕ) (x : Block (q * (2 * 3 ^ a))) : GFm q a :=
  bitsToGFm q a (List.ofFn x)

lemma blockToGFm_bijective {q a : ℕ} (hq : q ∈ qList) :
    Function.Bijective (blockToGFm q a) := by
  have : Fact (Irreducible (basePoly q)) := ⟨basePoly_irreducible q hq⟩
  have : Fact (Irreducible (cycloPoly q a)) := ⟨cycloPoly_irreducible q hq a⟩
  have : Finite (GFq q) := finite_adjoinRoot_of_finite (basePoly_irreducible q hq).ne_zero
  have : Finite (GFm q a) := finite_adjoinRoot_of_finite (cycloPoly_irreducible q hq a).ne_zero
  let _ : Fintype (GFm q a) := Fintype.ofFinite (GFm q a)
  have hinj : Function.Injective (blockToGFm q a) := by
    intro x y hxy
    have := bitsToGFm_injective hq List.length_ofFn List.length_ofFn hxy
    exact List.ofFn_injective this
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  rw [← Nat.card_eq_fintype_card (α := GFm q a), natCard_GFm hq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma gfInvBits_spec {q a : ℕ} (hq : q ∈ qList) {x : Bits} (hx : x.length = q * (2 * 3 ^ a)) :
    (gfInvBits q (3 ^ a) x).length = q * (2 * 3 ^ a) ∧
    bitsToGFm q a (gfInvBits q (3 ^ a) x) =
      (bitsToGFm q a x) ^ (2 ^ (q * (2 * 3 ^ a)) - 2) := by
  have hq1 : 1 ≤ q := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let s := 3 ^ a
  let m := q * (2 * s)
  have hm2 : 2 ≤ m := by
    have : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
    have : 11 ≤ q := by
      simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    dsimp only [m]; nlinarith
  have hfold : ∀ (t : ℕ),
      let res := (List.range t).foldl (fun st _ =>
        let cur' := gfMulBits q s st.2 st.2
        let acc' := gfMulBits q s st.1 cur'
        (acc', cur')) (oneBits m, x)
      res.1.length = m ∧ res.2.length = m ∧
      bitsToGFm q a res.1 = (bitsToGFm q a x) ^ (2 ^ (t + 1) - 2) ∧
      bitsToGFm q a res.2 = (bitsToGFm q a x) ^ (2 ^ t) := by
    intro t
    induction t with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, zero_add, pow_one, Nat.sub_self, pow_zero]
      exact ⟨oneBits_length m, hx, bitsToGFm_one hq, trivial⟩
    | succ t ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range t).foldl (fun st _ =>
        let cur' := gfMulBits q s st.2 st.2
        let acc' := gfMulBits q s st.1 cur'
        (acc', cur')) (oneBits m, x)
      have hcurL : (gfMulBits q s st.2 st.2).length = m := gfMulBits_length hq1 ih.2.1
      have haccL : (gfMulBits q s st.1 (gfMulBits q s st.2 st.2)).length = m := gfMulBits_length hq1 ih.1
      refine ⟨haccL, hcurL, ?_, ?_⟩
      · rw [bitsToGFm_gfMulBits hq ih.1 hcurL, bitsToGFm_gfMulBits hq ih.2.1 ih.2.1,
          ih.2.2.1, ih.2.2.2, ← pow_add, ← pow_add]
        congr 1
        have h1 : 2 ≤ 2 ^ (t + 1) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (t + 1 + 1) = 2 ^ (t + 1) + 2 ^ (t + 1) := by rw [pow_succ]; ring
        have h3 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
        omega
      · rw [bitsToGFm_gfMulBits hq ih.2.1 ih.2.1, ih.2.2.2, ← pow_add]
        congr 1; rw [pow_succ]; ring
  have hf := hfold (m - 1)
  have hm1 : m - 1 + 1 = m := by omega
  unfold gfInvBits
  dsimp only [s, m] at hf hm1 ⊢
  refine ⟨hf.1, ?_⟩
  conv_rhs => rw [← hm1]
  exact hf.2.2.1

lemma bitsToGFm_mul_gfInvBits {q a : ℕ} (hq : q ∈ qList) {x : Bits}
    (hx : x.length = q * (2 * 3 ^ a)) (hne : bitsToGFm q a x ≠ 0) :
    bitsToGFm q a x * bitsToGFm q a (gfInvBits q (3 ^ a) x) = 1 := by
  have : Fact (Irreducible (basePoly q)) := ⟨basePoly_irreducible q hq⟩
  have : Fact (Irreducible (cycloPoly q a)) := ⟨cycloPoly_irreducible q hq a⟩
  have : Finite (GFq q) := finite_adjoinRoot_of_finite (basePoly_irreducible q hq).ne_zero
  have : Finite (GFm q a) := finite_adjoinRoot_of_finite (cycloPoly_irreducible q hq a).ne_zero
  let _ : Fintype (GFm q a) := Fintype.ofFinite (GFm q a)
  have hsp := gfInvBits_spec hq hx
  rw [hsp.2, ← pow_succ']
  have hm2 : 2 ≤ 2 ^ (q * (2 * 3 ^ a)) := by
    have hq1 : 1 ≤ q := by
      simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hs : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by decide)
    have hm1 : 1 ≤ q * (2 * 3 ^ a) := by nlinarith
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (q * (2 * 3 ^ a)) := Nat.pow_le_pow_right (by decide) hm1
  have hexp : 2 ^ (q * (2 * 3 ^ a)) - 2 + 1 = 2 ^ (q * (2 * 3 ^ a)) - 1 := by omega
  rw [hexp]
  let u : (GFm q a)ˣ := Units.mk0 (bitsToGFm q a x) hne
  have hu := pow_card_eq_one (x := u)
  rw [Fintype.card_units, ← Nat.card_eq_fintype_card, natCard_GFm hq] at hu
  simpa [u] using congrArg Units.val hu

lemma gfMulBits_zero_right {q a : ℕ} (hq : q ∈ qList) {x : Bits}
    (hx : x.length = q * (2 * 3 ^ a)) :
    gfMulBits q (3 ^ a) x (List.replicate (q * (2 * 3 ^ a)) false) =
      List.replicate (q * (2 * 3 ^ a)) false := by
  have hq1 : 1 ≤ q := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  apply bitsToGFm_injective hq (gfMulBits_length hq1 hx) (List.length_replicate)
  rw [bitsToGFm_gfMulBits hq hx List.length_replicate, bitsToGFm_zero, mul_zero]

/-! ### 3F. Linear-Functional Duality on `GF(2^m)` and Tail Evaluation -/

def gfTailBits (q s k : ℕ) (a u : Bits) : Bits :=
  let m := q * (2 * s)
  let d := k / m + 1
  let cur0 := gfMulBits q s a (gfMulBits q s a u)
  let blocks := ((List.range d).foldl (fun st _ =>
    (st.1 ++ [st.2], gfMulBits q s a st.2)) ([], cur0)).1
  blocks.flatten.take k

lemma gfTailBits_blocks_spec {q a : ℕ} (hq : q ∈ qList) {av u : Bits}
    (hav : av.length = q * (2 * 3 ^ a)) (hu : u.length = q * (2 * 3 ^ a)) (n : ℕ) :
    let s := 3 ^ a
    let m := q * (2 * s)
    let cur0 := gfMulBits q s av (gfMulBits q s av u)
    let res := (List.range n).foldl (fun st _ =>
      (st.1 ++ [st.2], gfMulBits q s av st.2)) ([], cur0)
    res.1.length = n ∧ res.2.length = m ∧
    (∀ c ∈ res.1, c.length = m) ∧
    bitsToGFm q a res.2 = (bitsToGFm q a av) ^ (n + 2) * bitsToGFm q a u ∧
    ∀ (j : ℕ) (hj : j < res.1.length),
      bitsToGFm q a res.1[j] = (bitsToGFm q a av) ^ (j + 2) * bitsToGFm q a u := by
  have hq1 : 1 ≤ q := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let s := 3 ^ a
  let m := q * (2 * s)
  let cur0 := gfMulBits q s av (gfMulBits q s av u)
  have hcur0L : cur0.length = m := gfMulBits_length hq1 hav
  have hcur0Val : bitsToGFm q a cur0 = (bitsToGFm q a av) ^ 2 * bitsToGFm q a u := by
    dsimp only [cur0]
    rw [bitsToGFm_gfMulBits hq hav (gfMulBits_length hq1 hav), bitsToGFm_gfMulBits hq hav hu]
    ring
  induction n with
  | zero =>
    refine ⟨rfl, hcur0L, fun _ hc => by simp at hc, by simpa using hcur0Val, fun j hj => by simp at hj⟩
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range n).foldl (fun st _ =>
      (st.1 ++ [st.2], gfMulBits q s av st.2)) ([], cur0)
    obtain ⟨hL1, hL2, hMem, hCurV, hElemV⟩ := ih
    have hNextL : (gfMulBits q s av st.2).length = m := gfMulBits_length hq1 hav
    refine ⟨by simp [hL1], hNextL, ?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hMem c hc
      · exact hL2
    · rw [bitsToGFm_gfMulBits hq hav hL2, hCurV]
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ']
      ring
    · intro j hj
      by_cases hjn : j < n
      · rw [List.getElem_append_left (by omega)]
        exact hElemV j (by omega)
      · have hjeq : j = n := by simp [hL1] at hj; omega
        subst hjeq
        rw [List.getElem_append_right (by omega)]
        simp only [hL1, Nat.sub_self, List.getElem_cons_zero]
        exact hCurV

lemma gfTailBits_length {q a : ℕ} (hq : q ∈ qList) (k : ℕ) {av u : Bits}
    (hav : av.length = q * (2 * 3 ^ a)) (hu : u.length = q * (2 * 3 ^ a)) :
    (gfTailBits q (3 ^ a) k av u).length = k := by
  let s := 3 ^ a
  let m := q * (2 * s)
  let d := k / m + 1
  have hmPos : 0 < m := by
    have hq1 : 1 ≤ q := by
      simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hs : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
    dsimp only [m]; nlinarith
  have hsp := gfTailBits_blocks_spec hq hav hu d
  unfold gfTailBits
  rw [List.length_take]
  have hflatL : ((List.range d).foldl (fun st _ => (st.1 ++ [st.2], gfMulBits q s av st.2))
      ([], gfMulBits q s av (gfMulBits q s av u))).1.flatten.length = d * m := by
    rw [List.length_flatten]
    have hmap : (((List.range d).foldl (fun st _ => (st.1 ++ [st.2], gfMulBits q s av st.2))
        ([], gfMulBits q s av (gfMulBits q s av u))).1).map List.length = List.replicate d m := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_replicate]; exact hsp.1
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact hsp.2.2.1 _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hkd : k ≤ d * m := by
    dsimp only [d]
    have := Nat.lt_div_mul_add (a := k) hmPos
    rw [Nat.add_mul, one_mul]; omega
  change min k ((List.range d).foldl (fun st _ => (st.1 ++ [st.2], gfMulBits q s av st.2))
    ([], gfMulBits q s av (gfMulBits q s av u))).1.flatten.length = k
  rw [hflatL, min_eq_left hkd]

lemma gfTailBits_zero {q a : ℕ} (hq : q ∈ qList) (k : ℕ) {av : Bits}
    (hav : av.length = q * (2 * 3 ^ a)) :
    gfTailBits q (3 ^ a) k av (List.replicate (q * (2 * 3 ^ a)) false) = List.replicate k false := by
  let s := 3 ^ a
  let m := q * (2 * s)
  let d := k / m + 1
  have hsp := gfTailBits_blocks_spec hq hav (@List.length_replicate Bool m false) d
  have hall0 : ∀ (j : ℕ) (hj : j < ((List.range d).foldl (fun st _ => (st.1 ++ [st.2], gfMulBits q s av st.2))
        ([], gfMulBits q s av (gfMulBits q s av (List.replicate m false)))).1.length),
      ((List.range d).foldl (fun st _ => (st.1 ++ [st.2], gfMulBits q s av st.2))
        ([], gfMulBits q s av (gfMulBits q s av (List.replicate m false)))).1[j] =
      List.replicate m false := by
    intro j hj
    apply bitsToGFm_injective hq (hsp.2.2.1 _ (List.getElem_mem hj)) List.length_replicate
    rw [hsp.2.2.2.2 j hj, bitsToGFm_zero, mul_zero]
  have hblEq : ((List.range d).foldl (fun st _ => (st.1 ++ [st.2], gfMulBits q s av st.2))
      ([], gfMulBits q s av (gfMulBits q s av (List.replicate m false)))).1 =
      List.replicate d (List.replicate m false) := by
    apply List.ext_getElem
    · rw [List.length_replicate]; exact hsp.1
    · intro j hj1 hj2
      simp only [List.getElem_replicate]
      exact hall0 j hj1
  have hflat : (List.replicate d (List.replicate m false)).flatten = List.replicate (d * m) false := by
    induction d with
    | zero => simp
    | succ d' ihd =>
      simp only [List.replicate_succ, List.flatten_cons, ihd, Nat.succ_mul, Nat.add_comm,
        ← List.replicate_add]
  unfold gfTailBits
  dsimp only [s, m, d] at hblEq hflat ⊢
  rw [hblEq, hflat, List.take_replicate]
  have hmPos : 0 < m := by
    have hq1 : 1 ≤ q := by
      simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hs : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
    dsimp only [m]; nlinarith
  have hkd : k ≤ d * m := by
    dsimp only [d]; have := Nat.lt_div_mul_add (a := k) hmPos; rw [Nat.add_mul, one_mul]; omega
  rw [min_eq_left hkd]

lemma gfTailBits_xorBits {q a : ℕ} (hq : q ∈ qList) (k : ℕ) {av u v : Bits}
    (hav : av.length = q * (2 * 3 ^ a)) (hu : u.length = q * (2 * 3 ^ a))
    (hv : v.length = q * (2 * 3 ^ a)) :
    gfTailBits q (3 ^ a) k av (xorBits u v) =
      xorBits (gfTailBits q (3 ^ a) k av u) (gfTailBits q (3 ^ a) k av v) := by
  let s := 3 ^ a
  let m := q * (2 * s)
  let d := k / m + 1
  have huv : (xorBits u v).length = m := xorBits_length_eq hu hv
  have hspU := gfTailBits_blocks_spec hq hav hu d
  have hspV := gfTailBits_blocks_spec hq hav hv d
  have hspUV := gfTailBits_blocks_spec hq hav huv d
  let bU := ((List.range d).foldl (fun st _ => (st.1 ++ [st.2], gfMulBits q s av st.2))
    ([], gfMulBits q s av (gfMulBits q s av u))).1
  let bV := ((List.range d).foldl (fun st _ => (st.1 ++ [st.2], gfMulBits q s av st.2))
    ([], gfMulBits q s av (gfMulBits q s av v))).1
  let bUV := ((List.range d).foldl (fun st _ => (st.1 ++ [st.2], gfMulBits q s av st.2))
    ([], gfMulBits q s av (gfMulBits q s av (xorBits u v)))).1
  have hLUlen : bU.length = d := hspU.1
  have hLVlen : bV.length = d := hspV.1
  have hLUVlen : bUV.length = d := hspUV.1
  have hblockEq : ∀ (j : ℕ) (hj : j < bUV.length),
      bUV[j] = xorBits (bU[j]'(by omega)) (bV[j]'(by omega)) := by
    intro j hj
    have hL1 := hspUV.2.2.1 _ (List.getElem_mem hj)
    have hLU := hspU.2.2.1 _ (List.getElem_mem (by omega : j < bU.length))
    have hLV := hspV.2.2.1 _ (List.getElem_mem (by omega : j < bV.length))
    apply bitsToGFm_injective hq hL1 (xorBits_length_eq hLU hLV)
    rw [bitsToGFm_xorBits hq hLU hLV, hspUV.2.2.2.2 j hj,
      hspU.2.2.2.2 j (by omega), hspV.2.2.2.2 j (by omega),
      bitsToGFm_xorBits hq hu hv, mul_add]
  have hflatEq : bUV.flatten = xorBits bU.flatten bV.flatten := by
    have hgen : ∀ (l1 l2 l3 : List Bits) (h12 : l1.length = l2.length) (h13 : l1.length = l3.length),
        (∀ (j : ℕ) (hj : j < l1.length), l1[j] = xorBits (l2[j]'(by omega)) (l3[j]'(by omega))) →
        (∀ c ∈ l2, c.length = m) → (∀ c ∈ l3, c.length = m) →
        l1.flatten = xorBits l2.flatten l3.flatten := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 l3 h12 h13 _ _ _
        cases l2 with
        | nil =>
          cases l3 with
          | nil => rfl
          | cons _ _ => simp at h13
        | cons _ _ => simp at h12
      | cons x1 xs1 ih =>
        intro l2 l3 h12 h13 hzip hl2 hl3
        cases l2 with
        | nil => simp at h12
        | cons x2 xs2 =>
          cases l3 with
          | nil => simp at h13
          | cons x3 xs3 =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at h12 h13
            have hx : x1 = xorBits x2 x3 := hzip 0 (by simp)
            have hrec := ih xs2 xs3 h12 h13
              (fun j hj => hzip (j + 1) (by simp [hj]))
              (fun c hc => hl2 c (by simp [hc]))
              (fun c hc => hl3 c (by simp [hc]))
            have hl2x : x2.length = m := hl2 x2 (by simp)
            have hl3x : x3.length = m := hl3 x3 (by simp)
            simp only [List.flatten_cons, hx, hrec]
            dsimp only [xorBits]
            rw [List.zipWith_append (by rw [hl2x, hl3x])]
    exact hgen bUV bU bV (by omega) (by omega) hblockEq hspU.2.2.1 hspV.2.2.1
  change bUV.flatten.take k = xorBits (bU.flatten.take k) (bV.flatten.take k)
  rw [hflatEq]
  dsimp only [xorBits]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_zipWith]
    omega
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_zipWith]

end OMA.NMC7454H2.GF


/-! ## Part 4: Walsh-Fourier Analysis, Linear-Functional Duality, and Affine-Subspace Sampler -/

namespace OMA.NMC7454H2.Fourier

open Finset
open scoped BigOperators
open Polynomial
open Classical
open OMA.S_tcs500_7454_efficient_split_state_non_malleable_code
open OMA.NMC7454H2.GF

/-! ### 4A. Elementary Walsh-Fourier Analysis on `Block N` -/

def xorBlock {N : ℕ} (x y : Block N) : Block N := fun i => xor (x i) (y i)
def zeroBlock (N : ℕ) : Block N := fun _ => false

lemma xorBlock_zero_left {N : ℕ} (x : Block N) : xorBlock (zeroBlock N) x = x := by
  funext i; simp [xorBlock, zeroBlock]

lemma xorBlock_zero_right {N : ℕ} (x : Block N) : xorBlock x (zeroBlock N) = x := by
  funext i; simp [xorBlock, zeroBlock]

lemma xorBlock_self {N : ℕ} (x : Block N) : xorBlock x x = zeroBlock N := by
  funext i; cases hx : x i <;> simp [xorBlock, zeroBlock, hx]

lemma xorBlock_comm {N : ℕ} (x y : Block N) : xorBlock x y = xorBlock y x := by
  funext i; simp [xorBlock, Bool.xor_comm]

lemma xorBlock_assoc {N : ℕ} (x y z : Block N) :
    xorBlock (xorBlock x y) z = xorBlock x (xorBlock y z) := by
  funext i; simp [xorBlock]

lemma xorBlock_involutive {N : ℕ} (c : Block N) : Function.Involutive (fun x => xorBlock x c) := by
  intro x; dsimp only; rw [xorBlock_assoc, xorBlock_self, xorBlock_zero_right]

lemma xorBlock_bijective {N : ℕ} (c : Block N) : Function.Bijective (fun x => xorBlock x c) :=
  (xorBlock_involutive c).bijective

lemma xorBlock_eq_zero_iff {N : ℕ} (x y : Block N) : xorBlock x y = zeroBlock N ↔ x = y := by
  constructor
  · intro h
    calc x = xorBlock x (xorBlock y y) := by rw [xorBlock_self, xorBlock_zero_right]
      _ = xorBlock (xorBlock x y) y := by rw [xorBlock_assoc]
      _ = y := by rw [h, xorBlock_zero_left]
  · rintro rfl; exact xorBlock_self x

def dotZ2 {N : ℕ} (x y : Block N) : ZMod 2 :=
  ∑ i : Fin N, if x i && y i then (1 : ZMod 2) else 0

lemma dotZ2_zero_left {N : ℕ} (y : Block N) : dotZ2 (zeroBlock N) y = 0 := by
  simp [dotZ2, zeroBlock]

lemma dotZ2_zero_right {N : ℕ} (x : Block N) : dotZ2 x (zeroBlock N) = 0 := by
  simp [dotZ2, zeroBlock]

lemma dotZ2_comm {N : ℕ} (x y : Block N) : dotZ2 x y = dotZ2 y x := by
  unfold dotZ2; apply Finset.sum_congr rfl; intro i _; rw [Bool.and_comm]

lemma dotZ2_xor_left {N : ℕ} (x y z : Block N) :
    dotZ2 (xorBlock x y) z = dotZ2 x z + dotZ2 y z := by
  unfold dotZ2 xorBlock
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> cases z i <;> decide

lemma dotZ2_xor_right {N : ℕ} (x y z : Block N) :
    dotZ2 x (xorBlock y z) = dotZ2 x y + dotZ2 x z := by
  rw [dotZ2_comm, dotZ2_xor_left, dotZ2_comm y, dotZ2_comm z]

def basisBlock {N : ℕ} (i : Fin N) : Block N := fun j => decide (j = i)

lemma dotZ2_basisBlock_right {N : ℕ} (v : Block N) (i : Fin N) :
    dotZ2 v (basisBlock i) = if v i then 1 else 0 := by
  unfold dotZ2 basisBlock
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma dotZ2_eq_zero_iff {N : ℕ} (v : Block N) :
    (∀ u : Block N, dotZ2 v u = 0) ↔ v = zeroBlock N := by
  constructor
  · intro h
    funext i
    have hi := h (basisBlock i)
    rw [dotZ2_basisBlock_right] at hi
    cases hv : v i
    · rfl
    · rw [hv] at hi; exact absurd hi (by decide)
  · rintro rfl u; exact dotZ2_zero_left u

noncomputable def walsh {N : ℕ} (γ x : Block N) : ℝ :=
  if dotZ2 γ x = 0 then 1 else -1

lemma walsh_zero_left {N : ℕ} (x : Block N) : walsh (zeroBlock N) x = 1 := by
  simp [walsh, dotZ2_zero_left]

lemma walsh_zero_right {N : ℕ} (γ : Block N) : walsh γ (zeroBlock N) = 1 := by
  simp [walsh, dotZ2_zero_right]

lemma walsh_comm {N : ℕ} (γ x : Block N) : walsh γ x = walsh x γ := by
  simp [walsh, dotZ2_comm]

lemma walsh_xor_right {N : ℕ} (γ x y : Block N) :
    walsh γ (xorBlock x y) = walsh γ x * walsh γ y := by
  unfold walsh
  rw [dotZ2_xor_right]
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hZ2 (dotZ2 γ x) with hx | hx <;> rcases hZ2 (dotZ2 γ y) with hy | hy <;>
    simp [hx, hy]
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  simp [h11]

lemma walsh_xor_left {N : ℕ} (γ₁ γ₂ x : Block N) :
    walsh (xorBlock γ₁ γ₂) x = walsh γ₁ x * walsh γ₂ x := by
  rw [walsh_comm, walsh_xor_right, walsh_comm x, walsh_comm x]

lemma walsh_mul_self {N : ℕ} (γ x : Block N) : walsh γ x * walsh γ x = 1 := by
  rw [← walsh_xor_right, xorBlock_self, walsh_zero_right]

lemma expect_walsh {N : ℕ} (γ : Block N) :
    (𝔼 x : Block N, walsh γ x) = if γ = zeroBlock N then 1 else 0 := by
  by_cases hγ : γ = zeroBlock N
  · subst hγ
    simp only [↓reduceIte, walsh_zero_left, Fintype.expect_const]
  · rw [if_neg hγ]
    have hex : ∃ u : Block N, dotZ2 γ u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hγ ((dotZ2_eq_zero_iff γ).mp hall)
    obtain ⟨u, hu⟩ := hex
    have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hu1 : dotZ2 γ u = 1 := (hZ2 (dotZ2 γ u)).resolve_left hu
    have hwu : walsh γ u = -1 := by simp [walsh, hu1]
    have hshift : (𝔼 x : Block N, walsh γ x) = 𝔼 x : Block N, walsh γ (xorBlock x u) :=
      (Fintype.expect_bijective (fun x => xorBlock x u) (xorBlock_bijective u) _ _ fun _ => rfl).symm
    have hneg : (𝔼 x : Block N, walsh γ (xorBlock x u)) = -(𝔼 x : Block N, walsh γ x) := by
      have hpoint : ∀ x : Block N, walsh γ (xorBlock x u) = (-1 : ℝ) * walsh γ x := fun x => by
        rw [walsh_xor_right, hwu]; ring
      rw [Finset.expect_congr rfl fun x _ => hpoint x, ← Finset.mul_expect]; ring
    linarith

lemma expect_walsh_mul {N : ℕ} (γ₁ γ₂ : Block N) :
    (𝔼 x : Block N, walsh γ₁ x * walsh γ₂ x) = if γ₁ = γ₂ then 1 else 0 := by
  have h1 : (fun x => walsh γ₁ x * walsh γ₂ x) = fun x => walsh (xorBlock γ₁ γ₂) x :=
    funext fun x => (walsh_xor_left γ₁ γ₂ x).symm
  rw [h1, expect_walsh]
  simp only [xorBlock_eq_zero_iff]

noncomputable def fhat {N : ℕ} (a : Block N → ℝ) (γ : Block N) : ℝ :=
  𝔼 x : Block N, a x * walsh γ x

lemma fhat_zero {N : ℕ} (a : Block N → ℝ) : fhat a (zeroBlock N) = 𝔼 x : Block N, a x := by
  simp [fhat, walsh_zero_left]

lemma fourier_inversion {N : ℕ} (a : Block N → ℝ) (x : Block N) :
    a x = ∑ γ : Block N, fhat a γ * walsh γ x := by
  unfold fhat
  simp_rw [Finset.expect_mul, ← Finset.expect_sum_comm]
  have hinner : ∀ y : Block N,
      (∑ γ : Block N, a y * walsh γ y * walsh γ x) =
        if y = x then (Fintype.card (Block N) : ℝ) * a y else 0 := by
    intro y
    have hfac : (∑ γ : Block N, a y * walsh γ y * walsh γ x) =
        a y * ∑ γ : Block N, walsh γ (xorBlock y x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro γ _
      rw [walsh_xor_right]; ring
    rw [hfac]
    have hsum : (∑ γ : Block N, walsh γ (xorBlock y x)) =
        (Fintype.card (Block N) : ℝ) * (𝔼 γ : Block N, walsh γ (xorBlock y x)) := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    rw [hsum]
    have hcomm : (𝔼 γ : Block N, walsh γ (xorBlock y x)) = 𝔼 γ : Block N, walsh (xorBlock y x) γ :=
      Finset.expect_congr rfl fun γ _ => walsh_comm γ _
    rw [hcomm, expect_walsh]
    simp only [xorBlock_eq_zero_iff]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma parseval {N : ℕ} (a : Block N → ℝ) :
    (∑ γ : Block N, fhat a γ ^ 2) = 𝔼 x : Block N, a x ^ 2 := by
  have h1 : (𝔼 x : Block N, a x ^ 2) =
      𝔼 x : Block N, ∑ γ : Block N, fhat a γ * (a x * walsh γ x) := by
    apply Finset.expect_congr rfl
    intro x _
    calc a x ^ 2 = a x * a x := sq (a x)
      _ = a x * ∑ γ : Block N, fhat a γ * walsh γ x := by
          conv_lhs => arg 2; rw [fourier_inversion a x]
      _ = ∑ γ : Block N, fhat a γ * (a x * walsh γ x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro γ _; ring
  rw [h1, Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  rw [← Finset.mul_expect, sq]
  rfl

lemma expect_walsh_linear {r N : ℕ} (L : Block r → Block N)
    (hLxor : ∀ i j, L (xorBlock i j) = xorBlock (L i) (L j)) (γ : Block N) :
    (𝔼 i : Block r, walsh γ (L i)) = if (∀ i, dotZ2 γ (L i) = 0) then 1 else 0 := by
  by_cases hall : ∀ i, dotZ2 γ (L i) = 0
  · rw [if_pos hall]
    have h1 : ∀ i, walsh γ (L i) = 1 := fun i => by simp [walsh, hall i]
    simp_rw [h1, Fintype.expect_const]
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hi1 : dotZ2 γ (L i₀) = 1 := (hZ2 (dotZ2 γ (L i₀))).resolve_left hi₀
    have hwi : walsh γ (L i₀) = -1 := by simp [walsh, hi1]
    have hshift : (𝔼 i : Block r, walsh γ (L i)) = 𝔼 i : Block r, walsh γ (L (xorBlock i i₀)) :=
      (Fintype.expect_bijective (fun i => xorBlock i i₀) (xorBlock_bijective i₀) _ _ fun _ => rfl).symm
    have hneg : (𝔼 i : Block r, walsh γ (L (xorBlock i i₀))) = -(𝔼 i : Block r, walsh γ (L i)) := by
      have hpoint : ∀ i, walsh γ (L (xorBlock i i₀)) = (-1 : ℝ) * walsh γ (L i) := fun i => by
        rw [hLxor, walsh_xor_right, hwi]; ring
      simp_rw [hpoint]
      rw [← Finset.mul_expect]; ring
    linarith

lemma coset_variance_eq {r N : ℕ} (L : Block r → Block N)
    (hLxor : ∀ i j, L (xorBlock i j) = xorBlock (L i) (L j)) (a : Block N → ℝ) :
    (𝔼 v : Block N, ((𝔼 i : Block r, a (xorBlock v (L i))) - 𝔼 x, a x) ^ 2) =
      ∑ γ : Block N, if γ ≠ zeroBlock N ∧ ∀ i, dotZ2 γ (L i) = 0 then fhat a γ ^ 2 else 0 := by
  have hdiff : ∀ v : Block N,
      (𝔼 i : Block r, a (xorBlock v (L i))) - (𝔼 x : Block N, a x) =
        ∑ γ : Block N,
          if γ ≠ zeroBlock N ∧ ∀ i, dotZ2 γ (L i) = 0 then fhat a γ * walsh γ v else 0 := by
    intro v
    have hL0 : L (zeroBlock r) = zeroBlock N := by
      have := hLxor (zeroBlock r) (zeroBlock r)
      rw [xorBlock_self, xorBlock_self] at this
      exact this
    have hexp : (𝔼 i : Block r, a (xorBlock v (L i))) =
        ∑ γ : Block N, if ∀ i, dotZ2 γ (L i) = 0 then fhat a γ * walsh γ v else 0 := by
      have hinv : ∀ i, a (xorBlock v (L i)) =
          ∑ γ : Block N, (fhat a γ * walsh γ v) * walsh γ (L i) := fun i => by
        rw [fourier_inversion a (xorBlock v (L i))]
        apply Finset.sum_congr rfl
        intro γ _; rw [walsh_xor_right]; ring
      simp_rw [hinv, Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro γ _
      rw [← Finset.mul_expect, expect_walsh_linear L hLxor γ]
      split_ifs <;> ring
    rw [hexp]
    have hsplit : (∑ γ : Block N, if ∀ i, dotZ2 γ (L i) = 0 then fhat a γ * walsh γ v else 0) =
        (fhat a (zeroBlock N) * walsh (zeroBlock N) v) +
        ∑ γ : Block N, if γ ≠ zeroBlock N ∧ ∀ i, dotZ2 γ (L i) = 0 then fhat a γ * walsh γ v else 0 := by
      have h0 : ∀ i, dotZ2 (zeroBlock N) (L i) = 0 := fun i => dotZ2_zero_left _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroBlock N)), if_pos h0]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroBlock N))]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      apply Finset.sum_congr rfl
      intro γ hγ
      have hne : γ ≠ zeroBlock N := (Finset.mem_erase.mp hγ).1
      simp [hne]
    rw [hsplit, fhat_zero, walsh_zero_left, mul_one, add_sub_cancel_left]
  simp_rw [hdiff]
  let c : Block N → ℝ := fun γ =>
    if γ ≠ zeroBlock N ∧ ∀ i, dotZ2 γ (L i) = 0 then fhat a γ else 0
  have hsq : ∀ v : Block N,
      (∑ γ : Block N, if γ ≠ zeroBlock N ∧ ∀ i, dotZ2 γ (L i) = 0 then fhat a γ * walsh γ v else 0) ^ 2 =
        ∑ γ₁ : Block N, ∑ γ₂ : Block N, (c γ₁ * c γ₂) * (walsh γ₁ v * walsh γ₂ v) := by
    intro v
    have hc : (∑ γ : Block N, if γ ≠ zeroBlock N ∧ ∀ i, dotZ2 γ (L i) = 0 then fhat a γ * walsh γ v else 0) =
        ∑ γ : Block N, c γ * walsh γ v := by
      apply Finset.sum_congr rfl
      intro γ _; dsimp only [c]; split_ifs <;> ring
    rw [hc, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro γ₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ₂ _; ring
  simp_rw [hsq, Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro γ₁ _
  have hinner : (∑ γ₂ : Block N, 𝔼 v : Block N, c γ₁ * c γ₂ * (walsh γ₁ v * walsh γ₂ v)) =
      c γ₁ ^ 2 := by
    have hterm : ∀ γ₂ : Block N,
        (𝔼 v : Block N, c γ₁ * c γ₂ * (walsh γ₁ v * walsh γ₂ v)) =
          if γ₁ = γ₂ then c γ₁ * c γ₂ else 0 := fun γ₂ => by
      rw [← Finset.mul_expect, expect_walsh_mul]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq]
    simp [sq]
  rw [hinner]
  dsimp only [c]
  split_ifs <;> simp

lemma coset_variance_shift {r N : ℕ} (L : Block r → Block N) (shift : Block N) (a : Block N → ℝ) :
    (𝔼 v : Block N, ((𝔼 i : Block r, a (xorBlock (xorBlock v (L i)) shift)) - 𝔼 x, a x) ^ 2) =
      (𝔼 v : Block N, ((𝔼 i : Block r, a (xorBlock v (L i))) - 𝔼 x, a x) ^ 2) := by
  have heq : ∀ v : Block N, (fun i => a (xorBlock (xorBlock v (L i)) shift)) =
      fun i => a (xorBlock (xorBlock v shift) (L i)) := fun v => by
    funext i; congr 1
    rw [xorBlock_assoc, xorBlock_comm (L i) shift, ← xorBlock_assoc]
  simp_rw [heq]
  exact Fintype.expect_bijective (fun v => xorBlock v shift) (xorBlock_bijective shift) _ _ fun _ => rfl

/-! ### 4B. Linear-Functional Duality on `GFm q a` -/

lemma ofFn_xorBlock {N : ℕ} (x y : Block N) :
    List.ofFn (xorBlock x y) = xorBits (List.ofFn x) (List.ofFn y) := by
  apply List.ext_getElem
  · simp [xorBits]
  · intro i hi1 hi2
    simp [xorBits, xorBlock]

lemma ofFn_zeroBlock (N : ℕ) :
    List.ofFn (zeroBlock N) = List.replicate N false := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp [zeroBlock]

lemma blockToGFm_xor {q a : ℕ} (hq : q ∈ qList) (x y : Block (q * (2 * 3 ^ a))) :
    blockToGFm q a (xorBlock x y) = blockToGFm q a x + blockToGFm q a y := by
  unfold blockToGFm
  rw [ofFn_xorBlock, bitsToGFm_xorBits hq List.length_ofFn List.length_ofFn]

lemma blockToGFm_zero {q a : ℕ} (_hq : q ∈ qList) :
    blockToGFm q a (zeroBlock (q * (2 * 3 ^ a))) = 0 := by
  unfold blockToGFm
  rw [ofFn_zeroBlock]
  exact bitsToGFm_zero q a

lemma m_pos_of_mem_qList {q : ℕ} (hq : q ∈ qList) (a : ℕ) : 0 < q * (2 * 3 ^ a) := by
  have hq1 : 1 ≤ q := by
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hs : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by decide)
  nlinarith

noncomputable def blockToGFmEquiv (q a : ℕ) (hq : q ∈ qList) :
    Block (q * (2 * 3 ^ a)) ≃ GFm q a :=
  Equiv.ofBijective (blockToGFm q a) (blockToGFm_bijective hq)

lemma blockToGFmEquiv_symm_add {q a : ℕ} (hq : q ∈ qList) (x y : GFm q a) :
    (blockToGFmEquiv q a hq).symm (x + y) =
      xorBlock ((blockToGFmEquiv q a hq).symm x) ((blockToGFmEquiv q a hq).symm y) := by
  apply (blockToGFmEquiv q a hq).injective
  simp only [Equiv.apply_symm_apply]
  change x + y = blockToGFm q a (xorBlock ((blockToGFmEquiv q a hq).symm x) ((blockToGFmEquiv q a hq).symm y))
  rw [blockToGFm_xor hq]
  exact congrArg₂ (· + ·) ((blockToGFmEquiv q a hq).apply_symm_apply x).symm
    ((blockToGFmEquiv q a hq).apply_symm_apply y).symm

noncomputable def coord0 (q a : ℕ) (hq : q ∈ qList) (x : GFm q a) : ZMod 2 :=
  if (blockToGFmEquiv q a hq).symm x ⟨0, m_pos_of_mem_qList hq a⟩ then 1 else 0

lemma coord0_add {q a : ℕ} (hq : q ∈ qList) (x y : GFm q a) :
    coord0 q a hq (x + y) = coord0 q a hq x + coord0 q a hq y := by
  unfold coord0
  rw [blockToGFmEquiv_symm_add hq x y]
  dsimp only [xorBlock]
  have hbool : ∀ b₁ b₂ : Bool,
      (if xor b₁ b₂ then (1 : ZMod 2) else 0) = (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by
    decide
  exact hbool _ _

lemma coord0_zero {q a : ℕ} (hq : q ∈ qList) : coord0 q a hq 0 = 0 := by
  have h := coord0_add hq (0 : GFm q a) (0 : GFm q a)
  rw [add_zero] at h
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hZ2 (coord0 q a hq 0) with h0 | h1
  · exact h0
  · rw [h1] at h; exact absurd h (by decide)

lemma coord0_one {q a : ℕ} (hq : q ∈ qList) : coord0 q a hq 1 = 1 := by
  let e0 : Block (q * (2 * 3 ^ a)) := basisBlock ⟨0, m_pos_of_mem_qList hq a⟩
  have hof : List.ofFn e0 = oneBits (q * (2 * 3 ^ a)) := by
    apply List.ext_getElem
    · simp [oneBits]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, e0, basisBlock, oneBits, List.getElem_map, List.getElem_range]
      simp [Fin.ext_iff]
  have hval : blockToGFm q a e0 = 1 := by
    unfold blockToGFm; rw [hof]; exact bitsToGFm_one hq
  have hsymm : (blockToGFmEquiv q a hq).symm 1 = e0 := by
    apply (blockToGFmEquiv q a hq).injective
    simpa [blockToGFmEquiv] using hval.symm
  unfold coord0
  rw [hsymm]
  simp [e0, basisBlock]

lemma blockToGFm_sum_basis {q a : ℕ} (hq : q ∈ qList) (u : Block (q * (2 * 3 ^ a))) :
    blockToGFm q a u =
      ∑ i : Fin (q * (2 * 3 ^ a)), if u i then blockToGFm q a (basisBlock i) else 0 := by
  let m := q * (2 * 3 ^ a)
  have hgen : ∀ (s : Finset (Fin m)),
      blockToGFm q a (fun j => decide (j ∈ s) && u j) =
        ∑ i ∈ s, if u i then blockToGFm q a (basisBlock i) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun j : Fin m => decide (j ∈ (∅ : Finset (Fin m))) && u j) = zeroBlock m := by
        funext j; simp [zeroBlock]
      rw [h0, blockToGFm_zero hq, Finset.sum_empty]
    | @insert i₀ s hi₀ ih =>
      rw [Finset.sum_insert hi₀]
      have hdecomp : (fun j : Fin m => decide (j ∈ insert i₀ s) && u j) =
          xorBlock (if u i₀ then basisBlock i₀ else zeroBlock m)
            (fun j : Fin m => decide (j ∈ s) && u j) := by
        funext j
        by_cases hj : j = i₀
        · subst hj
          have hnot : j ∉ s := hi₀
          cases hu : u j <;> simp [xorBlock, basisBlock, zeroBlock, hnot, hu]
        · have hmem : (j ∈ insert i₀ s) ↔ (j ∈ s) := by simp [hj]
          cases hu : u i₀ <;> simp [xorBlock, basisBlock, zeroBlock, hj, hmem]
      rw [hdecomp, blockToGFm_xor hq, ih]
      split_ifs
      · rfl
      · rw [blockToGFm_zero hq]
  have huniv : (fun j : Fin m => decide (j ∈ (Finset.univ : Finset (Fin m))) && u j) = u := by
    funext j; simp
  simpa [huniv] using hgen Finset.univ

noncomputable def dualVec (q a : ℕ) (hq : q ∈ qList) (y : GFm q a) : Block (q * (2 * 3 ^ a)) :=
  fun i => decide (coord0 q a hq (y * blockToGFm q a (basisBlock i)) = 1)

lemma dotZ2_dualVec {q a : ℕ} (hq : q ∈ qList) (y : GFm q a) (u : Block (q * (2 * 3 ^ a))) :
    dotZ2 (dualVec q a hq y) u = coord0 q a hq (y * blockToGFm q a u) := by
  have hmap_sum : ∀ (s : Finset (Fin (q * (2 * 3 ^ a)))) (f : Fin (q * (2 * 3 ^ a)) → GFm q a),
      coord0 q a hq (∑ i ∈ s, f i) = ∑ i ∈ s, coord0 q a hq (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [coord0_zero hq]
    | @insert i₀ s hi₀ ih =>
      rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, coord0_add hq, ih]
  rw [blockToGFm_sum_basis hq u, Finset.mul_sum, hmap_sum Finset.univ]
  unfold dotZ2 dualVec
  apply Finset.sum_congr rfl
  intro i _
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  cases hu : u i
  · simp [coord0_zero hq]
  · simp only [Bool.and_true, ↓reduceIte]
    rcases hZ2 (coord0 q a hq (y * blockToGFm q a (basisBlock i))) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide

lemma dualVec_bijective {q a : ℕ} (hq : q ∈ qList) :
    Function.Bijective (dualVec q a hq) := by
  have : Fact (Irreducible (basePoly q)) := ⟨basePoly_irreducible q hq⟩
  have : Fact (Irreducible (cycloPoly q a)) := ⟨cycloPoly_irreducible q hq a⟩
  have : Finite (GFq q) := finite_adjoinRoot_of_finite (basePoly_irreducible q hq).ne_zero
  have : Finite (GFm q a) := finite_adjoinRoot_of_finite (cycloPoly_irreducible q hq a).ne_zero
  let _ : Fintype (GFm q a) := Fintype.ofFinite (GFm q a)
  have hinj : Function.Injective (dualVec q a hq) := by
    intro y₁ y₂ heq
    by_contra hne
    have hsub : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
    let u := (blockToGFmEquiv q a hq).symm (y₁ - y₂)⁻¹
    have hu : blockToGFm q a u = (y₁ - y₂)⁻¹ := (blockToGFmEquiv q a hq).apply_symm_apply _
    have h1 := dotZ2_dualVec hq y₁ u
    have h2 := dotZ2_dualVec hq y₂ u
    rw [heq] at h1
    have hadd : coord0 q a hq ((y₁ - y₂) * blockToGFm q a u) = 0 := by
      have hchar : (y₁ - y₂) * blockToGFm q a u = y₁ * blockToGFm q a u + y₂ * blockToGFm q a u := by
        have : CharP (GFq q) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) (GFq q)).injective 2
        have : CharP (GFm q a) 2 := charP_of_injective_algebraMap (algebraMap (GFq q) (GFm q a)).injective 2
        have hneg : -y₂ = y₂ := by
          have h2 : (2 : GFm q a) = 0 := CharP.cast_eq_zero (GFm q a) 2
          have hsum : y₂ + y₂ = 0 := by
            calc y₂ + y₂ = 2 * y₂ := by ring
              _ = 0 := by rw [h2, zero_mul]
          exact (eq_neg_of_add_eq_zero_left hsum).symm
        rw [sub_eq_add_neg, hneg, add_mul]
      rw [hchar, coord0_add hq, ← h1, ← h2]
      have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hZ2 (dotZ2 (dualVec q a hq y₂) u) with h0 | h1'
      · rw [h0]; rfl
      · rw [h1']; rfl
    rw [hu, mul_inv_cancel₀ hsub, coord0_one hq] at hadd
    exact absurd hadd (by decide)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  rw [← Nat.card_eq_fintype_card (α := GFm q a), natCard_GFm hq,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

noncomputable def dualPhi (q a : ℕ) (hq : q ∈ qList) :
    Block (q * (2 * 3 ^ a)) ≃ GFm q a :=
  (Equiv.ofBijective (dualVec q a hq) (dualVec_bijective hq)).symm

lemma dotZ2_eq_coord0_dualPhi {q a : ℕ} (hq : q ∈ qList)
    (v u : Block (q * (2 * 3 ^ a))) :
    dotZ2 v u = coord0 q a hq (dualPhi q a hq v * blockToGFm q a u) := by
  have hv : dualVec q a hq (dualPhi q a hq v) = v :=
    (Equiv.ofBijective (dualVec q a hq) (dualVec_bijective hq)).apply_symm_apply v
  conv_lhs => rw [← hv]
  exact dotZ2_dualVec hq (dualPhi q a hq v) u

lemma dualPhi_eq_zero_iff {q a : ℕ} (hq : q ∈ qList) (v : Block (q * (2 * 3 ^ a))) :
    dualPhi q a hq v = 0 ↔ v = zeroBlock (q * (2 * 3 ^ a)) := by
  constructor
  · intro h0
    rw [← dotZ2_eq_zero_iff]
    intro u
    rw [dotZ2_eq_coord0_dualPhi hq v u, h0, zero_mul, coord0_zero hq]
  · intro hv
    apply (dualVec_bijective hq).1
    have h1 : dualVec q a hq (dualPhi q a hq v) = v :=
      (Equiv.ofBijective (dualVec q a hq) (dualVec_bijective hq)).apply_symm_apply v
    have h0 : dualVec q a hq 0 = zeroBlock (q * (2 * 3 ^ a)) := by
      funext i; simp [dualVec, zeroBlock, coord0_zero hq]
    rw [h1, h0, hv]

/-! ### 4C. Bit-Level `dotBits`, `matVecBits`, and Affine-Subspace Sampler `X, Y, D` -/

def bitsToBlock (N : ℕ) (bs : Bits) : Block N :=
  fun i => bs[i.val]?.getD false

lemma bitsToBlock_ofFn {N : ℕ} (x : Block N) : bitsToBlock N (List.ofFn x) = x := by
  funext i
  simp [bitsToBlock]

lemma ofFn_bitsToBlock {N : ℕ} {bs : Bits} (h : bs.length = N) :
    List.ofFn (bitsToBlock N bs) = bs := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, bitsToBlock]
    rw [List.getElem?_eq_getElem hi2]
    rfl

lemma bitsToBlock_xorBits {N : ℕ} {a b : Bits} (ha : a.length = N) (hb : b.length = N) :
    bitsToBlock N (xorBits a b) = xorBlock (bitsToBlock N a) (bitsToBlock N b) := by
  funext i
  have hi : i.val < N := i.isLt
  simp only [bitsToBlock, xorBlock]
  rw [List.getElem?_eq_getElem (by rw [xorBits_length_eq ha hb]; exact hi),
    List.getElem?_eq_getElem (by omega : i.val < a.length),
    List.getElem?_eq_getElem (by omega : i.val < b.length)]
  simp [xorBits]

lemma bitsToBlock_replicate_false (N : ℕ) :
    bitsToBlock N (List.replicate N false) = zeroBlock N := by
  funext i
  simp [bitsToBlock, zeroBlock, i.isLt]

lemma xorBits_self {a : Bits} : xorBits a a = List.replicate a.length false := by
  apply List.ext_getElem
  · simp [xorBits]
  · intro i hi1 hi2
    simp only [xorBits, List.getElem_zipWith, List.getElem_replicate]
    cases a[i]'(by simp [xorBits] at hi1; exact hi1) <;> rfl

lemma xorBits_comm (a b : Bits) : xorBits a b = xorBits b a := by
  apply List.ext_getElem
  · simp [xorBits, Nat.min_comm]
  · intro i hi1 hi2
    simp only [xorBits, List.getElem_zipWith]
    exact Bool.xor_comm _ _

lemma xorBits_assoc (a b c : Bits) : xorBits (xorBits a b) c = xorBits a (xorBits b c) := by
  apply List.ext_getElem
  · simp [xorBits, Nat.min_assoc]
  · intro i hi1 hi2
    simp only [xorBits, List.getElem_zipWith, Bool.xor_assoc]

lemma xorBits_zero_left {a : Bits} : xorBits (List.replicate a.length false) a = a := by
  apply List.ext_getElem
  · simp [xorBits]
  · intro i hi1 hi2
    simp [xorBits]

lemma xorBits_zero_right {a : Bits} : xorBits a (List.replicate a.length false) = a := by
  rw [xorBits_comm, xorBits_zero_left]

lemma xorBits_append {a₁ b₁ a₂ b₂ : Bits} (h : a₁.length = b₁.length) :
    xorBits (a₁ ++ a₂) (b₁ ++ b₂) = xorBits a₁ b₁ ++ xorBits a₂ b₂ := by
  dsimp only [xorBits]
  exact List.zipWith_append h

lemma xorBits_take (n : ℕ) (a b : Bits) :
    (xorBits a b).take n = xorBits (a.take n) (b.take n) := by
  apply List.ext_getElem
  · simp [xorBits]; omega
  · intro i hi1 hi2
    simp [xorBits]

lemma xorBits_drop (n : ℕ) (a b : Bits) :
    (xorBits a b).drop n = xorBits (a.drop n) (b.drop n) := by
  apply List.ext_getElem
  · simp [xorBits]; omega
  · intro i hi1 hi2
    simp [xorBits]

def dotBits (a b : Bits) : Bool :=
  (List.zipWith (fun x y => x && y) a b).foldl xor false

lemma foldl_xor_bool (init : Bool) (l : Bits) :
    l.foldl xor init = xor init (l.foldl xor false) := by
  induction l generalizing init with
  | nil => cases init <;> rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init b), ih b, Bool.xor_assoc]

lemma dotBits_ofFn {N : ℕ} (x y : Block N) :
    (if dotBits (List.ofFn x) (List.ofFn y) then (1 : ZMod 2) else 0) = dotZ2 x y := by
  induction N with
  | zero => simp [dotBits, dotZ2]
  | succ N ih =>
    simp only [dotBits, List.ofFn_succ, List.zipWith_cons_cons, List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_bool]
    have hrec := ih (fun i => x i.succ) (fun i => y i.succ)
    dsimp only [dotBits] at hrec
    unfold dotZ2
    rw [Fin.sum_univ_succ]
    change (if xor (x 0 && y 0) (List.foldl xor false (List.zipWith (fun x y => x && y)
        (List.ofFn fun i => x i.succ) (List.ofFn fun i => y i.succ))) then (1 : ZMod 2) else 0) =
      (if x 0 && y 0 then (1 : ZMod 2) else 0) + dotZ2 (fun i => x i.succ) (fun i => y i.succ)
    have hbool : ∀ b₁ b₂ : Bool,
        (if xor b₁ b₂ then (1 : ZMod 2) else 0) = (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by
      intro b₁ b₂; cases b₁ <;> cases b₂ <;> rfl
    rw [hbool]
    congr 1

lemma dotBits_eq_zero_of_zero_right {a : Bits} (n : ℕ) :
    dotBits a (List.replicate n false) = false := by
  induction a generalizing n with
  | nil => rfl
  | cons b bs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [dotBits, List.replicate_succ, List.zipWith_cons_cons, Bool.and_false,
        List.foldl_cons, Bool.false_xor]
      exact ih n

lemma dotBits_xor_right {r u v : Bits} {m : ℕ} (hr : r.length = m) (hu : u.length = m) (hv : v.length = m) :
    dotBits r (xorBits u v) = xor (dotBits r u) (dotBits r v) := by
  have h1 := dotBits_ofFn (bitsToBlock m r) (bitsToBlock m (xorBits u v))
  have h2 := dotBits_ofFn (bitsToBlock m r) (bitsToBlock m u)
  have h3 := dotBits_ofFn (bitsToBlock m r) (bitsToBlock m v)
  rw [ofFn_bitsToBlock hr, ofFn_bitsToBlock (xorBits_length_eq hu hv)] at h1
  rw [ofFn_bitsToBlock hr, ofFn_bitsToBlock hu] at h2
  rw [ofFn_bitsToBlock hr, ofFn_bitsToBlock hv] at h3
  rw [bitsToBlock_xorBits hu hv, dotZ2_xor_right, ← h2, ← h3] at h1
  cases ha : dotBits r (xorBits u v) <;> cases hb : dotBits r u <;> cases hc : dotBits r v <;>
    simp_all [Bool.xor]

def matVecBits (rows cols : ℕ) (B u : Bits) : Bits :=
  (List.range rows).map (fun j => dotBits ((B.drop (j * cols)).take cols) u)

lemma matVecBits_length (rows cols : ℕ) (B u : Bits) :
    (matVecBits rows cols B u).length = rows := by
  simp [matVecBits]

lemma matVecBits_zero_right (rows cols : ℕ) (B : Bits) :
    matVecBits rows cols B (List.replicate cols false) = List.replicate rows false := by
  apply List.ext_getElem
  · simp [matVecBits]
  · intro j hj1 hj2
    simp only [matVecBits, List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact dotBits_eq_zero_of_zero_right cols

lemma matVecBits_xor_right {rows cols : ℕ} {B u v : Bits}
    (hB : B.length = rows * cols) (hu : u.length = cols) (hv : v.length = cols) :
    matVecBits rows cols B (xorBits u v) =
      xorBits (matVecBits rows cols B u) (matVecBits rows cols B v) := by
  apply List.ext_getElem
  · simp [matVecBits, xorBits]
  · intro j hj1 hj2
    simp only [matVecBits, List.length_map, List.length_range] at hj1
    simp only [matVecBits, xorBits, List.getElem_map, List.getElem_range, List.getElem_zipWith]
    have hrowL : ((B.drop (j * cols)).take cols).length = cols := by
      simp only [List.length_take, List.length_drop, hB]
      have h1 : (j + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hj1
      rw [Nat.succ_mul] at h1; omega
    exact dotBits_xor_right hrowL hu hv

def zWidth (k : ℕ) : ℕ :=
  (k + 2 * rParam k) + fieldM (rParam k) + (rParam k - fieldM (rParam k)) * fieldM (rParam k)

def linMapBits (k : ℕ) (av B i : Bits) : Bits :=
  let r := rParam k
  let q := fieldQ r
  let s := fieldS r
  let m := fieldM r
  let u := i.take m
  let w := i.drop m
  let p := gfMulBits q s av u
  let qv := matVecBits (r - m) m B u
  let t := gfTailBits q s k av u
  u ++ w ++ p ++ qv ++ t

lemma qList_ge_one {q : ℕ} (hq : q ∈ qList) : 1 ≤ q := by
  simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma expect_prod_type {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]

lemma linMapBits_length {k : ℕ} (hr : 22 ≤ rParam k) {av B i : Bits}
    (hav : av.length = fieldM (rParam k)) (hi : i.length = rParam k) :
    (linMapBits k av B i).length = k + 2 * rParam k := by
  let r := rParam k
  let q := fieldQ r
  let a := fieldA r
  let s := fieldS r
  let m := fieldM r
  obtain ⟨hS, _, _⟩ := pickAPow3_spec hr
  obtain ⟨hmr, _, _⟩ := fieldM_bounds hr
  have hq : q ∈ qList := fieldQ_mem r
  have hq1 : 1 ≤ q := qList_ge_one hq
  have huL : (i.take m).length = m := by simp [hi]; omega
  have hwL : (i.drop m).length = r - m := by simp [hi]; rfl
  have hpL : (gfMulBits q s av (i.take m)).length = m := gfMulBits_length hq1 hav
  have hqvL : (matVecBits (r - m) m B (i.take m)).length = r - m := matVecBits_length _ _ _ _
  have htL : (gfTailBits q s k av (i.take m)).length = k := by
    have hmeq : m = q * (2 * 3 ^ a) := by dsimp only [m, fieldM]; rw [hS]
    change (gfTailBits q s k av (i.take m)).length = k
    rw [show s = 3 ^ a from hS]
    exact gfTailBits_length hq k (by rw [← hmeq]; exact hav) (by rw [← hmeq]; exact huL)
  unfold linMapBits
  simp only [List.length_append]
  change (i.take m).length + (i.drop m).length + (gfMulBits q s av (i.take m)).length +
    (matVecBits (r - m) m B (i.take m)).length + (gfTailBits q s k av (i.take m)).length = k + 2 * r
  rw [huL, hwL, hpL, hqvL, htL]
  have hmr' : m ≤ r := hmr
  omega

lemma linMapBits_xor {k : ℕ} (hr : 22 ≤ rParam k) {av B i₁ i₂ : Bits}
    (hav : av.length = fieldM (rParam k))
    (hB : B.length = (rParam k - fieldM (rParam k)) * fieldM (rParam k))
    (hi₁ : i₁.length = rParam k) (hi₂ : i₂.length = rParam k) :
    linMapBits k av B (xorBits i₁ i₂) =
      xorBits (linMapBits k av B i₁) (linMapBits k av B i₂) := by
  let r := rParam k
  let q := fieldQ r
  let a := fieldA r
  let s := fieldS r
  let m := fieldM r
  obtain ⟨hS, _, _⟩ := pickAPow3_spec hr
  obtain ⟨hmr, _, _⟩ := fieldM_bounds hr
  have hq : q ∈ qList := fieldQ_mem r
  have hq1 : 1 ≤ q := qList_ge_one hq
  have hmeq : m = q * (2 * 3 ^ a) := by dsimp only [m, fieldM]; rw [hS]
  have hmr' : m ≤ r := hmr
  have hu1 : (i₁.take m).length = m := by simp [hi₁]; omega
  have hu2 : (i₂.take m).length = m := by simp [hi₂]; omega
  have hw1 : (i₁.drop m).length = r - m := by simp [hi₁]; rfl
  have hw2 : (i₂.drop m).length = r - m := by simp [hi₂]; rfl
  have hp1 : (gfMulBits q s av (i₁.take m)).length = m := gfMulBits_length hq1 hav
  have hp2 : (gfMulBits q s av (i₂.take m)).length = m := gfMulBits_length hq1 hav
  have hqv1 : (matVecBits (r - m) m B (i₁.take m)).length = r - m := matVecBits_length _ _ _ _
  have hqv2 : (matVecBits (r - m) m B (i₂.take m)).length = r - m := matVecBits_length _ _ _ _
  have hmul_xor : gfMulBits q s av (xorBits (i₁.take m) (i₂.take m)) =
      xorBits (gfMulBits q s av (i₁.take m)) (gfMulBits q s av (i₂.take m)) := by
    rw [show s = 3 ^ a from hS]
    apply bitsToGFm_injective hq
      (gfMulBits_length hq1 (by rw [← hmeq]; exact hav))
      (xorBits_length_eq (gfMulBits_length hq1 (by rw [← hmeq]; exact hav))
        (gfMulBits_length hq1 (by rw [← hmeq]; exact hav)))
    rw [bitsToGFm_gfMulBits hq (by rw [← hmeq]; exact hav)
          (xorBits_length_eq (by rw [← hmeq]; exact hu1) (by rw [← hmeq]; exact hu2)),
      bitsToGFm_xorBits hq (by rw [← hmeq]; exact hu1) (by rw [← hmeq]; exact hu2),
      mul_add, bitsToGFm_xorBits hq (gfMulBits_length hq1 (by rw [← hmeq]; exact hav))
        (gfMulBits_length hq1 (by rw [← hmeq]; exact hav)),
      bitsToGFm_gfMulBits hq (by rw [← hmeq]; exact hav) (by rw [← hmeq]; exact hu1),
      bitsToGFm_gfMulBits hq (by rw [← hmeq]; exact hav) (by rw [← hmeq]; exact hu2)]
  have hmv_xor : matVecBits (r - m) m B (xorBits (i₁.take m) (i₂.take m)) =
      xorBits (matVecBits (r - m) m B (i₁.take m)) (matVecBits (r - m) m B (i₂.take m)) :=
    matVecBits_xor_right hB hu1 hu2
  have htail_xor : gfTailBits q s k av (xorBits (i₁.take m) (i₂.take m)) =
      xorBits (gfTailBits q s k av (i₁.take m)) (gfTailBits q s k av (i₂.take m)) := by
    rw [show s = 3 ^ a from hS]
    exact gfTailBits_xorBits hq k (by rw [← hmeq]; exact hav)
      (by rw [← hmeq]; exact hu1) (by rw [← hmeq]; exact hu2)
  unfold linMapBits
  dsimp only
  change (xorBits i₁ i₂).take m ++ (xorBits i₁ i₂).drop m ++
    gfMulBits q s av ((xorBits i₁ i₂).take m) ++
    matVecBits (r - m) m B ((xorBits i₁ i₂).take m) ++
    gfTailBits q s k av ((xorBits i₁ i₂).take m) =
    xorBits (i₁.take m ++ i₁.drop m ++ gfMulBits q s av (i₁.take m) ++
      matVecBits (r - m) m B (i₁.take m) ++ gfTailBits q s k av (i₁.take m))
      (i₂.take m ++ i₂.drop m ++ gfMulBits q s av (i₂.take m) ++
      matVecBits (r - m) m B (i₂.take m) ++ gfTailBits q s k av (i₂.take m))
  rw [xorBits_take, xorBits_drop, hmul_xor, hmv_xor, htail_xor]
  rw [xorBits_append (by simp only [List.length_append, hu1, hu2, hw1, hw2, hp1, hp2, hqv1, hqv2]),
    xorBits_append (by simp only [List.length_append, hu1, hu2, hw1, hw2, hp1, hp2]),
    xorBits_append (by simp only [List.length_append, hu1, hu2, hw1, hw2]),
    xorBits_append (by rw [hu1, hu2])]

lemma linMapBits_parts {k : ℕ} (hr : 22 ≤ rParam k) {av B i : Bits}
    (hav : av.length = fieldM (rParam k)) (hi : i.length = rParam k) :
    let L := linMapBits k av B i
    let r := rParam k
    let m := fieldM r
    L.take r = i ∧
    L.take m = i.take m ∧
    (L.drop r).take m = gfMulBits (fieldQ r) (fieldS r) av (i.take m) ∧
    L.drop (2 * r) = gfTailBits (fieldQ r) (fieldS r) k av (i.take m) := by
  let r := rParam k
  let q := fieldQ r
  let s := fieldS r
  let m := fieldM r
  obtain ⟨hmr, _, _⟩ := fieldM_bounds hr
  have hmr' : m ≤ r := hmr
  have hq : q ∈ qList := fieldQ_mem r
  have hq1 : 1 ≤ q := qList_ge_one hq
  have hpL : (gfMulBits q s av (i.take m)).length = m := gfMulBits_length hq1 hav
  have hqvL : (matVecBits (r - m) m B (i.take m)).length = r - m := matVecBits_length _ _ _ _
  have hL : linMapBits k av B i =
      i ++ (gfMulBits q s av (i.take m) ++ (matVecBits (r - m) m B (i.take m) ++
      gfTailBits q s k av (i.take m))) := by
    unfold linMapBits
    dsimp only
    rw [List.take_append_drop]
    simp only [List.append_assoc]
    rfl
  have hmidL : (gfMulBits q s av (i.take m) ++ matVecBits (r - m) m B (i.take m)).length = r := by
    rw [List.length_append, hpL, hqvL]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL, List.take_left' hi]
  · rw [hL, List.take_append_of_le_length (by omega)]
  · rw [hL, List.drop_left' hi, List.take_left' hpL]
  · rw [hL, ← List.append_assoc (gfMulBits q s av (i.take m)), ← List.append_assoc i,
      List.drop_left' (by rw [List.length_append, hi, hmidL]; omega)]

def samplerDecBits (k : ℕ) (x y : Bits) : Bits :=
  let r := rParam k
  let q := fieldQ r
  let s := fieldS r
  let m := fieldM r
  let diff := xorBits x y
  let du := diff.take m
  let dp := (diff.drop r).take m
  let dt := diff.drop (2 * r)
  if decide (du = List.replicate m false) then dt
  else
    let av := gfMulBits q s dp (gfInvBits q s du)
    xorBits dt (gfTailBits q s k av du)

lemma samplerDecBits_correct {k : ℕ} (hr : 22 ≤ rParam k) {v av B i j msg : Bits}
    (hv : v.length = k + 2 * rParam k) (hav : av.length = fieldM (rParam k))
    (hB : B.length = (rParam k - fieldM (rParam k)) * fieldM (rParam k))
    (hi : i.length = rParam k) (hj : j.length = rParam k) (hmsg : msg.length = k) :
    let x := xorBits v (linMapBits k av B i)
    let y := xorBits (xorBits v (linMapBits k av B j)) (List.replicate (2 * rParam k) false ++ msg)
    samplerDecBits k x y = msg := by
  let r := rParam k
  let q := fieldQ r
  let a := fieldA r
  let s := fieldS r
  let m := fieldM r
  obtain ⟨hS, _, _⟩ := pickAPow3_spec hr
  obtain ⟨hmr, _, _⟩ := fieldM_bounds hr
  have hmr' : m ≤ r := hmr
  have hq : q ∈ qList := fieldQ_mem r
  have hq1 : 1 ≤ q := qList_ge_one hq
  have hmeq : m = q * (2 * 3 ^ a) := by dsimp only [m, fieldM]; rw [hS]
  have hLi : (linMapBits k av B i).length = k + 2 * r := linMapBits_length hr hav hi
  have hLj : (linMapBits k av B j).length = k + 2 * r := linMapBits_length hr hav hj
  have hvL : v.length = k + 2 * r := hv
  have hdiff : xorBits (xorBits v (linMapBits k av B i))
      (xorBits (xorBits v (linMapBits k av B j)) (List.replicate (2 * r) false ++ msg)) =
      xorBits (linMapBits k av B (xorBits i j)) (List.replicate (2 * r) false ++ msg) := by
    have hxy : xorBits (xorBits v (linMapBits k av B i)) (xorBits v (linMapBits k av B j)) =
        linMapBits k av B (xorBits i j) := by
      rw [xorBits_comm v (linMapBits k av B j), ← xorBits_assoc (xorBits v (linMapBits k av B i)),
        xorBits_assoc v (linMapBits k av B i), xorBits_comm (linMapBits k av B i) (linMapBits k av B j),
        xorBits_comm (xorBits v _) v, ← xorBits_assoc v v, xorBits_self]
      have hLlen : (linMapBits k av B (xorBits i j)).length = v.length := by
        rw [linMapBits_length hr hav (xorBits_length_eq hi hj), hvL]
      rw [xorBits_comm (linMapBits k av B j) (linMapBits k av B i), ← linMapBits_xor hr hav hB hi hj,
        ← hLlen, xorBits_zero_left]
    rw [← xorBits_assoc, hxy]
  have hijL : (xorBits i j).length = r := xorBits_length_eq hi hj
  have hparts := linMapBits_parts (B := B) hr hav hijL
  let du := (xorBits i j).take m
  have hduL : du.length = m := by simp [du, hijL]; omega
  have hdiff_take_m : (xorBits (linMapBits k av B (xorBits i j))
      (List.replicate (2 * r) false ++ msg)).take m = du := by
    rw [xorBits_take, List.take_append_of_le_length (by simp; omega), List.take_replicate,
      min_eq_left (by omega : m ≤ 2 * r), hparts.2.1]
    rw [← hduL]; exact xorBits_zero_right
  have hdiff_dp : ((xorBits (linMapBits k av B (xorBits i j))
      (List.replicate (2 * r) false ++ msg)).drop r).take m = gfMulBits q s av du := by
    rw [xorBits_drop, xorBits_take, hparts.2.2.1]
    have hrep : ((List.replicate (2 * r) false ++ msg).drop r).take m = List.replicate m false := by
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
        List.take_append_of_le_length (by simp; omega), List.take_replicate,
        min_eq_left (by omega : m ≤ 2 * r - r)]
    rw [hrep]
    have hpL : (gfMulBits q s av du).length = m := gfMulBits_length hq1 hav
    rw [← hpL]; exact xorBits_zero_right
  have hdiff_dt : (xorBits (linMapBits k av B (xorBits i j))
      (List.replicate (2 * r) false ++ msg)).drop (2 * r) =
      xorBits (gfTailBits q s k av du) msg := by
    rw [xorBits_drop, hparts.2.2.2, List.drop_left' (by simp)]
  unfold samplerDecBits
  dsimp only
  change (if decide ((xorBits (xorBits v (linMapBits k av B i))
      (xorBits (xorBits v (linMapBits k av B j)) (List.replicate (2 * r) false ++ msg))).take m =
      List.replicate m false) then _ else _) = msg
  rw [hdiff, hdiff_take_m, hdiff_dp, hdiff_dt]
  by_cases hdu0 : du = List.replicate m false
  · rw [if_pos (decide_eq_true hdu0), hdu0]
    have ht0 : gfTailBits q s k av (List.replicate m false) = List.replicate k false := by
      rw [show s = 3 ^ a from hS, hmeq]
      exact gfTailBits_zero hq k (by rw [← hmeq]; exact hav)
    rw [ht0, ← hmsg, xorBits_zero_left]
  · rw [if_neg (by simp [hdu0])]
    have hne : bitsToGFm q a du ≠ 0 := by
      intro h0
      apply hdu0
      apply bitsToGFm_injective hq (by rw [← hmeq]; exact hduL) (by rw [← hmeq]; exact List.length_replicate)
      rw [h0, hmeq, bitsToGFm_zero]
    have hrec_av : gfMulBits q s (gfMulBits q s av du) (gfInvBits q s du) = av := by
      have hinv := gfInvBits_spec hq (by rw [← hmeq]; exact hduL)
      have hpL' : (gfMulBits q (3 ^ a) av du).length = q * (2 * 3 ^ a) :=
        gfMulBits_length hq1 (by rw [← hmeq]; exact hav)
      rw [show s = 3 ^ a from hS]
      apply bitsToGFm_injective hq (gfMulBits_length hq1 hpL') (by rw [← hmeq]; exact hav)
      rw [bitsToGFm_gfMulBits hq hpL' hinv.1,
        bitsToGFm_gfMulBits hq (by rw [← hmeq]; exact hav) (by rw [← hmeq]; exact hduL),
        mul_assoc, bitsToGFm_mul_gfInvBits hq (by rw [← hmeq]; exact hduL) hne, mul_one]
    rw [hrec_av]
    have htL : (gfTailBits q s k av du).length = k := by
      rw [show s = 3 ^ a from hS]
      exact gfTailBits_length hq k (by rw [← hmeq]; exact hav) (by rw [← hmeq]; exact hduL)
    rw [xorBits_comm (gfTailBits q s k av du) msg, xorBits_assoc, xorBits_self, htL, ← hmsg,
      xorBits_zero_right]

def msgShift (k : ℕ) (msg : Block k) : Block (k + 2 * rParam k) :=
  bitsToBlock (k + 2 * rParam k) (List.replicate (2 * rParam k) false ++ List.ofFn msg)

def samplerX (k : ℕ) (_msg : Block k) (z : Block (zWidth k)) (i : Block (rParam k)) :
    Block (k + 2 * rParam k) :=
  let r := rParam k
  let m := fieldM r
  let zb := List.ofFn z
  let v := zb.take (k + 2 * r)
  let av := (zb.drop (k + 2 * r)).take m
  let B := zb.drop ((k + 2 * r) + m)
  bitsToBlock (k + 2 * r) (xorBits v (linMapBits k av B (List.ofFn i)))

def samplerY (k : ℕ) (msg : Block k) (z : Block (zWidth k)) (j : Block (rParam k)) :
    Block (k + 2 * rParam k) :=
  xorBlock (samplerX k msg z j) (msgShift k msg)

def samplerD (k : ℕ) (x y : Block (k + 2 * rParam k)) : Option (Block k) :=
  some (bitsToBlock k (samplerDecBits k (List.ofFn x) (List.ofFn y)))

lemma samplerD_correct {k : ℕ} (hr : 22 ≤ rParam k) (msg : Block k)
    (z : Block (zWidth k)) (i j : Block (rParam k)) :
    samplerD k (samplerX k msg z i) (samplerY k msg z j) = some msg := by
  let r := rParam k
  let m := fieldM r
  let zb := List.ofFn z
  let v := zb.take (k + 2 * r)
  let av := (zb.drop (k + 2 * r)).take m
  let B := zb.drop ((k + 2 * r) + m)
  have hzbL : zb.length = (k + 2 * r) + m + (r - m) * m := by
    dsimp only [zb, r, m]; rw [List.length_ofFn]; rfl
  have hvL : v.length = k + 2 * r := by simp only [v, List.length_take, hzbL]; omega
  have havL : av.length = m := by simp only [av, List.length_take, List.length_drop, hzbL]; omega
  have hBL : B.length = (r - m) * m := by simp only [B, List.length_drop, hzbL]; omega
  have hLi : (linMapBits k av B (List.ofFn i)).length = k + 2 * r :=
    linMapBits_length hr havL List.length_ofFn
  have hLj : (linMapBits k av B (List.ofFn j)).length = k + 2 * r :=
    linMapBits_length hr havL List.length_ofFn
  have hxL : (xorBits v (linMapBits k av B (List.ofFn i))).length = k + 2 * r :=
    xorBits_length_eq hvL hLi
  have hyL0 : (xorBits v (linMapBits k av B (List.ofFn j))).length = k + 2 * r :=
    xorBits_length_eq hvL hLj
  have hshL : (List.replicate (2 * r) false ++ List.ofFn msg).length = k + 2 * r := by
    simp; omega
  unfold samplerD
  congr 1
  have hofX : ∀ idx : Block r, List.ofFn (samplerX k msg z idx) =
      xorBits v (linMapBits k av B (List.ofFn idx)) := fun idx =>
    ofFn_bitsToBlock (xorBits_length_eq hvL (linMapBits_length hr havL List.length_ofFn))
  have hofY : List.ofFn (samplerY k msg z j) =
      xorBits (xorBits v (linMapBits k av B (List.ofFn j)))
        (List.replicate (2 * r) false ++ List.ofFn msg) := by
    unfold samplerY msgShift
    rw [ofFn_xorBlock, hofX j, ofFn_bitsToBlock hshL]
  rw [hofX i, hofY, samplerDecBits_correct hr hvL havL hBL List.length_ofFn List.length_ofFn List.length_ofFn,
    bitsToBlock_ofFn]

lemma samplerX_injective {k : ℕ} (hr : 22 ≤ rParam k) (msg : Block k) (z : Block (zWidth k)) :
    Function.Injective (samplerX k msg z) := by
  intro i₁ i₂ heq
  let r := rParam k
  let m := fieldM r
  let zb := List.ofFn z
  let v := zb.take (k + 2 * r)
  let av := (zb.drop (k + 2 * r)).take m
  let B := zb.drop ((k + 2 * r) + m)
  have hzbL : zb.length = (k + 2 * r) + m + (r - m) * m := by
    dsimp only [zb, r, m]; rw [List.length_ofFn]; rfl
  have hvL : v.length = k + 2 * r := by simp only [v, List.length_take, hzbL]; omega
  have havL : av.length = m := by simp only [av, List.length_take, List.length_drop, hzbL]; omega
  have hLi1 := linMapBits_length (B := B) hr havL (List.length_ofFn (f := i₁))
  have hLi2 := linMapBits_length (B := B) hr havL (List.length_ofFn (f := i₂))
  have hof := congrArg List.ofFn heq
  have hx1 : List.ofFn (samplerX k msg z i₁) = xorBits v (linMapBits k av B (List.ofFn i₁)) :=
    ofFn_bitsToBlock (xorBits_length_eq hvL hLi1)
  have hx2 : List.ofFn (samplerX k msg z i₂) = xorBits v (linMapBits k av B (List.ofFn i₂)) :=
    ofFn_bitsToBlock (xorBits_length_eq hvL hLi2)
  rw [hx1, hx2] at hof
  have htake := congrArg (fun l : Bits => l.take r) hof
  rw [xorBits_take, xorBits_take, (linMapBits_parts (B := B) hr havL List.length_ofFn).1,
    (linMapBits_parts (B := B) hr havL List.length_ofFn).1] at htake
  have hvtL : (v.take r).length = r := by simp only [List.length_take, hvL]; omega
  have hcancel := congrArg (fun l => xorBits (v.take r) l) htake
  rw [← xorBits_assoc, ← xorBits_assoc, xorBits_self, hvtL,
    show r = (List.ofFn i₁).length by simp [r], xorBits_zero_left,
    show (List.ofFn i₁).length = (List.ofFn i₂).length by simp, xorBits_zero_left] at hcancel
  exact List.ofFn_injective hcancel

lemma samplerY_injective {k : ℕ} (hr : 22 ≤ rParam k) (msg : Block k) (z : Block (zWidth k)) :
    Function.Injective (samplerY k msg z) := by
  intro j₁ j₂ heq
  exact samplerX_injective hr msg z ((xorBlock_bijective (msgShift k msg)).1 heq)

/-! ### 4D. Character Annihilation Bound, Asymptotic Threshold `N = 2^25`, and Variance Bound -/

lemma eq_dotZ2_of_additive {m : ℕ} (f : Block m → ZMod 2)
    (hf : ∀ u v, f (xorBlock u v) = f u + f v) :
    ∀ u : Block m, f u = dotZ2 (fun i => decide (f (basisBlock i) = 1)) u := by
  have hf0 : f (zeroBlock m) = 0 := by
    have h := hf (zeroBlock m) (zeroBlock m)
    rw [xorBlock_self] at h
    have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hZ2 (f (zeroBlock m)) with h0 | h1
    · exact h0
    · rw [h1] at h; exact absurd h (by decide)
  intro u
  have hgen : ∀ (s : Finset (Fin m)),
      f (fun j => decide (j ∈ s) && u j) =
        ∑ i ∈ s, if decide (f (basisBlock i) = 1) && u i then (1 : ZMod 2) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun j : Fin m => decide (j ∈ (∅ : Finset (Fin m))) && u j) = zeroBlock m := by
        funext j; simp [zeroBlock]
      rw [h0, hf0, Finset.sum_empty]
    | @insert i₀ s hi₀ ih =>
      rw [Finset.sum_insert hi₀]
      have hdecomp : (fun j : Fin m => decide (j ∈ insert i₀ s) && u j) =
          xorBlock (if u i₀ then basisBlock i₀ else zeroBlock m)
            (fun j : Fin m => decide (j ∈ s) && u j) := by
        funext j
        by_cases hj : j = i₀
        · subst hj
          have hnot : j ∉ s := hi₀
          cases hu : u j <;> simp [xorBlock, basisBlock, zeroBlock, hnot, hu]
        · have hmem : (j ∈ insert i₀ s) ↔ (j ∈ s) := by simp [hj]
          cases hu : u i₀ <;> simp [xorBlock, basisBlock, zeroBlock, hj, hmem]
      rw [hdecomp, hf, ih]
      congr 1
      have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      cases hu : u i₀
      · simp [hf0]
      · simp only [Bool.and_true, ↓reduceIte]
        rcases hZ2 (f (basisBlock i₀)) with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide
  have huniv : (fun j : Fin m => decide (j ∈ (Finset.univ : Finset (Fin m))) && u j) = u := by
    funext j; simp
  simpa [huniv, dotZ2] using hgen Finset.univ

def splitZEquiv (k : ℕ) :
    Block (zWidth k) ≃
      Block (k + 2 * rParam k) × Block (fieldM (rParam k)) × Block ((rParam k - fieldM (rParam k)) * fieldM (rParam k)) :=
  { toFun := fun z =>
      (fun i => z ⟨i.val, by have hi := i.isLt; unfold zWidth; omega⟩,
       fun i => z ⟨(k + 2 * rParam k) + i.val, by have hi := i.isLt; unfold zWidth; omega⟩,
       fun i => z ⟨(k + 2 * rParam k) + fieldM (rParam k) + i.val, by have hi := i.isLt; unfold zWidth; omega⟩)
    invFun := fun p i =>
      if h1 : i.val < k + 2 * rParam k then p.1 ⟨i.val, h1⟩
      else if h2 : i.val < (k + 2 * rParam k) + fieldM (rParam k) then
        p.2.1 ⟨i.val - (k + 2 * rParam k), by omega⟩
      else p.2.2 ⟨i.val - ((k + 2 * rParam k) + fieldM (rParam k)), by
        have hi := i.isLt; unfold zWidth at hi; omega⟩
    left_inv := fun z => by
      funext i
      by_cases h1 : i.val < k + 2 * rParam k
      · simp [h1]
      · by_cases h2 : i.val < (k + 2 * rParam k) + fieldM (rParam k)
        · simp only [h1, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · simp only [h1, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
    right_inv := fun ⟨v, av, B⟩ => by
      ext i
      · simp [i.isLt]
      · have hi := i.isLt
        have h1 : ¬ ((k + 2 * rParam k) + i.val < k + 2 * rParam k) := by omega
        have h2 : (k + 2 * rParam k) + i.val < (k + 2 * rParam k) + fieldM (rParam k) := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      · have hi := i.isLt
        have h1 : ¬ ((k + 2 * rParam k) + fieldM (rParam k) + i.val < k + 2 * rParam k) := by omega
        have h2 : ¬ ((k + 2 * rParam k) + fieldM (rParam k) + i.val < (k + 2 * rParam k) + fieldM (rParam k)) := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega }

def matRowsEquiv (rows cols : ℕ) : Block (rows * cols) ≃ (Fin rows → Block cols) where
  toFun B j c := B ⟨j.val * cols + c.val, by
    have h1 : (j.val + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols j.isLt
    rw [Nat.succ_mul] at h1; omega⟩
  invFun M idx :=
    have hcols : 0 < cols := by
      by_contra h0
      have hc : cols = 0 := by omega
      have hlt : idx.val < rows * 0 := by simpa [hc] using idx.isLt
      omega
    M ⟨idx.val / cols, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm rows cols))⟩
      ⟨idx.val % cols, Nat.mod_lt idx.val hcols⟩
  left_inv B := by
    funext idx
    have hcols : 0 < cols := by
      by_contra h0
      have hc : cols = 0 := by omega
      have hlt : idx.val < rows * 0 := by simpa [hc] using idx.isLt
      omega
    dsimp only
    congr 1; apply Fin.ext; dsimp only
    have hdm := Nat.div_add_mod idx.val cols
    rw [mul_comm cols] at hdm; omega
  right_inv M := by
    funext j c
    have hcols : 0 < cols := Nat.pos_of_ne_zero (by intro h0; have := c.isLt; omega)
    dsimp only
    have hd : (j.val * cols + c.val) / cols = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hcols, Nat.div_eq_of_lt c.isLt, zero_add]
    have hm : (j.val * cols + c.val) % cols = c.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
    congr 1 <;> apply Fin.ext <;> simp [hd, hm]

lemma splitZEquiv_ofFn (k : ℕ) (z : Block (zWidth k)) :
    let r := rParam k
    let m := fieldM r
    let p := splitZEquiv k z
    (List.ofFn z).take (k + 2 * r) = List.ofFn p.1 ∧
    ((List.ofFn z).drop (k + 2 * r)).take m = List.ofFn p.2.1 ∧
    (List.ofFn z).drop ((k + 2 * r) + m) = List.ofFn p.2.2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn]; dsimp only [zWidth]; omega
    · intro i hi1 hi2; simp [splitZEquiv]
  · apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]; dsimp only [zWidth]; omega
    · intro i hi1 hi2; simp [splitZEquiv]
  · apply List.ext_getElem
    · simp only [List.length_drop, List.length_ofFn]; dsimp only [zWidth]; omega
    · intro i hi1 hi2; simp [splitZEquiv]

lemma linMapBits_dotZ2_split {k : ℕ} (hr : 22 ≤ rParam k)
    (γ : Block (k + 2 * rParam k))
    (av : Block (fieldM (rParam k)))
    (B : Block ((rParam k - fieldM (rParam k)) * fieldM (rParam k)))
    (i : Block (rParam k)) :
    let r := rParam k
    let q := fieldQ r
    let s := fieldS r
    let m := fieldM r
    let r_sub := r - m
    have hmr : m ≤ r := (fieldM_bounds hr).1
    let γ_u : Block m := fun t => γ ⟨t.val, by omega⟩
    let γ_w : Block r_sub := fun t => γ ⟨m + t.val, by omega⟩
    let γ_p : Block m := fun t => γ ⟨r + t.val, by omega⟩
    let γ_q : Block r_sub := fun t => γ ⟨r + m + t.val, by omega⟩
    let γ_t : Block k := fun t => γ ⟨2 * r + t.val, by omega⟩
    let u : Block m := fun t => i ⟨t.val, by omega⟩
    let w : Block r_sub := fun t => i ⟨m + t.val, by omega⟩
    let p : Block m := bitsToBlock m (gfMulBits q s (List.ofFn av) (List.ofFn u))
    let tB : Block k := bitsToBlock k (gfTailBits q s k (List.ofFn av) (List.ofFn u))
    dotZ2 γ (bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i))) =
      dotZ2 γ_u u + dotZ2 γ_w w + dotZ2 γ_p p +
      (∑ j : Fin r_sub, if γ_q j then dotZ2 (matRowsEquiv r_sub m B j) u else 0) +
      dotZ2 γ_t tB := by
  let r := rParam k
  let q := fieldQ r
  let a := fieldA r
  let s := fieldS r
  let m := fieldM r
  let r_sub := r - m
  obtain ⟨hS, _, _⟩ := pickAPow3_spec hr
  have hmr : m ≤ r := (fieldM_bounds hr).1
  have hq : q ∈ qList := fieldQ_mem r
  have hq1 : 1 ≤ q := qList_ge_one hq
  have hmeq : m = q * (2 * 3 ^ a) := by dsimp only [m, fieldM]; rw [hS]
  have hmr' : m ≤ r := hmr
  have hr_sub : r_sub = r - m := rfl
  let γ_u : Block m := fun t => γ ⟨t.val, by omega⟩
  let γ_w : Block r_sub := fun t => γ ⟨m + t.val, by omega⟩
  let γ_p : Block m := fun t => γ ⟨r + t.val, by omega⟩
  let γ_q : Block r_sub := fun t => γ ⟨r + m + t.val, by omega⟩
  let γ_t : Block k := fun t => γ ⟨2 * r + t.val, by omega⟩
  let u : Block m := fun t => i ⟨t.val, by omega⟩
  let w : Block r_sub := fun t => i ⟨m + t.val, by omega⟩
  have hu_eq : (List.ofFn i).take m = List.ofFn u := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn]; omega
    · intro idx h1 h2; simp [u]
  have hw_eq : (List.ofFn i).drop m = List.ofFn w := by
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_ofFn, r_sub]; rfl
    · intro idx h1 h2; simp [w]
  let pL := gfMulBits q s (List.ofFn av) (List.ofFn u)
  let qvL := matVecBits r_sub m (List.ofFn B) (List.ofFn u)
  let tL := gfTailBits q s k (List.ofFn av) (List.ofFn u)
  have hpLen : pL.length = m := gfMulBits_length hq1 List.length_ofFn
  have hqvLen : qvL.length = r_sub := matVecBits_length _ _ _ _
  have hL_eq : linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i) =
      List.ofFn u ++ List.ofFn w ++ pL ++ qvL ++ tL := by
    unfold linMapBits; dsimp only; rw [hu_eq, hw_eq]
  have hsum_fin : ∀ (f : Fin (k + 2 * r) → ZMod 2),
      (∑ idx : Fin (k + 2 * r), f idx) =
        (∑ t : Fin m, f ⟨t.val, by omega⟩) +
        (∑ t : Fin r_sub, f ⟨m + t.val, by omega⟩) +
        (∑ t : Fin m, f ⟨r + t.val, by omega⟩) +
        (∑ t : Fin r_sub, f ⟨r + m + t.val, by omega⟩) +
        (∑ t : Fin k, f ⟨2 * r + t.val, by omega⟩) := by
    intro f
    let g : ℕ → ZMod 2 := fun n => if h : n < k + 2 * r then f ⟨n, h⟩ else 0
    have hfin : ∀ (N : ℕ) (off : ℕ) (hN : off + N ≤ k + 2 * r),
        (∑ t : Fin N, f ⟨off + t.val, by omega⟩) = ∑ n ∈ Finset.range N, g (off + n) := by
      intro N off hN
      have h1 : (∑ t : Fin N, f ⟨off + t.val, by omega⟩) = ∑ t : Fin N, g (off + t.val) :=
        Finset.sum_congr rfl fun t _ => by simp [g, show off + t.val < k + 2 * r by omega]
      rw [h1, Fin.sum_univ_eq_sum_range (fun n => g (off + n))]
    have htot : (∑ idx : Fin (k + 2 * r), f idx) = ∑ n ∈ Finset.range (k + 2 * r), g n := by
      simpa [zero_add] using hfin (k + 2 * r) 0 (by omega)
    have hfin0 : (∑ t : Fin m, f ⟨t.val, by omega⟩) = ∑ n ∈ Finset.range m, g n := by
      simpa [zero_add] using hfin m 0 (by omega)
    rw [htot, hfin0, hfin r_sub m (by omega), hfin m r (by omega),
      hfin r_sub (r + m) (by omega), hfin k (2 * r) (by omega)]
    rw [show k + 2 * r = 2 * r + k by omega, Finset.sum_range_add,
      show 2 * r = (r + m) + r_sub by omega, Finset.sum_range_add,
      Finset.sum_range_add,
      show r = m + r_sub by omega, Finset.sum_range_add]
  dsimp only
  unfold dotZ2
  rw [hsum_fin]
  have hLlen1 : (List.ofFn u).length = m := List.length_ofFn
  have hLlen2 : (List.ofFn w).length = r_sub := List.length_ofFn
  have hget_u : ∀ t : Fin m,
      bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i)) ⟨t.val, by omega⟩ = u t := by
    intro t
    simp only [bitsToBlock, hL_eq]
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_left (by rw [hLlen1]; exact t.isLt),
      List.getElem?_eq_getElem (by rw [hLlen1]; exact t.isLt)]
    simp
  have hget_w : ∀ t : Fin r_sub,
      bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i)) ⟨m + t.val, by omega⟩ = w t := by
    intro t
    simp only [bitsToBlock, hL_eq]
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by rw [hLlen1]; omega), hLlen1, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hLlen2]; exact t.isLt),
      List.getElem?_eq_getElem (by rw [hLlen2]; exact t.isLt)]
    simp
  have hget_p : ∀ t : Fin m,
      bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i)) ⟨r + t.val, by omega⟩ =
        bitsToBlock m pL t := by
    intro t
    simp only [bitsToBlock, hL_eq]
    have h1 : (List.ofFn u ++ List.ofFn w).length = r := by rw [List.length_append, hLlen1, hLlen2]; omega
    rw [List.append_assoc (List.ofFn u ++ List.ofFn w), List.append_assoc (List.ofFn u ++ List.ofFn w),
      List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.append_assoc pL qvL tL, List.getElem?_append_left (by rw [hpLen]; exact t.isLt)]
  have hget_qv : ∀ t : Fin r_sub,
      bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i)) ⟨r + m + t.val, by omega⟩ =
        dotBits (List.ofFn (matRowsEquiv r_sub m B t)) (List.ofFn u) := by
    intro t
    simp only [bitsToBlock, hL_eq]
    have h1 : (List.ofFn u ++ List.ofFn w ++ pL).length = r + m := by
      simp [hLlen1, hLlen2, hpLen]; omega
    rw [List.append_assoc (List.ofFn u ++ List.ofFn w ++ pL),
      List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hqvLen]; exact t.isLt),
      List.getElem?_eq_getElem (by rw [hqvLen]; exact t.isLt)]
    simp only [qvL, matVecBits, List.getElem_map, List.getElem_range, Option.getD_some]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      have hmul : (t.val + 1) * m ≤ r_sub * m := Nat.mul_le_mul_right m t.isLt
      rw [Nat.succ_mul] at hmul
      have hmul' : t.val * m + m ≤ (r - m) * m := hmul
      dsimp only [r, m] at hmul' ⊢
      omega
    · intro c hc1 hc2; simp [matRowsEquiv]
  have hget_t : ∀ t : Fin k,
      bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i)) ⟨2 * r + t.val, by omega⟩ =
        bitsToBlock k tL t := by
    intro t
    simp only [bitsToBlock, hL_eq]
    have h1 : (List.ofFn u ++ List.ofFn w ++ pL ++ qvL).length = 2 * r := by
      simp [hLlen1, hLlen2, hpLen, hqvLen]; omega
    rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left]
  have hpiece4 : (∑ t : Fin r_sub,
      if γ ⟨r + m + t.val, by omega⟩ &&
        bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i)) ⟨r + m + t.val, by omega⟩
      then (1 : ZMod 2) else 0) =
      ∑ j : Fin r_sub, if γ_q j then dotZ2 (matRowsEquiv r_sub m B j) u else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hget_qv j]
    change (if γ_q j && dotBits (List.ofFn (matRowsEquiv r_sub m B j)) (List.ofFn u) then (1 : ZMod 2) else 0) =
      if γ_q j then dotZ2 (matRowsEquiv r_sub m B j) u else 0
    cases hgj : γ_q j
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      exact dotBits_ofFn (matRowsEquiv r_sub m B j) u
  have hpiece1 : (∑ t : Fin m, if γ ⟨t.val, by omega⟩ &&
      bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i)) ⟨t.val, by omega⟩
      then (1 : ZMod 2) else 0) = ∑ t : Fin m, if γ_u t && u t then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun t _ => by rw [hget_u t]
  have hpiece2 : (∑ t : Fin r_sub, if γ ⟨m + t.val, by omega⟩ &&
      bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i)) ⟨m + t.val, by omega⟩
      then (1 : ZMod 2) else 0) = ∑ t : Fin r_sub, if γ_w t && w t then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun t _ => by rw [hget_w t]
  have hpiece3 : (∑ t : Fin m, if γ ⟨r + t.val, by omega⟩ &&
      bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i)) ⟨r + t.val, by omega⟩
      then (1 : ZMod 2) else 0) = ∑ t : Fin m, if γ_p t && bitsToBlock m pL t then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun t _ => by rw [hget_p t]
  have hpiece5 : (∑ t : Fin k, if γ ⟨2 * r + t.val, by omega⟩ &&
      bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i)) ⟨2 * r + t.val, by omega⟩
      then (1 : ZMod 2) else 0) = ∑ t : Fin k, if γ_t t && bitsToBlock k tL t then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun t _ => by rw [hget_t t]
  rw [hpiece1, hpiece2, hpiece3, hpiece4, hpiece5]; rfl

lemma dotZ2_gfTailBits_eq {q a k : ℕ} (hq : q ∈ qList) (γ_t : Block k)
    (av u : Block (q * (2 * 3 ^ a))) :
    let m := q * (2 * 3 ^ a)
    let d := k / m + 1
    let γ_tBlock : Fin d → Block m := fun j t =>
      if h : j.val * m + t.val < k then γ_t ⟨j.val * m + t.val, h⟩ else false
    dotZ2 γ_t (bitsToBlock k (gfTailBits q (3 ^ a) k (List.ofFn av) (List.ofFn u))) =
      coord0 q a hq ((∑ j : Fin d, dualPhi q a hq (γ_tBlock j) * blockToGFm q a av ^ (j.val + 2)) *
        blockToGFm q a u) := by
  let m := q * (2 * 3 ^ a)
  let d := k / m + 1
  have hmPos : 0 < m := m_pos_of_mem_qList hq a
  let γ_tBlock : Fin d → Block m := fun j t =>
    if h : j.val * m + t.val < k then γ_t ⟨j.val * m + t.val, h⟩ else false
  let cur0 := gfMulBits q (3 ^ a) (List.ofFn av) (gfMulBits q (3 ^ a) (List.ofFn av) (List.ofFn u))
  let res := (List.range d).foldl
    (fun st _ => (st.1 ++ [st.2], gfMulBits q (3 ^ a) (List.ofFn av) st.2)) ([], cur0)
  have hsp := gfTailBits_blocks_spec hq (av := List.ofFn av) (u := List.ofFn u)
    List.length_ofFn List.length_ofFn d
  have hresLen : res.1.length = d := hsp.1
  have htail_get : ∀ (j : Fin d) (t : Fin m) (h : j.val * m + t.val < k),
      bitsToBlock k (gfTailBits q (3 ^ a) k (List.ofFn av) (List.ofFn u)) ⟨j.val * m + t.val, h⟩ =
        bitsToBlock m (res.1[j.val]'(by omega)) t := by
    intro j t h
    have hfl_split : res.1 = res.1.take j.val ++ (res.1[j.val]'(by omega)) :: res.1.drop (j.val + 1) := by
      have ha' := (List.take_append_drop j.val res.1).symm
      rw [List.drop_eq_getElem_cons (by omega)] at ha'; exact ha'
    have hpreL : (res.1.take j.val).flatten.length = j.val * m := by
      rw [List.length_flatten]
      have hmap : (res.1.take j.val).map List.length = List.replicate j.val m := by
        apply List.ext_getElem
        · simp [hresLen]
        · intro i' hi1 hi2
          simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
          exact hsp.2.2.1 _ (List.getElem_mem _)
      rw [hmap, List.sum_replicate, smul_eq_mul]
    have hcjL : (res.1[j.val]'(by omega)).length = m := hsp.2.2.1 _ (List.getElem_mem _)
    have htk : (res.1.flatten.take k)[j.val * m + t.val]? = res.1.flatten[j.val * m + t.val]? :=
      List.getElem?_take_of_lt h
    change (res.1.flatten.take k)[j.val * m + t.val]?.getD false =
      (res.1[j.val]'(by omega))[t.val]?.getD false
    conv_lhs =>
      rw [htk, hfl_split, List.flatten_append, List.flatten_cons,
        List.getElem?_append_right (by rw [hpreL]; omega), hpreL, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega)]
  have hdot_tail : dotZ2 γ_t (bitsToBlock k (gfTailBits q (3 ^ a) k (List.ofFn av) (List.ofFn u))) =
      ∑ j : Fin d, dotZ2 (γ_tBlock j) (bitsToBlock m (res.1[j.val]'(by omega))) := by
    unfold dotZ2
    let f : ℕ → ZMod 2 := fun n =>
      if h : n < k then
        if γ_t ⟨n, h⟩ && bitsToBlock k (gfTailBits q (3 ^ a) k (List.ofFn av) (List.ofFn u)) ⟨n, h⟩ then 1 else 0
      else 0
    have hL : (∑ idx : Fin k, if γ_t idx && bitsToBlock k (gfTailBits q (3 ^ a) k (List.ofFn av) (List.ofFn u)) idx
        then (1 : ZMod 2) else 0) = ∑ n ∈ Finset.range (d * m), f n := by
      have h1 : (∑ idx : Fin k, if γ_t idx && bitsToBlock k (gfTailBits q (3 ^ a) k (List.ofFn av) (List.ofFn u)) idx
          then (1 : ZMod 2) else 0) = ∑ idx : Fin k, f idx.val :=
        Finset.sum_congr rfl fun idx _ => by simp [f, idx.isLt]
      rw [h1, Fin.sum_univ_eq_sum_range f]
      have hkd : k ≤ d * m := by
        dsimp only [d]; have := Nat.lt_div_mul_add (a := k) hmPos
        rw [Nat.add_mul, one_mul]; omega
      exact Finset.sum_subset (Finset.range_mono hkd) fun n _ hn => by
        rw [Finset.mem_range] at hn; simp [f, hn]
    have hR : (∑ j : Fin d, ∑ t : Fin m,
        if γ_tBlock j t && bitsToBlock m (res.1[j.val]'(by omega)) t then (1 : ZMod 2) else 0) =
        ∑ n ∈ Finset.range (d * m), f n := by
      have hblock : ∀ j : Fin d, (∑ t : Fin m,
          if γ_tBlock j t && bitsToBlock m (res.1[j.val]'(by omega)) t then (1 : ZMod 2) else 0) =
          ∑ t ∈ Finset.range m, f (j.val * m + t) := by
        intro j
        have h1 : (∑ t : Fin m, if γ_tBlock j t && bitsToBlock m (res.1[j.val]'(by omega)) t then (1 : ZMod 2) else 0) =
            ∑ t : Fin m, f (j.val * m + t.val) := by
          apply Finset.sum_congr rfl
          intro t _
          simp only [γ_tBlock, f]
          by_cases hk : j.val * m + t.val < k
          · simp only [hk, ↓reduceDIte]
            rw [htail_get j t hk]
          · simp [hk]
        rw [h1, Fin.sum_univ_eq_sum_range (fun t => f (j.val * m + t))]
      simp_rw [hblock]
      rw [Fin.sum_univ_eq_sum_range (fun j => ∑ t ∈ Finset.range m, f (j * m + t))]
      have hmul_sum : ∀ n : ℕ, (∑ j ∈ Finset.range n, ∑ t ∈ Finset.range m, f (j * m + t)) =
          ∑ idx ∈ Finset.range (n * m), f idx := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn => rw [Finset.sum_range_succ, ihn, Nat.succ_mul, Finset.sum_range_add]
      exact hmul_sum d
    rw [hL, ← hR]
  have hmap_sum : ∀ (f : Fin d → GFm q a),
      coord0 q a hq (∑ j : Fin d, f j) = ∑ j : Fin d, coord0 q a hq (f j) := by
    intro f
    have hgen : ∀ (s : Finset (Fin d)), coord0 q a hq (∑ j ∈ s, f j) = ∑ j ∈ s, coord0 q a hq (f j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [coord0_zero hq]
      | @insert j₀ s hj₀ ih => rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, coord0_add hq, ih]
    exact hgen Finset.univ
  dsimp only
  rw [hdot_tail, Finset.sum_mul, hmap_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [dotZ2_eq_coord0_dualPhi hq, mul_assoc]
  congr 2
  unfold blockToGFm
  have hcjL : (res.1[j.val]'(by omega)).length = m := hsp.2.2.1 _ (List.getElem_mem _)
  rw [ofFn_bitsToBlock hcjL, hsp.2.2.2.2 j.val (by omega)]

lemma annihilation_case2 {k : ℕ} (hr : 22 ≤ rParam k)
    (γ : Block (k + 2 * rParam k))
    (hγw : (fun t : Fin (rParam k - fieldM (rParam k)) => γ ⟨fieldM (rParam k) + t.val, by
        have := (fieldM_bounds hr).1; omega⟩) = zeroBlock (rParam k - fieldM (rParam k)))
    (hγq : (fun t : Fin (rParam k - fieldM (rParam k)) => γ ⟨rParam k + fieldM (rParam k) + t.val, by
        have := (fieldM_bounds hr).1; omega⟩) ≠ zeroBlock (rParam k - fieldM (rParam k))) :
    let r := rParam k
    let m := fieldM r
    (𝔼 ab : Block m × Block ((r - m) * m),
      if ∀ i : Block r,
          dotZ2 γ (bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn ab.1) (List.ofFn ab.2) (List.ofFn i))) = 0
        then (1 : ℝ) else 0) ≤
      ((k / m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  let r := rParam k
  let q := fieldQ r
  let a := fieldA r
  let s := fieldS r
  let m := fieldM r
  let r_sub := r - m
  obtain ⟨hS, _, _⟩ := pickAPow3_spec hr
  have hmr : m ≤ r := (fieldM_bounds hr).1
  have hq : q ∈ qList := fieldQ_mem r
  have hq1 : 1 ≤ q := qList_ge_one hq
  have hmeq : m = q * (2 * 3 ^ a) := by dsimp only [m, fieldM]; rw [hS]
  let γ_u : Block m := fun t => γ ⟨t.val, by omega⟩
  let γ_p : Block m := fun t => γ ⟨r + t.val, by omega⟩
  let γ_q : Block r_sub := fun t => γ ⟨r + m + t.val, by omega⟩
  let γ_t : Block k := fun t => γ ⟨2 * r + t.val, by omega⟩
  have hex_j : ∃ j₀ : Fin r_sub, γ_q j₀ = true := by
    by_contra hall; push Not at hall
    apply hγq; funext j; cases h : γ_q j
    · exact h
    · exact absurd h (hall j)
  obtain ⟨j₀, hj₀⟩ := hex_j
  let splitRow : (Fin r_sub → Block m) ≃ Block m × ({j : Fin r_sub // j ≠ j₀} → Block m) :=
    { toFun := fun M => (M j₀, fun j => M j.val)
      invFun := fun p j => if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
      left_inv := fun M => by funext j; by_cases h : j = j₀ <;> simp [h]
      right_inv := fun ⟨b, M'⟩ => by
        ext
        · simp
        · next j c => simp [j.property] }
  dsimp only
  rw [expect_prod_type]
  apply Finset.expect_le Finset.univ_nonempty
  intro av _
  let eB := (matRowsEquiv r_sub m).trans splitRow
  rw [Fintype.expect_equiv eB _ (fun p => if ∀ i : Block r, dotZ2 γ (bitsToBlock (k + 2 * r)
      (linMapBits k (List.ofFn av) (List.ofFn (eB.symm p)) (List.ofFn i))) = 0 then (1 : ℝ) else 0)
      (fun B => by rw [Equiv.symm_apply_apply]), expect_prod_type, Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro M_rest _
  let restFun : Block m → ZMod 2 := fun u =>
    dotZ2 γ_u u +
    dotZ2 γ_p (bitsToBlock m (gfMulBits q s (List.ofFn av) (List.ofFn u))) +
    (∑ j : Fin r_sub, if h : j ≠ j₀ then (if γ_q j then dotZ2 (M_rest ⟨j, h⟩) u else 0) else 0) +
    dotZ2 γ_t (bitsToBlock k (gfTailBits q s k (List.ofFn av) (List.ofFn u)))
  have hrest_add : ∀ u₁ u₂ : Block m, restFun (xorBlock u₁ u₂) = restFun u₁ + restFun u₂ := by
    intro u₁ u₂
    have hmul_xor : bitsToBlock m (gfMulBits q s (List.ofFn av) (List.ofFn (xorBlock u₁ u₂))) =
        xorBlock (bitsToBlock m (gfMulBits q s (List.ofFn av) (List.ofFn u₁)))
          (bitsToBlock m (gfMulBits q s (List.ofFn av) (List.ofFn u₂))) := by
      have hpL1 : (gfMulBits q s (List.ofFn av) (List.ofFn u₁)).length = m :=
        gfMulBits_length hq1 List.length_ofFn
      have hpL2 : (gfMulBits q s (List.ofFn av) (List.ofFn u₂)).length = m :=
        gfMulBits_length hq1 List.length_ofFn
      rw [ofFn_xorBlock, ← bitsToBlock_xorBits hpL1 hpL2]
      congr 1; rw [show s = 3 ^ a from hS]
      apply bitsToGFm_injective hq (gfMulBits_length hq1 (by rw [← hmeq]; exact List.length_ofFn))
        (xorBits_length_eq (gfMulBits_length hq1 (by rw [← hmeq]; exact List.length_ofFn))
          (gfMulBits_length hq1 (by rw [← hmeq]; exact List.length_ofFn)))
      rw [bitsToGFm_gfMulBits hq (by rw [← hmeq]; exact List.length_ofFn)
          (xorBits_length_eq (by rw [← hmeq]; exact List.length_ofFn) (by rw [← hmeq]; exact List.length_ofFn)),
        bitsToGFm_xorBits hq (by rw [← hmeq]; exact List.length_ofFn) (by rw [← hmeq]; exact List.length_ofFn),
        mul_add, bitsToGFm_xorBits hq (gfMulBits_length hq1 (by rw [← hmeq]; exact List.length_ofFn))
          (gfMulBits_length hq1 (by rw [← hmeq]; exact List.length_ofFn)),
        bitsToGFm_gfMulBits hq (by rw [← hmeq]; exact List.length_ofFn) (by rw [← hmeq]; exact List.length_ofFn),
        bitsToGFm_gfMulBits hq (by rw [← hmeq]; exact List.length_ofFn) (by rw [← hmeq]; exact List.length_ofFn)]
    have htail_xor : bitsToBlock k (gfTailBits q s k (List.ofFn av) (List.ofFn (xorBlock u₁ u₂))) =
        xorBlock (bitsToBlock k (gfTailBits q s k (List.ofFn av) (List.ofFn u₁)))
          (bitsToBlock k (gfTailBits q s k (List.ofFn av) (List.ofFn u₂))) := by
      have htL : ∀ u : Block m, (gfTailBits q s k (List.ofFn av) (List.ofFn u)).length = k := fun u => by
        rw [show s = 3 ^ a from hS]
        exact gfTailBits_length hq k (by rw [← hmeq]; exact List.length_ofFn)
          (by rw [← hmeq]; exact List.length_ofFn)
      rw [ofFn_xorBlock, ← bitsToBlock_xorBits (htL u₁) (htL u₂)]
      congr 1; rw [show s = 3 ^ a from hS]
      exact gfTailBits_xorBits hq k (by rw [← hmeq]; exact List.length_ofFn)
        (by rw [← hmeq]; exact List.length_ofFn) (by rw [← hmeq]; exact List.length_ofFn)
    dsimp only [restFun]
    rw [dotZ2_xor_right, hmul_xor, dotZ2_xor_right, htail_xor, dotZ2_xor_right]
    have hsum_xor : (∑ j : Fin r_sub, if h : j ≠ j₀ then (if γ_q j then dotZ2 (M_rest ⟨j, h⟩) (xorBlock u₁ u₂) else 0) else 0) =
        (∑ j : Fin r_sub, if h : j ≠ j₀ then (if γ_q j then dotZ2 (M_rest ⟨j, h⟩) u₁ else 0) else 0) +
        (∑ j : Fin r_sub, if h : j ≠ j₀ then (if γ_q j then dotZ2 (M_rest ⟨j, h⟩) u₂ else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases hj : j ≠ j₀
      · rw [dif_pos hj, dif_pos hj, dif_pos hj]
        by_cases hgj : γ_q j = true
        · rw [if_pos hgj, if_pos hgj, if_pos hgj, dotZ2_xor_right]
        · rw [if_neg hgj, if_neg hgj, if_neg hgj, add_zero]
      · rw [dif_neg hj, dif_neg hj, dif_neg hj, add_zero]
    rw [hsum_xor]; ring
  let target : Block m := fun idx => decide (restFun (basisBlock idx) = 1)
  have hrest_eq : ∀ u : Block m, restFun u = dotZ2 target u :=
    eq_dotZ2_of_additive restFun hrest_add
  have hle : (𝔼 b₀ : Block m,
      if ∀ i : Block r, dotZ2 γ (bitsToBlock (k + 2 * r)
          (linMapBits k (List.ofFn av) (List.ofFn (eB.symm (b₀, M_rest))) (List.ofFn i))) = 0
        then (1 : ℝ) else 0) ≤
      𝔼 b₀ : Block m, if b₀ = target then (1 : ℝ) else 0 := by
    apply Finset.expect_le_expect
    intro b₀ _
    by_cases hall : ∀ i : Block r, dotZ2 γ (bitsToBlock (k + 2 * r)
        (linMapBits k (List.ofFn av) (List.ofFn (eB.symm (b₀, M_rest))) (List.ofFn i))) = 0
    · have hb_eq : b₀ = target := by
        rw [← xorBlock_eq_zero_iff, ← dotZ2_eq_zero_iff]
        intro u
        let i_u : Block r := fun idx => if h : idx.val < m then u ⟨idx.val, h⟩ else false
        have h0 := hall i_u
        rw [linMapBits_dotZ2_split hr γ av (eB.symm (b₀, M_rest)) i_u] at h0
        have hu_eq : (fun t : Fin m => i_u ⟨t.val, by omega⟩) = u := by
          funext t; dsimp only [i_u]; simp [t.isLt]
        rw [hu_eq, hγw, dotZ2_zero_left, add_zero] at h0
        have hrows : matRowsEquiv r_sub m (eB.symm (b₀, M_rest)) = splitRow.symm (b₀, M_rest) := by
          dsimp only [eB]; simp
        rw [hrows] at h0
        have hsum_split : (∑ j : Fin r_sub, if γ_q j then dotZ2 (splitRow.symm (b₀, M_rest) j) u else 0) =
            dotZ2 b₀ u + ∑ j : Fin r_sub, if h : j ≠ j₀ then (if γ_q j then dotZ2 (M_rest ⟨j, h⟩) u else 0) else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have hj0_term : (if γ_q j₀ then dotZ2 (splitRow.symm (b₀, M_rest) j₀) u else 0) = dotZ2 b₀ u := by
            simp [hj₀, splitRow]
          rw [hj0_term]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          simp only [ne_eq, not_true_eq_false, ↓reduceDIte, zero_add]
          apply Finset.sum_congr rfl
          intro j hj
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [hne, splitRow]
        rw [hsum_split] at h0
        have hcomb : dotZ2 b₀ u + restFun u = 0 := by
          dsimp only [restFun]; linear_combination h0
        rw [hrest_eq u, ← dotZ2_xor_left] at hcomb
        exact hcomb
      rw [if_pos hall, if_pos hb_eq]
    · rw [if_neg hall]; split_ifs <;> norm_num
  refine hle.trans ?_
  rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : (1 : ℝ) ≤ ((k / m + 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma annihilation_case3 {k : ℕ} (hr : 22 ≤ rParam k)
    (γ : Block (k + 2 * rParam k)) (hγ : γ ≠ zeroBlock (k + 2 * rParam k))
    (hγw : (fun t : Fin (rParam k - fieldM (rParam k)) => γ ⟨fieldM (rParam k) + t.val, by
        have := (fieldM_bounds hr).1; omega⟩) = zeroBlock (rParam k - fieldM (rParam k)))
    (hγq : (fun t : Fin (rParam k - fieldM (rParam k)) => γ ⟨rParam k + fieldM (rParam k) + t.val, by
        have := (fieldM_bounds hr).1; omega⟩) = zeroBlock (rParam k - fieldM (rParam k))) :
    let r := rParam k
    let m := fieldM r
    (𝔼 ab : Block m × Block ((r - m) * m),
      if ∀ i : Block r,
          dotZ2 γ (bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn ab.1) (List.ofFn ab.2) (List.ofFn i))) = 0
        then (1 : ℝ) else 0) ≤
      ((k / m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  let r := rParam k
  let q := fieldQ r
  let a := fieldA r
  let s := fieldS r
  let m := fieldM r
  let r_sub := r - m
  obtain ⟨hS, _, _⟩ := pickAPow3_spec hr
  obtain ⟨hmr, _, hm22⟩ := fieldM_bounds hr
  have hq : q ∈ qList := fieldQ_mem r
  have hq1 : 1 ≤ q := qList_ge_one hq
  have hmeq : m = q * (2 * 3 ^ a) := by dsimp only [m, fieldM]; rw [hS]
  have : Fact (Irreducible (basePoly q)) := ⟨basePoly_irreducible q hq⟩
  have : Fact (Irreducible (cycloPoly q a)) := ⟨cycloPoly_irreducible q hq a⟩
  have : Finite (GFq q) := finite_adjoinRoot_of_finite (basePoly_irreducible q hq).ne_zero
  have : Finite (GFm q a) := finite_adjoinRoot_of_finite (cycloPoly_irreducible q hq a).ne_zero
  let _ : Fintype (GFm q a) := Fintype.ofFinite (GFm q a)
  let m' := q * (2 * 3 ^ a)
  have hm_eq' : m = m' := hmeq
  let castB : Block m ≃ Block m' :=
    { toFun := fun x idx => x ⟨idx.val, by omega⟩
      invFun := fun x idx => x ⟨idx.val, by omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hof_castB : ∀ x : Block m, List.ofFn (castB x) = List.ofFn x := fun x => by
    apply List.ext_getElem
    · simp [hm_eq']
    · intro idx h1 h2; simp [castB]
  have hmr' : m ≤ r := hmr
  have hm22' : 22 ≤ m := hm22
  have hr_sub : r_sub = r - m := rfl
  let γ_u : Block m := fun t => γ ⟨t.val, by omega⟩
  let γ_w : Block r_sub := fun t => γ ⟨m + t.val, by omega⟩
  let γ_p : Block m := fun t => γ ⟨r + t.val, by omega⟩
  let γ_q : Block r_sub := fun t => γ ⟨r + m + t.val, by omega⟩
  let γ_t : Block k := fun t => γ ⟨2 * r + t.val, by omega⟩
  let d := k / m' + 1
  let γ_tBlock : Fin d → Block m' := fun j t =>
    if h : j.val * m' + t.val < k then γ_t ⟨j.val * m' + t.val, h⟩ else false
  let Pγ : Polynomial (GFm q a) :=
    C (dualPhi q a hq (castB γ_u)) +
    C (dualPhi q a hq (castB γ_p)) * X +
    ∑ j : Fin d, C (dualPhi q a hq (γ_tBlock j)) * X ^ (j.val + 2)
  have hP_coeff0 : Pγ.coeff 0 = dualPhi q a hq (castB γ_u) := by
    simp only [Pγ, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
      finsetSum_coeff, coeff_X_pow]
    have h0 : (∑ j : Fin d, dualPhi q a hq (γ_tBlock j) * (if 0 = j.val + 2 then (1 : GFm q a) else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro j _; simp
    rw [h0, add_zero]
  have hP_coeff1 : Pγ.coeff 1 = dualPhi q a hq (castB γ_p) := by
    simp only [Pγ, coeff_add, coeff_C_succ, coeff_C_mul, coeff_X_one, mul_one, zero_add,
      finsetSum_coeff, coeff_X_pow]
    have h0 : (∑ j : Fin d, dualPhi q a hq (γ_tBlock j) * (if 1 = j.val + 2 then (1 : GFm q a) else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro j _; simp
    rw [h0, add_zero]
  have hP_coeff_tail : ∀ j : Fin d, Pγ.coeff (j.val + 2) = dualPhi q a hq (γ_tBlock j) := by
    intro j
    simp only [Pγ, coeff_add, coeff_C_succ, coeff_C_mul, coeff_X,
      show ¬ (1 = j.val + 2) by omega, ↓reduceIte, mul_zero, add_zero, zero_add,
      finsetSum_coeff, coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, mul_one]
    · intro j' _ hne
      have hne' : j.val + 2 ≠ j'.val + 2 := fun h => hne (Fin.ext (by omega))
      rw [if_neg hne', mul_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hP_ne : Pγ ≠ 0 := by
    intro hP0
    apply hγ
    funext idx
    by_cases h1 : idx.val < m
    · have hc := congrArg (fun p : Polynomial (GFm q a) => p.coeff 0) hP0
      rw [hP_coeff0, coeff_zero, dualPhi_eq_zero_iff] at hc
      have := congrFun hc ⟨idx.val, by omega⟩
      simpa [castB, γ_u, zeroBlock] using this
    · by_cases h2 : idx.val < r
      · have hw_lt : idx.val - fieldM (rParam k) < rParam k - fieldM (rParam k) := by
          dsimp only [r, m] at h1 h2; omega
        have hval := congrFun hγw ⟨idx.val - fieldM (rParam k), hw_lt⟩
        simp only [zeroBlock] at hval
        have hlt_w : fieldM (rParam k) + (idx.val - fieldM (rParam k)) < k + 2 * rParam k := by
          have hidx_lt := idx.isLt
          have hmr' : fieldM (rParam k) ≤ rParam k := (fieldM_bounds hr).1
          omega
        have hidx : (⟨fieldM (rParam k) + (idx.val - fieldM (rParam k)), hlt_w⟩ : Fin (k + 2 * rParam k)) = idx :=
          Fin.ext (by dsimp only; dsimp only [m, r] at h1; omega)
        rwa [hidx] at hval
      · by_cases h3 : idx.val < r + m
        · have hc := congrArg (fun p : Polynomial (GFm q a) => p.coeff 1) hP0
          rw [hP_coeff1, coeff_zero, dualPhi_eq_zero_iff] at hc
          have hval := congrFun hc ⟨idx.val - r, by omega⟩
          simp only [castB, γ_p, zeroBlock] at hval
          have hidx : (⟨rParam k + (idx.val - rParam k), by omega⟩ : Fin (k + 2 * rParam k)) = idx :=
            Fin.ext (by dsimp only; dsimp only [r] at h2; omega)
          exact (hidx ▸ hval)
        · by_cases h4 : idx.val < 2 * r
          · have hq_lt : idx.val - (rParam k + fieldM (rParam k)) < rParam k - fieldM (rParam k) := by
              dsimp only [r, m] at h3 h4; omega
            have hval := congrFun hγq ⟨idx.val - (rParam k + fieldM (rParam k)), hq_lt⟩
            simp only [zeroBlock] at hval
            have hidx : (⟨rParam k + fieldM (rParam k) + (idx.val - (rParam k + fieldM (rParam k))), by omega⟩ : Fin (k + 2 * rParam k)) = idx :=
              Fin.ext (by dsimp only; dsimp only [r, m] at h3; omega)
            rwa [hidx] at hval
          · let t := idx.val - 2 * r
            have ht : t < k := by have := idx.isLt; dsimp only [r] at h4 ⊢; omega
            have hmPos : 0 < m' := by omega
            have hjlt : t / m' < d := by
              dsimp only [d]; have := Nat.div_le_div_right (c := m') (le_of_lt ht); omega
            let j : Fin d := ⟨t / m', hjlt⟩
            let c : Fin m' := ⟨t % m', Nat.mod_lt t hmPos⟩
            have hc := congrArg (fun p : Polynomial (GFm q a) => p.coeff (j.val + 2)) hP0
            rw [hP_coeff_tail j, coeff_zero, dualPhi_eq_zero_iff] at hc
            have hval := congrFun hc c
            have hdiv : j.val * m' + c.val = t := by
              dsimp only [j, c]; have := Nat.div_add_mod t m'; rw [mul_comm] at this; omega
            have hlt : j.val * m' + c.val < k := by omega
            simp only [γ_tBlock, hlt, ↓reduceDIte, γ_t, zeroBlock] at hval
            have hidx : (⟨2 * rParam k + (j.val * m' + c.val), by omega⟩ : Fin (k + 2 * rParam k)) = idx :=
              Fin.ext (by dsimp only [r] at h4 hdiv ⊢; omega)
            exact (hidx ▸ hval)
  have hP_deg : Pγ.natDegree ≤ d + 1 := by
    have hdeg1 : (C (dualPhi q a hq (castB γ_u)) + C (dualPhi q a hq (castB γ_p)) * X).natDegree ≤ d + 1 := by
      calc (C (dualPhi q a hq (castB γ_u)) + C (dualPhi q a hq (castB γ_p)) * X).natDegree
          ≤ max (C (dualPhi q a hq (castB γ_u))).natDegree (C (dualPhi q a hq (castB γ_p)) * X).natDegree :=
            natDegree_add_le _ _
        _ ≤ d + 1 := by
          apply max_le
          · simp
          · calc (C (dualPhi q a hq (castB γ_p)) * X).natDegree
                ≤ (C (dualPhi q a hq (castB γ_p))).natDegree + X.natDegree := natDegree_mul_le
              _ ≤ 1 := by simp
              _ ≤ d + 1 := by exact Nat.succ_le_succ (Nat.zero_le d)
    have hdeg2 : (∑ j : Fin d, C (dualPhi q a hq (γ_tBlock j)) * X ^ (j.val + 2)).natDegree ≤ d + 1 := by
      refine (natDegree_sum_le Finset.univ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j _ => ?_⟩
      calc (C (dualPhi q a hq (γ_tBlock j)) * X ^ (j.val + 2)).natDegree
          ≤ j.val + 2 := natDegree_C_mul_X_pow_le _ _
        _ ≤ d + 1 := by have := j.isLt; omega
    exact (natDegree_add_le _ _).trans (max_le hdeg1 hdeg2)
  have hroot_imp : ∀ (av : Block m) (B : Block (r_sub * m)),
      (∀ i : Block r, dotZ2 γ (bitsToBlock (k + 2 * r)
        (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i))) = 0) →
      Pγ.eval (blockToGFm q a (castB av)) = 0 := by
    intro av B hall
    by_contra hne
    let y : GFm q a := Pγ.eval (blockToGFm q a (castB av))
    let u' : Block m' := (blockToGFmEquiv q a hq).symm y⁻¹
    let u : Block m := castB.symm u'
    let i_u : Block r := fun idx => if h : idx.val < m then u ⟨idx.val, h⟩ else false
    have h0 := hall i_u
    rw [linMapBits_dotZ2_split hr γ av B i_u] at h0
    have hu_eq : (fun t : Fin m => i_u ⟨t.val, by omega⟩) = u := by funext t; simp [i_u, t.isLt]
    rw [hu_eq, hγw, dotZ2_zero_left, add_zero] at h0
    have hq0 : (∑ j : Fin r_sub, if γ_q j then dotZ2 (matRowsEquiv r_sub m B j) u else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have hj0 : γ_q j = false := congrFun hγq j
      simp [hj0]
    rw [hq0, add_zero] at h0
    have hdot_cast : ∀ (x₁ x₂ : Block m), dotZ2 x₁ x₂ = dotZ2 (castB x₁) (castB x₂) := fun x₁ x₂ => by
      unfold dotZ2
      exact Fintype.sum_equiv (finCongr hm_eq') _ _ fun _ => rfl
    have hcu : castB u = u' := castB.apply_symm_apply u'
    have hterm1 : dotZ2 γ_u u = coord0 q a hq (dualPhi q a hq (castB γ_u) * blockToGFm q a u') := by
      rw [hdot_cast γ_u u, hcu, dotZ2_eq_coord0_dualPhi hq]
    have hterm2 : dotZ2 γ_p (bitsToBlock m (gfMulBits q s (List.ofFn av) (List.ofFn u))) =
        coord0 q a hq ((dualPhi q a hq (castB γ_p) * blockToGFm q a (castB av)) * blockToGFm q a u') := by
      rw [hdot_cast, dotZ2_eq_coord0_dualPhi hq, mul_assoc]
      congr 2
      unfold blockToGFm
      have hpL : (gfMulBits q s (List.ofFn av) (List.ofFn u)).length = m :=
        gfMulBits_length hq1 List.length_ofFn
      rw [hof_castB, ofFn_bitsToBlock hpL, show s = 3 ^ a from hS,
        bitsToGFm_gfMulBits hq (by rw [← hmeq]; exact List.length_ofFn) (by rw [← hmeq]; exact List.length_ofFn),
        ← hof_castB av, ← hof_castB u, hcu]
    have hterm3 : dotZ2 γ_t (bitsToBlock k (gfTailBits q s k (List.ofFn av) (List.ofFn u))) =
        coord0 q a hq ((∑ j : Fin d, dualPhi q a hq (γ_tBlock j) * blockToGFm q a (castB av) ^ (j.val + 2)) *
          blockToGFm q a u') := by
      rw [show s = 3 ^ a from hS, ← hof_castB av, ← hof_castB u, hcu]
      exact dotZ2_gfTailBits_eq hq γ_t (castB av) u'
    rw [hterm1, hterm2, hterm3, ← coord0_add hq, ← coord0_add hq, ← add_mul, ← add_mul] at h0
    have hy_eq : dualPhi q a hq (castB γ_u) +
        dualPhi q a hq (castB γ_p) * blockToGFm q a (castB av) +
        ∑ j : Fin d, dualPhi q a hq (γ_tBlock j) * blockToGFm q a (castB av) ^ (j.val + 2) = y := by
      simp only [y, Pγ, eval_add, eval_C, eval_mul, eval_X, eval_finsetSum, eval_pow]
    rw [hy_eq] at h0
    have hu'_val : blockToGFm q a u' = y⁻¹ := (blockToGFmEquiv q a hq).apply_symm_apply y⁻¹
    rw [hu'_val, mul_inv_cancel₀ hne, coord0_one hq] at h0
    exact absurd h0 (by decide)
  dsimp only
  rw [expect_prod_type]
  have hle_av : (𝔼 av : Block m, 𝔼 B : Block (r_sub * m),
      if ∀ i : Block r, dotZ2 γ (bitsToBlock (k + 2 * r)
        (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i))) = 0
      then (1 : ℝ) else 0) ≤
      𝔼 av : Block m, if Pγ.eval (blockToGFm q a (castB av)) = 0 then (1 : ℝ) else 0 := by
    apply Finset.expect_le_expect
    intro av _
    apply Finset.expect_le Finset.univ_nonempty
    intro B _
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hroot_imp av B h1)).elim
    · exact zero_le_one
    · exact le_rfl
  refine hle_av.trans ?_
  have hbij : Function.Bijective (fun av : Block m => blockToGFm q a (castB av)) :=
    (blockToGFm_bijective hq).comp castB.bijective
  rw [Fintype.expect_bijective (fun av : Block m => blockToGFm q a (castB av)) hbij
      _ (fun x : GFm q a => if Pγ.eval x = 0 then (1 : ℝ) else 0) (fun _ => rfl)]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ, ← Nat.card_eq_fintype_card,
    natCard_GFm hq, ← hmeq, Nat.cast_pow, Nat.cast_ofNat]
  have hcard_le : (Finset.univ.filter (fun x : GFm q a => Pγ.eval x = 0)).card ≤ k / m + 2 := by
    have hsub : Finset.univ.filter (fun x : GFm q a => Pγ.eval x = 0) ⊆ Pγ.roots.toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact hx.2
    calc (Finset.univ.filter (fun x : GFm q a => Pγ.eval x = 0)).card
        ≤ Pγ.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Pγ.roots.card := Multiset.toFinset_card_le _
      _ ≤ Pγ.natDegree := Polynomial.card_roots' Pγ
      _ ≤ d + 1 := hP_deg
      _ = k / m + 2 := by dsimp only [d, m']; rw [← hmeq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)

lemma annihilation_prob_bound {k : ℕ} (hr : 22 ≤ rParam k)
    (γ : Block (k + 2 * rParam k)) (hγ : γ ≠ zeroBlock (k + 2 * rParam k)) :
    let r := rParam k
    let m := fieldM r
    (𝔼 ab : Block m × Block ((r - m) * m),
      if ∀ i : Block r,
          dotZ2 γ (bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn ab.1) (List.ofFn ab.2) (List.ofFn i))) = 0
        then (1 : ℝ) else 0) ≤
      ((k / m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  let r := rParam k
  let q := fieldQ r
  let a := fieldA r
  let s := fieldS r
  let m := fieldM r
  let r_sub := r - m
  obtain ⟨hS, _, _⟩ := pickAPow3_spec hr
  have hmr : m ≤ r := (fieldM_bounds hr).1
  have hq : q ∈ qList := fieldQ_mem r
  have hmeq : m = q * (2 * 3 ^ a) := by dsimp only [m, fieldM]; rw [hS]
  let γ_w : Block r_sub := fun t => γ ⟨m + t.val, by omega⟩
  let γ_q : Block r_sub := fun t => γ ⟨r + m + t.val, by omega⟩
  by_cases hγw : γ_w ≠ zeroBlock r_sub
  · have hex_w : ∃ w₀ : Block r_sub, dotZ2 γ_w w₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hγw ((dotZ2_eq_zero_iff γ_w).mp hall)
    obtain ⟨w₀, hw₀⟩ := hex_w
    let i₀ : Block r := fun idx => if h : idx.val < m then false else w₀ ⟨idx.val - m, by omega⟩
    have hzero_ind : ∀ ab : Block m × Block (r_sub * m),
        (if ∀ i : Block r, dotZ2 γ (bitsToBlock (k + 2 * r)
            (linMapBits k (List.ofFn ab.1) (List.ofFn ab.2) (List.ofFn i))) = 0
          then (1 : ℝ) else 0) = 0 := by
      intro ⟨av, B⟩
      rw [if_neg]
      intro hall
      have h0 := hall i₀
      rw [linMapBits_dotZ2_split hr γ av B i₀] at h0
      have hu0 : (fun t : Fin m => i₀ ⟨t.val, by omega⟩) = zeroBlock m := by
        funext t; simp [i₀, t.isLt, zeroBlock]
      have hw_eq : (fun t : Fin r_sub => i₀ ⟨m + t.val, by omega⟩) = w₀ := by
        funext t; simp [i₀, show ¬ (m + t.val < m) by omega]
      rw [hu0, hw_eq, dotZ2_zero_right, zero_add] at h0
      have hp0 : bitsToBlock m (gfMulBits q s (List.ofFn av) (List.ofFn (zeroBlock m))) = zeroBlock m := by
        rw [ofFn_zeroBlock, show s = 3 ^ a from hS]
        have hmul0 := gfMulBits_zero_right hq (x := List.ofFn av) (by rw [← hmeq]; exact List.length_ofFn)
        rw [← hmeq] at hmul0
        rw [hmul0, bitsToBlock_replicate_false]
      have ht0 : bitsToBlock k (gfTailBits q s k (List.ofFn av) (List.ofFn (zeroBlock m))) = zeroBlock k := by
        rw [ofFn_zeroBlock, show s = 3 ^ a from hS]
        have ht0' := gfTailBits_zero hq k (av := List.ofFn av) (by rw [← hmeq]; exact List.length_ofFn)
        rw [← hmeq] at ht0'
        rw [ht0', bitsToBlock_replicate_false]
      have hq0 : (∑ j : Fin r_sub, if γ_q j then dotZ2 (matRowsEquiv r_sub m B j) (zeroBlock m) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp [dotZ2_zero_right]
      rw [hp0, ht0, hq0, dotZ2_zero_right, dotZ2_zero_right, add_zero, add_zero, add_zero] at h0
      exact hw₀ h0
    dsimp only
    rw [Finset.expect_congr rfl fun ab _ => hzero_ind ab, Fintype.expect_const]
    positivity
  · push Not at hγw
    by_cases hγq : γ_q ≠ zeroBlock r_sub
    · exact annihilation_case2 hr γ hγw hγq
    · push Not at hγq
      exact annihilation_case3 hr γ hγ hγw hγq

lemma log_pow2_bound : ∀ l : ℕ, 25 ≤ l → 68 * (l + 3) * (l + 1) ≤ 2 ^ l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ]
    have hstep : 68 * (l + 1 + 3) * (l + 1 + 1) ≤ 68 * (l + 3) * (l + 1) * 2 := by nlinarith
    omega

lemma asymptotic_threshold {k : ℕ} (hk : 2 ^ 25 ≤ k) :
    66 ≤ rParam k ∧
    (k / fieldM (rParam k) + 2) * 2 ^ (6 * (rParam k / 8)) ≤ 2 ^ fieldM (rParam k) := by
  let l := Nat.log 2 k
  have hl25 : 25 ≤ l := by
    have h1 : Nat.log 2 (2 ^ 25) ≤ Nat.log 2 k := Nat.log_mono_right hk
    rw [Nat.log_pow (by decide : 1 < 2)] at h1
    exact h1
  have hk_lo : 2 ^ l ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hk_hi : k < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have hsqrt_le : Nat.sqrt l ≤ l + 1 := by
    calc Nat.sqrt l ≤ l := Nat.sqrt_le_self l
      _ ≤ l + 1 := by omega
  have hsqrt_pos : 0 < Nat.sqrt l := by
    have : 1 ≤ Nat.sqrt l := Nat.le_sqrt.mpr (by omega)
    omega
  have hr_ge : 68 * (l + 3) ≤ rParam k := by
    unfold rParam
    rw [Nat.le_div_iff_mul_le hsqrt_pos]
    calc 68 * (l + 3) * Nat.sqrt l
        ≤ 68 * (l + 3) * (l + 1) := Nat.mul_le_mul_left _ hsqrt_le
      _ ≤ 2 ^ l := log_pow2_bound l hl25
      _ ≤ k := hk_lo
  have hr66 : 66 ≤ rParam k := by omega
  have hr22 : 22 ≤ rParam k := by omega
  obtain ⟨hmr, h13_17, hm22⟩ := fieldM_bounds hr22
  have hexp : (l + 2) + 6 * (rParam k / 8) ≤ fieldM (rParam k) := by
    have h8 : 8 * (rParam k / 8) ≤ rParam k := Nat.mul_div_le (rParam k) 8
    have h52 : 52 * rParam k < 68 * fieldM (rParam k) := by omega
    have h51 : 68 * (6 * (rParam k / 8)) ≤ 51 * rParam k := by omega
    have h68 : rParam k + 68 * (6 * (rParam k / 8)) < 68 * fieldM (rParam k) := by omega
    have h68l : 68 * (l + 2) ≤ rParam k := by omega
    omega
  have hkm : k / fieldM (rParam k) + 2 ≤ 2 ^ (l + 2) := by
    have hdiv : k / fieldM (rParam k) ≤ k := Nat.div_le_self _ _
    have h2l : 2 ^ (l + 2) = 2 ^ (l + 1) + 2 ^ (l + 1) := by rw [pow_succ]; ring
    have h2ge : 2 ≤ 2 ^ (l + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨hr66, ?_⟩
  calc (k / fieldM (rParam k) + 2) * 2 ^ (6 * (rParam k / 8))
      ≤ 2 ^ (l + 2) * 2 ^ (6 * (rParam k / 8)) := Nat.mul_le_mul_right _ hkm
    _ = 2 ^ ((l + 2) + 6 * (rParam k / 8)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ fieldM (rParam k) := Nat.pow_le_pow_right (by decide) hexp

theorem sampler_variance_bound {k : ℕ} (hk : 2 ^ 25 ≤ k) (msg : Block k)
    (V : Block (zWidth k) → Block (rParam k) → Block (k + 2 * rParam k))
    (hV : V = samplerX k msg ∨ V = samplerY k msg)
    (a : Block (k + 2 * rParam k) → ℝ) (ha : ∀ x, |a x| ≤ 1) :
    (𝔼 z : Block (zWidth k), ((𝔼 i : Block (rParam k), a (V z i)) - 𝔼 x, a x) ^ 2) ≤
      (𝔼 x, |a x|) * (((2 : ℝ) ^ (rParam k / 8)) ^ 6)⁻¹ := by
  obtain ⟨hr66, hthr⟩ := asymptotic_threshold hk
  have hr22 : 22 ≤ rParam k := by omega
  let r := rParam k
  let m := fieldM r
  let r_sub := r - m
  -- Rewrite expectation over `z` as expectation over `(v, (av, B))`
  let Lblock : Block m → Block (r_sub * m) → Block r → Block (k + 2 * r) :=
    fun av B i => bitsToBlock (k + 2 * r) (linMapBits k (List.ofFn av) (List.ofFn B) (List.ofFn i))
  have hLxor : ∀ (av : Block m) (B : Block (r_sub * m)) (i₁ i₂ : Block r),
      Lblock av B (xorBlock i₁ i₂) = xorBlock (Lblock av B i₁) (Lblock av B i₂) := by
    intro av B i₁ i₂
    dsimp only [Lblock]
    rw [ofFn_xorBlock, linMapBits_xor hr22 List.length_ofFn List.length_ofFn List.length_ofFn List.length_ofFn,
      bitsToBlock_xorBits (linMapBits_length hr22 List.length_ofFn List.length_ofFn)
        (linMapBits_length hr22 List.length_ofFn List.length_ofFn)]
  have hX_eq : ∀ z : Block (zWidth k), ∀ i : Block r,
      samplerX k msg z i = xorBlock (splitZEquiv k z).1 (Lblock (splitZEquiv k z).2.1 (splitZEquiv k z).2.2 i) := by
    intro z i
    unfold samplerX
    dsimp only [Lblock]
    obtain ⟨h1, h2, h3⟩ := splitZEquiv_ofFn k z
    rw [h1, h2, h3, bitsToBlock_xorBits List.length_ofFn (linMapBits_length hr22 List.length_ofFn List.length_ofFn),
      bitsToBlock_ofFn]
  have hV_reduce : (𝔼 z : Block (zWidth k), ((𝔼 i : Block r, a (V z i)) - 𝔼 x, a x) ^ 2) =
      𝔼 ab : Block m × Block (r_sub * m), 𝔼 v : Block (k + 2 * r),
        ((𝔼 i : Block r, a (xorBlock v (Lblock ab.1 ab.2 i))) - 𝔼 x, a x) ^ 2 := by
    rw [← Fintype.expect_equiv (splitZEquiv k).symm _ _ fun _ => rfl, expect_prod_type,
      Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro ab _
    rcases hV with rfl | rfl
    · apply Finset.expect_congr rfl
      intro v _
      congr 2; apply Finset.expect_congr rfl; intro i _
      have := hX_eq ((splitZEquiv k).symm (v, ab)) i
      simp only [Equiv.apply_symm_apply] at this
      rw [this]
    · have hpoint : ∀ v : Block (k + 2 * r),
          (𝔼 i : Block r, a (samplerY k msg ((splitZEquiv k).symm (v, ab)) i)) =
            𝔼 i : Block r, a (xorBlock (xorBlock v (Lblock ab.1 ab.2 i)) (msgShift k msg)) := by
        intro v; apply Finset.expect_congr rfl; intro i _
        unfold samplerY
        have := hX_eq ((splitZEquiv k).symm (v, ab)) i
        simp only [Equiv.apply_symm_apply] at this
        rw [this]
      simp_rw [hpoint]
      exact coset_variance_shift (Lblock ab.1 ab.2) (msgShift k msg) a
  rw [hV_reduce]
  have hcoset : ∀ ab : Block m × Block (r_sub * m),
      (𝔼 v : Block (k + 2 * r), ((𝔼 i : Block r, a (xorBlock v (Lblock ab.1 ab.2 i))) - 𝔼 x, a x) ^ 2) =
        ∑ γ : Block (k + 2 * r),
          if γ ≠ zeroBlock (k + 2 * r) ∧ ∀ i, dotZ2 γ (Lblock ab.1 ab.2 i) = 0 then fhat a γ ^ 2 else 0 :=
    fun ab => coset_variance_eq (Lblock ab.1 ab.2) (hLxor ab.1 ab.2) a
  simp_rw [hcoset, Finset.expect_sum_comm]
  have hε : ((k / m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ (((2 : ℝ) ^ (r / 8)) ^ 6)⁻¹ := by
    have hthrR : ((k / m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (6 * (r / 8)) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast hthr
    rw [← pow_mul, mul_comm (r / 8) 6, div_le_iff₀ (by positivity)]
    have hinv : (((2 : ℝ) ^ (6 * (r / 8)))⁻¹) * (2 : ℝ) ^ m = (2 : ℝ) ^ m / (2 : ℝ) ^ (6 * (r / 8)) := by
      rw [div_eq_mul_inv, mul_comm]
    rw [hinv, le_div_iff₀ (by positivity)]
    exact hthrR
  calc (∑ γ : Block (k + 2 * r),
          𝔼 ab : Block m × Block (r_sub * m),
            if γ ≠ zeroBlock (k + 2 * r) ∧ ∀ i, dotZ2 γ (Lblock ab.1 ab.2 i) = 0 then fhat a γ ^ 2 else 0)
      ≤ ∑ γ : Block (k + 2 * r), fhat a γ ^ 2 * (((2 : ℝ) ^ (r / 8)) ^ 6)⁻¹ := by
        apply Finset.sum_le_sum
        intro γ _
        by_cases hγ : γ = zeroBlock (k + 2 * r)
        · subst hγ
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Fintype.expect_const]
          positivity
        · have hpull : (𝔼 ab : Block m × Block (r_sub * m),
              if γ ≠ zeroBlock (k + 2 * r) ∧ ∀ i, dotZ2 γ (Lblock ab.1 ab.2 i) = 0 then fhat a γ ^ 2 else 0) =
              fhat a γ ^ 2 * (𝔼 ab : Block m × Block (r_sub * m),
                if ∀ i, dotZ2 γ (Lblock ab.1 ab.2 i) = 0 then (1 : ℝ) else 0) := by
            rw [Finset.mul_expect]
            apply Finset.expect_congr rfl
            intro ab _
            simp only [hγ, ne_eq, not_false_eq_true, true_and]
            split_ifs <;> ring
          rw [hpull]
          exact mul_le_mul_of_nonneg_left ((annihilation_prob_bound hr22 γ hγ).trans hε) (sq_nonneg _)
    _ = (∑ γ : Block (k + 2 * r), fhat a γ ^ 2) * (((2 : ℝ) ^ (r / 8)) ^ 6)⁻¹ := by
        rw [← Finset.sum_mul]
    _ = (𝔼 x : Block (k + 2 * r), a x ^ 2) * (((2 : ℝ) ^ (r / 8)) ^ 6)⁻¹ := by
        rw [parseval]
    _ ≤ (𝔼 x : Block (k + 2 * r), |a x|) * (((2 : ℝ) ^ (r / 8)) ^ 6)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply Finset.expect_le_expect
        intro x _
        have hax : |a x| ≤ 1 := ha x
        rw [← sq_abs, sq]
        exact mul_le_of_le_one_right (abs_nonneg _) hax

end OMA.NMC7454H2.Fourier



/-! ## Part 5: Polynomial-Time Realization of Parameters, `GF(2^m)`, Encoder, and Decoder -/

namespace OMA.NMC7454H2.Poly

open OMA.S_tcs500_7454_efficient_split_state_non_malleable_code
open OMA.NMC7454H2.PT (BitstringEncoding)
open OMA.NMC7454H2.PT.BitstringEncoding
open OMA.NMC7454H2.PT.ComplexityTheory
open OMA.NMC7454H2.PT.PolyTimeLib
open OMA.NMC7454H2.PT.PolyTimeRatLib
open OMA.NMC7454H2.PolyBridge
open OMA.NMC7454H2.FPBridge
open OMA.NMC7454H2.GF
open OMA.NMC7454H2.Fourier

/-! ### 5A. Core `IsPolyTime` List, Bitwise, and `pack`/`unpackOne` Primitives -/

lemma bitEncode_nat_le (n : ℕ) : (bitEncode n).length ≤ n := by
  change (Computability.encodeNat n).length ≤ n
  exact encodeNat_length_le_of_lt_two_pow n n Nat.lt_two_pow_self

lemma bitEncode_list_bound {α : Type} [BitstringEncoding α] (xs : List α) (B : ℕ)
    (hB : ∀ x ∈ xs, (bitEncode x).length ≤ B) :
    (bitEncode xs).length ≤ (2 * B + 1) * xs.length := by
  induction xs with
  | nil => simp [bitEncode_list_nil]
  | cons a rest ih =>
    rw [bitEncode_list_cons, List.length_append, length_delimit, List.length_cons, Nat.mul_succ]
    have ha : (bitEncode a).length ≤ B := hB a (by simp)
    have hrest := ih (fun x hx => hB x (by simp [hx]))
    omega

lemma isPolyTime_xorBool : IsPolyTime (fun p : Bool × Bool => xor p.1 p.2) := by
  have heq : (fun p : Bool × Bool => xor p.1 p.2) = fun p => if p.1 then !p.2 else p.2 := by
    funext ⟨a, b⟩; cases a <;> cases b <;> rfl
  rw [heq]
  exact isPolyTime_ite isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_not) isPolyTime_snd

lemma zipIdx_flatMap_take {α : Type} (xs : List α) (off n : ℕ) :
    (xs.zipIdx off).flatMap (fun p => if decide (p.2 < n) then [p.1] else []) = xs.take (n - off) := by
  induction xs generalizing off with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons]
    by_cases h : off < n
    · have hsub : n - off = (n - (off + 1)) + 1 := by omega
      rw [if_pos (decide_eq_true h), hsub, List.take_succ_cons, List.singleton_append, ih (off + 1)]
    · have hsub : n - off = 0 := by omega
      have hsub1 : n - (off + 1) = 0 := by omega
      rw [if_neg (by simp [h]), List.nil_append, ih (off + 1), hsub, hsub1, List.take_zero, List.take_zero]

lemma zipIdx_flatMap_drop {α : Type} (xs : List α) (off n : ℕ) :
    (xs.zipIdx off).flatMap (fun p => if decide (n ≤ p.2) then [p.1] else []) = xs.drop (n - off) := by
  induction xs generalizing off with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons]
    by_cases h : n ≤ off
    · have hsub : n - off = 0 := by omega
      have hsub1 : n - (off + 1) = 0 := by omega
      rw [if_pos (decide_eq_true h), List.singleton_append, ih (off + 1), hsub, hsub1,
        List.drop_zero, List.drop_zero]
    · have hsub : n - off = (n - (off + 1)) + 1 := by omega
      rw [if_neg (by simp [h]), List.nil_append, ih (off + 1), hsub, List.drop_succ_cons]

lemma isPolyTime_take {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : ℕ × List α => p.2.take p.1) := by
  have heq : (fun p : ℕ × List α => p.2.take p.1) =
      fun p => (p.2.zipIdx).flatMap (fun q => if decide (q.2 < p.1) then [q.1] else []) := by
    funext ⟨n, xs⟩
    simpa [Nat.sub_zero] using (zipIdx_flatMap_take xs 0 n).symm
  rw [heq]
  exact isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_snd isPolyTime_zipIdx)
    (isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_ltNat)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_singleton)
      (isPolyTime_const []))

lemma isPolyTime_drop {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : ℕ × List α => p.2.drop p.1) := by
  have heq : (fun p : ℕ × List α => p.2.drop p.1) =
      fun p => (p.2.zipIdx).flatMap (fun q => if decide (p.1 ≤ q.2) then [q.1] else []) := by
    funext ⟨n, xs⟩
    simpa [Nat.sub_zero] using (zipIdx_flatMap_drop xs 0 n).symm
  rw [heq]
  exact isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_snd isPolyTime_zipIdx)
    (isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
        (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_leNat)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_singleton)
      (isPolyTime_const []))

lemma isPolyTime_flatten {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xss : List (List α) => xss.flatten) := by
  have heq : (fun xss : List (List α) => xss.flatten) = fun xss => xss.flatMap (fun xs => xs) := by
    funext xss; simp [List.flatMap_id']
  rw [heq]
  exact isPolyTime_flatMapCtx isPolyTime_id isPolyTime_snd

lemma zipWith_eq_zipIdx_flatMap (f : Bool → Bool → Bool) (a b : Bits) (off : ℕ) :
    (a.zipIdx off).flatMap (fun p => if decide (p.2 < b.length) then [f p.1 (b.getD p.2 false)] else []) =
      List.zipWith f a (b.drop off) := by
  induction a generalizing off with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons]
    by_cases h : off < b.length
    · rw [if_pos (decide_eq_true h), List.singleton_append, ih (off + 1),
        List.drop_eq_getElem_cons h, List.zipWith_cons_cons]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    · rw [if_neg (by simp [h]), List.nil_append, List.drop_eq_nil_of_le (by omega), List.zipWith_nil_right]
      have hnil : (xs.zipIdx (off + 1)).flatMap
          (fun p => if decide (p.2 < b.length) then [f p.1 (b.getD p.2 false)] else []) = [] := by
        rw [ih (off + 1), List.drop_eq_nil_of_le (by omega), List.zipWith_nil_right]
      exact hnil

lemma isPolyTime_xorBits : IsPolyTime (fun p : Bits × Bits => xorBits p.1 p.2) := by
  have heq : (fun p : Bits × Bits => xorBits p.1 p.2) =
      fun p => p.1.zipIdx.flatMap (fun q => if decide (q.2 < p.2.length) then [xor q.1 (p.2.getD q.2 false)] else []) := by
    funext ⟨a, b⟩
    simpa [xorBits] using (zipWith_eq_zipIdx_flatMap xor a b 0).symm
  rw [heq]
  exact isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_zipIdx)
    (isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_listLength)
        isPolyTime_ltNat)
      (isPolyTime_comp
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
          (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
            (isPolyTime_comp isPolyTime_snd isPolyTime_snd) (isPolyTime_listGetD false))
          isPolyTime_xorBool)
        isPolyTime_singleton)
      (isPolyTime_const []))

lemma isPolyTime_foldlXor : IsPolyTime (fun xs : Bits => xs.foldl xor false) := by
  have hStep : IsPolyTime (fun q : (Bool × Bool) × Bool => xor q.1.2 q.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_xorBool
  let Pbound : Polynomial ℕ := Polynomial.C 4
  have hBound : ∀ (u : Bool) (done rem : Bits),
      (bitEncode (done.foldl xor false)).length ≤ Pbound.eval (bitEncode (u, done ++ rem)).length := by
    intro u done rem
    rw [FPBridge.bitEncode_bool_len]
    dsimp only [Pbound]; rw [Polynomial.eval_C]; omega
  have hFold := isPolyTime_foldlCtx (isPolyTime_const false) hStep Pbound hBound
  exact combineP (isPolyTime_const false) isPolyTime_id hFold

lemma isPolyTime_dotBits : IsPolyTime (fun p : Bits × Bits => dotBits p.1 p.2) := by
  have hzip : IsPolyTime (fun p : Bits × Bits => List.zipWith (fun x y => x && y) p.1 p.2) := by
    have heq : (fun p : Bits × Bits => List.zipWith (fun x y => x && y) p.1 p.2) =
        fun p => p.1.zipIdx.flatMap (fun q => if decide (q.2 < p.2.length) then [q.1 && p.2.getD q.2 false] else []) := by
      funext ⟨a, b⟩
      simpa using (zipWith_eq_zipIdx_flatMap (fun x y => x && y) a b 0).symm
    rw [heq]
    exact isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_zipIdx)
      (isPolyTime_ite
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_listLength)
          isPolyTime_ltNat)
        (isPolyTime_comp
          (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
            (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
              (isPolyTime_comp isPolyTime_snd isPolyTime_snd) (isPolyTime_listGetD false))
            isPolyTime_and)
          isPolyTime_singleton)
        (isPolyTime_const []))
  exact isPolyTime_comp hzip isPolyTime_foldlXor

def quadSupply (u : Bits) : Bits :=
  let v := u ++ [true, true]
  v.flatMap (fun _ => v)

lemma quadSupply_length (u : Bits) : (quadSupply u).length = (u.length + 2) ^ 2 := by
  unfold quadSupply
  rw [List.length_flatMap]
  have hmap : ((u ++ [true, true]).map (fun _ => (u ++ [true, true]).length)) =
      List.replicate (u.length + 2) (u.length + 2) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_replicate, List.length_append, List.length_cons, List.length_nil]
  rw [hmap, List.sum_replicate, smul_eq_mul, sq]

lemma isPolyTime_quadSupply : IsPolyTime quadSupply := by
  have hv : IsPolyTime (fun u : Bits => u ++ [true, true]) :=
    combineP isPolyTime_id (isPolyTime_const [true, true]) isPolyTime_append
  exact isPolyTime_flatMapCtx hv (isPolyTime_comp isPolyTime_fst hv)

def repBits (u : Bits) (n : ℕ) (b : Bool) : Bits :=
  ((quadSupply u).take n).map (fun _ => b)

lemma repBits_eq {u : Bits} {n : ℕ} (hn : n ≤ (u.length + 2) ^ 2) (b : Bool) :
    repBits u n b = List.replicate n b := by
  apply List.ext_getElem
  · simp [repBits, quadSupply_length, hn]
  · intro i h1 h2; simp [repBits]

lemma isPolyTime_repBits : IsPolyTime (fun p : (Bits × ℕ) × Bool => repBits p.1.1 p.1.2 p.2) :=
  isPolyTime_mapCtx
    (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_quadSupply)
      isPolyTime_take)
    (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_id)

/-! ### 5B. `pack` / `unpackOne` Algebra -/

lemma ones_eq_map (w : Bits) : ones w.length = w.map (fun _ => true) := by
  induction w with
  | nil => rfl
  | cons _ xs ih => simp [ones, List.replicate_succ, ← ih]

lemma pack_cons (w : Bits) (rest : List Bits) :
    pack (w :: rest) = ones w.length ++ (false :: (w ++ pack rest)) := by
  simp [pack, List.append_assoc]

lemma pack_singleton (w : Bits) : pack [w] = ones w.length ++ (false :: w) := by
  simp [pack]

lemma pack_append (xs ys : List Bits) : pack (xs ++ ys) = pack xs ++ pack ys := by
  induction xs with
  | nil => rfl
  | cons w xs ih => simp only [List.cons_append, pack_cons, ih, List.append_assoc]

def pack1 (w : Bits) : Bits := w.map (fun _ => true) ++ (false :: w)
def pack2 (a b : Bits) : Bits := pack1 a ++ pack1 b
def pack3 (a b c : Bits) : Bits := pack1 a ++ pack1 b ++ pack1 c

lemma pack1_eq (w : Bits) : pack1 w = pack [w] := by
  simp [pack1, pack_singleton, ones_eq_map]

lemma pack2_eq (a b : Bits) : pack2 a b = pack [a, b] := by
  have h : ([a, b] : List Bits) = [a] ++ [b] := rfl
  rw [h, pack_append]; simp only [pack2, pack1_eq]

lemma pack3_eq (a b c : Bits) : pack3 a b c = pack [a, b, c] := by
  have h : ([a, b, c] : List Bits) = [a] ++ [b] ++ [c] := rfl
  rw [h, pack_append, pack_append]; simp only [pack3, pack1_eq]

lemma isPolyTime_pack1 : IsPolyTime pack1 :=
  combineP (isPolyTime_map (isPolyTime_const true))
    (combineP (isPolyTime_const false) isPolyTime_id isPolyTime_cons)
    isPolyTime_append

lemma isPolyTime_pack2 : IsPolyTime (fun p : Bits × Bits => pack2 p.1 p.2) :=
  combineP (isPolyTime_comp isPolyTime_fst isPolyTime_pack1)
    (isPolyTime_comp isPolyTime_snd isPolyTime_pack1) isPolyTime_append

lemma isPolyTime_pack3 : IsPolyTime (fun p : (Bits × Bits) × Bits => pack3 p.1.1 p.1.2 p.2) :=
  combineP (isPolyTime_comp isPolyTime_fst isPolyTime_pack2)
    (isPolyTime_comp isPolyTime_snd isPolyTime_pack1) isPolyTime_append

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
    | nil => simp [unpackStep]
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
    rw [ih (tl ++ [b])]; simp [List.append_assoc]

lemma unpackOne_pack_cons (w : Bits) (rest : List Bits) :
    unpackOne (pack (w :: rest)) = (w, pack rest) := by
  unfold unpackOne
  rw [pack_cons, List.foldl_append, unpack_foldl_ones, Nat.zero_add, List.foldl_cons]
  cases w with
  | nil =>
    simp only [List.length_nil, unpackStep, decide_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [unpack_foldl_mode2]; simp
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
    have hM : (bitEncode st.1.1).length ≤ 2 := le_trans (bitEncode_nat_le st.1.1) hm
    have hR : (bitEncode st.1.2).length ≤ done.length := le_trans (bitEncode_nat_le st.1.2) hr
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
  exact isPolyTime_comp (f := fun w : Bits => w.foldl unpackStep ((0, 0), ([], []))) (g := Prod.snd)
    (combineP (isPolyTime_const false) isPolyTime_id hFold) isPolyTime_snd

/-! ### 5C. Parameters `rParam`, `bParam`, `wParam`, `wOnes`, and `fieldS`/`fieldQ`/`fieldM` -/

lemma foldl_const_elem_eq {α β γ : Type*} (f : β → β) (l₁ : List α) (l₂ : List γ)
    (h : l₁.length = l₂.length) (init : β) :
    l₁.foldl (fun st _ => f st) init = l₂.foldl (fun st _ => f st) init := by
  induction l₁ generalizing l₂ init with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons _ xs ih =>
    cases l₂ with
    | nil => simp at h
    | cons _ ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      exact ih ys h (f init)

def log2Step (k : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if decide (2 * st.2 ≤ k) then (st.1 + 1, 2 * st.2) else st

def log2Unary (u : Bits) : ℕ :=
  (u.foldl (fun st _ => log2Step u.length st) (0, 1)).1

lemma log2Unary_eq (u : Bits) : log2Unary u = Nat.log 2 u.length := by
  have hinv : ∀ (k n : ℕ) (st : ℕ × ℕ),
      st.2 = 2 ^ st.1 → (k ≥ 1 → st.2 ≤ k) →
      let res := (List.replicate n true).foldl (fun s _ => log2Step k s) st
      res.2 = 2 ^ res.1 ∧ (k ≥ 1 → res.2 ≤ k) ∧
        (k ≥ 1 → st.1 + n ≥ k → k < 2 * res.2) ∧
        (k = 0 → st = (0, 1) → res = (0, 1)) := by
    intro k n
    induction n with
    | zero =>
      intro st h1 h2
      refine ⟨h1, h2, fun hk hge => ?_, fun _ hst => hst⟩
      simp only [List.replicate_zero, List.foldl_nil]
      have hgt : st.1 < 2 ^ st.1 := Nat.lt_two_pow_self
      rw [h1]; omega
    | succ n ih =>
      intro st h1 h2
      simp only [List.replicate_succ, List.foldl_cons]
      by_cases hstep : 2 * st.2 ≤ k
      · have hst : log2Step k st = (st.1 + 1, 2 * st.2) := if_pos (decide_eq_true hstep)
        rw [hst]
        have h1' : 2 * st.2 = 2 ^ (st.1 + 1) := by rw [h1, pow_succ, mul_comm]
        have hrec := ih (st.1 + 1, 2 * st.2) h1' (fun _ => hstep)
        refine ⟨hrec.1, hrec.2.1, fun hk hge => hrec.2.2.1 hk (by omega), fun hk0 hst0 => by
          rw [hst0] at hstep; omega⟩
      · have hst : log2Step k st = st := if_neg (by simp [hstep])
        rw [hst]
        have hfix : ∀ m, (List.replicate m true).foldl (fun s _ => log2Step k s) st = st := fun m => by
          induction m with
          | zero => rfl
          | succ m ihm => simp only [List.replicate_succ, List.foldl_cons, hst]; exact ihm
        rw [hfix n]
        exact ⟨h1, h2, fun _ _ => by omega, fun _ hst0 => hst0⟩
  unfold log2Unary
  rw [foldl_const_elem_eq (log2Step u.length) u (List.replicate u.length true) (by simp) (0, 1)]
  have h := hinv u.length u.length (0, 1) rfl (fun hk => hk)
  by_cases hk0 : u.length = 0
  · rw [h.2.2.2 hk0 rfl, hk0]; rfl
  · have hk1 : 1 ≤ u.length := by omega
    have hlo : 2 ^ ((List.replicate u.length true).foldl (fun s _ => log2Step u.length s) (0, 1)).1 ≤ u.length := by
      rw [← h.1]; exact h.2.1 hk1
    have hhi : u.length < 2 ^ (((List.replicate u.length true).foldl (fun s _ => log2Step u.length s) (0, 1)).1 + 1) := by
      rw [pow_succ, mul_comm, ← h.1]; exact h.2.2.1 hk1 (by omega)
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, hk0⟩)).mpr ⟨hlo, hhi⟩ |>.symm

lemma isPolyTime_log2Unary : IsPolyTime (fun u : Bits => Nat.log 2 u.length) := by
  have heq : (fun u : Bits => Nat.log 2 u.length) = log2Unary := funext (fun u => (log2Unary_eq u).symm)
  rw [heq]
  let Q := (Bits × (ℕ × ℕ)) × Bool
  have hStep : IsPolyTime (fun q : Q => log2Step q.1.1.length q.1.2) :=
    isPolyTime_ite
      (combineP (combineP (isPolyTime_const 2) (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_mulNat)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_listLength) isPolyTime_leNat)
      (isPolyTime_pair
        (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst) (isPolyTime_const 1) isPolyTime_addNat)
        (combineP (isPolyTime_const 2) (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_mulNat))
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  let Pbound : Polynomial ℕ := Polynomial.C 10 * (Polynomial.X + Polynomial.C 2)
  have hBound : ∀ (u : Bits) (done rem : Bits),
      (bitEncode (done.foldl (fun st _ => log2Step u.length st) (0, 1))).length ≤
        Pbound.eval (bitEncode (u, done ++ rem)).length := by
    intro u done rem
    have hInv : ∀ (d : Bits),
        let st := d.foldl (fun st _ => log2Step u.length st) (0, 1)
        st.1 ≤ d.length ∧ st.2 ≤ u.length + 1 := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp
      | append_singleton pref _ ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := pref.foldl (fun st _ => log2Step u.length st) (0, 1)
        dsimp only [log2Step]
        split_ifs with hc
        · simp only [decide_eq_true_eq] at hc; simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
    set st := done.foldl (fun st _ => log2Step u.length st) (0, 1)
    have hI := hInv done
    change st.1 ≤ done.length ∧ st.2 ≤ u.length + 1 at hI
    have hlen : u.length + done.length ≤ (bitEncode (u, done ++ rem)).length := by
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len, FPBridge.bitEncode_listBool_len,
        List.length_append]; omega
    have h1 := le_trans (bitEncode_nat_le st.1) hI.1
    have h2 := le_trans (bitEncode_nat_le st.2) hI.2
    have hbit : (bitEncode st).length = 2 * (bitEncode st.1).length + 1 + (bitEncode st.2).length :=
      FPBridge.bitEncode_pair_len st.1 st.2
    have hev : Pbound.eval (bitEncode (u, done ++ rem)).length =
        10 * ((bitEncode (u, done ++ rem)).length + 2) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (u, done ++ rem)).length
    rw [hbit, hev]; omega
  have hFold := isPolyTime_foldlCtx (isPolyTime_const (0, 1)) hStep Pbound hBound
  exact isPolyTime_comp (f := fun u : Bits => u.foldl (fun st _ => log2Step u.length st) (0, 1))
    (g := Prod.fst) (combineP isPolyTime_id isPolyTime_id hFold) isPolyTime_fst

def sqrtUnary (u : Bits) (n : ℕ) : ℕ :=
  (List.range (u.length + 1)).foldl (fun acc i => if decide (i * i ≤ n) then i else acc) 0

lemma sqrtUnary_eq {u : Bits} {n : ℕ} (hn : n ≤ u.length) : sqrtUnary u n = Nat.sqrt n := by
  have hfold : ∀ (m : ℕ),
      (List.range (m + 1)).foldl (fun acc i => if decide (i * i ≤ n) then i else acc) 0 =
        min m (Nat.sqrt n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases h : (m + 1) * (m + 1) ≤ n
      · have hle : m + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr h
        rw [if_pos (decide_eq_true h), min_eq_left hle]
      · have hgt : Nat.sqrt n < m + 1 := by
          by_contra hle; push Not at hle; exact h (Nat.le_sqrt.mp hle)
        rw [if_neg (by simp [h]), min_eq_right (by omega), min_eq_right (by omega)]
  unfold sqrtUnary
  rw [hfold u.length, min_eq_right (le_trans (Nat.sqrt_le_self n) hn)]

lemma isPolyTime_sqrtUnary : IsPolyTime (fun p : Bits × ℕ => sqrtUnary p.1 p.2) := by
  have hRange : IsPolyTime (fun p : Bits × ℕ => List.range (p.1.length + 1)) :=
    isPolyTime_comp (f := fun p : Bits × ℕ => p.1) (g := fun xs : Bits => List.range (xs.length + 1))
      isPolyTime_fst isPolyTime_listRangeSucc
  let Q := ((Bits × ℕ) × ℕ) × ℕ
  have hStep : IsPolyTime (fun q : Q => if decide (q.2 * q.2 ≤ q.1.1.2) then q.2 else q.1.2) :=
    isPolyTime_ite
      (combineP (combineP isPolyTime_snd isPolyTime_snd isPolyTime_mulNat)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_leNat)
      isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  let Pbound : Polynomial ℕ := Polynomial.C 4 * (Polynomial.X + Polynomial.C 2)
  have hBound : ∀ (p : Bits × ℕ) (done rem : List ℕ),
      (bitEncode (done.foldl (fun acc i => if decide (i * i ≤ p.2) then i else acc) 0)).length ≤
        Pbound.eval (bitEncode (p, done ++ rem)).length := by
    intro p done rem
    have hInv : ∀ (d : List ℕ),
        let acc := d.foldl (fun acc i => if decide (i * i ≤ p.2) then i else acc) 0
        (bitEncode acc).length ≤ (bitEncode d).length := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp [bitEncode_nat_eq, Computability.encodeNat, Computability.encodeNum]
      | append_singleton pref x ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, bitEncode_list_append,
          List.length_append, bitEncode_list_cons, bitEncode_list_nil, List.append_nil, length_delimit]
        split_ifs <;> omega
    have h1 := hInv done
    have h2 : (bitEncode done).length ≤ (bitEncode (p, done ++ rem)).length := by
      rw [FPBridge.bitEncode_pair_len, bitEncode_list_append, List.length_append]; omega
    have hev : Pbound.eval (bitEncode (p, done ++ rem)).length =
        4 * ((bitEncode (p, done ++ rem)).length + 2) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode _).length ≤ Pbound.eval (bitEncode (p, done ++ rem)).length
    rw [hev]; omega
  have hFold := isPolyTime_foldlCtx (isPolyTime_const 0) hStep Pbound hBound
  exact combineP isPolyTime_id hRange hFold

lemma isPolyTime_rParam : IsPolyTime (fun u : Bits => rParam u.length) := by
  have heq : (fun u : Bits => rParam u.length) = fun u => u.length / sqrtUnary u (Nat.log 2 u.length) := by
    funext u
    unfold rParam
    rw [sqrtUnary_eq (Nat.log_le_self 2 u.length)]
  rw [heq]
  exact combineP isPolyTime_listLength
    (isPolyTime_comp (isPolyTime_pair isPolyTime_id isPolyTime_log2Unary) isPolyTime_sqrtUnary)
    isPolyTime_divNat

lemma isPolyTime_bParam : IsPolyTime (fun u : Bits => bParam u.length) := by
  have heq : (fun u : Bits => bParam u.length) = fun u => Nat.log 2 u.length * Nat.log 2 u.length := by
    funext u; simp [bParam, sq]
  rw [heq]
  exact combineP isPolyTime_log2Unary isPolyTime_log2Unary isPolyTime_mulNat

lemma isPolyTime_wParam : IsPolyTime (fun u : Bits => wParam u.length) := by
  have heq : (fun u : Bits => wParam u.length) = fun u => u.length + 2 * rParam u.length + bParam u.length := by
    funext u; rfl
  rw [heq]
  exact combineP
    (combineP isPolyTime_listLength
      (combineP (isPolyTime_const 2) isPolyTime_rParam isPolyTime_mulNat) isPolyTime_addNat)
    isPolyTime_bParam isPolyTime_addNat

def wOnes (u : Bits) : Bits := repBits u (wParam u.length) true

lemma wParam_le_sq (k : ℕ) : wParam k ≤ (k + 2) ^ 2 := by
  unfold wParam bParam
  have hr : rParam k ≤ k := rParam_le k
  have hl : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
  have hsq : (Nat.log 2 k) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hl 2
  nlinarith

lemma wOnes_spec (k : ℕ) : wOnes (ones k) = ones (wParam k) := by
  unfold wOnes
  have hlen : (ones k).length = k := List.length_replicate
  rw [hlen, repBits_eq (by rw [hlen]; exact wParam_le_sq k)]
  rfl

lemma isPolyTime_wOnes : IsPolyTime wOnes :=
  isPolyTime_comp (f := fun u : Bits => ((u, wParam u.length), true))
    (g := fun p : (Bits × ℕ) × Bool => repBits p.1.1 p.1.2 p.2)
    (isPolyTime_pair (isPolyTime_pair isPolyTime_id isPolyTime_wParam) (isPolyTime_const true))
    isPolyTime_repBits

lemma isPolyTime_pickAPow3_u : IsPolyTime (fun u : Bits => pickAPow3 (rParam u.length)) := by
  have heq : (fun u : Bits => pickAPow3 (rParam u.length)) =
      fun u => (u.take (rParam u.length)).foldl (fun st _ => pickPow3Step (rParam u.length) st) (0, 1) := by
    funext u
    unfold pickAPow3
    exact foldl_const_elem_eq (pickPow3Step (rParam u.length)) _ _ (by simp [rParam_le]) (0, 1)
  rw [heq]
  let Q := (Bits × (ℕ × ℕ)) × Bool
  have hR : IsPolyTime (fun q : Q => rParam q.1.1.length) :=
    isPolyTime_comp (f := fun q : Q => q.1.1) (g := fun u : Bits => rParam u.length)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_rParam
  have hS1 : IsPolyTime (fun q : Q => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hS2 : IsPolyTime (fun q : Q => q.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have h3S2 : IsPolyTime (fun q : Q => 3 * q.1.2.2) := combineP (isPolyTime_const 3) hS2 isPolyTime_mulNat
  have hStep : IsPolyTime (fun q : Q => pickPow3Step (rParam q.1.1.length) q.1.2) := by
    have hEqStep : (fun q : Q => pickPow3Step (rParam q.1.1.length) q.1.2) =
        fun q => if decide (22 * (3 * q.1.2.2) ≤ rParam q.1.1.length) then (q.1.2.1 + 1, 3 * q.1.2.2) else q.1.2 := by
      funext q; simp [pickPow3Step]
    rw [hEqStep]
    exact isPolyTime_ite
      (combineP (combineP (isPolyTime_const 22) h3S2 isPolyTime_mulNat) hR isPolyTime_leNat)
      (isPolyTime_pair (combineP hS1 (isPolyTime_const 1) isPolyTime_addNat) h3S2)
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  let Pbound : Polynomial ℕ := Polynomial.C 10 * (Polynomial.X + Polynomial.C 2)
  have hBound : ∀ (u : Bits) (done rem : Bits),
      (bitEncode (done.foldl (fun st _ => pickPow3Step (rParam u.length) st) (0, 1))).length ≤
        Pbound.eval (bitEncode (u, done ++ rem)).length := by
    intro u done rem
    have hInv : ∀ (d : Bits),
        let st := d.foldl (fun st _ => pickPow3Step (rParam u.length) st) (0, 1)
        st.1 ≤ d.length ∧ st.2 ≤ u.length + 1 := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp
      | append_singleton pref _ ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := pref.foldl (fun st _ => pickPow3Step (rParam u.length) st) (0, 1)
        have hrle : rParam u.length ≤ u.length := rParam_le u.length
        dsimp only [pickPow3Step]
        split_ifs with hc <;> simp only [List.length_append, List.length_singleton] <;> omega
    set st := done.foldl (fun st _ => pickPow3Step (rParam u.length) st) (0, 1)
    have hI := hInv done
    change st.1 ≤ done.length ∧ st.2 ≤ u.length + 1 at hI
    have hlen : u.length + done.length ≤ (bitEncode (u, done ++ rem)).length := by
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len, FPBridge.bitEncode_listBool_len,
        List.length_append]; omega
    have h1 := le_trans (bitEncode_nat_le st.1) hI.1
    have h2 := le_trans (bitEncode_nat_le st.2) hI.2
    have hbit : (bitEncode st).length = 2 * (bitEncode st.1).length + 1 + (bitEncode st.2).length :=
      FPBridge.bitEncode_pair_len st.1 st.2
    have hev : Pbound.eval (bitEncode (u, done ++ rem)).length =
        10 * ((bitEncode (u, done ++ rem)).length + 2) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (u, done ++ rem)).length
    rw [hbit, hev]; omega
  have hFold := isPolyTime_foldlCtx (isPolyTime_const (0, 1)) hStep Pbound hBound
  exact combineP isPolyTime_id (combineP isPolyTime_rParam isPolyTime_id isPolyTime_take) hFold

lemma isPolyTime_fieldS_u : IsPolyTime (fun u : Bits => fieldS (rParam u.length)) :=
  isPolyTime_comp (f := fun u : Bits => pickAPow3 (rParam u.length)) (g := Prod.snd)
    isPolyTime_pickAPow3_u isPolyTime_snd

lemma isPolyTime_pickQ : IsPolyTime (fun p : ℕ × ℕ => pickQ p.1 p.2) := by
  have hle : ∀ c : ℕ, IsPolyTime (fun p : ℕ × ℕ => decide (2 * c * p.2 ≤ p.1)) := fun c =>
    combineP (combineP (isPolyTime_const (2 * c)) isPolyTime_snd isPolyTime_mulNat) isPolyTime_fst isPolyTime_leNat
  have heq : (fun p : ℕ × ℕ => pickQ p.1 p.2) = fun p =>
      if decide (2 * 31 * p.2 ≤ p.1) then 31
      else if decide (2 * 29 * p.2 ≤ p.1) then 29
      else if decide (2 * 25 * p.2 ≤ p.1) then 25
      else if decide (2 * 23 * p.2 ≤ p.1) then 23
      else if decide (2 * 19 * p.2 ≤ p.1) then 19
      else if decide (2 * 17 * p.2 ≤ p.1) then 17
      else if decide (2 * 13 * p.2 ≤ p.1) then 13
      else 11 := by
    funext ⟨r, s⟩; simp [pickQ]
  rw [heq]
  exact isPolyTime_ite (hle 31) (isPolyTime_const 31)
    (isPolyTime_ite (hle 29) (isPolyTime_const 29)
      (isPolyTime_ite (hle 25) (isPolyTime_const 25)
        (isPolyTime_ite (hle 23) (isPolyTime_const 23)
          (isPolyTime_ite (hle 19) (isPolyTime_const 19)
            (isPolyTime_ite (hle 17) (isPolyTime_const 17)
              (isPolyTime_ite (hle 13) (isPolyTime_const 13) (isPolyTime_const 11)))))))

lemma isPolyTime_fieldQ_u : IsPolyTime (fun u : Bits => fieldQ (rParam u.length)) :=
  combineP isPolyTime_rParam isPolyTime_fieldS_u isPolyTime_pickQ

lemma isPolyTime_fieldM_u : IsPolyTime (fun u : Bits => fieldM (rParam u.length)) :=
  combineP isPolyTime_fieldQ_u
    (combineP (isPolyTime_const 2) isPolyTime_fieldS_u isPolyTime_mulNat) isPolyTime_mulNat

lemma isPolyTime_zWidth_u : IsPolyTime (fun u : Bits => zWidth u.length) := by
  have hSlen : IsPolyTime (fun u : Bits => u.length + 2 * rParam u.length) :=
    combineP isPolyTime_listLength (combineP (isPolyTime_const 2) isPolyTime_rParam isPolyTime_mulNat) isPolyTime_addNat
  have heq : (fun u : Bits => zWidth u.length) = fun u =>
      (u.length + 2 * rParam u.length) + fieldM (rParam u.length) +
        (rParam u.length - fieldM (rParam u.length)) * fieldM (rParam u.length) := by
    funext u; rfl
  rw [heq]
  exact combineP (combineP hSlen isPolyTime_fieldM_u isPolyTime_addNat)
    (combineP (combineP isPolyTime_rParam isPolyTime_fieldM_u isPolyTime_subNat)
      isPolyTime_fieldM_u isPolyTime_mulNat) isPolyTime_addNat

/-! ### 5D. Polynomial-Time `GF(2^q)`, `GF(2^m)`, `linMapBitsCtx`, and `samplerDecBitsCtx` -/

def remPolyBitsFast (q : ℕ) : Bits :=
  if decide (q = 11) then remPolyBits 11
  else if decide (q = 13) then remPolyBits 13
  else if decide (q = 17) then remPolyBits 17
  else if decide (q = 19) then remPolyBits 19
  else if decide (q = 23) then remPolyBits 23
  else if decide (q = 25) then remPolyBits 25
  else if decide (q = 29) then remPolyBits 29
  else remPolyBits 31

lemma remPolyBitsFast_eq {q : ℕ} (hq : q ∈ qList) : remPolyBitsFast q = remPolyBits q := by
  simp only [qList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma remPolyBitsFast_length_le (q : ℕ) : (remPolyBitsFast q).length ≤ 31 := by
  unfold remPolyBitsFast
  repeat' split_ifs <;> decide

lemma isPolyTime_remPolyBitsFast : IsPolyTime remPolyBitsFast := by
  have heq : ∀ c : ℕ, IsPolyTime (fun q : ℕ => decide (q = c)) := fun c =>
    combineP isPolyTime_id (isPolyTime_const c) isPolyTime_eqNat
  exact isPolyTime_ite (heq 11) (isPolyTime_const (remPolyBits 11))
    (isPolyTime_ite (heq 13) (isPolyTime_const (remPolyBits 13))
      (isPolyTime_ite (heq 17) (isPolyTime_const (remPolyBits 17))
        (isPolyTime_ite (heq 19) (isPolyTime_const (remPolyBits 19))
          (isPolyTime_ite (heq 23) (isPolyTime_const (remPolyBits 23))
            (isPolyTime_ite (heq 25) (isPolyTime_const (remPolyBits 25))
              (isPolyTime_ite (heq 29) (isPolyTime_const (remPolyBits 29))
                (isPolyTime_const (remPolyBits 31))))))))

lemma getLastD_eq_reverse_headD (a : Bits) : a.getLastD false = a.reverse.headD false := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b _ => simp

lemma dropLast_eq_reverse_tail_reverse (a : Bits) : a.dropLast = a.reverse.tail.reverse := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b _ => simp

lemma isPolyTime_xtimeBits : IsPolyTime (fun p : Bits × Bits => xtimeBits p.1 p.2) := by
  have heq : (fun p : Bits × Bits => xtimeBits p.1 p.2) = fun p =>
      let top := p.2.reverse.headD false
      let shifted := false :: p.2.reverse.tail.reverse
      if top then xorBits shifted p.1 else shifted := by
    funext ⟨rem, a⟩
    unfold xtimeBits
    rw [getLastD_eq_reverse_headD, dropLast_eq_reverse_tail_reverse]
  rw [heq]
  have hTop : IsPolyTime (fun p : Bits × Bits => p.2.reverse.headD false) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_reverse) (isPolyTime_headD false)
  have hShift : IsPolyTime (fun p : Bits × Bits => false :: p.2.reverse.tail.reverse) :=
    combineP (isPolyTime_const false)
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_reverse) isPolyTime_tail)
        isPolyTime_reverse) isPolyTime_cons
  exact isPolyTime_ite hTop (combineP hShift isPolyTime_fst isPolyTime_xorBits) hShift

lemma xtimeBits_length_le (rem a : Bits) : (xtimeBits rem a).length ≤ max a.length 1 := by
  unfold xtimeBits
  dsimp only
  have hsh : (false :: a.dropLast).length ≤ max a.length 1 := by
    simp only [List.length_cons, List.length_dropLast]; omega
  split_ifs
  · rw [xorBits_length]; omega
  · exact hsh

lemma isPolyTime_gfqMulBits : IsPolyTime (fun p : (Bits × Bits) × Bits => gfqMulBits p.1.1 p.1.2 p.2) := by
  have hInit : IsPolyTime (fun p : Bits × Bits => (p.2.map (fun _ => false), p.2)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_snd (isPolyTime_map (isPolyTime_const false))) isPolyTime_snd
  let Q := ((Bits × Bits) × (Bits × Bits)) × Bool
  have hRem : IsPolyTime (fun q : Q => q.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have hAcc : IsPolyTime (fun q : Q => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hCur : IsPolyTime (fun q : Q => q.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hStep : IsPolyTime (fun q : Q =>
      (if q.2 then xorBits q.1.2.1 q.1.2.2 else q.1.2.1, xtimeBits q.1.1.1 q.1.2.2)) :=
    isPolyTime_pair (isPolyTime_ite isPolyTime_snd (combineP hAcc hCur isPolyTime_xorBits) hAcc)
      (combineP hRem hCur isPolyTime_xtimeBits)
  let Pbound : Polynomial ℕ := Polynomial.C 12 * (Polynomial.X + Polynomial.C 2)
  have hBound : ∀ (p : Bits × Bits) (done rem : Bits),
      (bitEncode (done.foldl (fun st bit =>
        (if bit then xorBits st.1 st.2 else st.1, xtimeBits p.1 st.2))
        (p.2.map (fun _ => false), p.2))).length ≤
        Pbound.eval (bitEncode (p, done ++ rem)).length := by
    intro p done rem
    have hInv : ∀ (d : Bits),
        let st := d.foldl (fun st bit => (if bit then xorBits st.1 st.2 else st.1, xtimeBits p.1 st.2))
          (p.2.map (fun _ => false), p.2)
        st.1.length ≤ p.2.length ∧ st.2.length ≤ max p.2.length 1 := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp
      | append_singleton pref b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := pref.foldl (fun st bit => (if bit then xorBits st.1 st.2 else st.1, xtimeBits p.1 st.2))
          (p.2.map (fun _ => false), p.2)
        refine ⟨?_, ?_⟩
        · split_ifs
          · rw [xorBits_length]; omega
          · exact ih.1
        · exact le_trans (xtimeBits_length_le p.1 st.2) (by omega)
    set st := done.foldl (fun st bit => (if bit then xorBits st.1 st.2 else st.1, xtimeBits p.1 st.2))
      (p.2.map (fun _ => false), p.2)
    have hI := hInv done
    change st.1.length ≤ p.2.length ∧ st.2.length ≤ max p.2.length 1 at hI
    have hp2 : p.2.length ≤ (bitEncode (p, done ++ rem)).length := by
      rcases p with ⟨rem0, a0⟩
      dsimp only
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len,
        FPBridge.bitEncode_listBool_len]; omega
    have hbit : (bitEncode st).length = 2 * (3 * st.1.length) + 1 + 3 * st.2.length := by
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len, FPBridge.bitEncode_listBool_len]
    have hev : Pbound.eval (bitEncode (p, done ++ rem)).length =
        12 * ((bitEncode (p, done ++ rem)).length + 2) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (p, done ++ rem)).length
    rw [hbit, hev]; omega
  have hFold := isPolyTime_foldlCtx hInit hStep Pbound hBound
  have heq : (fun p : (Bits × Bits) × Bits => gfqMulBits p.1.1 p.1.2 p.2) =
      fun p => (p.2.foldl (fun st bit => (if bit then xorBits st.1 st.2 else st.1, xtimeBits p.1.1 st.2))
        (p.1.2.map (fun _ => false), p.1.2)).1 := by
    funext ⟨⟨rem, a⟩, b⟩
    unfold gfqMulBits
    have hrep : a.map (fun _ => false) = List.replicate a.length false := by
      apply List.ext_getElem <;> simp
    rw [hrep]
  rw [heq]
  exact isPolyTime_comp hFold isPolyTime_fst

def gfCoeffProdFast (rem zeroQ : Bits) (as bs : List Bits) (t : ℕ) : Bits :=
  (List.range as.length).foldl (fun acc i =>
    if decide (i ≤ t) && decide (t - i < bs.length) then
      xorBits acc (gfqMulBits rem (as.getD i zeroQ) (bs.getD (t - i) zeroQ))
    else acc) zeroQ

lemma gfCoeffProdFast_eq (rem : Bits) (q : ℕ) (as bs : List Bits) (t : ℕ) :
    gfCoeffProdFast rem (List.replicate q false) as bs t = gfCoeffProd rem q as bs t := by
  unfold gfCoeffProdFast gfCoeffProd
  congr 1; funext acc i
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem?_getD]

lemma gfCoeffProdFast_length_le (rem zeroQ : Bits) (as bs : List Bits) (t : ℕ) :
    (gfCoeffProdFast rem zeroQ as bs t).length ≤ zeroQ.length := by
  unfold gfCoeffProdFast
  have hInv : ∀ (l : List ℕ),
      (l.foldl (fun acc i =>
        if decide (i ≤ t) && decide (t - i < bs.length) then
          xorBits acc (gfqMulBits rem (as.getD i zeroQ) (bs.getD (t - i) zeroQ))
        else acc) zeroQ).length ≤ zeroQ.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton pref i ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs
      · rw [xorBits_length]; omega
      · exact ih
  exact hInv (List.range as.length)

lemma isPolyTime_gfCoeffProdFast :
    IsPolyTime (fun p : ((Bits × Bits) × (List Bits × List Bits)) × ℕ =>
      gfCoeffProdFast p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
  let A := ((Bits × Bits) × (List Bits × List Bits)) × ℕ
  have hRem : IsPolyTime (fun a : A => a.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have hZQ : IsPolyTime (fun a : A => a.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
  have hAs : IsPolyTime (fun a : A => a.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hBs : IsPolyTime (fun a : A => a.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hT : IsPolyTime (fun a : A => a.2) := isPolyTime_snd
  let Q := (A × Bits) × ℕ
  have qRem : IsPolyTime (fun q : Q => q.1.1.1.1.1) :=
    isPolyTime_comp (f := fun q : Q => q.1.1) (g := fun a : A => a.1.1.1)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hRem
  have qZQ : IsPolyTime (fun q : Q => q.1.1.1.1.2) :=
    isPolyTime_comp (f := fun q : Q => q.1.1) (g := fun a : A => a.1.1.2)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hZQ
  have qAs : IsPolyTime (fun q : Q => q.1.1.1.2.1) :=
    isPolyTime_comp (f := fun q : Q => q.1.1) (g := fun a : A => a.1.2.1)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hAs
  have qBs : IsPolyTime (fun q : Q => q.1.1.1.2.2) :=
    isPolyTime_comp (f := fun q : Q => q.1.1) (g := fun a : A => a.1.2.2)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hBs
  have qT : IsPolyTime (fun q : Q => q.1.1.2) :=
    isPolyTime_comp (f := fun q : Q => q.1.1) (g := fun a : A => a.2)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hT
  have qAcc : IsPolyTime (fun q : Q => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have qI : IsPolyTime (fun q : Q => q.2) := isPolyTime_snd
  have qTi : IsPolyTime (fun q : Q => q.1.1.2 - q.2) := combineP qT qI isPolyTime_subNat
  have qCond : IsPolyTime (fun q : Q => decide (q.2 ≤ q.1.1.2) && decide (q.1.1.2 - q.2 < q.1.1.1.2.2.length)) :=
    combineP (combineP qI qT isPolyTime_leNat)
      (combineP qTi (isPolyTime_comp qBs isPolyTime_listLength) isPolyTime_ltNat) isPolyTime_and
  have qGetA : IsPolyTime (fun q : Q => if decide (q.2 < q.1.1.1.2.1.length) then q.1.1.1.2.1.getD q.2 [] else q.1.1.1.1.2) :=
    isPolyTime_ite (combineP qI (isPolyTime_comp qAs isPolyTime_listLength) isPolyTime_ltNat)
      (combineP qAs qI (isPolyTime_listGetD [])) qZQ
  have qGetB : IsPolyTime (fun q : Q => if decide (q.1.1.2 - q.2 < q.1.1.1.2.2.length) then q.1.1.1.2.2.getD (q.1.1.2 - q.2) [] else q.1.1.1.1.2) :=
    isPolyTime_ite (combineP qTi (isPolyTime_comp qBs isPolyTime_listLength) isPolyTime_ltNat)
      (combineP qBs qTi (isPolyTime_listGetD [])) qZQ
  have hGetEq : ∀ (xs : List Bits) (i : ℕ) (z : Bits),
      xs.getD i z = if decide (i < xs.length) then xs.getD i [] else z := by
    intro xs i z
    by_cases h : i < xs.length
    · simp [List.getD_eq_getElem?_getD, h]
    · simp [List.getD_eq_getElem?_getD, h]
  have hStep : IsPolyTime (fun q : Q =>
      if decide (q.2 ≤ q.1.1.2) && decide (q.1.1.2 - q.2 < q.1.1.1.2.2.length) then
        xorBits q.1.2 (gfqMulBits q.1.1.1.1.1 (q.1.1.1.2.1.getD q.2 q.1.1.1.1.2)
          (q.1.1.1.2.2.getD (q.1.1.2 - q.2) q.1.1.1.1.2))
      else q.1.2) := by
    have heq : (fun q : Q =>
        if decide (q.2 ≤ q.1.1.2) && decide (q.1.1.2 - q.2 < q.1.1.1.2.2.length) then
          xorBits q.1.2 (gfqMulBits q.1.1.1.1.1 (q.1.1.1.2.1.getD q.2 q.1.1.1.1.2)
            (q.1.1.1.2.2.getD (q.1.1.2 - q.2) q.1.1.1.1.2))
        else q.1.2) =
        fun q => if decide (q.2 ≤ q.1.1.2) && decide (q.1.1.2 - q.2 < q.1.1.1.2.2.length) then
          xorBits q.1.2 (gfqMulBits q.1.1.1.1.1
            (if decide (q.2 < q.1.1.1.2.1.length) then q.1.1.1.2.1.getD q.2 [] else q.1.1.1.1.2)
            (if decide (q.1.1.2 - q.2 < q.1.1.1.2.2.length) then q.1.1.1.2.2.getD (q.1.1.2 - q.2) [] else q.1.1.1.1.2))
        else q.1.2 := by
      funext q
      rw [hGetEq q.1.1.1.2.1 q.2 q.1.1.1.1.2, hGetEq q.1.1.1.2.2 (q.1.1.2 - q.2) q.1.1.1.1.2]
    rw [heq]
    exact isPolyTime_ite qCond
      (combineP qAcc (combineP (isPolyTime_pair qRem qGetA) qGetB isPolyTime_gfqMulBits) isPolyTime_xorBits)
      qAcc
  let Pbound : Polynomial ℕ := Polynomial.C 4 * (Polynomial.X + Polynomial.C 1)
  have hBound : ∀ (a : A) (done rem : List ℕ),
      (bitEncode (done.foldl (fun acc i =>
        if decide (i ≤ a.2) && decide (a.2 - i < a.1.2.2.length) then
          xorBits acc (gfqMulBits a.1.1.1 (a.1.2.1.getD i a.1.1.2) (a.1.2.2.getD (a.2 - i) a.1.1.2))
        else acc) a.1.1.2)).length ≤ Pbound.eval (bitEncode (a, done ++ rem)).length := by
    intro a done rem
    have hInv : ∀ (d : List ℕ),
        (d.foldl (fun acc i =>
          if decide (i ≤ a.2) && decide (a.2 - i < a.1.2.2.length) then
            xorBits acc (gfqMulBits a.1.1.1 (a.1.2.1.getD i a.1.1.2) (a.1.2.2.getD (a.2 - i) a.1.1.2))
          else acc) a.1.1.2).length ≤ a.1.1.2.length := by
      intro d
      induction d using List.reverseRecOn with
      | nil => exact le_rfl
      | append_singleton pref i ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        split_ifs
        · rw [xorBits_length]; omega
        · exact ih
    have h1 := hInv done
    have h2 : 3 * a.1.1.2.length ≤ (bitEncode (a, done ++ rem)).length := by
      rcases a with ⟨⟨⟨r0, z0⟩, ⟨as0, bs0⟩⟩, t0⟩
      dsimp only
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len,
        FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len, FPBridge.bitEncode_listBool_len]; omega
    have hev : Pbound.eval (bitEncode (a, done ++ rem)).length =
        4 * ((bitEncode (a, done ++ rem)).length + 1) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [FPBridge.bitEncode_listBool_len, hev]; omega
  have hFold := isPolyTime_foldlCtx hZQ hStep Pbound hBound
  exact combineP isPolyTime_id (isPolyTime_comp hAs isPolyTime_listIndices) hFold

def chunkBitsCtx (u : Bits) (q n : ℕ) (x : Bits) : List Bits :=
  ((List.range u.length).take n).map (fun j => (x.drop (j * q)).take q)

lemma chunkBitsCtx_eq {u : Bits} {q n : ℕ} (hn : n ≤ u.length) (x : Bits) :
    chunkBitsCtx u q n x = chunkBits q n x := by
  unfold chunkBitsCtx chunkBits
  have htake : (List.range u.length).take n = List.range n := by
    apply List.ext_getElem <;> simp [hn]
  rw [htake]

lemma isPolyTime_chunkBitsCtx :
    IsPolyTime (fun p : (Bits × (ℕ × ℕ)) × Bits => chunkBitsCtx p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let A := (Bits × (ℕ × ℕ)) × Bits
  have hRange : IsPolyTime (fun a : A => (List.range a.1.1.length).take a.1.2.2) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_listIndices)
      isPolyTime_take
  exact isPolyTime_mapCtx hRange
    (combineP
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst)
      (combineP
        (combineP isPolyTime_snd
          (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst)
          isPolyTime_mulNat)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_drop)
      isPolyTime_take)

def gfMulBitsCtx (u a b : Bits) : Bits :=
  let r := rParam u.length
  let q := fieldQ r
  let s := fieldS r
  let rem := remPolyBitsFast q
  let zeroQ := rem.map (fun _ => false)
  let as := chunkBitsCtx u q (2 * s) a
  let bs := chunkBitsCtx u q (2 * s) b
  (((List.range u.length).take (2 * s)).map (fun k =>
    if decide (k < s) then
      xorBits (xorBits (gfCoeffProdFast rem zeroQ as bs k) (gfCoeffProdFast rem zeroQ as bs (2 * s + k)))
        (gfCoeffProdFast rem zeroQ as bs (3 * s + k))
    else
      xorBits (gfCoeffProdFast rem zeroQ as bs k) (gfCoeffProdFast rem zeroQ as bs (s + k)))).flatten

lemma gfMulBitsCtx_eq {u : Bits} (hr : 22 ≤ rParam u.length) (a b : Bits) :
    gfMulBitsCtx u a b = gfMulBits (fieldQ (rParam u.length)) (fieldS (rParam u.length)) a b := by
  let r := rParam u.length
  let q := fieldQ r
  let s := fieldS r
  obtain ⟨_, hLo, _⟩ := pickAPow3_spec hr
  have h2s : 2 * s ≤ u.length := by
    have := rParam_le u.length
    dsimp only [s, fieldS, r] at *; omega
  have hq : q ∈ qList := fieldQ_mem r
  have hrem : remPolyBitsFast q = remPolyBits q := remPolyBitsFast_eq hq
  have hzq : (remPolyBits q).map (fun _ => false) = List.replicate q false := by
    apply List.ext_getElem <;> simp [remPolyBits_length q]
  have htk : (List.range u.length).take (2 * s) = List.range (2 * s) := by
    apply List.ext_getElem <;> simp [h2s]
  unfold gfMulBitsCtx gfMulBits
  dsimp only
  rw [hrem, hzq, chunkBitsCtx_eq h2s, chunkBitsCtx_eq h2s, htk]
  congr 1; apply List.map_congr_left
  intro k _
  simp only [gfCoeffProdFast_eq, decide_eq_true_eq]
  rfl

lemma gfMulBitsCtx_length_le (u a b : Bits) : (gfMulBitsCtx u a b).length ≤ u.length * 31 := by
  unfold gfMulBitsCtx
  dsimp only
  rw [List.length_flatten]
  let rem := remPolyBitsFast (fieldQ (rParam u.length))
  let zeroQ := rem.map (fun _ => false)
  have hzqL : zeroQ.length ≤ 31 := by
    simp only [zeroQ, List.length_map]; exact remPolyBitsFast_length_le _
  have hsum : ∀ (l : List Bits), (∀ c ∈ l, c.length ≤ 31) → (l.map List.length).sum ≤ l.length * 31 := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := hl x (by simp)
      have hxs := ih (fun c hc => hl c (by simp [hc]))
      omega
  have hall : ∀ c ∈ ((List.range u.length).take (2 * fieldS (rParam u.length))).map (fun k =>
      if decide (k < fieldS (rParam u.length)) then
        xorBits (xorBits (gfCoeffProdFast rem zeroQ (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) a)
            (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) b) k)
          (gfCoeffProdFast rem zeroQ (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) a)
            (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) b) (2 * fieldS (rParam u.length) + k)))
          (gfCoeffProdFast rem zeroQ (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) a)
            (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) b) (3 * fieldS (rParam u.length) + k))
      else
        xorBits (gfCoeffProdFast rem zeroQ (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) a)
            (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) b) k)
          (gfCoeffProdFast rem zeroQ (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) a)
            (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) b) (fieldS (rParam u.length) + k))),
      c.length ≤ 31 := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨k, _, rfl⟩ := hc
    split_ifs
    · have h1 := gfCoeffProdFast_length_le rem zeroQ (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) a)
        (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) b) k
      simp only [xorBits_length]; omega
    · have h1 := gfCoeffProdFast_length_le rem zeroQ (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) a)
        (chunkBitsCtx u (fieldQ (rParam u.length)) (2 * fieldS (rParam u.length)) b) k
      simp only [xorBits_length]; omega
  refine (hsum _ hall).trans ?_
  apply Nat.mul_le_mul_right 31
  simp

lemma isPolyTime_gfMulBitsCtx :
    IsPolyTime (fun p : Bits × (Bits × Bits) => gfMulBitsCtx p.1 p.2.1 p.2.2) := by
  let A := Bits × (Bits × Bits)
  have hU : IsPolyTime (fun a : A => a.1) := isPolyTime_fst
  have hA : IsPolyTime (fun a : A => a.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hB : IsPolyTime (fun a : A => a.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hQ : IsPolyTime (fun a : A => fieldQ (rParam a.1.length)) :=
    isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => fieldQ (rParam u.length)) hU isPolyTime_fieldQ_u
  have hS : IsPolyTime (fun a : A => fieldS (rParam a.1.length)) :=
    isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => fieldS (rParam u.length)) hU isPolyTime_fieldS_u
  have h2S : IsPolyTime (fun a : A => 2 * fieldS (rParam a.1.length)) := combineP (isPolyTime_const 2) hS isPolyTime_mulNat
  have hRem : IsPolyTime (fun a : A => remPolyBitsFast (fieldQ (rParam a.1.length))) :=
    isPolyTime_comp hQ isPolyTime_remPolyBitsFast
  have hZQ : IsPolyTime (fun a : A => (remPolyBitsFast (fieldQ (rParam a.1.length))).map (fun _ => false)) :=
    isPolyTime_comp hRem (isPolyTime_map (isPolyTime_const false))
  have hAs : IsPolyTime (fun a : A => chunkBitsCtx a.1 (fieldQ (rParam a.1.length)) (2 * fieldS (rParam a.1.length)) a.2.1) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hU (isPolyTime_pair hQ h2S)) hA) isPolyTime_chunkBitsCtx
  have hBs : IsPolyTime (fun a : A => chunkBitsCtx a.1 (fieldQ (rParam a.1.length)) (2 * fieldS (rParam a.1.length)) a.2.2) :=
    isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hU (isPolyTime_pair hQ h2S)) hB) isPolyTime_chunkBitsCtx
  -- Pack `(rem, zeroQ, as, bs, s)` into one tuple `ctx` first for fast elaboration
  let mkCtx : A → ((Bits × Bits) × (List Bits × List Bits)) × ℕ := fun a =>
    let r := rParam a.1.length
    let q := fieldQ r
    let s := fieldS r
    let rem := remPolyBitsFast q
    (((rem, rem.map (fun _ => false)), (chunkBitsCtx a.1 q (2 * s) a.2.1, chunkBitsCtx a.1 q (2 * s) a.2.2)), s)
  have hCtx : IsPolyTime mkCtx :=
    isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hRem hZQ) (isPolyTime_pair hAs hBs)) hS
  let C := ((Bits × Bits) × (List Bits × List Bits)) × ℕ
  let mkRow : C × ℕ → Bits := fun ck =>
    let base := ck.1.1
    let s := ck.1.2
    let k := ck.2
    if decide (k < s) then
      xorBits (xorBits (gfCoeffProdFast base.1.1 base.1.2 base.2.1 base.2.2 k)
        (gfCoeffProdFast base.1.1 base.1.2 base.2.1 base.2.2 (2 * s + k)))
        (gfCoeffProdFast base.1.1 base.1.2 base.2.1 base.2.2 (3 * s + k))
    else
      xorBits (gfCoeffProdFast base.1.1 base.1.2 base.2.1 base.2.2 k)
        (gfCoeffProdFast base.1.1 base.1.2 base.2.1 base.2.2 (s + k))
  have hRow : IsPolyTime mkRow := by
    have hBase : IsPolyTime (fun ck : C × ℕ => ck.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hCs : IsPolyTime (fun ck : C × ℕ => ck.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hCk : IsPolyTime (fun ck : C × ℕ => ck.2) := isPolyTime_snd
    have hC0 := combineP hBase hCk isPolyTime_gfCoeffProdFast
    have hC1 := combineP hBase (combineP hCs hCk isPolyTime_addNat) isPolyTime_gfCoeffProdFast
    have hC2 := combineP hBase (combineP (combineP (isPolyTime_const 2) hCs isPolyTime_mulNat) hCk isPolyTime_addNat) isPolyTime_gfCoeffProdFast
    have hC3 := combineP hBase (combineP (combineP (isPolyTime_const 3) hCs isPolyTime_mulNat) hCk isPolyTime_addNat) isPolyTime_gfCoeffProdFast
    exact isPolyTime_ite (combineP hCk hCs isPolyTime_ltNat)
      (combineP (combineP hC0 hC2 isPolyTime_xorBits) hC3 isPolyTime_xorBits)
      (combineP hC0 hC1 isPolyTime_xorBits)
  have hRange : IsPolyTime (fun a : A => (List.range a.1.length).take (2 * fieldS (rParam a.1.length))) :=
    combineP h2S (isPolyTime_comp hU isPolyTime_listIndices) isPolyTime_take
  have hList : IsPolyTime (fun a : A => ((List.range a.1.length).take (2 * fieldS (rParam a.1.length))).map (fun k => mkRow (mkCtx a, k))) :=
    isPolyTime_mapCtx hRange (isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hCtx) isPolyTime_snd) hRow)
  exact isPolyTime_comp hList isPolyTime_flatten

def gfInvBitsCtx (u x : Bits) : Bits :=
  let m := fieldM (rParam u.length)
  let oneM := ((List.range u.length).take m).map (fun i => decide (i = 0))
  (((List.range u.length).take (m - 1)).foldl (fun st _ =>
    let cur' := gfMulBitsCtx u st.2 st.2
    let acc' := gfMulBitsCtx u st.1 cur'
    (acc', cur')) (oneM, x)).1

lemma gfInvBitsCtx_eq {u : Bits} (hr : 22 ≤ rParam u.length) (x : Bits) :
    gfInvBitsCtx u x = gfInvBits (fieldQ (rParam u.length)) (fieldS (rParam u.length)) x := by
  have hmle : fieldM (rParam u.length) ≤ u.length := le_trans (fieldM_bounds hr).1 (rParam_le u.length)
  have htk1 : (List.range u.length).take (fieldM (rParam u.length)) = List.range (fieldM (rParam u.length)) := by
    apply List.ext_getElem <;> simp [hmle]
  have htk2 : (List.range u.length).take (fieldM (rParam u.length) - 1) = List.range (fieldM (rParam u.length) - 1) := by
    apply List.ext_getElem <;> simp; omega
  unfold gfInvBitsCtx gfInvBits
  dsimp only
  rw [htk1, htk2]
  have hstep : (fun (st : Bits × Bits) (_ : ℕ) => (gfMulBitsCtx u st.1 (gfMulBitsCtx u st.2 st.2), gfMulBitsCtx u st.2 st.2)) =
      fun (st : Bits × Bits) (_ : ℕ) =>
        (gfMulBits (fieldQ (rParam u.length)) (fieldS (rParam u.length)) st.1
          (gfMulBits (fieldQ (rParam u.length)) (fieldS (rParam u.length)) st.2 st.2),
         gfMulBits (fieldQ (rParam u.length)) (fieldS (rParam u.length)) st.2 st.2) := by
    funext st _; simp only [gfMulBitsCtx_eq hr]
  rw [hstep]; rfl

lemma isPolyTime_gfInvBitsCtx : IsPolyTime (fun p : Bits × Bits => gfInvBitsCtx p.1 p.2) := by
  let A := Bits × Bits
  have hM : IsPolyTime (fun a : A => fieldM (rParam a.1.length)) :=
    isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => fieldM (rParam u.length)) isPolyTime_fst isPolyTime_fieldM_u
  have hOneM : IsPolyTime (fun a : A => ((List.range a.1.length).take (fieldM (rParam a.1.length))).map (fun i => decide (i = 0))) :=
    isPolyTime_comp (combineP hM (isPolyTime_comp isPolyTime_fst isPolyTime_listIndices) isPolyTime_take)
      (isPolyTime_map (combineP isPolyTime_id (isPolyTime_const 0) isPolyTime_eqNat))
  have hInit : IsPolyTime (fun a : A => (((List.range a.1.length).take (fieldM (rParam a.1.length))).map (fun i => decide (i = 0)), a.2)) :=
    isPolyTime_pair hOneM isPolyTime_snd
  let Q := (A × (Bits × Bits)) × ℕ
  have qU : IsPolyTime (fun q : Q => q.1.1.1) := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have qAcc : IsPolyTime (fun q : Q => q.1.2.1) := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have qCur : IsPolyTime (fun q : Q => q.1.2.2) := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have qCur' : IsPolyTime (fun q : Q => gfMulBitsCtx q.1.1.1 q.1.2.2 q.1.2.2) :=
    isPolyTime_comp (f := fun q : Q => (q.1.1.1, (q.1.2.2, q.1.2.2)))
      (g := fun p : Bits × (Bits × Bits) => gfMulBitsCtx p.1 p.2.1 p.2.2)
      (isPolyTime_pair qU (isPolyTime_pair qCur qCur)) isPolyTime_gfMulBitsCtx
  have qAcc' : IsPolyTime (fun q : Q => gfMulBitsCtx q.1.1.1 q.1.2.1 (gfMulBitsCtx q.1.1.1 q.1.2.2 q.1.2.2)) :=
    isPolyTime_comp (f := fun q : Q => (q.1.1.1, (q.1.2.1, gfMulBitsCtx q.1.1.1 q.1.2.2 q.1.2.2)))
      (g := fun p : Bits × (Bits × Bits) => gfMulBitsCtx p.1 p.2.1 p.2.2)
      (isPolyTime_pair qU (isPolyTime_pair qAcc qCur')) isPolyTime_gfMulBitsCtx
  have hStep := isPolyTime_pair qAcc' qCur'
  let Pbound : Polynomial ℕ := Polynomial.C 400 * (Polynomial.X + Polynomial.C 2)
  have hBound : ∀ (a : A) (done rem : List ℕ),
      (bitEncode (done.foldl (fun st _ => (gfMulBitsCtx a.1 st.1 (gfMulBitsCtx a.1 st.2 st.2), gfMulBitsCtx a.1 st.2 st.2))
        (((List.range a.1.length).take (fieldM (rParam a.1.length))).map (fun i => decide (i = 0)), a.2))).length ≤
        Pbound.eval (bitEncode (a, done ++ rem)).length := by
    intro a done rem
    have hInv : ∀ (d : List ℕ),
        let st := d.foldl (fun st _ => (gfMulBitsCtx a.1 st.1 (gfMulBitsCtx a.1 st.2 st.2), gfMulBitsCtx a.1 st.2 st.2))
          (((List.range a.1.length).take (fieldM (rParam a.1.length))).map (fun i => decide (i = 0)), a.2)
        st.1.length ≤ a.1.length * 31 ∧ st.2.length ≤ max (a.1.length * 31) a.2.length := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp; omega
      | append_singleton pref _ _ =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact ⟨gfMulBitsCtx_length_le _ _ _, le_trans (gfMulBitsCtx_length_le _ _ _) (le_max_left _ _)⟩
    set st := done.foldl (fun st _ => (gfMulBitsCtx a.1 st.1 (gfMulBitsCtx a.1 st.2 st.2), gfMulBitsCtx a.1 st.2 st.2))
      (((List.range a.1.length).take (fieldM (rParam a.1.length))).map (fun i => decide (i = 0)), a.2)
    have hI := hInv done
    change st.1.length ≤ a.1.length * 31 ∧ st.2.length ≤ max (a.1.length * 31) a.2.length at hI
    have hlen : a.1.length + a.2.length ≤ (bitEncode (a, done ++ rem)).length := by
      rcases a with ⟨u0, x0⟩
      dsimp only
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len,
        FPBridge.bitEncode_listBool_len]; omega
    have hbit : (bitEncode st).length = 2 * (3 * st.1.length) + 1 + 3 * st.2.length := by
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len, FPBridge.bitEncode_listBool_len]
    have hev : Pbound.eval (bitEncode (a, done ++ rem)).length =
        400 * ((bitEncode (a, done ++ rem)).length + 2) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (a, done ++ rem)).length
    rw [hbit, hev]; omega
  have hFold := isPolyTime_foldlCtx hInit hStep Pbound hBound
  have hRange : IsPolyTime (fun a : A => (List.range a.1.length).take (fieldM (rParam a.1.length) - 1)) :=
    combineP (combineP hM (isPolyTime_const 1) isPolyTime_subNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_listIndices) isPolyTime_take
  exact isPolyTime_comp (combineP isPolyTime_id hRange hFold) isPolyTime_fst

def gfTailBitsCtx (u av xv : Bits) : Bits :=
  let m := fieldM (rParam u.length)
  let d := u.length / m + 1
  let cur0 := gfMulBitsCtx u av (gfMulBitsCtx u av xv)
  let blocks := (((List.range (u.length + 1)).take d).foldl (fun st _ =>
    (st.1 ++ [st.2], gfMulBitsCtx u av st.2)) ([], cur0)).1
  blocks.flatten.take u.length

lemma gfTailBitsCtx_eq {u : Bits} (hr : 22 ≤ rParam u.length) (av xv : Bits) :
    gfTailBitsCtx u av xv = gfTailBits (fieldQ (rParam u.length)) (fieldS (rParam u.length)) u.length av xv := by
  have hdle : u.length / fieldM (rParam u.length) + 1 ≤ u.length + 1 :=
    Nat.succ_le_succ (Nat.div_le_self _ _)
  have htk : (List.range (u.length + 1)).take (u.length / fieldM (rParam u.length) + 1) =
      List.range (u.length / fieldM (rParam u.length) + 1) := by
    apply List.ext_getElem <;> simp [hdle]
  unfold gfTailBitsCtx gfTailBits
  dsimp only
  rw [htk]
  have hcur : gfMulBitsCtx u av (gfMulBitsCtx u av xv) =
      gfMulBits (fieldQ (rParam u.length)) (fieldS (rParam u.length)) av
        (gfMulBits (fieldQ (rParam u.length)) (fieldS (rParam u.length)) av xv) := by
    simp only [gfMulBitsCtx_eq hr]
  have hstep : (fun (st : List Bits × Bits) (_ : ℕ) => (st.1 ++ [st.2], gfMulBitsCtx u av st.2)) =
      fun (st : List Bits × Bits) (_ : ℕ) => (st.1 ++ [st.2], gfMulBits (fieldQ (rParam u.length)) (fieldS (rParam u.length)) av st.2) := by
    funext st _; simp only [gfMulBitsCtx_eq hr]
  rw [hcur, hstep]; rfl

lemma isPolyTime_gfTailBitsCtx :
    IsPolyTime (fun p : Bits × (Bits × Bits) => gfTailBitsCtx p.1 p.2.1 p.2.2) := by
  let A := Bits × (Bits × Bits)
  have hU : IsPolyTime (fun a : A => a.1) := isPolyTime_fst
  have hAv : IsPolyTime (fun a : A => a.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hXv : IsPolyTime (fun a : A => a.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hCur0 : IsPolyTime (fun a : A => gfMulBitsCtx a.1 a.2.1 (gfMulBitsCtx a.1 a.2.1 a.2.2)) :=
    isPolyTime_comp
      (f := fun a : A => (a.1, (a.2.1, gfMulBitsCtx a.1 a.2.1 a.2.2)))
      (g := fun p : Bits × (Bits × Bits) => gfMulBitsCtx p.1 p.2.1 p.2.2)
      (isPolyTime_pair hU (isPolyTime_pair hAv
        (isPolyTime_comp (f := fun a : A => (a.1, (a.2.1, a.2.2)))
          (g := fun p : Bits × (Bits × Bits) => gfMulBitsCtx p.1 p.2.1 p.2.2)
          (isPolyTime_pair hU (isPolyTime_pair hAv hXv)) isPolyTime_gfMulBitsCtx)))
      isPolyTime_gfMulBitsCtx
  have hInit : IsPolyTime (fun a : A => (([] : List Bits), gfMulBitsCtx a.1 a.2.1 (gfMulBitsCtx a.1 a.2.1 a.2.2))) :=
    isPolyTime_pair (isPolyTime_const []) hCur0
  let Q := (A × (List Bits × Bits)) × ℕ
  have qU : IsPolyTime (fun q : Q => q.1.1.1) := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have qAv : IsPolyTime (fun q : Q => q.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have qAcc : IsPolyTime (fun q : Q => q.1.2.1) := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have qCur : IsPolyTime (fun q : Q => q.1.2.2) := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hStep : IsPolyTime (fun q : Q => (q.1.2.1 ++ [q.1.2.2], gfMulBitsCtx q.1.1.1 q.1.1.2.1 q.1.2.2)) :=
    isPolyTime_pair (combineP qAcc (isPolyTime_comp qCur isPolyTime_singleton) isPolyTime_append)
      (isPolyTime_comp
        (f := fun q : Q => (q.1.1.1, (q.1.1.2.1, q.1.2.2)))
        (g := fun p : Bits × (Bits × Bits) => gfMulBitsCtx p.1 p.2.1 p.2.2)
        (isPolyTime_pair qU (isPolyTime_pair qAv qCur)) isPolyTime_gfMulBitsCtx)
  let Pbound : Polynomial ℕ := Polynomial.C 400 * (Polynomial.X + Polynomial.C 2) ^ 2
  have hBound : ∀ (a : A) (done rem : List ℕ),
      (bitEncode (done.foldl (fun st _ => (st.1 ++ [st.2], gfMulBitsCtx a.1 a.2.1 st.2))
        ([], gfMulBitsCtx a.1 a.2.1 (gfMulBitsCtx a.1 a.2.1 a.2.2)))).length ≤
        Pbound.eval (bitEncode (a, done ++ rem)).length := by
    intro a done rem
    have hInv : ∀ (d : List ℕ),
        let st := d.foldl (fun st _ => (st.1 ++ [st.2], gfMulBitsCtx a.1 a.2.1 st.2))
          ([], gfMulBitsCtx a.1 a.2.1 (gfMulBitsCtx a.1 a.2.1 a.2.2))
        st.1.length = d.length ∧ (∀ c ∈ st.1, c.length ≤ a.1.length * 31) ∧ st.2.length ≤ a.1.length * 31 := by
      intro d
      induction d using List.reverseRecOn with
      | nil => exact ⟨rfl, fun _ hc => by simp at hc, gfMulBitsCtx_length_le _ _ _⟩
      | append_singleton pref _ ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨by simp [ih.1], ?_, gfMulBitsCtx_length_le _ _ _⟩
        intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact ih.2.1 c hc
        · exact ih.2.2
    set st := done.foldl (fun st _ => (st.1 ++ [st.2], gfMulBitsCtx a.1 a.2.1 st.2))
      ([], gfMulBitsCtx a.1 a.2.1 (gfMulBitsCtx a.1 a.2.1 a.2.2))
    have hI := hInv done
    change st.1.length = done.length ∧ (∀ c ∈ st.1, c.length ≤ a.1.length * 31) ∧ st.2.length ≤ a.1.length * 31 at hI
    have hListB : (bitEncode st.1).length ≤ (2 * (3 * (a.1.length * 31)) + 1) * done.length := by
      rw [← hI.1]
      exact bitEncode_list_bound st.1 (3 * (a.1.length * 31)) fun c hc => by
        rw [FPBridge.bitEncode_listBool_len]; have := hI.2.1 c hc; omega
    have huL : a.1.length ≤ (bitEncode (a, done ++ rem)).length := by
      rcases a with ⟨u0, av0, xv0⟩
      dsimp only
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len]; omega
    have hdoneL : done.length ≤ (bitEncode (a, done ++ rem)).length := by
      have hdl : ∀ d : List ℕ, d.length ≤ (bitEncode d).length := fun d => by
        induction d with
        | nil => simp
        | cons x xs ihx =>
          rw [bitEncode_list_cons, List.length_append, length_delimit, List.length_cons]; omega
      have hdl' := hdl done
      rw [FPBridge.bitEncode_pair_len, bitEncode_list_append, List.length_append]; omega
    have hbit : (bitEncode st).length = 2 * (bitEncode st.1).length + 1 + 3 * st.2.length := by
      rw [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len]
    have hev : Pbound.eval (bitEncode (a, done ++ rem)).length =
        400 * ((bitEncode (a, done ++ rem)).length + 2) ^ 2 := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (a, done ++ rem)).length
    rw [hbit, hev]
    nlinarith
  have hFold := isPolyTime_foldlCtx hInit hStep Pbound hBound
  have hD : IsPolyTime (fun a : A => a.1.length / fieldM (rParam a.1.length) + 1) :=
    combineP (combineP (isPolyTime_comp hU isPolyTime_listLength)
      (isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => fieldM (rParam u.length)) hU isPolyTime_fieldM_u)
      isPolyTime_divNat)
      (isPolyTime_const 1) isPolyTime_addNat
  have hRange : IsPolyTime (fun a : A => (List.range (a.1.length + 1)).take (a.1.length / fieldM (rParam a.1.length) + 1)) :=
    combineP hD (isPolyTime_comp hU isPolyTime_listRangeSucc) isPolyTime_take
  have hBlocks : IsPolyTime (fun a : A =>
      (((List.range (a.1.length + 1)).take (a.1.length / fieldM (rParam a.1.length) + 1)).foldl
        (fun st _ => (st.1 ++ [st.2], gfMulBitsCtx a.1 a.2.1 st.2))
        ([], gfMulBitsCtx a.1 a.2.1 (gfMulBitsCtx a.1 a.2.1 a.2.2))).1) :=
    isPolyTime_comp (combineP isPolyTime_id hRange hFold) isPolyTime_fst
  exact combineP (isPolyTime_comp hU isPolyTime_listLength)
    (isPolyTime_comp hBlocks isPolyTime_flatten) isPolyTime_take

def matVecBitsCtx (u B xv : Bits) : Bits :=
  let r := rParam u.length
  let m := fieldM r
  ((List.range u.length).take (r - m)).map (fun j => dotBits ((B.drop (j * m)).take m) xv)

lemma matVecBitsCtx_eq (u B xv : Bits) :
    matVecBitsCtx u B xv = matVecBits (rParam u.length - fieldM (rParam u.length)) (fieldM (rParam u.length)) B xv := by
  have hle : rParam u.length - fieldM (rParam u.length) ≤ u.length := le_trans (Nat.sub_le _ _) (rParam_le u.length)
  have htk : (List.range u.length).take (rParam u.length - fieldM (rParam u.length)) =
      List.range (rParam u.length - fieldM (rParam u.length)) := by
    apply List.ext_getElem <;> simp [hle]
  unfold matVecBitsCtx matVecBits
  dsimp only
  rw [htk]

lemma isPolyTime_matVecBitsCtx :
    IsPolyTime (fun p : Bits × (Bits × Bits) => matVecBitsCtx p.1 p.2.1 p.2.2) := by
  let A := Bits × (Bits × Bits)
  have hU : IsPolyTime (fun a : A => a.1) := isPolyTime_fst
  have hR : IsPolyTime (fun a : A => rParam a.1.length) :=
    isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => rParam u.length) hU isPolyTime_rParam
  have hM : IsPolyTime (fun a : A => fieldM (rParam a.1.length)) :=
    isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => fieldM (rParam u.length)) hU isPolyTime_fieldM_u
  have hRange : IsPolyTime (fun a : A => (List.range a.1.length).take (rParam a.1.length - fieldM (rParam a.1.length))) :=
    combineP (combineP hR hM isPolyTime_subNat) (isPolyTime_comp hU isPolyTime_listIndices) isPolyTime_take
  exact isPolyTime_mapCtx hRange
    (combineP
      (combineP (isPolyTime_comp isPolyTime_fst hM)
        (combineP (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst hM) isPolyTime_mulNat)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst) isPolyTime_drop)
        isPolyTime_take)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_dotBits)

def linMapBitsCtx (u av B iv : Bits) : Bits :=
  let m := fieldM (rParam u.length)
  let uv := iv.take m
  let wv := iv.drop m
  uv ++ wv ++ gfMulBitsCtx u av uv ++ matVecBitsCtx u B uv ++ gfTailBitsCtx u av uv

lemma linMapBitsCtx_eq {u : Bits} (hr : 22 ≤ rParam u.length) (av B iv : Bits) :
    linMapBitsCtx u av B iv = linMapBits u.length av B iv := by
  unfold linMapBitsCtx linMapBits
  dsimp only
  rw [gfMulBitsCtx_eq hr, matVecBitsCtx_eq, gfTailBitsCtx_eq hr]

lemma isPolyTime_linMapBitsCtx :
    IsPolyTime (fun p : (Bits × Bits) × (Bits × Bits) => linMapBitsCtx p.1.1 p.1.2 p.2.1 p.2.2) := by
  let A := (Bits × Bits) × (Bits × Bits)
  have hU : IsPolyTime (fun a : A => a.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hAv : IsPolyTime (fun a : A => a.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hB : IsPolyTime (fun a : A => a.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hIv : IsPolyTime (fun a : A => a.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hM : IsPolyTime (fun a : A => fieldM (rParam a.1.1.length)) :=
    isPolyTime_comp (f := fun a : A => a.1.1) (g := fun u : Bits => fieldM (rParam u.length)) hU isPolyTime_fieldM_u
  have hUv : IsPolyTime (fun a : A => a.2.2.take (fieldM (rParam a.1.1.length))) := combineP hM hIv isPolyTime_take
  have hWv : IsPolyTime (fun a : A => a.2.2.drop (fieldM (rParam a.1.1.length))) := combineP hM hIv isPolyTime_drop
  have hP := isPolyTime_comp (isPolyTime_pair hU (isPolyTime_pair hAv hUv)) isPolyTime_gfMulBitsCtx
  have hQ := isPolyTime_comp (isPolyTime_pair hU (isPolyTime_pair hB hUv)) isPolyTime_matVecBitsCtx
  have hT := isPolyTime_comp (isPolyTime_pair hU (isPolyTime_pair hAv hUv)) isPolyTime_gfTailBitsCtx
  exact combineP (combineP (combineP (combineP hUv hWv isPolyTime_append) hP isPolyTime_append) hQ isPolyTime_append)
    hT isPolyTime_append

def samplerDecBitsCtx (u x y : Bits) : Bits :=
  let r := rParam u.length
  let m := fieldM r
  let diff := xorBits x y
  let du := diff.take m
  let dp := (diff.drop r).take m
  let dt := diff.drop (2 * r)
  let zeroM := ((List.range u.length).take m).map (fun _ => false)
  if decide (du = zeroM) then dt
  else
    let av := gfMulBitsCtx u dp (gfInvBitsCtx u du)
    xorBits dt (gfTailBitsCtx u av du)

lemma samplerDecBitsCtx_eq {u : Bits} (hr : 22 ≤ rParam u.length) (x y : Bits) :
    samplerDecBitsCtx u x y = samplerDecBits u.length x y := by
  have hmle : fieldM (rParam u.length) ≤ u.length := le_trans (fieldM_bounds hr).1 (rParam_le u.length)
  have hzero : ((List.range u.length).take (fieldM (rParam u.length))).map (fun _ => false) =
      List.replicate (fieldM (rParam u.length)) false := by
    apply List.ext_getElem <;> simp [hmle]
  unfold samplerDecBitsCtx samplerDecBits
  dsimp only
  rw [hzero, gfInvBitsCtx_eq hr, gfMulBitsCtx_eq hr, gfTailBitsCtx_eq hr]

lemma isPolyTime_samplerDecBitsCtx :
    IsPolyTime (fun p : Bits × (Bits × Bits) => samplerDecBitsCtx p.1 p.2.1 p.2.2) := by
  let A := Bits × (Bits × Bits)
  have hU : IsPolyTime (fun a : A => a.1) := isPolyTime_fst
  have hX : IsPolyTime (fun a : A => a.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hY : IsPolyTime (fun a : A => a.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hR : IsPolyTime (fun a : A => rParam a.1.length) :=
    isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => rParam u.length) hU isPolyTime_rParam
  have hM : IsPolyTime (fun a : A => fieldM (rParam a.1.length)) :=
    isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => fieldM (rParam u.length)) hU isPolyTime_fieldM_u
  have hDiff : IsPolyTime (fun a : A => xorBits a.2.1 a.2.2) := combineP hX hY isPolyTime_xorBits
  have hDu : IsPolyTime (fun a : A => (xorBits a.2.1 a.2.2).take (fieldM (rParam a.1.length))) :=
    combineP hM hDiff isPolyTime_take
  have hDp : IsPolyTime (fun a : A => ((xorBits a.2.1 a.2.2).drop (rParam a.1.length)).take (fieldM (rParam a.1.length))) :=
    combineP hM (combineP hR hDiff isPolyTime_drop) isPolyTime_take
  have hDt : IsPolyTime (fun a : A => (xorBits a.2.1 a.2.2).drop (2 * rParam a.1.length)) :=
    combineP (combineP (isPolyTime_const 2) hR isPolyTime_mulNat) hDiff isPolyTime_drop
  have hZeroM : IsPolyTime (fun a : A => ((List.range a.1.length).take (fieldM (rParam a.1.length))).map (fun _ => false)) :=
    isPolyTime_comp (combineP hM (isPolyTime_comp hU isPolyTime_listIndices) isPolyTime_take)
      (isPolyTime_map (isPolyTime_const false))
  have hInv : IsPolyTime (fun a : A => gfInvBitsCtx a.1 ((xorBits a.2.1 a.2.2).take (fieldM (rParam a.1.length)))) :=
    isPolyTime_comp (isPolyTime_pair hU hDu) isPolyTime_gfInvBitsCtx
  have hAv : IsPolyTime (fun a : A => gfMulBitsCtx a.1 (((xorBits a.2.1 a.2.2).drop (rParam a.1.length)).take (fieldM (rParam a.1.length)))
      (gfInvBitsCtx a.1 ((xorBits a.2.1 a.2.2).take (fieldM (rParam a.1.length))))) :=
    isPolyTime_comp
      (f := fun a : A => (a.1, ((((xorBits a.2.1 a.2.2).drop (rParam a.1.length)).take (fieldM (rParam a.1.length))),
        gfInvBitsCtx a.1 ((xorBits a.2.1 a.2.2).take (fieldM (rParam a.1.length))))))
      (g := fun p : Bits × (Bits × Bits) => gfMulBitsCtx p.1 p.2.1 p.2.2)
      (isPolyTime_pair hU (isPolyTime_pair hDp hInv)) isPolyTime_gfMulBitsCtx
  have hTail : IsPolyTime (fun a : A => gfTailBitsCtx a.1 (gfMulBitsCtx a.1 (((xorBits a.2.1 a.2.2).drop (rParam a.1.length)).take (fieldM (rParam a.1.length)))
      (gfInvBitsCtx a.1 ((xorBits a.2.1 a.2.2).take (fieldM (rParam a.1.length)))))
      ((xorBits a.2.1 a.2.2).take (fieldM (rParam a.1.length)))) :=
    isPolyTime_comp
      (f := fun a : A => (a.1, (gfMulBitsCtx a.1 (((xorBits a.2.1 a.2.2).drop (rParam a.1.length)).take (fieldM (rParam a.1.length)))
        (gfInvBitsCtx a.1 ((xorBits a.2.1 a.2.2).take (fieldM (rParam a.1.length)))),
        ((xorBits a.2.1 a.2.2).take (fieldM (rParam a.1.length))))))
      (g := fun p : Bits × (Bits × Bits) => gfTailBitsCtx p.1 p.2.1 p.2.2)
      (isPolyTime_pair hU (isPolyTime_pair hAv hDu)) isPolyTime_gfTailBitsCtx
  exact isPolyTime_ite (combineP hDu hZeroM isPolyTime_eqListBool) hDt
    (combineP hDt hTail isPolyTime_xorBits)

/-! ### 5E. Concrete Encoder `nmcEncoder` and Decoder `nmcDecode` -/

def nmcEncode (pT : Bits → Bits) (m c : Bits) : Bits × Bits :=
  let k := m.length
  let r := rParam k
  let b := bParam k
  let sLen := k + 2 * r
  let shiftM := List.replicate (2 * r) false ++ m
  let pairXY : Bits × Bits :=
    if decide (r < 66) then
      let x := c.take sLen
      let y := xorBits x shiftM
      (x, y)
    else
      let zw := zWidth k
      let z := c.take zw
      let i := (c.drop zw).take r
      let j := (c.drop (zw + r)).take r
      let v := z.take sLen
      let av := (z.drop sLen).take (fieldM r)
      let B := z.drop (sLen + fieldM r)
      let x := xorBits v (linMapBits k av B i)
      let y := xorBits (xorBits v (linMapBits k av B j)) shiftM
      (x, y)
  let t := pT (pack [ones k, pairXY.1, pairXY.2])
  (pairXY.1 ++ t, pairXY.2 ++ List.replicate b false)

def nmcEncoder (pT : Bits → Bits) : CoinsEncoder :=
  ⟨7, 2, nmcEncode pT⟩

def nmcEncodeXYCtx (m c : Bits) : Bits × Bits :=
  let k := m.length
  let r := rParam k
  let sLen := k + 2 * r
  let shiftM := repBits m (2 * r) false ++ m
  if decide (r < 66) then
    let x := c.take sLen
    (x, xorBits x shiftM)
  else
    let zw := zWidth k
    let z := c.take zw
    let i := (c.drop zw).take r
    let j := (c.drop (zw + r)).take r
    let v := z.take sLen
    let av := (z.drop sLen).take (fieldM r)
    let B := z.drop (sLen + fieldM r)
    (xorBits v (linMapBitsCtx m av B i), xorBits (xorBits v (linMapBitsCtx m av B j)) shiftM)

def nmcEncodePacked (pT : Bits → Bits) (inp : Bits) : Bits :=
  let (m, rest) := unpackOne inp
  let (c, _) := unpackOne rest
  let pairXY := nmcEncodeXYCtx m c
  let t := pT (pack3 (m.map (fun _ => true)) pairXY.1 pairXY.2)
  pack2 (pairXY.1 ++ t) (pairXY.2 ++ repBits m (bParam m.length) false)

lemma nmcEncodePacked_spec (pT : Bits → Bits) (m c : Bits) :
    nmcEncodePacked pT (pack [m, c]) = pack [(nmcEncode pT m c).1, (nmcEncode pT m c).2] := by
  unfold nmcEncodePacked
  rw [unpackOne_pack_cons]; dsimp only
  rw [unpackOne_pack_cons]; dsimp only
  have h2r : 2 * rParam m.length ≤ (m.length + 2) ^ 2 := by
    have := rParam_le m.length; nlinarith
  have hb : bParam m.length ≤ (m.length + 2) ^ 2 := by
    unfold bParam; have := Nat.log_le_self 2 m.length
    have : (Nat.log 2 m.length) ^ 2 ≤ m.length ^ 2 := Nat.pow_le_pow_left this 2
    nlinarith
  have hXY : nmcEncodeXYCtx m c =
      (if decide (rParam m.length < 66) then
        (c.take (m.length + 2 * rParam m.length),
         xorBits (c.take (m.length + 2 * rParam m.length)) (List.replicate (2 * rParam m.length) false ++ m))
      else
        let zw := zWidth m.length
        let z := c.take zw
        let i := (c.drop zw).take (rParam m.length)
        let j := (c.drop (zw + rParam m.length)).take (rParam m.length)
        let sLen := m.length + 2 * rParam m.length
        let v := z.take sLen
        let av := (z.drop sLen).take (fieldM (rParam m.length))
        let B := z.drop (sLen + fieldM (rParam m.length))
        (xorBits v (linMapBits m.length av B i),
         xorBits (xorBits v (linMapBits m.length av B j)) (List.replicate (2 * rParam m.length) false ++ m))) := by
    unfold nmcEncodeXYCtx
    dsimp only
    rw [repBits_eq h2r]
    by_cases hr : rParam m.length < 66
    · rw [if_pos (decide_eq_true hr), if_pos (decide_eq_true hr)]
    · rw [if_neg (by simp [hr]), if_neg (by simp [hr])]
      have hr22 : 22 ≤ rParam m.length := by omega
      simp only [linMapBitsCtx_eq hr22]
  rw [hXY, repBits_eq hb, pack2_eq, pack3_eq, ← ones_eq_map]
  rfl

lemma isPolyTime_nmcEncodeXYCtx : IsPolyTime (fun p : Bits × Bits => nmcEncodeXYCtx p.1 p.2) := by
  let A := Bits × Bits
  have hM : IsPolyTime (fun a : A => a.1) := isPolyTime_fst
  have hC : IsPolyTime (fun a : A => a.2) := isPolyTime_snd
  have hR : IsPolyTime (fun a : A => rParam a.1.length) :=
    isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => rParam u.length) hM isPolyTime_rParam
  have hFM : IsPolyTime (fun a : A => fieldM (rParam a.1.length)) :=
    isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => fieldM (rParam u.length)) hM isPolyTime_fieldM_u
  have hSlen : IsPolyTime (fun a : A => a.1.length + 2 * rParam a.1.length) :=
    combineP (isPolyTime_comp hM isPolyTime_listLength)
      (combineP (isPolyTime_const 2) hR isPolyTime_mulNat) isPolyTime_addNat
  have hShift : IsPolyTime (fun a : A => repBits a.1 (2 * rParam a.1.length) false ++ a.1) :=
    combineP (isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hM (combineP (isPolyTime_const 2) hR isPolyTime_mulNat))
        (isPolyTime_const false)) isPolyTime_repBits) hM isPolyTime_append
  have hBr1 : IsPolyTime (fun a : A =>
      let x := a.2.take (a.1.length + 2 * rParam a.1.length)
      (x, xorBits x (repBits a.1 (2 * rParam a.1.length) false ++ a.1))) :=
    isPolyTime_pair (combineP hSlen hC isPolyTime_take)
      (combineP (combineP hSlen hC isPolyTime_take) hShift isPolyTime_xorBits)
  have hZW : IsPolyTime (fun a : A => zWidth a.1.length) :=
    isPolyTime_comp (f := fun a : A => a.1) (g := fun u : Bits => zWidth u.length) hM isPolyTime_zWidth_u
  have hZ : IsPolyTime (fun a : A => a.2.take (zWidth a.1.length)) := combineP hZW hC isPolyTime_take
  have hI : IsPolyTime (fun a : A => (a.2.drop (zWidth a.1.length)).take (rParam a.1.length)) :=
    combineP hR (combineP hZW hC isPolyTime_drop) isPolyTime_take
  have hJ : IsPolyTime (fun a : A => (a.2.drop (zWidth a.1.length + rParam a.1.length)).take (rParam a.1.length)) :=
    combineP hR (combineP (combineP hZW hR isPolyTime_addNat) hC isPolyTime_drop) isPolyTime_take
  have hV : IsPolyTime (fun a : A => (a.2.take (zWidth a.1.length)).take (a.1.length + 2 * rParam a.1.length)) :=
    combineP hSlen hZ isPolyTime_take
  have hAv : IsPolyTime (fun a : A => ((a.2.take (zWidth a.1.length)).drop (a.1.length + 2 * rParam a.1.length)).take (fieldM (rParam a.1.length))) :=
    combineP hFM (combineP hSlen hZ isPolyTime_drop) isPolyTime_take
  have hB : IsPolyTime (fun a : A => (a.2.take (zWidth a.1.length)).drop (a.1.length + 2 * rParam a.1.length + fieldM (rParam a.1.length))) :=
    combineP (combineP hSlen hFM isPolyTime_addNat) hZ isPolyTime_drop
  have hLx := isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hM hAv) (isPolyTime_pair hB hI)) isPolyTime_linMapBitsCtx
  have hLy := isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hM hAv) (isPolyTime_pair hB hJ)) isPolyTime_linMapBitsCtx
  have hBr2 := isPolyTime_pair (combineP hV hLx isPolyTime_xorBits)
    (combineP (combineP hV hLy isPolyTime_xorBits) hShift isPolyTime_xorBits)
  exact isPolyTime_ite (combineP hR (isPolyTime_const 66) isPolyTime_ltNat) hBr1 hBr2

lemma efficientEncoder_nmcEncoder {pT : Bits → Bits} (hpT : polyTime pT) :
    efficientEncoder (nmcEncoder pT) := by
  have hpT' : IsPolyTime pT := isPolyTime_of_polyTime hpT
  refine ⟨nmcEncodePacked pT, polyTime_of_isPolyTime ?_, fun m c _ => nmcEncodePacked_spec pT m c⟩
  have hUn1 : IsPolyTime (fun inp : Bits => (unpackOne inp).1) := isPolyTime_comp isPolyTime_unpackOne isPolyTime_fst
  have hUn2 : IsPolyTime (fun inp : Bits => (unpackOne (unpackOne inp).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_unpackOne isPolyTime_snd) isPolyTime_unpackOne) isPolyTime_fst
  have hXY : IsPolyTime (fun inp : Bits => nmcEncodeXYCtx (unpackOne inp).1 (unpackOne (unpackOne inp).2).1) :=
    combineP hUn1 hUn2 isPolyTime_nmcEncodeXYCtx
  have hX := isPolyTime_comp hXY isPolyTime_fst
  have hY := isPolyTime_comp hXY isPolyTime_snd
  have hT : IsPolyTime (fun inp : Bits => pT (pack3 ((unpackOne inp).1.map (fun _ => true))
      (nmcEncodeXYCtx (unpackOne inp).1 (unpackOne (unpackOne inp).2).1).1
      (nmcEncodeXYCtx (unpackOne inp).1 (unpackOne (unpackOne inp).2).1).2)) :=
    isPolyTime_comp
      (isPolyTime_comp (isPolyTime_pair (isPolyTime_pair (isPolyTime_comp hUn1 (isPolyTime_map (isPolyTime_const true))) hX) hY)
        isPolyTime_pack3) hpT'
  have hPad : IsPolyTime (fun inp : Bits => repBits (unpackOne inp).1 (bParam (unpackOne inp).1.length) false) :=
    isPolyTime_comp (f := fun inp : Bits => (((unpackOne inp).1, bParam (unpackOne inp).1.length), false))
      (g := fun p : (Bits × ℕ) × Bool => repBits p.1.1 p.1.2 p.2)
      (isPolyTime_pair (isPolyTime_pair hUn1
        (isPolyTime_comp (f := fun inp : Bits => (unpackOne inp).1) (g := fun u : Bits => bParam u.length)
          hUn1 isPolyTime_bParam))
        (isPolyTime_const false)) isPolyTime_repBits
  exact combineP (combineP hX hT isPolyTime_append) (combineP hY hPad isPolyTime_append) isPolyTime_pack2

def nmcDecode (pT : Bits → Bits) (inp : Bits) : Bits :=
  let p1 := unpackOne inp
  let u := p1.1
  let p2 := unpackOne p1.2
  let l := p2.1
  let rv := (unpackOne p2.2).1
  let k := u.length
  let r := rParam k
  let w := wParam k
  let sLen := k + 2 * r
  if decide (l.length = w) && decide (rv.length = w) then
    let x := l.take sLen
    let t := l.drop sLen
    let y := rv.take sLen
    let tag := pT (pack3 (u.map (fun _ => true)) x y)
    if decide (tag = t) then
      if decide (r < 66) then
        true :: xorBits (x.drop (2 * r)) (y.drop (2 * r))
      else
        true :: samplerDecBitsCtx u x y
    else []
  else []

lemma polyTime_nmcDecode {pT : Bits → Bits} (hpT : polyTime pT) :
    polyTime (nmcDecode pT) := by
  have hpT' : IsPolyTime pT := isPolyTime_of_polyTime hpT
  apply polyTime_of_isPolyTime
  have hU : IsPolyTime (fun inp : Bits => (unpackOne inp).1) := isPolyTime_comp isPolyTime_unpackOne isPolyTime_fst
  have hR1 : IsPolyTime (fun inp : Bits => (unpackOne inp).2) := isPolyTime_comp isPolyTime_unpackOne isPolyTime_snd
  have hL : IsPolyTime (fun inp : Bits => (unpackOne (unpackOne inp).2).1) :=
    isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_unpackOne) isPolyTime_fst
  have hRv : IsPolyTime (fun inp : Bits => (unpackOne (unpackOne (unpackOne inp).2).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_unpackOne) isPolyTime_snd)
      isPolyTime_unpackOne) isPolyTime_fst
  have hR : IsPolyTime (fun inp : Bits => rParam (unpackOne inp).1.length) :=
    isPolyTime_comp (f := fun inp : Bits => (unpackOne inp).1) (g := fun u : Bits => rParam u.length) hU isPolyTime_rParam
  have hW : IsPolyTime (fun inp : Bits => wParam (unpackOne inp).1.length) :=
    isPolyTime_comp (f := fun inp : Bits => (unpackOne inp).1) (g := fun u : Bits => wParam u.length) hU isPolyTime_wParam
  have hSlen : IsPolyTime (fun inp : Bits => (unpackOne inp).1.length + 2 * rParam (unpackOne inp).1.length) :=
    combineP (isPolyTime_comp hU isPolyTime_listLength)
      (combineP (isPolyTime_const 2) hR isPolyTime_mulNat) isPolyTime_addNat
  have hCondLen : IsPolyTime (fun inp : Bits =>
      decide ((unpackOne (unpackOne inp).2).1.length = wParam (unpackOne inp).1.length) &&
      decide ((unpackOne (unpackOne (unpackOne inp).2).2).1.length = wParam (unpackOne inp).1.length)) :=
    combineP (combineP (isPolyTime_comp hL isPolyTime_listLength) hW isPolyTime_eqNat)
      (combineP (isPolyTime_comp hRv isPolyTime_listLength) hW isPolyTime_eqNat) isPolyTime_and
  have hX := combineP hSlen hL isPolyTime_take
  have hT := combineP hSlen hL isPolyTime_drop
  have hY := combineP hSlen hRv isPolyTime_take
  have hTag := isPolyTime_comp
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_pair (isPolyTime_comp hU (isPolyTime_map (isPolyTime_const true))) hX) hY)
      isPolyTime_pack3) hpT'
  have h2R := combineP (isPolyTime_const 2) hR isPolyTime_mulNat
  have hSmall := combineP (isPolyTime_const true)
    (combineP (combineP h2R hX isPolyTime_drop) (combineP h2R hY isPolyTime_drop) isPolyTime_xorBits) isPolyTime_cons
  have hLarge := combineP (isPolyTime_const true)
    (isPolyTime_comp (isPolyTime_pair hU (isPolyTime_pair hX hY)) isPolyTime_samplerDecBitsCtx) isPolyTime_cons
  exact isPolyTime_ite hCondLen
    (isPolyTime_ite (combineP hTag hT isPolyTime_eqListBool)
      (isPolyTime_ite (combineP hR (isPolyTime_const 66) isPolyTime_ltNat) hSmall hLarge)
      (isPolyTime_const []))
    (isPolyTime_const [])

end OMA.NMC7454H2.Poly


/-! ## Part 6: Assembly of `exactCode`, Expectation Transfer, and `OMA.solution` -/

namespace OMA.NMC7454H2.Main

open Finset
open scoped BigOperators
open Classical
open OMA.S_tcs500_7454_efficient_split_state_non_malleable_code
open OMA.NMC7454H2.FPBridge
open OMA.NMC7454H2.GF
open OMA.NMC7454H2.Fourier
open OMA.NMC7454H2.Poly

lemma budget_nmcEncoder_ge_small (pT : Bits → Bits) (k : ℕ) :
    k + 2 * rParam k ≤ budget (nmcEncoder pT) k := by
  dsimp only [budget, nmcEncoder]
  have hr : rParam k ≤ k := rParam_le k
  nlinarith

lemma budget_nmcEncoder_ge_large (pT : Bits → Bits) {k : ℕ} (hr : 22 ≤ rParam k) :
    zWidth k + 2 * rParam k ≤ budget (nmcEncoder pT) k := by
  dsimp only [budget, nmcEncoder, zWidth]
  have hrk : rParam k ≤ k := rParam_le k
  have hmr : fieldM (rParam k) ≤ rParam k := (fieldM_bounds hr).1
  have hmul : (rParam k - fieldM (rParam k)) * fieldM (rParam k) ≤ k * k :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

lemma samplerDecBits_length {k : ℕ} (hr : 22 ≤ rParam k) {x y : Bits}
    (hx : x.length = k + 2 * rParam k) (hy : y.length = k + 2 * rParam k) :
    (samplerDecBits k x y).length = k := by
  let r := rParam k
  let q := fieldQ r
  let a := fieldA r
  let s := fieldS r
  let m := fieldM r
  obtain ⟨hS, _, _⟩ := pickAPow3_spec hr
  have hmr : m ≤ r := (fieldM_bounds hr).1
  have hq : q ∈ qList := fieldQ_mem r
  have hq1 : 1 ≤ q := qList_ge_one hq
  have hmeq : m = q * (2 * 3 ^ a) := by dsimp only [m, fieldM]; rw [hS]
  have hdiffL : (xorBits x y).length = k + 2 * r := xorBits_length_eq hx hy
  have hduL : ((xorBits x y).take m).length = m := by simp [hdiffL]; omega
  have hdpL : (((xorBits x y).drop r).take m).length = m := by simp [hdiffL]; omega
  have hdtL : ((xorBits x y).drop (2 * r)).length = k := by simp [hdiffL]
  unfold samplerDecBits
  dsimp only
  split_ifs
  · exact hdtL
  · have hinvL : (gfInvBits q s ((xorBits x y).take m)).length = m := by
      rw [show s = 3 ^ a from hS, hmeq]
      exact (gfInvBits_spec hq (by rw [← hmeq]; exact hduL)).1
    have havL : (gfMulBits q s (((xorBits x y).drop r).take m) (gfInvBits q s ((xorBits x y).take m))).length = m :=
      gfMulBits_length hq1 hdpL
    have htailL : (gfTailBits q s k (gfMulBits q s (((xorBits x y).drop r).take m)
        (gfInvBits q s ((xorBits x y).take m))) ((xorBits x y).take m)).length = k := by
      rw [show s = 3 ^ a from hS]
      exact gfTailBits_length hq k (by rw [← hmeq, ← hS]; exact havL) (by rw [← hmeq]; exact hduL)
    exact xorBits_length_eq hdtL htailL

def splitP (k : ℕ) (l : Bits) : Block (k + 2 * rParam k) × Block (bParam k) :=
  (bitsToBlock (k + 2 * rParam k) (l.take (k + 2 * rParam k)),
   bitsToBlock (bParam k) (l.drop (k + 2 * rParam k)))

def splitQ (k : ℕ) (rv : Bits) : Block (k + 2 * rParam k) :=
  bitsToBlock (k + 2 * rParam k) (rv.take (k + 2 * rParam k))

lemma nmcDecode_pack_eval
    {T : ∀ k, Block (k + 2 * rParam k) → Block (k + 2 * rParam k) → Block (bParam k)}
    {pT : Bits → Bits}
    (hpT : ∀ k x y, pT (pack [ones k, List.ofFn x, List.ofFn y]) = List.ofFn (T k x y))
    (k : ℕ) {l rv : Bits} (hl : l.length = wParam k) (hrv : rv.length = wParam k) :
    nmcDecode pT (pack [ones k, l, rv]) =
      if T k (splitP k l).1 (splitQ k rv) = (splitP k l).2 then
        if rParam k < 66 then
          true :: xorBits ((l.take (k + 2 * rParam k)).drop (2 * rParam k))
            ((rv.take (k + 2 * rParam k)).drop (2 * rParam k))
        else
          true :: samplerDecBits k (l.take (k + 2 * rParam k)) (rv.take (k + 2 * rParam k))
      else [] := by
  unfold nmcDecode
  rw [unpackOne_pack_cons]; dsimp only
  rw [unpackOne_pack_cons]; dsimp only
  rw [unpackOne_pack_cons]; dsimp only
  have honesL : (ones k).length = k := List.length_replicate
  have honesMap : (ones k).map (fun _ => true) = ones k := by
    rw [← ones_eq_map, honesL]
  rw [honesL, honesMap, pack3_eq]
  have hcond : (decide (l.length = wParam k) && decide (rv.length = wParam k)) = true := by
    simp [hl, hrv]
  rw [hcond, if_pos rfl]
  have hxL : (l.take (k + 2 * rParam k)).length = k + 2 * rParam k := by
    simp only [List.length_take, hl, wParam]; omega
  have htL : (l.drop (k + 2 * rParam k)).length = bParam k := by
    simp only [List.length_drop, hl, wParam]; omega
  have hyL : (rv.take (k + 2 * rParam k)).length = k + 2 * rParam k := by
    simp only [List.length_take, hrv, wParam]; omega
  have hofX : List.ofFn (splitP k l).1 = l.take (k + 2 * rParam k) := ofFn_bitsToBlock hxL
  have hofT : List.ofFn (splitP k l).2 = l.drop (k + 2 * rParam k) := ofFn_bitsToBlock htL
  have hofY : List.ofFn (splitQ k rv) = rv.take (k + 2 * rParam k) := ofFn_bitsToBlock hyL
  rw [← hofX, ← hofY, hpT k (splitP k l).1 (splitQ k rv), ← hofT]
  have htagIff : (List.ofFn (T k (splitP k l).1 (splitQ k rv)) = List.ofFn (splitP k l).2) ↔
      (T k (splitP k l).1 (splitQ k rv) = (splitP k l).2) :=
    ⟨fun h => List.ofFn_injective h, fun h => congrArg List.ofFn h⟩
  by_cases htag : T k (splitP k l).1 (splitQ k rv) = (splitP k l).2
  · rw [if_pos (decide_eq_true (htagIff.mpr htag)), if_pos htag]
    by_cases hr66 : rParam k < 66
    · rw [if_pos (decide_eq_true hr66), if_pos hr66, hofX, hofY]
    · rw [if_neg (by simp [hr66]), if_neg hr66, hofX, hofY]
      have hr22 : 22 ≤ rParam (ones k).length := by rw [honesL]; omega
      rw [samplerDecBitsCtx_eq hr22, honesL]
  · rw [if_neg (by simp [htagIff, htag]), if_neg htag]

lemma exactCode_nmcEncoder
    {T : ∀ k, Block (k + 2 * rParam k) → Block (k + 2 * rParam k) → Block (bParam k)}
    {pT : Bits → Bits}
    (hpT : ∀ k x y, pT (pack [ones k, List.ofFn x, List.ofFn y]) = List.ofFn (T k x y))
    (k : ℕ) :
    exactCode (nmcEncoder pT) (nmcDecode pT) k (wParam k) := by
  constructor
  · -- Decoding any pair of valid codewords produces some `Option (Block k)`
    intro l r
    have hl : (List.ofFn l).length = wParam k := List.length_ofFn
    have hr : (List.ofFn r).length = wParam k := List.length_ofFn
    have hev := nmcDecode_pack_eval hpT k hl hr
    by_cases htag : T k (splitP k (List.ofFn l)).1 (splitQ k (List.ofFn r)) = (splitP k (List.ofFn l)).2
    · by_cases hr66 : rParam k < 66
      · let msgB := xorBits (((List.ofFn l).take (k + 2 * rParam k)).drop (2 * rParam k))
          (((List.ofFn r).take (k + 2 * rParam k)).drop (2 * rParam k))
        have hmsgL : msgB.length = k := by
          have h1 : (((List.ofFn l).take (k + 2 * rParam k)).drop (2 * rParam k)).length = k := by
            rw [List.length_drop, List.length_take, hl]; dsimp only [wParam]; omega
          have h2 : (((List.ofFn r).take (k + 2 * rParam k)).drop (2 * rParam k)).length = k := by
            rw [List.length_drop, List.length_take, hr]; dsimp only [wParam]; omega
          exact xorBits_length_eq h1 h2
        refine ⟨some (bitsToBlock k msgB), ?_⟩
        unfold decodeAs
        dsimp only
        rw [hev, if_pos htag, if_pos hr66, ofFn_bitsToBlock hmsgL]
      · have hr22 : 22 ≤ rParam k := by omega
        let msgB := samplerDecBits k ((List.ofFn l).take (k + 2 * rParam k))
          ((List.ofFn r).take (k + 2 * rParam k))
        have hxL : ((List.ofFn l).take (k + 2 * rParam k)).length = k + 2 * rParam k := by
          rw [List.length_take, hl]; dsimp only [wParam]; omega
        have hyL : ((List.ofFn r).take (k + 2 * rParam k)).length = k + 2 * rParam k := by
          rw [List.length_take, hr]; dsimp only [wParam]; omega
        have hmsgL : msgB.length = k := samplerDecBits_length hr22 hxL hyL
        refine ⟨some (bitsToBlock k msgB), ?_⟩
        unfold decodeAs
        dsimp only
        rw [hev, if_pos htag, if_neg hr66, ofFn_bitsToBlock hmsgL]
    · refine ⟨none, ?_⟩
      unfold decodeAs
      rw [hev, if_neg htag]
  · -- Encoding then decoding recovers `some m` with exact codeword lengths `wParam k`
    intro m coins
    have hmL : (List.ofFn m).length = k := List.length_ofFn
    have hcL : (List.ofFn coins).length = budget (nmcEncoder pT) k := by
      rw [List.length_ofFn, hmL]
    let pairXY : Bits × Bits :=
      if decide (rParam k < 66) then
        let x := (List.ofFn coins).take (k + 2 * rParam k)
        (x, xorBits x (List.replicate (2 * rParam k) false ++ List.ofFn m))
      else
        let zw := zWidth k
        let z := (List.ofFn coins).take zw
        let i := ((List.ofFn coins).drop zw).take (rParam k)
        let j := ((List.ofFn coins).drop (zw + rParam k)).take (rParam k)
        let v := z.take (k + 2 * rParam k)
        let av := (z.drop (k + 2 * rParam k)).take (fieldM (rParam k))
        let B := z.drop ((k + 2 * rParam k) + fieldM (rParam k))
        (xorBits v (linMapBits k av B i),
         xorBits (xorBits v (linMapBits k av B j)) (List.replicate (2 * rParam k) false ++ List.ofFn m))
    have hXY_len_dec : pairXY.1.length = k + 2 * rParam k ∧ pairXY.2.length = k + 2 * rParam k ∧
        (if rParam k < 66 then xorBits (pairXY.1.drop (2 * rParam k)) (pairXY.2.drop (2 * rParam k))
          else samplerDecBits k pairXY.1 pairXY.2) = List.ofFn m := by
      by_cases hr66 : rParam k < 66
      · have hpair : pairXY = ((List.ofFn coins).take (k + 2 * rParam k),
            xorBits ((List.ofFn coins).take (k + 2 * rParam k))
              (List.replicate (2 * rParam k) false ++ List.ofFn m)) := by
          dsimp only [pairXY]; rw [if_pos (decide_eq_true hr66)]
        rw [hpair, if_pos hr66]
        have hbud := budget_nmcEncoder_ge_small pT k
        have hxL : ((List.ofFn coins).take (k + 2 * rParam k)).length = k + 2 * rParam k := by
          simp only [List.length_take, hcL]; omega
        have hshL : (List.replicate (2 * rParam k) false ++ List.ofFn m).length = k + 2 * rParam k := by
          simp [hmL]; omega
        have hyL : (xorBits ((List.ofFn coins).take (k + 2 * rParam k))
            (List.replicate (2 * rParam k) false ++ List.ofFn m)).length = k + 2 * rParam k :=
          xorBits_length_eq hxL hshL
        refine ⟨hxL, hyL, ?_⟩
        rw [xorBits_drop, List.drop_left' (by simp), ← xorBits_assoc, xorBits_self]
        have hxdL : (((List.ofFn coins).take (k + 2 * rParam k)).drop (2 * rParam k)).length = k := by
          simp only [List.length_drop, hxL]; omega
        rw [hxdL]
        have hzl := xorBits_zero_left (a := List.ofFn m)
        rw [hmL] at hzl
        exact hzl
      · have hr22 : 22 ≤ rParam k := by omega
        have hbud := budget_nmcEncoder_ge_large pT hr22
        let zw := zWidth k
        let z := (List.ofFn coins).take zw
        let i := ((List.ofFn coins).drop zw).take (rParam k)
        let j := ((List.ofFn coins).drop (zw + rParam k)).take (rParam k)
        let v := z.take (k + 2 * rParam k)
        let av := (z.drop (k + 2 * rParam k)).take (fieldM (rParam k))
        let B := z.drop ((k + 2 * rParam k) + fieldM (rParam k))
        have hpair : pairXY = (xorBits v (linMapBits k av B i),
            xorBits (xorBits v (linMapBits k av B j))
              (List.replicate (2 * rParam k) false ++ List.ofFn m)) := by
          dsimp only [pairXY]; rw [if_neg (by simp [hr66])]
        rw [hpair, if_neg hr66]
        have hzL : z.length = zWidth k := by simp only [z, zw, List.length_take, hcL]; omega
        have hvL : v.length = k + 2 * rParam k := by simp only [v, List.length_take, hzL]; dsimp only [zWidth]; omega
        have havL : av.length = fieldM (rParam k) := by
          simp only [av, List.length_take, List.length_drop, hzL]; dsimp only [zWidth]; omega
        have hBL : B.length = (rParam k - fieldM (rParam k)) * fieldM (rParam k) := by
          simp only [B, List.length_drop, hzL]; dsimp only [zWidth]; omega
        have hiL : i.length = rParam k := by simp only [i, List.length_take, List.length_drop, hcL]; omega
        have hjL : j.length = rParam k := by simp only [j, List.length_take, List.length_drop, hcL]; omega
        have hLi := linMapBits_length (B := B) hr22 havL hiL
        have hLj := linMapBits_length (B := B) hr22 havL hjL
        have hxL := xorBits_length_eq hvL hLi
        have hshL : (List.replicate (2 * rParam k) false ++ List.ofFn m).length = k + 2 * rParam k := by
          simp [hmL]; omega
        have hyL := xorBits_length_eq (xorBits_length_eq hvL hLj) hshL
        refine ⟨hxL, hyL, ?_⟩
        exact samplerDecBits_correct hr22 hvL havL hBL hiL hjL hmL
    obtain ⟨hxL, hyL, hdecM⟩ := hXY_len_dec
    have henc : (nmcEncoder pT).encode (List.ofFn m) (List.ofFn coins) =
        (pairXY.1 ++ List.ofFn (T k (bitsToBlock (k + 2 * rParam k) pairXY.1)
            (bitsToBlock (k + 2 * rParam k) pairXY.2)),
         pairXY.2 ++ List.replicate (bParam k) false) := by
      have hgen : ∀ (mb cb : Bits), mb.length = k →
          (nmcEncoder pT).encode mb cb =
            (let pxy := if decide (rParam k < 66) then
                let x := cb.take (k + 2 * rParam k)
                (x, xorBits x (List.replicate (2 * rParam k) false ++ mb))
              else
                let zw := zWidth k
                let z := cb.take zw
                let i := (cb.drop zw).take (rParam k)
                let j := (cb.drop (zw + rParam k)).take (rParam k)
                let v := z.take (k + 2 * rParam k)
                let av := (z.drop (k + 2 * rParam k)).take (fieldM (rParam k))
                let B := z.drop ((k + 2 * rParam k) + fieldM (rParam k))
                (xorBits v (linMapBits k av B i),
                 xorBits (xorBits v (linMapBits k av B j)) (List.replicate (2 * rParam k) false ++ mb))
             (pxy.1 ++ pT (pack [ones k, pxy.1, pxy.2]), pxy.2 ++ List.replicate (bParam k) false)) := by
        intro mb cb hmb
        dsimp only [nmcEncoder, nmcEncode]
        rw [hmb]
      rw [hgen (List.ofFn m) (List.ofFn coins) hmL]
      change (pairXY.1 ++ pT (pack [ones k, pairXY.1, pairXY.2]),
        pairXY.2 ++ List.replicate (bParam k) false) = _
      refine Prod.ext (congrArg (pairXY.1 ++ ·) ?_) rfl
      conv_lhs => rw [← ofFn_bitsToBlock hxL, ← ofFn_bitsToBlock hyL]
      exact hpT k _ _
    dsimp only
    rw [henc]
    have hL1 : (pairXY.1 ++ List.ofFn (T k (bitsToBlock (k + 2 * rParam k) pairXY.1)
        (bitsToBlock (k + 2 * rParam k) pairXY.2))).length = wParam k := by
      simp [hxL, wParam]
    have hL2 : (pairXY.2 ++ List.replicate (bParam k) false).length = wParam k := by
      simp [hyL, wParam]
    refine ⟨hL1, hL2, ?_⟩
    unfold decodeAs
    rw [nmcDecode_pack_eval hpT k hL1 hL2]
    have htk1 : (pairXY.1 ++ List.ofFn (T k (bitsToBlock (k + 2 * rParam k) pairXY.1)
        (bitsToBlock (k + 2 * rParam k) pairXY.2))).take (k + 2 * rParam k) = pairXY.1 :=
      List.take_left' hxL
    have hdr1 : (pairXY.1 ++ List.ofFn (T k (bitsToBlock (k + 2 * rParam k) pairXY.1)
        (bitsToBlock (k + 2 * rParam k) pairXY.2))).drop (k + 2 * rParam k) =
        List.ofFn (T k (bitsToBlock (k + 2 * rParam k) pairXY.1)
          (bitsToBlock (k + 2 * rParam k) pairXY.2)) :=
      List.drop_left' hxL
    have htk2 : (pairXY.2 ++ List.replicate (bParam k) false).take (k + 2 * rParam k) = pairXY.2 :=
      List.take_left' hyL
    have htag_eq : T k (splitP k (pairXY.1 ++ List.ofFn (T k (bitsToBlock (k + 2 * rParam k) pairXY.1)
        (bitsToBlock (k + 2 * rParam k) pairXY.2)))).1
        (splitQ k (pairXY.2 ++ List.replicate (bParam k) false)) =
        (splitP k (pairXY.1 ++ List.ofFn (T k (bitsToBlock (k + 2 * rParam k) pairXY.1)
        (bitsToBlock (k + 2 * rParam k) pairXY.2)))).2 := by
      simp only [splitP, splitQ, htk1, hdr1, htk2, bitsToBlock_ofFn]
    rw [if_pos htag_eq, htk1, htk2]
    by_cases hr66 : rParam k < 66
    · rw [if_pos hr66] at hdecM ⊢; rw [hdecM]
    · rw [if_neg hr66] at hdecM ⊢; rw [hdecM]

def coinsSplitEquiv (k : ℕ) (h : zWidth k + 2 * rParam k ≤ 7 * (k + 1) ^ 2) :
    Block (7 * (k + 1) ^ 2) ≃
      Block (zWidth k) × Block (rParam k) × Block (rParam k) ×
        Block (7 * (k + 1) ^ 2 - (zWidth k + 2 * rParam k)) where
  toFun c :=
    (fun t => c ⟨t.val, by have := t.isLt; omega⟩,
     fun t => c ⟨zWidth k + t.val, by have := t.isLt; omega⟩,
     fun t => c ⟨zWidth k + rParam k + t.val, by have := t.isLt; omega⟩,
     fun t => c ⟨zWidth k + 2 * rParam k + t.val, by have := t.isLt; omega⟩)
  invFun p idx :=
    if h1 : idx.val < zWidth k then p.1 ⟨idx.val, h1⟩
    else if h2 : idx.val < zWidth k + rParam k then p.2.1 ⟨idx.val - zWidth k, by omega⟩
    else if h3 : idx.val < zWidth k + 2 * rParam k then p.2.2.1 ⟨idx.val - (zWidth k + rParam k), by omega⟩
    else p.2.2.2 ⟨idx.val - (zWidth k + 2 * rParam k), by have := idx.isLt; omega⟩
  left_inv c := by
    funext idx
    by_cases h1 : idx.val < zWidth k
    · simp [h1]
    · by_cases h2 : idx.val < zWidth k + rParam k
      · simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      · by_cases h3 : idx.val < zWidth k + 2 * rParam k
        · simp only [h1, h2, h3, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        · simp only [h1, h2, h3, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨z, i, j, tail⟩
    ext t
    · simp [t.isLt]
    · have ht := t.isLt
      have h1 : ¬ (zWidth k + t.val < zWidth k) := by omega
      have h2 : zWidth k + t.val < zWidth k + rParam k := by omega
      simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
    · have ht := t.isLt
      have h1 : ¬ (zWidth k + rParam k + t.val < zWidth k) := by omega
      have h2 : ¬ (zWidth k + rParam k + t.val < zWidth k + rParam k) := by omega
      have h3 : zWidth k + rParam k + t.val < zWidth k + 2 * rParam k := by omega
      simp only [h1, h2, h3, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
    · have ht := t.isLt
      have h1 : ¬ (zWidth k + 2 * rParam k + t.val < zWidth k) := by omega
      have h2 : ¬ (zWidth k + 2 * rParam k + t.val < zWidth k + rParam k) := by omega
      have h3 : ¬ (zWidth k + 2 * rParam k + t.val < zWidth k + 2 * rParam k) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega

lemma nmcEncode_eq_sampler
    {T : ∀ k, Block (k + 2 * rParam k) → Block (k + 2 * rParam k) → Block (bParam k)}
    {pT : Bits → Bits}
    (hpT : ∀ k x y, pT (pack [ones k, List.ofFn x, List.ofFn y]) = List.ofFn (T k x y))
    {k : ℕ} (hr66 : 66 ≤ rParam k) (m : Block k)
    (z : Block (zWidth k)) (i j : Block (rParam k))
    (tail : Block (7 * (k + 1) ^ 2 - (zWidth k + 2 * rParam k))) :
    let h := budget_nmcEncoder_ge_large pT (by omega : 22 ≤ rParam k)
    let c := (coinsSplitEquiv k h).symm (z, i, j, tail)
    let x := samplerX k m z i
    let y := samplerY k m z j
    (nmcEncoder pT).encode (List.ofFn m) (List.ofFn c) =
      (List.ofFn x ++ List.ofFn (T k x y), List.ofFn y ++ List.replicate (bParam k) false) := by
  have hr22 : 22 ≤ rParam k := by omega
  have h : zWidth k + 2 * rParam k ≤ 7 * (k + 1) ^ 2 := budget_nmcEncoder_ge_large pT hr22
  let c := (coinsSplitEquiv k h).symm (z, i, j, tail)
  have htakeZ : (List.ofFn c).take (zWidth k) = List.ofFn z := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn]; omega
    · intro idx h1 h2
      simp only [List.getElem_take, List.getElem_ofFn, c, coinsSplitEquiv, Equiv.coe_fn_symm_mk]
      have hlt : idx < zWidth k := by simp only [List.length_ofFn] at h2; exact h2
      simp [hlt]
  have htakeI : ((List.ofFn c).drop (zWidth k)).take (rParam k) = List.ofFn i := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]; omega
    · intro idx h1 h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, c, coinsSplitEquiv,
        Equiv.coe_fn_symm_mk]
      have hlt : idx < rParam k := by simp only [List.length_ofFn] at h2; exact h2
      have h1' : ¬ (zWidth k + idx < zWidth k) := by omega
      have h2' : zWidth k + idx < zWidth k + rParam k := by omega
      simp only [h1', h2', ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
  have htakeJ : ((List.ofFn c).drop (zWidth k + rParam k)).take (rParam k) = List.ofFn j := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]; omega
    · intro idx h1 h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, c, coinsSplitEquiv,
        Equiv.coe_fn_symm_mk]
      have hlt : idx < rParam k := by simp only [List.length_ofFn] at h2; exact h2
      have h1' : ¬ (zWidth k + rParam k + idx < zWidth k) := by omega
      have h2' : ¬ (zWidth k + rParam k + idx < zWidth k + rParam k) := by omega
      have h3' : zWidth k + rParam k + idx < zWidth k + 2 * rParam k := by omega
      simp only [h1', h2', h3', ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
  have hzbL : (List.ofFn z).length = zWidth k := List.length_ofFn
  have hvL : ((List.ofFn z).take (k + 2 * rParam k)).length = k + 2 * rParam k := by
    simp only [List.length_take, hzbL]; dsimp only [zWidth]; omega
  have havL : (((List.ofFn z).drop (k + 2 * rParam k)).take (fieldM (rParam k))).length = fieldM (rParam k) := by
    simp only [List.length_take, List.length_drop, hzbL]; dsimp only [zWidth]; omega
  have hLi := linMapBits_length (B := (List.ofFn z).drop ((k + 2 * rParam k) + fieldM (rParam k)))
    hr22 havL (List.length_ofFn (f := i))
  have hLj := linMapBits_length (B := (List.ofFn z).drop ((k + 2 * rParam k) + fieldM (rParam k)))
    hr22 havL (List.length_ofFn (f := j))
  have hxL := xorBits_length_eq hvL hLi
  have hy0L := xorBits_length_eq hvL hLj
  have hshL : (List.replicate (2 * rParam k) false ++ List.ofFn m).length = k + 2 * rParam k := by
    simp; omega
  have hofX : List.ofFn (samplerX k m z i) =
      xorBits ((List.ofFn z).take (k + 2 * rParam k))
        (linMapBits k (((List.ofFn z).drop (k + 2 * rParam k)).take (fieldM (rParam k)))
          ((List.ofFn z).drop ((k + 2 * rParam k) + fieldM (rParam k))) (List.ofFn i)) :=
    ofFn_bitsToBlock hxL
  have hofY : List.ofFn (samplerY k m z j) =
      xorBits (xorBits ((List.ofFn z).take (k + 2 * rParam k))
        (linMapBits k (((List.ofFn z).drop (k + 2 * rParam k)).take (fieldM (rParam k)))
          ((List.ofFn z).drop ((k + 2 * rParam k) + fieldM (rParam k))) (List.ofFn j)))
        (List.replicate (2 * rParam k) false ++ List.ofFn m) := by
    unfold samplerY msgShift
    have hofXj : List.ofFn (samplerX k m z j) =
        xorBits ((List.ofFn z).take (k + 2 * rParam k))
          (linMapBits k (((List.ofFn z).drop (k + 2 * rParam k)).take (fieldM (rParam k)))
            ((List.ofFn z).drop ((k + 2 * rParam k) + fieldM (rParam k))) (List.ofFn j)) :=
      ofFn_bitsToBlock hy0L
    rw [ofFn_xorBlock, hofXj, ofFn_bitsToBlock hshL]
  dsimp only [nmcEncoder, nmcEncode]
  rw [List.length_ofFn, if_neg (by simp; omega)]
  dsimp only
  change (xorBits ((List.ofFn c).take (zWidth k) |>.take (k + 2 * rParam k))
      (linMapBits k (((List.ofFn c).take (zWidth k) |>.drop (k + 2 * rParam k)).take (fieldM (rParam k)))
        (((List.ofFn c).take (zWidth k)).drop ((k + 2 * rParam k) + fieldM (rParam k)))
        (((List.ofFn c).drop (zWidth k)).take (rParam k))) ++
      pT (pack [ones k,
        xorBits ((List.ofFn c).take (zWidth k) |>.take (k + 2 * rParam k))
          (linMapBits k (((List.ofFn c).take (zWidth k) |>.drop (k + 2 * rParam k)).take (fieldM (rParam k)))
            (((List.ofFn c).take (zWidth k)).drop ((k + 2 * rParam k) + fieldM (rParam k)))
            (((List.ofFn c).drop (zWidth k)).take (rParam k))),
        xorBits (xorBits ((List.ofFn c).take (zWidth k) |>.take (k + 2 * rParam k))
          (linMapBits k (((List.ofFn c).take (zWidth k) |>.drop (k + 2 * rParam k)).take (fieldM (rParam k)))
            (((List.ofFn c).take (zWidth k)).drop ((k + 2 * rParam k) + fieldM (rParam k)))
            (((List.ofFn c).drop (zWidth k + rParam k)).take (rParam k))))
          (List.replicate (2 * rParam k) false ++ List.ofFn m)]),
    xorBits (xorBits ((List.ofFn c).take (zWidth k) |>.take (k + 2 * rParam k))
      (linMapBits k (((List.ofFn c).take (zWidth k) |>.drop (k + 2 * rParam k)).take (fieldM (rParam k)))
        (((List.ofFn c).take (zWidth k)).drop ((k + 2 * rParam k) + fieldM (rParam k)))
        (((List.ofFn c).drop (zWidth k + rParam k)).take (rParam k))))
      (List.replicate (2 * rParam k) false ++ List.ofFn m) ++ List.replicate (bParam k) false) = _
  rw [htakeZ, htakeI, htakeJ, ← hofX, ← hofY, hpT]

end OMA.NMC7454H2.Main

section

open OMA.S_tcs500_7454_efficient_split_state_non_malleable_code
open OMA.NMC7454H2.FPBridge
open OMA.NMC7454H2.GF
open OMA.NMC7454H2.Fourier
open OMA.NMC7454H2.Poly
open OMA.NMC7454H2.Main
open Finset
open scoped BigOperators
open Classical

theorem OMA.solution : OMA.R_tcs500_7454_efficient_split_state_non_malleable_code_R1.H2 := by
  intro T ⟨pT, hpT, hpT_spec⟩
  let T' : ∀ k, Block (k + 2 * rParam k) → Block (k + 2 * rParam k) → Block (bParam k) := T
  have hpT_spec' : ∀ k x y, pT (pack [ones k, List.ofFn x, List.ofFn y]) = List.ofFn (T' k x y) := hpT_spec
  refine ⟨nmcEncoder pT, nmcDecode pT, ?_, efficientEncoder_nmcEncoder hpT, polyTime_nmcDecode hpT,
    fun k _ => exactCode_nmcEncoder hpT_spec' k, 2 ^ 25, ?_⟩
  · exact ⟨wOnes, polyTime_of_isPolyTime isPolyTime_wOnes, wOnes_spec⟩
  · intro k hk
    obtain ⟨hr66, _⟩ := asymptotic_threshold hk
    have hr22 : 22 ≤ rParam k := by omega
    refine ⟨zWidth k, samplerX k, samplerY k, samplerD k,
      fun m z i j => samplerD_correct hr22 m z i j, ?_, ?_⟩
    · intro m V hV
      have hV' : V = samplerX k m ∨ V = samplerY k m := by
        rcases hV with h | h
        · exact Or.inl h
        · exact Or.inr h
      refine ⟨fun z => ?_, fun a ha => sampler_variance_bound hk m V hV' a ha⟩
      rcases hV' with rfl | rfl
      · exact samplerX_injective hr22 m z
      · exact samplerY_injective hr22 m z
    · let L : Block (k + 2 * rParam k) → Block (bParam k) → Bits :=
        fun x t => List.ofFn x ++ List.ofFn t
      let R : Block (k + 2 * rParam k) → Bits :=
        fun y => List.ofFn y ++ List.replicate (bParam k) false
      refine ⟨L, R, splitP k, splitQ k, ?_, ?_, ?_, ?_⟩
      · intro x t
        change (List.ofFn (x : Fin (k + 2 * rParam k) → Bool) ++ List.ofFn (t : Fin (bParam k) → Bool)).length =
          k + 2 * rParam k + bParam k
        simp; rfl
      · intro y
        change (List.ofFn (y : Fin (k + 2 * rParam k) → Bool) ++ List.replicate (bParam k) false).length =
          k + 2 * rParam k + bParam k
        simp; rfl
      · intro l rv hl hrv o
        change l.length = wParam k at hl
        change rv.length = wParam k at hrv
        unfold decodeAs
        rw [nmcDecode_pack_eval hpT_spec' k hl hrv]
        have hnot66 : ¬ (rParam k < 66) := by omega
        have hxL : (l.take (k + 2 * rParam k)).length = k + 2 * rParam k := by
          simp only [List.length_take, hl, wParam]; omega
        have hyL : (rv.take (k + 2 * rParam k)).length = k + 2 * rParam k := by
          simp only [List.length_take, hrv, wParam]; omega
        have hofX : List.ofFn (splitP k l).1 = l.take (k + 2 * rParam k) := ofFn_bitsToBlock hxL
        have hofY : List.ofFn (splitQ k rv) = rv.take (k + 2 * rParam k) := ofFn_bitsToBlock hyL
        have hdecL : (samplerDecBits k (l.take (k + 2 * rParam k)) (rv.take (k + 2 * rParam k))).length = k :=
          samplerDecBits_length hr22 hxL hyL
        change ((if T' k (splitP k l).1 (splitQ k rv) = (splitP k l).2 then
            if rParam k < 66 then
              true :: xorBits ((l.take (k + 2 * rParam k)).drop (2 * rParam k))
                ((rv.take (k + 2 * rParam k)).drop (2 * rParam k))
            else
              true :: samplerDecBits k (l.take (k + 2 * rParam k)) (rv.take (k + 2 * rParam k))
          else []) =
            match o with | none => [] | some m => true :: List.ofFn m) ↔
          (if T' k (splitP k l).1 (splitQ k rv) = (splitP k l).2 then
            samplerD k (splitP k l).1 (splitQ k rv) else none) = o
        by_cases htag : T' k (splitP k l).1 (splitQ k rv) = (splitP k l).2
        · rw [if_pos htag, if_neg hnot66, if_pos htag]
          unfold samplerD
          rw [hofX, hofY]
          cases o with
          | none => simp
          | some msg =>
            simp only [List.cons.injEq, true_and, Option.some.injEq]
            constructor
            · intro h; apply List.ofFn_injective; rw [ofFn_bitsToBlock hdecL]; exact h
            · intro h; rw [← h, ofFn_bitsToBlock hdecL]
        · rw [if_neg htag, if_neg htag]
          cases o with
          | none => simp
          | some msg => simp
      · intro m v
        have hmL : (List.ofFn m).length = k := List.length_ofFn
        have hbud : zWidth k + 2 * rParam k ≤ 7 * (k + 1) ^ 2 := budget_nmcEncoder_ge_large pT hr22
        have hbudEq : budget (nmcEncoder pT) (List.ofFn m).length = 7 * (k + 1) ^ 2 := by
          dsimp only [budget, nmcEncoder]; rw [hmL]
        let castB : Block (budget (nmcEncoder pT) (List.ofFn m).length) ≃ Block (7 * (k + 1) ^ 2) :=
          { toFun := fun c idx => c ⟨idx.val, lt_of_lt_of_eq idx.isLt hbudEq.symm⟩
            invFun := fun c idx => c ⟨idx.val, lt_of_lt_of_eq idx.isLt hbudEq⟩
            left_inv := fun c => by funext idx; rfl
            right_inv := fun c => by funext idx; rfl }
        let eC : Block (budget (nmcEncoder pT) (List.ofFn m).length) ≃
            Block (zWidth k) × Block (rParam k) × Block (rParam k) ×
              Block (7 * (k + 1) ^ 2 - (zWidth k + 2 * rParam k)) :=
          castB.trans (coinsSplitEquiv k hbud)
        have hcast_ofFn : ∀ (c : Block (budget (nmcEncoder pT) (List.ofFn m).length)),
            List.ofFn c = List.ofFn (castB c) := by
          intro c
          apply List.ext_getElem
          · rw [List.length_ofFn (f := c), List.length_ofFn (f := castB c), hbudEq]
          · intro idx h1 h2
            rw [List.getElem_ofFn, List.getElem_ofFn]
            rfl
        rw [Fintype.expect_equiv eC _ (fun p =>
            let x := samplerX k m p.1 p.2.1
            let y := samplerY k m p.1 p.2.2.1
            v (L x (T' k x y)) (R y))]
        · simp only [expect_prod_type]
          apply Finset.expect_congr rfl; intro z _
          apply Finset.expect_congr rfl; intro i _
          apply Finset.expect_congr rfl; intro j _
          exact Fintype.expect_const _
        · intro c
          have heq_c : castB c = (coinsSplitEquiv k hbud).symm (eC c) :=
            ((coinsSplitEquiv k hbud).symm_apply_apply (castB c)).symm
          dsimp only
          rw [hcast_ofFn c, heq_c, nmcEncode_eq_sampler hpT_spec' hr66 m]

end
