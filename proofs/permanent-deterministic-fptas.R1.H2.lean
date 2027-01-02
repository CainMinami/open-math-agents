import OMAReductions.R_permanent_deterministic_fptas_R1
import Mathlib

/-!
Polynomial-Time Permanent Reduction to Bounded-Degree 0-1 Matrices (`permanent-deterministic-fptas.R1.H2`)

Proves `OMA.R_permanent_deterministic_fptas_R1.H2`: constructs a deterministic polynomial-time
algorithm `h : List Bool → List Bool` that maps any nonnegative integer `l × l` matrix `W`
(encoded as `encodeInstance l W 0`) to `s :: encodeInstance n A 0` where `A` is a `{0, 1}`-matrix
with `A i i = 1`, at most three ones in every row and column, and `W.permanent = (if s then 1 else 0) * A.permanent`.

Architecture:
- Part 1: Finite-alphabet `PolyTimeLib` + `PolyBridge` + `codePoly` + streaming `decodeInst`.
- Part 2: Core permanent identity (`permanent_rankOne_col`), augmenting-path BFS bipartite matching
  with Hall/Pigeonhole zero-permanent proof, binary doubling edge expansion (`expandAllEdges`),
  and out/in-degree chain splitting (`splitOutAll` + transpose).
- Part 3: Polynomial-time proofs (`IsPolyTime`) for all stages and `theorem OMA.solution`.
-/

-- Step permanent-deterministic-fptas.R1.H2: hypothesis H2 of reduction permanent-deterministic-fptas.R1
-- Credit: @fullstackzach

-- Adapted here to carry `∀ k, Finite (m.tm.Γ k)` through every combinator.

namespace OMA.PermFptasH2.PT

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

end OMA.PermFptasH2.PT

/-! ## Part 3: Bridge from `IsPolyTime` to `PolyTimeBool` + Extra Combinators -/

namespace OMA.PermFptasH2.PolyBridge

open Computability Turing StateTransition OMA.PermFptasH2.PT
open OMA.PermFptasH2.PT.BitstringEncoding
open OMA.PermFptasH2.PT.ComplexityTheory
open OMA.PermFptasH2.PT.PolyTimeLib
open OMA.PermFptasH2.PT.PolyTimeRatLib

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

theorem isPolyTime_of_polyTimeFun {g : List Bool → List Bool}
    (hg : OMA.S_permanent_deterministic_fptas.PolyTimeFun g) : IsPolyTime g := by
  rcases hg with ⟨M, hFin⟩
  have hgRaw : IsPolyTime (fun x : RawBits => RawBits.mk (g x.val)) :=
    ⟨{
      tm := M.tm
      inputAlphabet := M.inputAlphabet
      outputAlphabet := M.outputAlphabet
      time := M.time
      outputsFun := fun x => M.outputsFun x.val
    }, hFin⟩
  have h1 : IsPolyTime (fun l : List Bool => RawBits.mk (g l)) :=
    isPolyTime_comp (f := fun l : List Bool => RawBits.mk l)
      (g := fun x : RawBits => RawBits.mk (g x.val)) isPolyTime_listBoolToRaw hgRaw
  exact isPolyTime_comp (f := fun l : List Bool => RawBits.mk (g l))
    (g := fun x : RawBits => x.val) h1 isPolyTime_rawToListBool

theorem polyTimeFun_of_isPolyTime {g : List Bool → List Bool} (hg : IsPolyTime g) :
    OMA.S_permanent_deterministic_fptas.PolyTimeFun g := by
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

end OMA.PermFptasH2.PolyBridge

/-! ## Part 2: Permanent FPTAS Wrapper Implementation and Proof -/

namespace OMA.PermFptasH2.Impl

open OMA.S_permanent_deterministic_fptas OMA.R_permanent_deterministic_fptas_R1 OMA.PermFptasH2.PT
open OMA.PermFptasH2.PT.BitstringEncoding
open OMA.PermFptasH2.PT.ComplexityTheory
open OMA.PermFptasH2.PT.PolyTimeLib
open OMA.PermFptasH2.PT.PolyTimeRatLib
open OMA.PermFptasH2.PolyBridge

private lemma bitEncode_listBool_len (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, bitEncode_bool_len, ih, List.length_cons]
    omega

private lemma bitEncode_list_len_le {α : Type} [BitstringEncoding α] (xs : List α) (M : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ M) :
    (bitEncode xs).length ≤ xs.length * (2 * M + 1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

private lemma bitEncode_nat_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (bitEncode n).length ≤ k := by
  rw [bitEncode_nat_eq]
  exact encodeNat_length_le_of_lt_two_pow n k h

private lemma ofBitsLE_bits (n : ℕ) : ofBitsLE (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [ofBitsLE]
  | bit b m ih =>
    by_cases h0 : m = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; simp [ofBitsLE]
    · rw [Nat.bits_append_bit m b (fun hm => by cases b with | false => exact absurd ⟨hm, rfl⟩ h0 | true => rfl)]
      simp only [ofBitsLE, ih]
      cases b
      · simp [Nat.bit]
      · simp [Nat.bit]; omega

private lemma bits_canonical (n : ℕ) :
    Nat.bits n = [] ∨ (Nat.bits n).getLast? = some true := by
  induction n using Nat.binaryRec with
  | zero => left; simp
  | bit b m ih =>
    by_cases h0 : m = 0 ∧ b = false
    · rcases h0 with ⟨rfl, rfl⟩; left; simp
    · rw [Nat.bits_append_bit m b (fun hm => by cases b with | false => exact absurd ⟨hm, rfl⟩ h0 | true => rfl)]
      cases hbm : Nat.bits m with
      | nil =>
        have hm0 : m = 0 := by
          have := ofBitsLE_bits m
          rw [hbm] at this; exact this.symm
        have hb1 : b = true := by
          cases b with
          | true => rfl
          | false => exact absurd ⟨hm0, rfl⟩ h0
        right; simp [hb1]
      | cons x xt =>
        rw [hbm] at ih
        rcases ih with hnil | hlast
        · cases hnil
        · right; simpa using hlast

private lemma eq_of_ofBitsLE_eq_of_canonical {l1 l2 : List Bool}
    (h1 : l1 = [] ∨ l1.getLast? = some true)
    (h2 : l2 = [] ∨ l2.getLast? = some true)
    (heq : ofBitsLE l1 = ofBitsLE l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t =>
      exfalso
      have hpos : 0 < ofBitsLE (b :: t) := by
        rcases h2 with hnil | hlast
        · cases hnil
        · have := two_pow_pred_le_of_getLast_true hlast
          have hp : 0 < 2 ^ ((b :: t).length - 1) := pow_pos (by omega) _
          omega
      change 0 = ofBitsLE (b :: t) at heq
      omega
  | cons b1 t1 ih =>
    cases l2 with
    | nil =>
      exfalso
      have hpos : 0 < ofBitsLE (b1 :: t1) := by
        rcases h1 with hnil | hlast
        · cases hnil
        · have := two_pow_pred_le_of_getLast_true hlast
          have hp : 0 < 2 ^ ((b1 :: t1).length - 1) := pow_pos (by omega) _
          omega
      change ofBitsLE (b1 :: t1) = 0 at heq
      omega
    | cons b2 t2 =>
      simp only [ofBitsLE] at heq
      have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp at heq ⊢ <;> omega
      subst hb
      have ht : ofBitsLE t1 = ofBitsLE t2 := by omega
      have hc1 : t1 = [] ∨ t1.getLast? = some true := by
        cases t1 with
        | nil => exact Or.inl rfl
        | cons x xt =>
          rcases h1 with hnil | hlast
          · cases hnil
          · right; simpa using hlast
      have hc2 : t2 = [] ∨ t2.getLast? = some true := by
        cases t2 with
        | nil => exact Or.inl rfl
        | cons x xt =>
          rcases h2 with hnil | hlast
          · cases hnil
          · right; simpa using hlast
      rw [ih hc1 hc2 ht]

private lemma encodeNat_eq_bits (n : ℕ) : Computability.encodeNat n = Nat.bits n :=
  eq_of_ofBitsLE_eq_of_canonical (encodeNat_canonical n) (bits_canonical n)
    (by rw [ofBitsLE_encodeNat, ofBitsLE_bits])

private lemma isPolyTime_natBits : IsPolyTime (fun n : ℕ => Nat.bits n) := by
  have h1 : IsPolyTime (fun n : ℕ => (Computability.encodeNat n).reverse.reverse) :=
    isPolyTime_comp isPolyTime_bitsMSB isPolyTime_reverse
  have heq : (fun n : ℕ => (Computability.encodeNat n).reverse.reverse) = (fun n : ℕ => Nat.bits n) := by
    funext n; rw [List.reverse_reverse, encodeNat_eq_bits]
  exact heq ▸ h1

private def bitsToNatStep (acc : ℕ) (b : Bool) : ℕ :=
  (acc + acc) + (if b then 1 else 0)

private def bitsToNat (bs : List Bool) : ℕ :=
  bs.reverse.foldl bitsToNatStep 0

private lemma bitsToNat_eq_ofBitsLE (bs : List Bool) : bitsToNat bs = ofBitsLE bs := by
  unfold bitsToNat
  induction bs with
  | nil => rfl
  | cons b t ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp only [bitsToNatStep, ofBitsLE]
    cases b <;> simp <;> omega

private lemma bitsToNat_bits (n : ℕ) : bitsToNat (Nat.bits n) = n := by
  rw [bitsToNat_eq_ofBitsLE, ofBitsLE_bits]

private lemma foldl_bitsToNatStep_lt (bs : List Bool) (acc : ℕ) :
    bs.foldl bitsToNatStep acc < (acc + 1) * 2 ^ bs.length := by
  induction bs generalizing acc with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    have h1 := ih (bitsToNatStep acc b)
    have h2 : bitsToNatStep acc b + 1 ≤ (acc + 1) * 2 := by
      unfold bitsToNatStep; cases b <;> simp <;> omega
    have h3 : (bitsToNatStep acc b + 1) * 2 ^ t.length ≤ ((acc + 1) * 2) * 2 ^ t.length :=
      Nat.mul_le_mul_right _ h2
    calc t.foldl bitsToNatStep (bitsToNatStep acc b) < (bitsToNatStep acc b + 1) * 2 ^ t.length := h1
      _ ≤ ((acc + 1) * 2) * 2 ^ t.length := h3
      _ = (acc + 1) * (2 ^ t.length * 2) := by ring

private lemma isPolyTime_bitsToNat : IsPolyTime bitsToNat := by
  have hAcc : IsPolyTime (fun q : (Bool × ℕ) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × Bool => bitsToNatStep q.1.2 q.2) :=
    combineP (combineP hAcc hAcc isPolyTime_addNat)
      (isPolyTime_ite isPolyTime_snd (isPolyTime_const (1 : ℕ)) (isPolyTime_const (0 : ℕ)))
      isPolyTime_addNat
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl bitsToNatStep 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0 : ℕ)) hStep Polynomial.X ?_
    intro a done rem
    change (bitEncode (done.foldl bitsToNatStep 0)).length ≤ _
    have hlt := foldl_bitsToNatStep_lt done 0
    rw [zero_add, one_mul] at hlt
    have h1 := bitEncode_nat_le_of_lt_two_pow hlt
    have h2 : done.length ≤ (bitEncode (a, done ++ rem)).length := by
      rw [bitEncode_pair_len, bitEncode_listBool_len, List.length_append]; omega
    simp only [Polynomial.eval_X]
    omega
  unfold bitsToNat
  exact combineP (isPolyTime_const false) isPolyTime_reverse hFold


/-! ### 2.1 Self-Delimiting Codecs (`codePoly`, `encodeRatTriple`) -/

private def codePoly (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun b => [true, b]) ++ [false, false]

private lemma codePoly_eq (k : ℕ) : codePoly k = code k := rfl

private lemma isPolyTime_codePoly : IsPolyTime codePoly := by
  have hPair : IsPolyTime (fun q : ℕ × Bool => [true, q.2]) :=
    combineP (isPolyTime_const [true]) (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_append
  unfold codePoly
  exact combineP (isPolyTime_flatMapCtx isPolyTime_natBits hPair)
    (isPolyTime_const [false, false]) isPolyTime_append

private abbrev RatTriple := Bool × (ℕ × ℕ)

private def ratToTriple (x : ℚ) : RatTriple :=
  (decide (x.num < 0), (x.num.natAbs, x.den))

private def encodeRatTriple (e : RatTriple) : List Bool :=
  [e.1] ++ codePoly e.2.1 ++ codePoly e.2.2

private lemma encodeRatTriple_ratToTriple (x : ℚ) :
    encodeRatTriple (ratToTriple x) = encodeRat x := rfl

private lemma isPolyTime_encodeRatTriple : IsPolyTime encodeRatTriple := by
  unfold encodeRatTriple
  exact combineP
    (combineP
      (isPolyTime_comp isPolyTime_fst isPolyTime_singleton)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_codePoly)
      isPolyTime_append)
    (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_codePoly)
    isPolyTime_append

private def enc0 : List Bool := encodeRat (0 : ℚ)
private def enc1 : List Bool := encodeRat (1 : ℚ)

private lemma nat_lt_two_pow_bitEncode_len (x : ℕ) : x < 2 ^ (bitEncode x).length := by
  have h1 : bitsToNat (Computability.encodeNat x) = x := by
    rw [bitsToNat_eq_ofBitsLE, ofBitsLE_encodeNat]
  have h2 := foldl_bitsToNatStep_lt (Computability.encodeNat x).reverse 0
  rw [zero_add, one_mul, List.length_reverse] at h2
  change bitsToNat (Computability.encodeNat x) < 2 ^ (Computability.encodeNat x).length at h2
  rwa [h1] at h2

private lemma bitEncode_nat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (bitEncode a).length ≤ (bitEncode b).length :=
  bitEncode_nat_le_of_lt_two_pow (lt_of_le_of_lt h (nat_lt_two_pow_bitEncode_len b))

/-! ### 2.2 Bit-by-Bit Streaming Parser `decodeInst` -/

private abbrev DecState :=
  (ℕ × ℕ) ×
  ((ℕ × ℕ) ×
   ((Bool × ℕ) ×
    (List Bool × (List RatTriple × List Bool))))

private def decInit : DecState :=
  ((0, 0), ((0, 0), ((false, 0), ([], ([], [])))))

private def decErr : DecState :=
  ((5, 0), ((0, 0), ((false, 0), ([], ([], [])))))

private def decStep (st : DecState) (b : Bool) : DecState :=
  let ph := st.1.1
  let sub := st.1.2
  let n := st.2.1.1
  let rem := st.2.1.2
  let curSgn := st.2.2.1.1
  let curNum := st.2.2.1.2
  let bitsRev := st.2.2.2.1
  let entriesRev := st.2.2.2.2.1
  let mUn := st.2.2.2.2.2
  if decide (ph = 0) then
    if decide (sub = 0) then
      if b then ((0, 1), st.2) else ((0, 2), st.2)
    else if decide (sub = 1) then
      ((0, 0), ((n, rem), ((curSgn, curNum), ([b] ++ bitsRev, (entriesRev, mUn)))))
    else if decide (sub = 2) then
      if b then decErr
      else
        let n' := bitsToNat bitsRev.reverse
        let rem' := n' * n'
        if decide (rem' = 0) then
          ((4, 0), ((n', 0), ((false, 0), ([], (entriesRev, mUn)))))
        else
          ((1, 0), ((n', rem'), ((false, 0), ([], (entriesRev, mUn)))))
    else decErr
  else if decide (ph = 1) then
    ((2, 0), ((n, rem), ((b, 0), ([], (entriesRev, mUn)))))
  else if decide (ph = 2) then
    if decide (sub = 0) then
      if b then ((2, 1), st.2) else ((2, 2), st.2)
    else if decide (sub = 1) then
      ((2, 0), ((n, rem), ((curSgn, curNum), ([b] ++ bitsRev, (entriesRev, mUn)))))
    else if decide (sub = 2) then
      if b then decErr
      else
        let num' := bitsToNat bitsRev.reverse
        ((3, 0), ((n, rem), ((curSgn, num'), ([], (entriesRev, mUn)))))
    else decErr
  else if decide (ph = 3) then
    if decide (sub = 0) then
      if b then ((3, 1), st.2) else ((3, 2), st.2)
    else if decide (sub = 1) then
      ((3, 0), ((n, rem), ((curSgn, curNum), ([b] ++ bitsRev, (entriesRev, mUn)))))
    else if decide (sub = 2) then
      if b then decErr
      else
        let den' := bitsToNat bitsRev.reverse
        let entriesRev' := [(curSgn, (curNum, den'))] ++ entriesRev
        if decide (rem ≤ 1) then
          ((4, 0), ((n, 0), ((false, 0), ([], (entriesRev', mUn)))))
        else
          ((1, 0), ((n, rem - 1), ((false, 0), ([], (entriesRev', mUn)))))
    else decErr
  else if decide (ph = 4) then
    if b then ((4, 0), ((n, rem), ((curSgn, curNum), (bitsRev, (entriesRev, [true] ++ mUn)))))
    else decErr
  else decErr

private def decodeInst (s : List Bool) : ℕ × (List RatTriple × List Bool) :=
  let st := s.foldl decStep decInit
  (st.2.1.1, (st.2.2.2.2.1.reverse, st.2.2.2.2.2))

private lemma foldl_decStep_codeBits (ph : ℕ) (hph : ph = 0 ∨ ph = 2 ∨ ph = 3)
    (n rem : ℕ) (curSgn : Bool) (curNum : ℕ)
    (entriesRev : List RatTriple) (mUn : List Bool)
    (bs acc : List Bool) :
    (bs.flatMap (fun b => [true, b])).foldl decStep
      ((ph, 0), ((n, rem), ((curSgn, curNum), (acc, (entriesRev, mUn))))) =
    ((ph, 0), ((n, rem), ((curSgn, curNum), (bs.reverse ++ acc, (entriesRev, mUn))))) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b t ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    have hstep :
        decStep (decStep ((ph, 0), ((n, rem), ((curSgn, curNum), (acc, (entriesRev, mUn))))) true) b =
        ((ph, 0), ((n, rem), ((curSgn, curNum), (b :: acc, (entriesRev, mUn))))) := by
      rcases hph with rfl | rfl | rfl <;> rfl
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma foldl_decStep_rat (x : ℚ) (n rem : ℕ)
    (entriesRev : List RatTriple) :
    (encodeRat x).foldl decStep ((1, 0), ((n, rem), ((false, 0), ([], (entriesRev, []))))) =
    (if rem ≤ 1 then
      ((4, 0), ((n, 0), ((false, 0), ([], (ratToTriple x :: entriesRev, [])))))
    else
      ((1, 0), ((n, rem - 1), ((false, 0), ([], (ratToTriple x :: entriesRev, [])))))) := by
  unfold encodeRat encodeInt code
  have hsgn :
      decStep ((1, 0), ((n, rem), ((false, 0), ([], (entriesRev, []))))) (decide (x.num < 0)) =
      ((2, 0), ((n, rem), ((decide (x.num < 0), 0), ([], (entriesRev, []))))) := rfl
  have hnumEnd :
      ([false, false]).foldl decStep
        ((2, 0), ((n, rem), ((decide (x.num < 0), 0), ((Nat.bits x.num.natAbs).reverse, (entriesRev, []))))) =
      ((3, 0), ((n, rem), ((decide (x.num < 0), x.num.natAbs), ([], (entriesRev, []))))) := by
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 : decStep ((2, 0), ((n, rem), ((decide (x.num < 0), 0), ((Nat.bits x.num.natAbs).reverse, (entriesRev, []))))) false =
        ((2, 2), ((n, rem), ((decide (x.num < 0), 0), ((Nat.bits x.num.natAbs).reverse, (entriesRev, []))))) := rfl
    rw [h1]
    change ((3, 0), ((n, rem), ((decide (x.num < 0), bitsToNat (Nat.bits x.num.natAbs).reverse.reverse), ([], (entriesRev, []))))) = _
    rw [List.reverse_reverse, bitsToNat_bits]
  rw [List.cons_append, List.foldl_cons, hsgn, List.foldl_append, List.foldl_append, List.foldl_append,
    foldl_decStep_codeBits 2 (Or.inr (Or.inl rfl)) n rem (decide (x.num < 0)) 0 entriesRev [] _ [],
    List.append_nil, hnumEnd,
    foldl_decStep_codeBits 3 (Or.inr (Or.inr rfl)) n rem (decide (x.num < 0)) x.num.natAbs entriesRev [] _ [],
    List.append_nil]
  simp only [List.foldl_cons, List.foldl_nil]
  have h2 : decStep ((3, 0), ((n, rem), ((decide (x.num < 0), x.num.natAbs), ((Nat.bits x.den).reverse, (entriesRev, []))))) false =
      ((3, 2), ((n, rem), ((decide (x.num < 0), x.num.natAbs), ((Nat.bits x.den).reverse, (entriesRev, []))))) := rfl
  rw [h2]
  change (if decide (rem ≤ 1) then
      ((4, 0), ((n, 0), ((false, 0), ([], ([(decide (x.num < 0), (x.num.natAbs, bitsToNat (Nat.bits x.den).reverse.reverse))] ++ entriesRev, [])))))
    else
      ((1, 0), ((n, rem - 1), ((false, 0), ([], ([(decide (x.num < 0), (x.num.natAbs, bitsToNat (Nat.bits x.den).reverse.reverse))] ++ entriesRev, [])))))) = _
  rw [List.reverse_reverse, bitsToNat_bits]
  unfold ratToTriple
  by_cases h1 : rem ≤ 1 <;> simp [h1]

private lemma foldl_decStep_rats (xs : List ℚ) (n : ℕ) (hpos : 0 < xs.length)
    (entriesRev : List RatTriple) :
    (xs.flatMap encodeRat).foldl decStep
      ((1, 0), ((n, xs.length), ((false, 0), ([], (entriesRev, []))))) =
    ((4, 0), ((n, 0), ((false, 0), ([], (xs.reverse.map ratToTriple ++ entriesRev, []))))) := by
  induction xs generalizing entriesRev with
  | nil => cases hpos
  | cons x t ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.length_cons]
    rw [foldl_decStep_rat x n (t.length + 1) entriesRev]
    cases t with
    | nil => simp
    | cons y ty =>
      have hgt : ¬ (ty.length + 1 + 1 ≤ 1) := by omega
      simp only [List.length_cons, hgt, ↓reduceIte, Nat.add_sub_cancel]
      rw [show ty.length + 1 = (y :: ty).length from rfl, ih (by simp) (ratToTriple x :: entriesRev)]
      simp [List.reverse_cons, List.append_assoc]

private lemma foldl_decStep_unary (m n : ℕ) (entriesRev : List RatTriple) (acc : List Bool) :
    (List.replicate m true).foldl decStep
      ((4, 0), ((n, 0), ((false, 0), ([], (entriesRev, acc))))) =
    ((4, 0), ((n, 0), ((false, 0), ([], (entriesRev, List.replicate m true ++ acc))))) := by
  induction m generalizing acc with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    have hstep :
        decStep ((4, 0), ((n, 0), ((false, 0), ([], (entriesRev, acc))))) true =
        ((4, 0), ((n, 0), ((false, 0), ([], (entriesRev, true :: acc))))) := rfl
    rw [hstep, ih (true :: acc)]
    have hrep : List.replicate m true ++ true :: acc = true :: List.replicate m true ++ acc := by
      clear ih hstep
      induction m with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, ihk]
    rw [hrep]

private lemma list_flatMap_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma decodeInst_encodeInstance (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) :
    decodeInst (encodeInstance n A m) =
      (n, ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => ratToTriple (A i j)),
        List.replicate m true) := by
  let xs : List ℚ := (List.finRange n).flatMap fun i => (List.finRange n).map fun j => A i j
  have hxs_len : xs.length = n * n := by
    simp [xs, List.length_flatMap, List.map_const']
  have hxs_fm : xs.flatMap encodeRat =
      (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => encodeRat (A i j) := by
    simp only [xs, list_flatMap_flatMap, List.flatMap_map]
  have hxs_map : xs.map ratToTriple =
      (List.finRange n).flatMap fun i => (List.finRange n).map fun j => ratToTriple (A i j) := by
    simp only [xs, List.map_flatMap, List.map_map]; rfl
  unfold decodeInst encodeInstance
  rw [← hxs_fm, List.foldl_append, List.foldl_append]
  have hcode : (code n).foldl decStep decInit =
      if n * n = 0 then ((4, 0), ((n, 0), ((false, 0), ([], ([], [])))))
      else ((1, 0), ((n, n * n), ((false, 0), ([], ([], []))))) := by
    unfold code decInit
    rw [List.foldl_append, foldl_decStep_codeBits 0 (Or.inl rfl) 0 0 false 0 [] [] _ []]
    rw [List.append_nil]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 : decStep ((0, 0), ((0, 0), ((false, 0), ((Nat.bits n).reverse, ([], []))))) false =
        ((0, 2), ((0, 0), ((false, 0), ((Nat.bits n).reverse, ([], []))))) := rfl
    rw [h1]
    change (if decide (bitsToNat (Nat.bits n).reverse.reverse * bitsToNat (Nat.bits n).reverse.reverse = 0) then _ else _) = _
    rw [List.reverse_reverse, bitsToNat_bits]
    by_cases h0 : n * n = 0 <;> simp [h0]
  rw [hcode]
  by_cases h0 : n * n = 0
  · rw [if_pos h0]
    have hxs_nil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hxs_nil, List.flatMap_nil, List.foldl_nil, foldl_decStep_unary, List.append_nil]
    have hres : ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => ratToTriple (A i j)) = [] := by
      rw [← hxs_map, hxs_nil, List.map_nil]
    rw [hres]; rfl
  · rw [if_neg h0, ← hxs_len, foldl_decStep_rats xs n (by omega) [], List.append_nil,
      foldl_decStep_unary, List.append_nil]
    dsimp only
    rw [← List.map_reverse, List.reverse_reverse, hxs_map]

private lemma isPolyTime_decStep :
    IsPolyTime (fun q : (Bool × DecState) × Bool => decStep q.1.2 q.2) := by
  have hSt : IsPolyTime (fun q : (Bool × DecState) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hB : IsPolyTime (fun q : (Bool × DecState) × Bool => q.2) := isPolyTime_snd
  have hP1 := isPolyTime_comp hSt isPolyTime_fst
  have hPh := isPolyTime_comp hP1 isPolyTime_fst
  have hSub := isPolyTime_comp hP1 isPolyTime_snd
  have hR := isPolyTime_comp hSt isPolyTime_snd
  have hNR := isPolyTime_comp hR isPolyTime_fst
  have hN := isPolyTime_comp hNR isPolyTime_fst
  have hRem := isPolyTime_comp hNR isPolyTime_snd
  have hR2 := isPolyTime_comp hR isPolyTime_snd
  have hCur := isPolyTime_comp hR2 isPolyTime_fst
  have hSgn := isPolyTime_comp hCur isPolyTime_fst
  have hNum := isPolyTime_comp hCur isPolyTime_snd
  have hR3 := isPolyTime_comp hR2 isPolyTime_snd
  have hBits := isPolyTime_comp hR3 isPolyTime_fst
  have hEM := isPolyTime_comp hR3 isPolyTime_snd
  have hEnt := isPolyTime_comp hEM isPolyTime_fst
  have hMUn := isPolyTime_comp hEM isPolyTime_snd
  have hPushBit := combineP (isPolyTime_comp hB isPolyTime_singleton) hBits isPolyTime_append
  have hVal := isPolyTime_comp (isPolyTime_comp hBits isPolyTime_reverse) isPolyTime_bitsToNat
  have hValSq := combineP hVal hVal isPolyTime_mulNat
  have hErr := isPolyTime_const (α := (Bool × DecState) × Bool) decErr
  have hNilB := isPolyTime_const (α := (Bool × DecState) × Bool) ([] : List Bool)
  have hNewEnt := combineP
    (isPolyTime_comp (isPolyTime_pair hSgn (isPolyTime_pair hNum hVal)) isPolyTime_singleton)
    hEnt isPolyTime_append
  have hPh0 :=
    isPolyTime_ite (combineP hSub (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat)
      (isPolyTime_ite hB
        (isPolyTime_pair (isPolyTime_const ((0 : ℕ), (1 : ℕ))) hR)
        (isPolyTime_pair (isPolyTime_const ((0 : ℕ), (2 : ℕ))) hR))
      (isPolyTime_ite (combineP hSub (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat)
        (isPolyTime_pair (isPolyTime_const ((0 : ℕ), (0 : ℕ)))
          (isPolyTime_pair hNR (isPolyTime_pair hCur (isPolyTime_pair hPushBit hEM))))
        (isPolyTime_ite (combineP hSub (isPolyTime_const (2 : ℕ)) isPolyTime_eqNat)
          (isPolyTime_ite hB hErr
            (isPolyTime_ite (combineP hValSq (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat)
              (isPolyTime_pair (isPolyTime_const ((4 : ℕ), (0 : ℕ)))
                (isPolyTime_pair (isPolyTime_pair hVal (isPolyTime_const (0 : ℕ)))
                  (isPolyTime_pair (isPolyTime_const (false, (0 : ℕ))) (isPolyTime_pair hNilB hEM))))
              (isPolyTime_pair (isPolyTime_const ((1 : ℕ), (0 : ℕ)))
                (isPolyTime_pair (isPolyTime_pair hVal hValSq)
                  (isPolyTime_pair (isPolyTime_const (false, (0 : ℕ))) (isPolyTime_pair hNilB hEM))))))
          hErr))
  have hPh1 :=
    isPolyTime_pair (isPolyTime_const ((2 : ℕ), (0 : ℕ)))
      (isPolyTime_pair hNR
        (isPolyTime_pair (isPolyTime_pair hB (isPolyTime_const (0 : ℕ)))
          (isPolyTime_pair hNilB hEM)))
  have hPh2 :=
    isPolyTime_ite (combineP hSub (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat)
      (isPolyTime_ite hB
        (isPolyTime_pair (isPolyTime_const ((2 : ℕ), (1 : ℕ))) hR)
        (isPolyTime_pair (isPolyTime_const ((2 : ℕ), (2 : ℕ))) hR))
      (isPolyTime_ite (combineP hSub (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat)
        (isPolyTime_pair (isPolyTime_const ((2 : ℕ), (0 : ℕ)))
          (isPolyTime_pair hNR (isPolyTime_pair hCur (isPolyTime_pair hPushBit hEM))))
        (isPolyTime_ite (combineP hSub (isPolyTime_const (2 : ℕ)) isPolyTime_eqNat)
          (isPolyTime_ite hB hErr
            (isPolyTime_pair (isPolyTime_const ((3 : ℕ), (0 : ℕ)))
              (isPolyTime_pair hNR (isPolyTime_pair (isPolyTime_pair hSgn hVal) (isPolyTime_pair hNilB hEM)))))
          hErr))
  have hPh3 :=
    isPolyTime_ite (combineP hSub (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat)
      (isPolyTime_ite hB
        (isPolyTime_pair (isPolyTime_const ((3 : ℕ), (1 : ℕ))) hR)
        (isPolyTime_pair (isPolyTime_const ((3 : ℕ), (2 : ℕ))) hR))
      (isPolyTime_ite (combineP hSub (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat)
        (isPolyTime_pair (isPolyTime_const ((3 : ℕ), (0 : ℕ)))
          (isPolyTime_pair hNR (isPolyTime_pair hCur (isPolyTime_pair hPushBit hEM))))
        (isPolyTime_ite (combineP hSub (isPolyTime_const (2 : ℕ)) isPolyTime_eqNat)
          (isPolyTime_ite hB hErr
            (isPolyTime_ite (combineP hRem (isPolyTime_const (1 : ℕ)) isPolyTime_leNat)
              (isPolyTime_pair (isPolyTime_const ((4 : ℕ), (0 : ℕ)))
                (isPolyTime_pair (isPolyTime_pair hN (isPolyTime_const (0 : ℕ)))
                  (isPolyTime_pair (isPolyTime_const (false, (0 : ℕ)))
                    (isPolyTime_pair hNilB (isPolyTime_pair hNewEnt hMUn)))))
              (isPolyTime_pair (isPolyTime_const ((1 : ℕ), (0 : ℕ)))
                (isPolyTime_pair (isPolyTime_pair hN (combineP hRem (isPolyTime_const (1 : ℕ)) isPolyTime_subNat))
                  (isPolyTime_pair (isPolyTime_const (false, (0 : ℕ)))
                    (isPolyTime_pair hNilB (isPolyTime_pair hNewEnt hMUn)))))))
          hErr))
  have hPh4 :=
    isPolyTime_ite hB
      (isPolyTime_pair (isPolyTime_const ((4 : ℕ), (0 : ℕ)))
        (isPolyTime_pair hNR (isPolyTime_pair hCur
          (isPolyTime_pair hBits (isPolyTime_pair hEnt
            (combineP (isPolyTime_const [true]) hMUn isPolyTime_append))))))
      hErr
  exact isPolyTime_ite (combineP hPh (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat) hPh0
    (isPolyTime_ite (combineP hPh (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat) hPh1
      (isPolyTime_ite (combineP hPh (isPolyTime_const (2 : ℕ)) isPolyTime_eqNat) hPh2
        (isPolyTime_ite (combineP hPh (isPolyTime_const (3 : ℕ)) isPolyTime_eqNat) hPh3
          (isPolyTime_ite (combineP hPh (isPolyTime_const (4 : ℕ)) isPolyTime_eqNat) hPh4 hErr))))

private def decInv (k : ℕ) (st : DecState) : Prop :=
  st.1.1 ≤ 5 ∧ st.1.2 ≤ 2 ∧
  (bitEncode st.2.1.1).length ≤ k ∧
  (bitEncode st.2.1.2).length ≤ 2 * k ∧
  (bitEncode st.2.2.1.2).length ≤ k ∧
  st.2.2.2.1.length ≤ k ∧
  st.2.2.2.2.1.length ≤ k ∧
  (∀ e ∈ st.2.2.2.2.1, (bitEncode e.2.1).length ≤ k ∧ (bitEncode e.2.2).length ≤ k) ∧
  st.2.2.2.2.2.length ≤ k

private lemma decInv_step {k : ℕ} {st : DecState} (h : decInv k st) (b : Bool) :
    decInv (k + 1) (decStep st b) := by
  obtain ⟨hph, hsub, hn, hrem, hnum, hbits, hentL, hentB, hm⟩ := h
  have hval_lt : bitsToNat st.2.2.2.1.reverse < 2 ^ k := by
    have h1 := foldl_bitsToNatStep_lt st.2.2.2.1.reverse.reverse 0
    rw [zero_add, one_mul, List.length_reverse, List.length_reverse] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hbits)
  have hval_len : (bitEncode (bitsToNat st.2.2.2.1.reverse)).length ≤ k :=
    bitEncode_nat_le_of_lt_two_pow hval_lt
  have hsq_len : (bitEncode (bitsToNat st.2.2.2.1.reverse * bitsToNat st.2.2.2.1.reverse)).length ≤ 2 * k := by
    apply bitEncode_nat_le_of_lt_two_pow
    calc bitsToNat st.2.2.2.1.reverse * bitsToNat st.2.2.2.1.reverse
        < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' hval_lt hval_lt
      _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
  have hremSub : (bitEncode (st.2.1.2 - 1)).length ≤ 2 * (k + 1) :=
    le_trans (bitEncode_nat_le_of_le (Nat.sub_le _ 1)) (by omega)
  have h0len : (bitEncode (0 : ℕ)).length = 0 := rfl
  have herr : decInv (k + 1) decErr := by
    dsimp only [decInv, decErr]
    refine ⟨by omega, by omega, by rw [h0len]; omega, by rw [h0len]; omega,
      by rw [h0len]; omega, by simp, by simp, by intro e he; simp at he, by simp⟩
  have hentB' : ∀ e ∈ st.2.2.2.2.1, (bitEncode e.2.1).length ≤ k + 1 ∧ (bitEncode e.2.2).length ≤ k + 1 :=
    fun e he => ⟨le_trans (hentB e he).1 (Nat.le_succ k), le_trans (hentB e he).2 (Nat.le_succ k)⟩
  unfold decStep
  dsimp only
  split_ifs
  all_goals first
    | exact herr
    | (dsimp only [decInv]
       refine ⟨by omega, by omega, by omega, by (try rw [h0len]); omega,
         by (try rw [h0len]); omega,
         by (try simp only [List.length_nil, List.length_append, List.length_singleton]); omega,
         by (try simp only [List.length_append, List.length_singleton]); omega,
         ?_,
         by (try simp only [List.length_append, List.length_singleton]); omega⟩
       first
         | exact hentB'
         | (intro e he
            simp only [List.singleton_append, List.mem_cons] at he
            rcases he with rfl | hmem
            · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            · exact hentB' e hmem))

private lemma decInv_foldl (s : List Bool) : decInv s.length (s.foldl decStep decInit) := by
  have hgen : ∀ (l : List Bool) (k : ℕ) (st : DecState),
      decInv k st → decInv (k + l.length) (l.foldl decStep st) := by
    intro l
    induction l with
    | nil => intro k st h; simpa using h
    | cons b t ih =>
      intro k st h
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (k + 1) (decStep st b) (decInv_step h b)
      rwa [show k + 1 + t.length = k + (t.length + 1) by omega] at h1
  have h0 : decInv 0 decInit := by
    dsimp only [decInv, decInit]
    exact ⟨by omega, by omega, by rfl, by rfl, by rfl, by rfl, by rfl, by intro e he; simp at he, by rfl⟩
  simpa using hgen s 0 decInit h0

private lemma isPolyTime_decodeInst : IsPolyTime decodeInst := by
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl decStep decInit) := by
    refine isPolyTime_foldlCtx (isPolyTime_const decInit) isPolyTime_decStep
      (Polynomial.C 20 * Polynomial.X * Polynomial.X + Polynomial.C 100 * Polynomial.X + Polynomial.C 100) ?_
    intro a done rem
    change (bitEncode (done.foldl decStep decInit)).length ≤ _
    have hi := decInv_foldl done
    obtain ⟨hph, hsub, hn, hrem, hnum, hbits, hentL, hentB, hm⟩ := hi
    set st := done.foldl decStep decInit
    set N := (bitEncode (a, done ++ rem)).length
    have hkN : done.length ≤ N := by
      simp only [N, bitEncode_pair_len, bitEncode_listBool_len, List.length_append]; omega
    have hphB : (bitEncode st.1.1).length ≤ 3 := bitEncode_nat_le_of_lt_two_pow (by omega : st.1.1 < 2 ^ 3)
    have hsubB : (bitEncode st.1.2).length ≤ 2 := bitEncode_nat_le_of_lt_two_pow (by omega : st.1.2 < 2 ^ 2)
    have hentEnc : (bitEncode st.2.2.2.2.1).length ≤ st.2.2.2.2.1.length * (2 * (4 * done.length + 5) + 1) := by
      apply bitEncode_list_len_le st.2.2.2.2.1 (4 * done.length + 5)
      intro e he
      have hb1 : (bitEncode e.2.1).length ≤ done.length := (hentB e he).1
      have hb2 : (bitEncode e.2.2).length ≤ done.length := (hentB e he).2
      rcases e with ⟨eb, eu, ev⟩
      dsimp only at hb1 hb2 ⊢
      rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len]
      omega
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
      bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
      bitEncode_bool_len, bitEncode_listBool_len, bitEncode_listBool_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hRun := combineP (isPolyTime_const false) isPolyTime_id hFold
  have hOut : IsPolyTime (fun st : DecState => (st.2.1.1, (st.2.2.2.2.1.reverse, st.2.2.2.2.2))) :=
    isPolyTime_pair
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_fst)
      (isPolyTime_pair
        (isPolyTime_comp
          (isPolyTime_comp
            (isPolyTime_comp
              (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd)
              isPolyTime_snd)
            isPolyTime_fst)
          isPolyTime_reverse)
        (isPolyTime_comp
          (isPolyTime_comp
            (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd)
            isPolyTime_snd)
          isPolyTime_snd))
  unfold decodeInst
  exact isPolyTime_comp hRun hOut

/-! ### 2.3 Unary Arithmetic, List Product, Exponentiation, and Capped Bisection `nthRootPoly` -/

private def mulUnary (xs ys : List Bool) : List Bool :=
  xs.flatMap (fun _ => ys)

private lemma length_mulUnary (xs ys : List Bool) :
    (mulUnary xs ys).length = xs.length * ys.length := by
  simp [mulUnary, List.length_flatMap, List.map_const']

private lemma isPolyTime_mulUnary :
    IsPolyTime (fun p : List Bool × List Bool => mulUnary p.1 p.2) :=
  isPolyTime_flatMapCtx isPolyTime_fst (isPolyTime_comp isPolyTime_fst isPolyTime_snd)

private def powUnary : ℕ → List Bool → List Bool
  | 0, _ => [true]
  | k + 1, xs => mulUnary xs (powUnary k xs)

private lemma length_powUnary (k : ℕ) (xs : List Bool) :
    (powUnary k xs).length = xs.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powUnary, length_mulUnary, ih, pow_succ']

private lemma isPolyTime_powUnary (k : ℕ) : IsPolyTime (powUnary k) := by
  induction k with
  | zero => exact isPolyTime_const [true]
  | succ k ih => exact combineP isPolyTime_id ih isPolyTime_mulUnary

private def makeUnaryFromBound (boundUn : List Bool) (k : ℕ) : List Bool :=
  boundUn.zipIdx.flatMap (fun p => if decide (p.2 < k) then [true] else [])

private lemma length_makeUnaryFromBound (boundUn : List Bool) (k : ℕ) (hk : k ≤ boundUn.length) :
    (makeUnaryFromBound boundUn k).length = k := by
  have hgen : ∀ (l : List Bool) (s : ℕ),
      ((l.zipIdx s).flatMap (fun p => if decide (p.2 < k) then [true] else [])).length =
        if s < k then min (k - s) l.length else 0 := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons b t ih =>
      intro s
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_cons]
      rw [ih (s + 1)]
      by_cases h1 : s < k
      · rw [if_pos (decide_eq_true h1), if_pos h1, List.length_singleton]
        by_cases h2 : s + 1 < k
        · rw [if_pos h2]; omega
        · rw [if_neg h2]; omega
      · rw [if_neg (by simp [h1]), if_neg h1, if_neg (by omega)]; rfl
  unfold makeUnaryFromBound
  rw [hgen boundUn 0]
  by_cases h0 : 0 < k
  · rw [if_pos h0]; omega
  · rw [if_neg h0]; omega

private lemma isPolyTime_makeUnaryFromBound :
    IsPolyTime (fun p : List Bool × ℕ => makeUnaryFromBound p.1 p.2) := by
  have hFn : IsPolyTime (fun q : (List Bool × ℕ) × (Bool × ℕ) =>
      if decide (q.2.2 < q.1.2) then [true] else ([] : List Bool)) :=
    isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_ltNat)
      (isPolyTime_const [true]) (isPolyTime_const ([] : List Bool))
  unfold makeUnaryFromBound
  exact isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_zipIdx) hFn


/-! ## Part 2: Permanent Identities, Bipartite Matching, Binary Expansion, and Degree Splitting -/

/-! ### 2.1 Sparse Matrix `matOf` and Universal Rank-1 Permanent Expansion -/

private def edgeSum (edges : List (ℕ × (ℕ × ℕ))) (i j : ℕ) : ℚ :=
  (edges.map fun e => if e.1 = i ∧ e.2.1 = j then (e.2.2 : ℚ) else 0).sum

private def matOf (N : ℕ) (edges : List (ℕ × (ℕ × ℕ))) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j => (if i = j then (1 : ℚ) else 0) + edgeSum edges i.val j.val

private def matOf1 (N : ℕ) (edges : List (ℕ × ℕ)) : Matrix (Fin N) (Fin N) ℚ :=
  matOf N (edges.map fun e => (e.1, (e.2, 1)))

private lemma edgeSum_nil (i j : ℕ) : edgeSum [] i j = 0 := rfl

private lemma edgeSum_cons (e : ℕ × (ℕ × ℕ)) (es : List (ℕ × (ℕ × ℕ))) (i j : ℕ) :
    edgeSum (e :: es) i j = (if e.1 = i ∧ e.2.1 = j then (e.2.2 : ℚ) else 0) + edgeSum es i j := rfl

private lemma edgeSum_append (e1 e2 : List (ℕ × (ℕ × ℕ))) (i j : ℕ) :
    edgeSum (e1 ++ e2) i j = edgeSum e1 i j + edgeSum e2 i j := by
  unfold edgeSum; rw [List.map_append, List.sum_append]

private lemma edgeSum_perm {e1 e2 : List (ℕ × (ℕ × ℕ))} (h : e1.Perm e2) (i j : ℕ) :
    edgeSum e1 i j = edgeSum e2 i j :=
  (h.map _).sum_eq

private lemma matOf_perm {N : ℕ} {e1 e2 : List (ℕ × (ℕ × ℕ))} (h : e1.Perm e2) :
    matOf N e1 = matOf N e2 := by
  ext i j; simp [matOf, edgeSum_perm h]

private lemma matOf1_perm {N : ℕ} {e1 e2 : List (ℕ × ℕ)} (h : e1.Perm e2) :
    matOf1 N e1 = matOf1 N e2 :=
  matOf_perm (h.map _)

private lemma matOf_transpose (N : ℕ) (edges : List (ℕ × (ℕ × ℕ))) :
    (matOf N edges).transpose = matOf N (edges.map fun e => (e.2.1, (e.1, e.2.2))) := by
  ext i j
  simp only [Matrix.transpose_apply, matOf, Matrix.of_apply, edgeSum, List.map_map]
  congr 1
  · by_cases h : i = j <;> simp [h, eq_comm]
  · congr 1
    apply List.map_congr_left
    intro e _
    simp [and_comm]

private lemma matOf1_transpose (N : ℕ) (edges : List (ℕ × ℕ)) :
    (matOf1 N edges).transpose = matOf1 N (edges.map Prod.swap) := by
  unfold matOf1
  rw [matOf_transpose, List.map_map, List.map_map]
  rfl

private lemma permanent_submatrix_perm_left {l : ℕ} (W : Matrix (Fin l) (Fin l) ℚ)
    (σ : Equiv.Perm (Fin l)) :
    (Matrix.of fun i j => W (σ i) j).permanent = W.permanent := by
  unfold Matrix.permanent
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => by
    apply Finset.prod_congr rfl
    intro i _
    rfl

private def extendPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (τ.symm i).castSucc)
  left_inv := fun k => Fin.lastCases (by simp) (fun i => by simp) k
  right_inv := fun k => Fin.lastCases (by simp) (fun i => by simp) k

private lemma extendPerm_last {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    extendPerm τ (Fin.last n) = Fin.last n := by
  simp [extendPerm]

private lemma extendPerm_castSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm τ i.castSucc = (τ i).castSucc := by
  simp [extendPerm]

private lemma extendPerm_inj {n : ℕ} : Function.Injective (@extendPerm n) := by
  intro τ₁ τ₂ h
  ext i
  have := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => p i.castSucc) h
  simp only [extendPerm_castSucc] at this
  exact congrArg Fin.val (Fin.castSucc_inj.mp this)

private lemma exists_extendPerm_of_fix_last {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) :
    ∃ τ : Equiv.Perm (Fin n), extendPerm τ = σ := by
  have hlt : ∀ i : Fin n, σ i.castSucc ≠ Fin.last n := fun i he =>
    Fin.castSucc_ne_last i (σ.injective (he.trans h.symm))
  have hlt_symm : ∀ i : Fin n, σ.symm i.castSucc ≠ Fin.last n := fun i he =>
    Fin.castSucc_ne_last i (σ.symm.injective (he.trans (Equiv.symm_apply_eq σ |>.mpr h.symm).symm))
  let τ : Equiv.Perm (Fin n) := {
    toFun := fun i => (σ i.castSucc).castPred (hlt i)
    invFun := fun i => (σ.symm i.castSucc).castPred (hlt_symm i)
    left_inv := fun i => by
      apply Fin.castSucc_injective
      simp [Fin.castSucc_castPred]
    right_inv := fun i => by
      apply Fin.castSucc_injective
      simp [Fin.castSucc_castPred]
  }
  refine ⟨τ, ?_⟩
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp [extendPerm_last, h]
  · intro i
    simp [extendPerm_castSucc, τ, Fin.castSucc_castPred]

private lemma permanent_rankOne_col {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ)
    (i₀ : Fin n) (w : ℚ) (r : Fin n → ℚ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hBB : ∀ i j : Fin n, M i.castSucc j.castSucc = B i j)
    (hCol : ∀ i : Fin n, M i.castSucc (Fin.last n) = if i = i₀ then w else 0)
    (hRow : ∀ j : Fin n, M (Fin.last n) j.castSucc = r j)
    (hLast : M (Fin.last n) (Fin.last n) = 1) :
    M.permanent = (Matrix.of fun i j => B i j + if i = i₀ then w * r j else 0).permanent := by
  classical
  let s0 : Finset (Equiv.Perm (Fin (n + 1))) := Finset.univ.filter fun σ => σ (Fin.last n) = Fin.last n
  let s1 : Finset (Equiv.Perm (Fin (n + 1))) := Finset.univ.filter fun σ => σ (Fin.last n) = i₀.castSucc
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_filter]
    intro σ _ h0 h1
    exact (Fin.castSucc_ne_last i₀) (h1.symm.trans h0)
  have hsum_split : M.permanent =
      (∑ σ ∈ s0, ∏ k, M (σ k) k) + (∑ σ ∈ s1, ∏ k, M (σ k) k) := by
    unfold Matrix.permanent
    rw [← Finset.sum_union hdisj]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro σ _ hnot
    simp only [s0, s1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last n))
    have hcast : ∃ i : Fin n, σ (Fin.last n) = i.castSucc :=
      ⟨(σ (Fin.last n)).castPred hnot.1, (Fin.castSucc_castPred _ _).symm⟩
    rcases hcast with ⟨i, hi⟩
    rw [hi, hCol i]
    have hne : i ≠ i₀ := fun he => hnot.2 (hi.trans (congrArg Fin.castSucc he))
    simp [hne]
  have hs0 : ∑ σ ∈ s0, ∏ k, M (σ k) k = ∑ τ : Equiv.Perm (Fin n), ∏ j : Fin n, B (τ j) j := by
    symm
    refine Finset.sum_bij (fun τ _ => extendPerm τ) ?_ (fun _ _ _ _ h => extendPerm_inj h) ?_ ?_
    · intro τ _
      simp [s0, extendPerm_last]
    · intro σ hσ
      simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨τ, rfl⟩ := exists_extendPerm_of_fix_last σ hσ
      exact ⟨τ, Finset.mem_univ _, rfl⟩
    · intro τ _
      rw [Fin.prod_univ_castSucc, extendPerm_last, hLast, mul_one]
      apply Finset.prod_congr rfl
      intro j _
      rw [extendPerm_castSucc, hBB]
  let sw : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀.castSucc (Fin.last n)
  have hs1 : ∑ σ ∈ s1, ∏ k, M (σ k) k =
      ∑ τ : Equiv.Perm (Fin n),
        w * r (τ.symm i₀) * ∏ j ∈ Finset.univ.erase (τ.symm i₀), B (τ j) j := by
    symm
    refine Finset.sum_bij (fun τ _ => sw * extendPerm τ) ?_ ?_ ?_ ?_
    · intro τ _
      simp [s1, sw, extendPerm_last]
    · intro τ₁ _ τ₂ _ h
      exact extendPerm_inj (mul_left_cancel h)
    · intro σ hσ
      simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hfix : (sw * σ) (Fin.last n) = Fin.last n := by
        simp [sw, hσ]
      obtain ⟨τ, hτ⟩ := exists_extendPerm_of_fix_last (sw * σ) hfix
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      calc sw * extendPerm τ = sw * (sw * σ) := by rw [hτ]
        _ = (sw * sw) * σ := (mul_assoc _ _ _).symm
        _ = σ := by simp [sw]
    · intro τ _
      rw [Fin.prod_univ_castSucc]
      have hlast_app : (sw * extendPerm τ) (Fin.last n) = i₀.castSucc := by
        simp [sw, extendPerm_last]
      rw [hlast_app, hCol i₀, if_pos rfl]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (τ.symm i₀))]
      have hhit : (sw * extendPerm τ) (τ.symm i₀).castSucc = Fin.last n := by
        simp [sw, extendPerm_castSucc]
      rw [hhit, hRow (τ.symm i₀)]
      have hrest : ∏ j ∈ Finset.univ.erase (τ.symm i₀), M ((sw * extendPerm τ) j.castSucc) j.castSucc =
          ∏ j ∈ Finset.univ.erase (τ.symm i₀), B (τ j) j := by
        apply Finset.prod_congr rfl
        intro j hj
        have hjne : j ≠ τ.symm i₀ := Finset.ne_of_mem_erase hj
        have hτne : τ j ≠ i₀ := fun he => hjne (by rw [← he]; simp)
        have hsw_app : sw (τ j).castSucc = (τ j).castSucc :=
          Equiv.swap_apply_of_ne_of_ne (fun h => hτne (Fin.castSucc_inj.mp h)) (Fin.castSucc_ne_last _)
        change M (sw (extendPerm τ j.castSucc)) j.castSucc = B (τ j) j
        rw [extendPerm_castSucc, hsw_app, hBB]
      rw [hrest]
      ring
  rw [hsum_split, hs0, hs1, ← Finset.sum_add_distrib]
  unfold Matrix.permanent
  apply Finset.sum_congr rfl
  intro τ _
  let j₀ := τ.symm i₀
  rw [← Finset.mul_prod_erase Finset.univ (fun j => B (τ j) j) (Finset.mem_univ j₀)]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (Matrix.of fun i j => B i j + if i = i₀ then w * r j else 0) (τ j) j)
    (Finset.mem_univ j₀)]
  have hrest : ∏ j ∈ Finset.univ.erase j₀,
      (Matrix.of fun i j => B i j + if i = i₀ then w * r j else 0) (τ j) j =
      ∏ j ∈ Finset.univ.erase j₀, B (τ j) j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hjne : j ≠ j₀ := Finset.ne_of_mem_erase hj
    have hτne : τ j ≠ i₀ := fun he => hjne (by simp [j₀, ← he])
    simp [hτne]
  rw [hrest]
  simp only [Matrix.of_apply, j₀, Equiv.apply_symm_apply, ↓reduceIte]
  ring

private lemma list_mul_sum (c : ℚ) (xs : List ℚ) : c * xs.sum = (xs.map (c * ·)).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

private lemma matOf_elim_last (N : ℕ) (baseEdges : List (ℕ × (ℕ × ℕ)))
    (hbase : ∀ e ∈ baseEdges, e.1 < N ∧ e.2.1 < N)
    (i₀ : ℕ) (hi₀ : i₀ < N) (w : ℕ)
    (outEdges : List (ℕ × ℕ)) (hout : ∀ p ∈ outEdges, p.1 < N) :
    (matOf (N + 1) (baseEdges ++ [(i₀, (N, w))] ++ outEdges.map fun p => (N, p))).permanent =
    (matOf N (baseEdges ++ outEdges.map fun p => (i₀, (p.1, w * p.2)))).permanent := by
  let B := matOf N baseEdges
  let r : Fin N → ℚ := fun j =>
    (outEdges.map fun p => if p.1 = j.val then (p.2 : ℚ) else 0).sum
  have hcol0 : ∀ (es : List (ℕ × (ℕ × ℕ))), (∀ e ∈ es, e.2.1 < N) → ∀ i, edgeSum es i N = 0 := by
    intro es hes i
    unfold edgeSum
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    have hlt := hes e he
    have hne : e.2.1 ≠ N := by omega
    simp [hne]
  have hrow0 : ∀ (es : List (ℕ × (ℕ × ℕ))), (∀ e ∈ es, e.1 < N) → ∀ j, edgeSum es N j = 0 := by
    intro es hes j
    unfold edgeSum
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    have hlt := hes e he
    have hne : e.1 ≠ N := by omega
    simp [hne]
  have hout_row : ∀ i < N, ∀ j, edgeSum (outEdges.map fun p => (N, p)) i j = 0 := by
    intro i hi j
    unfold edgeSum
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    rcases List.mem_map.mp he with ⟨p, _, rfl⟩
    have hne : N ≠ i := by omega
    simp [hne]
  have hperm := permanent_rankOne_col B ⟨i₀, hi₀⟩ (w : ℚ) r
    (matOf (N + 1) (baseEdges ++ [(i₀, (N, w))] ++ outEdges.map fun p => (N, p)))
    (by
      intro i j
      simp only [matOf, Matrix.of_apply, edgeSum_append, edgeSum_cons, edgeSum_nil, Fin.castSucc_inj,
        Fin.val_castSucc, B]
      have h1 : N ≠ j.val := by omega
      have h2 := hout_row i.val i.isLt j.val
      simp [h1, h2])
    (by
      intro i
      simp only [matOf, Matrix.of_apply, edgeSum_append, edgeSum_cons, edgeSum_nil,
        Fin.val_castSucc, Fin.val_last]
      have hne : i.castSucc ≠ Fin.last N := Fin.castSucc_ne_last i
      have h1 := hcol0 baseEdges (fun e he => (hbase e he).2) i.val
      have h2 := hout_row i.val i.isLt N
      have hiff : i₀ = i.val ↔ i = ⟨i₀, hi₀⟩ := by
        constructor
        · intro h; exact Fin.ext h.symm
        · intro h; exact (congrArg Fin.val h).symm
      simp [hne, h1, h2, hiff])
    (by
      intro j
      simp only [matOf, Matrix.of_apply, edgeSum_append, edgeSum_cons, edgeSum_nil,
        Fin.val_castSucc, Fin.val_last, r]
      have hne : Fin.last N ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      have h1 := hrow0 baseEdges (fun e he => (hbase e he).1) j.val
      have h2 : i₀ ≠ N := by omega
      simp only [hne, ↓reduceIte, h1, h2, false_and, zero_add, add_zero]
      unfold edgeSum
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      simp)
    (by
      simp only [matOf, Matrix.of_apply, edgeSum_append, edgeSum_cons, edgeSum_nil, Fin.val_last,
        ↓reduceIte]
      have h1 := hrow0 baseEdges (fun e he => (hbase e he).1) N
      have h2 : i₀ ≠ N := by omega
      have h3 : edgeSum (outEdges.map fun p => (N, p)) N N = 0 :=
        hcol0 _ (fun e he => by rcases List.mem_map.mp he with ⟨p, hp, rfl⟩; exact hout p hp) N
      rw [h1, h3]
      split_ifs with h
      · exact absurd h.1 h2
      · ring)
  rw [hperm]
  congr 1
  ext i j
  simp only [Matrix.of_apply, matOf, edgeSum_append, B, r]
  have hmul_sum : (if i = ⟨i₀, hi₀⟩ then (w : ℚ) * (outEdges.map fun p => if p.1 = j.val then (p.2 : ℚ) else 0).sum else 0) =
      edgeSum (outEdges.map fun p => (i₀, (p.1, w * p.2))) i.val j.val := by
    unfold edgeSum
    rw [List.map_map]
    by_cases hi : i = ⟨i₀, hi₀⟩
    · have hiv : i₀ = i.val := (congrArg Fin.val hi).symm
      rw [if_pos hi, list_mul_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, hiv, true_and]
      split_ifs <;> simp [Nat.cast_mul]
    · have hiv : i₀ ≠ i.val := fun h => hi (Fin.ext h.symm)
      rw [if_neg hi]
      symm
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
      simp [hiv]
  rw [hmul_sum, add_assoc]

/-! ### 2.2 Augmenting-Path BFS Bipartite Matching with Hall/Pigeonhole Soundness -/

private def adjAt (l : ℕ) (adj : List Bool) (i j : ℕ) : Bool :=
  adj[i * l + j]?.getD false

private abbrev get0 (xs : List ℕ) (j : ℕ) : ℕ := xs[j]?.getD 0

private def setAt (xs : List ℕ) (idx val : ℕ) : List ℕ :=
  xs.zipIdx.map fun p => if decide (p.2 = idx) then val else p.1

private lemma length_setAt (xs : List ℕ) (idx val : ℕ) : (setAt xs idx val).length = xs.length := by
  simp [setAt]

private lemma get0_setAt (xs : List ℕ) (idx val j : ℕ) (hj : j < xs.length) :
    get0 (setAt xs idx val) j = if j = idx then val else get0 xs j := by
  have hj' : j < (setAt xs idx val).length := by rw [length_setAt]; exact hj
  unfold get0
  rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj]
  simp only [Option.getD_some, setAt, List.getElem_map, List.getElem_zipIdx, zero_add]
  by_cases h : j = idx <;> simp [h]

private def findIdxVal (xs : List ℕ) (target : ℕ) : ℕ :=
  xs.zipIdx.foldl (fun acc p => if decide (p.1 = target) then p.2 else acc) 0

private lemma findIdxVal_spec (xs : List ℕ) (target : ℕ)
    (h : ∃ c : Fin xs.length, get0 xs c.val = target) :
    findIdxVal xs target < xs.length ∧ get0 xs (findIdxVal xs target) = target := by
  have hgen : ∀ (ys : List (ℕ × ℕ)) (acc : ℕ),
      (∀ p ∈ ys, p.2 < xs.length ∧ get0 xs p.2 = p.1) →
      ((acc < xs.length ∧ get0 xs acc = target) ∨ (∃ p ∈ ys, p.1 = target)) →
      let res := ys.foldl (fun a p => if decide (p.1 = target) then p.2 else a) acc
      res < xs.length ∧ get0 xs res = target := by
    intro ys
    induction ys with
    | nil =>
      intro acc _ hcond
      rcases hcond with h1 | ⟨p, hp, _⟩
      · exact h1
      · cases hp
    | cons p t ih =>
      intro acc hys hcond
      simp only [List.foldl_cons]
      have hp_prop := hys p (by simp)
      have ht_prop : ∀ q ∈ t, q.2 < xs.length ∧ get0 xs q.2 = q.1 :=
        fun q hq => hys q (by simp [hq])
      by_cases hpt : p.1 = target
      · rw [if_pos (decide_eq_true hpt)]
        exact ih p.2 ht_prop (Or.inl ⟨hp_prop.1, hp_prop.2.trans hpt⟩)
      · rw [if_neg (by simp [hpt])]
        refine ih acc ht_prop ?_
        rcases hcond with h1 | ⟨q, hq, hqt⟩
        · exact Or.inl h1
        · rcases List.mem_cons.mp hq with rfl | hqt'
          · exact absurd hqt hpt
          · exact Or.inr ⟨q, hqt', hqt⟩
  unfold findIdxVal
  apply hgen xs.zipIdx 0
  · intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    simp only [List.length_zipIdx] at hk
    simp [get0, List.getElem_zipIdx, hk]
  · rcases h with ⟨c, hc⟩
    right
    refine ⟨(get0 xs c.val, c.val), ?_, hc⟩
    rw [List.mem_iff_getElem]
    exact ⟨c.val, by simp, by simp [get0, List.getElem_zipIdx]⟩

private def bfsOneCol (l : ℕ) (adj : List Bool) (matchCol colPar : List ℕ) (j : ℕ) : ℕ :=
  colPar.zipIdx.foldl (fun acc p =>
    if decide (acc = 0) then
      let c := p.2
      let mc := get0 matchCol c
      if decide (p.1 ≠ 0) && decide (mc ≠ 0) && adjAt l adj (mc - 1) j then mc else 0
    else acc) 0

private def bfsStep (l : ℕ) (adj : List Bool) (matchCol colPar : List ℕ) : List ℕ :=
  colPar.zipIdx.map fun p => if decide (p.1 = 0) then bfsOneCol l adj matchCol colPar p.2 else p.1

private lemma length_bfsStep (l : ℕ) (adj : List Bool) (matchCol colPar : List ℕ) :
    (bfsStep l adj matchCol colPar).length = colPar.length := by
  simp [bfsStep]

private lemma get0_bfsStep (l : ℕ) (adj : List Bool) (matchCol colPar : List ℕ)
    (j : ℕ) (hj : j < colPar.length) :
    get0 (bfsStep l adj matchCol colPar) j =
      if get0 colPar j = 0 then bfsOneCol l adj matchCol colPar j else get0 colPar j := by
  have hj' : j < (bfsStep l adj matchCol colPar).length := by rw [length_bfsStep]; exact hj
  unfold get0
  rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj]
  simp only [Option.getD_some, bfsStep, List.getElem_map, List.getElem_zipIdx, zero_add]
  by_cases h : colPar[j]'hj = 0 <;> simp [h]

private lemma bfsOneCol_spec (l : ℕ) (adj : List Bool) (matchCol colPar : List ℕ)
    (hcl : colPar.length = l) (j : ℕ) :
    (bfsOneCol l adj matchCol colPar j = 0 →
      ∀ c : Fin l, get0 colPar c.val ≠ 0 → get0 matchCol c.val ≠ 0 →
        adjAt l adj (get0 matchCol c.val - 1) j = false) ∧
    (bfsOneCol l adj matchCol colPar j ≠ 0 →
      ∃ c : Fin l, get0 colPar c.val ≠ 0 ∧ get0 matchCol c.val = bfsOneCol l adj matchCol colPar j ∧
        adjAt l adj (bfsOneCol l adj matchCol colPar j - 1) j = true) := by
  have hgen : ∀ (ys : List (ℕ × ℕ)) (acc : ℕ),
      (∀ p ∈ ys, p.2 < l ∧ get0 colPar p.2 = p.1) →
      (acc ≠ 0 → ∃ c : Fin l, get0 colPar c.val ≠ 0 ∧ get0 matchCol c.val = acc ∧
        adjAt l adj (acc - 1) j = true) →
      let res := ys.foldl (fun a p =>
        if decide (a = 0) then
          let mc := get0 matchCol p.2
          if decide (p.1 ≠ 0) && decide (mc ≠ 0) && adjAt l adj (mc - 1) j then mc else 0
        else a) acc
      (res = 0 → acc = 0 ∧ ∀ p ∈ ys, p.1 ≠ 0 → get0 matchCol p.2 ≠ 0 →
        adjAt l adj (get0 matchCol p.2 - 1) j = false) ∧
      (res ≠ 0 → ∃ c : Fin l, get0 colPar c.val ≠ 0 ∧ get0 matchCol c.val = res ∧
        adjAt l adj (res - 1) j = true) := by
    intro ys
    induction ys with
    | nil =>
      intro acc _ hacc
      exact ⟨fun h0 => ⟨h0, fun _ hp => nomatch hp⟩, hacc⟩
    | cons p t ih =>
      intro acc hys hacc
      simp only [List.foldl_cons]
      have hp := hys p (by simp)
      have ht : ∀ q ∈ t, q.2 < l ∧ get0 colPar q.2 = q.1 := fun q hq => hys q (by simp [hq])
      by_cases ha0 : acc = 0
      · rw [if_pos (decide_eq_true ha0)]
        let mc := get0 matchCol p.2
        by_cases hcond : (decide (p.1 ≠ 0) && decide (mc ≠ 0) && adjAt l adj (mc - 1) j) = true
        · rw [if_pos hcond]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hstep : mc ≠ 0 → ∃ c : Fin l, get0 colPar c.val ≠ 0 ∧ get0 matchCol c.val = mc ∧
              adjAt l adj (mc - 1) j = true := fun _ =>
            ⟨⟨p.2, hp.1⟩, by rw [hp.2]; exact hcond.1.1, rfl, hcond.2⟩
          obtain ⟨h1, h2⟩ := ih mc ht hstep
          exact ⟨fun h0 => absurd (h1 h0).1 hcond.1.2, h2⟩
        · rw [if_neg hcond]
          obtain ⟨h1, h2⟩ := ih 0 ht (fun h => absurd rfl h)
          refine ⟨fun h0 => ⟨ha0, fun q hq hq1 hq2 => ?_⟩, h2⟩
          rcases List.mem_cons.mp hq with rfl | hqt
          · by_contra hne
            have ht' : adjAt l adj (mc - 1) j = true := Bool.eq_true_of_not_eq_false hne
            exact hcond (by simp [hq1, hq2, ht', mc])
          · exact (h1 h0).2 q hqt hq1 hq2
      · rw [if_neg (by simp [ha0])]
        obtain ⟨h1, h2⟩ := ih acc ht hacc
        exact ⟨fun h0 => absurd (h1 h0).1 ha0, h2⟩
  unfold bfsOneCol
  obtain ⟨h1, h2⟩ := hgen colPar.zipIdx 0
    (fun p hp => by
      rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      simp only [List.length_zipIdx] at hk
      simp only [List.getElem_zipIdx, zero_add]
      exact ⟨by omega, by simp [get0, List.getElem?_eq_getElem hk]⟩)
    (fun h => absurd rfl h)
  refine ⟨fun h0 c hc hmc => ?_, h2⟩
  have hmem : (get0 colPar c.val, c.val) ∈ colPar.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨c.val, by simp [hcl], by simp [get0, List.getElem_zipIdx, List.getElem?_eq_getElem (by omega : c.val < colPar.length)]⟩
  exact (h1 h0).2 _ hmem hc hmc

private def findFreeCol (matchCol colPar : List ℕ) : Bool × ℕ :=
  colPar.zipIdx.foldl (fun acc p =>
    if acc.1 then acc
    else if decide (p.1 ≠ 0) && decide (get0 matchCol p.2 = 0) then (true, p.2)
    else acc) (false, 0)

private lemma findFreeCol_spec (l : ℕ) (matchCol colPar : List ℕ)
    (hcl : colPar.length = l) :
    ((findFreeCol matchCol colPar).1 = true →
      (findFreeCol matchCol colPar).2 < l ∧
      get0 colPar (findFreeCol matchCol colPar).2 ≠ 0 ∧
      get0 matchCol (findFreeCol matchCol colPar).2 = 0) ∧
    ((findFreeCol matchCol colPar).1 = false →
      ∀ c : Fin l, get0 colPar c.val ≠ 0 → get0 matchCol c.val ≠ 0) := by
  have hgen : ∀ (ys : List (ℕ × ℕ)) (acc : Bool × ℕ),
      (∀ p ∈ ys, p.2 < l ∧ get0 colPar p.2 = p.1) →
      (acc.1 = true → acc.2 < l ∧ get0 colPar acc.2 ≠ 0 ∧ get0 matchCol acc.2 = 0) →
      let res := ys.foldl (fun a p =>
        if a.1 then a
        else if decide (p.1 ≠ 0) && decide (get0 matchCol p.2 = 0) then (true, p.2)
        else a) acc
      (res.1 = true → res.2 < l ∧ get0 colPar res.2 ≠ 0 ∧ get0 matchCol res.2 = 0) ∧
      (res.1 = false → acc.1 = false ∧ ∀ p ∈ ys, p.1 ≠ 0 → get0 matchCol p.2 ≠ 0) := by
    intro ys
    induction ys with
    | nil =>
      intro acc _ hacc
      exact ⟨hacc, fun hf => ⟨hf, fun _ hp => nomatch hp⟩⟩
    | cons p t ih =>
      intro acc hys hacc
      simp only [List.foldl_cons]
      have hp := hys p (by simp)
      have ht : ∀ q ∈ t, q.2 < l ∧ get0 colPar q.2 = q.1 := fun q hq => hys q (by simp [hq])
      cases ha1 : acc.1 with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨h1, h2⟩ := ih acc ht hacc
        exact ⟨h1, fun hf => absurd (h2 hf).1 (by simp [ha1])⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hc : (decide (p.1 ≠ 0) && decide (get0 matchCol p.2 = 0)) = true
        · rw [if_pos hc]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hst : true = true → p.2 < l ∧ get0 colPar p.2 ≠ 0 ∧ get0 matchCol p.2 = 0 :=
            fun _ => ⟨hp.1, by rw [hp.2]; exact hc.1, hc.2⟩
          obtain ⟨h1, h2⟩ := ih (true, p.2) ht hst
          exact ⟨h1, fun hf => absurd (h2 hf).1 (by simp)⟩
        · rw [if_neg hc]
          obtain ⟨h1, h2⟩ := ih acc ht (fun ht' => absurd ht' (by simp [ha1]))
          refine ⟨h1, fun hf => ⟨trivial, fun q hq hq1 => ?_⟩⟩
          rcases List.mem_cons.mp hq with rfl | hqt
          · intro h0; exact hc (by simp [hq1, h0])
          · exact (h2 hf).2 q hqt hq1
  unfold findFreeCol
  obtain ⟨h1, h2⟩ := hgen colPar.zipIdx (false, 0)
    (fun p hp => by
      rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
      simp only [List.length_zipIdx] at hk
      simp only [List.getElem_zipIdx, zero_add]
      exact ⟨by omega, by simp [get0, List.getElem?_eq_getElem hk]⟩)
    (fun h => by cases h)
  refine ⟨h1, fun hf c hc => ?_⟩
  have hmem : (get0 colPar c.val, c.val) ∈ colPar.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨c.val, by simp [hcl], by simp [get0, List.getElem_zipIdx, List.getElem?_eq_getElem (by omega : c.val < colPar.length)]⟩
  exact (h2 hf).2 _ hmem hc

private def augBackStep (r : ℕ) (colPar : List ℕ) (st : Bool × (ℕ × List ℕ)) : Bool × (ℕ × List ℕ) :=
  if st.1 then st
  else
    let curCol := st.2.1
    let mc := st.2.2
    let v := get0 colPar curCol
    if decide (v = r + 1) then (true, (0, setAt mc curCol (r + 1)))
    else
      let prevCol := findIdxVal mc v
      (false, (prevCol, setAt (setAt mc curCol v) prevCol 0))

private def matchRowStep (l : ℕ) (lUn : List Bool) (adj : List Bool)
    (st : Bool × List ℕ) (r : ℕ) : Bool × List ℕ :=
  if !st.1 then st
  else
    let mc := st.2
    let colPar0 := (List.range lUn.length).map fun j => if adjAt l adj r j then r + 1 else 0
    let colPar := lUn.foldl (fun cp _ => bfsStep l adj mc cp) colPar0
    let fc := findFreeCol mc colPar
    if !fc.1 then (false, mc)
    else
      let res := (lUn ++ [true]).foldl (fun bst _ => augBackStep r colPar bst) (false, (fc.2, mc))
      (true, res.2.2)

private def findMatching (l : ℕ) (lUn : List Bool) (adj : List Bool) : Bool × List ℕ :=
  (List.range lUn.length).foldl (matchRowStep l lUn adj) (true, lUn.map fun _ => 0)

private def ValidPartialMatching (l r : ℕ) (adj : List Bool) (mc : List ℕ) : Prop :=
  mc.length = l ∧
  (∀ c : Fin l, get0 mc c.val ≠ 0 →
    get0 mc c.val ≤ r ∧ adjAt l adj (get0 mc c.val - 1) c.val = true) ∧
  (∀ c1 c2 : Fin l, get0 mc c1.val ≠ 0 → get0 mc c1.val = get0 mc c2.val → c1 = c2) ∧
  (∀ i < r, ∃ c : Fin l, get0 mc c.val = i + 1)

private def ValidColPar (l r d : ℕ) (adj : List Bool) (mc colPar : List ℕ) : Prop :=
  colPar.length = l ∧
  ∃ dist : Fin l → ℕ, ∀ j : Fin l, get0 colPar j.val ≠ 0 →
    dist j ≤ d ∧
    get0 colPar j.val ≤ r + 1 ∧
    adjAt l adj (get0 colPar j.val - 1) j.val = true ∧
    (get0 colPar j.val = r + 1 ∨
      ∃ c : Fin l, get0 mc c.val = get0 colPar j.val ∧
        get0 colPar c.val ≠ 0 ∧ dist c < dist j)

private lemma validColPar_step (l r d : ℕ) (adj : List Bool) (mc colPar : List ℕ)
    (hvp : ValidColPar l r d adj mc colPar)
    (hmc_le : ∀ c : Fin l, get0 mc c.val ≠ 0 → get0 mc c.val ≤ r) :
    ValidColPar l r (d + 1) adj mc (bfsStep l adj mc colPar) := by
  obtain ⟨hcl, dist, hdist⟩ := hvp
  refine ⟨by rw [length_bfsStep, hcl], fun j => if get0 colPar j.val ≠ 0 then dist j else d + 1, ?_⟩
  intro j hj
  dsimp only
  rw [get0_bfsStep l adj mc colPar j.val (by omega)] at hj ⊢
  by_cases h0 : get0 colPar j.val = 0
  · rw [if_pos h0] at hj ⊢
    rw [if_neg (by simp [h0])]
    obtain ⟨c, hcnz, hmce, hadj⟩ := (bfsOneCol_spec l adj mc colPar hcl j.val).2 hj
    have hmc_nz : get0 mc c.val ≠ 0 := by rw [hmce]; exact hj
    have hmc_r : get0 mc c.val ≤ r := hmc_le c hmc_nz
    have hcd := hdist c hcnz
    refine ⟨le_refl _, by omega, hadj, Or.inr ⟨c, hmce, ?_, ?_⟩⟩
    · rw [get0_bfsStep l adj mc colPar c.val (by omega), if_neg hcnz]; exact hcnz
    · rw [if_pos hcnz]; omega
  · rw [if_neg h0] at hj ⊢
    rw [if_pos h0]
    obtain ⟨hd, hle, hadj, hpar⟩ := hdist j h0
    refine ⟨by omega, hle, hadj, ?_⟩
    rcases hpar with hr1 | ⟨c, hmc_c, hcnz, hlt⟩
    · exact Or.inl hr1
    · right
      refine ⟨c, hmc_c, ?_, ?_⟩
      · rw [get0_bfsStep l adj mc colPar c.val (by omega), if_neg hcnz]; exact hcnz
      · rw [if_pos hcnz]; exact hlt

private lemma bfs_fixedpoint (l : ℕ) (adj : List Bool) (mc colPar0 : List ℕ)
    (hcl0 : colPar0.length = l) (xs : List Bool) (hxl : xs.length = l) :
    let colPar := xs.foldl (fun cp _ => bfsStep l adj mc cp) colPar0
    colPar.length = l ∧
    (∀ j : Fin l, get0 colPar0 j.val ≠ 0 → get0 colPar j.val ≠ 0) ∧
    (∀ c j : Fin l, get0 colPar c.val ≠ 0 → get0 mc c.val ≠ 0 →
      adjAt l adj (get0 mc c.val - 1) j.val = true → get0 colPar j.val ≠ 0) := by
  let step : List ℕ → List ℕ := bfsStep l adj mc
  have hfold_iter : ∀ (ys : List Bool) (cp : List ℕ),
      ys.foldl (fun a _ => step a) cp = step^[ys.length] cp := by
    intro ys
    induction ys with
    | nil => intro cp; rfl
    | cons _ t ih =>
      intro cp
      simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      exact ih (step cp)
  have hstep_len : ∀ cp, (step cp).length = cp.length := fun cp => length_bfsStep l adj mc cp
  have hiter_len : ∀ k, (step^[k] colPar0).length = l := by
    intro k; induction k with
    | zero => exact hcl0
    | succ k ih => rw [Function.iterate_succ_apply', hstep_len, ih]
  have hstep_mono : ∀ cp, cp.length = l → ∀ j : Fin l,
      get0 cp j.val ≠ 0 → get0 (step cp) j.val ≠ 0 := by
    intro cp hcp j hj
    rw [get0_bfsStep l adj mc cp j.val (by omega), if_neg hj]; exact hj
  have hiter_mono : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ j : Fin l,
      get0 (step^[k₁] colPar0) j.val ≠ 0 → get0 (step^[k₂] colPar0) j.val ≠ 0 := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro j h; exact h
    | step _ ih =>
      intro j hj
      rw [Function.iterate_succ_apply']
      exact hstep_mono _ (hiter_len _) j (ih j hj)
  have hstep_eq_of_supp : ∀ cp, cp.length = l →
      (∀ j : Fin l, get0 (step cp) j.val ≠ 0 → get0 cp j.val ≠ 0) →
      step cp = cp := by
    intro cp hcp hsupp
    apply List.ext_getElem (by rw [hstep_len])
    intro k hk1 hk2
    have hkl : k < l := by omega
    have h1 := get0_bfsStep l adj mc cp k hk2
    have hget1 : get0 (bfsStep l adj mc cp) k = (step cp)[k]'hk1 := by
      simp [get0, step, List.getElem?_eq_getElem hk1]
    have hget2 : get0 cp k = cp[k]'hk2 := by
      simp [get0, List.getElem?_eq_getElem hk2]
    rw [← hget1, h1, hget2]
    by_cases h0 : cp[k]'hk2 = 0
    · rw [if_pos h0]
      by_contra hne
      have hne' : get0 (step cp) k ≠ 0 := by
        rw [get0_bfsStep l adj mc cp k hk2, hget2, if_pos h0, ← h0]; exact hne
      have hnz := hsupp ⟨k, hkl⟩ hne'
      rw [hget2] at hnz; exact hnz h0
    · rw [if_neg h0]
  let supp (k : ℕ) : Finset (Fin l) :=
    Finset.univ.filter fun j => get0 (step^[k] colPar0) j.val ≠ 0
  have hsupp_sub : ∀ k, supp k ⊆ supp (k + 1) := by
    intro k j hj
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hiter_mono k (k + 1) (Nat.le_succ k) j hj
  have hfix : step (step^[l] colPar0) = step^[l] colPar0 := by
    by_cases hex : ∃ k < l, supp k = supp (k + 1)
    · rcases hex with ⟨k, hkl, heq⟩
      have hfk : step (step^[k] colPar0) = step^[k] colPar0 := by
        apply hstep_eq_of_supp _ (hiter_len k)
        intro j hj
        have hmem : j ∈ supp (k + 1) := by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Function.iterate_succ_apply']; exact hj
        rw [← heq] at hmem
        exact (Finset.mem_filter.mp hmem).2
      have hstay : ∀ m, step^[k + m] colPar0 = step^[k] colPar0 := by
        intro m; induction m with
        | zero => simp
        | succ m ihm => rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm, hfk]
      have hl_eq : step^[l] colPar0 = step^[k] colPar0 := by
        have := hstay (l - k); rwa [Nat.add_sub_of_le (le_of_lt hkl)] at this
      rw [hl_eq, hfk]
    · push Not at hex
      have hgrow : ∀ k ≤ l, k ≤ (supp k).card := by
        intro k hk
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hss : supp k ⊂ supp (k + 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsupp_sub k, hex k (by omega)⟩
          have hlt := Finset.card_lt_card hss
          have := ih (by omega)
          omega
      have hcard : l ≤ (supp l).card := hgrow l (le_refl l)
      have hall : supp l = Finset.univ := Finset.eq_univ_of_card (supp l) (le_antisymm
        (le_trans (Finset.card_le_univ _) (by simp)) (by simpa using hcard))
      apply hstep_eq_of_supp _ (hiter_len l)
      intro j _
      have hmem : j ∈ supp l := by rw [hall]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hmem).2
  dsimp only
  rw [hfold_iter, hxl]
  refine ⟨hiter_len l, fun j hj => hiter_mono 0 l (Nat.zero_le l) j hj, fun c j hc hmc hadj => ?_⟩
  by_contra h0
  have h1 : get0 (step (step^[l] colPar0)) j.val = 0 := by rw [hfix]; exact h0
  rw [get0_bfsStep l adj mc (step^[l] colPar0) j.val (by rw [hiter_len]; exact j.isLt), if_pos h0] at h1
  have hf := (bfsOneCol_spec l adj mc (step^[l] colPar0) (hiter_len l) j.val).1 h1 c hc hmc
  rw [hadj] at hf
  cases hf

private lemma augBack_spec (l r d : ℕ) (adj : List Bool) (mc0 colPar : List ℕ)
    (hpm : ValidPartialMatching l r adj mc0)
    (hvp : ValidColPar l r d adj mc0 colPar)
    (j0 : Fin l) (hj0_par : get0 colPar j0.val ≠ 0)
    (hj0_free : get0 mc0 j0.val = 0)
    (xs : List Bool) (hxl : d < xs.length) :
    let res := xs.foldl (fun bst _ => augBackStep r colPar bst) (false, (j0.val, mc0))
    res.1 = true ∧ ValidPartialMatching l (r + 1) adj res.2.2 := by
  obtain ⟨hcl, dist, hdist⟩ := hvp
  have hgen : ∀ (ys : List Bool) (curCol : ℕ) (hcur : curCol < l) (mc : List ℕ),
      dist ⟨curCol, hcur⟩ < ys.length →
      get0 colPar curCol ≠ 0 →
      get0 mc curCol = 0 →
      ValidPartialMatching l r adj mc →
      (∀ c : Fin l, dist c < dist ⟨curCol, hcur⟩ → get0 mc c.val = get0 mc0 c.val) →
      let res := ys.foldl (fun bst _ => augBackStep r colPar bst) (false, (curCol, mc))
      res.1 = true ∧ ValidPartialMatching l (r + 1) adj res.2.2 := by
    intro ys
    induction ys with
    | nil => intro _ _ _ hlt; simp at hlt
    | cons _ t ih =>
      intro curCol hcur mc hlt hpar_nz hfree hpm_cur hagree
      simp only [List.foldl_cons, List.length_cons] at hlt ⊢
      have hstay_true : ∀ (zs : List Bool) (x : ℕ) (m : List ℕ),
          zs.foldl (fun bst _ => augBackStep r colPar bst) (true, (x, m)) = (true, (x, m)) := by
        intro zs
        induction zs with
        | nil => intro _ _; rfl
        | cons _ zt ihz =>
          intro x m
          rw [List.foldl_cons]
          have h0 : augBackStep r colPar (true, (x, m)) = (true, (x, m)) := rfl
          rw [h0, ihz]
      obtain ⟨_, hle, hadj, hpar⟩ := hdist ⟨curCol, hcur⟩ hpar_nz
      have hstep_eq : augBackStep r colPar (false, (curCol, mc)) =
          if decide (get0 colPar curCol = r + 1) then (true, (0, setAt mc curCol (r + 1)))
          else (false, (findIdxVal mc (get0 colPar curCol),
            setAt (setAt mc curCol (get0 colPar curCol)) (findIdxVal mc (get0 colPar curCol)) 0)) := rfl
      rw [hstep_eq]
      by_cases hvr : get0 colPar curCol = r + 1
      · rw [if_pos (decide_eq_true hvr), hstay_true]
        refine ⟨rfl, ?_⟩
        obtain ⟨hml, hval, hinj, hcov⟩ := hpm_cur
        refine ⟨by rw [length_setAt, hml], ?_, ?_, ?_⟩
        · intro c hc
          rw [get0_setAt mc curCol (r + 1) c.val (by omega)] at hc ⊢
          by_cases hcc : c.val = curCol
          · rw [if_pos hcc]; exact ⟨le_refl _, by rw [hcc, ← hvr]; exact hadj⟩
          · rw [if_neg hcc] at hc ⊢
            obtain ⟨h1, h2⟩ := hval c hc
            exact ⟨by omega, h2⟩
        · intro c1 c2 hc1 heq
          rw [get0_setAt mc curCol (r + 1) c1.val (by omega)] at hc1 heq
          rw [get0_setAt mc curCol (r + 1) c2.val (by omega)] at heq
          by_cases h1 : c1.val = curCol <;> by_cases h2 : c2.val = curCol
          · exact Fin.ext (h1.trans h2.symm)
          · rw [if_pos h1, if_neg h2] at heq
            have hle2 := (hval c2 (by rw [← heq]; omega)).1
            omega
          · rw [if_neg h1, if_pos h2] at heq
            have hle1 := (hval c1 (by rw [if_neg h1] at hc1; exact hc1)).1
            omega
          · rw [if_neg h1] at hc1 heq; rw [if_neg h2] at heq
            exact hinj c1 c2 hc1 heq
        · intro i hi
          by_cases hir : i = r
          · rw [hir]
            refine ⟨⟨curCol, hcur⟩, ?_⟩
            rw [get0_setAt mc curCol (r + 1) curCol (by omega), if_pos rfl]
          · obtain ⟨c, hc⟩ := hcov i (by omega)
            have hne : c.val ≠ curCol := fun he => by
              rw [he] at hc; rw [hfree] at hc; omega
            refine ⟨c, ?_⟩
            rw [get0_setAt mc curCol (r + 1) c.val (by omega), if_neg hne]; exact hc
      · rw [if_neg (by simp [hvr])]
        rcases hpar with hbad | ⟨c0, hmc0_c, hc0_par, hc0_lt⟩
        · exact absurd hbad hvr
        have hmc_c : get0 mc c0.val = get0 colPar curCol := by
          rw [hagree c0 hc0_lt, hmc0_c]
        have hex_prev : ∃ c : Fin mc.length, get0 mc c.val = get0 colPar curCol :=
          ⟨⟨c0.val, by rw [hpm_cur.1]; exact c0.isLt⟩, hmc_c⟩
        obtain ⟨hprev_lt, hprev_eq⟩ := findIdxVal_spec mc (get0 colPar curCol) hex_prev
        set prevCol := findIdxVal mc (get0 colPar curCol)
        have hprev_l : prevCol < l := by rw [← hpm_cur.1]; exact hprev_lt
        have hprev_eq_c0 : (⟨prevCol, hprev_l⟩ : Fin l) = c0 :=
          hpm_cur.2.2.1 ⟨prevCol, hprev_l⟩ c0 (by rw [hprev_eq]; exact hpar_nz) (hprev_eq.trans hmc_c.symm)
        have hprev_val : prevCol = c0.val := congrArg Fin.val hprev_eq_c0
        have hprev_ne_cur : prevCol ≠ curCol := fun he => by
          rw [he] at hprev_val
          have : dist c0 = dist ⟨curCol, hcur⟩ := congrArg dist (Fin.ext hprev_val.symm)
          omega
        set v := get0 colPar curCol
        set mc' := setAt (setAt mc curCol v) prevCol 0
        have hmc'_len : mc'.length = l := by rw [length_setAt, length_setAt, hpm_cur.1]
        have hmc'_get : ∀ k : Fin l, get0 mc' k.val =
            if k.val = prevCol then 0 else if k.val = curCol then v else get0 mc k.val := by
          intro k
          have hk1 : k.val < mc.length := by rw [hpm_cur.1]; exact k.isLt
          have hk2 : k.val < (setAt mc curCol v).length := by rw [length_setAt]; exact hk1
          simp only [mc', get0_setAt _ _ _ _ hk2, get0_setAt _ _ _ _ hk1]
        have hpm' : ValidPartialMatching l r adj mc' := by
          obtain ⟨hml, hval, hinj, hcov⟩ := hpm_cur
          refine ⟨hmc'_len, ?_, ?_, ?_⟩
          · intro c hc
            rw [hmc'_get c] at hc ⊢
            by_cases hp : c.val = prevCol
            · rw [if_pos hp] at hc; exact absurd rfl hc
            · rw [if_neg hp] at hc ⊢
              by_cases hc2 : c.val = curCol
              · rw [if_pos hc2]; exact ⟨by omega, by rw [hc2]; exact hadj⟩
              · rw [if_neg hc2] at hc ⊢; exact hval c hc
          · intro c1 c2 hc1 heq
            rw [hmc'_get c1] at hc1 heq
            rw [hmc'_get c2] at heq
            by_cases hp1 : c1.val = prevCol
            · rw [if_pos hp1] at hc1; exact absurd rfl hc1
            · rw [if_neg hp1] at hc1 heq
              by_cases hp2 : c2.val = prevCol
              · rw [if_pos hp2] at heq; exact absurd heq hc1
              · rw [if_neg hp2] at heq
                by_cases h1 : c1.val = curCol <;> by_cases h2 : c2.val = curCol
                · exact Fin.ext (h1.trans h2.symm)
                · rw [if_pos h1, if_neg h2] at heq
                  have h2eq : c2 = ⟨prevCol, hprev_l⟩ :=
                    hinj c2 ⟨prevCol, hprev_l⟩ (by rw [← heq]; exact hpar_nz) (heq.symm.trans hprev_eq.symm)
                  exact absurd (congrArg Fin.val h2eq) hp2
                · rw [if_neg h1, if_pos h2] at heq
                  have h1eq : c1 = ⟨prevCol, hprev_l⟩ :=
                    hinj c1 ⟨prevCol, hprev_l⟩ (by rw [if_neg h1] at hc1; exact hc1) (heq.trans hprev_eq.symm)
                  exact absurd (congrArg Fin.val h1eq) hp1
                · rw [if_neg h1] at hc1 heq; rw [if_neg h2] at heq
                  exact hinj c1 c2 hc1 heq
          · intro i hi
            by_cases hiv : i + 1 = v
            · refine ⟨⟨curCol, hcur⟩, ?_⟩
              rw [hmc'_get ⟨curCol, hcur⟩, if_neg hprev_ne_cur.symm, if_pos rfl, hiv]
            · obtain ⟨c, hc⟩ := hcov i hi
              have hc_ne_prev : c.val ≠ prevCol := fun he => by
                rw [he] at hc; exact hiv (hc.symm.trans hprev_eq)
              have hc_ne_cur : c.val ≠ curCol := fun he => by
                rw [he] at hc; rw [hfree] at hc; omega
              refine ⟨c, ?_⟩
              rw [hmc'_get c, if_neg hc_ne_prev, if_neg hc_ne_cur]; exact hc
        have hagree' : ∀ c : Fin l, dist c < dist ⟨prevCol, hprev_l⟩ → get0 mc' c.val = get0 mc0 c.val := by
          intro c hc_lt
          have hdist_prev : dist ⟨prevCol, hprev_l⟩ = dist c0 := congrArg dist hprev_eq_c0
          have hc_lt_cur : dist c < dist ⟨curCol, hcur⟩ := by omega
          have hc_ne_prev : c.val ≠ prevCol := fun he => by
            have : dist c = dist ⟨prevCol, hprev_l⟩ := congrArg dist (Fin.ext he)
            omega
          have hc_ne_cur : c.val ≠ curCol := fun he => by
            have : dist c = dist ⟨curCol, hcur⟩ := congrArg dist (Fin.ext he)
            omega
          rw [hmc'_get c, if_neg hc_ne_prev, if_neg hc_ne_cur]
          exact hagree c hc_lt_cur
        exact ih prevCol hprev_l mc'
          (by have : dist ⟨prevCol, hprev_l⟩ = dist c0 := congrArg dist hprev_eq_c0; omega)
          (by rw [hprev_val]; exact hc0_par)
          (by rw [hmc'_get ⟨prevCol, hprev_l⟩, if_pos rfl])
          hpm' hagree'
  have hd_le : dist j0 ≤ d := (hdist j0 hj0_par).1
  have hdj : dist ⟨j0.val, j0.isLt⟩ = dist j0 := rfl
  exact hgen xs j0.val j0.isLt mc0 (by omega) hj0_par hj0_free hpm (fun _ _ => rfl)

private lemma findMatching_spec {l : ℕ} (W : Matrix (Fin l) (Fin l) ℚ)
    (lUn : List Bool) (hlUn : lUn.length = l)
    (adj : List Bool) (hadj : ∀ i j : Fin l, adjAt l adj i.val j.val = true ↔ W i j ≠ 0) :
    let res := findMatching l lUn adj
    (res.1 = true → ∃ σ : Equiv.Perm (Fin l),
      (∀ j : Fin l, get0 res.2 j.val = (σ j).val + 1) ∧ ∀ j : Fin l, W (σ j) j ≠ 0) ∧
    (res.1 = false → W.permanent = 0) := by
  have hstep : ∀ (r : ℕ) (hr : r ≤ l),
      let res := (List.range r).foldl (matchRowStep l lUn adj) (true, lUn.map fun _ => 0)
      (res.1 = true → ValidPartialMatching l r adj res.2) ∧
      (res.1 = false → W.permanent = 0) := by
    intro r hr
    induction r with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      have h0 : ∀ c : Fin l, get0 (lUn.map fun _ => 0) c.val = 0 := fun c => by
        simp [get0]
      refine ⟨fun _ => ⟨by simp [hlUn], fun c hc => absurd (h0 c) hc,
        fun c1 c2 hc1 => absurd (h0 c1) hc1, fun i hi => by omega⟩, fun h => by cases h⟩
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨ihT, ihF⟩ := ih (by omega)
      set st := (List.range r).foldl (matchRowStep l lUn adj) (true, lUn.map fun _ => 0)
      cases hs1 : st.1 with
      | false =>
        simp only [matchRowStep, hs1, Bool.not_false, ↓reduceIte]
        exact ⟨fun h => Bool.noConfusion h, fun _ => ihF hs1⟩
      | true =>
        have hpm := ihT hs1
        dsimp only [matchRowStep]
        rw [hs1, hlUn]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        let colPar0 := (List.range l).map fun j => if adjAt l adj r j then r + 1 else 0
        have hcl0 : colPar0.length = l := by simp [colPar0]
        have hget0_cp0 : ∀ j : Fin l, get0 colPar0 j.val = if adjAt l adj r j.val then r + 1 else 0 := fun j => by
          simp [get0, colPar0]
        have hvp0 : ValidColPar l r 0 adj st.2 colPar0 := by
          refine ⟨hcl0, fun _ => 0, fun j hj => ?_⟩
          rw [hget0_cp0 j] at hj ⊢
          by_cases ha : adjAt l adj r j.val = true
          · rw [if_pos ha]; exact ⟨le_refl 0, le_refl _, by simpa using ha, Or.inl rfl⟩
          · rw [if_neg ha] at hj; exact absurd rfl hj
        have hvpL : ValidColPar l r l adj st.2 (lUn.foldl (fun cp _ => bfsStep l adj st.2 cp) colPar0) := by
          have hiter : ∀ (ys : List Bool) (d : ℕ) (cp : List ℕ),
              ValidColPar l r d adj st.2 cp →
              ValidColPar l r (d + ys.length) adj st.2 (ys.foldl (fun a _ => bfsStep l adj st.2 a) cp) := by
            intro ys
            induction ys with
            | nil => intro d cp h; simpa using h
            | cons _ yt iht =>
              intro d cp h
              simp only [List.foldl_cons, List.length_cons]
              have h1 := iht (d + 1) (bfsStep l adj st.2 cp)
                (validColPar_step l r d adj st.2 cp h (fun c hc => (hpm.2.1 c hc).1))
              rwa [show d + 1 + yt.length = d + (yt.length + 1) by omega] at h1
          simpa [hlUn] using hiter lUn 0 colPar0 hvp0
        obtain ⟨hclL, hmono0, hclosed⟩ := bfs_fixedpoint l adj st.2 colPar0 hcl0 lUn hlUn
        set colPar := lUn.foldl (fun cp _ => bfsStep l adj st.2 cp) colPar0
        set fc := findFreeCol st.2 colPar
        obtain ⟨hfcT, hfcF⟩ := findFreeCol_spec l st.2 colPar hclL
        cases hfc1 : fc.1 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
          let Cvis : Finset (Fin l) := Finset.univ.filter fun c => get0 colPar c.val ≠ 0
          let mRow : Fin l → Fin l := fun c =>
            if h : get0 st.2 c.val ≠ 0 then
              ⟨get0 st.2 c.val - 1, by have := (hpm.2.1 c h).1; omega⟩
            else ⟨r, by omega⟩
          let Rvis : Finset (Fin l) := insert ⟨r, by omega⟩ (Cvis.image mRow)
          have hcard : Cvis.card < Rvis.card := by
            have hnot : (⟨r, by omega⟩ : Fin l) ∉ Cvis.image mRow := by
              simp only [Finset.mem_image, not_exists, not_and]
              intro c hc heq
              have hcnz : get0 colPar c.val ≠ 0 := (Finset.mem_filter.mp hc).2
              have hmcnz : get0 st.2 c.val ≠ 0 := hfcF hfc1 c hcnz
              have hle := (hpm.2.1 c hmcnz).1
              have hv := congrArg Fin.val heq
              simp only [mRow, dif_pos hmcnz] at hv
              omega
            have hinj : Set.InjOn mRow Cvis := by
              intro c1 hc1 c2 hc2 heq
              have h1 : get0 st.2 c1.val ≠ 0 := hfcF hfc1 c1 (Finset.mem_filter.mp hc1).2
              have h2 : get0 st.2 c2.val ≠ 0 := hfcF hfc1 c2 (Finset.mem_filter.mp hc2).2
              have hv := congrArg Fin.val heq
              simp only [mRow, dif_pos h1, dif_pos h2] at hv
              exact hpm.2.2.1 c1 c2 h1 (by omega)
            rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj]
            omega
          have hnbhd : ∀ i ∈ Rvis, ∀ j : Fin l, W i j ≠ 0 → j ∈ Cvis := by
            intro i hi j hwij
            have hadj_ij : adjAt l adj i.val j.val = true := (hadj i j).mpr hwij
            simp only [Rvis, Finset.mem_insert, Finset.mem_image] at hi
            rcases hi with rfl | ⟨c, hc, rfl⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmono0 j ?_⟩
              rw [hget0_cp0 j, if_pos hadj_ij]; omega
            · have hcnz : get0 colPar c.val ≠ 0 := (Finset.mem_filter.mp hc).2
              have hmcnz : get0 st.2 c.val ≠ 0 := hfcF hfc1 c hcnz
              have hmval : (mRow c).val = get0 st.2 c.val - 1 := by
                change (if h : get0 st.2 c.val ≠ 0 then (⟨get0 st.2 c.val - 1, _⟩ : Fin l) else ⟨r, _⟩).val = _
                rw [dif_pos hmcnz]
              rw [hmval] at hadj_ij
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hclosed c j hcnz hmcnz hadj_ij⟩
          unfold Matrix.permanent
          apply Finset.sum_eq_zero
          intro τ _
          have hex_out : ∃ j : Fin l, τ j ∈ Rvis ∧ j ∉ Cvis := by
            by_contra hall
            push Not at hall
            have hsub : Rvis.image τ.symm ⊆ Cvis := by
              intro j hj
              rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
              exact hall (τ.symm i) (by simpa using hi)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ τ.symm.injective] at hle
            omega
          rcases hex_out with ⟨j, hjR, hjC⟩
          apply Finset.prod_eq_zero (Finset.mem_univ j)
          by_contra hne
          exact hjC (hnbhd (τ j) hjR j hne)
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hfc_lt, hfc_par, hfc_free⟩ := hfcT hfc1
          have haug := augBack_spec l r l adj st.2 colPar hpm hvpL ⟨fc.2, hfc_lt⟩ hfc_par hfc_free
            (lUn ++ [true]) (by simp [hlUn])
          exact ⟨fun _ => haug.2, fun h => by cases h⟩
  obtain ⟨hT, hF⟩ := hstep l (le_refl l)
  dsimp only [findMatching]
  rw [hlUn]
  refine ⟨fun ht => ?_, hF⟩
  have hpm := hT ht
  set mc := ((List.range l).foldl (matchRowStep l lUn adj) (true, lUn.map fun _ => 0)).2
  change ValidPartialMatching l l adj mc at hpm
  have hnz_all : ∀ c : Fin l, get0 mc c.val ≠ 0 := by
    intro c
    let f : Fin l → Fin l := fun i => (hpm.2.2.2 i.val i.isLt).choose
    have hf_spec : ∀ i : Fin l, get0 mc (f i).val = i.val + 1 :=
      fun i => (hpm.2.2.2 i.val i.isLt).choose_spec
    have hf_inj : Function.Injective f := by
      intro i1 i2 heq
      have h1 := hf_spec i1
      have h2 := hf_spec i2
      rw [heq] at h1
      exact Fin.ext (by omega)
    have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
    obtain ⟨i, hi⟩ := hf_surj c
    rw [← hi, hf_spec i]; omega
  let σFun : Fin l → Fin l := fun c => ⟨get0 mc c.val - 1, by
    have hnz := hnz_all c
    have hle := (hpm.2.1 c hnz).1
    omega⟩
  have hσ_inj : Function.Injective σFun := by
    intro c1 c2 heq
    have hv := congrArg Fin.val heq
    dsimp only [σFun] at hv
    have h1 := hnz_all c1
    have h2 := hnz_all c2
    exact hpm.2.2.1 c1 c2 h1 (by omega)
  let σ : Equiv.Perm (Fin l) := Equiv.ofBijective σFun ⟨hσ_inj, Finite.surjective_of_injective hσ_inj⟩
  refine ⟨σ, fun j => ?_, fun j => ?_⟩
  · have hnz := hnz_all j
    change get0 mc j.val = (get0 mc j.val - 1) + 1
    omega
  · have hnz := hnz_all j
    have hadj_j := (hpm.2.1 j hnz).2
    exact (hadj (σ j) j).mp hadj_j

/-! ### 2.3 Binary Edge Expansion (`expandAllEdges`) -/

private def expandBitsStep (v k : ℕ) (st : ℕ × (List Bool × List (ℕ × ℕ))) (bp : Bool × ℕ) :
    ℕ × (List Bool × List (ℕ × ℕ)) :=
  let cur := st.1
  let NUn := st.2.1
  let outE := st.2.2
  let b := bp.1
  let idx := bp.2
  let outE1 := if b then outE ++ [(cur, v)] else outE
  if decide (idx + 1 < k) then
    let nxt := NUn.length
    let a := NUn.length + 1
    (nxt, (NUn ++ [true, true], outE1 ++ [(cur, nxt), (cur, a), (a, nxt)]))
  else
    (cur, (NUn, outE1))

private def expandOneEdge (st : List Bool × List (ℕ × ℕ)) (e : ℕ × (ℕ × ℕ)) :
    List Bool × List (ℕ × ℕ) :=
  let u := e.1
  let v := e.2.1
  let w := e.2.2
  let bs := Nat.bits w
  let k := bs.length
  if decide (u = v) then
    let x := st.1.length
    let NUn1 := st.1 ++ [true]
    let out1 := st.2 ++ [(u, x)]
    let res := bs.zipIdx.foldl (expandBitsStep v k) (x, (NUn1, out1))
    res.2
  else
    let res := bs.zipIdx.foldl (expandBitsStep v k) (u, st)
    res.2

private def expandAllEdges (lUn : List Bool) (wEdges : List (ℕ × (ℕ × ℕ))) :
    List Bool × List (ℕ × ℕ) :=
  wEdges.foldl expandOneEdge (lUn, [])

private lemma expandBits_spec (v k : ℕ) :
    ∀ (bs : List Bool) (startIdx : ℕ), k = startIdx + bs.length → ∀ (cur : ℕ) (NUn : List Bool)
      (outE : List (ℕ × ℕ)) (remW : List (ℕ × (ℕ × ℕ))),
      cur < NUn.length → v < NUn.length → cur ≠ v →
      (∀ e ∈ outE, e.1 < NUn.length ∧ e.2 < NUn.length ∧ e.1 ≠ e.2) →
      (∀ e ∈ remW, e.1 < NUn.length ∧ e.2.1 < NUn.length) →
      outE.Nodup → (cur, v) ∉ outE →
      let res := (bs.zipIdx startIdx).foldl (expandBitsStep v k) (cur, (NUn, outE))
      NUn.length ≤ res.2.1.length ∧
      (∀ e ∈ res.2.2, e.1 < res.2.1.length ∧ e.2 < res.2.1.length ∧ e.1 ≠ e.2) ∧
      res.2.2.Nodup ∧
      (∀ x y, x < NUn.length → y < NUn.length → (x, y) ∈ res.2.2 → (x, y) ∈ outE ∨ (x = cur ∧ y = v)) ∧
      (matOf res.2.1.length (remW ++ res.2.2.map fun e => (e.1, (e.2, 1)))).permanent =
        (matOf NUn.length (remW ++ [(cur, (v, ofBitsLE bs))] ++ outE.map fun e => (e.1, (e.2, 1)))).permanent := by
  intro bs
  induction bs with
  | nil =>
    intro startIdx hk cur NUn outE remW hcur hv hne hout hrem hnd hnot
    simp only [List.zipIdx_nil, List.foldl_nil, ofBitsLE]
    refine ⟨le_refl _, hout, hnd, fun _ _ _ _ h => Or.inl h, ?_⟩
    congr 1
    ext i j
    simp [matOf, edgeSum_append, edgeSum_cons]
  | cons b t ih =>
    intro startIdx hk cur NUn outE remW hcur hv hne hout hrem hnd hnot
    simp only [List.length_cons] at hk
    cases t with
    | nil =>
      have hfl : ¬ (startIdx + 1 < k) := by simp at hk; omega
      have hstep : ((b :: []).zipIdx startIdx).foldl (expandBitsStep v k) (cur, (NUn, outE)) =
          (cur, (NUn, if b then outE ++ [(cur, v)] else outE)) := by
        simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, expandBitsStep]
        rw [if_neg (by simp [hfl])]
      dsimp only
      rw [hstep]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ofBitsLE, Bool.toNat_false, mul_zero, add_zero]
        refine ⟨le_refl _, hout, hnd, fun _ _ _ _ h => Or.inl h, ?_⟩
        congr 1; ext i j
        simp [matOf, edgeSum_append, edgeSum_cons]
      | true =>
        simp only [↓reduceIte, ofBitsLE, Bool.toNat_true, mul_zero, add_zero]
        refine ⟨le_refl _, fun e he => ?_, ?_, fun x y _ _ h => ?_, ?_⟩
        · rcases List.mem_append.mp he with h1 | h2
          · exact hout e h1
          · simp only [List.mem_singleton] at h2; rw [h2]; exact ⟨hcur, hv, hne⟩
        · rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton _, fun a ha c hc => by
            simp only [List.mem_singleton] at hc; rw [hc]; intro heq; rw [heq] at ha; exact hnot ha⟩
        · rcases List.mem_append.mp h with h1 | h2
          · exact Or.inl h1
          · simp only [List.mem_singleton] at h2; exact Or.inr ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
        · congr 1
          apply matOf_perm
          rw [List.map_append, List.map_singleton, List.append_assoc]
          exact List.Perm.append_left remW List.perm_append_comm
    | cons b2 t2 =>
      set N := NUn.length
      have hlt_k : startIdx + 1 < k := by simp at hk; omega
      set outE1 := if b then outE ++ [(cur, v)] else outE
      set outE2 := outE1 ++ [(cur, N), (cur, N + 1), (N + 1, N)]
      set NUn2 := NUn ++ [true, true]
      have hN2 : NUn2.length = N + 2 := by simp [NUn2, N]
      have hstep : ((b :: b2 :: t2).zipIdx startIdx).foldl (expandBitsStep v k) (cur, (NUn, outE)) =
          ((b2 :: t2).zipIdx (startIdx + 1)).foldl (expandBitsStep v k) (N, (NUn2, outE2)) := by
        simp only [List.zipIdx_cons, List.foldl_cons]
        congr 1
        unfold expandBitsStep
        dsimp only
        rw [if_pos (decide_eq_true hlt_k)]
      dsimp only
      rw [hstep]
      have hout1 : ∀ e ∈ outE1, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 := by
        intro e he; unfold outE1 at he; split_ifs at he
        · rcases List.mem_append.mp he with h1 | h2
          · exact hout e h1
          · simp only [List.mem_singleton] at h2; rw [h2]; exact ⟨hcur, hv, hne⟩
        · exact hout e he
      have hnd1 : outE1.Nodup := by
        unfold outE1; split_ifs
        · rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton _, fun a ha c hc => by
            simp only [List.mem_singleton] at hc; rw [hc]; intro heq; rw [heq] at ha; exact hnot ha⟩
        · exact hnd
      have hout2 : ∀ e ∈ outE2, e.1 < NUn2.length ∧ e.2 < NUn2.length ∧ e.1 ≠ e.2 := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨a1, a2, a3⟩ := hout1 e h1; exact ⟨by omega, by omega, a3⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with h | h | h <;> (rw [h]; exact ⟨by omega, by omega, by omega⟩)
      have hnd2 : outE2.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd1, ?_, fun a ha c hc => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_or, not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
            have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> dsimp at h1 h2 <;> omega
        · obtain ⟨ha1, ha2, _⟩ := hout1 a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with h | h | h <;> (rw [h]; intro heq; rw [heq] at ha1 ha2; dsimp at ha1 ha2; omega)
      have hnot2 : (N, v) ∉ outE2 := by
        intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · have := (hout1 (N, v) h1).1; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with h | h | h <;> (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2; omega)
      have hrem2 : ∀ e ∈ remW, e.1 < NUn2.length ∧ e.2.1 < NUn2.length := fun e he => by
        obtain ⟨a1, a2⟩ := hrem e he; exact ⟨by omega, by omega⟩
      obtain ⟨hlenR, houtR, hndR, holdR, hpermR⟩ := ih (startIdx + 1) (by omega) N NUn2 outE2 remW
        (by omega) (by omega) (by omega) hout2 hrem2 hnd2 hnot2
      refine ⟨by omega, houtR, hndR, fun x y hx hy hmem => ?_, ?_⟩
      · rcases holdR x y (by omega) (by omega) hmem with h2 | ⟨h1, _⟩
        · rcases List.mem_append.mp h2 with h1 | h3
          · unfold outE1 at h1; split_ifs at h1
            · rcases List.mem_append.mp h1 with ha | hb
              · exact Or.inl ha
              · simp only [List.mem_singleton] at hb; exact Or.inr ⟨congrArg Prod.fst hb, congrArg Prod.snd hb⟩
            · exact Or.inl h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
            rcases h3 with h | h | h <;> (have ha := congrArg Prod.fst h; have hb := congrArg Prod.snd h; dsimp at ha hb; omega)
        · omega
      · rw [hpermR]
        set q := ofBitsLE (b2 :: t2)
        have hstep1 :
            (matOf NUn2.length (remW ++ [(N, (v, q))] ++ outE2.map fun e => (e.1, (e.2, 1)))).permanent =
            (matOf (N + 1) ((remW ++ outE1.map fun e => (e.1, (e.2, 1))) ++
              [(cur, (N, 2))] ++ [(N, (v, q))])).permanent := by
          have hN2eq : NUn2.length = (N + 1) + 1 := by omega
          rw [hN2eq]
          let base1 := remW ++ outE1.map (fun e => (e.1, (e.2, 1))) ++ [(cur, (N, 1)), (N, (v, q))]
          have hbase1 : ∀ e ∈ base1, e.1 < N + 1 ∧ e.2.1 < N + 1 := by
            intro e he
            simp only [base1, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with (h | ⟨e0, he0, rfl⟩) | (h | h)
            · obtain ⟨a1, a2⟩ := hrem e h; exact ⟨by omega, by omega⟩
            · obtain ⟨a1, a2, _⟩ := hout1 e0 he0; dsimp only; exact ⟨by omega, by omega⟩
            · rw [h]; dsimp only; exact ⟨by omega, by omega⟩
            · rw [h]; dsimp only; exact ⟨by omega, by omega⟩
          have hp1 : (remW ++ [(N, (v, q))] ++ outE2.map fun e : ℕ × ℕ => (e.1, (e.2, 1))).Perm
              (base1 ++ [(cur, (N + 1, 1))] ++ ([(N, 1)]).map fun p => (N + 1, p)) := by
            simp only [outE2, base1, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
            apply List.Perm.append_left
            have h1 : ([(N, (v, q))] ++ (outE1.map (fun e : ℕ × ℕ => (e.1, (e.2, 1))) ++
                [(cur, (N, 1)), (cur, (N + 1, 1)), (N + 1, (N, 1))])).Perm
                (outE1.map (fun e : ℕ × ℕ => (e.1, (e.2, 1))) ++
                  ([(N, (v, q))] ++ [(cur, (N, 1)), (cur, (N + 1, 1)), (N + 1, (N, 1))])) := by
              rw [← List.append_assoc]
              exact (List.Perm.append_right _ List.perm_append_comm).trans (by rw [List.append_assoc])
            have h2 : ([(N, (v, q)), (cur, (N, 1)), (cur, (N + 1, 1)), (N + 1, (N, 1))]).Perm
                [(cur, (N, 1)), (N, (v, q)), (cur, (N + 1, 1)), (N + 1, (N, 1))] :=
              List.Perm.swap _ _ _
            exact h1.trans (List.Perm.append_left _ h2)
          rw [matOf_perm hp1, matOf_elim_last (N + 1) base1 hbase1 cur (by omega) 1 [(N, 1)] (by simp)]
          congr 1
          ext i j
          simp only [base1, matOf, Matrix.of_apply, edgeSum_append, edgeSum_cons, edgeSum_nil,
            List.map_cons, List.map_nil, one_mul, Nat.cast_one, Nat.cast_ofNat]
          split_ifs <;> ring
        rw [hstep1]
        let base2 := remW ++ outE1.map fun e => (e.1, (e.2, 1))
        have hbase2 : ∀ e ∈ base2, e.1 < N ∧ e.2.1 < N := by
          intro e he
          simp only [base2, List.mem_append, List.mem_map] at he
          rcases he with h | ⟨e0, he0, rfl⟩
          · exact hrem e h
          · exact ⟨(hout1 e0 he0).1, (hout1 e0 he0).2.1⟩
        have hstep2 := matOf_elim_last N base2 hbase2 cur hcur 2 [(v, q)] (by simp [hv])
        simp only [List.map_cons, List.map_nil] at hstep2
        rw [hstep2]
        have hbits_eq : ofBitsLE (b :: b2 :: t2) = b.toNat + 2 * q := by
          change b.toNat + 2 * ofBitsLE (b2 :: t2) = b.toNat + 2 * q; rfl
        congr 1
        ext i j
        rw [hbits_eq]
        simp only [base2, outE1, matOf, Matrix.of_apply, edgeSum_append, edgeSum_cons, edgeSum_nil]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_add]
          ring
        | true =>
          simp only [↓reduceIte, List.map_append, List.map_singleton, edgeSum_append, edgeSum_cons,
            edgeSum_nil, Bool.toNat_true, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
          split_ifs <;> ring

private lemma expandOneEdge_spec (NUn : List Bool) (outE : List (ℕ × ℕ))
    (e : ℕ × (ℕ × ℕ)) (remW : List (ℕ × (ℕ × ℕ)))
    (he1 : e.1 < NUn.length) (he2 : e.2.1 < NUn.length) (hew : 0 < e.2.2)
    (hout : ∀ x ∈ outE, x.1 < NUn.length ∧ x.2 < NUn.length ∧ x.1 ≠ x.2)
    (hrem : ∀ x ∈ remW, x.1 < NUn.length ∧ x.2.1 < NUn.length)
    (hnd : outE.Nodup) (hnot : (e.1, e.2.1) ∉ outE) :
    let res := expandOneEdge (NUn, outE) e
    NUn.length ≤ res.1.length ∧
    (∀ x ∈ res.2, x.1 < res.1.length ∧ x.2 < res.1.length ∧ x.1 ≠ x.2) ∧
    res.2.Nodup ∧
    (∀ x y, x < NUn.length → y < NUn.length → (x, y) ∈ res.2 → (x, y) ∈ outE ∨ (x = e.1 ∧ y = e.2.1)) ∧
    (matOf res.1.length (remW ++ res.2.map fun p => (p.1, (p.2, 1)))).permanent =
      (matOf NUn.length (remW ++ [e] ++ outE.map fun p => (p.1, (p.2, 1)))).permanent := by
  rcases e with ⟨u, v, w⟩
  dsimp only at he1 he2 hew hnot ⊢
  unfold expandOneEdge
  dsimp only
  by_cases huv : u = v
  · rw [if_pos (decide_eq_true huv)]
    set N := NUn.length
    set NUn1 := NUn ++ [true]
    set out1 := outE ++ [(u, N)]
    have hN1 : NUn1.length = N + 1 := by simp [NUn1, N]
    have hout1 : ∀ x ∈ out1, x.1 < NUn1.length ∧ x.2 < NUn1.length ∧ x.1 ≠ x.2 := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨a1, a2, a3⟩ := hout x h1; exact ⟨by omega, by omega, a3⟩
      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨by omega, by omega, by omega⟩
    have hrem1 : ∀ x ∈ remW, x.1 < NUn1.length ∧ x.2.1 < NUn1.length := fun x hx => by
      obtain ⟨a1, a2⟩ := hrem x hx; exact ⟨by omega, by omega⟩
    have hnd1 : out1.Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq
        have := (hout (u, N) ha).2.1; omega⟩
    have hnot1 : (N, v) ∉ out1 := by
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · have := (hout (N, v) h1).1; omega
      · simp only [List.mem_singleton] at h2; have := congrArg Prod.fst h2; dsimp at this; omega
    obtain ⟨hlenR, houtR, hndR, holdR, hpermR⟩ := expandBits_spec v (Nat.bits w).length (Nat.bits w) 0 (by simp)
      N NUn1 out1 remW (by omega) (by omega) (by omega) hout1 hrem1 hnd1 hnot1
    rw [ofBitsLE_bits] at hpermR
    refine ⟨by omega, houtR, hndR, fun x y hx hy hmem => ?_, ?_⟩
    · rcases holdR x y (by omega) (by omega) hmem with h1 | ⟨h1, _⟩
      · rcases List.mem_append.mp h1 with h2 | h3
        · exact Or.inl h2
        · simp only [List.mem_singleton] at h3; have := congrArg Prod.snd h3; dsimp at this; omega
      · omega
    · rw [hpermR, hN1]
      let base := remW ++ outE.map fun p => (p.1, (p.2, 1))
      have hbase : ∀ x ∈ base, x.1 < N ∧ x.2.1 < N := by
        intro x hx
        simp only [base, List.mem_append, List.mem_map] at hx
        rcases hx with h | ⟨p, hp, rfl⟩
        · exact hrem x h
        · exact ⟨(hout p hp).1, (hout p hp).2.1⟩
      have hp : (remW ++ [(N, (v, w))] ++ out1.map fun p : ℕ × ℕ => (p.1, (p.2, 1))).Perm
          (base ++ [(u, (N, 1))] ++ ([(v, w)]).map fun p => (N, p)) := by
        simp only [out1, base, List.map_append, List.map_singleton, List.append_assoc]
        apply List.Perm.append_left
        have h1 : ([(N, (v, w))] ++ (outE.map (fun p : ℕ × ℕ => (p.1, (p.2, 1))) ++ [(u, (N, 1))])).Perm
            (outE.map (fun p : ℕ × ℕ => (p.1, (p.2, 1))) ++ [(N, (v, w)), (u, (N, 1))]) := by
          rw [← List.append_assoc]
          exact (List.Perm.append_right _ List.perm_append_comm).trans (by rw [List.append_assoc]; rfl)
        exact h1.trans (List.Perm.append_left _ (List.Perm.swap _ _ _))
      rw [matOf_perm hp, matOf_elim_last N base hbase u he1 1 [(v, w)] (by simp [he2])]
      congr 1
      apply matOf_perm
      simp only [base, List.map_cons, List.map_nil, one_mul, List.append_assoc]
      apply List.Perm.append_left
      exact List.perm_append_comm
  · rw [if_neg (by simp [huv])]
    obtain ⟨hlenR, houtR, hndR, holdR, hpermR⟩ := expandBits_spec v (Nat.bits w).length (Nat.bits w) 0 (by simp)
      u NUn outE remW he1 he2 huv hout hrem hnd hnot
    rw [ofBitsLE_bits] at hpermR
    exact ⟨hlenR, houtR, hndR, holdR, hpermR⟩

private lemma expandAllEdges_spec (lUn : List Bool) (wEdges : List (ℕ × (ℕ × ℕ)))
    (hw_bd : ∀ e ∈ wEdges, e.1 < lUn.length ∧ e.2.1 < lUn.length ∧ 0 < e.2.2)
    (hw_nd : (wEdges.map fun e => (e.1, e.2.1)).Nodup) :
    let res := expandAllEdges lUn wEdges
    lUn.length ≤ res.1.length ∧
    (∀ e ∈ res.2, e.1 < res.1.length ∧ e.2 < res.1.length ∧ e.1 ≠ e.2) ∧
    res.2.Nodup ∧
    (matOf1 res.1.length res.2).permanent = (matOf lUn.length wEdges).permanent := by
  have hgen : ∀ (es : List (ℕ × (ℕ × ℕ))) (NUn : List Bool) (outE : List (ℕ × ℕ)),
      (∀ e ∈ es, e.1 < NUn.length ∧ e.2.1 < NUn.length ∧ 0 < e.2.2) →
      (es.map fun e => (e.1, e.2.1)).Nodup →
      (∀ e ∈ es, (e.1, e.2.1) ∉ outE) →
      (∀ x ∈ outE, x.1 < NUn.length ∧ x.2 < NUn.length ∧ x.1 ≠ x.2) →
      outE.Nodup →
      let res := es.foldl expandOneEdge (NUn, outE)
      NUn.length ≤ res.1.length ∧
      (∀ x ∈ res.2, x.1 < res.1.length ∧ x.2 < res.1.length ∧ x.1 ≠ x.2) ∧
      res.2.Nodup ∧
      (matOf1 res.1.length res.2).permanent =
        (matOf NUn.length (es ++ outE.map fun p => (p.1, (p.2, 1)))).permanent := by
    intro es
    induction es with
    | nil =>
      intro NUn outE _ _ _ hout hnd
      exact ⟨le_refl _, hout, hnd, rfl⟩
    | cons e t ih =>
      intro NUn outE hes hnd_es hdisj hout hnd_out
      have he := hes e (by simp)
      have ht : ∀ x ∈ t, x.1 < NUn.length ∧ x.2.1 < NUn.length ∧ 0 < x.2.2 := fun x hx => hes x (by simp [hx])
      simp only [List.map_cons, List.nodup_cons] at hnd_es
      obtain ⟨hlen1, hout1, hnd1, hold1, hperm1⟩ := expandOneEdge_spec NUn outE e t
        he.1 he.2.1 he.2.2 hout (fun x hx => ⟨(ht x hx).1, (ht x hx).2.1⟩) hnd_out (hdisj e (by simp))
      dsimp only
      rw [List.foldl_cons]
      rcases hst1 : expandOneEdge (NUn, outE) e with ⟨N1, out1⟩
      rw [hst1] at hlen1 hout1 hnd1 hold1 hperm1
      dsimp only at hlen1 hout1 hnd1 hold1 hperm1
      have ht1 : ∀ x ∈ t, x.1 < N1.length ∧ x.2.1 < N1.length ∧ 0 < x.2.2 := fun x hx =>
        ⟨by have := (ht x hx).1; omega, by have := (ht x hx).2.1; omega, (ht x hx).2.2⟩
      have hdisj1 : ∀ x ∈ t, (x.1, x.2.1) ∉ out1 := by
        intro x hx hmem
        rcases hold1 x.1 x.2.1 (ht x hx).1 (ht x hx).2.1 hmem with h1 | ⟨h1, h2⟩
        · exact hdisj x (by simp [hx]) h1
        · exact hnd_es.1 (List.mem_map.mpr ⟨x, hx, Prod.ext h1 h2⟩)
      obtain ⟨hlen2, hout2, hnd2, hperm2⟩ := ih N1 out1 ht1 hnd_es.2 hdisj1 hout1 hnd1
      refine ⟨le_trans hlen1 hlen2, hout2, hnd2, ?_⟩
      rw [hperm2, hperm1]
      congr 1
      apply matOf_perm
      have hp : (t ++ [e]).Perm (e :: t) := List.perm_append_singleton e t
      exact List.Perm.append_right _ hp
  obtain ⟨h1, h2, h3, h4⟩ := hgen wEdges lUn [] hw_bd hw_nd (fun _ _ => by simp) (fun _ h => nomatch h) List.nodup_nil
  unfold expandAllEdges
  exact ⟨h1, h2, h3, by simpa only [List.map_nil, List.append_nil] using h4⟩

/-! ### 2.4 Out-Degree Chain Splitting (`splitOutAll`) and Degree-3 Bound -/

private def splitOutChainStep (L : ℕ) (st : ℕ × (List Bool × List (ℕ × ℕ))) (tp : ℕ × ℕ) :
    ℕ × (List Bool × List (ℕ × ℕ)) :=
  let cur := st.1
  let NUn := st.2.1
  let accE := st.2.2
  let t := tp.1
  let idx := tp.2
  if decide (idx + 2 < L) then
    let nxt := NUn.length
    (nxt, (NUn ++ [true], accE ++ [(cur, t), (cur, nxt)]))
  else
    (cur, (NUn, accE ++ [(cur, t)]))

private def splitOutVertex (st : List Bool × List (ℕ × ℕ)) (u : ℕ) : List Bool × List (ℕ × ℕ) :=
  let outTargets := st.2.flatMap fun e => if decide (e.1 = u) then [e.2] else []
  let restEdges := st.2.flatMap fun e => if decide (e.1 = u) then [] else [e]
  let res := outTargets.zipIdx.foldl (splitOutChainStep outTargets.length) (u, (st.1, restEdges))
  res.2

private def splitOutAll (NUn : List Bool) (edges : List (ℕ × ℕ)) : List Bool × List (ℕ × ℕ) :=
  (List.range NUn.length).foldl splitOutVertex (NUn, edges)

private def outDeg (edges : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  (edges.filter fun e => decide (e.1 = u)).length

private def inDeg (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (edges.filter fun e => decide (e.2 = v)).length

private lemma splitOutChain_spec (L : ℕ) :
    ∀ (targets : List ℕ) (startIdx : ℕ), L = startIdx + targets.length → ∀ (cur : ℕ)
      (NUn : List Bool) (restE : List (ℕ × ℕ)),
      cur < NUn.length →
      (∀ t ∈ targets, t < NUn.length ∧ t ≠ cur) →
      targets.Nodup →
      (∀ e ∈ restE, e.1 < NUn.length ∧ e.2 < NUn.length ∧ e.1 ≠ e.2) →
      restE.Nodup →
      (∀ e ∈ restE, e.1 ≠ cur) →
      let res := (targets.zipIdx startIdx).foldl (splitOutChainStep L) (cur, (NUn, restE))
      NUn.length ≤ res.2.1.length ∧
      (∀ e ∈ res.2.2, e.1 < res.2.1.length ∧ e.2 < res.2.1.length ∧ e.1 ≠ e.2) ∧
      res.2.2.Nodup ∧
      (∀ v, v < NUn.length → v ≠ cur → outDeg res.2.2 v = outDeg restE v) ∧
      outDeg res.2.2 cur ≤ 2 ∧
      (∀ v, NUn.length ≤ v → outDeg res.2.2 v ≤ 2) ∧
      (∀ v, v < NUn.length → inDeg res.2.2 v = inDeg restE v + if v ∈ targets then 1 else 0) ∧
      (∀ v, NUn.length ≤ v → inDeg res.2.2 v ≤ 1) ∧
      (matOf1 res.2.1.length res.2.2).permanent =
        (matOf1 NUn.length (restE ++ targets.map fun t => (cur, t))).permanent := by
  intro targets
  induction targets with
  | nil =>
    intro startIdx hL cur NUn restE _ _ _ hrest hnd hnoc
    simp only [List.zipIdx_nil, List.foldl_nil, List.not_mem_nil, ↓reduceIte, add_zero, List.map_nil,
      List.append_nil]
    have hout_cur : outDeg restE cur = 0 := by
      unfold outDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he; simp [hnoc e he]
    have hout_hi : ∀ v, NUn.length ≤ v → outDeg restE v = 0 := by
      intro v hv; unfold outDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
      have := (hrest e he).1; simp; omega
    have hin_hi : ∀ v, NUn.length ≤ v → inDeg restE v = 0 := by
      intro v hv; unfold inDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
      have := (hrest e he).2.1; simp; omega
    exact ⟨le_refl _, hrest, hnd, fun _ _ _ => trivial, by omega, fun v hv => by rw [hout_hi v hv]; omega,
      fun _ _ => trivial, fun v hv => by rw [hin_hi v hv]; omega, rfl⟩
  | cons t1 rest ih =>
    intro startIdx hL cur NUn restE hcur htargs htnd hrest hnd hnoc
    simp only [List.length_cons] at hL
    have ht1 := htargs t1 (by simp)
    simp only [List.nodup_cons] at htnd
    cases rest with
    | nil =>
      have hfl : ¬ (startIdx + 2 < L) := by simp at hL; omega
      have hstep : (([t1]).zipIdx startIdx).foldl (splitOutChainStep L) (cur, (NUn, restE)) =
          (cur, (NUn, restE ++ [(cur, t1)])) := by
        simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, splitOutChainStep]
        rw [if_neg (by simp [hfl])]
      dsimp only
      rw [hstep]
      have hE : ∀ e ∈ restE ++ [(cur, t1)], e.1 < NUn.length ∧ e.2 < NUn.length ∧ e.1 ≠ e.2 := by
        intro e he; rcases List.mem_append.mp he with h1 | h2
        · exact hrest e h1
        · simp only [List.mem_singleton] at h2; rw [h2]; exact ⟨hcur, ht1.1, ht1.2.symm⟩
      have hnd' : (restE ++ [(cur, t1)]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; rw [hb]; intro heq; rw [heq] at ha; exact hnoc (cur, t1) ha rfl⟩
      have hout_eq : ∀ v, outDeg (restE ++ [(cur, t1)]) v = outDeg restE v + if v = cur then 1 else 0 := by
        intro v; unfold outDeg; rw [List.filter_append, List.length_append]
        by_cases hv : v = cur <;> simp [hv, eq_comm]
      have hin_eq : ∀ v, inDeg (restE ++ [(cur, t1)]) v = inDeg restE v + if v = t1 then 1 else 0 := by
        intro v; unfold inDeg; rw [List.filter_append, List.length_append]
        by_cases hv : v = t1 <;> simp [hv, eq_comm]
      have hout_cur : outDeg restE cur = 0 := by
        unfold outDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he; simp [hnoc e he]
      have hout_hi : ∀ v, NUn.length ≤ v → outDeg restE v = 0 := by
        intro v hv; unfold outDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
        have := (hrest e he).1; simp; omega
      have hin_hi : ∀ v, NUn.length ≤ v → inDeg restE v = 0 := by
        intro v hv; unfold inDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
        have := (hrest e he).2.1; simp; omega
      refine ⟨le_refl _, hE, hnd', fun v _ hne => by rw [hout_eq, if_neg hne, add_zero],
        by rw [hout_eq, hout_cur, if_pos rfl]; omega,
        fun v hv => by rw [hout_eq, hout_hi v hv, if_neg (by omega)]; omega,
        fun v _ => by rw [hin_eq]; simp,
        fun v hv => by rw [hin_eq, hin_hi v hv, if_neg (by omega)]; omega, rfl⟩
    | cons t2 rest2 =>
      have ht2 := htargs t2 (by simp)
      cases rest2 with
      | nil =>
        have hf1 : ¬ (startIdx + 2 < L) := by simp at hL; omega
        have hf2 : ¬ (startIdx + 1 + 2 < L) := by simp at hL; omega
        have hstep : (([t1, t2]).zipIdx startIdx).foldl (splitOutChainStep L) (cur, (NUn, restE)) =
            (cur, (NUn, restE ++ [(cur, t1), (cur, t2)])) := by
          simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, splitOutChainStep,
            hf1, hf2, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
        dsimp only
        rw [hstep]
        have ht12 : t1 ≠ t2 := fun h => htnd.1 (by simp [h])
        have hE : ∀ e ∈ restE ++ [(cur, t1), (cur, t2)], e.1 < NUn.length ∧ e.2 < NUn.length ∧ e.1 ≠ e.2 := by
          intro e he; rcases List.mem_append.mp he with h1 | h2
          · exact hrest e h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with h | h
            · rw [h]; exact ⟨hcur, ht1.1, ht1.2.symm⟩
            · rw [h]; exact ⟨hcur, ht2.1, ht2.2.symm⟩
        have hnd' : (restE ++ [(cur, t1), (cur, t2)]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, by simp [ht12], fun a ha b hb => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with h | h <;> (rw [h]; intro heq; rw [heq] at ha; exact hnoc _ ha rfl)
        have hout_eq : ∀ v, outDeg (restE ++ [(cur, t1), (cur, t2)]) v =
            outDeg restE v + if v = cur then 2 else 0 := by
          intro v; unfold outDeg; rw [List.filter_append, List.length_append]
          by_cases hv : v = cur <;> simp [hv, eq_comm]
        have hin_eq : ∀ v, inDeg (restE ++ [(cur, t1), (cur, t2)]) v =
            inDeg restE v + (if v = t1 then 1 else 0) + (if v = t2 then 1 else 0) := by
          intro v; unfold inDeg; rw [List.filter_append, List.length_append]
          by_cases h1 : t1 = v <;> by_cases h2 : t2 = v <;> simp [h1, h2, eq_comm]
        have hout_cur : outDeg restE cur = 0 := by
          unfold outDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he; simp [hnoc e he]
        have hout_hi : ∀ v, NUn.length ≤ v → outDeg restE v = 0 := by
          intro v hv; unfold outDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
          have := (hrest e he).1; simp; omega
        have hin_hi : ∀ v, NUn.length ≤ v → inDeg restE v = 0 := by
          intro v hv; unfold inDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
          have := (hrest e he).2.1; simp; omega
        refine ⟨le_refl _, hE, hnd', fun v _ hne => by rw [hout_eq, if_neg hne, add_zero],
          by rw [hout_eq, hout_cur, if_pos rfl],
          fun v hv => by rw [hout_eq, hout_hi v hv, if_neg (by omega)]; omega,
          fun v _ => by
            rw [hin_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false]
            by_cases h1 : v = t1 <;> by_cases h2 : v = t2 <;> simp [h1, h2, ht12, ht12.symm],
          fun v hv => by rw [hin_eq, hin_hi v hv, if_neg (by omega), if_neg (by omega)]; omega, rfl⟩
      | cons t3 rest3 =>
        set N := NUn.length
        have hlt_L : startIdx + 2 < L := by simp at hL; omega
        set NUn1 := NUn ++ [true]
        set rest1 := restE ++ [(cur, t1), (cur, N)]
        have hN1 : NUn1.length = N + 1 := by simp [NUn1, N]
        have hstep : ((t1 :: t2 :: t3 :: rest3).zipIdx startIdx).foldl (splitOutChainStep L) (cur, (NUn, restE)) =
            ((t2 :: t3 :: rest3).zipIdx (startIdx + 1)).foldl (splitOutChainStep L) (N, (NUn1, rest1)) := by
          simp only [List.zipIdx_cons, List.foldl_cons]
          congr 1
          unfold splitOutChainStep
          dsimp only
          rw [if_pos (decide_eq_true hlt_L)]
        dsimp only
        rw [hstep]
        have hrest1 : ∀ e ∈ rest1, e.1 < NUn1.length ∧ e.2 < NUn1.length ∧ e.1 ≠ e.2 := by
          intro e he
          rcases List.mem_append.mp he with h1 | h2
          · obtain ⟨a1, a2, a3⟩ := hrest e h1; exact ⟨by omega, by omega, a3⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with h | h
            · rw [h]; exact ⟨by omega, by omega, ht1.2.symm⟩
            · rw [h]; exact ⟨by omega, by omega, by omega⟩
        have hnd1 : rest1.Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, by simp; omega, fun a ha b hb => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with h | h <;> (rw [h]; intro heq; rw [heq] at ha; exact hnoc _ ha rfl)
        have hnoc1 : ∀ e ∈ rest1, e.1 ≠ N := by
          intro e he
          rcases List.mem_append.mp he with h1 | h2
          · have := (hrest e h1).1; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with h | h <;> (rw [h]; dsimp; omega)
        have htargs1 : ∀ t ∈ t2 :: t3 :: rest3, t < NUn1.length ∧ t ≠ N := fun t ht => by
          have := (htargs t (by simp [ht])).1; exact ⟨by omega, by omega⟩
        obtain ⟨hlenR, hER, hndR, hout_oldR, hout_NR, hout_hiR, hin_oldR, hin_hiR, hpermR⟩ :=
          ih (startIdx + 1) (by omega) N NUn1 rest1 (by omega) htargs1 htnd.2 hrest1 hnd1 hnoc1
        have hout_rest1 : ∀ v, outDeg rest1 v = outDeg restE v + if v = cur then 2 else 0 := by
          intro v; unfold outDeg; rw [List.filter_append, List.length_append]
          by_cases hv : v = cur <;> simp [hv, eq_comm]
        have hin_rest1 : ∀ v, inDeg rest1 v = inDeg restE v + (if v = t1 then 1 else 0) + (if v = N then 1 else 0) := by
          intro v; unfold inDeg; rw [List.filter_append, List.length_append]
          simp only [List.filter_cons, List.filter_nil]
          by_cases h1 : v = t1 <;> by_cases h2 : v = N <;> simp [h1, h2, eq_comm] <;> split_ifs <;> (first | simp | omega)
        have hout_cur0 : outDeg restE cur = 0 := by
          unfold outDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he; simp [hnoc e he]
        have hin_N0 : inDeg restE N = 0 := by
          unfold inDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he; have := (hrest e he).2.1; simp; omega
        refine ⟨by omega, hER, hndR, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv hne
          rw [hout_oldR v (by omega) (by omega), hout_rest1 v, if_neg hne, add_zero]
        · rw [hout_oldR cur (by omega) (by omega), hout_rest1 cur, hout_cur0, if_pos rfl]
        · intro v hv
          by_cases hvN : v = N
          · rw [hvN]; exact hout_NR
          · exact hout_hiR v (by omega)
        · intro v hv
          have hvN : v ≠ N := by omega
          rw [hin_oldR v (by omega), hin_rest1 v, if_neg hvN, add_zero]
          by_cases h1 : v = t1
          · rw [h1]; simp [htnd.1]
          · simp [h1]
        · intro v hv
          by_cases hvN : v = N
          · have ht1_ne_N : N ≠ t1 := by have := ht1.1; omega
            rw [hvN, hin_oldR N (by omega), hin_rest1 N, hin_N0, if_neg ht1_ne_N, if_pos rfl]
            have hnotN : N ∉ t2 :: t3 :: rest3 := fun hm => (htargs1 N hm).2 rfl
            simp [hnotN]
          · exact hin_hiR v (by omega)
        · rw [hpermR, hN1]
          unfold matOf1
          let base := (restE ++ [(cur, t1)]).map fun e => (e.1, (e.2, 1))
          have hbase : ∀ e ∈ base, e.1 < N ∧ e.2.1 < N := by
            intro e he
            simp only [base, List.mem_map, List.mem_append, List.mem_singleton] at he
            rcases he with ⟨x, hx | rfl, rfl⟩
            · exact ⟨(hrest x hx).1, (hrest x hx).2.1⟩
            · exact ⟨hcur, ht1.1⟩
          let outP := (t2 :: t3 :: rest3).map fun t => (t, 1)
          have houtP : ∀ p ∈ outP, p.1 < N := by
            intro p hp
            rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
            exact (htargs t (by simp [ht])).1
          have hmap_eq : (rest1 ++ (t2 :: t3 :: rest3).map fun t => (N, t)).map (fun e => (e.1, (e.2, 1))) =
              base ++ [(cur, (N, 1))] ++ outP.map fun p => (N, p) := by
            simp [rest1, base, outP, List.map_append, List.map_map, List.append_assoc]
          rw [hmap_eq, matOf_elim_last N base hbase cur hcur 1 outP houtP]
          congr 1
          simp only [base, outP, List.map_append, List.map_cons, List.map_nil, List.map_map,
            List.append_assoc, List.cons_append, List.nil_append, one_mul]
          rfl

private lemma flatMap_filter_snd (es : List (ℕ × ℕ)) (k : ℕ) :
    (es.flatMap fun e => if decide (e.1 = k) then [e.2] else []) =
      (es.filter fun e => decide (e.1 = k)).map Prod.snd := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    by_cases h1 : e.1 = k
    · rw [if_pos (decide_eq_true h1), decide_eq_true h1, if_pos rfl, List.map_cons, List.singleton_append, ih]
    · rw [if_neg (by simp [h1]), decide_eq_false h1, if_neg (by simp), List.nil_append, ih]

private lemma flatMap_filter_not (es : List (ℕ × ℕ)) (k : ℕ) :
    (es.flatMap fun e => if decide (e.1 = k) then [] else [e]) =
      es.filter fun e => !decide (e.1 = k) := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    by_cases h1 : e.1 = k
    · rw [if_pos (decide_eq_true h1), decide_eq_true h1, Bool.not_true, if_neg (by simp), List.nil_append, ih]
    · rw [if_neg (by simp [h1]), decide_eq_false h1, Bool.not_false, if_pos rfl, List.singleton_append, ih]

private lemma list_perm_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter (fun x => !p x) ++ l.filter p) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.filter_cons]
    cases hp : p x with
    | false => simpa using List.Perm.cons x ih
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm

private lemma filter_map_pair_len (ts : List ℕ) (hnd : ts.Nodup) (k v : ℕ) :
    ((ts.map fun t => (k, t)).filter fun e => decide (e.2 = v)).length =
      if v ∈ ts then 1 else 0 := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.filter_cons, List.mem_cons]
    by_cases hvt : t = v
    · subst hvt
      simp only [decide_true, List.length_cons, true_or, ↓reduceIte]
      have h0 := ih hnd.2
      simp only [hnd.1, ↓reduceIte] at h0
      omega
    · simp only [decide_eq_false hvt, Bool.false_eq_true, ↓reduceIte, Ne.symm hvt, false_or]
      exact ih hnd.2

private lemma splitOutAll_spec (NUn : List Bool) (edges : List (ℕ × ℕ))
    (hE : ∀ e ∈ edges, e.1 < NUn.length ∧ e.2 < NUn.length ∧ e.1 ≠ e.2)
    (hnd : edges.Nodup) :
    let res := splitOutAll NUn edges
    NUn.length ≤ res.1.length ∧
    (∀ e ∈ res.2, e.1 < res.1.length ∧ e.2 < res.1.length ∧ e.1 ≠ e.2) ∧
    res.2.Nodup ∧
    (∀ v, outDeg res.2 v ≤ 2) ∧
    (∀ v, v < NUn.length → inDeg res.2 v = inDeg edges v) ∧
    (∀ v, NUn.length ≤ v → inDeg res.2 v ≤ 1) ∧
    (matOf1 res.1.length res.2).permanent = (matOf1 NUn.length edges).permanent := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ NUn.length),
      let res := (List.range k).foldl splitOutVertex (NUn, edges)
      NUn.length ≤ res.1.length ∧
      (∀ e ∈ res.2, e.1 < res.1.length ∧ e.2 < res.1.length ∧ e.1 ≠ e.2) ∧
      res.2.Nodup ∧
      (∀ v, v < k → outDeg res.2 v ≤ 2) ∧
      (∀ v, NUn.length ≤ v → outDeg res.2 v ≤ 2) ∧
      (∀ v, v < NUn.length → inDeg res.2 v = inDeg edges v) ∧
      (∀ v, NUn.length ≤ v → inDeg res.2 v ≤ 1) ∧
      (matOf1 res.1.length res.2).permanent = (matOf1 NUn.length edges).permanent := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      have hout_hi : ∀ v, NUn.length ≤ v → outDeg edges v = 0 := by
        intro v hv; unfold outDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
        have := (hE e he).1; simp; omega
      have hin_hi : ∀ v, NUn.length ≤ v → inDeg edges v = 0 := by
        intro v hv; unfold inDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
        have := (hE e he).2.1; simp; omega
      exact ⟨le_refl _, hE, hnd, fun _ h => by omega, fun v hv => by rw [hout_hi v hv]; omega,
        fun _ _ => trivial, fun v hv => by rw [hin_hi v hv]; omega, rfl⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hlen, hE1, hnd1, hout_lt, hout_hi, hin_old, hin_hi, hperm1⟩ := ih (by omega)
      set st := (List.range k).foldl splitOutVertex (NUn, edges)
      unfold splitOutVertex
      set outT := st.2.flatMap fun e => if decide (e.1 = k) then [e.2] else []
      set restE := st.2.flatMap fun e => if decide (e.1 = k) then [] else [e]
      have houtT_eq : outT = (st.2.filter fun e => decide (e.1 = k)).map Prod.snd :=
        flatMap_filter_snd st.2 k
      have hrestE_eq : restE = st.2.filter fun e => !decide (e.1 = k) :=
        flatMap_filter_not st.2 k
      have hperm_part : st.2.Perm (restE ++ outT.map fun t => (k, t)) := by
        rw [houtT_eq, hrestE_eq, List.map_map]
        have hmap_k : (st.2.filter fun e => decide (e.1 = k)).map (fun e => (k, e.2)) =
            st.2.filter fun e => decide (e.1 = k) := by
          trans (st.2.filter fun e => decide (e.1 = k)).map id
          · apply List.map_congr_left
            intro e he
            have hk' : e.1 = k := by simpa using (List.mem_filter.mp he).2
            exact Prod.ext hk'.symm rfl
          · exact List.map_id _
        change st.2.Perm ((st.2.filter fun e => !decide (e.1 = k)) ++
          (st.2.filter fun e => decide (e.1 = k)).map fun e => (k, e.2))
        rw [hmap_k]
        exact list_perm_filter_not (fun e => decide (e.1 = k)) st.2
      have htargs : ∀ t ∈ outT, t < st.1.length ∧ t ≠ k := by
        intro t ht
        rw [houtT_eq, List.mem_map] at ht
        rcases ht with ⟨e, he, rfl⟩
        rcases List.mem_filter.mp he with ⟨he1, he2⟩
        have hek : e.1 = k := by simpa using he2
        obtain ⟨_, a2, a3⟩ := hE1 e he1
        exact ⟨a2, fun h => a3 (hek.trans h.symm)⟩
      have htnd : outT.Nodup := by
        rw [houtT_eq]
        apply List.Nodup.map_on
        · intro e1 he1 e2 he2 heq
          have h1 : e1.1 = k := by simpa using (List.mem_filter.mp he1).2
          have h2 : e2.1 = k := by simpa using (List.mem_filter.mp he2).2
          exact Prod.ext (h1.trans h2.symm) heq
        · exact hnd1.filter _
      have hrest_bd : ∀ e ∈ restE, e.1 < st.1.length ∧ e.2 < st.1.length ∧ e.1 ≠ e.2 := by
        intro e he; rw [hrestE_eq] at he; exact hE1 e (List.mem_filter.mp he).1
      have hrest_nd : restE.Nodup := by rw [hrestE_eq]; exact hnd1.filter _
      have hrest_noc : ∀ e ∈ restE, e.1 ≠ k := by
        intro e he; rw [hrestE_eq] at he; simpa using (List.mem_filter.mp he).2
      have hchain := splitOutChain_spec outT.length outT 0 (by simp) k st.1 restE (by omega) htargs htnd hrest_bd hrest_nd hrest_noc
      obtain ⟨hlen2, hE2, hnd2, hout_old2, hout_k2, hout_hi2, hin_old2, hin_hi2, hperm2⟩ := hchain
      have hout_rest_eq : ∀ v, v ≠ k → outDeg restE v = outDeg st.2 v := by
        intro v hne
        have hperm_out := (hperm_part.filter (fun e => decide (e.1 = v))).length_eq
        unfold outDeg
        rw [hperm_out, List.filter_append, List.length_append]
        have hzero : ((outT.map fun t => (k, t)).filter fun e => decide (e.1 = v)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro e he; rcases List.mem_map.mp he with ⟨t, _, rfl⟩; simp [hne.symm]
        omega
      have hin_rest_eq : ∀ v, inDeg st.2 v = inDeg restE v + if v ∈ outT then 1 else 0 := by
        intro v
        have hperm_in := (hperm_part.filter (fun e => decide (e.2 = v))).length_eq
        unfold inDeg
        rw [hperm_in, List.filter_append, List.length_append, filter_map_pair_len outT htnd k v]
      refine ⟨le_trans hlen hlen2, hE2, hnd2, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        by_cases hvk : v = k
        · rw [hvk]; exact hout_k2
        · rw [hout_old2 v (by omega) hvk, hout_rest_eq v hvk]; exact hout_lt v (by omega)
      · intro v hv
        by_cases hvs : v < st.1.length
        · rw [hout_old2 v hvs (by omega), hout_rest_eq v (by omega)]; exact hout_hi v hv
        · exact hout_hi2 v (by omega)
      · intro v hv
        rw [hin_old2 v (by omega), ← hin_rest_eq v, hin_old v hv]
      · intro v hv
        by_cases hvs : v < st.1.length
        · rw [hin_old2 v hvs, ← hin_rest_eq v]; exact hin_hi v hv
        · exact hin_hi2 v (by omega)
      · exact hperm2.trans ((matOf1_perm hperm_part).symm ▸ hperm1)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hgen NUn.length (le_refl _)
  refine ⟨h1, h2, h3, fun v => ?_, h6, h7, h8⟩
  by_cases hv : v < NUn.length
  · exact h4 v hv
  · exact h5 v (by omega)

private lemma deg_le_two_exists_pair {N : ℕ} (edges : List (ℕ × ℕ))
    (hE : ∀ e ∈ edges, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2)
    (hnd : edges.Nodup) (hOut : ∀ v, outDeg edges v ≤ 2) (hIn : ∀ v, inDeg edges v ≤ 2) :
    let A := matOf1 N edges
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ i, A i i = 1 ∧
      ∃ u v w z, ∀ j, (A i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
        (A j i = 0 ∨ j = i ∨ j = w ∨ j = z)) := by
  intro A
  have hmem_sum : ∀ i j : Fin N,
      edgeSum (edges.map fun e => (e.1, (e.2, 1))) i.val j.val =
        if (i.val, j.val) ∈ edges then (1 : ℚ) else 0 := by
    intro i j
    unfold edgeSum
    rw [List.map_map]
    clear hOut hIn hE
    induction edges with
    | nil => simp
    | cons e t ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, Nat.cast_one, List.mem_cons]
      by_cases he : e.1 = i.val ∧ e.2 = j.val
      · have heq : e = (i.val, j.val) := Prod.ext he.1 he.2
        subst heq
        have hnot : (i.val, j.val) ∉ t := hnd.1
        rw [if_pos ⟨rfl, rfl⟩, ih hnd.2, if_neg hnot, add_zero, if_pos (Or.inl rfl)]
      · have hne : (i.val, j.val) ≠ e := fun h => he ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩
        rw [if_neg he, zero_add, ih hnd.2]
        simp [hne]
  have hA_val : ∀ i j : Fin N, A i j = if i = j ∨ (i.val, j.val) ∈ edges then 1 else 0 := by
    intro i j
    simp only [A, matOf1, matOf, Matrix.of_apply, hmem_sum]
    by_cases hij : i = j
    · subst hij
      have hnot : (i.val, i.val) ∉ edges := fun hm => (hE _ hm).2.2 rfl
      simp [hnot]
    · simp [hij]
  refine ⟨fun i j => by rw [hA_val]; split_ifs <;> simp, fun i => ?_⟩
  refine ⟨by rw [hA_val, if_pos (Or.inl rfl)], ?_⟩
  have hex2 : ∀ (ls : List (Fin N)), ls.length ≤ 2 → ∃ u v : Fin N, ∀ j ∈ ls, j = u ∨ j = v := by
    intro ls hlen
    cases ls with
    | nil => exact ⟨i, i, fun _ h => nomatch h⟩
    | cons a t =>
      cases t with
      | nil => exact ⟨a, a, fun j hj => by simp at hj; exact Or.inl hj⟩
      | cons b t2 =>
        cases t2 with
        | nil => exact ⟨a, b, fun j hj => by simpa using hj⟩
        | cons _ _ => simp at hlen
  let outL : List (Fin N) := (edges.filter fun e => decide (e.1 = i.val)).attach.map fun ⟨e, he⟩ =>
    ⟨e.2, (hE e (List.mem_filter.mp he).1).2.1⟩
  let inL : List (Fin N) := (edges.filter fun e => decide (e.2 = i.val)).attach.map fun ⟨e, he⟩ =>
    ⟨e.1, (hE e (List.mem_filter.mp he).1).1⟩
  obtain ⟨u, v, huv⟩ := hex2 outL (by simp [outL]; exact hOut i.val)
  obtain ⟨w, z, hwz⟩ := hex2 inL (by simp [inL]; exact hIn i.val)
  refine ⟨u, v, w, z, fun j => ⟨?_, ?_⟩⟩
  · rw [hA_val]
    by_cases hij : i = j
    · exact Or.inr (Or.inl hij.symm)
    · by_cases hm : (i.val, j.val) ∈ edges
      · have hjmem : j ∈ outL := by
          simp only [outL, List.mem_map, List.mem_attach, true_and, Subtype.exists]
          exact ⟨(i.val, j.val), List.mem_filter.mpr ⟨hm, by simp⟩, Fin.ext rfl⟩
        rcases huv j hjmem with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (if_neg (by simp [hij, hm]))
  · rw [hA_val]
    by_cases hji : j = i
    · exact Or.inr (Or.inl hji)
    · by_cases hm : (j.val, i.val) ∈ edges
      · have hjmem : j ∈ inL := by
          simp only [inL, List.mem_map, List.mem_attach, true_and, Subtype.exists]
          exact ⟨(j.val, i.val), List.mem_filter.mpr ⟨hm, by simp⟩, Fin.ext rfl⟩
        rcases hwz j hjmem with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (if_neg (by simp [hji, hm]))

/-! ## Part 3: Full Reduction Algorithm, Correctness Proof, and `IsPolyTime` Proofs -/

/-! ### 3.1 Reduction Algorithm (`hPoly`) -/

private def buildWEdges (l : ℕ) (lUn : List Bool) (entriesW : List RatTriple) (mc : List ℕ) :
    List (ℕ × (ℕ × ℕ)) :=
  (List.range lUn.length).flatMap fun i =>
    let row := get0 mc i - 1
    (List.range lUn.length).flatMap fun j =>
      let u := (entriesW[row * l + j]?.getD (false, (0, 1))).2.1
      if decide (i = j) then
        if decide (1 < u) then [(i, (i, u - 1))] else []
      else
        if decide (0 < u) then [(i, (j, u))] else []

private def hasEdge (edges : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  edges.foldl (fun acc e => acc || (decide (e.1 = i) && decide (e.2 = j))) false

private def encodeMatOf1 (NUn : List Bool) (edges : List (ℕ × ℕ)) : List Bool :=
  codePoly NUn.length ++
    (List.range NUn.length).flatMap fun i =>
      (List.range NUn.length).flatMap fun j =>
        if decide (i = j) || hasEdge edges i j then enc1 else enc0

private def reduceGraph (l : ℕ) (lUn : List Bool) (entriesW : List RatTriple) (mc : List ℕ) :
    List Bool × List (ℕ × ℕ) :=
  let wEdges := buildWEdges l lUn entriesW mc
  let exp := expandAllEdges lUn wEdges
  let sp1 := splitOutAll exp.1 exp.2
  let sp2 := splitOutAll sp1.1 (sp1.2.map Prod.swap)
  (sp2.1, sp2.2.map Prod.swap)

private def hPolyStage1 (d : ℕ × (List RatTriple × List Bool)) :
    ℕ × (List Bool × (List RatTriple × List Bool)) :=
  (d.1, (makeUnaryFromBound (d.2.1.map fun _ => true) d.1,
    (d.2.1, d.2.1.map fun e => decide (0 < e.2.1))))

private def hPolyStage2 (m : ℕ × (List Bool × (List RatTriple × List Bool))) :
    (ℕ × List Bool) × (List RatTriple × (Bool × List ℕ)) :=
  ((m.1, m.2.1), (m.2.2.1, findMatching m.1 m.2.1 m.2.2.2))

private def encodeGraph (g : List Bool × List (ℕ × ℕ)) : List Bool :=
  encodeMatOf1 g.1 g.2

private def projRed (s : (ℕ × List Bool) × (List RatTriple × (Bool × List ℕ))) :
    (ℕ × List Bool) × (List RatTriple × List ℕ) :=
  (s.1, (s.2.1, s.2.2.2))

private def reduceGraphQ (q : (ℕ × List Bool) × (List RatTriple × List ℕ)) :
    List Bool × List (ℕ × ℕ) :=
  reduceGraph q.1.1 q.1.2 q.2.1 q.2.2

private def hPolyStage3A (s : (ℕ × List Bool) × (List RatTriple × (Bool × List ℕ))) :
    Bool × (List Bool × List (ℕ × ℕ)) :=
  (s.2.2.1, reduceGraphQ (projRed s))

private def hPolyStage3B (p : Bool × (List Bool × List (ℕ × ℕ))) : List Bool :=
  if !p.1 then
    [false] ++ codePoly 1 ++ enc1
  else
    [true] ++ encodeGraph p.2

private def hPolyStage3 (s : (ℕ × List Bool) × (List RatTriple × (Bool × List ℕ))) :
    List Bool :=
  hPolyStage3B (hPolyStage3A s)

private def hPoly (w : List Bool) : List Bool :=
  hPolyStage3 (hPolyStage2 (hPolyStage1 (decodeInst w)))

/-! ### 3.2 Correctness Proof (`hPoly_spec`) -/

private lemma hasEdge_iff (edges : List (ℕ × ℕ)) (i j : ℕ) :
    hasEdge edges i j = true ↔ (i, j) ∈ edges := by
  have hgen : ∀ (es : List (ℕ × ℕ)) (acc : Bool),
      es.foldl (fun a e => a || (decide (e.1 = i) && decide (e.2 = j))) acc = true ↔
        acc = true ∨ (i, j) ∈ es := by
    intro es
    induction es with
    | nil => intro acc; simp
    | cons e t ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      constructor
      · intro h
        rcases h with h1 | h2
        · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
          rcases h1 with ha | ⟨h1, h2⟩
          · exact Or.inl ha
          · exact Or.inr (Or.inl (Prod.ext h1.symm h2.symm))
        · exact Or.inr (Or.inr h2)
      · intro h
        rcases h with ha | (heq | ht)
        · left; simp [ha]
        · left; rw [← heq]; simp
        · exact Or.inr ht
  simpa [hasEdge] using hgen edges false

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : ℕ → List β) :
    (List.finRange n).flatMap (fun i => f i.val) = (List.range n).flatMap f := by
  have hmap : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2; simp
  rw [← hmap, List.flatMap_map]

private lemma flatMap_finRange_getElem? {α : Type*} (l : ℕ) (f : Fin l → List α)
    (hflen : ∀ i, (f i).length = l) (i j : Fin l) :
    ((List.finRange l).flatMap f)[i.val * l + j.val]? = (f i)[j.val]? := by
  have hgen : ∀ (xs : List (Fin l)) (k : ℕ) (hk : k < xs.length),
      (∀ x ∈ xs, (f x).length = l) →
      (xs.flatMap f)[k * l + j.val]? = (f (xs[k]'hk))[j.val]? := by
    intro xs
    induction xs with
    | nil => intro k hk; simp at hk
    | cons x t ih =>
      intro k hk hall
      have hx : (f x).length = l := hall x (by simp)
      simp only [List.flatMap_cons]
      cases k with
      | zero =>
        simp only [zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem?_append_left (by omega)]
      | succ k' =>
        simp only [List.length_cons] at hk
        rw [show (k' + 1) * l + j.val = (f x).length + (k' * l + j.val) by rw [hx]; ring]
        rw [List.getElem?_append_right (by omega)]
        rw [Nat.add_sub_cancel_left]
        exact ih k' (by omega) (fun y hy => hall y (by simp [hy]))
  have h1 := hgen (List.finRange l) i.val (by simp) (fun x _ => hflen x)
  simpa using h1

private lemma entriesW_getElem? {l : ℕ} (W : Matrix (Fin l) (Fin l) ℚ) (i j : Fin l) :
    ((List.finRange l).flatMap fun r => (List.finRange l).map fun c => ratToTriple (W r c))[i.val * l + j.val]? =
      some (ratToTriple (W i j)) := by
  rw [flatMap_finRange_getElem? l (fun r => (List.finRange l).map fun c => ratToTriple (W r c))
    (fun _ => by simp) i j]
  simp

private lemma ratToTriple_natCast (u : ℕ) : (ratToTriple (u : ℚ)).2.1 = u := by
  simp [ratToTriple]

private lemma buildWEdges_spec {l : ℕ} (W : Matrix (Fin l) (Fin l) ℚ)
    (hNat : ∀ i j, ∃ u : ℕ, W i j = (u : ℚ))
    (lUn : List Bool) (hlUn : lUn.length = l)
    (mc : List ℕ) (σ : Equiv.Perm (Fin l))
    (hmc : ∀ j : Fin l, get0 mc j.val = (σ j).val + 1)
    (hpos : ∀ j : Fin l, W (σ j) j ≠ 0) :
    let entriesW := (List.finRange l).flatMap fun r => (List.finRange l).map fun c => ratToTriple (W r c)
    let wEdges := buildWEdges l lUn entriesW mc
    (∀ e ∈ wEdges, e.1 < l ∧ e.2.1 < l ∧ 0 < e.2.2) ∧
    (wEdges.map fun e => (e.1, e.2.1)).Nodup ∧
    matOf l wEdges = Matrix.of fun i j => W (σ i) j := by
  intro entriesW wEdges
  have hget : ∀ i j : Fin l,
      (entriesW[(get0 mc i.val - 1) * l + j.val]?.getD (false, (0, 1))).2.1 = (W (σ i) j).num.natAbs := by
    intro i j
    rw [hmc i, Nat.add_sub_cancel, entriesW_getElem? W (σ i) j]
    rfl
  have hval_u : ∀ i j : Fin l,
      ((entriesW[(get0 mc i.val - 1) * l + j.val]?.getD (false, (0, 1))).2.1 : ℚ) = W (σ i) j := by
    intro i j
    obtain ⟨u, hu⟩ := hNat (σ i) j
    rw [hget i j, hu]
    simp
  have hmem_iff : ∀ e : ℕ × (ℕ × ℕ), e ∈ wEdges ↔
      ∃ i j : Fin l, e.1 = i.val ∧ e.2.1 = j.val ∧
        let u := (entriesW[(get0 mc i.val - 1) * l + j.val]?.getD (false, (0, 1))).2.1
        (i = j ∧ 1 < u ∧ e.2.2 = u - 1) ∨ (i ≠ j ∧ 0 < u ∧ e.2.2 = u) := by
    intro e
    unfold wEdges buildWEdges
    rw [hlUn]
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨i, hi, j, hj, hmem⟩
      refine ⟨⟨i, hi⟩, ⟨j, hj⟩, ?_⟩
      dsimp only at hmem ⊢
      by_cases hij : i = j
      · rw [if_pos (decide_eq_true hij)] at hmem
        split_ifs at hmem with hu
        · simp only [decide_eq_true_eq] at hu
          simp only [List.mem_singleton] at hmem
          rw [hmem]
          exact ⟨rfl, hij, Or.inl ⟨Fin.ext hij, hu, rfl⟩⟩
        · simp at hmem
      · rw [if_neg (by simp [hij])] at hmem
        split_ifs at hmem with hu
        · simp only [decide_eq_true_eq] at hu
          simp only [List.mem_singleton] at hmem
          rw [hmem]
          exact ⟨rfl, rfl, Or.inr ⟨fun h => hij (congrArg Fin.val h), hu, rfl⟩⟩
        · simp at hmem
    · rintro ⟨i, j, he1, he2, hcond⟩
      refine ⟨i.val, i.isLt, j.val, j.isLt, ?_⟩
      rcases hcond with ⟨rfl, hu, he3⟩ | ⟨hne, hu, he3⟩
      · rw [if_pos (decide_eq_true rfl), if_pos (decide_eq_true hu), List.mem_singleton]
        exact Prod.ext he1 (Prod.ext he2 he3)
      · have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
        rw [if_neg (by simp [hne']), if_pos (decide_eq_true hu), List.mem_singleton]
        exact Prod.ext he1 (Prod.ext he2 he3)
  have hbd : ∀ e ∈ wEdges, e.1 < l ∧ e.2.1 < l ∧ 0 < e.2.2 := by
    intro e he
    obtain ⟨i, j, he1, he2, hcond⟩ := (hmem_iff e).mp he
    rcases hcond with ⟨_, hu, he3⟩ | ⟨_, hu, he3⟩
    · exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩
  have hnd : (wEdges.map fun e => (e.1, e.2.1)).Nodup := by
    unfold wEdges buildWEdges
    rw [hlUn, List.map_flatMap]
    have hinner_nd : ∀ i,
        ((List.range l).flatMap fun j =>
          let row := get0 mc i - 1
          let u := (entriesW[row * l + j]?.getD (false, (0, 1))).2.1
          (if decide (i = j) then if decide (1 < u) then [(i, (i, u - 1))] else []
           else if decide (0 < u) then [(i, (j, u))] else []).map fun e => (e.1, e.2.1)).Nodup := by
      intro i
      rw [List.nodup_flatMap]
      refine ⟨fun j _ => by dsimp only; split_ifs <;> simp, ?_⟩
      refine List.nodup_range.pairwise_of_forall_ne fun j1 _ j2 _ hne => ?_
      intro p hp1 hp2
      dsimp only at hp1 hp2
      split_ifs at hp1 <;> simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp1
      all_goals
        split_ifs at hp2 <;> simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp2
      all_goals
        try (simp only [decide_eq_true_eq] at *; rw [hp1] at hp2; have := congrArg Prod.snd hp2; dsimp at this; omega)
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · simpa only [List.map_flatMap] using hinner_nd i
    · refine List.nodup_range.pairwise_of_forall_ne fun i1 _ i2 _ hne => ?_
      intro p hp1 hp2
      simp only [List.map_flatMap, List.mem_flatMap, List.mem_range] at hp1 hp2
      rcases hp1 with ⟨j1, _, h1⟩
      rcases hp2 with ⟨j2, _, h2⟩
      have hfst : ∀ i j, p ∈ (let u := (entriesW[(get0 mc i - 1) * l + j]?.getD (false, (0, 1))).2.1
          (if decide (i = j) then if decide (1 < u) then [(i, (i, u - 1))] else []
           else if decide (0 < u) then [(i, (j, u))] else []).map fun e => (e.1, e.2.1)) → p.1 = i := by
        intro i j hm; dsimp only at hm
        split_ifs at hm <;> simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
        all_goals (rw [hm])
      have h1' := hfst i1 j1 h1
      have h2' := hfst i2 j2 h2
      omega
  refine ⟨hbd, hnd, ?_⟩
  ext i j
  simp only [matOf, Matrix.of_apply]
  have hsum : edgeSum wEdges i.val j.val =
      let u := (entriesW[(get0 mc i.val - 1) * l + j.val]?.getD (false, (0, 1))).2.1
      if i = j then (if 1 < u then ((u - 1 : ℕ) : ℚ) else 0)
      else (if 0 < u then (u : ℚ) else 0) := by
    have huniq : ∀ (es : List (ℕ × (ℕ × ℕ))),
        (es.map fun e => (e.1, e.2.1)).Nodup →
        (∀ e ∈ es, e.1 = i.val → e.2.1 = j.val → e.2.2 =
          let u := (entriesW[(get0 mc i.val - 1) * l + j.val]?.getD (false, (0, 1))).2.1
          if i = j then u - 1 else u) →
        edgeSum es i.val j.val =
          if (i.val, j.val) ∈ es.map fun e => (e.1, e.2.1) then
            ((if i = j then (entriesW[(get0 mc i.val - 1) * l + j.val]?.getD (false, (0, 1))).2.1 - 1
              else (entriesW[(get0 mc i.val - 1) * l + j.val]?.getD (false, (0, 1))).2.1 : ℕ) : ℚ)
          else 0 := by
      intro es
      induction es with
      | nil => intro _ _; simp [edgeSum]
      | cons e t ih =>
        intro hnd_es hval_es
        simp only [List.map_cons, List.nodup_cons] at hnd_es
        rw [edgeSum_cons]
        by_cases he : e.1 = i.val ∧ e.2.1 = j.val
        · rw [if_pos he]
          have hnot_t : (i.val, j.val) ∉ t.map fun x => (x.1, x.2.1) := by
            rw [← he.1, ← he.2]; exact hnd_es.1
          have ht0 := ih hnd_es.2 (fun x hx => hval_es x (by simp [hx]))
          rw [if_neg hnot_t] at ht0
          rw [ht0, add_zero, if_pos (by simp [he.1, he.2])]
          rw [hval_es e (by simp) he.1 he.2]
        · rw [if_neg he, zero_add]
          rw [ih hnd_es.2 (fun x hx => hval_es x (by simp [hx]))]
          have hne_pair : (i.val, j.val) ≠ (e.1, e.2.1) := fun h =>
            he ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
          simp only [List.map_cons, List.mem_cons, hne_pair, false_or]
    rw [huniq wEdges hnd]
    · set u := (entriesW[(get0 mc i.val - 1) * l + j.val]?.getD (false, (0, 1))).2.1
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl]
        by_cases hu : 1 < u
        · rw [if_pos hu, if_pos]
          exact List.mem_map.mpr ⟨(i.val, (i.val, u - 1)),
            (hmem_iff (i.val, (i.val, u - 1))).mpr ⟨i, i, rfl, rfl, Or.inl ⟨rfl, hu, rfl⟩⟩, rfl⟩
        · rw [if_neg hu, if_neg]
          intro hm
          rcases List.mem_map.mp hm with ⟨e, he, heq⟩
          obtain ⟨i', j', hi', hj', hc⟩ := (hmem_iff e).mp he
          have heqi : i' = i := Fin.ext (hi'.symm.trans (congrArg Prod.fst heq))
          have heqj : j' = i := Fin.ext (hj'.symm.trans (congrArg Prod.snd heq))
          subst heqi; subst heqj
          rcases hc with ⟨_, hu', _⟩ | ⟨hne, _, _⟩
          · exact hu hu'
          · exact hne rfl
      · rw [if_neg hij, if_neg hij]
        by_cases hu : 0 < u
        · rw [if_pos hu, if_pos]
          exact List.mem_map.mpr ⟨(i.val, (j.val, u)),
            (hmem_iff (i.val, (j.val, u))).mpr ⟨i, j, rfl, rfl, Or.inr ⟨hij, hu, rfl⟩⟩, rfl⟩
        · rw [if_neg hu, if_neg]
          intro hm
          rcases List.mem_map.mp hm with ⟨e, he, heq⟩
          obtain ⟨i', j', hi', hj', hc⟩ := (hmem_iff e).mp he
          have heqi : i' = i := Fin.ext (hi'.symm.trans (congrArg Prod.fst heq))
          have heqj : j' = j := Fin.ext (hj'.symm.trans (congrArg Prod.snd heq))
          subst heqi; subst heqj
          rcases hc with ⟨heq', _, _⟩ | ⟨_, hu', _⟩
          · exact hij heq'
          · exact hu hu'
    · intro e he h1 h2
      obtain ⟨i', j', hi', hj', hc⟩ := (hmem_iff e).mp he
      have heqi : i' = i := Fin.ext (hi'.symm.trans h1)
      have heqj : j' = j := Fin.ext (hj'.symm.trans h2)
      subst heqi; subst heqj
      rcases hc with ⟨rfl, _, he3⟩ | ⟨hne, _, he3⟩
      · simp [he3]
      · simp [hne, he3]
  rw [hsum, ← hval_u i j]
  set u := (entriesW[(get0 mc i.val - 1) * l + j.val]?.getD (false, (0, 1))).2.1
  by_cases hij : i = j
  · subst hij
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      have hw0 : W (σ i) i = 0 := by rw [← hval_u i i]; change (u : ℚ) = 0; rw [hu0]; simp
      exact hpos i hw0
    rw [if_pos rfl, if_pos rfl]
    by_cases hu1 : 1 < u
    · rw [if_pos hu1, Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]; ring
    · have hu_eq : u = 1 := by omega
      rw [if_neg hu1, hu_eq]; norm_num
  · rw [if_neg hij, if_neg hij, zero_add]
    by_cases hu0 : 0 < u
    · rw [if_pos hu0]
    · have hu_eq : u = 0 := by omega
      rw [if_neg hu0, hu_eq]; simp

private lemma encodeMatOf1_eq (NUn : List Bool) (edges : List (ℕ × ℕ))
    (hE : ∀ e ∈ edges, e.1 < NUn.length ∧ e.2 < NUn.length ∧ e.1 ≠ e.2)
    (hnd : edges.Nodup) :
    encodeMatOf1 NUn edges = encodeInstance NUn.length (matOf1 NUn.length edges) 0 := by
  have hmem_sum : ∀ i j : Fin NUn.length,
      edgeSum (edges.map fun e => (e.1, (e.2, 1))) i.val j.val =
        if (i.val, j.val) ∈ edges then (1 : ℚ) else 0 := by
    intro i j
    unfold edgeSum
    rw [List.map_map]
    clear hE
    induction edges with
    | nil => simp
    | cons e t ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, Nat.cast_one, List.mem_cons]
      by_cases he : e.1 = i.val ∧ e.2 = j.val
      · have heq : e = (i.val, j.val) := Prod.ext he.1 he.2
        subst heq
        rw [if_pos ⟨rfl, rfl⟩, ih hnd.2, if_neg hnd.1, add_zero, if_pos (Or.inl rfl)]
      · have hne : (i.val, j.val) ≠ e := fun h => he ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩
        rw [if_neg he, zero_add, ih hnd.2]; simp [hne]
  have hent : ∀ i j : Fin NUn.length,
      encodeRat (matOf1 NUn.length edges i j) =
        if decide (i.val = j.val) || hasEdge edges i.val j.val then enc1 else enc0 := by
    intro i j
    simp only [matOf1, matOf, Matrix.of_apply, hmem_sum]
    by_cases hij : i = j
    · subst hij
      have hnot : (i.val, i.val) ∉ edges := fun hm => (hE _ hm).2.2 rfl
      simp [hnot, enc1]
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [if_neg hij, zero_add]
      by_cases hm : (i.val, j.val) ∈ edges
      · rw [if_pos hm, if_pos (by simp [(hasEdge_iff edges i.val j.val).mpr hm])]; rfl
      · have hf : hasEdge edges i.val j.val = false := by
          cases hh : hasEdge edges i.val j.val with
          | false => rfl
          | true => exact absurd ((hasEdge_iff edges i.val j.val).mp hh) hm
        rw [if_neg hm, if_neg (by simp [hv, hf])]; rfl
  unfold encodeMatOf1 encodeInstance
  rw [codePoly_eq, List.replicate_zero, List.append_nil]
  congr 1
  rw [← flatMap_finRange_eq_range]
  apply List.flatMap_congr
  intro i _
  rw [← flatMap_finRange_eq_range]
  apply List.flatMap_congr
  intro j _
  exact (hent i j).symm

private lemma outDeg_map_swap (edges : List (ℕ × ℕ)) (v : ℕ) :
    outDeg (edges.map Prod.swap) v = inDeg edges v := by
  unfold outDeg inDeg
  rw [List.filter_map]
  simp only [List.length_map]
  rfl

private lemma inDeg_map_swap (edges : List (ℕ × ℕ)) (v : ℕ) :
    inDeg (edges.map Prod.swap) v = outDeg edges v := by
  unfold outDeg inDeg
  rw [List.filter_map]
  simp only [List.length_map]
  rfl

private lemma reduceGraph_spec {l : ℕ} (W : Matrix (Fin l) (Fin l) ℚ)
    (hNat : ∀ i j, ∃ u : ℕ, W i j = (u : ℚ))
    (lUn : List Bool) (hlUn : lUn.length = l)
    (mc : List ℕ) (σ : Equiv.Perm (Fin l))
    (hmc : ∀ j : Fin l, get0 mc j.val = (σ j).val + 1)
    (hpos : ∀ j : Fin l, W (σ j) j ≠ 0) :
    let entriesW := (List.finRange l).flatMap fun r => (List.finRange l).map fun c => ratToTriple (W r c)
    let g := reduceGraph l lUn entriesW mc
    (∀ e ∈ g.2, e.1 < g.1.length ∧ e.2 < g.1.length ∧ e.1 ≠ e.2) ∧
    g.2.Nodup ∧
    (∀ v, outDeg g.2 v ≤ 2) ∧
    (∀ v, inDeg g.2 v ≤ 2) ∧
    (matOf1 g.1.length g.2).permanent = W.permanent := by
  intro entriesW
  obtain ⟨hw_bd, hw_nd, hw_mat⟩ := buildWEdges_spec W hNat lUn hlUn mc σ hmc hpos
  generalize hw_eq : buildWEdges l lUn entriesW mc = wEdges at hw_bd hw_nd hw_mat
  have hexp_all := expandAllEdges_spec lUn wEdges (by simpa [hlUn] using hw_bd) hw_nd
  rcases hexp_eq : expandAllEdges lUn wEdges with ⟨expN, expE⟩
  rw [hexp_eq] at hexp_all
  obtain ⟨_, hexp_E, hexp_nd, hexp_perm⟩ := hexp_all
  have hsp1_all := splitOutAll_spec expN expE hexp_E hexp_nd
  rcases hsp1_eq : splitOutAll expN expE with ⟨sp1N, sp1E⟩
  rw [hsp1_eq] at hsp1_all
  obtain ⟨_, hsp1_E, hsp1_nd, hsp1_out, _, _, hsp1_perm⟩ := hsp1_all
  let t1 := sp1E.map Prod.swap
  have ht1_E : ∀ e ∈ t1, e.1 < sp1N.length ∧ e.2 < sp1N.length ∧ e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hsp1_E x hx
    exact ⟨h2, h1, h3.symm⟩
  have ht1_nd : t1.Nodup :=
    hsp1_nd.map (fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hsp2_all := splitOutAll_spec sp1N t1 ht1_E ht1_nd
  rcases hsp2_eq : splitOutAll sp1N t1 with ⟨sp2N, sp2E⟩
  rw [hsp2_eq] at hsp2_all
  obtain ⟨_, hsp2_E, hsp2_nd, hsp2_out, hsp2_in_lo, hsp2_in_hi, hsp2_perm⟩ := hsp2_all
  let finalE := sp2E.map Prod.swap
  have hfin_E : ∀ e ∈ finalE, e.1 < sp2N.length ∧ e.2 < sp2N.length ∧ e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hsp2_E x hx
    exact ⟨h2, h1, h3.symm⟩
  have hfin_nd : finalE.Nodup :=
    hsp2_nd.map (fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hfin_out : ∀ v, outDeg finalE v ≤ 2 := by
    intro v
    rw [outDeg_map_swap]
    by_cases hv : v < sp1N.length
    · rw [hsp2_in_lo v hv, inDeg_map_swap]; exact hsp1_out v
    · exact le_trans (hsp2_in_hi v (by omega)) (by omega)
  have hfin_in : ∀ v, inDeg finalE v ≤ 2 := by
    intro v
    rw [inDeg_map_swap]; exact hsp2_out v
  have hrg_eq : reduceGraph l lUn entriesW mc = (sp2N, finalE) := by
    unfold reduceGraph
    dsimp only
    rw [hw_eq, hexp_eq]
    dsimp only
    rw [hsp1_eq]
    dsimp only
    rw [hsp2_eq]
  rw [hrg_eq]
  refine ⟨hfin_E, hfin_nd, hfin_out, hfin_in, ?_⟩
  have hp_fin : (matOf1 sp2N.length finalE).permanent = (matOf1 sp2N.length sp2E).permanent :=
    (congrArg Matrix.permanent (matOf1_transpose sp2N.length sp2E).symm).trans (Matrix.permanent_transpose _)
  have hp_t1 : (matOf1 sp1N.length t1).permanent = (matOf1 sp1N.length sp1E).permanent :=
    (congrArg Matrix.permanent (matOf1_transpose sp1N.length sp1E).symm).trans (Matrix.permanent_transpose _)
  have hp_w : (matOf lUn.length wEdges).permanent = W.permanent := by
    have h1 : (matOf l wEdges).permanent = (Matrix.of fun i j => W (σ i) j).permanent :=
      congrArg Matrix.permanent hw_mat
    have h2 : (Matrix.of fun i j => W (σ i) j).permanent = W.permanent :=
      permanent_submatrix_perm_left W σ
    have h3 : (matOf lUn.length wEdges).permanent = (matOf l wEdges).permanent := by
      cases hlUn; rfl
    exact h3.trans (h1.trans h2)
  exact hp_fin.trans (hsp2_perm.trans (hp_t1.trans (hsp1_perm.trans (hexp_perm.trans hp_w))))

private lemma hPoly_spec :
    ∀ (l : ℕ) (W : Matrix (Fin l) (Fin l) ℚ), (∀ i j, ∃ u : ℕ, W i j = (u : ℚ)) →
      ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (s : Bool),
        hPoly (encodeInstance l W 0) = s :: encodeInstance n A 0 ∧
        ((∀ i j, A i j = 0 ∨ A i j = 1) ∧ ∀ i, A i i = 1 ∧
        ∃ u v w z, ∀ j, (A i j = 0 ∨ j = i ∨ j = u ∨ j = v) ∧
          (A j i = 0 ∨ j = i ∨ j = w ∨ j = z)) ∧
        W.permanent = (if s then (1 : ℚ) else 0) * A.permanent := by
  intro l W hNat
  let entriesW := (List.finRange l).flatMap fun r => (List.finRange l).map fun c => ratToTriple (W r c)
  have hentLen : entriesW.length = l * l := by
    simp [entriesW, List.length_flatMap, List.map_const']
  let lUn := makeUnaryFromBound (entriesW.map fun _ => true) l
  have hlUn : lUn.length = l := by
    apply length_makeUnaryFromBound
    rw [List.length_map, hentLen]
    cases l with
    | zero => simp
    | succ k => nlinarith
  let adj := entriesW.map fun e => decide (0 < e.2.1)
  have hadj : ∀ i j : Fin l, adjAt l adj i.val j.val = true ↔ W i j ≠ 0 := by
    intro i j
    unfold adjAt
    have hget : entriesW[i.val * l + j.val]? = some (ratToTriple (W i j)) := entriesW_getElem? W i j
    simp only [adj, List.getElem?_map, hget, Option.map_some, Option.getD_some, decide_eq_true_eq]
    obtain ⟨u, hu⟩ := hNat i j
    rw [hu, ratToTriple_natCast]
    constructor
    · intro h0 hq; have hu0 : u = 0 := Nat.cast_eq_zero.mp hq; omega
    · intro hne; by_contra h0; apply hne; rw [show u = 0 by omega]; simp
  obtain ⟨hmT, hmF⟩ := findMatching_spec W lUn hlUn adj hadj
  have hdec : decodeInst (encodeInstance l W 0) = (l, (entriesW, [])) := decodeInst_encodeInstance l W 0
  have hpoly_eq : hPoly (encodeInstance l W 0) =
      if !(findMatching l lUn adj).1 then [false] ++ codePoly 1 ++ enc1
      else [true] ++ encodeGraph (reduceGraph l lUn entriesW (findMatching l lUn adj).2) := by
    unfold hPoly hPolyStage3 hPolyStage3B hPolyStage3A reduceGraphQ projRed hPolyStage2 hPolyStage1
    rw [hdec]
  cases hmf : (findMatching l lUn adj).1 with
  | false =>
    rw [hpoly_eq, hmf]
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨1, (1 : Matrix (Fin 1) (Fin 1) ℚ), false, ?_, ?_, ?_⟩
    · simp only [encodeInstance, codePoly_eq, List.replicate_zero, List.append_nil,
        List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.singleton_append, Matrix.one_apply_eq]
      rfl
    · refine ⟨fun i j => Or.inr (by rw [Fin.eq_zero i, Fin.eq_zero j]; simp),
        fun i => ⟨by simp, i, i, i, i, fun j => ⟨Or.inr (Or.inl (by rw [Fin.eq_zero i, Fin.eq_zero j])),
          Or.inr (Or.inl (by rw [Fin.eq_zero i, Fin.eq_zero j]))⟩⟩⟩
    · simp [hmF hmf]
  | true =>
    rw [hpoly_eq, hmf]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨σ, hmc, hpos⟩ := hmT hmf
    have hrg_all := reduceGraph_spec W hNat lUn hlUn (findMatching l lUn adj).2 σ hmc hpos
    dsimp only at hrg_all
    rcases hrg_eq : reduceGraph l lUn entriesW (findMatching l lUn adj).2 with ⟨gN, gE⟩
    rw [hrg_eq] at hrg_all
    obtain ⟨hfin_E, hfin_nd, hfin_out, hfin_in, hperm⟩ := hrg_all
    refine ⟨gN.length, matOf1 gN.length gE, true, ?_, ?_, ?_⟩
    · unfold encodeGraph; rw [List.singleton_append, encodeMatOf1_eq gN gE hfin_E hfin_nd]
    · exact deg_le_two_exists_pair gE hfin_E hfin_nd hfin_out hfin_in
    · rw [if_pos rfl, one_mul, hperm]

/-! ### 3.3 Polynomial-Time Proofs (`isPolyTime_hPoly`) -/

private lemma bitEncode_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p.1).length ≤ (bitEncode p).length := by
  rcases p with ⟨a, b⟩; dsimp only; rw [bitEncode_pair_len]; omega

private lemma bitEncode_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p.2).length ≤ (bitEncode p).length := by
  rcases p with ⟨a, b⟩; dsimp only; rw [bitEncode_pair_len]; omega

private lemma bitEncode_pair_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode a).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

private lemma bitEncode_pair_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode b).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

private lemma bitEncode_nat_le_self (x : ℕ) : (bitEncode x).length ≤ x :=
  bitEncode_nat_le_of_lt_two_pow Nat.lt_two_pow_self

private lemma bitEncode_nat_le_of_le_self {x M : ℕ} (h : x ≤ M) : (bitEncode x).length ≤ M :=
  le_trans (bitEncode_nat_le_of_le h) (bitEncode_nat_le_self M)

private lemma bitEncode_nat_succ_le (x : ℕ) : (bitEncode (x + 1)).length ≤ (bitEncode x).length + 1 := by
  apply bitEncode_nat_le_of_lt_two_pow
  have h1 := nat_lt_two_pow_bitEncode_len x
  rw [pow_succ]
  omega

private lemma bitEncode_get0_le (xs : List ℕ) (j : ℕ) :
    (bitEncode (get0 xs j)).length ≤ (bitEncode xs).length := by
  unfold get0
  cases h : xs[j]? with
  | none =>
    simp only [Option.getD_none]
    change (Computability.encodeNat 0).length ≤ _
    exact Nat.zero_le _
  | some v =>
    simp only [Option.getD_some]
    exact elem_bitEncode_le_list_bitEncode (List.mem_of_getElem? h)

private lemma isPolyTime_neNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≠ p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => !(decide (p.1 = p.2))) :=
    isPolyTime_comp isPolyTime_eqNat isPolyTime_not
  have heq : (fun p : ℕ × ℕ => !(decide (p.1 = p.2))) = (fun p : ℕ × ℕ => decide (p.1 ≠ p.2)) := by
    funext ⟨a, b⟩; by_cases h : a = b <;> simp [h]
  exact heq ▸ h1

private lemma isPolyTime_adjAt :
    IsPolyTime (fun q : (ℕ × List Bool) × (ℕ × ℕ) => adjAt q.1.1 q.1.2 q.2.1 q.2.2) := by
  unfold adjAt
  exact combineP
    (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
    (combineP
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_mulNat)
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_addNat)
    (isPolyTime_listGetD false)

private lemma isPolyTime_get0 :
    IsPolyTime (fun p : List ℕ × ℕ => get0 p.1 p.2) :=
  isPolyTime_listGetD (0 : ℕ)

private lemma isPolyTime_setAt :
    IsPolyTime (fun q : (List ℕ × ℕ) × ℕ => setAt q.1.1 q.1.2 q.2) := by
  have hBody : IsPolyTime (fun r : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      if decide (r.2.2 = r.1.1.2) then r.1.2 else r.2.1) :=
    isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        isPolyTime_eqNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
  unfold setAt
  exact isPolyTime_mapCtx (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_zipIdx) hBody

private lemma findIdxVal_fold_mem (target : ℕ) (ys : List (ℕ × ℕ)) (acc : ℕ) :
    let res := ys.foldl (fun a p => if decide (p.1 = target) then p.2 else a) acc
    res = acc ∨ ∃ p ∈ ys, res = p.2 := by
  induction ys generalizing acc with
  | nil => exact Or.inl rfl
  | cons p t ih =>
    simp only [List.foldl_cons]
    set nxt := if decide (p.1 = target) then p.2 else acc
    rcases ih nxt with h1 | ⟨q, hq, h2⟩
    · rw [h1]; dsimp only [nxt]
      by_cases hp : p.1 = target
      · rw [if_pos (decide_eq_true hp)]; exact Or.inr ⟨p, by simp, rfl⟩
      · rw [if_neg (by simp [hp])]; exact Or.inl rfl
    · exact Or.inr ⟨q, by simp [hq], h2⟩

private lemma findIdxVal_le_len (xs : List ℕ) (target : ℕ) :
    findIdxVal xs target ≤ xs.length := by
  unfold findIdxVal
  rcases findIdxVal_fold_mem target xs.zipIdx 0 with h0 | ⟨p, hp, hpe⟩
  · omega
  · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, zero_add] at hpe
    omega

private lemma isPolyTime_findIdxVal :
    IsPolyTime (fun p : List ℕ × ℕ => findIdxVal p.1 p.2) := by
  have hStep : IsPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      if decide (q.2.1 = q.1.1) then q.2.2 else q.1.2) :=
    isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_eqNat)
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have hFold : IsPolyTime (fun r : ℕ × List (ℕ × ℕ) =>
      r.2.foldl (fun acc p => if decide (p.1 = r.1) then p.2 else acc) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0 : ℕ)) hStep Polynomial.X ?_
    intro target done rem
    change (bitEncode (done.foldl (fun acc p => if decide (p.1 = target) then p.2 else acc) 0)).length ≤ _
    simp only [Polynomial.eval_X]
    rcases findIdxVal_fold_mem target done 0 with h0 | ⟨p, hp, hpe⟩
    · rw [h0]; change (Computability.encodeNat 0).length ≤ _; exact Nat.zero_le _
    · rw [hpe]
      have h1 : (bitEncode p.2).length ≤ (bitEncode p).length := by
        rw [bitEncode_pair_len]; omega
      have h2 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hp)
      rw [bitEncode_pair_len]; omega
  unfold findIdxVal
  exact combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_zipIdx) hFold

private lemma bfsOneCol_fold_mem (l : ℕ) (adj : List Bool) (matchCol : List ℕ) (j : ℕ)
    (ys : List (ℕ × ℕ)) (acc : ℕ) :
    let res := ys.foldl (fun a p =>
      if decide (a = 0) then
        let mc := get0 matchCol p.2
        if decide (p.1 ≠ 0) && decide (mc ≠ 0) && adjAt l adj (mc - 1) j then mc else 0
      else a) acc
    res = acc ∨ res = 0 ∨ ∃ x ∈ matchCol, res = x := by
  induction ys generalizing acc with
  | nil => exact Or.inl rfl
  | cons p t ih =>
    simp only [List.foldl_cons]
    set nxt := if decide (acc = 0) then
      let mc := get0 matchCol p.2
      if decide (p.1 ≠ 0) && decide (mc ≠ 0) && adjAt l adj (mc - 1) j then mc else 0
    else acc
    rcases ih nxt with h1 | h2 | h3
    · rw [h1]; dsimp only [nxt]
      split_ifs
      · unfold get0
        cases hg : matchCol[p.2]? with
        | none => right; left; rfl
        | some v => right; right; exact ⟨v, List.mem_of_getElem? hg, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

private lemma bfsOneCol_mem (l : ℕ) (adj : List Bool) (matchCol colPar : List ℕ) (j : ℕ) :
    bfsOneCol l adj matchCol colPar j = 0 ∨ ∃ x ∈ matchCol, bfsOneCol l adj matchCol colPar j = x := by
  unfold bfsOneCol
  rcases bfsOneCol_fold_mem l adj matchCol j colPar.zipIdx 0 with h | h | h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

private lemma isPolyTime_bfsOneCol :
    IsPolyTime (fun q : ((ℕ × List Bool) × (List ℕ × List ℕ)) × ℕ =>
      bfsOneCol q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2) := by
  let A := (ℕ × List Bool) × (List ℕ × ℕ)
  have hL : IsPolyTime (fun r : (A × ℕ) × (ℕ × ℕ) => r.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hAdj : IsPolyTime (fun r : (A × ℕ) × (ℕ × ℕ) => r.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hMcList : IsPolyTime (fun r : (A × ℕ) × (ℕ × ℕ) => r.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hJ : IsPolyTime (fun r : (A × ℕ) × (ℕ × ℕ) => r.1.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
  have hAcc : IsPolyTime (fun r : (A × ℕ) × (ℕ × ℕ) => r.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hP1 : IsPolyTime (fun r : (A × ℕ) × (ℕ × ℕ) => r.2.1) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hP2 : IsPolyTime (fun r : (A × ℕ) × (ℕ × ℕ) => r.2.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hMcVal : IsPolyTime (fun r : (A × ℕ) × (ℕ × ℕ) => get0 r.1.1.2.1 r.2.2) :=
    combineP hMcList hP2 isPolyTime_get0
  have hCond : IsPolyTime (fun r : (A × ℕ) × (ℕ × ℕ) =>
      decide (r.2.1 ≠ 0) && decide (get0 r.1.1.2.1 r.2.2 ≠ 0) &&
        adjAt r.1.1.1.1 r.1.1.1.2 (get0 r.1.1.2.1 r.2.2 - 1) r.1.1.2.2) :=
    combineP
      (combineP
        (combineP hP1 (isPolyTime_const (0 : ℕ)) isPolyTime_neNat)
        (combineP hMcVal (isPolyTime_const (0 : ℕ)) isPolyTime_neNat)
        isPolyTime_and)
      (combineP (isPolyTime_pair hL hAdj)
        (isPolyTime_pair (combineP hMcVal (isPolyTime_const (1 : ℕ)) isPolyTime_subNat) hJ)
        isPolyTime_adjAt)
      isPolyTime_and
  have hStep : IsPolyTime (fun r : (A × ℕ) × (ℕ × ℕ) =>
      if decide (r.1.2 = 0) then
        if decide (r.2.1 ≠ 0) && decide (get0 r.1.1.2.1 r.2.2 ≠ 0) &&
          adjAt r.1.1.1.1 r.1.1.1.2 (get0 r.1.1.2.1 r.2.2 - 1) r.1.1.2.2 then
          get0 r.1.1.2.1 r.2.2
        else 0
      else r.1.2) :=
    isPolyTime_ite (combineP hAcc (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat)
      (isPolyTime_ite hCond hMcVal (isPolyTime_const (0 : ℕ))) hAcc
  have hFold : IsPolyTime (fun p : A × List (ℕ × ℕ) =>
      p.2.foldl (fun acc x =>
        if decide (acc = 0) then
          let mc := get0 p.1.2.1 x.2
          if decide (x.1 ≠ 0) && decide (mc ≠ 0) && adjAt p.1.1.1 p.1.1.2 (mc - 1) p.1.2.2 then mc else 0
        else acc) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0 : ℕ)) hStep Polynomial.X ?_
    intro a done rem
    simp only [Polynomial.eval_X]
    rcases bfsOneCol_fold_mem a.1.1 a.1.2 a.2.1 a.2.2 done 0 with h0 | h0 | ⟨x, hx, hxe⟩
    · rw [h0]; change (Computability.encodeNat 0).length ≤ _; exact Nat.zero_le _
    · rw [h0]; change (Computability.encodeNat 0).length ≤ _; exact Nat.zero_le _
    · rw [hxe]
      have h1 := elem_bitEncode_le_list_bitEncode hx
      have h2 := bitEncode_fst_le a.2
      have h3 := bitEncode_snd_le a
      have h4 := bitEncode_pair_fst_le a (done ++ rem)
      omega
  unfold bfsOneCol
  exact combineP
    (isPolyTime_pair
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst) isPolyTime_snd))
    (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_zipIdx)
    hFold

private lemma isPolyTime_bfsStep :
    IsPolyTime (fun q : (ℕ × List Bool) × (List ℕ × List ℕ) =>
      bfsStep q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hBody : IsPolyTime (fun r : ((ℕ × List Bool) × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
      if decide (r.2.1 = 0) then bfsOneCol r.1.1.1 r.1.1.2 r.1.2.1 r.1.2.2 r.2.2 else r.2.1) :=
    isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat)
      (combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_bfsOneCol)
      (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
  unfold bfsStep
  exact isPolyTime_mapCtx
    (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_zipIdx) hBody

private lemma bfsStep_elem_mem (l : ℕ) (adj : List Bool) (mc cp : List ℕ) :
    ∀ x ∈ bfsStep l adj mc cp, x = 0 ∨ x ∈ cp ∨ x ∈ mc := by
  intro x hx
  unfold bfsStep at hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  by_cases hp0 : p.1 = 0
  · rw [if_pos (decide_eq_true hp0)]
    rcases bfsOneCol_mem l adj mc cp p.2 with h0 | ⟨y, hy, hye⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inr (hye ▸ hy))
  · rw [if_neg (by simp [hp0])]
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx]
    exact Or.inr (Or.inl (List.getElem_mem hk))

private lemma findFreeCol_fold_mem (mc : List ℕ) (ys : List (ℕ × ℕ)) (acc : Bool × ℕ) :
    let res := ys.foldl (fun a p =>
      if a.1 then a
      else if decide (p.1 ≠ 0) && decide (get0 mc p.2 = 0) then (true, p.2)
      else a) acc
    res.2 = acc.2 ∨ ∃ p ∈ ys, res.2 = p.2 := by
  induction ys generalizing acc with
  | nil => exact Or.inl rfl
  | cons p t ih =>
    simp only [List.foldl_cons]
    set nxt := if acc.1 then acc
      else if decide (p.1 ≠ 0) && decide (get0 mc p.2 = 0) then (true, p.2)
      else acc
    rcases ih nxt with h1 | ⟨q, hq, h2⟩
    · rw [h1]; dsimp only [nxt]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨p, by simp, rfl⟩
      · exact Or.inl rfl
    · exact Or.inr ⟨q, by simp [hq], h2⟩

private lemma isPolyTime_findFreeCol :
    IsPolyTime (fun p : List ℕ × List ℕ => findFreeCol p.1 p.2) := by
  have hStep : IsPolyTime (fun q : (List ℕ × (Bool × ℕ)) × (ℕ × ℕ) =>
      if q.1.2.1 then q.1.2
      else if decide (q.2.1 ≠ 0) && decide (get0 q.1.1 q.2.2 = 0) then (true, q.2.2)
      else q.1.2) :=
    isPolyTime_ite
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (isPolyTime_ite
        (combineP
          (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_const (0 : ℕ)) isPolyTime_neNat)
          (combineP
            (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
              (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_get0)
            (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat)
          isPolyTime_and)
        (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp isPolyTime_snd isPolyTime_snd))
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
  have hFold : IsPolyTime (fun r : List ℕ × List (ℕ × ℕ) =>
      r.2.foldl (fun acc p =>
        if acc.1 then acc
        else if decide (p.1 ≠ 0) && decide (get0 r.1 p.2 = 0) then (true, p.2)
        else acc) (false, 0)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (false, (0 : ℕ))) hStep (Polynomial.X + Polynomial.C 4) ?_
    intro mc done rem
    rw [bitEncode_pair_len, bitEncode_bool_len]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rcases findFreeCol_fold_mem mc done (false, 0) with h0 | ⟨p, hp, hpe⟩
    · rw [h0]; change 2 * 1 + 1 + 0 ≤ _; omega
    · rw [hpe]
      have h1 : (bitEncode p.2).length ≤ (bitEncode p).length := bitEncode_snd_le p
      have h2 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hp)
      have h3 := bitEncode_pair_snd_le mc (done ++ rem)
      omega
  unfold findFreeCol
  exact combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_zipIdx) hFold

private lemma isPolyTime_augBackStep :
    IsPolyTime (fun q : (ℕ × List ℕ) × (Bool × (ℕ × List ℕ)) => augBackStep q.1.1 q.1.2 q.2) := by
  let Q := (ℕ × List ℕ) × (Bool × (ℕ × List ℕ))
  have hR : IsPolyTime (fun q : Q => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hCP : IsPolyTime (fun q : Q => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hSt : IsPolyTime (fun q : Q => q.2) := isPolyTime_snd
  have hDone : IsPolyTime (fun q : Q => q.2.1) := isPolyTime_comp hSt isPolyTime_fst
  have hCur : IsPolyTime (fun q : Q => q.2.2.1) := isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_fst
  have hMc : IsPolyTime (fun q : Q => q.2.2.2) := isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_snd
  have hV := combineP hCP hCur isPolyTime_get0
  have hR1 := combineP hR (isPolyTime_const (1 : ℕ)) isPolyTime_addNat
  have hPrev := combineP hMc hV isPolyTime_findIdxVal
  have hSet1 := combineP (isPolyTime_pair hMc hCur) hR1 isPolyTime_setAt
  have hSet2 := combineP (isPolyTime_pair (combineP (isPolyTime_pair hMc hCur) hV isPolyTime_setAt) hPrev)
    (isPolyTime_const (0 : ℕ)) isPolyTime_setAt
  unfold augBackStep
  exact isPolyTime_ite hDone hSt
    (isPolyTime_ite (combineP hV hR1 isPolyTime_eqNat)
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair (isPolyTime_const (0 : ℕ)) hSet1))
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair hPrev hSet2)))

private lemma setAt_elem_mem (xs : List ℕ) (j val : ℕ) :
    ∀ x ∈ setAt xs j val, x = val ∨ x ∈ xs := by
  intro x hx
  unfold setAt at hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  by_cases h : p.2 = j
  · rw [if_pos (decide_eq_true h)]; exact Or.inl rfl
  · rw [if_neg (by simp [h])]
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx]
    exact Or.inr (List.getElem_mem hk)

private lemma bfsFold_inv (l : ℕ) (adj : List Bool) (mc : List ℕ) (M : ℕ)
    (hmc : ∀ x ∈ mc, (bitEncode x).length ≤ M) :
    ∀ (ys : List Bool) (cp : List ℕ),
      (∀ x ∈ cp, (bitEncode x).length ≤ M) →
      let cp' := ys.foldl (fun a _ => bfsStep l adj mc a) cp
      cp'.length = cp.length ∧ ∀ x ∈ cp', (bitEncode x).length ≤ M := by
  intro ys
  induction ys with
  | nil => intro cp hcp; exact ⟨rfl, hcp⟩
  | cons _ t ih =>
    intro cp hcp
    simp only [List.foldl_cons]
    have hstep : ∀ x ∈ bfsStep l adj mc cp, (bitEncode x).length ≤ M := by
      intro x hx
      rcases bfsStep_elem_mem l adj mc cp x hx with rfl | h1 | h2
      · change (Computability.encodeNat 0).length ≤ M; exact Nat.zero_le _
      · exact hcp x h1
      · exact hmc x h2
    obtain ⟨h1, h2⟩ := ih (bfsStep l adj mc cp) hstep
    exact ⟨by rw [h1, length_bfsStep], h2⟩

private lemma augBackFold_inv (r : ℕ) (colPar : List ℕ) (M : ℕ)
    (hr : (bitEncode (r + 1)).length ≤ M)
    (hcp : ∀ x ∈ colPar, (bitEncode x).length ≤ M) :
    ∀ (ys : List Bool) (st : Bool × (ℕ × List ℕ)),
      (bitEncode st.2.1).length ≤ M →
      (bitEncode st.2.2.length).length ≤ M →
      (∀ x ∈ st.2.2, (bitEncode x).length ≤ M) →
      let st' := ys.foldl (fun a _ => augBackStep r colPar a) st
      st'.2.2.length = st.2.2.length ∧ (bitEncode st'.2.1).length ≤ M ∧
        ∀ x ∈ st'.2.2, (bitEncode x).length ≤ M := by
  intro ys
  induction ys with
  | nil => intro st h1 _ h3; exact ⟨rfl, h1, h3⟩
  | cons _ t ih =>
    intro st h1 hlenM h3
    simp only [List.foldl_cons]
    have hstep : (augBackStep r colPar st).2.2.length = st.2.2.length ∧
        (bitEncode (augBackStep r colPar st).2.1).length ≤ M ∧
        ∀ x ∈ (augBackStep r colPar st).2.2, (bitEncode x).length ≤ M := by
      unfold augBackStep
      dsimp only
      split_ifs
      · exact ⟨rfl, h1, h3⟩
      · refine ⟨length_setAt _ _ _, ?_, fun x hx => ?_⟩
        · change (Computability.encodeNat 0).length ≤ M; exact Nat.zero_le _
        · rcases setAt_elem_mem _ _ _ x hx with rfl | hmem
          · exact hr
          · exact h3 x hmem
      · have hvM : (bitEncode (get0 colPar st.2.1)).length ≤ M := by
          unfold get0
          cases hg : colPar[st.2.1]? with
          | none => change (Computability.encodeNat 0).length ≤ M; exact Nat.zero_le _
          | some v => exact hcp v (List.mem_of_getElem? hg)
        refine ⟨by rw [length_setAt, length_setAt], ?_, fun x hx => ?_⟩
        · exact le_trans (bitEncode_nat_le_of_le (findIdxVal_le_len _ _)) hlenM
        · rcases setAt_elem_mem _ _ _ x hx with rfl | hmem1
          · change (Computability.encodeNat 0).length ≤ M; exact Nat.zero_le _
          · rcases setAt_elem_mem _ _ _ x hmem1 with rfl | hmem2
            · exact hvM
            · exact h3 x hmem2
    obtain ⟨hs1, hs2, hs3⟩ := hstep
    obtain ⟨hi1, hi2, hi3⟩ := ih (augBackStep r colPar st) hs2 (hs1 ▸ hlenM) hs3
    exact ⟨hi1.trans hs1, hi2, hi3⟩

private lemma isPolyTime_matchRowStep :
    IsPolyTime (fun q : ((ℕ × (List Bool × List Bool)) × (Bool × List ℕ)) × ℕ =>
      matchRowStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2) := by
  let Q := ((ℕ × (List Bool × List Bool)) × (Bool × List ℕ)) × ℕ
  have hL : IsPolyTime (fun q : Q => q.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have hLUn : IsPolyTime (fun q : Q => q.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hAdj : IsPolyTime (fun q : Q => q.1.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
  have hSt : IsPolyTime (fun q : Q => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hSt1 : IsPolyTime (fun q : Q => q.1.2.1) := isPolyTime_comp hSt isPolyTime_fst
  have hMc : IsPolyTime (fun q : Q => q.1.2.2) := isPolyTime_comp hSt isPolyTime_snd
  have hR : IsPolyTime (fun q : Q => q.2) := isPolyTime_snd
  have hColPar0 : IsPolyTime (fun q : Q =>
      (List.range q.1.1.2.1.length).map fun j => if adjAt q.1.1.1 q.1.1.2.2 q.2 j then q.2 + 1 else 0) :=
    isPolyTime_mapCtx (isPolyTime_comp hLUn isPolyTime_listIndices)
      (isPolyTime_ite
        (combineP (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hL) (isPolyTime_comp isPolyTime_fst hAdj))
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hR) isPolyTime_snd) isPolyTime_adjAt)
        (combineP (isPolyTime_comp isPolyTime_fst hR) (isPolyTime_const (1 : ℕ)) isPolyTime_addNat)
        (isPolyTime_const (0 : ℕ)))
  have hBfsFold : IsPolyTime (fun p : ((ℕ × List Bool) × (List ℕ × List ℕ)) × List Bool =>
      p.2.foldl (fun cp _ => bfsStep p.1.1.1 p.1.1.2 p.1.2.1 cp) p.1.2.2) := by
    refine isPolyTime_foldlCtx
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
      (combineP
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
        (isPolyTime_pair
          (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst)
          (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
        isPolyTime_bfsStep)
      (Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.X) ?_
    intro a done rem
    rcases a with ⟨⟨l, adj⟩, mc, cp0⟩
    change (bitEncode (done.foldl (fun cp _ => bfsStep l adj mc cp) cp0)).length ≤ _
    set N := (bitEncode (((l, adj), (mc, cp0)), done ++ rem)).length
    have hmcN : ∀ x ∈ mc, (bitEncode x).length ≤ N := fun x hx => by
      have h1 := elem_bitEncode_le_list_bitEncode hx
      simp only [N, bitEncode_pair_len]; omega
    have hcpN : ∀ x ∈ cp0, (bitEncode x).length ≤ N := fun x hx => by
      have h1 := elem_bitEncode_le_list_bitEncode hx
      simp only [N, bitEncode_pair_len]; omega
    obtain ⟨hlen, hall⟩ := bfsFold_inv l adj mc N hmcN done cp0 hcpN
    have hcpLen : cp0.length ≤ N := by
      have h1 := list_length_le_bitEncode_length cp0
      simp only [N, bitEncode_pair_len]; omega
    have hbd := bitEncode_list_len_le (done.foldl (fun cp _ => bfsStep l adj mc cp) cp0) N hall
    rw [hlen] at hbd
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hColPar : IsPolyTime (fun q : Q =>
      q.1.1.2.1.foldl (fun cp _ => bfsStep q.1.1.1 q.1.1.2.2 q.1.2.2 cp)
        ((List.range q.1.1.2.1.length).map fun j => if adjAt q.1.1.1 q.1.1.2.2 q.2 j then q.2 + 1 else 0)) :=
    combineP (isPolyTime_pair (isPolyTime_pair hL hAdj) (isPolyTime_pair hMc hColPar0)) hLUn hBfsFold
  have hFc : IsPolyTime (fun q : Q =>
      findFreeCol q.1.2.2
        (q.1.1.2.1.foldl (fun cp _ => bfsStep q.1.1.1 q.1.1.2.2 q.1.2.2 cp)
          ((List.range q.1.1.2.1.length).map fun j => if adjAt q.1.1.1 q.1.1.2.2 q.2 j then q.2 + 1 else 0))) :=
    combineP hMc hColPar isPolyTime_findFreeCol
  have hAugFold : IsPolyTime (fun p : ((ℕ × List ℕ) × (ℕ × List ℕ)) × List Bool =>
      p.2.foldl (fun bst _ => augBackStep p.1.1.1 p.1.1.2 bst) (false, (p.1.2.1, p.1.2.2))) := by
    refine isPolyTime_foldlCtx
      (isPolyTime_pair (isPolyTime_const false) isPolyTime_snd)
      (combineP
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        isPolyTime_augBackStep)
      (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 10 * Polynomial.X + Polynomial.C 10) ?_
    intro a done rem
    rcases a with ⟨⟨r, colPar⟩, fc2, mc⟩
    set res := done.foldl (fun bst _ => augBackStep r colPar bst) (false, (fc2, mc))
    set N := (bitEncode (((r, colPar), (fc2, mc)), done ++ rem)).length
    have hM : (bitEncode (r + 1)).length ≤ N + 1 := by
      have h1 := bitEncode_nat_succ_le r
      simp only [N, bitEncode_pair_len]; omega
    have hcpM : ∀ x ∈ colPar, (bitEncode x).length ≤ N + 1 := fun x hx => by
      have h1 := elem_bitEncode_le_list_bitEncode hx
      simp only [N, bitEncode_pair_len]; omega
    have hcurM : (bitEncode fc2).length ≤ N + 1 := by
      simp only [N, bitEncode_pair_len]; omega
    have hmcLen : mc.length ≤ N := by
      have h1 := list_length_le_bitEncode_length mc
      simp only [N, bitEncode_pair_len]; omega
    have hmcLenM : (bitEncode mc.length).length ≤ N + 1 :=
      le_trans (bitEncode_nat_le_of_le_self hmcLen) (by omega)
    have hmcM : ∀ x ∈ mc, (bitEncode x).length ≤ N + 1 := fun x hx => by
      have h1 := elem_bitEncode_le_list_bitEncode hx
      simp only [N, bitEncode_pair_len]; omega
    obtain ⟨hlen, hcur, hall⟩ := augBackFold_inv r colPar (N + 1) hM hcpM done (false, (fc2, mc))
      hcurM hmcLenM hmcM
    have hlist := bitEncode_list_len_le res.2.2 (N + 1) hall
    rw [hlen] at hlist
    rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hAugRes : IsPolyTime (fun q : Q =>
      let colPar := q.1.1.2.1.foldl (fun cp _ => bfsStep q.1.1.1 q.1.1.2.2 q.1.2.2 cp)
        ((List.range q.1.1.2.1.length).map fun j => if adjAt q.1.1.1 q.1.1.2.2 q.2 j then q.2 + 1 else 0)
      let fc := findFreeCol q.1.2.2 colPar
      (q.1.1.2.1 ++ [true]).foldl (fun bst _ => augBackStep q.2 colPar bst) (false, (fc.2, q.1.2.2))) :=
    combineP
      (isPolyTime_pair (isPolyTime_pair hR hColPar) (isPolyTime_pair (isPolyTime_comp hFc isPolyTime_snd) hMc))
      (combineP hLUn (isPolyTime_const [true]) isPolyTime_append)
      hAugFold
  unfold matchRowStep
  exact isPolyTime_ite (isPolyTime_comp hSt1 isPolyTime_not) hSt
    (isPolyTime_ite (isPolyTime_comp (isPolyTime_comp hFc isPolyTime_fst) isPolyTime_not)
      (isPolyTime_pair (isPolyTime_const false) hMc)
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp (isPolyTime_comp hAugRes isPolyTime_snd) isPolyTime_snd)))

private lemma isPolyTime_findMatching :
    IsPolyTime (fun q : ℕ × (List Bool × List Bool) => findMatching q.1 q.2.1 q.2.2) := by
  have hFold : IsPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List ℕ =>
      p.2.foldl (matchRowStep p.1.1 p.1.2.1 p.1.2.2) (true, p.1.2.1.map fun _ => 0)) := by
    refine isPolyTime_foldlCtx
      (isPolyTime_pair (isPolyTime_const true)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_map (isPolyTime_const (0 : ℕ)))))
      isPolyTime_matchRowStep
      (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 10 * Polynomial.X + Polynomial.C 10) ?_
    intro a done rem
    rcases a with ⟨l, lUn, adj⟩
    set res := done.foldl (matchRowStep l lUn adj) (true, lUn.map fun _ => 0)
    set N := (bitEncode ((l, (lUn, adj)), done ++ rem)).length
    have hM : ∀ (xs : List ℕ), (∀ r ∈ xs, (bitEncode (r + 1)).length ≤ N + 1) →
        ∀ (st : Bool × List ℕ),
          st.2.length = lUn.length →
          (∀ x ∈ st.2, (bitEncode x).length ≤ N + 1) →
          let res := xs.foldl (matchRowStep l lUn adj) st
          res.2.length = lUn.length ∧ ∀ x ∈ res.2, (bitEncode x).length ≤ N + 1 := by
      intro xs
      induction xs with
      | nil => intro _ st h1 h2; exact ⟨h1, h2⟩
      | cons r t ih =>
        intro hxs st hlen hbd
        simp only [List.foldl_cons]
        have hr : (bitEncode (r + 1)).length ≤ N + 1 := hxs r (by simp)
        have hstep : (matchRowStep l lUn adj st r).2.length = lUn.length ∧
            ∀ x ∈ (matchRowStep l lUn adj st r).2, (bitEncode x).length ≤ N + 1 := by
          unfold matchRowStep
          dsimp only
          split_ifs
          · exact ⟨hlen, hbd⟩
          · exact ⟨hlen, hbd⟩
          · set colPar0 := (List.range lUn.length).map fun j => if adjAt l adj r j then r + 1 else 0
            have hcp0_bd : ∀ x ∈ colPar0, (bitEncode x).length ≤ N + 1 := by
              intro x hx
              rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
              split_ifs
              · exact hr
              · change (Computability.encodeNat 0).length ≤ N + 1; exact Nat.zero_le _
            obtain ⟨hcp_len, hcp_bd⟩ := bfsFold_inv l adj st.2 (N + 1) hbd lUn colPar0 hcp0_bd
            set colPar := lUn.foldl (fun cp _ => bfsStep l adj st.2 cp) colPar0
            set fc := findFreeCol st.2 colPar
            have hfc_bd : (bitEncode fc.2).length ≤ N + 1 := by
              unfold fc findFreeCol
              rcases findFreeCol_fold_mem st.2 colPar.zipIdx (false, 0) with h0 | ⟨p, hp, hpe⟩
              · rw [h0]; change (Computability.encodeNat 0).length ≤ N + 1; exact Nat.zero_le _
              · rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
                simp only [List.length_zipIdx] at hk
                simp only [List.getElem_zipIdx, zero_add] at hpe
                rw [hpe]
                have hk_le : k ≤ lUn.length := by rw [hcp_len] at hk; simp [colPar0] at hk; omega
                have hlN : lUn.length ≤ N := by
                  have h1 := list_length_le_bitEncode_length lUn
                  simp only [N, bitEncode_pair_len]; omega
                exact le_trans (bitEncode_nat_le_of_le_self (le_trans hk_le hlN)) (by omega)
            have hstLenM : (bitEncode st.2.length).length ≤ N + 1 := by
              rw [hlen]
              have hlN : lUn.length ≤ N := by
                have h1 := list_length_le_bitEncode_length lUn
                simp only [N, bitEncode_pair_len]; omega
              exact le_trans (bitEncode_nat_le_of_le_self hlN) (by omega)
            obtain ⟨ha1, _, ha3⟩ := augBackFold_inv r colPar (N + 1) hr hcp_bd
              (lUn ++ [true]) (false, (fc.2, st.2)) hfc_bd hstLenM hbd
            exact ⟨ha1.trans hlen, ha3⟩
        exact ih (fun y hy => hxs y (by simp [hy])) _ hstep.1 hstep.2
    have hdoneM : ∀ r ∈ done, (bitEncode (r + 1)).length ≤ N + 1 := by
      intro r hr
      have h1 := bitEncode_nat_succ_le r
      have h2 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hr)
      simp only [N, bitEncode_pair_len]; omega
    have hinitM : ∀ x ∈ lUn.map (fun _ => (0 : ℕ)), (bitEncode x).length ≤ N + 1 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      change (Computability.encodeNat 0).length ≤ N + 1; exact Nat.zero_le _
    obtain ⟨hlen, hall⟩ := hM done hdoneM (true, lUn.map fun _ => 0) (by simp) hinitM
    have hlist := bitEncode_list_len_le res.2 (N + 1) hall
    rw [hlen] at hlist
    have hlN : lUn.length ≤ N := by
      have h1 := list_length_le_bitEncode_length lUn
      simp only [N, bitEncode_pair_len]; omega
    rw [bitEncode_pair_len, bitEncode_bool_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  unfold findMatching
  exact combineP isPolyTime_id
    (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_listIndices) hFold

private lemma isPolyTime_expandBitsStep :
    IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × (List Bool × List (ℕ × ℕ)))) × (Bool × ℕ) =>
      expandBitsStep q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let Q := ((ℕ × ℕ) × (ℕ × (List Bool × List (ℕ × ℕ)))) × (Bool × ℕ)
  have hV : IsPolyTime (fun q : Q => q.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have hK : IsPolyTime (fun q : Q => q.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
  have hCur : IsPolyTime (fun q : Q => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hNUn : IsPolyTime (fun q : Q => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hOut : IsPolyTime (fun q : Q => q.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have hB : IsPolyTime (fun q : Q => q.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hIdx : IsPolyTime (fun q : Q => q.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hOut1 : IsPolyTime (fun q : Q => if q.2.1 then q.1.2.2.2 ++ [(q.1.2.1, q.1.1.1)] else q.1.2.2.2) :=
    isPolyTime_ite hB
      (combineP hOut (isPolyTime_comp (isPolyTime_pair hCur hV) isPolyTime_singleton) isPolyTime_append)
      hOut
  have hNxt : IsPolyTime (fun q : Q => q.1.2.2.1.length) := isPolyTime_comp hNUn isPolyTime_listLength
  have hA : IsPolyTime (fun q : Q => q.1.2.2.1.length + 1) :=
    combineP hNxt (isPolyTime_const (1 : ℕ)) isPolyTime_addNat
  have hE1 := isPolyTime_comp (isPolyTime_pair hCur hNxt) isPolyTime_singleton
  have hE2 := isPolyTime_comp (isPolyTime_pair hCur hA) isPolyTime_singleton
  have hE3 := isPolyTime_comp (isPolyTime_pair hA hNxt) isPolyTime_singleton
  have hNew3 : IsPolyTime (fun q : Q =>
      [(q.1.2.1, q.1.2.2.1.length), (q.1.2.1, q.1.2.2.1.length + 1),
        (q.1.2.2.1.length + 1, q.1.2.2.1.length)]) :=
    combineP hE1 (combineP hE2 hE3 isPolyTime_append) isPolyTime_append
  unfold expandBitsStep
  exact isPolyTime_ite
    (combineP (combineP hIdx (isPolyTime_const (1 : ℕ)) isPolyTime_addNat) hK isPolyTime_ltNat)
    (isPolyTime_pair hNxt
      (isPolyTime_pair
        (combineP hNUn (isPolyTime_const [true, true]) isPolyTime_append)
        (combineP hOut1 hNew3 isPolyTime_append)))
    (isPolyTime_pair hCur (isPolyTime_pair hNUn hOut1))

private lemma expandBits_size (v k : ℕ) :
    ∀ (ys : List (Bool × ℕ)) (cur : ℕ) (NUn : List Bool) (outE : List (ℕ × ℕ)),
      let res := ys.foldl (expandBitsStep v k) (cur, (NUn, outE))
      NUn.length ≤ res.2.1.length ∧
      res.2.1.length ≤ NUn.length + 2 * ys.length ∧
      res.2.2.length ≤ outE.length + 4 * ys.length ∧
      (res.1 = cur ∨ res.1 < res.2.1.length) ∧
      ∀ e ∈ res.2.2, e ∈ outE ∨
        (e.1 = cur ∨ e.1 < res.2.1.length) ∧ (e.2 = v ∨ e.2 < res.2.1.length) := by
  intro ys
  induction ys with
  | nil =>
    intro cur NUn outE
    exact ⟨le_refl _, by simp, by simp, Or.inl rfl, fun _ h => Or.inl h⟩
  | cons bp t ih =>
    intro cur NUn outE
    simp only [List.foldl_cons, List.length_cons]
    rcases hst1 : expandBitsStep v k (cur, (NUn, outE)) bp with ⟨c1, N1, E1⟩
    have h1 : NUn.length ≤ N1.length ∧
        N1.length ≤ NUn.length + 2 ∧
        E1.length ≤ outE.length + 4 ∧
        (c1 = cur ∨ c1 < N1.length) ∧
        ∀ e ∈ E1, e ∈ outE ∨
          (e.1 = cur ∨ e.1 < N1.length) ∧ (e.2 = v ∨ e.2 < N1.length) := by
      have hst1' : (c1, (N1, E1)) = expandBitsStep v k (cur, (NUn, outE)) bp := hst1.symm
      unfold expandBitsStep at hst1'
      dsimp only at hst1'
      split_ifs at hst1'
      · injection hst1' with hc hrest; injection hrest with hN hE
        subst hc; subst hN; subst hE
        refine ⟨by simp, by simp, by simp, Or.inr (by simp), fun e he => ?_⟩
        rcases List.mem_append.mp he with hA | hB
        · rcases List.mem_append.mp hA with ha | hb
          · exact Or.inl ha
          · simp only [List.mem_singleton] at hb; rw [hb]; exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          rcases hB with h | h | h
          · rw [h]; exact Or.inr ⟨Or.inl rfl, Or.inr (by simp)⟩
          · rw [h]; exact Or.inr ⟨Or.inl rfl, Or.inr (by simp)⟩
          · rw [h]; exact Or.inr ⟨Or.inr (by simp), Or.inr (by simp)⟩
      · injection hst1' with hc hrest; injection hrest with hN hE
        subst hc; subst hN; subst hE
        refine ⟨by simp, by simp, by simp, Or.inr (by simp), fun e he => ?_⟩
        rcases List.mem_append.mp he with hA | hB
        · exact Or.inl hA
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          rcases hB with h | h | h
          · rw [h]; exact Or.inr ⟨Or.inl rfl, Or.inr (by simp)⟩
          · rw [h]; exact Or.inr ⟨Or.inl rfl, Or.inr (by simp)⟩
          · rw [h]; exact Or.inr ⟨Or.inr (by simp), Or.inr (by simp)⟩
      · injection hst1' with hc hrest; injection hrest with hN hE
        subst hc; subst hN; subst hE
        refine ⟨le_refl _, by omega, by simp, Or.inl rfl, fun e he => ?_⟩
        rcases List.mem_append.mp he with ha | hb
        · exact Or.inl ha
        · simp only [List.mem_singleton] at hb; rw [hb]; exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
      · injection hst1' with hc hrest; injection hrest with hN hE
        subst hc; subst hN; subst hE
        exact ⟨le_refl _, by omega, by omega, Or.inl rfl, fun _ h => Or.inl h⟩
    obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := h1
    obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := ih c1 N1 E1
    refine ⟨le_trans h1a h2a, by omega, by omega, ?_, fun e he => ?_⟩
    · rcases h2d with heq | hlt
      · rcases h1d with hc | hl
        · exact Or.inl (heq.trans hc)
        · exact Or.inr (by omega)
      · exact Or.inr hlt
    · rcases h2e e he with hm1 | ⟨hm2, hm3⟩
      · rcases h1e e hm1 with ho | ⟨ha, hb⟩
        · exact Or.inl ho
        · exact Or.inr ⟨ha.imp id (fun h => by omega), hb.imp id (fun h => by omega)⟩
      · refine Or.inr ⟨?_, hm3⟩
        rcases hm2 with heq | hlt
        · rcases h1d with hc | hl
          · exact Or.inl (heq.trans hc)
          · exact Or.inr (by omega)
        · exact Or.inr hlt

private lemma isPolyTime_expandOneEdge :
    IsPolyTime (fun q : (List Bool × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => expandOneEdge q.1 q.2) := by
  let A := (ℕ × ℕ) × (ℕ × (List Bool × List (ℕ × ℕ)))
  have hFold : IsPolyTime (fun p : A × List (Bool × ℕ) =>
      p.2.foldl (expandBitsStep p.1.1.1 p.1.1.2) p.1.2) := by
    refine isPolyTime_foldlCtx isPolyTime_snd
      (combineP
        (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
          (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
        isPolyTime_snd isPolyTime_expandBitsStep)
      (Polynomial.C 120 * Polynomial.X * Polynomial.X + Polynomial.C 100 * Polynomial.X + Polynomial.C 50) ?_
    intro a done rem
    rcases a with ⟨⟨v, k⟩, cur0, NUn0, outE0⟩
    set N := (bitEncode (((v, k), (cur0, (NUn0, outE0))), done ++ rem)).length
    obtain ⟨_, hlenN, hlenE, hcur, hall⟩ := expandBits_size v k done cur0 NUn0 outE0
    set res := done.foldl (expandBitsStep v k) (cur0, (NUn0, outE0))
    have hdoneN : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair_len]; omega
    have hN0 : NUn0.length ≤ N := by
      have h1 := list_length_le_bitEncode_length NUn0
      simp only [N, bitEncode_pair_len]; omega
    have hE0 : outE0.length ≤ N := by
      have h1 := list_length_le_bitEncode_length outE0
      simp only [N, bitEncode_pair_len]; omega
    have hV_len : (bitEncode v).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
    have hCur0_len : (bitEncode cur0).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
    have hOut0_len : ∀ e ∈ outE0, (bitEncode e.1).length ≤ N ∧ (bitEncode e.2).length ≤ N := by
      intro e he
      have h1 := elem_bitEncode_le_list_bitEncode he
      rw [bitEncode_pair_len] at h1
      simp only [N, bitEncode_pair_len]; omega
    have hResN_le : res.2.1.length ≤ 3 * N := by omega
    have hResE_le : res.2.2.length ≤ 5 * N := by omega
    have hCur_bd : (bitEncode res.1).length ≤ 3 * N := by
      rcases hcur with heq | hlt
      · rw [heq]; omega
      · exact bitEncode_nat_le_of_le_self (by omega)
    have hEdge_bd : ∀ e ∈ res.2.2, (bitEncode e).length ≤ 9 * N + 1 := by
      intro e he
      rw [bitEncode_pair_len]
      rcases hall e he with ho | ⟨h1, h2⟩
      · obtain ⟨ha, hb⟩ := hOut0_len e ho; omega
      · have h1' : (bitEncode e.1).length ≤ 3 * N := by
          rcases h1 with heq | hlt
          · rw [heq]; omega
          · exact bitEncode_nat_le_of_le_self (by omega)
        have h2' : (bitEncode e.2).length ≤ 3 * N := by
          rcases h2 with heq | hlt
          · rw [heq]; omega
          · exact bitEncode_nat_le_of_le_self (by omega)
        omega
    have hListE := bitEncode_list_len_le res.2.2 (9 * N + 1) hEdge_bd
    change (bitEncode res).length ≤ _
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  let Q := (List Bool × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))
  have hNUn : IsPolyTime (fun q : Q => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hOut : IsPolyTime (fun q : Q => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hU : IsPolyTime (fun q : Q => q.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hV : IsPolyTime (fun q : Q => q.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  have hW : IsPolyTime (fun q : Q => q.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
  have hBs : IsPolyTime (fun q : Q => Nat.bits q.2.2.2) := isPolyTime_comp hW isPolyTime_natBits
  have hK : IsPolyTime (fun q : Q => (Nat.bits q.2.2.2).length) := isPolyTime_comp hBs isPolyTime_listLength
  have hZip : IsPolyTime (fun q : Q => (Nat.bits q.2.2.2).zipIdx) := isPolyTime_comp hBs isPolyTime_zipIdx
  have hX : IsPolyTime (fun q : Q => q.1.1.length) := isPolyTime_comp hNUn isPolyTime_listLength
  have hNUn1 := combineP hNUn (isPolyTime_const [true]) isPolyTime_append
  have hOut1 := combineP hOut (isPolyTime_comp (isPolyTime_pair hU hX) isPolyTime_singleton) isPolyTime_append
  have hBranchT := isPolyTime_comp
    (combineP (isPolyTime_pair (isPolyTime_pair hV hK) (isPolyTime_pair hX (isPolyTime_pair hNUn1 hOut1))) hZip hFold)
    isPolyTime_snd
  have hBranchF := isPolyTime_comp
    (combineP (isPolyTime_pair (isPolyTime_pair hV hK) (isPolyTime_pair hU isPolyTime_fst)) hZip hFold)
    isPolyTime_snd
  unfold expandOneEdge
  exact isPolyTime_ite (combineP hU hV isPolyTime_eqNat) hBranchT hBranchF

private lemma expandOneEdge_size (st : List Bool × List (ℕ × ℕ)) (e : ℕ × (ℕ × ℕ)) :
    let res := expandOneEdge st e
    st.1.length ≤ res.1.length ∧
    res.1.length ≤ st.1.length + (2 * (bitEncode e).length + 1) ∧
    res.2.length ≤ st.2.length + 2 * (2 * (bitEncode e).length + 1) ∧
    ∀ p ∈ res.2, p ∈ st.2 ∨
      (p.1 = e.1 ∨ p.1 < res.1.length) ∧ (p.2 = e.2.1 ∨ p.2 < res.1.length) := by
  rcases st with ⟨NUn, outE⟩
  rcases e with ⟨u, v, w⟩
  have hbits_le : (Nat.bits w).length ≤ (bitEncode (u, (v, w))).length := by
    have h1 : (Nat.bits w).length = (bitEncode w).length := by
      rw [bitEncode_nat_eq, encodeNat_eq_bits]
    rw [h1, bitEncode_pair_len, bitEncode_pair_len]
    omega
  dsimp only [expandOneEdge]
  by_cases huv : u = v
  · rw [if_pos (decide_eq_true huv)]
    obtain ⟨h1, h2, h3, _, h5⟩ := expandBits_size v (Nat.bits w).length
      (Nat.bits w).zipIdx NUn.length (NUn ++ [true]) (outE ++ [(u, NUn.length)])
    simp only [List.length_append, List.length_singleton, List.length_zipIdx] at h1 h2 h3 h5
    refine ⟨by omega, by omega, by omega, fun p hp => ?_⟩
    rcases h5 p hp with hmem | ⟨ha, hb⟩
    · rcases List.mem_append.mp hmem with hm1 | hm2
      · exact Or.inl hm1
      · simp only [List.mem_singleton] at hm2; rw [hm2]; exact Or.inr ⟨Or.inl rfl, Or.inr (by omega)⟩
    · refine Or.inr ⟨?_, hb⟩
      rcases ha with heq | hlt
      · exact Or.inr (by omega)
      · exact Or.inr hlt
  · rw [if_neg (by simp [huv])]
    obtain ⟨h1, h2, h3, _, h5⟩ := expandBits_size v (Nat.bits w).length
      (Nat.bits w).zipIdx u NUn outE
    simp only [List.length_zipIdx] at h2 h3
    exact ⟨h1, by omega, by omega, h5⟩

private lemma isPolyTime_expandAllEdges :
    IsPolyTime (fun p : List Bool × List (ℕ × (ℕ × ℕ)) => expandAllEdges p.1 p.2) := by
  have hFold : IsPolyTime (fun p : List Bool × List (ℕ × (ℕ × ℕ)) =>
      p.2.foldl expandOneEdge (p.1, [])) := by
    refine isPolyTime_foldlCtx
      (isPolyTime_pair isPolyTime_id (isPolyTime_const ([] : List (ℕ × ℕ))))
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_expandOneEdge)
      (Polynomial.C 40 * Polynomial.X * Polynomial.X + Polynomial.C 40 * Polynomial.X + Polynomial.C 20) ?_
    intro lUn done rem
    change (bitEncode (done.foldl expandOneEdge (lUn, []))).length ≤ _
    set N := (bitEncode (lUn, done ++ rem)).length
    have hinv : ∀ (es : List (ℕ × (ℕ × ℕ))) (st : List Bool × List (ℕ × ℕ)),
        let res := es.foldl expandOneEdge st
        st.1.length ≤ res.1.length ∧
        res.1.length ≤ st.1.length + (bitEncode es).length ∧
        res.2.length ≤ st.2.length + 2 * (bitEncode es).length ∧
        ∀ p ∈ res.2, p ∈ st.2 ∨
          (p.1 < res.1.length ∨ ∃ e ∈ es, p.1 = e.1) ∧
          (p.2 < res.1.length ∨ ∃ e ∈ es, p.2 = e.2.1) := by
      intro es
      induction es with
      | nil => intro st; exact ⟨le_refl _, by simp, by simp, fun _ h => Or.inl h⟩
      | cons e t ih =>
        intro st
        simp only [List.foldl_cons]
        obtain ⟨h1a, h1b, h1c, h1d⟩ := expandOneEdge_size st e
        obtain ⟨h2a, h2b, h2c, h2d⟩ := ih (expandOneEdge st e)
        have hbc : (bitEncode (e :: t)).length = 2 * (bitEncode e).length + 1 + (bitEncode t).length := by
          rw [bitEncode_cons, List.length_append, length_delimit]
        refine ⟨le_trans h1a h2a, by omega, by omega, fun p hp => ?_⟩
        rcases h2d p hp with hm | ⟨ha, hb⟩
        · rcases h1d p hm with hs | ⟨h1, h2⟩
          · exact Or.inl hs
          · refine Or.inr ⟨?_, ?_⟩
            · rcases h1 with heq | hlt
              · exact Or.inr ⟨e, by simp, heq⟩
              · exact Or.inl (by omega)
            · rcases h2 with heq | hlt
              · exact Or.inr ⟨e, by simp, heq⟩
              · exact Or.inl (by omega)
        · exact Or.inr ⟨ha.imp id (fun ⟨x, hx, heq⟩ => ⟨x, by simp [hx], heq⟩),
            hb.imp id (fun ⟨x, hx, heq⟩ => ⟨x, by simp [hx], heq⟩)⟩
    obtain ⟨_, hlenN, hlenE, hall⟩ := hinv done (lUn, [])
    dsimp only at hlenN hlenE hall
    set res := done.foldl expandOneEdge (lUn, [])
    have hlN : lUn.length ≤ N := by
      have h1 := list_length_le_bitEncode_length lUn
      simp only [N, bitEncode_pair_len]; omega
    have hdoneN : (bitEncode done).length ≤ N := by
      simp only [N, bitEncode_pair_len, bitEncode_append, List.length_append]; omega
    have hResN_le : res.1.length ≤ 2 * N := by omega
    have hResE_le : res.2.length ≤ 2 * N := by simp at hlenE; omega
    have hEdge_bd : ∀ p ∈ res.2, (bitEncode p).length ≤ 6 * N + 1 := by
      intro p hp
      rw [bitEncode_pair_len]
      rcases hall p hp with hnil | ⟨h1, h2⟩
      · simp at hnil
      · have h1' : (bitEncode p.1).length ≤ 2 * N := by
          rcases h1 with hlt | ⟨e, he, heq⟩
          · exact bitEncode_nat_le_of_le_self (by omega)
          · rw [heq]
            have hbe := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem he)
            have hf := bitEncode_fst_le e
            have hs := bitEncode_pair_snd_le lUn (done ++ rem)
            omega
        have h2' : (bitEncode p.2).length ≤ 2 * N := by
          rcases h2 with hlt | ⟨e, he, heq⟩
          · exact bitEncode_nat_le_of_le_self (by omega)
          · rw [heq]
            have hbe := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem he)
            have hf := bitEncode_fst_le e.2
            have hs1 := bitEncode_snd_le e
            have hs2 := bitEncode_pair_snd_le lUn (done ++ rem)
            omega
        omega
    have hListE := bitEncode_list_len_le res.2 (6 * N + 1) hEdge_bd
    change (bitEncode res).length ≤ _
    rw [bitEncode_pair_len, bitEncode_listBool_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  unfold expandAllEdges
  exact hFold

private lemma isPolyTime_splitOutChainStep :
    IsPolyTime (fun q : (ℕ × (ℕ × (List Bool × List (ℕ × ℕ)))) × (ℕ × ℕ) =>
      splitOutChainStep q.1.1 q.1.2 q.2) := by
  let Q := (ℕ × (ℕ × (List Bool × List (ℕ × ℕ)))) × (ℕ × ℕ)
  have hL : IsPolyTime (fun q : Q => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hCur : IsPolyTime (fun q : Q => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hNUn : IsPolyTime (fun q : Q => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hAcc : IsPolyTime (fun q : Q => q.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have hT : IsPolyTime (fun q : Q => q.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hIdx : IsPolyTime (fun q : Q => q.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hNxt : IsPolyTime (fun q : Q => q.1.2.2.1.length) := isPolyTime_comp hNUn isPolyTime_listLength
  have hPair1 := isPolyTime_comp (isPolyTime_pair hCur hT) isPolyTime_singleton
  have hPair2 := isPolyTime_comp (isPolyTime_pair hCur hNxt) isPolyTime_singleton
  unfold splitOutChainStep
  exact isPolyTime_ite
    (combineP (combineP hIdx (isPolyTime_const (2 : ℕ)) isPolyTime_addNat) hL isPolyTime_ltNat)
    (isPolyTime_pair hNxt
      (isPolyTime_pair
        (combineP hNUn (isPolyTime_const [true]) isPolyTime_append)
        (combineP hAcc (combineP hPair1 hPair2 isPolyTime_append) isPolyTime_append)))
    (isPolyTime_pair hCur (isPolyTime_pair hNUn (combineP hAcc hPair1 isPolyTime_append)))

private lemma splitOutChain_size (L : ℕ) :
    ∀ (ys : List (ℕ × ℕ)) (cur : ℕ) (NUn : List Bool) (accE : List (ℕ × ℕ)),
      let res := ys.foldl (splitOutChainStep L) (cur, (NUn, accE))
      NUn.length ≤ res.2.1.length ∧
      res.2.1.length ≤ NUn.length + ys.length ∧
      res.2.2.length ≤ accE.length + 2 * ys.length ∧
      (res.1 = cur ∨ (NUn.length ≤ res.1 ∧ res.1 < res.2.1.length)) ∧
      ∀ e ∈ res.2.2, e ∈ accE ∨
        (e.1 = cur ∨ (NUn.length ≤ e.1 ∧ e.1 < res.2.1.length)) ∧
        ((∃ p ∈ ys, e.2 = p.1) ∨ (NUn.length ≤ e.2 ∧ e.2 < res.2.1.length)) := by
  intro ys
  induction ys with
  | nil =>
    intro cur NUn accE
    exact ⟨le_refl _, by simp, by simp, Or.inl rfl, fun _ h => Or.inl h⟩
  | cons tp t ih =>
    intro cur NUn accE
    simp only [List.foldl_cons, List.length_cons]
    rcases hst1 : splitOutChainStep L (cur, (NUn, accE)) tp with ⟨c1, N1, E1⟩
    have h1 : NUn.length ≤ N1.length ∧
        N1.length ≤ NUn.length + 1 ∧
        E1.length ≤ accE.length + 2 ∧
        (c1 = cur ∨ (NUn.length ≤ c1 ∧ c1 < N1.length)) ∧
        ∀ e ∈ E1, e ∈ accE ∨
          (e.1 = cur ∨ (NUn.length ≤ e.1 ∧ e.1 < N1.length)) ∧
          (e.2 = tp.1 ∨ (NUn.length ≤ e.2 ∧ e.2 < N1.length)) := by
      have hst1' : (c1, (N1, E1)) = splitOutChainStep L (cur, (NUn, accE)) tp := hst1.symm
      unfold splitOutChainStep at hst1'
      dsimp only at hst1'
      split_ifs at hst1'
      · injection hst1' with hc hrest; injection hrest with hN hE
        subst hc; subst hN; subst hE
        refine ⟨by simp, by simp, by simp, Or.inr ⟨le_refl _, by simp⟩, fun e he => ?_⟩
        rcases List.mem_append.mp he with ha | hb
        · exact Or.inl ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with h | h
          · rw [h]; exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
          · rw [h]; exact Or.inr ⟨Or.inl rfl, Or.inr ⟨le_refl _, by simp⟩⟩
      · injection hst1' with hc hrest; injection hrest with hN hE
        subst hc; subst hN; subst hE
        refine ⟨le_refl _, by omega, by simp, Or.inl rfl, fun e he => ?_⟩
        rcases List.mem_append.mp he with ha | hb
        · exact Or.inl ha
        · simp only [List.mem_singleton] at hb; rw [hb]; exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
    obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := h1
    obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := ih c1 N1 E1
    refine ⟨le_trans h1a h2a, by omega, by omega, ?_, fun e he => ?_⟩
    · rcases h2d with heq | ⟨hl1, hl2⟩
      · rcases h1d with hc | ⟨hlo, hhi⟩
        · exact Or.inl (heq.trans hc)
        · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, hl2⟩
    · rcases h2e e he with hm1 | ⟨ha, hb⟩
      · rcases h1e e hm1 with ho | ⟨ha1, hb1⟩
        · exact Or.inl ho
        · exact Or.inr ⟨ha1.imp id (fun ⟨x, y⟩ => ⟨x, by omega⟩),
            hb1.imp (fun h => ⟨tp, by simp, h⟩) (fun ⟨x, y⟩ => ⟨x, by omega⟩)⟩
      · refine Or.inr ⟨?_, hb.imp (fun ⟨q, hq, heq⟩ => ⟨q, by simp [hq], heq⟩) (fun ⟨x, y⟩ => ⟨by omega, y⟩)⟩
        rcases ha with heq | ⟨x, y⟩
        · rcases h1d with hc | ⟨hlo, hhi⟩
          · exact Or.inl (heq.trans hc)
          · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, y⟩

private lemma isPolyTime_splitOutVertex :
    IsPolyTime (fun q : (List Bool × List (ℕ × ℕ)) × ℕ => splitOutVertex q.1 q.2) := by
  let A := ℕ × (ℕ × (List Bool × List (ℕ × ℕ)))
  have hFold : IsPolyTime (fun p : A × List (ℕ × ℕ) =>
      p.2.foldl (splitOutChainStep p.1.1) p.1.2) := by
    refine isPolyTime_foldlCtx isPolyTime_snd
      (combineP
        (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
          (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
        isPolyTime_snd isPolyTime_splitOutChainStep)
      (Polynomial.C 40 * Polynomial.X * Polynomial.X + Polynomial.C 40 * Polynomial.X + Polynomial.C 20) ?_
    intro a done rem
    rcases a with ⟨L, cur0, NUn0, rest0⟩
    set N := (bitEncode ((L, (cur0, (NUn0, rest0))), done ++ rem)).length
    obtain ⟨_, hlenN, hlenE, hcur, hall⟩ := splitOutChain_size L done cur0 NUn0 rest0
    set res := done.foldl (splitOutChainStep L) (cur0, (NUn0, rest0))
    have hdoneN : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; simp only [N, bitEncode_pair_len]; omega
    have hN0 : NUn0.length ≤ N := by
      have h1 := list_length_le_bitEncode_length NUn0; simp only [N, bitEncode_pair_len]; omega
    have hE0 : rest0.length ≤ N := by
      have h1 := list_length_le_bitEncode_length rest0; simp only [N, bitEncode_pair_len]; omega
    have hCur0 : (bitEncode cur0).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
    have hResN_le : res.2.1.length ≤ 2 * N := by omega
    have hCur_bd : (bitEncode res.1).length ≤ 2 * N := by
      rcases hcur with heq | ⟨_, hlt⟩
      · rw [heq]; omega
      · exact bitEncode_nat_le_of_le_self (by omega)
    have hEdge_bd : ∀ e ∈ res.2.2, (bitEncode e).length ≤ 6 * N + 1 := by
      intro e he
      rw [bitEncode_pair_len]
      rcases hall e he with ho | ⟨h1, h2⟩
      · have hbe := elem_bitEncode_le_list_bitEncode ho
        rw [bitEncode_pair_len] at hbe; simp only [N, bitEncode_pair_len]; omega
      · have h1' : (bitEncode e.1).length ≤ 2 * N := by
          rcases h1 with heq | ⟨_, hlt⟩
          · rw [heq]; omega
          · exact bitEncode_nat_le_of_le_self (by omega)
        have h2' : (bitEncode e.2).length ≤ 2 * N := by
          rcases h2 with ⟨p, hp, heq⟩ | ⟨_, hlt⟩
          · rw [heq]
            have hbe := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hp)
            rw [bitEncode_pair_len] at hbe; simp only [N, bitEncode_pair_len]; omega
          · exact bitEncode_nat_le_of_le_self (by omega)
        omega
    have hListE := bitEncode_list_len_le res.2.2 (6 * N + 1) hEdge_bd
    change (bitEncode res).length ≤ _
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  let Q := (List Bool × List (ℕ × ℕ)) × ℕ
  have hNUn : IsPolyTime (fun q : Q => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hEdges : IsPolyTime (fun q : Q => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hU : IsPolyTime (fun q : Q => q.2) := isPolyTime_snd
  have hOutTargs : IsPolyTime (fun q : Q =>
      q.1.2.flatMap fun e => if decide (e.1 = q.2) then [e.2] else []) :=
    isPolyTime_flatMapCtx hEdges
      (isPolyTime_ite
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
          (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_eqNat)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_singleton)
        (isPolyTime_const ([] : List ℕ)))
  have hRestE : IsPolyTime (fun q : Q =>
      q.1.2.flatMap fun e => if decide (e.1 = q.2) then [] else [e]) :=
    isPolyTime_flatMapCtx hEdges
      (isPolyTime_ite
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
          (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_eqNat)
        (isPolyTime_const ([] : List (ℕ × ℕ)))
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton))
  unfold splitOutVertex
  exact isPolyTime_comp
    (combineP
      (isPolyTime_pair (isPolyTime_comp hOutTargs isPolyTime_listLength)
        (isPolyTime_pair hU (isPolyTime_pair hNUn hRestE)))
      (isPolyTime_comp hOutTargs isPolyTime_zipIdx)
      hFold)
    isPolyTime_snd

private lemma range_prefix_eq (m : ℕ) (done rem : List ℕ) (h : done ++ rem = List.range m) :
    done = List.range done.length ∧ done.length ≤ m := by
  have hlen : done.length ≤ m := by
    have h1 := congrArg List.length h
    simp only [List.length_append, List.length_range] at h1; omega
  refine ⟨?_, hlen⟩
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  have h2 := congrArg (fun l => l[k]?) h
  rw [List.getElem?_append_left hk1, List.getElem?_eq_getElem hk1, List.getElem?_range (by omega)] at h2
  simp only [Option.some.injEq] at h2
  simp [h2]

private lemma filter_lt_succ_len (edges : List (ℕ × ℕ)) (k : ℕ) :
    (edges.filter fun e => decide (e.1 < k + 1)).length =
      (edges.filter fun e => decide (e.1 < k)).length +
      (edges.filter fun e => decide (e.1 = k)).length := by
  induction edges with
  | nil => simp
  | cons e t ih =>
    simp only [List.filter_cons]
    by_cases h1 : e.1 < k
    · have h2 : e.1 < k + 1 := by omega
      have h3 : e.1 ≠ k := by omega
      rw [if_pos (decide_eq_true h2), if_pos (decide_eq_true h1), if_neg (by simp [h3])]
      simp only [List.length_cons]; omega
    · by_cases h2 : e.1 = k
      · have h3 : e.1 < k + 1 := by omega
        rw [if_pos (decide_eq_true h3), if_neg (by simp [h1]), if_pos (decide_eq_true h2)]
        simp only [List.length_cons]; omega
      · have h3 : ¬ e.1 < k + 1 := by omega
        rw [if_neg (by simp [h3]), if_neg (by simp [h1]), if_neg (by simp [h2])]
        exact ih

private lemma filter_partition_len {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    simp only [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]; omega
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]; omega

private lemma splitOutAll_prefix_inv (NUn : List Bool) (edges : List (ℕ × ℕ)) :
    let M := max (NUn.length + edges.length) (bitEncode edges).length
    ∀ k ≤ NUn.length,
      let st := (List.range k).foldl splitOutVertex (NUn, edges)
      NUn.length ≤ st.1.length ∧
      (∀ v, k ≤ v → v < NUn.length →
        (st.2.filter fun e => decide (e.1 = v)).length =
          (edges.filter fun e => decide (e.1 = v)).length) ∧
      st.1.length ≤ NUn.length + (edges.filter fun e => decide (e.1 < k)).length ∧
      st.2.length ≤ edges.length + (edges.filter fun e => decide (e.1 < k)).length ∧
      ∀ e ∈ st.2, (bitEncode e.1).length ≤ M ∧ (bitEncode e.2).length ≤ M := by
  intro M k hk
  induction k with
  | zero =>
    refine ⟨le_refl _, fun _ _ _ => rfl, by simp, by simp, fun e he => ?_⟩
    change e ∈ edges at he
    have h1 := elem_bitEncode_le_list_bitEncode he
    rw [bitEncode_pair_len] at h1
    exact ⟨by omega, by omega⟩
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hNlen, hremEq, hlen1, hlen2, hbd⟩ := ih (by omega)
    set st := (List.range k).foldl splitOutVertex (NUn, edges)
    set outT := st.2.flatMap fun e => if decide (e.1 = k) then [e.2] else []
    set restE := st.2.flatMap fun e => if decide (e.1 = k) then [] else [e]
    have hout_eq : outT = (st.2.filter fun e => decide (e.1 = k)).map Prod.snd :=
      flatMap_filter_snd st.2 k
    have hrest_eq : restE = st.2.filter fun e => !decide (e.1 = k) :=
      flatMap_filter_not st.2 k
    have hout_len : outT.length = (edges.filter fun e => decide (e.1 = k)).length := by
      rw [hout_eq, List.length_map, hremEq k (le_refl k) (by omega)]
    have hpart_len : outT.length + restE.length = st.2.length := by
      rw [hout_eq, hrest_eq, List.length_map]
      exact filter_partition_len st.2 (fun e => decide (e.1 = k))
    obtain ⟨hs1, hs2, hs3, _, hs5⟩ := splitOutChain_size outT.length outT.zipIdx k st.1 restE
    simp only [List.length_zipIdx] at hs2 hs3
    have hlt_succ := filter_lt_succ_len edges k
    have hfilt_le : (edges.filter fun e => decide (e.1 < k + 1)).length ≤ edges.length :=
      List.length_filter_le _ _
    dsimp only [splitOutVertex]
    set res := (outT.zipIdx.foldl (splitOutChainStep outT.length) (k, (st.1, restE))).2
    refine ⟨le_trans hNlen hs1, ?_, by omega, by omega, fun e he => ?_⟩
    · intro v hv1 hv2
      have hvk : v ≠ k := by omega
      have hres_filt : res.2.filter (fun e => decide (e.1 = v)) =
          restE.filter (fun e => decide (e.1 = v)) := by
        have hgen : ∀ (ys : List (ℕ × ℕ)) (cur : ℕ) (Nu : List Bool) (ac : List (ℕ × ℕ)),
            (cur = k ∨ NUn.length ≤ cur) → NUn.length ≤ Nu.length →
            ((ys.foldl (splitOutChainStep outT.length) (cur, (Nu, ac))).2.2.filter fun e => decide (e.1 = v)) =
              ac.filter fun e => decide (e.1 = v) := by
          intro ys
          induction ys with
          | nil => intro _ _ _ _ _; rfl
          | cons tp t iht =>
            intro cur Nu ac hcur hNu
            simp only [List.foldl_cons, splitOutChainStep]
            have hcur_ne : cur ≠ v := by rcases hcur with rfl | hlo <;> omega
            split_ifs
            · rw [iht _ _ _ (Or.inr hNu) (by simp; omega)]
              rw [List.filter_append]
              simp [hcur_ne]
            · rw [iht _ _ _ hcur hNu, List.filter_append]
              simp [hcur_ne]
        exact hgen outT.zipIdx k st.1 restE (Or.inl rfl) hNlen
      rw [hres_filt, hrest_eq, List.filter_filter]
      have hfn : (fun e : ℕ × ℕ => decide (e.1 = v) && !decide (e.1 = k)) = (fun e => decide (e.1 = v)) := by
        funext e; by_cases h : e.1 = v <;> simp [h, hvk]
      rw [hfn, hremEq v (by omega) hv2]
    · rcases hs5 e he with hrm | ⟨h1, h2⟩
      · rw [hrest_eq] at hrm
        exact hbd e (List.mem_filter.mp hrm).1
      · have h1' : (bitEncode e.1).length ≤ M := by
          rcases h1 with rfl | ⟨_, hlt⟩
          · exact bitEncode_nat_le_of_le_self (by omega)
          · exact bitEncode_nat_le_of_le_self (by omega)
        have h2' : (bitEncode e.2).length ≤ M := by
          rcases h2 with ⟨p, hp, heq⟩ | ⟨_, hlt⟩
          · rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
            simp only [List.length_zipIdx] at hj
            simp only [List.getElem_zipIdx] at heq
            have hm_out : e.2 ∈ outT := heq ▸ List.getElem_mem hj
            rw [hout_eq] at hm_out
            rcases List.mem_map.mp hm_out with ⟨e0, he0, he0s⟩
            rw [← he0s]
            exact (hbd e0 (List.mem_filter.mp he0).1).2
          · exact bitEncode_nat_le_of_le_self (by omega)
        exact ⟨h1', h2'⟩

private lemma isPolyTime_splitOutAll :
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ) => splitOutAll p.1 p.2) := by
  let A := List Bool × List (ℕ × ℕ)
  let S := ℕ × A
  have hStep : IsPolyTime (fun q : (A × S) × Bool =>
      if decide (q.1.2.1 < q.1.1.1.length) then
        (q.1.2.1 + 1, splitOutVertex q.1.2.2 q.1.2.1)
      else q.1.2) :=
    isPolyTime_ite
      (combineP
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_listLength)
        isPolyTime_ltNat)
      (isPolyTime_pair
        (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          (isPolyTime_const (1 : ℕ)) isPolyTime_addNat)
        (combineP
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_splitOutVertex))
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have hrun : ∀ (a : A) (xs : List Bool) (k : ℕ), k ≤ a.1.length →
      xs.foldl (fun (st : S) (_ : Bool) =>
        if decide (st.1 < a.1.length) then (st.1 + 1, splitOutVertex st.2 st.1) else st)
        (k, (List.range k).foldl splitOutVertex a) =
      (min (k + xs.length) a.1.length,
        (List.range (min (k + xs.length) a.1.length)).foldl splitOutVertex a) := by
    intro a xs
    induction xs with
    | nil =>
      intro k hk
      simp only [List.foldl_nil, List.length_nil, add_zero, Nat.min_eq_left hk]
    | cons _ t ih =>
      intro k hk
      simp only [List.foldl_cons, List.length_cons]
      by_cases hlt : k < a.1.length
      · rw [if_pos (decide_eq_true hlt)]
        have hstep_eq : splitOutVertex ((List.range k).foldl splitOutVertex a) k =
            (List.range (k + 1)).foldl splitOutVertex a := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hstep_eq, ih (k + 1) (by omega), show k + 1 + t.length = k + (t.length + 1) by omega]
      · rw [if_neg (by simp [hlt])]
        have hkeq : k = a.1.length := by omega
        rw [ih k hk]
        have h1 : min (k + t.length) a.1.length = a.1.length := by omega
        have h2 : min (k + (t.length + 1)) a.1.length = a.1.length := by omega
        rw [h1, h2]
  have hFold : IsPolyTime (fun p : A × List Bool =>
      p.2.foldl (fun (st : S) (_ : Bool) =>
        if decide (st.1 < p.1.1.length) then (st.1 + 1, splitOutVertex st.2 st.1) else st)
        (0, p.1)) := by
    refine isPolyTime_foldlCtx (isPolyTime_pair (isPolyTime_const (0 : ℕ)) isPolyTime_id) hStep
      (Polynomial.C 60 * Polynomial.X * Polynomial.X + Polynomial.C 40 * Polynomial.X + Polynomial.C 20) ?_
    intro a done rem
    rcases a with ⟨NUn0, edges0⟩
    change (bitEncode (done.foldl _ (0, (NUn0, edges0)))).length ≤ _
    have h0 : (0, (NUn0, edges0)) = (0, (List.range 0).foldl splitOutVertex (NUn0, edges0)) := rfl
    rw [h0, hrun (NUn0, edges0) done 0 (Nat.zero_le _), zero_add]
    set k := min done.length NUn0.length
    have hk : k ≤ NUn0.length := Nat.min_le_right _ _
    obtain ⟨_, _, hlen1, hlen2, hbd⟩ := splitOutAll_prefix_inv NUn0 edges0 k hk
    set st := (List.range k).foldl splitOutVertex (NUn0, edges0)
    set N := (bitEncode ((NUn0, edges0), done ++ rem)).length
    have hN0 : NUn0.length ≤ N := by
      have h1 := list_length_le_bitEncode_length NUn0; simp only [N, bitEncode_pair_len]; omega
    have hE0 : edges0.length ≤ N := by
      have h1 := list_length_le_bitEncode_length edges0; simp only [N, bitEncode_pair_len]; omega
    have hEb : (bitEncode edges0).length ≤ N := by simp only [N, bitEncode_pair_len]; omega
    have hfilt : (edges0.filter fun e => decide (e.1 < k)).length ≤ edges0.length := List.length_filter_le _ _
    have hk_bd : (bitEncode k).length ≤ N := bitEncode_nat_le_of_le_self (by omega)
    have hM_le : max (NUn0.length + edges0.length) (bitEncode edges0).length ≤ 2 * N := by omega
    have hEdge_bd : ∀ e ∈ st.2, (bitEncode e).length ≤ 6 * N + 1 := by
      intro e he
      obtain ⟨h1, h2⟩ := hbd e he
      rw [bitEncode_pair_len]; omega
    have hListE := bitEncode_list_len_le st.2 (6 * N + 1) hEdge_bd
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hRun := isPolyTime_comp (combineP isPolyTime_id isPolyTime_fst hFold) isPolyTime_snd
  have heq : (fun p : A =>
      (p.1.foldl (fun (st : S) (_ : Bool) =>
        if decide (st.1 < p.1.length) then (st.1 + 1, splitOutVertex st.2 st.1) else st) (0, p)).2) =
      (fun p : A => splitOutAll p.1 p.2) := by
    funext ⟨NUn, edges⟩
    have h1 := hrun (NUn, edges) NUn 0 (Nat.zero_le _)
    simp only [List.range_zero, List.foldl_nil, zero_add, Nat.min_self] at h1
    rw [h1]
    rfl
  exact heq ▸ hRun

private lemma isPolyTime_hasEdge :
    IsPolyTime (fun q : List (ℕ × ℕ) × (ℕ × ℕ) => hasEdge q.1 q.2.1 q.2.2) := by
  have hStep : IsPolyTime (fun r : ((ℕ × ℕ) × Bool) × (ℕ × ℕ) =>
      r.1.2 || (decide (r.2.1 = r.1.1.1) && decide (r.2.2 = r.1.1.2))) :=
    combineP
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_eqNat)
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_eqNat)
        isPolyTime_and)
      isPolyTime_or
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      p.2.foldl (fun acc e => acc || (decide (e.1 = p.1.1) && decide (e.2 = p.1.2))) false) := by
    refine isPolyTime_foldlCtx (isPolyTime_const false) hStep (Polynomial.C 1) ?_
    intro a done rem
    rw [bitEncode_bool_len]
    simp only [Polynomial.eval_C, le_refl]
  unfold hasEdge
  exact combineP isPolyTime_snd isPolyTime_fst hFold

private lemma isPolyTime_encodeMatOf1 :
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ) => encodeMatOf1 p.1 p.2) := by
  let Q := (List Bool × List (ℕ × ℕ)) × ℕ
  have hInner : IsPolyTime (fun r : Q × ℕ =>
      if decide (r.1.2 = r.2) || hasEdge r.1.1.2 r.1.2 r.2 then enc1 else enc0) :=
    isPolyTime_ite
      (combineP
        (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_eqNat)
        (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_hasEdge)
        isPolyTime_or)
      (isPolyTime_const enc1) (isPolyTime_const enc0)
  have hRow : IsPolyTime (fun q : Q =>
      (List.range q.1.1.length).flatMap fun j =>
        if decide (q.2 = j) || hasEdge q.1.2 q.2 j then enc1 else enc0) :=
    isPolyTime_flatMapCtx (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_listIndices) hInner
  have hBody : IsPolyTime (fun p : List Bool × List (ℕ × ℕ) =>
      (List.range p.1.length).flatMap fun i =>
        (List.range p.1.length).flatMap fun j =>
          if decide (i = j) || hasEdge p.2 i j then enc1 else enc0) :=
    isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_listIndices) hRow
  unfold encodeMatOf1
  exact combineP
    (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_listLength) isPolyTime_codePoly)
    hBody isPolyTime_append

private lemma isPolyTime_buildWEdges :
    IsPolyTime (fun q : (ℕ × List Bool) × (List RatTriple × List ℕ) =>
      buildWEdges q.1.1 q.1.2 q.2.1 q.2.2) := by
  let A := (ℕ × List Bool) × (List RatTriple × List ℕ)
  let Q := A × ℕ
  let R := Q × ℕ
  have hL : IsPolyTime (fun r : R => r.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hEnt : IsPolyTime (fun r : R => r.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hMc : IsPolyTime (fun r : R => r.1.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
  have hI : IsPolyTime (fun r : R => r.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hJ : IsPolyTime (fun r : R => r.2) := isPolyTime_snd
  have hRow : IsPolyTime (fun r : R => get0 r.1.1.2.2 r.1.2 - 1) :=
    combineP (combineP hMc hI isPolyTime_get0) (isPolyTime_const (1 : ℕ)) isPolyTime_subNat
  have hIdx : IsPolyTime (fun r : R => (get0 r.1.1.2.2 r.1.2 - 1) * r.1.1.1.1 + r.2) :=
    combineP (combineP hRow hL isPolyTime_mulNat) hJ isPolyTime_addNat
  have hU : IsPolyTime (fun r : R => (r.1.1.2.1[(get0 r.1.1.2.2 r.1.2 - 1) * r.1.1.1.1 + r.2]?.getD (false, (0, 1))).2.1) :=
    isPolyTime_comp (isPolyTime_comp (combineP hEnt hIdx (isPolyTime_listGetD (false, ((0 : ℕ), (1 : ℕ))))) isPolyTime_snd) isPolyTime_fst
  have hInner : IsPolyTime (fun r : R =>
      let row := get0 r.1.1.2.2 r.1.2 - 1
      let u := (r.1.1.2.1[row * r.1.1.1.1 + r.2]?.getD (false, (0, 1))).2.1
      if decide (r.1.2 = r.2) then
        if decide (1 < u) then [(r.1.2, (r.1.2, u - 1))] else []
      else
        if decide (0 < u) then [(r.1.2, (r.2, u))] else []) :=
    isPolyTime_ite (combineP hI hJ isPolyTime_eqNat)
      (isPolyTime_ite (combineP (isPolyTime_const (1 : ℕ)) hU isPolyTime_ltNat)
        (isPolyTime_comp
          (isPolyTime_pair hI (isPolyTime_pair hI (combineP hU (isPolyTime_const (1 : ℕ)) isPolyTime_subNat)))
          isPolyTime_singleton)
        (isPolyTime_const ([] : List (ℕ × (ℕ × ℕ)))))
      (isPolyTime_ite (combineP (isPolyTime_const (0 : ℕ)) hU isPolyTime_ltNat)
        (isPolyTime_comp (isPolyTime_pair hI (isPolyTime_pair hJ hU)) isPolyTime_singleton)
        (isPolyTime_const ([] : List (ℕ × (ℕ × ℕ)))))
  have hOuter : IsPolyTime (fun q : Q =>
      let row := get0 q.1.2.2 q.2 - 1
      (List.range q.1.1.2.length).flatMap fun j =>
        let u := (q.1.2.1[row * q.1.1.1 + j]?.getD (false, (0, 1))).2.1
        if decide (q.2 = j) then
          if decide (1 < u) then [(q.2, (q.2, u - 1))] else []
        else
          if decide (0 < u) then [(q.2, (j, u))] else []) :=
    isPolyTime_flatMapCtx
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_listIndices)
      hInner
  unfold buildWEdges
  exact isPolyTime_flatMapCtx
    (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_listIndices) hOuter

private lemma isPolyTime_swapEdges :
    IsPolyTime (fun es : List (ℕ × ℕ) => es.map Prod.swap) := by
  have hSwap : IsPolyTime (fun e : ℕ × ℕ => e.swap) := isPolyTime_pair isPolyTime_snd isPolyTime_fst
  exact isPolyTime_map hSwap

private lemma isPolyTime_reduceGraph :
    IsPolyTime (fun q : (ℕ × List Bool) × (List RatTriple × List ℕ) =>
      reduceGraph q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × List Bool) × (List RatTriple × List ℕ)
  have hLUn : IsPolyTime (fun q : Q => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hW : IsPolyTime (fun q : Q => buildWEdges q.1.1 q.1.2 q.2.1 q.2.2) := isPolyTime_buildWEdges
  have hExp : IsPolyTime (fun q : Q => expandAllEdges q.1.2 (buildWEdges q.1.1 q.1.2 q.2.1 q.2.2)) :=
    combineP hLUn hW isPolyTime_expandAllEdges
  have hSp1 : IsPolyTime (fun q : Q =>
      let exp := expandAllEdges q.1.2 (buildWEdges q.1.1 q.1.2 q.2.1 q.2.2)
      splitOutAll exp.1 exp.2) :=
    isPolyTime_comp hExp isPolyTime_splitOutAll
  have hSp2 : IsPolyTime (fun q : Q =>
      let exp := expandAllEdges q.1.2 (buildWEdges q.1.1 q.1.2 q.2.1 q.2.2)
      let sp1 := splitOutAll exp.1 exp.2
      splitOutAll sp1.1 (sp1.2.map Prod.swap)) :=
    combineP (isPolyTime_comp hSp1 isPolyTime_fst)
      (isPolyTime_comp (isPolyTime_comp hSp1 isPolyTime_snd) isPolyTime_swapEdges)
      isPolyTime_splitOutAll
  unfold reduceGraph
  exact isPolyTime_pair (isPolyTime_comp hSp2 isPolyTime_fst)
    (isPolyTime_comp (isPolyTime_comp hSp2 isPolyTime_snd) isPolyTime_swapEdges)

private lemma isPolyTime_hPolyStage1 : IsPolyTime hPolyStage1 := by
  unfold hPolyStage1
  exact isPolyTime_pair isPolyTime_fst
    (isPolyTime_pair
      (combineP
        (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_map (isPolyTime_const true)))
        isPolyTime_fst isPolyTime_makeUnaryFromBound)
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
          (isPolyTime_map (combineP (isPolyTime_const (0 : ℕ))
            (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_ltNat)))))

private lemma isPolyTime_hPolyStage2 : IsPolyTime hPolyStage2 := by
  unfold hPolyStage2
  exact isPolyTime_pair
    (isPolyTime_pair isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_fst))
    (isPolyTime_pair
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst)
      (combineP isPolyTime_fst
        (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd))
        isPolyTime_findMatching))

private lemma isPolyTime_projRed : IsPolyTime projRed :=
  isPolyTime_pair isPolyTime_fst
    (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd))

private lemma isPolyTime_hPolyStage3A : IsPolyTime hPolyStage3A :=
  isPolyTime_pair
    (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst)
    (isPolyTime_comp isPolyTime_projRed isPolyTime_reduceGraph)

private lemma isPolyTime_hPolyStage3B : IsPolyTime hPolyStage3B := by
  let P := Bool × (List Bool × List (ℕ × ℕ))
  have hCond : IsPolyTime (fun p : P => !p.1) := isPolyTime_comp isPolyTime_fst isPolyTime_not
  have hT : IsPolyTime (fun _ : P => [false] ++ codePoly 1 ++ enc1) :=
    isPolyTime_const ([false] ++ codePoly 1 ++ enc1)
  have hEncG : IsPolyTime encodeGraph := isPolyTime_encodeMatOf1
  have hF : IsPolyTime (fun p : P => [true] ++ encodeGraph p.2) :=
    combineP (isPolyTime_const [true]) (isPolyTime_comp isPolyTime_snd hEncG) isPolyTime_append
  exact isPolyTime_ite hCond hT hF

private lemma isPolyTime_hPolyStage3 : IsPolyTime hPolyStage3 := by
  unfold hPolyStage3
  exact isPolyTime_comp isPolyTime_hPolyStage3A isPolyTime_hPolyStage3B

private lemma isPolyTime_hPoly : IsPolyTime hPoly := by
  unfold hPoly
  exact isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_decodeInst isPolyTime_hPolyStage1)
    isPolyTime_hPolyStage2) isPolyTime_hPolyStage3

end OMA.PermFptasH2.Impl

theorem OMA.solution : OMA.R_permanent_deterministic_fptas_R1.H2 :=
  ⟨OMA.PermFptasH2.Impl.hPoly,
    OMA.PermFptasH2.PolyBridge.polyTimeFun_of_isPolyTime OMA.PermFptasH2.Impl.isPolyTime_hPoly,
    OMA.PermFptasH2.Impl.hPoly_spec⟩
