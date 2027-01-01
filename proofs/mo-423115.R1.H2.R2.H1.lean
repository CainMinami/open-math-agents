import OMAReductions.R_mo_423115_R1_H2_R2
import Mathlib

/-!
Proof of mo-423115.R1.H2.R2.H1: polynomial-time 2D dynamic programming solver for the
aligned-order two-player item-picking game (MathOverflow 423115).

Includes the BitstringEncoding and PolyTimeLib / PolyTimeRatLib / KintaliPolyExt TM2
combinator library from Formal Conjectures (pinned revision 9097e2f90e66), Robert Thomas
Collins, and proofs/mo-423115.R1.H1.lean (@istamenkovic).
-/

-- Step mo-423115.R1.H2.R2.H1: hypothesis H1 of reduction mo-423115.R1.H2.R2
-- Credit: @fullstackzach
-- PolyTime TM2 library: Formal Conjectures, Robert Thomas Collins (MIT), and @istamenkovic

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
namespace KintaliPolyExt
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib PolyTimeRatLib
theorem isPolyTime_addRat : IsPolyTime (fun p : ℚ × ℚ => p.1 + p.2) := by
  have h1 : IsPolyTime (fun p : ℚ × ℚ => p.1 - (-p.2)) :=
    combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negRat)
      isPolyTime_subRat
  have heq : (fun p : ℚ × ℚ => p.1 - (-p.2)) = (fun p : ℚ × ℚ => p.1 + p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1
theorem isPolyTime_leInt : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
  have hL : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + (-p.2).toNat) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat)
      isPolyTime_addNat
  have hR : IsPolyTime (fun p : ℤ × ℤ => p.2.toNat + (-p.1).toNat) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat)
        (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat)) :=
    combineP hL hR isPolyTime_leNat
  have heq : (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat)) =
      (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · have h' : a.toNat + (-b).toNat ≤ b.toNat + (-a).toNat := by omega
      simp [h, h']
    · have h' : ¬ (a.toNat + (-b).toNat ≤ b.toNat + (-a).toNat) := by omega
      simp [h, h']
  exact heq ▸ h1
theorem isPolyTime_leRat : IsPolyTime (fun p : ℚ × ℚ => decide (p.1 ≤ p.2)) := by
  have hL : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have hR : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have h1 : IsPolyTime (fun p : ℚ × ℚ => decide (p.1.num * (p.2.den : ℤ) ≤ p.2.num * (p.1.den : ℤ))) :=
    combineP hL hR isPolyTime_leInt
  have heq : (fun p : ℚ × ℚ => decide (p.1.num * (p.2.den : ℤ) ≤ p.2.num * (p.1.den : ℤ))) =
      (fun p : ℚ × ℚ => decide (p.1 ≤ p.2)) := by
    funext ⟨a, b⟩
    have hiff : a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) ↔ a ≤ b := by
      have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
      have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
      have hda : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr a.den_pos
      have hdb : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr b.den_pos
      conv_rhs => rw [ha, hb]
      rw [div_le_div_iff₀ hda hdb]
      exact_mod_cast Iff.rfl
    by_cases h : a ≤ b
    · simp [h, hiff.mpr h]
    · have h' : ¬ (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ)) := fun hc => h (hiff.mp hc)
      simp [h, h']
  exact heq ▸ h1
theorem isPolyTime_eqRat : IsPolyTime (fun p : ℚ × ℚ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℚ × ℚ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    combineP isPolyTime_leRat
        (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leRat)
      isPolyTime_and
  have heq : (fun p : ℚ × ℚ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℚ × ℚ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a = b
    · subst h; simp
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [le_of_lt hlt, not_le_of_gt hlt, h]
      · simp [le_of_lt hgt, not_le_of_gt hgt, h]
  exact heq ▸ h1
end KintaliPolyExt

namespace AlignedDP

open ComplexityTheory BitstringEncoding Computability Turing
open PolyTimeLib PolyTimeRatLib KintaliPolyExt
open OMA.S_mo_423115 (Instance value gameValue)

/-! Encoding bridges between OMA.S_mo_423115 and BitstringEncoding. -/

lemma delimit_eq : OMA.S_mo_423115.delimit = BitstringEncoding.delimit := by
  funext xs
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [OMA.S_mo_423115.delimit, BitstringEncoding.delimit, ih]

lemma encode_rat_eq : OMA.S_mo_423115.encodeRat = (bitEncode : ℚ → List Bool) := by
  funext q
  simp only [OMA.S_mo_423115.encodeRat, OMA.S_mo_423115.encodeInt, delimit_eq]
  rfl

lemma encode_item_eq : OMA.S_mo_423115.encodeItem = (bitEncode : ℚ × ℚ → List Bool) := by
  funext p
  simp only [OMA.S_mo_423115.encodeItem, encode_rat_eq, delimit_eq]
  rfl

lemma encode_instance_eq :
    OMA.S_mo_423115.encodeInstance = (bitEncode : Instance → List Bool) := by
  funext g
  simp only [OMA.S_mo_423115.encodeInstance, encode_item_eq, delimit_eq]
  rfl

/-! Additional PolyTime combinators and bit-length helpers. -/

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

theorem isPolyTime_ltInt : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => !decide (p.2 ≤ p.1)) :=
    isPolyTime_comp (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leInt) isPolyTime_not
  have heq : (fun p : ℤ × ℤ => !decide (p.2 ≤ p.1)) = (fun p : ℤ × ℤ => decide (p.1 < p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a < b
    · have h' : ¬ b ≤ a := by omega
      simp [h, h']
    · have h' : b ≤ a := by omega
      simp [h, h']
  exact heq ▸ h1

theorem isPolyTime_eqInt : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    combineP isPolyTime_leInt (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leInt) isPolyTime_and
  have heq : (fun p : ℤ × ℤ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℤ × ℤ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a = b
    · subst h; simp
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [le_of_lt hlt, not_le_of_gt hlt, h]
      · simp [le_of_lt hgt, not_le_of_gt hgt, h]
  exact heq ▸ h1

theorem isPolyTime_maxInt : IsPolyTime (fun p : ℤ × ℤ => max p.1 p.2) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => if decide (p.1 ≤ p.2) then p.2 else p.1) :=
    isPolyTime_ite isPolyTime_leInt isPolyTime_snd isPolyTime_fst
  have heq : (fun p : ℤ × ℤ => if decide (p.1 ≤ p.2) then p.2 else p.1) =
      (fun p : ℤ × ℤ => max p.1 p.2) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, max_eq_left (le_of_not_ge h)]
  exact heq ▸ h1

theorem isPolyTime_minInt : IsPolyTime (fun p : ℤ × ℤ => min p.1 p.2) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => if decide (p.1 ≤ p.2) then p.1 else p.2) :=
    isPolyTime_ite isPolyTime_leInt isPolyTime_fst isPolyTime_snd
  have heq : (fun p : ℤ × ℤ => if decide (p.1 ≤ p.2) then p.1 else p.2) =
      (fun p : ℤ × ℤ => min p.1 p.2) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]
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

lemma nat_lt_two_pow_bitEncode (n : ℕ) : n < 2 ^ (bitEncode n).length := by
  rw [bitEncode_nat_eq]
  have h := ofBitsLE_lt_two_pow (encodeNat n)
  rwa [ofBitsLE_encodeNat] at h

lemma bitEncode_nat_le_self (n : ℕ) : (bitEncode n).length ≤ n := by
  rw [bitEncode_nat_eq]
  exact encodeNat_length_le_of_lt_two_pow n n (Nat.lt_two_pow_self)

lemma bitEncode_int_len (z : ℤ) :
    (bitEncode z).length = 2 * (encodeNat z.toNat).length + 1 + (encodeNat (-z).toNat).length := by
  change (delimit (encodeNat z.toNat) ++ encodeNat (-z).toNat).length = _
  rw [List.length_append, length_delimit]

lemma int_natAbs_lt_two_pow_bitEncode (z : ℤ) : z.natAbs < 2 ^ (bitEncode z).length := by
  have hlen := bitEncode_int_len z
  by_cases hz : 0 ≤ z
  · have h1 : z.natAbs = z.toNat := by omega
    rw [h1]
    have h2 : z.toNat < 2 ^ (encodeNat z.toNat).length := by
      have := ofBitsLE_lt_two_pow (encodeNat z.toNat)
      rwa [ofBitsLE_encodeNat] at this
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
  · have h1 : z.natAbs = (-z).toNat := by omega
    rw [h1]
    have h2 : (-z).toNat < 2 ^ (encodeNat (-z).toNat).length := by
      have := ofBitsLE_lt_two_pow (encodeNat (-z).toNat)
      rwa [ofBitsLE_encodeNat] at this
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))

lemma bitEncode_int_le_of_natAbs_lt {z : ℤ} {m : ℕ} (h : z.natAbs < 2 ^ m) :
    (bitEncode z).length ≤ 3 * m + 1 := by
  rw [bitEncode_int_len]
  have h1 : (encodeNat z.toNat).length ≤ m :=
    encodeNat_length_le_of_lt_two_pow z.toNat m (by omega)
  have h2 : (encodeNat (-z).toNat).length ≤ m :=
    encodeNat_length_le_of_lt_two_pow (-z).toNat m (by omega)
  omega

lemma bitEncode_list_le {α : Type} [BitstringEncoding α] (xs : List α) (B : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ B) :
    (bitEncode xs).length ≤ xs.length * (2 * B + 1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, one_mul]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

lemma nat_pow_bound_sq (L : ℕ) : 2 * L ^ 2 + 1 < 2 ^ (2 * L + 1) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [show 2 * (L + 1) + 1 = (2 * L + 1) + 2 by omega, pow_add]
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4]
    cases L with
    | zero => norm_num
    | succ m =>
      have : 2 * (m + 1 + 1) ^ 2 + 1 ≤ 4 * (2 * (m + 1) ^ 2 + 1) := by nlinarith
      nlinarith

lemma nat_pow_bound_cube (L : ℕ) : 2 * L ^ 3 + 1 < 2 ^ (3 * L + 1) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [show 3 * (L + 1) + 1 = (3 * L + 1) + 3 by omega, pow_add]
    have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
    rw [h8]
    cases L with
    | zero => norm_num
    | succ m =>
      have h1 : 2 * (m + 1 + 1) ^ 3 + 1 ≤ 8 * (2 * (m + 1) ^ 3 + 1) := by
        have hdiff : 8 * (2 * (m + 1) ^ 3 + 1) =
            (2 * (m + 1 + 1) ^ 3 + 1) + (14 * m ^ 3 + 36 * m ^ 2 + 24 * m + 7) := by ring
        omega
      nlinarith

/-! Step A: Extract integer pairs from an instance. -/

def extractInt (g : Instance) : List (ℤ × ℤ) :=
  g.2.map fun p => (p.1.num, p.2.num)

lemma isPolyTime_extractInt : IsPolyTime extractInt := by
  unfold extractInt
  exact isPolyTime_comp isPolyTime_snd
    (isPolyTime_map
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)))

/-! Step B: Check whether there is a strict B-vs-total inversion. -/

def hasBInv (xs : List (ℤ × ℤ)) : Bool :=
  xs.foldl (fun acc p =>
    acc || xs.foldl (fun acc2 q =>
      acc2 || (decide (p.2 < q.2) && decide (q.1 + q.2 < p.1 + p.2))) false) false

lemma isPolyTime_hasBInv : IsPolyTime hasBInv := by
  have hInnerStep :
      IsPolyTime (fun z : ((List (ℤ × ℤ) × (ℤ × ℤ)) × Bool) × (ℤ × ℤ) =>
        z.1.2 || (decide (z.1.1.2.2 < z.2.2) && decide (z.2.1 + z.2.2 < z.1.1.2.1 + z.1.1.2.2))) := by
    have hAcc : IsPolyTime (fun z : ((List (ℤ × ℤ) × (ℤ × ℤ)) × Bool) × (ℤ × ℤ) => z.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hP : IsPolyTime (fun z : ((List (ℤ × ℤ) × (ℤ × ℤ)) × Bool) × (ℤ × ℤ) => z.1.1.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
    have hQ : IsPolyTime (fun z : ((List (ℤ × ℤ) × (ℤ × ℤ)) × Bool) × (ℤ × ℤ) => z.2) :=
      isPolyTime_snd
    have hPb := isPolyTime_comp hP isPolyTime_snd
    have hQb := isPolyTime_comp hQ isPolyTime_snd
    have hPa := isPolyTime_comp hP isPolyTime_fst
    have hQa := isPolyTime_comp hQ isPolyTime_fst
    have hLt1 := combineP hPb hQb isPolyTime_ltInt
    have hLt2 := combineP (combineP hQa hQb isPolyTime_addInt) (combineP hPa hPb isPolyTime_addInt) isPolyTime_ltInt
    exact combineP hAcc (combineP hLt1 hLt2 isPolyTime_and) isPolyTime_or
  have hInnerFold :=
    isPolyTime_foldlCtx (init := fun _ : List (ℤ × ℤ) × (ℤ × ℤ) => false)
      (isPolyTime_const false) hInnerStep (Polynomial.C 1) (by
        intro _ _ _
        simp [bitEncode_bool_len])
  have hOuterStep :
      IsPolyTime (fun z : (List (ℤ × ℤ) × Bool) × (ℤ × ℤ) =>
        z.1.2 || z.1.1.foldl (fun acc2 q =>
          acc2 || (decide (z.2.2 < q.2) && decide (q.1 + q.2 < z.2.1 + z.2.2))) false) := by
    have hAcc := isPolyTime_comp (α := (List (ℤ × ℤ) × Bool) × (ℤ × ℤ)) isPolyTime_fst isPolyTime_snd
    have hXs := isPolyTime_comp (α := (List (ℤ × ℤ) × Bool) × (ℤ × ℤ))
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_id
    have hArg : IsPolyTime (fun z : (List (ℤ × ℤ) × Bool) × (ℤ × ℤ) => ((z.1.1, z.2), z.1.1)) :=
      isPolyTime_pair (isPolyTime_pair hXs isPolyTime_snd) hXs
    exact combineP hAcc (isPolyTime_comp hArg hInnerFold) isPolyTime_or
  have hOuterFold :=
    isPolyTime_foldlCtx (init := fun _ : List (ℤ × ℤ) => false)
      (isPolyTime_const false) hOuterStep (Polynomial.C 1) (by
        intro _ _ _
        simp [bitEncode_bool_len])
  have hRun := isPolyTime_comp (isPolyTime_pair isPolyTime_id isPolyTime_id) hOuterFold
  exact hRun

lemma foldl_or_eq_true {α : Type*} (f : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun acc x => acc || f x) b = true ↔ b = true ∨ ∃ x ∈ l, f x = true := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨y, hy, hf⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inl rfl, h⟩
      · exact Or.inr ⟨y, Or.inr hy, hf⟩
    · rintro (h | ⟨y, rfl | hy, hf⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hf)
      · exact Or.inr ⟨y, hy, hf⟩

lemma hasBInv_eq_true_iff (xs : List (ℤ × ℤ)) :
    hasBInv xs = true ↔ ∃ p ∈ xs, ∃ q ∈ xs, p.2 < q.2 ∧ q.1 + q.2 < p.1 + p.2 := by
  unfold hasBInv
  rw [foldl_or_eq_true]
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨p, hp, h⟩
    rw [foldl_or_eq_true] at h
    rcases h with h0 | ⟨q, hq, hcond⟩
    · cases h0
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨p, hp, q, hq, hcond⟩
  · rintro ⟨p, hp, q, hq, h1, h2⟩
    refine ⟨p, hp, ?_⟩
    rw [foldl_or_eq_true]
    right
    exact ⟨q, hq, by simp [h1, h2]⟩

/-! Step C: Strict total orders and rank construction. -/

def ltR (useA : Bool) (p q : (ℤ × ℤ) × ℕ) : Bool :=
  if useA then
    decide (q.1.1 < p.1.1) ||
      (decide (p.1.1 = q.1.1) &&
        (decide (q.1.1 + q.1.2 < p.1.1 + p.1.2) ||
          (decide (p.1.1 + p.1.2 = q.1.1 + q.1.2) && decide (p.2 < q.2))))
  else
    decide (q.1.2 < p.1.2) ||
      (decide (p.1.2 = q.1.2) &&
        (decide (q.1.1 + q.1.2 < p.1.1 + p.1.2) ||
          (decide (p.1.1 + p.1.2 = q.1.1 + q.1.2) && decide (p.2 < q.2))))

def ltQ (useA : Bool) (p q : (ℤ × ℤ) × ℕ) : Bool :=
  if useA then
    decide (q.1.2 < p.1.2) || (decide (p.1.2 = q.1.2) && decide (p.2 < q.2))
  else
    decide (q.1.1 < p.1.1) || (decide (p.1.1 = q.1.1) && decide (p.2 < q.2))

lemma isPolyTime_ltR :
    IsPolyTime (fun z : Bool × (((ℤ × ℤ) × ℕ) × ((ℤ × ℤ) × ℕ)) => ltR z.1 z.2.1 z.2.2) := by
  let T := Bool × (((ℤ × ℤ) × ℕ) × ((ℤ × ℤ) × ℕ))
  have hUseA : IsPolyTime (fun z : T => z.1) := isPolyTime_fst
  have hP : IsPolyTime (fun z : T => z.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hQ : IsPolyTime (fun z : T => z.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hPa := isPolyTime_comp (isPolyTime_comp hP isPolyTime_fst) isPolyTime_fst
  have hPb := isPolyTime_comp (isPolyTime_comp hP isPolyTime_fst) isPolyTime_snd
  have hPi := isPolyTime_comp hP isPolyTime_snd
  have hQa := isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_fst
  have hQb := isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_snd
  have hQi := isPolyTime_comp hQ isPolyTime_snd
  have hPs := combineP hPa hPb isPolyTime_addInt
  have hQs := combineP hQa hQb isPolyTime_addInt
  have hTail := combineP (combineP hQs hPs isPolyTime_ltInt)
    (combineP (combineP hPs hQs isPolyTime_eqInt) (combineP hPi hQi isPolyTime_ltNat) isPolyTime_and)
    isPolyTime_or
  have hBranchA := combineP (combineP hQa hPa isPolyTime_ltInt)
    (combineP (combineP hPa hQa isPolyTime_eqInt) hTail isPolyTime_and) isPolyTime_or
  have hBranchB := combineP (combineP hQb hPb isPolyTime_ltInt)
    (combineP (combineP hPb hQb isPolyTime_eqInt) hTail isPolyTime_and) isPolyTime_or
  exact isPolyTime_ite hUseA hBranchA hBranchB

lemma isPolyTime_ltQ :
    IsPolyTime (fun z : Bool × (((ℤ × ℤ) × ℕ) × ((ℤ × ℤ) × ℕ)) => ltQ z.1 z.2.1 z.2.2) := by
  let T := Bool × (((ℤ × ℤ) × ℕ) × ((ℤ × ℤ) × ℕ))
  have hUseA : IsPolyTime (fun z : T => z.1) := isPolyTime_fst
  have hP : IsPolyTime (fun z : T => z.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hQ : IsPolyTime (fun z : T => z.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hPa := isPolyTime_comp (isPolyTime_comp hP isPolyTime_fst) isPolyTime_fst
  have hPb := isPolyTime_comp (isPolyTime_comp hP isPolyTime_fst) isPolyTime_snd
  have hPi := isPolyTime_comp hP isPolyTime_snd
  have hQa := isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_fst
  have hQb := isPolyTime_comp (isPolyTime_comp hQ isPolyTime_fst) isPolyTime_snd
  have hQi := isPolyTime_comp hQ isPolyTime_snd
  have hIdx := combineP hPi hQi isPolyTime_ltNat
  have hBranchA := combineP (combineP hQb hPb isPolyTime_ltInt)
    (combineP (combineP hPb hQb isPolyTime_eqInt) hIdx isPolyTime_and) isPolyTime_or
  have hBranchB := combineP (combineP hQa hPa isPolyTime_ltInt)
    (combineP (combineP hPa hQa isPolyTime_eqInt) hIdx isPolyTime_and) isPolyTime_or
  exact isPolyTime_ite hUseA hBranchA hBranchB

def indexed (xs : List (ℤ × ℤ)) : List ((ℤ × ℤ) × ℕ) :=
  (List.range xs.length).map fun i => (xs[i]?.getD (0, 0), i)

lemma isPolyTime_indexed : IsPolyTime indexed := by
  unfold indexed
  exact isPolyTime_mapCtx isPolyTime_listIndices
    (isPolyTime_pair (isPolyTime_listGetD (0, 0)) isPolyTime_snd)

def countLt (cmp : Bool → ((ℤ × ℤ) × ℕ) → ((ℤ × ℤ) × ℕ) → Bool)
    (useA : Bool) (idxList : List ((ℤ × ℤ) × ℕ)) (p : (ℤ × ℤ) × ℕ) : ℕ :=
  idxList.foldl (fun c w => if cmp useA w p then c + 1 else c) 0

lemma foldl_count_le {α : Type*} (pred : α → Bool) (l : List α) (c : ℕ) :
    l.foldl (fun acc x => if pred x then acc + 1 else acc) c ≤ c + l.length := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    by_cases hp : pred x = true
    · rw [if_pos hp]
      have h := ih (c + 1)
      omega
    · rw [if_neg hp]
      have h := ih c
      omega

lemma isPolyTime_countLt {cmp : Bool → ((ℤ × ℤ) × ℕ) → ((ℤ × ℤ) × ℕ) → Bool}
    (hcmp : IsPolyTime (fun z : Bool × (((ℤ × ℤ) × ℕ) × ((ℤ × ℤ) × ℕ)) => cmp z.1 z.2.1 z.2.2)) :
    IsPolyTime (fun z : (Bool × ((ℤ × ℤ) × ℕ)) × List ((ℤ × ℤ) × ℕ) =>
      countLt cmp z.1.1 z.2 z.1.2) := by
  let A := Bool × ((ℤ × ℤ) × ℕ)
  let E := (ℤ × ℤ) × ℕ
  have hStep : IsPolyTime (fun z : (A × ℕ) × E =>
      if cmp z.1.1.1 z.2 z.1.1.2 then z.1.2 + 1 else z.1.2) := by
    have hUseA : IsPolyTime (fun z : (A × ℕ) × E => z.1.1.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
    have hP : IsPolyTime (fun z : (A × ℕ) × E => z.1.1.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
    have hC : IsPolyTime (fun z : (A × ℕ) × E => z.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hCond := isPolyTime_comp
      (isPolyTime_pair hUseA (isPolyTime_pair isPolyTime_snd hP)) hcmp
    exact isPolyTime_ite hCond (combineP hC (isPolyTime_const 1) isPolyTime_addNat) hC
  exact isPolyTime_foldlCtx (init := fun _ : A => (0 : ℕ)) (isPolyTime_const 0) hStep Polynomial.X
    (by
      intro a done rem
      change (bitEncode (done.foldl (fun c w => if cmp a.1 w a.2 then c + 1 else c) 0)).length ≤ _
      have hc := foldl_count_le (fun w => cmp a.1 w a.2) done 0
      have hlen1 := bitEncode_nat_le_self (done.foldl (fun c w => if cmp a.1 w a.2 then c + 1 else c) 0)
      have hlen2 := list_length_le_bitEncode_length (done ++ rem)
      have hlen3 := bitEncode_snd_le a (done ++ rem)
      simp only [Polynomial.eval_X, List.length_append] at *
      omega)

def buildItems (xs : List (ℤ × ℤ)) : List ((ℤ × ℤ) × (ℕ × ℕ)) :=
  let useA := hasBInv xs
  let idx := indexed xs
  idx.map fun p => (p.1, (countLt ltR useA idx p, countLt ltQ useA idx p))

lemma isPolyTime_buildItems : IsPolyTime buildItems := by
  have hUseA : IsPolyTime (fun z : List (ℤ × ℤ) × ((ℤ × ℤ) × ℕ) => hasBInv z.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_hasBInv
  have hIdx : IsPolyTime (fun z : List (ℤ × ℤ) × ((ℤ × ℤ) × ℕ) => indexed z.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_indexed
  have hP : IsPolyTime (fun z : List (ℤ × ℤ) × ((ℤ × ℤ) × ℕ) => z.2) := isPolyTime_snd
  have hArg : IsPolyTime (fun z : List (ℤ × ℤ) × ((ℤ × ℤ) × ℕ) =>
      ((hasBInv z.1, z.2), indexed z.1)) :=
    isPolyTime_pair (isPolyTime_pair hUseA hP) hIdx
  have hR := isPolyTime_comp hArg (isPolyTime_countLt isPolyTime_ltR)
  have hQ := isPolyTime_comp hArg (isPolyTime_countLt isPolyTime_ltQ)
  have hBody : IsPolyTime (fun z : List (ℤ × ℤ) × ((ℤ × ℤ) × ℕ) =>
      (z.2.1, (countLt ltR (hasBInv z.1) (indexed z.1) z.2,
               countLt ltQ (hasBInv z.1) (indexed z.1) z.2))) :=
    isPolyTime_pair (isPolyTime_comp hP isPolyTime_fst) (isPolyTime_pair hR hQ)
  exact isPolyTime_mapCtx isPolyTime_indexed hBody

/-! Step D: DP cell evaluation and PolyTime proofs. -/

abbrev Item4 := (ℤ × ℤ) × (ℕ × ℕ)
abbrev DPCtx := (ℕ × ℕ) × List Item4

def countActive (items : List Item4) (u v : ℕ) : ℕ :=
  items.foldl (fun c it => if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) then c + 1 else c) 0

lemma isPolyTime_countActive :
    IsPolyTime (fun z : (ℕ × ℕ) × List Item4 => countActive z.2 z.1.1 z.1.2) := by
  have hStep : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × Item4 =>
      if decide (z.1.1.1 ≤ z.2.2.1) && decide (z.1.1.2 ≤ z.2.2.2) then z.1.2 + 1 else z.1.2) := by
    have hU := isPolyTime_comp (α := ((ℕ × ℕ) × ℕ) × Item4)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
    have hV := isPolyTime_comp (α := ((ℕ × ℕ) × ℕ) × Item4)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
    have hC := isPolyTime_comp (α := ((ℕ × ℕ) × ℕ) × Item4) isPolyTime_fst isPolyTime_snd
    have hR := isPolyTime_comp (α := ((ℕ × ℕ) × ℕ) × Item4)
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
    have hQ := isPolyTime_comp (α := ((ℕ × ℕ) × ℕ) × Item4)
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
    have hCond := combineP (combineP hU hR isPolyTime_leNat) (combineP hV hQ isPolyTime_leNat) isPolyTime_and
    exact isPolyTime_ite hCond (combineP hC (isPolyTime_const 1) isPolyTime_addNat) hC
  exact isPolyTime_foldlCtx (init := fun _ : ℕ × ℕ => (0 : ℕ)) (isPolyTime_const 0) hStep Polynomial.X
    (by
      intro a done rem
      change (bitEncode (done.foldl (fun c it =>
        if decide (a.1 ≤ it.2.1) && decide (a.2 ≤ it.2.2) then c + 1 else c) 0)).length ≤ _
      have hc := foldl_count_le (fun it : Item4 => decide (a.1 ≤ it.2.1) && decide (a.2 ≤ it.2.2)) done 0
      have hlen1 := bitEncode_nat_le_self (done.foldl (fun c it =>
        if decide (a.1 ≤ it.2.1) && decide (a.2 ≤ it.2.2) then c + 1 else c) 0)
      have hlen2 := list_length_le_bitEncode_length (done ++ rem)
      have hlen3 := bitEncode_snd_le a (done ++ rem)
      simp only [Polynomial.eval_X, List.length_append] at *
      omega)

def findMinR (n u v : ℕ) (items : List Item4) : ℕ × (ℤ × ℤ) :=
  items.foldl (fun acc it =>
    if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) && decide (it.2.1 < acc.1)
    then (it.2.1, it.1) else acc) (n, (0, 0))

def findMinQ (n u v : ℕ) (items : List Item4) : ℕ × (ℤ × ℤ) :=
  items.foldl (fun acc it =>
    if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) && decide (it.2.2 < acc.1)
    then (it.2.2, it.1) else acc) (n, (0, 0))

lemma foldl_minR_mem (u v : ℕ) (l : List Item4) (acc : ℕ × (ℤ × ℤ)) :
    let res := l.foldl (fun acc it =>
      if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) && decide (it.2.1 < acc.1)
      then (it.2.1, it.1) else acc) acc
    res = acc ∨ ∃ it ∈ l, res = (it.2.1, it.1) := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons it l ih =>
    simp only [List.foldl_cons]
    rcases ih (if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) && decide (it.2.1 < acc.1)
        then (it.2.1, it.1) else acc) with h | ⟨it', hit', h⟩
    · rw [h]
      split_ifs
      · exact Or.inr ⟨it, List.mem_cons_self, rfl⟩
      · exact Or.inl rfl
    · exact Or.inr ⟨it', List.mem_cons_of_mem _ hit', h⟩

lemma foldl_minQ_mem (u v : ℕ) (l : List Item4) (acc : ℕ × (ℤ × ℤ)) :
    let res := l.foldl (fun acc it =>
      if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) && decide (it.2.2 < acc.1)
      then (it.2.2, it.1) else acc) acc
    res = acc ∨ ∃ it ∈ l, res = (it.2.2, it.1) := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons it l ih =>
    simp only [List.foldl_cons]
    rcases ih (if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) && decide (it.2.2 < acc.1)
        then (it.2.2, it.1) else acc) with h | ⟨it', hit', h⟩
    · rw [h]
      split_ifs
      · exact Or.inr ⟨it, List.mem_cons_self, rfl⟩
      · exact Or.inl rfl
    · exact Or.inr ⟨it', List.mem_cons_of_mem _ hit', h⟩

lemma isPolyTime_findMinR :
    IsPolyTime (fun z : (ℕ × (ℕ × ℕ)) × List Item4 => findMinR z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let A := ℕ × (ℕ × ℕ)
  let B := ℕ × (ℤ × ℤ)
  have hInit : IsPolyTime (fun a : A => (a.1, ((0 : ℤ), (0 : ℤ)))) :=
    isPolyTime_pair isPolyTime_fst (isPolyTime_const ((0 : ℤ), (0 : ℤ)))
  have hStep : IsPolyTime (fun z : (A × B) × Item4 =>
      if decide (z.1.1.2.1 ≤ z.2.2.1) && decide (z.1.1.2.2 ≤ z.2.2.2) && decide (z.2.2.1 < z.1.2.1)
      then (z.2.2.1, z.2.1) else z.1.2) := by
    have hU := isPolyTime_comp (α := (A × B) × Item4)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
    have hV := isPolyTime_comp (α := (A × B) × Item4)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
    have hAcc := isPolyTime_comp (α := (A × B) × Item4) isPolyTime_fst isPolyTime_snd
    have hAcc1 := isPolyTime_comp hAcc isPolyTime_fst
    have hIt1 := isPolyTime_comp (α := (A × B) × Item4) isPolyTime_snd isPolyTime_fst
    have hItR := isPolyTime_comp (α := (A × B) × Item4)
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
    have hItQ := isPolyTime_comp (α := (A × B) × Item4)
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
    have hCond := combineP
      (combineP (combineP hU hItR isPolyTime_leNat) (combineP hV hItQ isPolyTime_leNat) isPolyTime_and)
      (combineP hItR hAcc1 isPolyTime_ltNat) isPolyTime_and
    exact isPolyTime_ite hCond (isPolyTime_pair hItR hIt1) hAcc
  exact isPolyTime_foldlCtx hInit hStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 10) (by
    intro a done rem
    have hmem := foldl_minR_mem a.2.1 a.2.2 done (a.1, (0, 0))
    have hL1 := bitEncode_fst_le a (done ++ rem)
    have hL2 := bitEncode_snd_le a (done ++ rem)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rcases hmem with heq | ⟨it, hit, heq⟩
    · rw [heq, bitEncode_pair_len]
      have hn : (bitEncode a.1).length ≤ (bitEncode a).length := bitEncode_fst_le a.1 a.2
      have h0 : (bitEncode ((0 : ℤ), (0 : ℤ))).length = 4 := by decide
      omega
    · rw [heq, bitEncode_pair_len]
      have hit_mem : it ∈ done ++ rem := List.mem_append_left rem hit
      have hit_le : (bitEncode it).length ≤ (bitEncode (done ++ rem)).length :=
        elem_bitEncode_le_list_bitEncode hit_mem
      have hr_le : (bitEncode it.2.1).length ≤ (bitEncode it).length :=
        le_trans (bitEncode_fst_le it.2.1 it.2.2) (bitEncode_snd_le it.1 it.2)
      have hv_le : (bitEncode it.1).length ≤ (bitEncode it).length :=
        bitEncode_fst_le it.1 it.2
      omega)

lemma isPolyTime_findMinQ :
    IsPolyTime (fun z : (ℕ × (ℕ × ℕ)) × List Item4 => findMinQ z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let A := ℕ × (ℕ × ℕ)
  let B := ℕ × (ℤ × ℤ)
  have hInit : IsPolyTime (fun a : A => (a.1, ((0 : ℤ), (0 : ℤ)))) :=
    isPolyTime_pair isPolyTime_fst (isPolyTime_const ((0 : ℤ), (0 : ℤ)))
  have hStep : IsPolyTime (fun z : (A × B) × Item4 =>
      if decide (z.1.1.2.1 ≤ z.2.2.1) && decide (z.1.1.2.2 ≤ z.2.2.2) && decide (z.2.2.2 < z.1.2.1)
      then (z.2.2.2, z.2.1) else z.1.2) := by
    have hU := isPolyTime_comp (α := (A × B) × Item4)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
    have hV := isPolyTime_comp (α := (A × B) × Item4)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
    have hAcc := isPolyTime_comp (α := (A × B) × Item4) isPolyTime_fst isPolyTime_snd
    have hAcc1 := isPolyTime_comp hAcc isPolyTime_fst
    have hIt1 := isPolyTime_comp (α := (A × B) × Item4) isPolyTime_snd isPolyTime_fst
    have hItR := isPolyTime_comp (α := (A × B) × Item4)
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
    have hItQ := isPolyTime_comp (α := (A × B) × Item4)
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
    have hCond := combineP
      (combineP (combineP hU hItR isPolyTime_leNat) (combineP hV hItQ isPolyTime_leNat) isPolyTime_and)
      (combineP hItQ hAcc1 isPolyTime_ltNat) isPolyTime_and
    exact isPolyTime_ite hCond (isPolyTime_pair hItQ hIt1) hAcc
  exact isPolyTime_foldlCtx hInit hStep (Polynomial.C 4 * Polynomial.X + Polynomial.C 10) (by
    intro a done rem
    have hmem := foldl_minQ_mem a.2.1 a.2.2 done (a.1, (0, 0))
    have hL1 := bitEncode_fst_le a (done ++ rem)
    have hL2 := bitEncode_snd_le a (done ++ rem)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rcases hmem with heq | ⟨it, hit, heq⟩
    · rw [heq, bitEncode_pair_len]
      have hn : (bitEncode a.1).length ≤ (bitEncode a).length := bitEncode_fst_le a.1 a.2
      have h0 : (bitEncode ((0 : ℤ), (0 : ℤ))).length = 4 := by decide
      omega
    · rw [heq, bitEncode_pair_len]
      have hit_mem : it ∈ done ++ rem := List.mem_append_left rem hit
      have hit_le : (bitEncode it).length ≤ (bitEncode (done ++ rem)).length :=
        elem_bitEncode_le_list_bitEncode hit_mem
      have hq_le : (bitEncode it.2.2).length ≤ (bitEncode it).length :=
        le_trans (bitEncode_snd_le it.2.1 it.2.2) (bitEncode_snd_le it.1 it.2)
      have hv_le : (bitEncode it.1).length ≤ (bitEncode it).length :=
        bitEncode_fst_le it.1 it.2
      omega)

def evalCell (ctx : DPCtx) (rows : List (List ℤ)) (cur : List ℤ) (du dv : ℕ) : ℤ :=
  let n := ctx.1.1
  let k := ctx.1.2
  let items := ctx.2
  let u := n - du
  let v := n - dv
  let cnt := countActive items u v
  let t := cnt + 2 * k - n
  if decide (t = 0) then 0
  else
    let mr := findMinR n u v items
    let mq := findMinQ n u v items
    let dR := (rows[n - (mr.1 + 1)]?.getD [])[dv]?.getD 0
    let dQ := cur[n - (mq.1 + 1)]?.getD 0
    if decide (t % 2 = 0) then
      max (mr.2.1 + dR) (mq.2.1 + dQ)
    else
      min (dR - mr.2.2) (dQ - mq.2.2)

lemma isPolyTime_evalCell :
    IsPolyTime (fun z : (((DPCtx × List (List ℤ)) × ℕ) × List ℤ) × ℕ =>
      evalCell z.1.1.1.1 z.1.1.1.2 z.1.2 z.1.1.2 z.2) := by
  let Z := (((DPCtx × List (List ℤ)) × ℕ) × List ℤ) × ℕ
  have hCtx : IsPolyTime (fun z : Z => z.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hRows : IsPolyTime (fun z : Z => z.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hDu : IsPolyTime (fun z : Z => z.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
  have hCur : IsPolyTime (fun z : Z => z.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hDv : IsPolyTime (fun z : Z => z.2) := isPolyTime_snd
  have hN : IsPolyTime (fun z : Z => z.1.1.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst
  have hK : IsPolyTime (fun z : Z => z.1.1.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_snd
  have hItems : IsPolyTime (fun z : Z => z.1.1.1.1.2) :=
    isPolyTime_comp hCtx isPolyTime_snd
  have hU := combineP hN hDu isPolyTime_subNat
  have hV := combineP hN hDv isPolyTime_subNat
  have hCnt := isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hU hV) hItems) isPolyTime_countActive
  have h2K := combineP (isPolyTime_const 2) hK isPolyTime_mulNat
  have hT := combineP (combineP hCnt h2K isPolyTime_addNat) hN isPolyTime_subNat
  have hT0 := combineP hT (isPolyTime_const 0) isPolyTime_eqNat
  have hTEven := combineP (combineP hT (isPolyTime_const 2) isPolyTime_modNat) (isPolyTime_const 0) isPolyTime_eqNat
  have hMinArg := isPolyTime_pair (isPolyTime_pair hN (isPolyTime_pair hU hV)) hItems
  have hMR := isPolyTime_comp hMinArg isPolyTime_findMinR
  have hMQ := isPolyTime_comp hMinArg isPolyTime_findMinQ
  have hIdxR := combineP hN (combineP (isPolyTime_comp hMR isPolyTime_fst) (isPolyTime_const 1) isPolyTime_addNat) isPolyTime_subNat
  have hIdxQ := combineP hN (combineP (isPolyTime_comp hMQ isPolyTime_fst) (isPolyTime_const 1) isPolyTime_addNat) isPolyTime_subNat
  have hRowR := combineP hRows hIdxR (isPolyTime_listGetD ([] : List ℤ))
  have hDR := combineP hRowR hDv (isPolyTime_listGetD (0 : ℤ))
  have hDQ := combineP hCur hIdxQ (isPolyTime_listGetD (0 : ℤ))
  have hMRa := isPolyTime_comp (isPolyTime_comp hMR isPolyTime_snd) isPolyTime_fst
  have hMRb := isPolyTime_comp (isPolyTime_comp hMR isPolyTime_snd) isPolyTime_snd
  have hMQa := isPolyTime_comp (isPolyTime_comp hMQ isPolyTime_snd) isPolyTime_fst
  have hMQb := isPolyTime_comp (isPolyTime_comp hMQ isPolyTime_snd) isPolyTime_snd
  have hMax := combineP (combineP hMRa hDR isPolyTime_addInt) (combineP hMQa hDQ isPolyTime_addInt) isPolyTime_maxInt
  have hMin := combineP (combineP hDR hMRb isPolyTime_subInt) (combineP hDQ hMQb isPolyTime_subInt) isPolyTime_minInt
  exact isPolyTime_ite hT0 (isPolyTime_const (0 : ℤ)) (isPolyTime_ite hTEven hMax hMin)

/-! Step E: Unconditional natAbs bounds for buildRow and buildTable. -/

def itemBound (items : List Item4) : ℕ :=
  (items.map fun it => it.1.1.natAbs + it.1.2.natAbs).sum

lemma item_natAbs_le_itemBound {items : List Item4} {it : Item4} (h : it ∈ items) :
    it.1.1.natAbs ≤ itemBound items ∧ it.1.2.natAbs ≤ itemBound items := by
  unfold itemBound
  have hmem : it.1.1.natAbs + it.1.2.natAbs ∈ items.map (fun it => it.1.1.natAbs + it.1.2.natAbs) :=
    List.mem_map.mpr ⟨it, h, rfl⟩
  have hle := List.le_sum_of_mem hmem
  omega

lemma list_getD_mem_or_eq {α : Type*} (l : List α) (i : ℕ) (d : α) :
    l[i]?.getD d = d ∨ l[i]?.getD d ∈ l := by
  cases h : l[i]? with
  | none => exact Or.inl rfl
  | some x =>
    simp only [Option.getD_some]
    exact Or.inr (List.mem_of_getElem? h)

lemma evalCell_natAbs_le (ctx : DPCtx) (rows : List (List ℤ)) (cur : List ℤ) (du dv R : ℕ)
    (hrows : ∀ row ∈ rows, ∀ x ∈ row, x.natAbs ≤ R)
    (hcur : ∀ x ∈ cur, x.natAbs ≤ R) :
    (evalCell ctx rows cur du dv).natAbs ≤ R + itemBound ctx.2 := by
  unfold evalCell
  dsimp only
  split_ifs
  · simp
  · have hMR := foldl_minR_mem (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2 (ctx.1.1, (0, 0))
    have hMQ := foldl_minQ_mem (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2 (ctx.1.1, (0, 0))
    have hMRa : (findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).2.1.natAbs ≤ itemBound ctx.2 := by
      rcases hMR with heq | ⟨it, hit, heq⟩
      · change (findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2) = _ at heq
        rw [heq]; simp
      · change (findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2) = _ at heq
        rw [heq]; exact (item_natAbs_le_itemBound hit).1
    have hMQa : (findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).2.1.natAbs ≤ itemBound ctx.2 := by
      rcases hMQ with heq | ⟨it, hit, heq⟩
      · change (findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2) = _ at heq
        rw [heq]; simp
      · change (findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2) = _ at heq
        rw [heq]; exact (item_natAbs_le_itemBound hit).1
    have hdR : ((rows[ctx.1.1 - ((findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)]?.getD [])[dv]?.getD 0).natAbs ≤ R := by
      rcases list_getD_mem_or_eq rows (ctx.1.1 - ((findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)) [] with h0 | hrow
      · rw [h0]; simp
      · rcases list_getD_mem_or_eq _ dv (0 : ℤ) with h1 | hx
        · rw [h1]; simp
        · exact hrows _ hrow _ hx
    have hdQ : (cur[ctx.1.1 - ((findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)]?.getD 0).natAbs ≤ R := by
      rcases list_getD_mem_or_eq cur (ctx.1.1 - ((findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)) (0 : ℤ) with h1 | hx
      · rw [h1]; simp
      · exact hcur _ hx
    rcases le_total
      ((findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).2.1 +
        (rows[ctx.1.1 - ((findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)]?.getD [])[dv]?.getD 0)
      ((findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).2.1 +
        cur[ctx.1.1 - ((findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)]?.getD 0) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  · have hMR := foldl_minR_mem (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2 (ctx.1.1, (0, 0))
    have hMQ := foldl_minQ_mem (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2 (ctx.1.1, (0, 0))
    have hMRb : (findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).2.2.natAbs ≤ itemBound ctx.2 := by
      rcases hMR with heq | ⟨it, hit, heq⟩
      · change (findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2) = _ at heq
        rw [heq]; simp
      · change (findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2) = _ at heq
        rw [heq]; exact (item_natAbs_le_itemBound hit).2
    have hMQb : (findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).2.2.natAbs ≤ itemBound ctx.2 := by
      rcases hMQ with heq | ⟨it, hit, heq⟩
      · change (findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2) = _ at heq
        rw [heq]; simp
      · change (findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2) = _ at heq
        rw [heq]; exact (item_natAbs_le_itemBound hit).2
    have hdR : ((rows[ctx.1.1 - ((findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)]?.getD [])[dv]?.getD 0).natAbs ≤ R := by
      rcases list_getD_mem_or_eq rows (ctx.1.1 - ((findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)) [] with h0 | hrow
      · rw [h0]; simp
      · rcases list_getD_mem_or_eq _ dv (0 : ℤ) with h1 | hx
        · rw [h1]; simp
        · exact hrows _ hrow _ hx
    have hdQ : (cur[ctx.1.1 - ((findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)]?.getD 0).natAbs ≤ R := by
      rcases list_getD_mem_or_eq cur (ctx.1.1 - ((findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)) (0 : ℤ) with h1 | hx
      · rw [h1]; simp
      · exact hcur _ hx
    rcases le_total
      ((rows[ctx.1.1 - ((findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)]?.getD [])[dv]?.getD 0 -
        (findMinR ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).2.2)
      (cur[ctx.1.1 - ((findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).1 + 1)]?.getD 0 -
        (findMinQ ctx.1.1 (ctx.1.1 - du) (ctx.1.1 - dv) ctx.2).2.2) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega

def buildRow (ctx : DPCtx) (rows : List (List ℤ)) (du : ℕ) (dvs : List ℕ) : List ℤ :=
  dvs.foldl (fun cur dv => cur ++ [evalCell ctx rows cur du dv]) []

lemma buildRow_inv (ctx : DPCtx) (rows : List (List ℤ)) (du : ℕ) (dvs : List ℕ) (cur : List ℤ) (R : ℕ)
    (hrows : ∀ row ∈ rows, ∀ x ∈ row, x.natAbs ≤ R)
    (hcur : ∀ x ∈ cur, x.natAbs ≤ R) :
    let res := dvs.foldl (fun cur dv => cur ++ [evalCell ctx rows cur du dv]) cur
    res.length = cur.length + dvs.length ∧
      ∀ x ∈ res, x.natAbs ≤ R + dvs.length * itemBound ctx.2 := by
  induction dvs generalizing cur R with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, add_zero, zero_mul]
    exact ⟨trivial, hcur⟩
  | cons dv dvs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hval := evalCell_natAbs_le ctx rows cur du dv R hrows hcur
    have hcur' : ∀ x ∈ cur ++ [evalCell ctx rows cur du dv], x.natAbs ≤ R + itemBound ctx.2 := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact le_trans (hcur x hx1) (Nat.le_add_right _ _)
      · simp only [List.mem_singleton] at hx2
        rw [hx2]; exact hval
    have hrows' : ∀ row ∈ rows, ∀ x ∈ row, x.natAbs ≤ R + itemBound ctx.2 :=
      fun row hrow x hx => le_trans (hrows row hrow x hx) (Nat.le_add_right _ _)
    obtain ⟨hlen, hbd⟩ := ih (cur ++ [evalCell ctx rows cur du dv]) (R + itemBound ctx.2) hrows' hcur'
    refine ⟨by rw [hlen, List.length_append]; simp; omega, ?_⟩
    intro x hx
    have hx' := hbd x hx
    have hring : R + itemBound ctx.2 + dvs.length * itemBound ctx.2 =
        R + (dvs.length + 1) * itemBound ctx.2 := by ring
    omega

lemma itemBound_le_pow (items : List Item4) (L : ℕ)
    (hL : (bitEncode items).length ≤ L) :
    itemBound items ≤ 2 * L * 2 ^ L := by
  have hlen : items.length ≤ L := le_trans (list_length_le_bitEncode_length items) hL
  have hsum : ∀ xs : List Item4, (∀ it ∈ xs, it ∈ items) →
      (xs.map fun it => it.1.1.natAbs + it.1.2.natAbs).sum ≤ xs.length * (2 * 2 ^ L) := by
    intro xs hsub
    induction xs with
    | nil => simp
    | cons it xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hit : it ∈ items := hsub it List.mem_cons_self
      have h1 : (bitEncode it.1.1).length ≤ L :=
        le_trans (bitEncode_fst_le it.1.1 it.1.2)
          (le_trans (bitEncode_fst_le it.1 it.2)
            (le_trans (elem_bitEncode_le_list_bitEncode hit) hL))
      have h2 : (bitEncode it.1.2).length ≤ L :=
        le_trans (bitEncode_snd_le it.1.1 it.1.2)
          (le_trans (bitEncode_fst_le it.1 it.2)
            (le_trans (elem_bitEncode_le_list_bitEncode hit) hL))
      have ha : it.1.1.natAbs < 2 ^ L :=
        lt_of_lt_of_le (int_natAbs_lt_two_pow_bitEncode it.1.1) (Nat.pow_le_pow_right (by omega) h1)
      have hb : it.1.2.natAbs < 2 ^ L :=
        lt_of_lt_of_le (int_natAbs_lt_two_pow_bitEncode it.1.2) (Nat.pow_le_pow_right (by omega) h2)
      have htail := ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
      have hring : (xs.length + 1) * (2 * 2 ^ L) = xs.length * (2 * 2 ^ L) + 2 * 2 ^ L := by ring
      omega
  have h0 := hsum items (fun _ h => h)
  calc itemBound items
      ≤ items.length * (2 * 2 ^ L) := h0
    _ ≤ L * (2 * 2 ^ L) := Nat.mul_le_mul_right _ hlen
    _ = 2 * L * 2 ^ L := by ring

lemma isPolyTime_buildRow :
    IsPolyTime (fun z : ((DPCtx × List (List ℤ)) × ℕ) × List ℕ =>
      buildRow z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  let A := (DPCtx × List (List ℤ)) × ℕ
  have hStep : IsPolyTime (fun z : (A × List ℤ) × ℕ =>
      z.1.2 ++ [evalCell z.1.1.1.1 z.1.1.1.2 z.1.2 z.1.1.2 z.2]) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (isPolyTime_comp isPolyTime_evalCell isPolyTime_singleton) isPolyTime_append
  exact isPolyTime_foldlCtx (init := fun _ : A => ([] : List ℤ)) (isPolyTime_const ([] : List ℤ))
    hStep (Polynomial.C 18 * Polynomial.X ^ 2 + Polynomial.C 15 * Polynomial.X) (by
      intro a done rem
      set L := (bitEncode (a, done ++ rem)).length
      have ha_le : (bitEncode a).length ≤ L := bitEncode_fst_le a (done ++ rem)
      have hd_le : done.length ≤ L := by
        have h1 := list_length_le_bitEncode_length (done ++ rem)
        have h2 := bitEncode_snd_le a (done ++ rem)
        rw [List.length_append] at h1
        omega
      have hrows_le : (bitEncode a.1.2).length ≤ L :=
        le_trans (bitEncode_snd_le a.1.1 a.1.2) (le_trans (bitEncode_fst_le a.1 a.2) ha_le)
      have hitems_le : (bitEncode a.1.1.2).length ≤ L :=
        le_trans (bitEncode_snd_le a.1.1.1 a.1.1.2)
          (le_trans (bitEncode_fst_le a.1.1 a.1.2) (le_trans (bitEncode_fst_le a.1 a.2) ha_le))
      have hrows_bd : ∀ row ∈ a.1.2, ∀ x ∈ row, x.natAbs ≤ 2 ^ L := by
        intro row hrow x hx
        have hx_le : (bitEncode x).length ≤ L :=
          le_trans (elem_bitEncode_le_list_bitEncode hx)
            (le_trans (elem_bitEncode_le_list_bitEncode hrow) hrows_le)
        exact le_of_lt (lt_of_lt_of_le (int_natAbs_lt_two_pow_bitEncode x)
          (Nat.pow_le_pow_right (by omega) hx_le))
      obtain ⟨hres_len, hres_bd⟩ := buildRow_inv a.1.1 a.1.2 a.2 done [] (2 ^ L) hrows_bd (by simp)
      have hM := itemBound_le_pow a.1.1.2 L hitems_le
      have hEach : ∀ x ∈ done.foldl (fun cur dv => cur ++ [evalCell a.1.1 a.1.2 cur a.2 dv]) [],
          (bitEncode x).length ≤ 9 * L + 7 := by
        intro x hx
        have h1 := hres_bd x hx
        have h2 : done.length * itemBound a.1.1.2 ≤ L * (2 * L * 2 ^ L) :=
          Nat.mul_le_mul hd_le hM
        have h3 : 2 ^ L + done.length * itemBound a.1.1.2 < 2 ^ (3 * L + 2) := by
          have hpow := nat_pow_bound_sq L
          have hmul : (2 * L ^ 2 + 1) * 2 ^ L < 2 ^ (2 * L + 1) * 2 ^ L :=
            Nat.mul_lt_mul_of_pos_right hpow (by positivity)
          have hpow2 : 2 ^ (2 * L + 1) * 2 ^ L ≤ 2 ^ (3 * L + 2) := by
            rw [← pow_add]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          have heq : 2 ^ L + L * (2 * L * 2 ^ L) = (2 * L ^ 2 + 1) * 2 ^ L := by ring
          omega
        exact (bitEncode_int_le_of_natAbs_lt (lt_of_le_of_lt h1 h3)).trans (by omega)
      have hList := bitEncode_list_le _ (9 * L + 7) hEach
      simp only [List.length_nil, zero_add] at hres_len
      rw [hres_len] at hList
      have hFinal : done.length * (2 * (9 * L + 7) + 1) ≤ L * (2 * (9 * L + 7) + 1) :=
        Nat.mul_le_mul_right _ hd_le
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      have hring : L * (2 * (9 * L + 7) + 1) = 18 * L ^ 2 + 15 * L := by ring
      omega)

def buildTable (ctx : DPCtx) (dvs : List ℕ) (dus : List ℕ) : List (List ℤ) :=
  dus.foldl (fun rows du => rows ++ [buildRow ctx rows du dvs]) []

lemma buildTable_inv (ctx : DPCtx) (dvs : List ℕ) (dus : List ℕ) (rows : List (List ℤ)) (R : ℕ)
    (hrows : ∀ row ∈ rows, ∀ x ∈ row, x.natAbs ≤ R)
    (hrowlen : ∀ row ∈ rows, row.length = dvs.length) :
    let res := dus.foldl (fun rows du => rows ++ [buildRow ctx rows du dvs]) rows
    res.length = rows.length + dus.length ∧
      (∀ row ∈ res, row.length = dvs.length) ∧
      (∀ row ∈ res, ∀ x ∈ row, x.natAbs ≤ R + dus.length * dvs.length * itemBound ctx.2) := by
  induction dus generalizing rows R with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, add_zero, zero_mul]
    exact ⟨trivial, hrowlen, hrows⟩
  | cons du dus ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hblen, hbbd⟩ := buildRow_inv ctx rows du dvs [] R hrows (by simp)
    simp only [List.length_nil, zero_add] at hblen
    have hrows' : ∀ row ∈ rows ++ [buildRow ctx rows du dvs],
        ∀ x ∈ row, x.natAbs ≤ R + dvs.length * itemBound ctx.2 := by
      intro row hrow x hx
      rcases List.mem_append.mp hrow with h1 | h2
      · exact le_trans (hrows row h1 x hx) (Nat.le_add_right _ _)
      · simp only [List.mem_singleton] at h2
        rw [h2] at hx
        exact hbbd x hx
    have hrowlen' : ∀ row ∈ rows ++ [buildRow ctx rows du dvs], row.length = dvs.length := by
      intro row hrow
      rcases List.mem_append.mp hrow with h1 | h2
      · exact hrowlen row h1
      · simp only [List.mem_singleton] at h2
        rw [h2]; exact hblen
    obtain ⟨hlen, hrl, hbd⟩ :=
      ih (rows ++ [buildRow ctx rows du dvs]) (R + dvs.length * itemBound ctx.2) hrows' hrowlen'
    refine ⟨by rw [hlen, List.length_append]; simp; omega, hrl, ?_⟩
    intro row hrow x hx
    have hx' := hbd row hrow x hx
    have hring : R + dvs.length * itemBound ctx.2 + dus.length * dvs.length * itemBound ctx.2 =
        R + (dus.length + 1) * dvs.length * itemBound ctx.2 := by ring
    omega

lemma isPolyTime_buildTable :
    IsPolyTime (fun z : (DPCtx × List ℕ) × List ℕ => buildTable z.1.1 z.1.2 z.2) := by
  let A := DPCtx × List ℕ
  have hStep : IsPolyTime (fun z : (A × List (List ℤ)) × ℕ =>
      z.1.2 ++ [buildRow z.1.1.1 z.1.2 z.2 z.1.1.2]) := by
    have hCtx := isPolyTime_comp (α := (A × List (List ℤ)) × ℕ)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
    have hDvs := isPolyTime_comp (α := (A × List (List ℤ)) × ℕ)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
    have hRows := isPolyTime_comp (α := (A × List (List ℤ)) × ℕ) isPolyTime_fst isPolyTime_snd
    have hDu := isPolyTime_snd (α := A × List (List ℤ)) (β := ℕ)
    have hRow := isPolyTime_comp
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hCtx hRows) hDu) hDvs)
      isPolyTime_buildRow
    exact combineP hRows (isPolyTime_comp hRow isPolyTime_singleton) isPolyTime_append
  exact isPolyTime_foldlCtx (init := fun _ : A => ([] : List (List ℤ)))
    (isPolyTime_const ([] : List (List ℤ))) hStep
    (Polynomial.C 48 * Polynomial.X ^ 3 + Polynomial.C 30 * Polynomial.X ^ 2 + Polynomial.X) (by
      intro a done rem
      set L := (bitEncode (a, done ++ rem)).length
      have ha_le : (bitEncode a).length ≤ L := bitEncode_fst_le a (done ++ rem)
      have hd_le : done.length ≤ L := by
        have h1 := list_length_le_bitEncode_length (done ++ rem)
        have h2 := bitEncode_snd_le a (done ++ rem)
        rw [List.length_append] at h1
        omega
      have hdvs_le : a.2.length ≤ L :=
        le_trans (list_length_le_bitEncode_length a.2) (le_trans (bitEncode_snd_le a.1 a.2) ha_le)
      have hitems_le : (bitEncode a.1.2).length ≤ L :=
        le_trans (bitEncode_snd_le a.1.1 a.1.2) (le_trans (bitEncode_fst_le a.1 a.2) ha_le)
      obtain ⟨hres_len, hres_rl, hres_bd⟩ :=
        buildTable_inv a.1 a.2 done [] 0 (by simp) (by simp)
      simp only [List.length_nil, zero_add] at hres_len hres_bd
      have hM := itemBound_le_pow a.1.2 L hitems_le
      have hRowEnc : ∀ row ∈ done.foldl (fun rows du => rows ++ [buildRow a.1 rows du a.2]) [],
          (bitEncode row).length ≤ 24 * L ^ 2 + 15 * L := by
        intro row hrow
        have hEach : ∀ x ∈ row, (bitEncode x).length ≤ 12 * L + 7 := by
          intro x hx
          have h1 := hres_bd row hrow x hx
          have h2 : done.length * a.2.length * itemBound a.1.2 ≤ L * L * (2 * L * 2 ^ L) :=
            Nat.mul_le_mul (Nat.mul_le_mul hd_le hdvs_le) hM
          have h3 : L * L * (2 * L * 2 ^ L) < 2 ^ (4 * L + 2) := by
            have hpow := nat_pow_bound_cube L
            have hmul : (2 * L ^ 3 + 1) * 2 ^ L < 2 ^ (3 * L + 1) * 2 ^ L :=
              Nat.mul_lt_mul_of_pos_right hpow (by positivity)
            have hpow2 : 2 ^ (3 * L + 1) * 2 ^ L ≤ 2 ^ (4 * L + 2) := by
              rw [← pow_add]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            have hle : L * L * (2 * L * 2 ^ L) ≤ (2 * L ^ 3 + 1) * 2 ^ L := by
              have : L * L * (2 * L * 2 ^ L) = 2 * L ^ 3 * 2 ^ L := by ring
              nlinarith
            omega
          exact (bitEncode_int_le_of_natAbs_lt (lt_of_le_of_lt (le_trans h1 h2) h3)).trans (by omega)
        have hLrow := bitEncode_list_le row (12 * L + 7) hEach
        rw [hres_rl row hrow] at hLrow
        have hF : a.2.length * (2 * (12 * L + 7) + 1) ≤ L * (2 * (12 * L + 7) + 1) :=
          Nat.mul_le_mul_right _ hdvs_le
        have hring : L * (2 * (12 * L + 7) + 1) = 24 * L ^ 2 + 15 * L := by ring
        omega
      have hTbl := bitEncode_list_le _ (24 * L ^ 2 + 15 * L) hRowEnc
      rw [hres_len] at hTbl
      have hF2 : done.length * (2 * (24 * L ^ 2 + 15 * L) + 1) ≤ L * (2 * (24 * L ^ 2 + 15 * L) + 1) :=
        Nat.mul_le_mul_right _ hd_le
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      have hring : L * (2 * (24 * L ^ 2 + 15 * L) + 1) = 48 * L ^ 3 + 30 * L ^ 2 + L := by ring
      omega)

/-! Step F: Full solver and PolyTime proof. -/

def solveAligned (g : Instance) : ℚ :=
  let xs := extractInt g
  let n := xs.length
  let items := buildItems xs
  let dvs := List.range (n + 1)
  let tbl := buildTable ((n, g.1), items) dvs dvs
  let ans : ℤ := (tbl[n]?.getD [])[n]?.getD 0
  (ans : ℚ)

lemma isPolyTime_solveAligned : IsPolyTime solveAligned := by
  have hXs := isPolyTime_extractInt
  have hN := isPolyTime_comp hXs isPolyTime_listLength
  have hK : IsPolyTime (fun g : Instance => g.1) := isPolyTime_fst
  have hItems := isPolyTime_comp hXs isPolyTime_buildItems
  have hDvs := isPolyTime_comp hXs isPolyTime_listRangeSucc
  have hCtx := isPolyTime_pair (isPolyTime_pair hN hK) hItems
  have hTbl := isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hCtx hDvs) hDvs) isPolyTime_buildTable
  have hRow := combineP hTbl hN (isPolyTime_listGetD ([] : List ℤ))
  have hAns := combineP hRow hN (isPolyTime_listGetD (0 : ℤ))
  exact isPolyTime_comp (g := fun z : ℤ => (z : ℚ)) hAns isPolyTime_intCastRat

/-! Correctness proofs connecting solveAligned to table_iff. -/

lemma rat_int_cast_num {q : ℚ} (hd : q.den = 1) : (q.num : ℚ) = q := by
  have h := Rat.num_div_den q
  rw [hd] at h
  simpa using h

lemma ltR_irrefl (useA : Bool) (p : (ℤ × ℤ) × ℕ) : ltR useA p p = false := by
  cases useA <;> simp [ltR]

lemma ltQ_irrefl (useA : Bool) (p : (ℤ × ℤ) × ℕ) : ltQ useA p p = false := by
  cases useA <;> simp [ltQ]

lemma ltR_trans (useA : Bool) (p q w : (ℤ × ℤ) × ℕ)
    (h1 : ltR useA p q = true) (h2 : ltR useA q w = true) : ltR useA p w = true := by
  cases useA <;>
    simp only [ltR, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1 h2 ⊢ <;>
    omega

lemma ltQ_trans (useA : Bool) (p q w : (ℤ × ℤ) × ℕ)
    (h1 : ltQ useA p q = true) (h2 : ltQ useA q w = true) : ltQ useA p w = true := by
  cases useA <;>
    simp only [ltQ, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1 h2 ⊢ <;>
    omega

lemma ltR_trich (useA : Bool) (p q : (ℤ × ℤ) × ℕ) (hne : p.2 ≠ q.2) :
    ltR useA p q = true ∨ ltR useA q p = true := by
  cases useA <;>
    simp only [ltR, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] <;>
    omega

lemma ltQ_trich (useA : Bool) (p q : (ℤ × ℤ) × ℕ) (hne : p.2 ≠ q.2) :
    ltQ useA p q = true ∨ ltQ useA q p = true := by
  cases useA <;>
    simp only [ltQ, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] <;>
    omega

lemma foldl_count_eq_filter_length {α : Type*} (pred : α → Bool) (l : List α) (c : ℕ) :
    l.foldl (fun acc x => if pred x then acc + 1 else acc) c = c + (l.filter pred).length := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases h : pred x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih c
    · simp only [↓reduceIte, List.length_cons]
      rw [ih (c + 1)]
      omega

lemma list_filter_map_range_card {α : Type*} (n : ℕ) (hn : 0 < n) (f : Fin n → α) (pred : α → Bool) :
    (((List.range n).map (fun i => if h : i < n then f ⟨i, h⟩ else f ⟨0, hn⟩)).filter pred).length =
      (Finset.univ.filter (fun i : Fin n => pred (f i) = true)).card := by
  have h1 : ∀ m (hm : m ≤ n),
      (((List.range m).map (fun i => if h : i < n then f ⟨i, h⟩ else f ⟨0, hn⟩)).filter pred).length =
        (Finset.univ.filter (fun i : Fin n => i.val < m ∧ pred (f i) = true)).card := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih (by omega)]
      simp only [List.map_singleton, dif_pos (show m < n by omega)]
      have hset : Finset.univ.filter (fun i : Fin n => i.val < m + 1 ∧ pred (f i) = true) =
          (if pred (f ⟨m, by omega⟩) = true then
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun i : Fin n => i.val < m ∧ pred (f i) = true))
          else Finset.univ.filter (fun i : Fin n => i.val < m ∧ pred (f i) = true)) := by
        ext i
        by_cases hpm : pred (f ⟨m, by omega⟩) = true
        · rw [if_pos hpm]
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hp⟩
            by_cases him : i.val = m
            · left; exact Fin.ext him
            · right; exact ⟨by omega, hp⟩
          · rintro (rfl | ⟨hlt, hp⟩)
            · exact ⟨by dsimp; omega, hpm⟩
            · exact ⟨by omega, hp⟩
        · rw [if_neg hpm]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hp⟩
            have him : i.val ≠ m := by
              intro heq
              apply hpm
              have : i = ⟨m, by omega⟩ := Fin.ext heq
              rwa [← this]
            exact ⟨by omega, hp⟩
          · rintro ⟨hlt, hp⟩
            exact ⟨by omega, hp⟩
      rw [hset]
      cases hp : pred (f ⟨m, by omega⟩)
      · simp [hp]
      · simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil, List.length_singleton]
        rw [Finset.card_insert_of_notMem (by simp)]
  have h := h1 n le_rfl
  rw [h]
  congr 1
  ext i
  simp

lemma indexed_eq_fin_map (xs : List (ℤ × ℤ)) (hne : 0 < xs.length) :
    indexed xs = (List.range xs.length).map (fun i =>
      if h : i < xs.length then (xs[i]'h, i) else (xs[0]'hne, 0)) := by
  unfold indexed
  apply List.map_congr_left
  intro i hi
  have hilt : i < xs.length := List.mem_range.mp hi
  simp [dif_pos hilt, List.getElem?_eq_getElem hilt]

lemma buildItems_length (xs : List (ℤ × ℤ)) : (buildItems xs).length = xs.length := by
  simp [buildItems, indexed]

lemma buildRow_getElem (ctx : DPCtx) (rows : List (List ℤ)) (du m : ℕ) :
    ∀ k ≤ m,
      (buildRow ctx rows du (List.range m)).length = m ∧
      ∀ dv < k,
        (buildRow ctx rows du (List.range m))[dv]?.getD 0 =
          evalCell ctx rows (buildRow ctx rows du (List.range dv)) du dv := by
  have hbase : ∀ k,
      (buildRow ctx rows du (List.range k)).length = k ∧
      ∀ dv < k,
        (buildRow ctx rows du (List.range k))[dv]?.getD 0 =
          evalCell ctx rows (buildRow ctx rows du (List.range dv)) du dv := by
    intro k
    induction k with
    | zero => simp [buildRow]
    | succ k ih =>
      have hstep : buildRow ctx rows du (List.range (k + 1)) =
          buildRow ctx rows du (List.range k) ++
            [evalCell ctx rows (buildRow ctx rows du (List.range k)) du k] := by
        unfold buildRow
        rw [List.range_succ, List.foldl_append]
        rfl
      rw [hstep]
      refine ⟨by rw [List.length_append, ih.1]; simp, ?_⟩
      intro dv hdv
      by_cases hlt : dv < k
      · rw [List.getElem?_append_left (by rw [ih.1]; exact hlt)]
        exact ih.2 dv hlt
      · have heq : dv = k := by omega
        subst heq
        rw [List.getElem?_append_right (by rw [ih.1])]
        simp [ih.1]
  intro k hk
  refine ⟨(hbase m).1, fun dv hdv => (hbase m).2 dv (lt_of_lt_of_le hdv hk)⟩

lemma buildRow_prefix_eq (ctx : DPCtx) (rows : List (List ℤ)) (du dv m : ℕ) (h : dv ≤ m) :
    ∀ j < dv,
      (buildRow ctx rows du (List.range dv))[j]?.getD 0 =
        (buildRow ctx rows du (List.range m))[j]?.getD 0 := by
  intro j hj
  rw [(buildRow_getElem ctx rows du dv dv le_rfl).2 j hj,
      (buildRow_getElem ctx rows du m m le_rfl).2 j (lt_of_lt_of_le hj h)]

lemma buildTable_getElem (ctx : DPCtx) (dvs : List ℕ) (m : ℕ) :
    (buildTable ctx dvs (List.range m)).length = m ∧
    ∀ du < m,
      (buildTable ctx dvs (List.range m))[du]?.getD [] =
        buildRow ctx (buildTable ctx dvs (List.range du)) du dvs := by
  induction m with
  | zero => simp [buildTable]
  | succ m ih =>
    have hstep : buildTable ctx dvs (List.range (m + 1)) =
        buildTable ctx dvs (List.range m) ++
          [buildRow ctx (buildTable ctx dvs (List.range m)) m dvs] := by
      unfold buildTable
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hstep]
    refine ⟨by rw [List.length_append, ih.1]; simp, ?_⟩
    intro du hdu
    by_cases hlt : du < m
    · rw [List.getElem?_append_left (by rw [ih.1]; exact hlt)]
      exact ih.2 du hlt
    · have heq : du = m := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [ih.1])]
      simp [ih.1]

lemma buildTable_prefix_eq (ctx : DPCtx) (dvs : List ℕ) (du m : ℕ) (h : du ≤ m) :
    ∀ j < du,
      (buildTable ctx dvs (List.range du))[j]?.getD [] =
        (buildTable ctx dvs (List.range m))[j]?.getD [] := by
  intro j hj
  rw [(buildTable_getElem ctx dvs du).2 j hj,
      (buildTable_getElem ctx dvs m).2 j (lt_of_lt_of_le hj h)]

lemma foldl_minR_spec {n : ℕ} (items : List Item4)
    (hitems : items.length = n)
    (r q : Fin n → Fin n) (a b : Fin n → ℤ)
    (hr : Function.Injective r)
    (hget : ∀ l : Fin n, items[l.val]'(by omega) = ((a l, b l), ((r l).val, (q l).val)))
    (u v : ℕ) (i : Fin n)
    (hi : u ≤ (r i).val ∧ v ≤ (q i).val)
    (hmin : ∀ l : Fin n, u ≤ (r l).val → v ≤ (q l).val → r i ≤ r l) :
    findMinR n u v items = ((r i).val, (a i, b i)) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ n),
      let res := (items.take m).foldl (fun acc it =>
        if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) && decide (it.2.1 < acc.1)
        then (it.2.1, it.1) else acc) (n, (0, 0))
      (∀ l : Fin n, l.val < m → u ≤ (r l).val → v ≤ (q l).val → res.1 ≤ (r l).val) ∧
      ((res = (n, (0, 0)) ∧ ∀ l : Fin n, l.val < m → ¬ (u ≤ (r l).val ∧ v ≤ (q l).val)) ∨
        ∃ l : Fin n, l.val < m ∧ u ≤ (r l).val ∧ v ≤ (q l).val ∧ res = ((r l).val, (a l, b l))) := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.take_zero, List.foldl_nil]
      refine ⟨fun l hl => by omega, Or.inl ⟨trivial, fun l hl => by omega⟩⟩
    | succ m ih =>
      have htake : items.take (m + 1) = items.take m ++ [items[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (items.take m).foldl (fun acc it =>
        if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) && decide (it.2.1 < acc.1)
        then (it.2.1, it.1) else acc) (n, (0, 0))
      obtain ⟨hple, hpcase⟩ := ih (by omega)
      have hitem : items[m]'(by omega) = ((a ⟨m, by omega⟩, b ⟨m, by omega⟩),
          ((r ⟨m, by omega⟩).val, (q ⟨m, by omega⟩).val)) := hget ⟨m, by omega⟩
      rw [hitem]
      dsimp only
      by_cases hcond : u ≤ (r ⟨m, by omega⟩).val ∧ v ≤ (q ⟨m, by omega⟩).val ∧ (r ⟨m, by omega⟩).val < prev.1
      · have htrue : (decide (u ≤ (r ⟨m, by omega⟩).val) && decide (v ≤ (q ⟨m, by omega⟩).val) &&
            decide ((r ⟨m, by omega⟩).val < prev.1)) = true := by
          simp [hcond.1, hcond.2.1, hcond.2.2]
        rw [if_pos htrue]
        refine ⟨?_, Or.inr ⟨⟨m, by omega⟩, by dsimp; omega, hcond.1, hcond.2.1, rfl⟩⟩
        intro l hl hlu hlv
        by_cases hlm : l.val < m
        · have := hple l hlm hlu hlv; omega
        · have hle : l = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hle]
      · have hfalse : (decide (u ≤ (r ⟨m, by omega⟩).val) && decide (v ≤ (q ⟨m, by omega⟩).val) &&
            decide ((r ⟨m, by omega⟩).val < prev.1)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases h1 : u ≤ (r ⟨m, by omega⟩).val
          · by_cases h2 : v ≤ (q ⟨m, by omega⟩).val
            · exact Or.inr (fun h3 => hcond ⟨h1, h2, h3⟩)
            · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl h1)
        rw [if_neg (by simp [hfalse])]
        refine ⟨?_, ?_⟩
        · intro l hl hlu hlv
          by_cases hlm : l.val < m
          · exact hple l hlm hlu hlv
          · have hle : l = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hle] at hlu hlv ⊢
            by_contra hlt
            push Not at hlt
            exact hcond ⟨hlu, hlv, hlt⟩
        · rcases hpcase with ⟨heq, hnone⟩ | ⟨l, hlm, hlu, hlv, heq⟩
          · left
            refine ⟨heq, fun l hl hact => ?_⟩
            by_cases hlm : l.val < m
            · exact hnone l hlm hact
            · have hle : l = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hle] at hact
              have hlt : (r ⟨m, by omega⟩).val < prev.1 := by rw [heq]; exact (r ⟨m, by omega⟩).isLt
              exact hcond ⟨hact.1, hact.2, hlt⟩
          · right
            exact ⟨l, by omega, hlu, hlv, heq⟩
  obtain ⟨hle, hcase⟩ := hgen n le_rfl
  have htake : items.take n = items := List.take_of_length_le (by omega)
  unfold findMinR
  rw [← htake]
  rcases hcase with ⟨_, hnone⟩ | ⟨l, _, hlu, hlv, heq⟩
  · exact False.elim (hnone i i.isLt hi)
  · have h1 : (r l).val ≤ (r i).val := by
      have := hle i i.isLt hi.1 hi.2
      rw [heq] at this
      exact this
    have h2 : (r i).val ≤ (r l).val := hmin l hlu hlv
    have hreq : r l = r i := Fin.ext (le_antisymm h1 h2)
    have hli : l = i := hr hreq
    rw [heq, hli]

lemma foldl_minQ_spec {n : ℕ} (items : List Item4)
    (hitems : items.length = n)
    (r q : Fin n → Fin n) (a b : Fin n → ℤ)
    (hq : Function.Injective q)
    (hget : ∀ l : Fin n, items[l.val]'(by omega) = ((a l, b l), ((r l).val, (q l).val)))
    (u v : ℕ) (j : Fin n)
    (hj : u ≤ (r j).val ∧ v ≤ (q j).val)
    (hmin : ∀ l : Fin n, u ≤ (r l).val → v ≤ (q l).val → q j ≤ q l) :
    findMinQ n u v items = ((q j).val, (a j, b j)) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ n),
      let res := (items.take m).foldl (fun acc it =>
        if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) && decide (it.2.2 < acc.1)
        then (it.2.2, it.1) else acc) (n, (0, 0))
      (∀ l : Fin n, l.val < m → u ≤ (r l).val → v ≤ (q l).val → res.1 ≤ (q l).val) ∧
      ((res = (n, (0, 0)) ∧ ∀ l : Fin n, l.val < m → ¬ (u ≤ (r l).val ∧ v ≤ (q l).val)) ∨
        ∃ l : Fin n, l.val < m ∧ u ≤ (r l).val ∧ v ≤ (q l).val ∧ res = ((q l).val, (a l, b l))) := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.take_zero, List.foldl_nil]
      refine ⟨fun l hl => by omega, Or.inl ⟨trivial, fun l hl => by omega⟩⟩
    | succ m ih =>
      have htake : items.take (m + 1) = items.take m ++ [items[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (items.take m).foldl (fun acc it =>
        if decide (u ≤ it.2.1) && decide (v ≤ it.2.2) && decide (it.2.2 < acc.1)
        then (it.2.2, it.1) else acc) (n, (0, 0))
      obtain ⟨hple, hpcase⟩ := ih (by omega)
      have hitem : items[m]'(by omega) = ((a ⟨m, by omega⟩, b ⟨m, by omega⟩),
          ((r ⟨m, by omega⟩).val, (q ⟨m, by omega⟩).val)) := hget ⟨m, by omega⟩
      rw [hitem]
      dsimp only
      by_cases hcond : u ≤ (r ⟨m, by omega⟩).val ∧ v ≤ (q ⟨m, by omega⟩).val ∧ (q ⟨m, by omega⟩).val < prev.1
      · have htrue : (decide (u ≤ (r ⟨m, by omega⟩).val) && decide (v ≤ (q ⟨m, by omega⟩).val) &&
            decide ((q ⟨m, by omega⟩).val < prev.1)) = true := by
          simp [hcond.1, hcond.2.1, hcond.2.2]
        rw [if_pos htrue]
        refine ⟨?_, Or.inr ⟨⟨m, by omega⟩, by dsimp; omega, hcond.1, hcond.2.1, rfl⟩⟩
        intro l hl hlu hlv
        by_cases hlm : l.val < m
        · have := hple l hlm hlu hlv; omega
        · have hle : l = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hle]
      · have hfalse : (decide (u ≤ (r ⟨m, by omega⟩).val) && decide (v ≤ (q ⟨m, by omega⟩).val) &&
            decide ((q ⟨m, by omega⟩).val < prev.1)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases h1 : u ≤ (r ⟨m, by omega⟩).val
          · by_cases h2 : v ≤ (q ⟨m, by omega⟩).val
            · exact Or.inr (fun h3 => hcond ⟨h1, h2, h3⟩)
            · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl h1)
        rw [if_neg (by simp [hfalse])]
        refine ⟨?_, ?_⟩
        · intro l hl hlu hlv
          by_cases hlm : l.val < m
          · exact hple l hlm hlu hlv
          · have hle : l = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hle] at hlu hlv ⊢
            by_contra hlt
            push Not at hlt
            exact hcond ⟨hlu, hlv, hlt⟩
        · rcases hpcase with ⟨heq, hnone⟩ | ⟨l, hlm, hlu, hlv, heq⟩
          · left
            refine ⟨heq, fun l hl hact => ?_⟩
            by_cases hlm : l.val < m
            · exact hnone l hlm hact
            · have hle : l = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hle] at hact
              have hlt : (q ⟨m, by omega⟩).val < prev.1 := by rw [heq]; exact (q ⟨m, by omega⟩).isLt
              exact hcond ⟨hact.1, hact.2, hlt⟩
          · right
            exact ⟨l, by omega, hlu, hlv, heq⟩
  obtain ⟨hle, hcase⟩ := hgen n le_rfl
  have htake : items.take n = items := List.take_of_length_le (by omega)
  unfold findMinQ
  rw [← htake]
  rcases hcase with ⟨_, hnone⟩ | ⟨l, _, hlu, hlv, heq⟩
  · exact False.elim (hnone j j.isLt hj)
  · have h1 : (q l).val ≤ (q j).val := by
      have := hle j j.isLt hj.1 hj.2
      rw [heq] at this
      exact this
    have h2 : (q j).val ≤ (q l).val := hmin l hlu hlv
    have hqeq : q l = q j := Fin.ext (le_antisymm h1 h2)
    have hlj : l = j := hq hqeq
    rw [heq, hlj]

lemma countActive_spec {n : ℕ} (items : List Item4)
    (hitems : items.length = n)
    (r q : Fin n → Fin n) (a b : Fin n → ℤ)
    (hget : ∀ l : Fin n, items[l.val]'(by omega) = ((a l, b l), ((r l).val, (q l).val)))
    (u v : ℕ) :
    countActive items u v =
      (Finset.univ.filter fun l : Fin n => u ≤ (r l).val ∧ v ≤ (q l).val).card := by
  unfold countActive
  rw [foldl_count_eq_filter_length, zero_add]
  cases n with
  | zero =>
    have hempty : items = [] := List.eq_nil_of_length_eq_zero hitems
    subst hempty; simp
  | succ n' =>
    let f : Fin (n' + 1) → Item4 := fun l => ((a l, b l), ((r l).val, (q l).val))
    have hmap : items = (List.range (n' + 1)).map (fun i =>
        if h : i < n' + 1 then f ⟨i, h⟩ else f ⟨0, by omega⟩) := by
      apply List.ext_getElem
      · simp [hitems]
      · intro i hi1 hi2
        have hilt : i < n' + 1 := by omega
        simp only [List.getElem_map, List.getElem_range, dif_pos hilt, f]
        exact hget ⟨i, hilt⟩
    rw [hmap, list_filter_map_range_card (n' + 1) (by omega) f]
    congr 1
    ext l
    simp [f]

lemma rank_fin_of_strict {n : ℕ} (lt : Fin n → Fin n → Bool)
    (hirr : ∀ i, lt i i = false)
    (htr : ∀ i j k, lt i j = true → lt j k = true → lt i k = true)
    (htrich : ∀ i j, i ≠ j → lt i j = true ∨ lt j i = true) :
    let rk : Fin n → ℕ := fun i => (Finset.univ.filter fun j => lt j i = true).card
    (∀ i, rk i < n) ∧
    (∀ i j, lt i j = true → rk i < rk j) ∧
    (∀ i j, rk i = rk j → i = j) ∧
    (∀ i j, rk i ≤ rk j → i = j ∨ lt i j = true) := by
  intro rk
  have hlt_n : ∀ i, rk i < n := by
    intro i
    have hss : Finset.univ.filter (fun j => lt j i = true) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hmem : i ∈ Finset.univ.filter (fun j => lt j i = true) := by rw [heq]; exact Finset.mem_univ i
      rw [Finset.mem_filter] at hmem
      rw [hirr i] at hmem
      exact Bool.false_ne_true hmem.2
    have hcard := Finset.card_lt_card hss
    simpa [rk] using hcard
  have hmono : ∀ i j, lt i j = true → rk i < rk j := by
    intro i j hij
    have hss : Finset.univ.filter (fun l => lt l i = true) ⊂ Finset.univ.filter (fun l => lt l j = true) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro l hl
        rw [Finset.mem_filter] at hl ⊢
        exact ⟨Finset.mem_univ l, htr l i j hl.2 hij⟩
      · intro heq
        have hmem : i ∈ Finset.univ.filter (fun l => lt l j = true) := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, hij⟩
        rw [← heq, Finset.mem_filter] at hmem
        rw [hirr i] at hmem
        exact Bool.false_ne_true hmem.2
    exact Finset.card_lt_card hss
  have hinj : ∀ i j, rk i = rk j → i = j := by
    intro i j heq
    by_contra hne
    rcases htrich i j hne with h1 | h2
    · have := hmono i j h1; omega
    · have := hmono j i h2; omega
  have hle : ∀ i j, rk i ≤ rk j → i = j ∨ lt i j = true := by
    intro i j hle
    by_cases hij : i = j
    · exact Or.inl hij
    · rcases htrich i j hij with h1 | h2
      · exact Or.inr h1
      · have := hmono j i h2; omega
  exact ⟨hlt_n, hmono, hinj, hle⟩

theorem solveAligned_correct (g : Instance)
    (good : ∀ p ∈ g.2, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1.den = 1 ∧ p.2.den = 1)
    (size : 2 * g.1 ≤ g.2.length)
    (r q : Fin g.2.length → Fin g.2.length) (D : ℕ → ℕ → ℚ)
    (ri : Function.Injective r) (qi : Function.Injective q)
    (ord :
      (((∀ i j, r i ≤ r j → (g.2.get j).2 ≤ (g.2.get i).2 ∧
          (g.2.get j).1 + (g.2.get j).2 ≤ (g.2.get i).1 + (g.2.get i).2) ∧
        (∀ i j, q i ≤ q j → (g.2.get j).1 ≤ (g.2.get i).1)) ∨
       ((∀ i j, r i ≤ r j → (g.2.get j).1 ≤ (g.2.get i).1 ∧
          (g.2.get j).2 + (g.2.get j).1 ≤ (g.2.get i).2 + (g.2.get i).1) ∧
        (∀ i j, q i ≤ q j → (g.2.get j).2 ≤ (g.2.get i).2))))
    (recu : ∀ u ≤ g.2.length, ∀ v ≤ g.2.length,
      let s := Finset.univ.filter fun l : Fin g.2.length => u ≤ (r l).val ∧ v ≤ (q l).val
      let t := s.card + 2 * g.1 - g.2.length
      (t = 0 → D u v = 0) ∧
      (0 < t → ∀ i ∈ s, ∀ j ∈ s, (∀ l ∈ s, r i ≤ r l ∧ q j ≤ q l) →
        D u v = if Even t then max ((g.2.get i).1 + D ((r i).val + 1) v) ((g.2.get j).1 + D u ((q j).val + 1))
          else min (D ((r i).val + 1) v - (g.2.get i).2) (D u ((q j).val + 1) - (g.2.get j).2))) :
    solveAligned g = D 0 0 := by
  let n := g.2.length
  let k := g.1
  let a : Fin n → ℚ := fun i => (g.2.get i).1
  let b : Fin n → ℚ := fun i => (g.2.get i).2
  have hD0 : D 0 0 = value a b (2 * k) Finset.univ := by
    have hiff := (OMA.R_mo_423115_R1_H2_R2.table_iff a b k size r q D ri qi ord).mp recu 0 (by omega) 0 (by omega)
    simpa [a, b, k, n] using hiff
  -- Handle n = 0 separately so Fin n indexing is clean.
  cases hn : n with
  | zero =>
    have hnil : g.2 = [] := List.eq_nil_of_length_eq_zero hn
    have hg1 : g.1 = 0 := by
      have hsz : 2 * g.1 ≤ 0 := by rw [hnil] at size; exact size
      omega
    have hval0 : value a b (2 * k) Finset.univ = 0 := by
      change value a b (2 * g.1) Finset.univ = 0
      rw [hg1]; simp [value]
    rw [hD0, hval0]
    unfold solveAligned
    simp [extractInt, buildItems, indexed, buildTable, buildRow, evalCell, countActive, hnil, hg1]
  | succ n' =>
    have hn_pos : 0 < n := by omega
    let xs := extractInt g
    have hxs_len : xs.length = n := by simp [xs, extractInt, n]
    let aZ : Fin n → ℤ := fun i => (g.2.get i).1.num
    let bZ : Fin n → ℤ := fun i => (g.2.get i).2.num
    have ha_cast : ∀ i : Fin n, (aZ i : ℚ) = a i := by
      intro i
      have hmem : g.2.get i ∈ g.2 := List.get_mem g.2 i
      exact rat_int_cast_num (good _ hmem).2.2.1
    have hb_cast : ∀ i : Fin n, (bZ i : ℚ) = b i := by
      intro i
      have hmem : g.2.get i ∈ g.2 := List.get_mem g.2 i
      exact rat_int_cast_num (good _ hmem).2.2.2
    have hxs_get : ∀ i : Fin n, xs[i.val]'(by omega) = (aZ i, bZ i) := by
      intro i
      simp [xs, extractInt, aZ, bZ]
    let useA := hasBInv xs
    let idx := indexed xs
    let items := buildItems xs
    let fIdx : Fin n → (ℤ × ℤ) × ℕ := fun i => ((aZ i, bZ i), i.val)
    have hidx_map : idx = (List.range n).map (fun i =>
        if h : i < n then fIdx ⟨i, h⟩ else fIdx ⟨0, hn_pos⟩) := by
      apply List.ext_getElem
      · simp [idx, indexed, hxs_len]
      · intro i hi1 hi2
        have hilt : i < n := by simp at hi2; exact hi2
        have hilt' : i < xs.length := by omega
        simp only [idx, indexed, List.getElem_map, List.getElem_range, dif_pos hilt,
          List.getElem?_eq_getElem hilt', Option.getD_some, fIdx]
        rw [hxs_get ⟨i, hilt⟩]
    let ltR' : Fin n → Fin n → Bool := fun i j => ltR useA (fIdx i) (fIdx j)
    let ltQ' : Fin n → Fin n → Bool := fun i j => ltQ useA (fIdx i) (fIdx j)
    obtain ⟨hr_lt, _, hr_inj', hr_le⟩ := rank_fin_of_strict ltR'
      (fun i => ltR_irrefl useA (fIdx i))
      (fun i j l => ltR_trans useA (fIdx i) (fIdx j) (fIdx l))
      (fun i j hne => ltR_trich useA (fIdx i) (fIdx j) (fun h => hne (Fin.ext h)))
    obtain ⟨hq_lt, _, hq_inj', hq_le⟩ := rank_fin_of_strict ltQ'
      (fun i => ltQ_irrefl useA (fIdx i))
      (fun i j l => ltQ_trans useA (fIdx i) (fIdx j) (fIdx l))
      (fun i j hne => ltQ_trich useA (fIdx i) (fIdx j) (fun h => hne (Fin.ext h)))
    let r0 : Fin n → Fin n := fun i => ⟨(Finset.univ.filter fun j => ltR' j i = true).card, hr_lt i⟩
    let q0 : Fin n → Fin n := fun i => ⟨(Finset.univ.filter fun j => ltQ' j i = true).card, hq_lt i⟩
    have hr0_inj : Function.Injective r0 := fun i j h => hr_inj' i j (congrArg Fin.val h)
    have hq0_inj : Function.Injective q0 := fun i j h => hq_inj' i j (congrArg Fin.val h)
    have hcntR : ∀ i : Fin n, countLt ltR useA idx (fIdx i) = (r0 i).val := by
      intro i
      unfold countLt
      rw [foldl_count_eq_filter_length, zero_add, hidx_map, list_filter_map_range_card n hn_pos]
    have hcntQ : ∀ i : Fin n, countLt ltQ useA idx (fIdx i) = (q0 i).val := by
      intro i
      unfold countLt
      rw [foldl_count_eq_filter_length, zero_add, hidx_map, list_filter_map_range_card n hn_pos]
    have hitems_len : items.length = n := by
      rw [buildItems_length, hxs_len]
    have hitems_get : ∀ i : Fin n, items[i.val]'(by omega) = ((aZ i, bZ i), ((r0 i).val, (q0 i).val)) := by
      intro i
      have hidx_len : idx.length = n := by simp [idx, indexed, hxs_len]
      have hidx_get : idx[i.val]'(by omega) = fIdx i := by
        have hilt' : i.val < xs.length := by omega
        simp only [idx, indexed, List.getElem_map, List.getElem_range,
          List.getElem?_eq_getElem hilt', Option.getD_some, fIdx]
        rw [hxs_get i]
      have hmlen : (idx.map fun p => (p.1, (countLt ltR useA idx p, countLt ltQ useA idx p))).length = n := by
        simp [hidx_len]
      change (idx.map fun p => (p.1, (countLt ltR useA idx p, countLt ltQ useA idx p)))[i.val]'(by omega) = _
      rw [List.getElem_map, hidx_get]
      simp only [fIdx, hcntR i, hcntQ i]
    -- Show (r0, q0) satisfies the aligned ordering hypothesis!
    have hord0 :
        (((∀ i j, r0 i ≤ r0 j → b j ≤ b i ∧ a j + b j ≤ a i + b i) ∧
          (∀ i j, q0 i ≤ q0 j → a j ≤ a i)) ∨
         ((∀ i j, r0 i ≤ r0 j → a j ≤ a i ∧ b j + a j ≤ b i + a i) ∧
          (∀ i j, q0 i ≤ q0 j → b j ≤ b i))) := by
      by_cases hinv : useA = true
      · -- Case 2: B has an inversion, so ord must be Case 2 (A-aligned).
        have hBinv : ∃ i j : Fin n, b i < b j ∧ a j + b j < a i + b i := by
          have h1 := (hasBInv_eq_true_iff xs).mp hinv
          rcases h1 with ⟨p, hp, q', hq', h1, h2⟩
          rw [List.mem_iff_getElem] at hp hq'
          rcases hp with ⟨ip, hip, hpeq⟩
          rcases hq' with ⟨iq, hiq, hqeq⟩
          have hip' : ip < n := by omega
          have hiq' : iq < n := by omega
          refine ⟨⟨ip, hip'⟩, ⟨iq, hiq'⟩, ?_, ?_⟩
          · have hgp := hxs_get ⟨ip, hip'⟩
            have hgq := hxs_get ⟨iq, hiq'⟩
            rw [hpeq] at hgp; rw [hqeq] at hgq
            rw [hgp, hgq] at h1
            rw [← hb_cast ⟨ip, hip'⟩, ← hb_cast ⟨iq, hiq'⟩]
            exact_mod_cast h1
          · have hgp := hxs_get ⟨ip, hip'⟩
            have hgq := hxs_get ⟨iq, hiq'⟩
            rw [hpeq] at hgp; rw [hqeq] at hgq
            rw [hgp, hgq] at h2
            rw [← ha_cast ⟨ip, hip'⟩, ← hb_cast ⟨ip, hip'⟩,
                ← ha_cast ⟨iq, hiq'⟩, ← hb_cast ⟨iq, hiq'⟩]
            exact_mod_cast h2
        have hAalign : ∀ i j : Fin n, ¬ (a i < a j ∧ b j + a j < b i + a i) := by
          rcases ord with ⟨hr1, _⟩ | ⟨hr2, _⟩
          · rcases hBinv with ⟨i, j, h1, h2⟩
            rcases le_total (r i) (r j) with hle | hle
            · have := hr1 i j hle; linarith
            · have := hr1 j i hle; linarith
          · intro i j ⟨h1, h2⟩
            rcases le_total (r i) (r j) with hle | hle
            · have := hr2 i j hle; linarith
            · have := hr2 j i hle; linarith
        right
        refine ⟨?_, ?_⟩
        · intro i j hle
          rcases hr_le i j hle with rfl | hlt
          · exact ⟨le_rfl, le_rfl⟩
          · change ltR useA (fIdx i) (fIdx j) = true at hlt
            rw [hinv] at hlt
            simp only [ltR, fIdx, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hlt
            have hltQ : a j < a i ∨ (a i = a j ∧ (a j + b j < a i + b i ∨ a i + b i = a j + b j)) := by
              rcases hlt with h1 | ⟨h1, h2 | ⟨h2, _⟩⟩
              · left; rw [← ha_cast j, ← ha_cast i]; exact_mod_cast h1
              · right; refine ⟨by rw [← ha_cast i, ← ha_cast j]; exact_mod_cast h1,
                  Or.inl (by rw [← ha_cast i, ← hb_cast i, ← ha_cast j, ← hb_cast j]; exact_mod_cast h2)⟩
              · right; refine ⟨by rw [← ha_cast i, ← ha_cast j]; exact_mod_cast h1,
                  Or.inr (by rw [← ha_cast i, ← hb_cast i, ← ha_cast j, ← hb_cast j]; exact_mod_cast h2)⟩
            rcases hltQ with h1 | ⟨h1, h2 | h2⟩
            · refine ⟨h1.le, ?_⟩
              by_contra hgt
              push Not at hgt
              exact hAalign j i ⟨h1, hgt⟩
            · exact ⟨h1.ge, by linarith⟩
            · exact ⟨h1.ge, by linarith⟩
        · intro i j hle
          rcases hq_le i j hle with rfl | hlt
          · exact le_rfl
          · change ltQ useA (fIdx i) (fIdx j) = true at hlt
            rw [hinv] at hlt
            simp only [ltQ, fIdx, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hlt
            rcases hlt with h1 | ⟨h1, _⟩
            · rw [← hb_cast j, ← hb_cast i]; exact_mod_cast h1.le
            · rw [← hb_cast j, ← hb_cast i]; exact_mod_cast h1.ge
      · -- Case 1: B has no inversion, so useA = false and B-aligned holds!
        have huseF : useA = false := Bool.eq_false_iff.mpr hinv
        have hBalign : ∀ i j : Fin n, ¬ (b i < b j ∧ a j + b j < a i + b i) := by
          intro i j ⟨h1, h2⟩
          apply hinv
          rw [show useA = hasBInv xs from rfl, hasBInv_eq_true_iff]
          refine ⟨(aZ i, bZ i), ?_, (aZ j, bZ j), ?_, ?_, ?_⟩
          · rw [← hxs_get i]; exact List.getElem_mem _
          · rw [← hxs_get j]; exact List.getElem_mem _
          · rw [← hb_cast i, ← hb_cast j] at h1; exact_mod_cast h1
          · rw [← ha_cast i, ← hb_cast i, ← ha_cast j, ← hb_cast j] at h2; exact_mod_cast h2
        left
        refine ⟨?_, ?_⟩
        · intro i j hle
          rcases hr_le i j hle with rfl | hlt
          · exact ⟨le_rfl, le_rfl⟩
          · change ltR useA (fIdx i) (fIdx j) = true at hlt
            rw [huseF] at hlt
            simp only [ltR, fIdx, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hlt
            have hltQ : b j < b i ∨ (b i = b j ∧ (a j + b j < a i + b i ∨ a i + b i = a j + b j)) := by
              rcases hlt with h1 | ⟨h1, h2 | ⟨h2, _⟩⟩
              · left; rw [← hb_cast j, ← hb_cast i]; exact_mod_cast h1
              · right; refine ⟨by rw [← hb_cast i, ← hb_cast j]; exact_mod_cast h1,
                  Or.inl (by rw [← ha_cast i, ← hb_cast i, ← ha_cast j, ← hb_cast j]; exact_mod_cast h2)⟩
              · right; refine ⟨by rw [← hb_cast i, ← hb_cast j]; exact_mod_cast h1,
                  Or.inr (by rw [← ha_cast i, ← hb_cast i, ← ha_cast j, ← hb_cast j]; exact_mod_cast h2)⟩
            rcases hltQ with h1 | ⟨h1, h2 | h2⟩
            · refine ⟨h1.le, ?_⟩
              by_contra hgt
              push Not at hgt
              exact hBalign j i ⟨h1, hgt⟩
            · exact ⟨h1.ge, h2.le⟩
            · exact ⟨h1.ge, h2.ge⟩
        · intro i j hle
          rcases hq_le i j hle with rfl | hlt
          · exact le_rfl
          · change ltQ useA (fIdx i) (fIdx j) = true at hlt
            rw [huseF] at hlt
            simp only [ltQ, fIdx, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hlt
            rcases hlt with h1 | ⟨h1, _⟩
            · rw [← ha_cast j, ← ha_cast i]; exact_mod_cast h1.le
            · rw [← ha_cast j, ← ha_cast i]; exact_mod_cast h1.ge
    -- Now show D0 satisfies the DP recurrence for (r0, q0)!
    let ctx : DPCtx := ((n, k), items)
    let dvs := List.range (n + 1)
    let tbl := buildTable ctx dvs dvs
    let D0Z : ℕ → ℕ → ℤ := fun u v => (tbl[n - u]?.getD [])[n - v]?.getD 0
    let D0 : ℕ → ℕ → ℚ := fun u v => (D0Z u v : ℚ)
    have hD0_recu : ∀ u ≤ n, ∀ v ≤ n,
        let s := Finset.univ.filter fun l : Fin n => u ≤ (r0 l).val ∧ v ≤ (q0 l).val
        let t := s.card + 2 * k - n
        (t = 0 → D0 u v = 0) ∧
        (0 < t → ∀ i ∈ s, ∀ j ∈ s, (∀ l ∈ s, r0 i ≤ r0 l ∧ q0 j ≤ q0 l) →
          D0 u v = if Even t then max (a i + D0 ((r0 i).val + 1) v) (a j + D0 u ((q0 j).val + 1))
            else min (D0 ((r0 i).val + 1) v - b i) (D0 u ((q0 j).val + 1) - b j)) := by
      intro u hu v hv s t
      set du := n - u
      set dv := n - v
      have hdu : du < n + 1 := by omega
      have hdv : dv < n + 1 := by omega
      have hnu : n - du = u := by omega
      have hnv : n - dv = v := by omega
      have hcell : D0Z u v =
          evalCell ctx (buildTable ctx dvs (List.range du))
            (buildRow ctx (buildTable ctx dvs (List.range du)) du (List.range dv)) du dv := by
        dsimp only [D0Z]
        rw [show n - u = du from rfl, show n - v = dv from rfl]
        rw [(buildTable_getElem ctx dvs (n + 1)).2 du hdu]
        exact (buildRow_getElem ctx (buildTable ctx dvs (List.range du)) du (n + 1) (n + 1) le_rfl).2 dv hdv
      have hcnt : countActive items u v = s.card :=
        countActive_spec items hitems_len r0 q0 aZ bZ hitems_get u v
      constructor
      · intro ht0
        have ht0' : s.card + 2 * k - n = 0 := ht0
        dsimp only [D0]
        rw [hcell]
        unfold evalCell
        dsimp only [ctx]
        rw [hnu, hnv, hcnt, ht0']
        simp
      · intro htpos i hi j hj hheads
        have hi' : u ≤ (r0 i).val ∧ v ≤ (q0 i).val := (Finset.mem_filter.mp hi).2
        have hj' : u ≤ (r0 j).val ∧ v ≤ (q0 j).val := (Finset.mem_filter.mp hj).2
        have hminR : findMinR n u v items = ((r0 i).val, (aZ i, bZ i)) :=
          foldl_minR_spec items hitems_len r0 q0 aZ bZ hr0_inj hitems_get u v i hi'
            (fun l hlu hlv => (hheads l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlu, hlv⟩)).1)
        have hminQ : findMinQ n u v items = ((q0 j).val, (aZ j, bZ j)) :=
          foldl_minQ_spec items hitems_len r0 q0 aZ bZ hq0_inj hitems_get u v j hj'
            (fun l hlu hlv => (hheads l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlu, hlv⟩)).2)
        have hdu_lt : n - ((r0 i).val + 1) < du := by omega
        have hdv_lt : n - ((q0 j).val + 1) < dv := by omega
        have hrowR : (buildTable ctx dvs (List.range du))[n - ((r0 i).val + 1)]?.getD [] =
            tbl[n - ((r0 i).val + 1)]?.getD [] :=
          buildTable_prefix_eq ctx dvs du (n + 1) (by omega) _ hdu_lt
        have hdQ_eq : (buildRow ctx (buildTable ctx dvs (List.range du)) du (List.range dv))[n - ((q0 j).val + 1)]?.getD 0 =
            (tbl[du]?.getD [])[n - ((q0 j).val + 1)]?.getD 0 := by
          rw [(buildTable_getElem ctx dvs (n + 1)).2 du hdu]
          exact buildRow_prefix_eq ctx (buildTable ctx dvs (List.range du)) du dv (n + 1) (by omega) _ hdv_lt
        have htne : ¬ (s.card + 2 * k - n = 0) := by omega
        dsimp only [D0]
        rw [hcell]
        unfold evalCell
        dsimp only [ctx]
        rw [hnu, hnv, hcnt, if_neg (by simp [htne]), hminR, hminQ, hrowR, hdQ_eq]
        dsimp only
        have hev_iff : (decide ((s.card + 2 * k - n) % 2 = 0) = true) ↔ Even t := by
          rw [decide_eq_true_eq, Nat.even_iff]
        by_cases hev : Even t
        · rw [if_pos (hev_iff.mpr hev), if_pos hev]
          push_cast
          rw [ha_cast i, ha_cast j]
        · rw [if_neg (fun h => hev (hev_iff.mp h)), if_neg hev]
          push_cast
          rw [hb_cast i, hb_cast j]
    have hD0_val := (OMA.R_mo_423115_R1_H2_R2.table_iff a b k size r0 q0 D0 hr0_inj hq0_inj hord0).mp hD0_recu 0 (by omega) 0 (by omega)
    have hD0_0 : D0 0 0 = value a b (2 * k) Finset.univ := by
      simpa [a, b, k, n] using hD0_val
    have hsolve_eq : solveAligned g = D0 0 0 := by
      unfold solveAligned
      change (((buildTable ((xs.length, g.1), buildItems xs) (List.range (xs.length + 1)) (List.range (xs.length + 1)))[xs.length]?.getD [])[xs.length]?.getD 0 : ℚ) =
        (((tbl[n - 0]?.getD [])[n - 0]?.getD 0) : ℚ)
      simp only [Nat.sub_zero, tbl, ctx, dvs, items, hxs_len, k]
    rw [hsolve_eq, hD0_0, hD0]

end AlignedDP

theorem OMA.solution : OMA.R_mo_423115_R1_H2_R2.H1 := by
  refine ⟨AlignedDP.solveAligned, ?_, ?_⟩
  · rw [AlignedDP.encode_instance_eq, AlignedDP.encode_rat_eq]
    exact AlignedDP.isPolyTime_solveAligned
  · intro g good size n k a b r q D ri qi ord recu
    exact AlignedDP.solveAligned_correct g good size r q D ri qi ord recu

