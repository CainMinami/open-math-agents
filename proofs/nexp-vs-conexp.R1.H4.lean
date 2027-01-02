import OMAReductions.R_nexp_vs_conexp_R1
import Mathlib

/-!
Positive Projection with Excluded Word and Third-Language Query in NEXP

Proves `OMA.R_nexp_vs_conexp_R1.H4`:
For any `L, R, G ∈ NEXP` and polynomials `p, q`, constructs a finite-alphabet
`FinTM2` verifier establishing membership in `NEXP` of the projection language
with one excluded word `x ∉ s` and a polynomially bounded query to `G`.
-/

-- Credit: @fullstackzach

/-! ## Part 1: Finite-Alphabet Polynomial-Time TM2 Library -/
-- PolyTime TM2 library: Formal Conjectures, Robert Thomas Collins (MIT), and @istamenkovic
-- Adapted here to carry `∀ k, Finite (m.tm.Γ k)` through every combinator.

namespace OMA.NEXP_H4.PT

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

end OMA.NEXP_H4.PT

/-! ## Part 3: Bridge from `IsPolyTime` to `PolyTimeBool` + Extra Combinators -/

namespace OMA.NEXP_H4.PolyBridge

open Computability Turing StateTransition OMA.NEXP_H4.PT
open OMA.NEXP_H4.PT.BitstringEncoding
open OMA.NEXP_H4.PT.ComplexityTheory
open OMA.NEXP_H4.PT.PolyTimeLib
open OMA.NEXP_H4.PT.PolyTimeRatLib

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

end OMA.NEXP_H4.PolyBridge

/-! ## Part 2: `IsPolyTime` Helpers, Self-Delimiting Pairing, Binary Numbers, and Strict Sorting -/

namespace OMA.NEXP_H4.Helpers

open OMA.S_nexp_vs_conexp
open OMA.NEXP_H4.PT (BitstringEncoding)
open OMA.NEXP_H4.PT.BitstringEncoding
open OMA.NEXP_H4.PT.ComplexityTheory
open OMA.NEXP_H4.PT.PolyTimeLib
open OMA.NEXP_H4.PT.PolyTimeRatLib
open OMA.NEXP_H4.PolyBridge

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

lemma bitEncode_nat_le (n : ℕ) : (bitEncode n).length ≤ n := by
  change (Computability.encodeNat n).length ≤ n
  exact encodeNat_length_le_of_lt_two_pow n n Nat.lt_two_pow_self

lemma bitEncode_nat_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) : (bitEncode n).length ≤ k := by
  change (Computability.encodeNat n).length ≤ k
  exact encodeNat_length_le_of_lt_two_pow n k h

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

def listAll (xs : List Bool) : Bool :=
  xs.foldl (fun acc b => acc && b) true

lemma listAll_foldl_eq (xs : List Bool) (init : Bool) :
    xs.foldl (fun acc b => acc && b) init = (init && xs.all id) := by
  induction xs generalizing init with
  | nil => simp
  | cons b xs ih =>
    simp only [List.foldl_cons, List.all_cons, id_eq, ih, Bool.and_assoc]

lemma listAll_eq_true (xs : List Bool) : listAll xs = true ↔ ∀ b ∈ xs, b = true := by
  simp only [listAll, listAll_foldl_eq, Bool.true_and, List.all_eq_true, id_eq]

lemma isPolyTime_listAll : IsPolyTime listAll := by
  have hstep : IsPolyTime (fun q : (Bool × Bool) × Bool => q.1.2 && q.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_and
  have hfold := isPolyTime_foldlCtx (init := fun _ : Bool => true) (isPolyTime_const true) hstep
    (Polynomial.C 1) (by
      intro a done rem
      simp only [bitEncode_bool_len, Polynomial.eval_C, le_refl])
  exact combineP (isPolyTime_const false) isPolyTime_id hfold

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

lemma isPolyTime_eqListListNat :
    IsPolyTime (fun p : List (List ℕ) × List (List ℕ) => decide (p.1 = p.2)) :=
  isPolyTime_listEq [] isPolyTime_eqListNat

/-- Replace element at index `idx` in `xs` with `v`. -/
def listSet {α : Type} (xs : List α) (idx : ℕ) (v : α) : List α :=
  (xs.zipIdx).map (fun q => if decide (q.2 = idx) then v else q.1)

lemma listSet_length {α : Type} (xs : List α) (idx : ℕ) (v : α) :
    (listSet xs idx v).length = xs.length := by
  simp [listSet]

lemma listSet_getElem {α : Type} (xs : List α) (idx : ℕ) (v : α) (j : ℕ) (hj : j < xs.length) :
    (listSet xs idx v)[j]'(by rw [listSet_length]; exact hj) = if j = idx then v else xs[j] := by
  simp only [listSet, List.getElem_map, List.getElem_zipIdx, zero_add, decide_eq_true_eq]

lemma isPolyTime_listSet {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : (List α × ℕ) × α => listSet p.1.1 p.1.2 p.2) := by
  have hZ : IsPolyTime (fun p : (List α × ℕ) × α => p.1.1.zipIdx) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_zipIdx
  exact isPolyTime_mapCtx hZ
    (isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_eqNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (isPolyTime_comp isPolyTime_snd isPolyTime_fst))

/-- Any function `ℕ → β` that is constant for `n ≥ N` is polynomial-time. -/
lemma isPolyTime_finTable {β : Type} [BitstringEncoding β] (N : ℕ) (d : β) (f : ℕ → β)
    (hf : ∀ n ≥ N, f n = d) : IsPolyTime f := by
  induction N generalizing f with
  | zero =>
    have heq : f = fun _ => d := funext fun n => hf n (Nat.zero_le n)
    rw [heq]; exact isPolyTime_const d
  | succ N ih =>
    let f' : ℕ → β := fun n => if n = N then d else f n
    have hf' : IsPolyTime f' := ih f' (fun n hn => by
      by_cases h : n = N
      · simp [f', h]
      · simp only [f', h, ↓reduceIte]; exact hf n (by omega))
    have heq : f = fun n => if decide (n = N) then f N else f' n := by
      funext n
      by_cases h : n = N
      · simp [h]
      · simp [f', h]
    rw [heq]
    exact isPolyTime_ite (combineP isPolyTime_id (isPolyTime_const N) isPolyTime_eqNat)
      (isPolyTime_const (f N)) hf'

/-- Any function `ℕ × ℕ → β` that is constant outside `n₁ < N₁` and `n₂ < N₂` is polynomial-time. -/
lemma isPolyTime_finTable2 {β : Type} [BitstringEncoding β] (N₁ N₂ : ℕ) (d : β) (f : ℕ × ℕ → β)
    (hf : ∀ n₁ n₂, (N₁ ≤ n₁ ∨ N₂ ≤ n₂) → f (n₁, n₂) = d) : IsPolyTime f := by
  induction N₁ generalizing f with
  | zero =>
    have heq : f = fun _ => d := funext fun ⟨n₁, n₂⟩ => hf n₁ n₂ (Or.inl (Nat.zero_le n₁))
    rw [heq]; exact isPolyTime_const d
  | succ N₁ ih =>
    let row : ℕ → β := fun n₂ => f (N₁, n₂)
    have hrow : IsPolyTime row := isPolyTime_finTable N₂ d row (fun n₂ hn₂ => hf N₁ n₂ (Or.inr hn₂))
    let f' : ℕ × ℕ → β := fun p => if p.1 = N₁ then d else f p
    have hf' : IsPolyTime f' := ih f' (fun n₁ n₂ h => by
      by_cases h1 : n₁ = N₁
      · simp [f', h1]
      · simp only [f', h1, ↓reduceIte]
        rcases h with h | h
        · exact hf n₁ n₂ (Or.inl (by omega))
        · exact hf n₁ n₂ (Or.inr h))
    have heq : f = fun p => if decide (p.1 = N₁) then row p.2 else f' p := by
      funext ⟨n₁, n₂⟩
      by_cases h : n₁ = N₁
      · simp [row, h]
      · simp [f', h]
    rw [heq]
    exact isPolyTime_ite (combineP isPolyTime_fst (isPolyTime_const N₁) isPolyTime_eqNat)
      (isPolyTime_comp isPolyTime_snd hrow) hf'

lemma isPolyTime_powConst (k : ℕ) : IsPolyTime (fun n : ℕ => n ^ k) := by
  induction k with
  | zero => exact isPolyTime_const 1
  | succ k ih =>
    have heq : (fun n : ℕ => n ^ (k + 1)) = fun n => n ^ k * n := funext fun n => pow_succ n k
    rw [heq]; exact combineP ih isPolyTime_id isPolyTime_mulNat

lemma isPolyTime_evalPoly (P : Polynomial ℕ) : IsPolyTime (fun n : ℕ => P.eval n) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have heq : (fun n : ℕ => (p + q).eval n) = fun n => p.eval n + q.eval n :=
      funext fun n => Polynomial.eval_add
    rw [heq]; exact combineP ihp ihq isPolyTime_addNat
  | monomial k a =>
    have heq : (fun n : ℕ => (Polynomial.monomial k a).eval n) = fun n => a * n ^ k :=
      funext fun n => Polynomial.eval_monomial
    rw [heq]; exact combineP (isPolyTime_const a) (isPolyTime_powConst k) isPolyTime_mulNat

lemma isPolyTime_natPair : IsPolyTime (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := by
  have heq : (fun p : ℕ × ℕ => Nat.pair p.1 p.2) =
      fun p => if decide (p.1 < p.2) then p.2 * p.2 + p.1 else p.1 * p.1 + p.1 + p.2 := by
    funext ⟨a, b⟩; simp [Nat.pair]
  rw [heq]
  exact isPolyTime_ite
    (combineP isPolyTime_fst isPolyTime_snd isPolyTime_ltNat)
    (combineP (combineP isPolyTime_snd isPolyTime_snd isPolyTime_mulNat) isPolyTime_fst isPolyTime_addNat)
    (combineP (combineP (combineP isPolyTime_fst isPolyTime_fst isPolyTime_mulNat) isPolyTime_fst isPolyTime_addNat)
      isPolyTime_snd isPolyTime_addNat)

/-! ### Unary `log2` and `leTwoPow` -/

lemma foldl_const_elem_eq {α β γ : Type} (step : γ → γ) (xs : List α) (ys : List β)
    (hlen : xs.length = ys.length) (init : γ) :
    xs.foldl (fun st _ => step st) init = ys.foldl (fun st _ => step st) init := by
  induction xs generalizing ys init with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons _ xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons _ ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact ih ys hlen (step init)

def log2Step (k : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if decide (2 * st.2 ≤ k) then (st.1 + 1, 2 * st.2) else st

def log2Unary (u : List Bool) : ℕ :=
  (u.foldl (fun st _ => log2Step u.length st) (0, 1)).1

lemma log2Unary_eq (u : List Bool) : log2Unary u = Nat.log 2 u.length := by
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

lemma isPolyTime_log2Unary : IsPolyTime (fun u : List Bool => Nat.log 2 u.length) := by
  have heq : (fun u : List Bool => Nat.log 2 u.length) = log2Unary := funext (fun u => (log2Unary_eq u).symm)
  rw [heq]
  let Q := (List Bool × (ℕ × ℕ)) × Bool
  have hStep : IsPolyTime (fun q : Q => log2Step q.1.1.length q.1.2) :=
    isPolyTime_ite
      (combineP (combineP (isPolyTime_const 2) (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_mulNat)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_listLength) isPolyTime_leNat)
      (isPolyTime_pair
        (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst) (isPolyTime_const 1) isPolyTime_addNat)
        (combineP (isPolyTime_const 2) (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_mulNat))
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  let Pbound : Polynomial ℕ := Polynomial.C 10 * (Polynomial.X + Polynomial.C 2)
  have hBound : ∀ (u : List Bool) (done rem : List Bool),
      (bitEncode (done.foldl (fun st _ => log2Step u.length st) (0, 1))).length ≤
        Pbound.eval (bitEncode (u, done ++ rem)).length := by
    intro u done rem
    have hInv : ∀ (d : List Bool),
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
      rw [bitEncode_pair_len, bitEncode_listBool_len, bitEncode_listBool_len, List.length_append]; omega
    have h1 := le_trans (bitEncode_nat_le st.1) hI.1
    have h2 := le_trans (bitEncode_nat_le st.2) hI.2
    have hbit : (bitEncode st).length = 2 * (bitEncode st.1).length + 1 + (bitEncode st.2).length :=
      bitEncode_pair_len st.1 st.2
    have hev : Pbound.eval (bitEncode (u, done ++ rem)).length =
        10 * ((bitEncode (u, done ++ rem)).length + 2) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (u, done ++ rem)).length
    rw [hbit, hev]; omega
  have hFold := isPolyTime_foldlCtx (isPolyTime_const (0, 1)) hStep Pbound hBound
  exact isPolyTime_comp (f := fun u : List Bool => u.foldl (fun st _ => log2Step u.length st) (0, 1))
    (g := Prod.fst) (combineP isPolyTime_id isPolyTime_id hFold) isPolyTime_fst

/-- Checks `xs.length ≤ 2 ^ e` in polynomial time in `(xs, e)`. -/
def leTwoPow (xs : List Bool) (e : ℕ) : Bool :=
  decide (xs.length ≤ 1) || decide (Nat.log 2 xs.tail.length < e)

lemma leTwoPow_eq_true (xs : List Bool) (e : ℕ) : leTwoPow xs e = true ↔ xs.length ≤ 2 ^ e := by
  unfold leTwoPow
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.length_tail]
  by_cases h1 : xs.length ≤ 1
  · have h2 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    constructor <;> intro _ <;> omega
  · have hpos : xs.length - 1 ≠ 0 := by omega
    constructor
    · rintro (h | h)
      · exact absurd h h1
      · have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hpos).mp h
        omega
    · intro hle
      right
      exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hpos).mpr (by omega)

lemma isPolyTime_leTwoPow : IsPolyTime (fun p : List Bool × ℕ => leTwoPow p.1 p.2) :=
  combineP
    (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_listLength) (isPolyTime_const 1) isPolyTime_leNat)
    (combineP (isPolyTime_comp (f := fun p : List Bool × ℕ => p.1.tail)
        (g := fun u : List Bool => Nat.log 2 u.length)
        (isPolyTime_comp isPolyTime_fst isPolyTime_tail) isPolyTime_log2Unary)
      isPolyTime_snd isPolyTime_ltNat)
    isPolyTime_or

/-! ### Self-Delimiting Pairing `pair` / `unpairRaw` and List Packing `packList` / `unpackList` -/

lemma pair_length (x w : List Bool) : (pair x w).length = 2 * x.length + 2 + w.length := by
  unfold pair
  have hfm : (x.flatMap (fun b => [b, b])).length = 2 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih => simp [List.flatMap_cons, ih]; omega
  simp only [List.length_append, hfm, List.length_cons, List.length_nil]

lemma isPolyTime_pairBits : IsPolyTime (fun p : List Bool × List Bool => pair p.1 p.2) := by
  have hdup : IsPolyTime (fun x : List Bool => x.flatMap (fun b => [b, b])) :=
    isPolyTime_flatMapCtx isPolyTime_id
      (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_cons)
  exact combineP
    (combineP (isPolyTime_comp isPolyTime_fst hdup) (isPolyTime_const [false, true]) isPolyTime_append)
    isPolyTime_snd isPolyTime_append

def unpairStep (st : ℕ × List Bool × List Bool) (b : Bool) : ℕ × List Bool × List Bool :=
  if decide (st.1 = 0) then
    if b then (2, st.2.1, st.2.2) else (1, st.2.1, st.2.2)
  else if decide (st.1 = 1) then
    if b then (3, st.2.1, st.2.2) else (0, st.2.1 ++ [false], st.2.2)
  else if decide (st.1 = 2) then
    if b then (0, st.2.1 ++ [true], st.2.2) else (4, [], [])
  else if decide (st.1 = 3) then
    (3, st.2.1, st.2.2 ++ [b])
  else (4, [], [])

def unpairRaw (inp : List Bool) : ℕ × List Bool × List Bool :=
  inp.foldl unpairStep (0, [], [])

lemma unpairRaw_pair (x w : List Bool) : unpairRaw (pair x w) = (3, x, w) := by
  have hx : ∀ (xs acc : List Bool),
      (xs.flatMap (fun b => [b, b])).foldl unpairStep (0, acc, []) = (0, acc ++ xs, []) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons b xs ih =>
      intro acc
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases b
      · have h1 : unpairStep (unpairStep (0, acc, []) false) false = (0, acc ++ [false], []) := rfl
        rw [h1, ih (acc ++ [false]), List.append_assoc, List.singleton_append]
      · have h1 : unpairStep (unpairStep (0, acc, []) true) true = (0, acc ++ [true], []) := rfl
        rw [h1, ih (acc ++ [true]), List.append_assoc, List.singleton_append]
  have hw : ∀ (ws x0 acc : List Bool),
      ws.foldl unpairStep (3, x0, acc) = (3, x0, acc ++ ws) := by
    intro ws
    induction ws with
    | nil => intro x0 acc; simp
    | cons b ws ih =>
      intro x0 acc
      simp only [List.foldl_cons]
      have h1 : unpairStep (3, x0, acc) b = (3, x0, acc ++ [b]) := rfl
      rw [h1, ih x0 (acc ++ [b]), List.append_assoc, List.singleton_append]
  unfold unpairRaw pair
  rw [List.foldl_append, List.foldl_append, hx x [], List.nil_append]
  have hsep : [false, true].foldl unpairStep (0, x, []) = (3, x, []) := rfl
  rw [hsep, hw w x [], List.nil_append]

lemma isPolyTime_unpairRaw : IsPolyTime unpairRaw := by
  let Q := (Bool × (ℕ × List Bool × List Bool)) × Bool
  have qP : IsPolyTime (fun q : Q => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have qX : IsPolyTime (fun q : Q => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have qW : IsPolyTime (fun q : Q => q.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have qB : IsPolyTime (fun q : Q => q.2) := isPolyTime_snd
  have hStep : IsPolyTime (fun q : Q => unpairStep q.1.2 q.2) :=
    isPolyTime_ite (combineP qP (isPolyTime_const 0) isPolyTime_eqNat)
      (isPolyTime_ite qB (isPolyTime_pair (isPolyTime_const 2) (isPolyTime_pair qX qW))
        (isPolyTime_pair (isPolyTime_const 1) (isPolyTime_pair qX qW)))
      (isPolyTime_ite (combineP qP (isPolyTime_const 1) isPolyTime_eqNat)
        (isPolyTime_ite qB (isPolyTime_pair (isPolyTime_const 3) (isPolyTime_pair qX qW))
          (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair (combineP qX (isPolyTime_const [false]) isPolyTime_append) qW)))
        (isPolyTime_ite (combineP qP (isPolyTime_const 2) isPolyTime_eqNat)
          (isPolyTime_ite qB
            (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair (combineP qX (isPolyTime_const [true]) isPolyTime_append) qW))
            (isPolyTime_const (4, [], [])))
          (isPolyTime_ite (combineP qP (isPolyTime_const 3) isPolyTime_eqNat)
            (isPolyTime_pair (isPolyTime_const 3) (isPolyTime_pair qX (combineP qW (isPolyTime_comp qB isPolyTime_singleton) isPolyTime_append)))
            (isPolyTime_const (4, [], [])))))
  let Pbound : Polynomial ℕ := Polynomial.C 12 * (Polynomial.X + Polynomial.C 4)
  have hBound : ∀ (a : Bool) (done rem : List Bool),
      (bitEncode (done.foldl unpairStep (0, [], []))).length ≤
        Pbound.eval (bitEncode (a, done ++ rem)).length := by
    intro a done rem
    have hInv : ∀ d : List Bool,
        let st := d.foldl unpairStep (0, [], [])
        st.1 ≤ 4 ∧ st.2.1.length + st.2.2.length ≤ d.length := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp
      | append_singleton pref b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := pref.foldl unpairStep (0, [], [])
        dsimp only [unpairStep]
        split_ifs <;> simp only [List.length_append, List.length_singleton, List.length_nil] <;> omega
    set st := done.foldl unpairStep (0, [], [])
    have hI := hInv done
    change st.1 ≤ 4 ∧ st.2.1.length + st.2.2.length ≤ done.length at hI
    have hbit : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 + (2 * (3 * st.2.1.length) + 1 + 3 * st.2.2.length) := by
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_len, bitEncode_listBool_len]
    have hst1 := le_trans (bitEncode_nat_le st.1) hI.1
    have hdl : done.length ≤ (bitEncode (a, done ++ rem)).length := by
      rw [bitEncode_pair_len, bitEncode_listBool_len, List.length_append]; omega
    have hev : Pbound.eval (bitEncode (a, done ++ rem)).length =
        12 * ((bitEncode (a, done ++ rem)).length + 4) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (a, done ++ rem)).length
    rw [hbit, hev]; omega
  have hFold := isPolyTime_foldlCtx (init := fun _ : Bool => (0, [], [])) (isPolyTime_const (0, [], [])) hStep Pbound hBound
  exact combineP (isPolyTime_const false) isPolyTime_id hFold

def packList : List (List Bool) → List Bool
  | [] => []
  | a :: rest => pair a (packList rest)

lemma packList_length_le (ls : List (List Bool)) (B : ℕ) (hB : ∀ a ∈ ls, a.length ≤ B) :
    (packList ls).length ≤ ls.length * (2 * B + 2) := by
  induction ls with
  | nil => simp [packList]
  | cons a rest ih =>
    simp only [packList, pair_length, List.length_cons, Nat.succ_mul]
    have ha := hB a (by simp)
    have hrest := ih (fun x hx => hB x (by simp [hx]))
    nlinarith

def unpackListStep (st : ℕ × List Bool × List (List Bool)) (b : Bool) :
    ℕ × List Bool × List (List Bool) :=
  if decide (st.1 = 0) then
    if b then (2, st.2.1, st.2.2) else (1, st.2.1, st.2.2)
  else if decide (st.1 = 1) then
    if b then (0, [], st.2.2 ++ [st.2.1]) else (0, st.2.1 ++ [false], st.2.2)
  else if decide (st.1 = 2) then
    if b then (0, st.2.1 ++ [true], st.2.2) else (4, [], [])
  else (4, [], [])

def unpackList (inp : List Bool) : ℕ × List Bool × List (List Bool) :=
  inp.foldl unpackListStep (0, [], [])

lemma unpackList_packList (ls : List (List Bool)) : unpackList (packList ls) = (0, [], ls) := by
  have hx : ∀ (xs cur : List Bool) (acc : List (List Bool)),
      (xs.flatMap (fun b => [b, b])).foldl unpackListStep (0, cur, acc) = (0, cur ++ xs, acc) := by
    intro xs
    induction xs with
    | nil => intro cur acc; simp
    | cons b xs ih =>
      intro cur acc
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases b
      · have h1 : unpackListStep (unpackListStep (0, cur, acc) false) false = (0, cur ++ [false], acc) := rfl
        rw [h1, ih (cur ++ [false]) acc, List.append_assoc, List.singleton_append]
      · have h1 : unpackListStep (unpackListStep (0, cur, acc) true) true = (0, cur ++ [true], acc) := rfl
        rw [h1, ih (cur ++ [true]) acc, List.append_assoc, List.singleton_append]
  have hgen : ∀ (l acc : List (List Bool)),
      (packList l).foldl unpackListStep (0, [], acc) = (0, [], acc ++ l) := by
    intro l
    induction l with
    | nil => intro acc; simp [packList]
    | cons a rest ih =>
      intro acc
      simp only [packList, pair, List.foldl_append]
      rw [hx a [] acc, List.nil_append]
      have hsep : [false, true].foldl unpackListStep (0, a, acc) = (0, [], acc ++ [a]) := rfl
      rw [hsep, ih (acc ++ [a]), List.append_assoc, List.singleton_append]
  unfold unpackList
  simpa using hgen ls []

lemma isPolyTime_unpackList : IsPolyTime unpackList := by
  let Q := (Bool × (ℕ × List Bool × List (List Bool))) × Bool
  have qP : IsPolyTime (fun q : Q => q.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have qCur : IsPolyTime (fun q : Q => q.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have qAcc : IsPolyTime (fun q : Q => q.1.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have qB : IsPolyTime (fun q : Q => q.2) := isPolyTime_snd
  have hStep : IsPolyTime (fun q : Q => unpackListStep q.1.2 q.2) :=
    isPolyTime_ite (combineP qP (isPolyTime_const 0) isPolyTime_eqNat)
      (isPolyTime_ite qB (isPolyTime_pair (isPolyTime_const 2) (isPolyTime_pair qCur qAcc))
        (isPolyTime_pair (isPolyTime_const 1) (isPolyTime_pair qCur qAcc)))
      (isPolyTime_ite (combineP qP (isPolyTime_const 1) isPolyTime_eqNat)
        (isPolyTime_ite qB
          (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair (isPolyTime_const [])
            (combineP qAcc (isPolyTime_comp qCur isPolyTime_singleton) isPolyTime_append)))
          (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair (combineP qCur (isPolyTime_const [false]) isPolyTime_append) qAcc)))
        (isPolyTime_ite (combineP qP (isPolyTime_const 2) isPolyTime_eqNat)
          (isPolyTime_ite qB
            (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair (combineP qCur (isPolyTime_const [true]) isPolyTime_append) qAcc))
            (isPolyTime_const (4, [], [])))
          (isPolyTime_const (4, [], []))))
  let Pbound : Polynomial ℕ := Polynomial.C 20 * (Polynomial.X + Polynomial.C 4)
  have hBound : ∀ (a : Bool) (done rem : List Bool),
      (bitEncode (done.foldl unpackListStep (0, [], []))).length ≤
        Pbound.eval (bitEncode (a, done ++ rem)).length := by
    intro a done rem
    have hInv : ∀ d : List Bool,
        let st := d.foldl unpackListStep (0, [], [])
        st.1 ≤ 4 ∧ 6 * st.2.1.length + (bitEncode st.2.2).length ≤ 7 * d.length := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp [bitEncode_list_nil]
      | append_singleton pref b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := pref.foldl unpackListStep (0, [], [])
        dsimp only [unpackListStep]
        split_ifs
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_nil, bitEncode_list_append, bitEncode_list_cons, bitEncode_list_nil,
            List.append_nil, List.length_append, length_delimit, bitEncode_listBool_len,
            List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_nil, bitEncode_list_nil, List.length_append, List.length_singleton]; omega
        · simp only [List.length_nil, bitEncode_list_nil, List.length_append, List.length_singleton]; omega
    set st := done.foldl unpackListStep (0, [], [])
    have hI := hInv done
    change st.1 ≤ 4 ∧ 6 * st.2.1.length + (bitEncode st.2.2).length ≤ 7 * done.length at hI
    have hbit : (bitEncode st).length =
        2 * (bitEncode st.1).length + 1 + (2 * (3 * st.2.1.length) + 1 + (bitEncode st.2.2).length) := by
      rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_len]
    have hst1 := le_trans (bitEncode_nat_le st.1) hI.1
    have hdl : done.length ≤ (bitEncode (a, done ++ rem)).length := by
      rw [bitEncode_pair_len, bitEncode_listBool_len, List.length_append]; omega
    have hev : Pbound.eval (bitEncode (a, done ++ rem)).length =
        20 * ((bitEncode (a, done ++ rem)).length + 4) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (a, done ++ rem)).length
    rw [hbit, hev]; omega
  have hFold := isPolyTime_foldlCtx (init := fun _ : Bool => (0, [], [])) (isPolyTime_const (0, [], [])) hStep Pbound hBound
  exact combineP (isPolyTime_const false) isPolyTime_id hFold

/-! ### LSB-First Binary Conversion `bitsToNat` and Strict Sorting `strictlyInc` -/

def bitsToNat (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

lemma bitsToNat_nil : bitsToNat [] = 0 := rfl

lemma bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = 2 * bitsToNat bs + if b then 1 else 0 := by
  unfold bitsToNat
  rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat_nil]
  | cons b bs ih =>
    rw [bitsToNat_cons, List.length_cons, pow_succ']
    cases b <;> (simp; omega)

lemma bitsToNat_testBit (bs : List Bool) (i : ℕ) (hi : i < bs.length) :
    (bitsToNat bs).testBit i = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    rw [bitsToNat_cons]
    cases i with
    | zero =>
      cases b <;> simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ]
      have hdiv : (2 * bitsToNat bs + if b then 1 else 0) / 2 = bitsToNat bs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv]
      exact ih i (by simp at hi; omega)

lemma ofFn_testBit_bitsToNat (bs : List Bool) :
    (List.ofFn fun i : Fin bs.length => (bitsToNat bs).testBit i.val) = bs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    exact bitsToNat_testBit bs i h2

lemma bitsToNat_ofFn_testBit {n r : ℕ} (hr : r < 2 ^ n) :
    bitsToNat (List.ofFn fun i : Fin n => r.testBit i.val) = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hlen : (List.ofFn fun j : Fin n => r.testBit j.val).length = n := List.length_ofFn
    rw [bitsToNat_testBit _ i (by omega), List.getElem_ofFn]
  · have hlt : bitsToNat (List.ofFn fun j : Fin n => r.testBit j.val) < 2 ^ n := by
      have := bitsToNat_lt_two_pow (List.ofFn fun j : Fin n => r.testBit j.val)
      simpa using this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega)))]

lemma bitsToNat_inj_of_length_eq {a b : List Bool} (hlen : a.length = b.length)
    (heq : bitsToNat a = bitsToNat b) : a = b := by
  apply List.ext_getElem hlen
  intro i h1 h2
  rw [← bitsToNat_testBit a i h1, ← bitsToNat_testBit b i h2, heq]

lemma isPolyTime_bitsToNat : IsPolyTime bitsToNat := by
  let Q := (Bool × ℕ) × Bool
  have hStep : IsPolyTime (fun q : Q => 2 * q.1.2 + if q.2 then 1 else 0) :=
    combineP
      (combineP (isPolyTime_const 2) (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_mulNat)
      (isPolyTime_ite isPolyTime_snd (isPolyTime_const 1) (isPolyTime_const 0))
      isPolyTime_addNat
  let Pbound : Polynomial ℕ := Polynomial.X + Polynomial.C 1
  have hBound : ∀ (a : Bool) (done rem : List Bool),
      (bitEncode (done.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0)).length ≤
        Pbound.eval (bitEncode (a, done ++ rem)).length := by
    intro a done rem
    have hlt : done.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 < 2 ^ done.length := by
      induction done using List.reverseRecOn with
      | nil => simp
      | append_singleton pref b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
          List.length_singleton, pow_succ']
        cases b <;> simp <;> omega
    have h1 := bitEncode_nat_le_of_lt_two_pow hlt
    have h2 : done.length ≤ (bitEncode (a, done ++ rem)).length := by
      rw [bitEncode_pair_len, bitEncode_listBool_len, List.length_append]; omega
    simp only [Pbound, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hFold := isPolyTime_foldlCtx (init := fun _ : Bool => 0) (isPolyTime_const 0) hStep Pbound hBound
  exact combineP (isPolyTime_const false) isPolyTime_reverse hFold

def strictlyInc (xs : List ℕ) : Bool :=
  listAll ((xs.zipIdx).map (fun q => if decide (q.2 + 1 < xs.length) then decide (q.1 < xs[q.2 + 1]?.getD 0) else true))

lemma strictlyInc_eq_true (xs : List ℕ) :
    strictlyInc xs = true ↔ ∀ i (hi : i + 1 < xs.length), xs[i] < xs[i + 1] := by
  unfold strictlyInc
  rw [listAll_eq_true]
  constructor
  · intro hall i hi
    have hmem : (xs[i], i) ∈ xs.zipIdx := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp⟩
    have h := hall _ (List.mem_map.mpr ⟨(xs[i], i), hmem, rfl⟩)
    simp only [hi, decide_true, ↓reduceIte, List.getElem?_eq_getElem hi, Option.getD_some,
      decide_eq_true_eq] at h
    exact h
  · intro h b hb
    rcases List.mem_map.mp hb with ⟨⟨v, i⟩, hmem, rfl⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hget⟩
    simp only [List.length_zipIdx] at hj
    simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
    rcases hget with ⟨rfl, rfl⟩
    by_cases hi : j + 1 < xs.length
    · simp only [hi, decide_true, ↓reduceIte, List.getElem?_eq_getElem hi, Option.getD_some,
        decide_eq_true_eq]
      exact h j hi
    · simp [hi]

lemma strictlyInc_lt_of_lt {xs : List ℕ} (h : strictlyInc xs = true)
    {i j : ℕ} (hij : i < j) (hj : j < xs.length) : xs[i] < xs[j] := by
  rw [strictlyInc_eq_true] at h
  have hgen : ∀ (d : ℕ) (hd : i + d + 1 < xs.length), xs[i]'(by omega) < xs[i + d + 1]'hd := by
    intro d
    induction d with
    | zero => intro hd; exact h i hd
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := h (i + d + 1) hd
      exact lt_trans h1 h2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  exact hgen d hj

lemma strictlyInc_nodup {xs : List ℕ} (h : strictlyInc xs = true) : xs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact absurd hij (ne_of_lt (strictlyInc_lt_of_lt h hlt j.isLt))
  · exact Fin.ext heq
  · exact absurd hij.symm (ne_of_lt (strictlyInc_lt_of_lt h hgt i.isLt))

lemma strictlyInc_finset_sort (s : Finset ℕ) : strictlyInc (s.sort (· ≤ ·)) = true := by
  rw [strictlyInc_eq_true]
  intro i hi
  have hpw : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := s.sort_nodup (· ≤ ·)
  have hle : (s.sort (· ≤ ·))[i] ≤ (s.sort (· ≤ ·))[i + 1] :=
    List.pairwise_iff_getElem.mp hpw i (i + 1) (by omega) hi (by omega)
  have hne : (s.sort (· ≤ ·))[i] ≠ (s.sort (· ≤ ·))[i + 1] := by
    intro heq
    have := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) heq
    simp at this
  exact lt_of_le_of_ne hle hne

lemma isPolyTime_strictlyInc : IsPolyTime strictlyInc :=
  isPolyTime_allCtx isPolyTime_zipIdx
    (isPolyTime_ite
      (combineP (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd) (isPolyTime_const 1) isPolyTime_addNat)
        (isPolyTime_comp isPolyTime_fst isPolyTime_listLength) isPolyTime_ltNat)
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
        (combineP isPolyTime_fst
          (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd) (isPolyTime_const 1) isPolyTime_addNat)
          (isPolyTime_listGetD 0))
        isPolyTime_ltNat)
      (isPolyTime_const true))

/-! ### Polynomial-vs-Exponential Growth Bounds -/

lemma poly_eval_le_const_mul_pow (P : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ m : ℕ, P.eval m ≤ C * (m + 1) ^ d := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Cp, dp, hp⟩ := ihp
    obtain ⟨Cq, dq, hq⟩ := ihq
    refine ⟨Cp + Cq, max dp dq, fun m => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    have h1 := le_trans (hp m) (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_right (by omega) (le_max_left dp dq)))
    have h2 := le_trans (hq m) (Nat.mul_le_mul_left Cq (Nat.pow_le_pow_right (by omega) (le_max_right dp dq)))
    omega
  | monomial k a =>
    refine ⟨a, k, fun m => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) k)

lemma exists_poly_two_pow_bound (P q : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ n : ℕ,
      q.eval n ≤ Q.eval n ∧ P.eval (2 * n + 2 + 2 ^ q.eval n) ≤ 2 ^ Q.eval n := by
  obtain ⟨C, d, hP⟩ := poly_eval_le_const_mul_pow P
  let Q : Polynomial ℕ :=
    Polynomial.C C + Polynomial.C (d + 1) * (q + Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  refine ⟨Q, fun n => ?_⟩
  have hQeval : Q.eval n = C + (d + 1) * (q.eval n + 2 * n + 3) := by
    simp [Q]
  refine ⟨by rw [hQeval]; nlinarith, ?_⟩
  have hbase : 2 * n + 2 + 2 ^ q.eval n + 1 ≤ 2 ^ (q.eval n + 2 * n + 3) := by
    have h1 : 2 * n + 3 ≤ 2 ^ (2 * n + 2) := by
      have : 2 * n + 2 < 2 ^ (2 * n + 2) := Nat.lt_two_pow_self
      omega
    have h2 : 2 ^ q.eval n ≤ 2 ^ (q.eval n + 2 * n + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (2 * n + 2) ≤ 2 ^ (q.eval n + 2 * n + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (q.eval n + 2 * n + 3) = 2 ^ (q.eval n + 2 * n + 2) + 2 ^ (q.eval n + 2 * n + 2) := by
      rw [show q.eval n + 2 * n + 3 = (q.eval n + 2 * n + 2) + 1 by omega, pow_succ]; omega
    omega
  have hC : C ≤ 2 ^ C := le_of_lt Nat.lt_two_pow_self
  have hpow : (2 * n + 2 + 2 ^ q.eval n + 1) ^ d ≤ 2 ^ (d * (q.eval n + 2 * n + 3)) := by
    calc (2 * n + 2 + 2 ^ q.eval n + 1) ^ d
        ≤ (2 ^ (q.eval n + 2 * n + 3)) ^ d := Nat.pow_le_pow_left hbase d
      _ = 2 ^ ((q.eval n + 2 * n + 3) * d) := (pow_mul 2 _ d).symm
      _ = 2 ^ (d * (q.eval n + 2 * n + 3)) := by rw [mul_comm]
  calc P.eval (2 * n + 2 + 2 ^ q.eval n)
      ≤ C * (2 * n + 2 + 2 ^ q.eval n + 1) ^ d := hP _
    _ ≤ 2 ^ C * 2 ^ (d * (q.eval n + 2 * n + 3)) := Nat.mul_le_mul hC hpow
    _ = 2 ^ (C + d * (q.eval n + 2 * n + 3)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ Q.eval n := by
      apply Nat.pow_le_pow_right (by decide)
      rw [hQeval]; nlinarith

end OMA.NEXP_H4.Helpers

/-! ## Part 3: Complete Functional `IsPolyTime` Characterization of `InNEXP` -/

namespace OMA.NEXP_H4.Sim

open Turing
open OMA.S_nexp_vs_conexp
open OMA.R_nexp_vs_conexp_R1 (halt_unique)
open OMA.NEXP_H4.PT (BitstringEncoding)
open OMA.NEXP_H4.PT.BitstringEncoding
open OMA.NEXP_H4.PT.ComplexityTheory
open OMA.NEXP_H4.PT.PolyTimeLib
open OMA.NEXP_H4.PT.PolyTimeRatLib
open OMA.NEXP_H4.PolyBridge
open OMA.NEXP_H4.Helpers

/-! ### Theorem B: From a Polynomial-Time Checker to `InNEXP` -/

theorem inNEXP_of_polyTime_checker (L : Lang) (q : Polynomial ℕ)
    (chk : List Bool → List Bool → Bool)
    (hchk : IsPolyTime (fun p : List Bool × List Bool => chk p.1 p.2))
    (hsound : ∀ x w, chk x w = true → L x)
    (hcomp : ∀ x, L x → ∃ w : List Bool, w.length ≤ 2 ^ q.eval x.length ∧ chk x w = true) :
    InNEXP L := by
  let g : List Bool → List Bool := fun inp =>
    let r := unpairRaw inp
    if decide (r.1 = 3) && chk r.2.1 r.2.2 then [true] else [false]
  have hg : IsPolyTime g := by
    have hR : IsPolyTime (fun inp : List Bool => unpairRaw inp) := isPolyTime_unpairRaw
    have hP : IsPolyTime (fun inp : List Bool => (unpairRaw inp).1) := isPolyTime_comp hR isPolyTime_fst
    have hXW : IsPolyTime (fun inp : List Bool => (unpairRaw inp).2) := isPolyTime_comp hR isPolyTime_snd
    have hCond : IsPolyTime (fun inp : List Bool => decide ((unpairRaw inp).1 = 3) && chk (unpairRaw inp).2.1 (unpairRaw inp).2.2) :=
      combineP (combineP hP (isPolyTime_const 3) isPolyTime_eqNat)
        (isPolyTime_comp hXW hchk) isPolyTime_and
    exact isPolyTime_ite hCond (isPolyTime_const [true]) (isPolyTime_const [false])
  obtain ⟨M, hFin⟩ := finTM2PolyFun_of_isPolyTime hg
  obtain ⟨Q, hQ⟩ := exists_poly_two_pow_bound M.time q
  refine ⟨M.tm, M.inputAlphabet, M.outputAlphabet, Q, hFin, fun x => ?_⟩
  constructor
  · intro hLx
    obtain ⟨w, hwLen, hwChk⟩ := hcomp x hLx
    obtain ⟨hqQ, hTimeQ⟩ := hQ x.length
    have hwQ : w.length ≤ 2 ^ Q.eval x.length :=
      le_trans hwLen (Nat.pow_le_pow_right (by decide) hqQ)
    refine ⟨w, hwQ, ?_⟩
    have hgxw : g (pair x w) = [true] := by
      simp [g, unpairRaw_pair, hwChk]
    have hrun := M.outputsFun (pair x w)
    have hlen : (pair x w).length ≤ 2 * x.length + 2 + 2 ^ q.eval x.length := by
      rw [pair_length]; omega
    have hsteps : hrun.steps ≤ 2 ^ Q.eval x.length :=
      le_trans hrun.steps_le_m (le_trans (poly_eval_mono M.time hlen) hTimeQ)
    have hev : (flip bind M.tm.step)^[hrun.steps] (some (initList M.tm ((pair x w).map M.inputAlphabet.invFun))) =
        some (haltList M.tm ([true].map M.outputAlphabet.invFun)) := by
      have h0 : (flip bind M.tm.step)^[hrun.steps] (some (initList M.tm ((pair x w).map M.inputAlphabet.invFun))) =
          some (haltList M.tm ((g (pair x w)).map M.outputAlphabet.invFun)) := hrun.evals_in_steps
      exact h0.trans (congrArg (fun l => some (haltList M.tm (l.map M.outputAlphabet.invFun))) hgxw)
    exact ⟨⟨⟨hrun.steps, hev⟩, hsteps⟩⟩
  · rintro ⟨w, -, ⟨hacc⟩⟩
    have hrun := M.outputsFun (pair x w)
    have hev1 : (flip bind M.tm.step)^[hacc.steps] (some (initList M.tm ((pair x w).map M.inputAlphabet.invFun))) =
        some (haltList M.tm ([true].map M.outputAlphabet.invFun)) := hacc.evals_in_steps
    have hev2 : (flip bind M.tm.step)^[hrun.steps] (some (initList M.tm ((pair x w).map M.inputAlphabet.invFun))) =
        some (haltList M.tm ((g (pair x w)).map M.outputAlphabet.invFun)) := hrun.evals_in_steps
    have hhalt := halt_unique M.tm.step hev1 hev2 rfl rfl
    have hstk : ([true].map M.outputAlphabet.invFun) = ((g (pair x w)).map M.outputAlphabet.invFun) := by
      have h := congrArg (fun c : M.tm.Cfg => c.stk M.tm.k₁) hhalt
      simpa [haltList] using h
    have hgEq : [true] = g (pair x w) :=
      List.map_injective_iff.mpr M.outputAlphabet.symm.injective hstk
    have hchkTrue : chk x w = true := by
      dsimp only [g] at hgEq
      rw [unpairRaw_pair] at hgEq
      dsimp only at hgEq
      cases h : chk x w
      · rw [h] at hgEq; simp at hgEq
      · rfl
    exact hsound x w hchkTrue

/-! ### Theorem A: Polynomial-Time `FinTM2` Step Simulator for `InNEXP` -/

section SimTM2

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool)
variable [instF : ∀ k, Fintype (M.Γ k)]

local instance : Fintype M.K := M.kFin
local instance : Fintype M.Λ := M.ΛFin
local instance : Fintype M.σ := M.σFin

private noncomputable def eK : M.K ≃ Fin (Fintype.card M.K) := Fintype.equivFin M.K
private noncomputable def eΛ : M.Λ ≃ Fin (Fintype.card M.Λ) := Fintype.equivFin M.Λ
private noncomputable def eσ : M.σ ≃ Fin (Fintype.card M.σ) := Fintype.equivFin M.σ
private noncomputable def eΓ (k : M.K) : M.Γ k ≃ Fin (Fintype.card (M.Γ k)) := Fintype.equivFin (M.Γ k)

private noncomputable def maxΓ : ℕ :=
  (List.finRange (Fintype.card M.K)).foldl (fun acc i => max acc (Fintype.card (M.Γ ((eK M).symm i)))) 0

private lemma card_Γ_le_maxΓ (k : M.K) : Fintype.card (M.Γ k) ≤ maxΓ M := by
  have hfold : ∀ (l : List (Fin (Fintype.card M.K))) (acc : ℕ),
      acc ≤ l.foldl (fun a i => max a (Fintype.card (M.Γ ((eK M).symm i)))) acc ∧
      ∀ i ∈ l, Fintype.card (M.Γ ((eK M).symm i)) ≤
        l.foldl (fun a i => max a (Fintype.card (M.Γ ((eK M).symm i)))) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      have hrec := ih (max acc (Fintype.card (M.Γ ((eK M).symm x))))
      refine ⟨le_trans (le_max_left _ _) hrec.1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact le_trans (le_max_right _ _) hrec.1
      · exact hrec.2 i hi
  have h := (hfold (List.finRange (Fintype.card M.K)) 0).2 (eK M k) (List.mem_finRange _)
  simpa [maxΓ, Equiv.symm_apply_apply] using h

private noncomputable def encLabel : Option M.Λ → ℕ
  | none => 0
  | some l => (eΛ M l).val + 1

omit instF in
private lemma encLabel_injective : Function.Injective (encLabel M) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · simp [encLabel] at h
  · simp [encLabel] at h
  · simp only [encLabel, Nat.succ.injEq] at h
    exact congrArg some ((eΛ M).injective (Fin.ext h))

private noncomputable def encStks (S : ∀ k, List (M.Γ k)) : List (List ℕ) :=
  (List.finRange (Fintype.card M.K)).map (fun i => (S ((eK M).symm i)).map (fun g => (eΓ M _ g).val))

private noncomputable def encCfg (cfg : M.Cfg) : ℕ × ℕ × List (List ℕ) :=
  (encLabel M cfg.l, (eσ M cfg.var).val, encStks M cfg.stk)

private noncomputable def encOptCfg : Option M.Cfg → Bool × ℕ × ℕ × List (List ℕ)
  | none => (false, 0, 0, [])
  | some cfg => (true, encCfg M cfg)

private lemma encStks_length (S : ∀ k, List (M.Γ k)) : (encStks M S).length = Fintype.card M.K := by
  simp [encStks]

private lemma encStks_getD (S : ∀ k, List (M.Γ k)) (k : M.K) :
    (encStks M S)[(eK M k).val]?.getD [] = (S k).map (fun g => (eΓ M k g).val) := by
  have hlt : (eK M k).val < (encStks M S).length := by rw [encStks_length]; exact (eK M k).isLt
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [encStks, List.getElem_map]
  rw [List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]
  have haux : ∀ k' : M.K, k' = k →
      (S k').map (fun g => (eΓ M k' g).val) = (S k).map (fun g => (eΓ M k g).val) := by
    rintro _ rfl; rfl
  exact haux _ ((eK M).symm_apply_apply k)

private lemma encStks_update (S : ∀ k, List (M.Γ k)) (k : M.K) (l : List (M.Γ k)) :
    listSet (encStks M S) (eK M k).val (l.map (fun g => (eΓ M k g).val)) =
      encStks M (Function.update S k l) := by
  apply List.ext_getElem
  · simp [listSet_length, encStks_length]
  · intro j h1 h2
    have hj : j < Fintype.card M.K := by rw [encStks_length] at h2; exact h2
    rw [listSet_getElem _ _ _ j (by rw [encStks_length]; exact hj)]
    simp only [encStks, List.getElem_map]
    rw [List.getElem_finRange]
    simp only [Fin.cast_mk]
    by_cases hjk : j = (eK M k).val
    · have hk : (eK M).symm ⟨j, hj⟩ = k := by
        rw [Equiv.symm_apply_eq]; exact Fin.ext hjk
      rw [if_pos hjk]
      have haux : ∀ k' : M.K, k' = k →
          l.map (fun g => (eΓ M k g).val) = (Function.update S k l k').map (fun g => (eΓ M k' g).val) := by
        rintro _ rfl; simp [Function.update_self]
      exact haux _ hk
    · have hk : (eK M).symm ⟨j, hj⟩ ≠ k := by
        intro heq; apply hjk
        have := congrArg (fun x => (eK M x).val) heq
        simpa using this
      rw [if_neg hjk, Function.update_of_ne hk]

private lemma encCfg_injective : Function.Injective (encCfg M) := by
  intro c₁ c₂ h
  simp only [encCfg, Prod.mk.injEq] at h
  rcases h with ⟨hl, hv, hs⟩
  have hl' : c₁.l = c₂.l := encLabel_injective M hl
  have hv' : c₁.var = c₂.var := (eσ M).injective (Fin.ext hv)
  have hs' : c₁.stk = c₂.stk := by
    funext k
    have hget := congrArg (fun xs : List (List ℕ) => xs[(eK M k).val]?.getD []) hs
    rw [encStks_getD, encStks_getD] at hget
    exact List.map_injective_iff.mpr (fun a b hab => (eΓ M k).injective (Fin.ext hab)) hget
  cases c₁; cases c₂
  simp only at hl' hv' hs'
  subst hl'; subst hv'; subst hs'; rfl

private lemma encOptCfg_injective : Function.Injective (encOptCfg M) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · simp [encOptCfg] at h
  · simp [encOptCfg] at h
  · simp only [encOptCfg, Prod.mk.injEq, true_and] at h
    exact congrArg some (encCfg_injective M h)

private def optHeadNat (xs : List ℕ) : ℕ :=
  if xs.isEmpty then 0 else xs.headD 0 + 1

private lemma isPolyTime_optHeadNat : IsPolyTime optHeadNat :=
  isPolyTime_ite isPolyTime_isEmpty (isPolyTime_const 0)
    (combineP (isPolyTime_headD 0) (isPolyTime_const 1) isPolyTime_addNat)

private lemma optHeadNat_map_eΓ (k : M.K) (xs : List (M.Γ k)) :
    optHeadNat (xs.map (fun g => (eΓ M k g).val)) =
      match xs.head? with | none => 0 | some g => (eΓ M k g).val + 1 := by
  cases xs with
  | nil => rfl
  | cons g gs => simp [optHeadNat]

private noncomputable def pushVal (k : M.K) (f : M.σ → M.Γ k) (v : ℕ) : ℕ :=
  if h : v < Fintype.card M.σ then (eΓ M k (f ((eσ M).symm ⟨v, h⟩))).val else 0

private lemma isPolyTime_pushVal (k : M.K) (f : M.σ → M.Γ k) : IsPolyTime (pushVal M k f) :=
  isPolyTime_finTable (Fintype.card M.σ) 0 (pushVal M k f) (fun n hn => dif_neg (by omega))

private noncomputable def nextVarOpt (k : M.K) (f : M.σ → Option (M.Γ k) → M.σ) (p : ℕ × ℕ) : ℕ :=
  if hv : p.1 < Fintype.card M.σ then
    if p.2 = 0 then (eσ M (f ((eσ M).symm ⟨p.1, hv⟩) none)).val
    else if hg : p.2 - 1 < Fintype.card (M.Γ k) then
      (eσ M (f ((eσ M).symm ⟨p.1, hv⟩) (some ((eΓ M k).symm ⟨p.2 - 1, hg⟩)))).val
    else 0
  else 0

private lemma isPolyTime_nextVarOpt (k : M.K) (f : M.σ → Option (M.Γ k) → M.σ) :
    IsPolyTime (nextVarOpt M k f) :=
  isPolyTime_finTable2 (Fintype.card M.σ) (Fintype.card (M.Γ k) + 1) 0 (nextVarOpt M k f) (fun n₁ n₂ h => by
    unfold nextVarOpt
    rcases h with h1 | h2
    · exact dif_neg (by omega)
    · split_ifs <;> omega)

private noncomputable def loadVal (a : M.σ → M.σ) (v : ℕ) : ℕ :=
  if h : v < Fintype.card M.σ then (eσ M (a ((eσ M).symm ⟨v, h⟩))).val else 0

omit instF in
private lemma isPolyTime_loadVal (a : M.σ → M.σ) : IsPolyTime (loadVal M a) :=
  isPolyTime_finTable (Fintype.card M.σ) 0 (loadVal M a) (fun n hn => dif_neg (by omega))

private noncomputable def branchVal (f : M.σ → Bool) (v : ℕ) : Bool :=
  if h : v < Fintype.card M.σ then f ((eσ M).symm ⟨v, h⟩) else false

omit instF in
private lemma isPolyTime_branchVal (f : M.σ → Bool) : IsPolyTime (branchVal M f) :=
  isPolyTime_finTable (Fintype.card M.σ) false (branchVal M f) (fun n hn => dif_neg (by omega))

private noncomputable def gotoVal (f : M.σ → M.Λ) (v : ℕ) : ℕ :=
  if h : v < Fintype.card M.σ then (eΛ M (f ((eσ M).symm ⟨v, h⟩))).val + 1 else 0

omit instF in
private lemma isPolyTime_gotoVal (f : M.σ → M.Λ) : IsPolyTime (gotoVal M f) :=
  isPolyTime_finTable (Fintype.card M.σ) 0 (gotoVal M f) (fun n hn => dif_neg (by omega))

private noncomputable def stepAuxEnc : M.Stmt → ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ)
  | .push k f q, (v, S) =>
    let idx := (eK M k).val
    let g := pushVal M k f v
    let S' := listSet S idx (g :: S[idx]?.getD [])
    stepAuxEnc q (v, S')
  | .peek k f q, (v, S) =>
    let idx := (eK M k).val
    let v' := nextVarOpt M k f (v, optHeadNat (S[idx]?.getD []))
    stepAuxEnc q (v', S)
  | .pop k f q, (v, S) =>
    let idx := (eK M k).val
    let v' := nextVarOpt M k f (v, optHeadNat (S[idx]?.getD []))
    let S' := listSet S idx (S[idx]?.getD []).tail
    stepAuxEnc q (v', S')
  | .load a q, (v, S) =>
    stepAuxEnc q (loadVal M a v, S)
  | .branch f q₁ q₂, (v, S) =>
    if branchVal M f v then stepAuxEnc q₁ (v, S) else stepAuxEnc q₂ (v, S)
  | .goto f, (v, S) => (gotoVal M f v, v, S)
  | .halt, (v, S) => (0, v, S)

private lemma stepAuxEnc_spec (stmt : M.Stmt) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    stepAuxEnc M stmt ((eσ M v).val, encStks M S) = encCfg M (TM2.stepAux stmt v S) := by
  induction stmt generalizing v S with
  | push k f q ih =>
    simp only [stepAuxEnc, TM2.stepAux]
    have hg : pushVal M k f (eσ M v).val = (eΓ M k (f v)).val := by
      simp [pushVal, (eσ M v).isLt]
    rw [hg, encStks_getD]
    have hcons : (eΓ M k (f v)).val :: (S k).map (fun g => (eΓ M k g).val) =
        (f v :: S k).map (fun g => (eΓ M k g).val) := rfl
    rw [hcons, encStks_update]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [stepAuxEnc, TM2.stepAux]
    rw [encStks_getD, optHeadNat_map_eΓ]
    have hv' : nextVarOpt M k f ((eσ M v).val, match (S k).head? with | none => 0 | some g => (eΓ M k g).val + 1) =
        (eσ M (f v (S k).head?)).val := by
      cases h : (S k).head? with
      | none => simp [nextVarOpt, (eσ M v).isLt]
      | some g => simp [nextVarOpt, (eσ M v).isLt, (eΓ M k g).isLt]
    rw [hv']
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [stepAuxEnc, TM2.stepAux]
    rw [encStks_getD, optHeadNat_map_eΓ]
    have hv' : nextVarOpt M k f ((eσ M v).val, match (S k).head? with | none => 0 | some g => (eΓ M k g).val + 1) =
        (eσ M (f v (S k).head?)).val := by
      cases h : (S k).head? with
      | none => simp [nextVarOpt, (eσ M v).isLt]
      | some g => simp [nextVarOpt, (eσ M v).isLt, (eΓ M k g).isLt]
    have htail : ((S k).map (fun g => (eΓ M k g).val)).tail = (S k).tail.map (fun g => (eΓ M k g).val) := by
      cases S k <;> rfl
    rw [hv', htail, encStks_update]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load a q ih =>
    simp only [stepAuxEnc, TM2.stepAux]
    have hv' : loadVal M a (eσ M v).val = (eσ M (a v)).val := by
      simp [loadVal, (eσ M v).isLt]
    rw [hv']
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stepAuxEnc, TM2.stepAux]
    have hb : branchVal M f (eσ M v).val = f v := by
      simp [branchVal, (eσ M v).isLt]
    rw [hb]
    cases f v
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]; exact ih₂ v S
    · simp only [↓reduceIte, Bool.cond_true]; exact ih₁ v S
  | goto f =>
    simp only [stepAuxEnc, TM2.stepAux, encCfg, encLabel]
    have hg : gotoVal M f (eσ M v).val = (eΛ M (f v)).val + 1 := by
      simp [gotoVal, (eσ M v).isLt]
    rw [hg]
  | halt =>
    rfl

private lemma isPolyTime_stepAuxEnc (stmt : M.Stmt) : IsPolyTime (stepAuxEnc M stmt) := by
  induction stmt with
  | push k f q ih =>
    let idx := (eK M k).val
    have hGet : IsPolyTime (fun p : ℕ × List (List ℕ) => p.2[idx]?.getD []) :=
      combineP isPolyTime_snd (isPolyTime_const idx) (isPolyTime_listGetD [])
    have hNew : IsPolyTime (fun p : ℕ × List (List ℕ) => pushVal M k f p.1 :: p.2[idx]?.getD []) :=
      combineP (isPolyTime_comp isPolyTime_fst (isPolyTime_pushVal M k f)) hGet isPolyTime_cons
    have hSet : IsPolyTime (fun p : ℕ × List (List ℕ) => listSet p.2 idx (pushVal M k f p.1 :: p.2[idx]?.getD [])) :=
      isPolyTime_comp
        (f := fun p : ℕ × List (List ℕ) => ((p.2, idx), pushVal M k f p.1 :: p.2[idx]?.getD []))
        (g := fun q : (List (List ℕ) × ℕ) × List ℕ => listSet q.1.1 q.1.2 q.2)
        (isPolyTime_pair (isPolyTime_pair isPolyTime_snd (isPolyTime_const idx)) hNew)
        isPolyTime_listSet
    exact isPolyTime_comp
      (f := fun p : ℕ × List (List ℕ) => (p.1, listSet p.2 idx (pushVal M k f p.1 :: p.2[idx]?.getD [])))
      (g := stepAuxEnc M q) (isPolyTime_pair isPolyTime_fst hSet) ih
  | peek k f q ih =>
    let idx := (eK M k).val
    have hGet : IsPolyTime (fun p : ℕ × List (List ℕ) => p.2[idx]?.getD []) :=
      combineP isPolyTime_snd (isPolyTime_const idx) (isPolyTime_listGetD [])
    have hV' : IsPolyTime (fun p : ℕ × List (List ℕ) => nextVarOpt M k f (p.1, optHeadNat (p.2[idx]?.getD []))) :=
      isPolyTime_comp (isPolyTime_pair isPolyTime_fst (isPolyTime_comp hGet isPolyTime_optHeadNat))
        (isPolyTime_nextVarOpt M k f)
    exact isPolyTime_comp
      (f := fun p : ℕ × List (List ℕ) => (nextVarOpt M k f (p.1, optHeadNat (p.2[idx]?.getD [])), p.2))
      (g := stepAuxEnc M q) (isPolyTime_pair hV' isPolyTime_snd) ih
  | pop k f q ih =>
    let idx := (eK M k).val
    have hGet : IsPolyTime (fun p : ℕ × List (List ℕ) => p.2[idx]?.getD []) :=
      combineP isPolyTime_snd (isPolyTime_const idx) (isPolyTime_listGetD [])
    have hV' : IsPolyTime (fun p : ℕ × List (List ℕ) => nextVarOpt M k f (p.1, optHeadNat (p.2[idx]?.getD []))) :=
      isPolyTime_comp (isPolyTime_pair isPolyTime_fst (isPolyTime_comp hGet isPolyTime_optHeadNat))
        (isPolyTime_nextVarOpt M k f)
    have hSet : IsPolyTime (fun p : ℕ × List (List ℕ) => listSet p.2 idx (p.2[idx]?.getD []).tail) :=
      isPolyTime_comp
        (f := fun p : ℕ × List (List ℕ) => ((p.2, idx), (p.2[idx]?.getD []).tail))
        (g := fun q : (List (List ℕ) × ℕ) × List ℕ => listSet q.1.1 q.1.2 q.2)
        (isPolyTime_pair (isPolyTime_pair isPolyTime_snd (isPolyTime_const idx))
          (isPolyTime_comp hGet isPolyTime_tail)) isPolyTime_listSet
    exact isPolyTime_comp
      (f := fun p : ℕ × List (List ℕ) => (nextVarOpt M k f (p.1, optHeadNat (p.2[idx]?.getD [])), listSet p.2 idx (p.2[idx]?.getD []).tail))
      (g := stepAuxEnc M q) (isPolyTime_pair hV' hSet) ih
  | load a q ih =>
    exact isPolyTime_comp
      (f := fun p : ℕ × List (List ℕ) => (loadVal M a p.1, p.2))
      (g := stepAuxEnc M q)
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst (isPolyTime_loadVal M a)) isPolyTime_snd) ih
  | branch f q₁ q₂ ih₁ ih₂ =>
    exact isPolyTime_ite (isPolyTime_comp isPolyTime_fst (isPolyTime_branchVal M f)) ih₁ ih₂
  | goto f =>
    exact isPolyTime_pair (isPolyTime_comp isPolyTime_fst (isPolyTime_gotoVal M f))
      (isPolyTime_pair isPolyTime_fst isPolyTime_snd)
  | halt =>
    exact isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair isPolyTime_fst isPolyTime_snd)

private def stmtPushBound : M.Stmt → ℕ
  | .push _ _ q => 1 + stmtPushBound q
  | .peek _ _ q => stmtPushBound q
  | .pop _ _ q => stmtPushBound q
  | .load _ q => stmtPushBound q
  | .branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

private def stksTotalLen (S : List (List ℕ)) : ℕ :=
  (S.map List.length).sum

private lemma stksTotalLen_listSet_le (S : List (List ℕ)) (idx : ℕ) (v : List ℕ) (c : ℕ)
    (hv : v.length ≤ (S[idx]?.getD []).length + c) :
    stksTotalLen (listSet S idx v) ≤ stksTotalLen S + c := by
  have hgen : ∀ (l : List (List ℕ)) (off : ℕ),
      (∀ (j : ℕ) (hj : j < l.length), off + j = idx → v.length ≤ l[j].length + c) →
      (((l.zipIdx off).map (fun q => if decide (q.2 = idx) then v else q.1)).map List.length).sum ≤
        (l.map List.length).sum + c := by
    intro l
    induction l with
    | nil => intro off _; simp
    | cons a rest ih =>
      intro off hcond
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
      by_cases h0 : off = idx
      · rw [if_pos (decide_eq_true h0)]
        have hv0 : v.length ≤ a.length + c := hcond 0 (by simp) (by omega)
        have hrest : (((rest.zipIdx (off + 1)).map (fun q => if decide (q.2 = idx) then v else q.1)).map List.length).sum ≤
            (rest.map List.length).sum := by
          have hno : ∀ (r : List (List ℕ)) (o : ℕ), idx < o →
              ((r.zipIdx o).map (fun q => if decide (q.2 = idx) then v else q.1)) = r := by
            intro r
            induction r with
            | nil => intro o _; rfl
            | cons x xs ihr =>
              intro o ho
              simp only [List.zipIdx_cons, List.map_cons, show ¬ (o = idx) by omega, decide_false,
                Bool.false_eq_true, ↓reduceIte, ihr (o + 1) (by omega)]
          rw [hno rest (off + 1) (by omega)]
        omega
      · rw [if_neg (by simp [h0])]
        have hrec := ih (off + 1) (fun j hj heq => hcond (j + 1) (by simp; omega) (by omega))
        omega
  unfold stksTotalLen listSet
  apply hgen S 0
  intro j hj heq
  simp only [zero_add] at heq
  subst heq
  simpa [List.getElem?_eq_getElem hj] using hv

private lemma listSet_mem_le (S : List (List ℕ)) (idx : ℕ) (v : List ℕ) (B : ℕ)
    (hS : ∀ xs ∈ S, ∀ x ∈ xs, x ≤ B) (hv : ∀ x ∈ v, x ≤ B) :
    ∀ xs ∈ listSet S idx v, ∀ x ∈ xs, x ≤ B := by
  intro xs hxs x hx
  unfold listSet at hxs
  rcases List.mem_map.mp hxs with ⟨⟨ys, i⟩, hmem, rfl⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hget⟩
  simp only [List.length_zipIdx] at hj
  simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
  rcases hget with ⟨rfl, rfl⟩
  split_ifs at hx
  · exact hv x hx
  · exact hS S[j] (List.getElem_mem hj) x hx

private lemma stepAuxEnc_inv (stmt : M.Stmt) (v : ℕ) (S : List (List ℕ))
    (hv : v ≤ Fintype.card M.σ)
    (hB : ∀ xs ∈ S, ∀ x ∈ xs, x ≤ maxΓ M) :
    let res := stepAuxEnc M stmt (v, S)
    res.1 ≤ Fintype.card M.Λ ∧
    res.2.1 ≤ Fintype.card M.σ ∧
    res.2.2.length = S.length ∧
    (∀ xs ∈ res.2.2, ∀ x ∈ xs, x ≤ maxΓ M) ∧
    stksTotalLen res.2.2 ≤ stksTotalLen S + stmtPushBound M stmt := by
  induction stmt generalizing v S with
  | push k f q ih =>
    dsimp only [stepAuxEnc, stmtPushBound]
    have hg : pushVal M k f v ≤ maxΓ M := by
      unfold pushVal
      split_ifs with h
      · exact le_trans (le_of_lt (eΓ M k (f ((eσ M).symm ⟨v, h⟩))).isLt) (card_Γ_le_maxΓ M k)
      · exact Nat.zero_le _
    have hB' : ∀ xs ∈ listSet S (eK M k).val (pushVal M k f v :: S[(eK M k).val]?.getD []),
        ∀ x ∈ xs, x ≤ maxΓ M :=
      listSet_mem_le S (eK M k).val _ (maxΓ M) hB (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hg
        · cases hget : S[(eK M k).val]? with
          | none => simp [hget] at hx
          | some ys =>
            simp only [hget, Option.getD_some] at hx
            exact hB ys (List.mem_of_getElem? hget) x hx)
    have htot := stksTotalLen_listSet_le S (eK M k).val (pushVal M k f v :: S[(eK M k).val]?.getD []) 1 (by simp)
    have hrec := ih v _ hv hB'
    refine ⟨hrec.1, hrec.2.1, by rw [hrec.2.2.1, listSet_length], hrec.2.2.2.1, by omega⟩
  | peek k f q ih =>
    dsimp only [stepAuxEnc, stmtPushBound]
    have hv' : nextVarOpt M k f (v, optHeadNat (S[(eK M k).val]?.getD [])) ≤ Fintype.card M.σ := by
      unfold nextVarOpt; split_ifs <;> first | exact le_of_lt (Fin.isLt _) | exact Nat.zero_le _
    exact ih _ S hv' hB
  | pop k f q ih =>
    dsimp only [stepAuxEnc, stmtPushBound]
    have hv' : nextVarOpt M k f (v, optHeadNat (S[(eK M k).val]?.getD [])) ≤ Fintype.card M.σ := by
      unfold nextVarOpt; split_ifs <;> first | exact le_of_lt (Fin.isLt _) | exact Nat.zero_le _
    have hB' : ∀ xs ∈ listSet S (eK M k).val (S[(eK M k).val]?.getD []).tail,
        ∀ x ∈ xs, x ≤ maxΓ M :=
      listSet_mem_le S (eK M k).val _ (maxΓ M) hB (fun x hx => by
        cases hget : S[(eK M k).val]? with
        | none => simp [hget] at hx
        | some ys =>
          simp only [hget, Option.getD_some] at hx
          exact hB ys (List.mem_of_getElem? hget) x (List.mem_of_mem_tail hx))
    have htot := stksTotalLen_listSet_le S (eK M k).val (S[(eK M k).val]?.getD []).tail 0 (by simp)
    have hrec := ih _ _ hv' hB'
    refine ⟨hrec.1, hrec.2.1, by rw [hrec.2.2.1, listSet_length], hrec.2.2.2.1, by omega⟩
  | load a q ih =>
    dsimp only [stepAuxEnc, stmtPushBound]
    have hv' : loadVal M a v ≤ Fintype.card M.σ := by
      unfold loadVal
      split_ifs
      · exact le_of_lt (Fin.isLt _)
      · exact Nat.zero_le _
    exact ih _ S hv' hB
  | branch f q₁ q₂ ih₁ ih₂ =>
    dsimp only [stepAuxEnc, stmtPushBound]
    split_ifs
    · have hrec := ih₁ v S hv hB
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, le_trans hrec.2.2.2.2 (by omega)⟩
    · have hrec := ih₂ v S hv hB
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, le_trans hrec.2.2.2.2 (by omega)⟩
  | goto f =>
    dsimp only [stepAuxEnc, stmtPushBound]
    have hg : gotoVal M f v ≤ Fintype.card M.Λ := by
      unfold gotoVal; split_ifs with h
      · exact Fin.isLt _
      · exact Nat.zero_le _
    exact ⟨hg, hv, rfl, hB, by omega⟩
  | halt =>
    exact ⟨Nat.zero_le _, hv, rfl, hB, Nat.le_add_right _ _⟩

private noncomputable def maxPushM : ℕ :=
  (List.finRange (Fintype.card M.Λ)).foldl (fun acc i => max acc (stmtPushBound M (M.m ((eΛ M).symm i)))) 0

omit instF in
private lemma stmtPushBound_le_maxPushM (l : M.Λ) : stmtPushBound M (M.m l) ≤ maxPushM M := by
  have hfold : ∀ (ls : List (Fin (Fintype.card M.Λ))) (acc : ℕ),
      acc ≤ ls.foldl (fun a i => max a (stmtPushBound M (M.m ((eΛ M).symm i)))) acc ∧
      ∀ i ∈ ls, stmtPushBound M (M.m ((eΛ M).symm i)) ≤
        ls.foldl (fun a i => max a (stmtPushBound M (M.m ((eΛ M).symm i)))) acc := by
    intro ls
    induction ls with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      have hrec := ih (max acc (stmtPushBound M (M.m ((eΛ M).symm x))))
      refine ⟨le_trans (le_max_left _ _) hrec.1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact le_trans (le_max_right _ _) hrec.1
      · exact hrec.2 i hi
  have h := (hfold (List.finRange (Fintype.card M.Λ)) 0).2 (eΛ M l) (List.mem_finRange _)
  simpa [maxPushM, Equiv.symm_apply_apply] using h

private noncomputable def stepDispatch (n : ℕ) (p : ℕ × List (List ℕ)) : ℕ × ℕ × List (List ℕ) :=
  if h : n < Fintype.card M.Λ then stepAuxEnc M (M.m ((eΛ M).symm ⟨n, h⟩)) p else (0, 0, [])

private lemma isPolyTime_stepDispatch :
    IsPolyTime (fun q : ℕ × (ℕ × List (List ℕ)) => stepDispatch M q.1 q.2) := by
  have hgen : ∀ (N : ℕ),
      IsPolyTime (fun q : ℕ × (ℕ × List (List ℕ)) =>
        if q.1 < N then stepDispatch M q.1 q.2 else (0, 0, [])) := by
    intro N
    induction N with
    | zero =>
      have heq : (fun q : ℕ × (ℕ × List (List ℕ)) => if q.1 < 0 then stepDispatch M q.1 q.2 else (0, 0, [])) =
          fun _ => (0, 0, []) := by funext q; simp
      rw [heq]; exact isPolyTime_const (0, 0, [])
    | succ N ih =>
      have heq : (fun q : ℕ × (ℕ × List (List ℕ)) => if q.1 < N + 1 then stepDispatch M q.1 q.2 else (0, 0, [])) =
          fun q => if decide (q.1 = N) then stepDispatch M N q.2
            else if q.1 < N then stepDispatch M q.1 q.2 else (0, 0, []) := by
        funext ⟨n, p⟩
        by_cases hN : n = N
        · subst hN; simp
        · by_cases hlt : n < N
          · have hlt' : n < N + 1 := by omega
            simp [hN, hlt, hlt']
          · have hlt' : ¬ (n < N + 1) := by omega
            simp [hN, hlt, hlt']
      rw [heq]
      have hN : IsPolyTime (fun q : ℕ × (ℕ × List (List ℕ)) => stepDispatch M N q.2) := by
        by_cases h : N < Fintype.card M.Λ
        · have heqN : (fun q : ℕ × (ℕ × List (List ℕ)) => stepDispatch M N q.2) =
              fun q => stepAuxEnc M (M.m ((eΛ M).symm ⟨N, h⟩)) q.2 := by
            funext q; simp [stepDispatch, h]
          rw [heqN]; exact isPolyTime_comp isPolyTime_snd (isPolyTime_stepAuxEnc M _)
        · have heqN : (fun q : ℕ × (ℕ × List (List ℕ)) => stepDispatch M N q.2) = fun _ => (0, 0, []) := by
            funext q; simp [stepDispatch, h]
          rw [heqN]; exact isPolyTime_const (0, 0, [])
      exact isPolyTime_ite (combineP isPolyTime_fst (isPolyTime_const N) isPolyTime_eqNat) hN ih
  have heq : (fun q : ℕ × (ℕ × List (List ℕ)) => stepDispatch M q.1 q.2) =
      fun q => if q.1 < Fintype.card M.Λ then stepDispatch M q.1 q.2 else (0, 0, []) := by
    funext ⟨n, p⟩; by_cases h : n < Fintype.card M.Λ <;> simp [stepDispatch, h]
  rw [heq]; exact hgen (Fintype.card M.Λ)

private noncomputable def stepEnc (st : Bool × ℕ × ℕ × List (List ℕ)) : Bool × ℕ × ℕ × List (List ℕ) :=
  if st.1 && decide (0 < st.2.1) then (true, stepDispatch M (st.2.1 - 1) st.2.2) else (false, 0, 0, [])

private lemma stepEnc_spec (o : Option M.Cfg) :
    stepEnc M (encOptCfg M o) = encOptCfg M (o.bind M.step) := by
  cases o with
  | none => rfl
  | some cfg =>
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none => rfl
    | some l =>
      change (true, stepDispatch M ((eΛ M l).val + 1 - 1) ((eσ M v).val, encStks M S)) =
        (true, encCfg M (TM2.stepAux (M.m l) v S))
      simp only [Nat.add_sub_cancel, stepDispatch, (eΛ M l).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact congrArg (Prod.mk true) (stepAuxEnc_spec M (M.m l) v S)

private lemma isPolyTime_stepEnc : IsPolyTime (stepEnc M) := by
  have hB : IsPolyTime (fun st : Bool × ℕ × ℕ × List (List ℕ) => st.1) := isPolyTime_fst
  have hL : IsPolyTime (fun st : Bool × ℕ × ℕ × List (List ℕ) => st.2.1) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hVS : IsPolyTime (fun st : Bool × ℕ × ℕ × List (List ℕ) => st.2.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hCond := combineP hB (combineP (isPolyTime_const 0) hL isPolyTime_ltNat) isPolyTime_and
  have hBody : IsPolyTime (fun st : Bool × ℕ × ℕ × List (List ℕ) =>
      (true, stepDispatch M (st.2.1 - 1) st.2.2)) :=
    isPolyTime_pair (isPolyTime_const true)
      (isPolyTime_comp (isPolyTime_pair (combineP hL (isPolyTime_const 1) isPolyTime_subNat) hVS)
        (isPolyTime_stepDispatch M))
  exact isPolyTime_ite hCond hBody (isPolyTime_const (false, 0, 0, []))

private noncomputable def initEnc (z : List Bool) : Bool × ℕ × ℕ × List (List ℕ) :=
  let bFalse := (eΓ M M.k₀ (e.invFun false)).val
  let bTrue := (eΓ M M.k₀ (e.invFun true)).val
  let inpStk := z.map (fun b => if b then bTrue else bFalse)
  let emptyStks := List.replicate (Fintype.card M.K) ([] : List ℕ)
  (true, (eΛ M M.main).val + 1, (eσ M M.initialState).val, listSet emptyStks (eK M M.k₀).val inpStk)

private lemma initEnc_spec (z : List Bool) :
    initEnc M e z = encOptCfg M (some (initList M (z.map e.invFun))) := by
  simp only [initEnc, encOptCfg, encCfg, encLabel, initList, Prod.mk.injEq, true_and]
  apply List.ext_getElem
  · simp [listSet_length, encStks_length]
  · intro j h1 h2
    have hj : j < Fintype.card M.K := by rw [encStks_length] at h2; exact h2
    rw [listSet_getElem _ _ _ j (by simp [hj])]
    simp only [encStks, List.getElem_map, List.getElem_replicate]
    rw [List.getElem_finRange]
    simp only [Fin.cast_mk]
    by_cases hjk : j = (eK M M.k₀).val
    · have hk : (eK M).symm ⟨j, hj⟩ = M.k₀ := by rw [Equiv.symm_apply_eq]; exact Fin.ext hjk
      rw [if_pos hjk]
      have haux : ∀ (k' : M.K) (_ : k' = M.k₀),
          z.map (fun b => if b then (eΓ M M.k₀ (e.invFun true)).val else (eΓ M M.k₀ (e.invFun false)).val) =
            ((initList M (z.map e.invFun)).stk k').map (fun g => (eΓ M k' g).val) := by
        rintro _ rfl
        have hstk : (initList M (z.map e.invFun)).stk M.k₀ = z.map e.invFun := by simp [initList]
        rw [hstk, List.map_map]
        apply List.map_congr_left
        intro b _; cases b <;> rfl
      exact haux ((eK M).symm ⟨j, hj⟩) hk
    · have hk : (eK M).symm ⟨j, hj⟩ ≠ M.k₀ := by
        intro heq; apply hjk
        have := congrArg (fun x => (eK M x).val) heq; simpa using this
      rw [if_neg hjk, dif_neg hk]
      rfl

private lemma isPolyTime_initEnc : IsPolyTime (initEnc M e) := by
  let bFalse := (eΓ M M.k₀ (e.invFun false)).val
  let bTrue := (eΓ M M.k₀ (e.invFun true)).val
  have hInp : IsPolyTime (fun z : List Bool => z.map (fun b => if b then bTrue else bFalse)) :=
    isPolyTime_map (isPolyTime_ite isPolyTime_id (isPolyTime_const bTrue) (isPolyTime_const bFalse))
  have hStks : IsPolyTime (fun z : List Bool =>
      listSet (List.replicate (Fintype.card M.K) ([] : List ℕ)) (eK M M.k₀).val
        (z.map (fun b => if b then bTrue else bFalse))) :=
    isPolyTime_comp
      (f := fun z : List Bool => ((List.replicate (Fintype.card M.K) ([] : List ℕ), (eK M M.k₀).val),
        z.map (fun b => if b then bTrue else bFalse)))
      (g := fun q : (List (List ℕ) × ℕ) × List ℕ => listSet q.1.1 q.1.2 q.2)
      (isPolyTime_pair (isPolyTime_const (List.replicate (Fintype.card M.K) ([] : List ℕ), (eK M M.k₀).val)) hInp)
      isPolyTime_listSet
  exact isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_pair (isPolyTime_const ((eΛ M M.main).val + 1))
      (isPolyTime_pair (isPolyTime_const (eσ M M.initialState).val) hStks))

private noncomputable def runEnc (z clk : List Bool) : Bool × ℕ × ℕ × List (List ℕ) :=
  clk.foldl (fun st _ => stepEnc M st) (initEnc M e z)

private lemma runEnc_spec (z clk : List Bool) :
    runEnc M e z clk = encOptCfg M ((flip bind M.step)^[clk.length] (some (initList M (z.map e.invFun)))) := by
  have hgen : ∀ (l : List Bool) (o : Option M.Cfg),
      l.foldl (fun st _ => stepEnc M st) (encOptCfg M o) =
        encOptCfg M ((flip bind M.step)^[l.length] o) := by
    intro l
    induction l with
    | nil => intro o; rfl
    | cons _ xs ih =>
      intro o
      simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      rw [stepEnc_spec]
      exact ih (o.bind M.step)
  unfold runEnc
  rw [initEnc_spec, hgen]

private lemma bitEncode_listListNat_bound (S : List (List ℕ)) (B : ℕ)
    (hB : ∀ xs ∈ S, ∀ x ∈ xs, x ≤ B) :
    (bitEncode S).length ≤ (4 * B + 2) * stksTotalLen S + S.length := by
  induction S with
  | nil => simp [bitEncode_list_nil, stksTotalLen]
  | cons a rest ih =>
    rw [bitEncode_list_cons, List.length_append, length_delimit, List.length_cons]
    simp only [stksTotalLen, List.map_cons, List.sum_cons]
    have ha : (bitEncode a).length ≤ (2 * B + 1) * a.length :=
      bitEncode_list_bound a B (fun x hx => le_trans (bitEncode_nat_le x) (hB a (by simp) x hx))
    have hrest := ih (fun xs hxs => hB xs (by simp [hxs]))
    dsimp only [stksTotalLen] at hrest
    nlinarith

private lemma isPolyTime_runEnc : IsPolyTime (fun p : List Bool × List Bool => runEnc M e p.1 p.2) := by
  let Q := (List Bool × (Bool × ℕ × ℕ × List (List ℕ))) × Bool
  have hStep : IsPolyTime (fun q : Q => stepEnc M q.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) (isPolyTime_stepEnc M)
  let C1 : ℕ := (4 * maxΓ M + 2) * (maxPushM M + 1) + 4
  let C0 : ℕ := 16 * (Fintype.card M.Λ + Fintype.card M.σ + Fintype.card M.K + 4)
  let Pbound : Polynomial ℕ := Polynomial.C C1 * Polynomial.X + Polynomial.C C0
  have hBound : ∀ (z : List Bool) (done rem : List Bool),
      (bitEncode (done.foldl (fun st _ => stepEnc M st) (initEnc M e z))).length ≤
        Pbound.eval (bitEncode (z, done ++ rem)).length := by
    intro z done rem
    have hInv : ∀ d : List Bool,
        let st := d.foldl (fun s _ => stepEnc M s) (initEnc M e z)
        st.2.1 ≤ Fintype.card M.Λ ∧
        st.2.2.1 ≤ Fintype.card M.σ ∧
        st.2.2.2.length ≤ Fintype.card M.K ∧
        (∀ xs ∈ st.2.2.2, ∀ x ∈ xs, x ≤ maxΓ M) ∧
        stksTotalLen st.2.2.2 ≤ z.length + d.length * maxPushM M := by
      intro d
      induction d using List.reverseRecOn with
      | nil =>
        simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero, initEnc]
        refine ⟨(eΛ M M.main).isLt, le_of_lt (eσ M M.initialState).isLt,
          by rw [listSet_length, List.length_replicate], ?_, ?_⟩
        · apply listSet_mem_le
          · intro xs hxs x hx
            rw [List.mem_replicate] at hxs
            rw [hxs.2] at hx; simp at hx
          · intro x hx
            rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
            split_ifs
            · exact le_trans (le_of_lt (Fin.isLt _)) (card_Γ_le_maxΓ M M.k₀)
            · exact le_trans (le_of_lt (Fin.isLt _)) (card_Γ_le_maxΓ M M.k₀)
        · have hrep0 : stksTotalLen (List.replicate (Fintype.card M.K) ([] : List ℕ)) = 0 := by
            unfold stksTotalLen
            rw [List.map_replicate, List.sum_replicate, List.length_nil, smul_zero]
          have h := stksTotalLen_listSet_le (List.replicate (Fintype.card M.K) ([] : List ℕ))
            (eK M M.k₀).val (z.map (fun b => if b then (eΓ M M.k₀ (e.invFun true)).val else (eΓ M M.k₀ (e.invFun false)).val))
            z.length (by simp)
          omega
      | append_singleton pref _ ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
        set st := pref.foldl (fun s _ => stepEnc M s) (initEnc M e z)
        dsimp only [stepEnc]
        split_ifs with hc
        · simp only [stepDispatch]
          split_ifs with hlt
          · have haux := stepAuxEnc_inv M (M.m ((eΛ M).symm ⟨st.2.1 - 1, hlt⟩)) st.2.2.1 st.2.2.2 ih.2.1 ih.2.2.2.1
            have hpb := stmtPushBound_le_maxPushM M ((eΛ M).symm ⟨st.2.1 - 1, hlt⟩)
            have heta : (st.2.2.1, st.2.2.2) = st.2.2 := rfl
            rw [heta] at haux
            refine ⟨haux.1, haux.2.1, by rw [haux.2.2.1]; exact ih.2.2.1, haux.2.2.2.1, ?_⟩
            have hadd : (pref.length + 1) * maxPushM M = pref.length * maxPushM M + maxPushM M := by ring
            omega
          · refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => by simp at h, ?_⟩
            simp [stksTotalLen]
        · refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => by simp at h, ?_⟩
          simp [stksTotalLen]
    set st := done.foldl (fun s _ => stepEnc M s) (initEnc M e z)
    have hI := hInv done
    change st.2.1 ≤ Fintype.card M.Λ ∧ st.2.2.1 ≤ Fintype.card M.σ ∧ st.2.2.2.length ≤ Fintype.card M.K ∧
      (∀ xs ∈ st.2.2.2, ∀ x ∈ xs, x ≤ maxΓ M) ∧ stksTotalLen st.2.2.2 ≤ z.length + done.length * maxPushM M at hI
    have hS : (bitEncode st.2.2.2).length ≤ (4 * maxΓ M + 2) * stksTotalLen st.2.2.2 + st.2.2.2.length :=
      bitEncode_listListNat_bound st.2.2.2 (maxΓ M) hI.2.2.2.1
    have hbit : (bitEncode st).length =
        2 * 1 + 1 + (2 * (bitEncode st.2.1).length + 1 + (2 * (bitEncode st.2.2.1).length + 1 + (bitEncode st.2.2.2).length)) := by
      rw [Helpers.bitEncode_pair_len, Helpers.bitEncode_bool_len, Helpers.bitEncode_pair_len, Helpers.bitEncode_pair_len]
    have hl1 := le_trans (bitEncode_nat_le st.2.1) hI.1
    have hv1 := le_trans (bitEncode_nat_le st.2.2.1) hI.2.1
    have hzd : z.length + done.length ≤ (bitEncode (z, done ++ rem)).length := by
      rw [Helpers.bitEncode_pair_len, bitEncode_listBool_len, bitEncode_listBool_len, List.length_append]; omega
    have htot : stksTotalLen st.2.2.2 ≤ (maxPushM M + 1) * (bitEncode (z, done ++ rem)).length := by
      nlinarith
    have hev : Pbound.eval (bitEncode (z, done ++ rem)).length =
        C1 * (bitEncode (z, done ++ rem)).length + C0 := by
      dsimp only [Pbound]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (z, done ++ rem)).length
    rw [hbit, hev]
    dsimp only [C1, C0]
    nlinarith
  exact isPolyTime_foldlCtx (isPolyTime_initEnc M e) hStep Pbound hBound

end SimTM2

theorem exists_polyTime_checker_of_inNEXP {L : Lang} (hL : InNEXP L) :
    ∃ (p : Polynomial ℕ) (chk : List Bool → List Bool → Bool),
      IsPolyTime (fun ab : List Bool × List Bool => chk ab.1 ab.2) ∧
      (∀ x w, chk x w = true → L x) ∧
      (∀ x, L x → ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ chk x w = true) := by
  obtain ⟨M, e, e', p₀, hFin, hSpec⟩ := hL
  let _instF : ∀ k, Fintype (M.Γ k) := fun k => Fintype.ofFinite (M.Γ k)
  let target : Bool × ℕ × ℕ × List (List ℕ) :=
    encOptCfg M (some (haltList M ([true].map e'.invFun)))
  let chk : List Bool → List Bool → Bool := fun x w =>
    let r := unpairRaw w
    let w₀ := r.2.1
    let clk := r.2.2
    let eVal := p₀.eval x.length
    decide (r.1 = 3) && leTwoPow w₀ eVal && leTwoPow clk eVal &&
      let out := runEnc M e (pair x w₀) clk
      decide (out.1 = target.1) && decide (out.2.1 = target.2.1) &&
        decide (out.2.2.1 = target.2.2.1) && decide (out.2.2.2 = target.2.2.2)
  have hchk : IsPolyTime (fun ab : List Bool × List Bool => chk ab.1 ab.2) := by
    let A := List Bool × List Bool
    have hX : IsPolyTime (fun ab : A => ab.1) := isPolyTime_fst
    have hR : IsPolyTime (fun ab : A => unpairRaw ab.2) := isPolyTime_comp isPolyTime_snd isPolyTime_unpairRaw
    have hP : IsPolyTime (fun ab : A => (unpairRaw ab.2).1) := isPolyTime_comp hR isPolyTime_fst
    have hW0 : IsPolyTime (fun ab : A => (unpairRaw ab.2).2.1) :=
      isPolyTime_comp (isPolyTime_comp hR isPolyTime_snd) isPolyTime_fst
    have hClk : IsPolyTime (fun ab : A => (unpairRaw ab.2).2.2) :=
      isPolyTime_comp (isPolyTime_comp hR isPolyTime_snd) isPolyTime_snd
    have hE : IsPolyTime (fun ab : A => p₀.eval ab.1.length) :=
      isPolyTime_comp (isPolyTime_comp hX isPolyTime_listLength) (isPolyTime_evalPoly p₀)
    have hOut : IsPolyTime (fun ab : A => runEnc M e (pair ab.1 (unpairRaw ab.2).2.1) (unpairRaw ab.2).2.2) :=
      combineP (combineP hX hW0 isPolyTime_pairBits) hClk (isPolyTime_runEnc M e)
    have hO1 : IsPolyTime (fun ab : A => (runEnc M e (pair ab.1 (unpairRaw ab.2).2.1) (unpairRaw ab.2).2.2).1) :=
      isPolyTime_comp hOut isPolyTime_fst
    have hO2 : IsPolyTime (fun ab : A => (runEnc M e (pair ab.1 (unpairRaw ab.2).2.1) (unpairRaw ab.2).2.2).2.1) :=
      isPolyTime_comp (isPolyTime_comp hOut isPolyTime_snd) isPolyTime_fst
    have hO3 : IsPolyTime (fun ab : A => (runEnc M e (pair ab.1 (unpairRaw ab.2).2.1) (unpairRaw ab.2).2.2).2.2.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hOut isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
    have hO4 : IsPolyTime (fun ab : A => (runEnc M e (pair ab.1 (unpairRaw ab.2).2.1) (unpairRaw ab.2).2.2).2.2.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hOut isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
    exact combineP
      (combineP (combineP (combineP hP (isPolyTime_const 3) isPolyTime_eqNat)
        (combineP hW0 hE isPolyTime_leTwoPow) isPolyTime_and)
        (combineP hClk hE isPolyTime_leTwoPow) isPolyTime_and)
      (combineP (combineP (combineP (combineP hO1 (isPolyTime_const target.1) isPolyTime_eqBool)
        (combineP hO2 (isPolyTime_const target.2.1) isPolyTime_eqNat) isPolyTime_and)
        (combineP hO3 (isPolyTime_const target.2.2.1) isPolyTime_eqNat) isPolyTime_and)
        (combineP hO4 (isPolyTime_const target.2.2.2) isPolyTime_eqListListNat) isPolyTime_and)
      isPolyTime_and
  refine ⟨p₀ + Polynomial.C 3, chk, hchk, ?_, ?_⟩
  · intro x w htrue
    dsimp only [chk] at htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq, leTwoPow_eq_true] at htrue
    obtain ⟨⟨⟨_, hw0⟩, hclk⟩, ⟨⟨⟨ho1, ho2⟩, ho3⟩, ho4⟩⟩ := htrue
    set w₀ := (unpairRaw w).2.1
    set clk := (unpairRaw w).2.2
    have houtEq : runEnc M e (pair x w₀) clk = target := by
      rcases h1 : runEnc M e (pair x w₀) clk with ⟨b1, l1, v1, s1⟩
      rcases h2 : target with ⟨b2, l2, v2, s2⟩
      rw [h1, h2] at ho1 ho2 ho3 ho4
      dsimp only at ho1 ho2 ho3 ho4
      subst ho1; subst ho2; subst ho3; subst ho4; rfl
    rw [runEnc_spec] at houtEq
    have hrunEq : (flip bind M.step)^[clk.length] (some (initList M ((pair x w₀).map e.invFun))) =
        some (haltList M ([true].map e'.invFun)) :=
      encOptCfg_injective M houtEq
    exact (hSpec x).mpr ⟨w₀, hw0, ⟨⟨⟨clk.length, hrunEq⟩, hclk⟩⟩⟩
  · intro x hLx
    obtain ⟨w₀, hw0, ⟨hrun⟩⟩ := (hSpec x).mp hLx
    let clk := List.replicate hrun.steps false
    refine ⟨pair w₀ clk, ?_, ?_⟩
    · rw [pair_length, List.length_replicate]
      have hpow : 2 ^ (p₀ + Polynomial.C 3).eval x.length = 8 * 2 ^ p₀.eval x.length := by
        simp only [Polynomial.eval_add, Polynomial.eval_C, pow_add]
        norm_num; ring
      have h1 : 1 ≤ 2 ^ p₀.eval x.length := Nat.one_le_two_pow
      have hsteps := hrun.steps_le_m
      omega
    · dsimp only [chk]
      rw [unpairRaw_pair]
      simp only [Bool.and_eq_true, decide_eq_true_eq, leTwoPow_eq_true, true_and]
      have hclk : clk.length ≤ 2 ^ p₀.eval x.length := by simp [clk, hrun.steps_le_m]
      have hrunEq : runEnc M e (pair x w₀) clk = target := by
        rw [runEnc_spec]
        simp only [clk, List.length_replicate, target]
        exact congrArg (encOptCfg M) hrun.evals_in_steps
      exact ⟨⟨hw0, hclk⟩, ⟨⟨⟨congrArg Prod.fst hrunEq, congrArg (fun p => p.2.1) hrunEq⟩,
        congrArg (fun p => p.2.2.1) hrunEq⟩, congrArg (fun p => p.2.2.2) hrunEq⟩⟩

end OMA.NEXP_H4.Sim

/-! ## Part 4: Proof of `OMA.R_nexp_vs_conexp_R1.H4` -/

namespace OMA.NEXP_H4.Main

open OMA.S_nexp_vs_conexp
open OMA.NEXP_H4.PT (BitstringEncoding)
open OMA.NEXP_H4.PT.BitstringEncoding
open OMA.NEXP_H4.PT.ComplexityTheory
open OMA.NEXP_H4.PT.PolyTimeLib
open OMA.NEXP_H4.PT.PolyTimeRatLib
open OMA.NEXP_H4.PolyBridge
open OMA.NEXP_H4.Helpers
open OMA.NEXP_H4.Sim

private def ofFnTestBit (n v : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => v.testBit i.val

private lemma ofFnTestBit_length (n v : ℕ) : (ofFnTestBit n v).length = n := List.length_ofFn

private lemma ofFnTestBit_bitsToNat_eq {bs : List Bool} {n : ℕ} (hlen : bs.length = n) :
    ofFnTestBit n (bitsToNat bs) = bs := by
  subst hlen
  exact ofFn_testBit_bitsToNat bs

private lemma bitsToNat_ofFnTestBit {n v : ℕ} (hv : v < 2 ^ n) :
    bitsToNat (ofFnTestBit n v) = v :=
  bitsToNat_ofFn_testBit hv

private lemma finset_card_le_two_pow {n : ℕ} (s : Finset (List Bool))
    (hs : ∀ z ∈ s, z.length = n) : s.card ≤ 2 ^ n := by
  have hsub : s ⊆ (Finset.univ : Finset (Fin n → Bool)).image List.ofFn := by
    intro z hz
    have hlen := hs z hz
    refine Finset.mem_image.mpr ⟨fun i => z[i.val]'(by omega), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2; simp
  calc s.card ≤ ((Finset.univ : Finset (Fin n → Bool)).image List.ofFn).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_image_le
    _ = 2 ^ n := by simp

private lemma replicate_false_of_all_not {xs : List Bool} {m : ℕ}
    (hlen : xs.length = m) (hall : listAll (xs.map (fun b => !b)) = true) :
    xs = List.replicate m false := by
  rw [listAll_eq_true] at hall
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_replicate]
    have hmem : (!xs[i]) ∈ xs.map (fun b => !b) := List.mem_map.mpr ⟨xs[i], List.getElem_mem h1, rfl⟩
    have hnot := hall _ hmem
    cases h : xs[i]
    · rfl
    · rw [h] at hnot; simp at hnot

theorem prove_H4 : OMA.R_nexp_vs_conexp_R1.H4 := by
  classical
  intro L R G p q hL hR hG
  obtain ⟨pL, chkL, hchkL, hsoundL, hcompL⟩ := exists_polyTime_checker_of_inNEXP hL
  obtain ⟨pR, chkR, hchkR, hsoundR, hcompR⟩ := exists_polyTime_checker_of_inNEXP hR
  obtain ⟨pG, chkG, hchkG, hsoundG, hcompG⟩ := exists_polyTime_checker_of_inNEXP hG
  let chkH4 : List Bool → List Bool → Bool := fun x w =>
    let n := x.length
    let r1 := unpairRaw w
    let sRaw := r1.2.1
    let r2 := unpairRaw r1.2.2
    let uRaw := r2.2.1
    let r3 := unpairRaw r2.2.2
    let gInp := r3.2.1
    let wG := r3.2.2
    let sUn := unpackList sRaw
    let sList := sUn.2.2
    let uUn := unpackList uRaw
    let uList := uUn.2.2
    let m := Nat.pair n (uList.length + 1)
    let okStruct := decide (r1.1 = 3) && decide (r2.1 = 3) && decide (r3.1 = 3) &&
      decide (sUn.1 = 0) && sUn.2.1.isEmpty && decide (uUn.1 = 0) && uUn.2.1.isEmpty
    let okS := listAll (sList.map (fun item =>
      let p0 := unpairRaw item
      decide (p0.1 = 3) && decide (p0.2.1.length = n) && !decide (p0.2.1 = x) && chkL p0.2.1 p0.2.2)) &&
      strictlyInc (sList.map (fun item => bitsToNat (unpairRaw item).2.1))
    let okU := listAll (uList.map (fun item =>
      let p0 := unpairRaw item
      let p1 := unpairRaw p0.2.2
      let k := bitsToNat p0.2.1
      let r := bitsToNat p1.2.1
      decide (p0.1 = 3) && decide (p1.1 = 3) &&
        decide (p0.2.1.length = n + 1) && decide (p1.2.1.length = n + 1) &&
        decide (k ≤ sList.length) && decide (r ≤ k) && decide (k ≤ r + p.eval n) &&
        chkR p1.2.1 p1.2.2)) &&
      strictlyInc (uList.map (fun item => bitsToNat (unpairRaw item).2.1))
    let okG := decide (m ≤ q.eval n) && decide (gInp.length = m) &&
      listAll (gInp.map (fun b => !b)) && chkG gInp wG
    okStruct && okS && okU && okG
  have hchkH4 : IsPolyTime (fun xw : List Bool × List Bool => chkH4 xw.1 xw.2) := by
    let A := List Bool × List Bool
    have hX : IsPolyTime (fun a : A => a.1) := isPolyTime_fst
    have hN : IsPolyTime (fun a : A => a.1.length) := isPolyTime_comp hX isPolyTime_listLength
    have hR1 : IsPolyTime (fun a : A => unpairRaw a.2) := isPolyTime_comp isPolyTime_snd isPolyTime_unpairRaw
    have hR1p : IsPolyTime (fun a : A => (unpairRaw a.2).1) := isPolyTime_comp hR1 isPolyTime_fst
    have hSRaw : IsPolyTime (fun a : A => (unpairRaw a.2).2.1) :=
      isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_snd) isPolyTime_fst
    have hR2 : IsPolyTime (fun a : A => unpairRaw (unpairRaw a.2).2.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hR1 isPolyTime_snd) isPolyTime_snd) isPolyTime_unpairRaw
    have hR2p : IsPolyTime (fun a : A => (unpairRaw (unpairRaw a.2).2.2).1) := isPolyTime_comp hR2 isPolyTime_fst
    have hURaw : IsPolyTime (fun a : A => (unpairRaw (unpairRaw a.2).2.2).2.1) :=
      isPolyTime_comp (isPolyTime_comp hR2 isPolyTime_snd) isPolyTime_fst
    have hR3 : IsPolyTime (fun a : A => unpairRaw (unpairRaw (unpairRaw a.2).2.2).2.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hR2 isPolyTime_snd) isPolyTime_snd) isPolyTime_unpairRaw
    have hR3p : IsPolyTime (fun a : A => (unpairRaw (unpairRaw (unpairRaw a.2).2.2).2.2).1) :=
      isPolyTime_comp hR3 isPolyTime_fst
    have hGInp : IsPolyTime (fun a : A => (unpairRaw (unpairRaw (unpairRaw a.2).2.2).2.2).2.1) :=
      isPolyTime_comp (isPolyTime_comp hR3 isPolyTime_snd) isPolyTime_fst
    have hWG : IsPolyTime (fun a : A => (unpairRaw (unpairRaw (unpairRaw a.2).2.2).2.2).2.2) :=
      isPolyTime_comp (isPolyTime_comp hR3 isPolyTime_snd) isPolyTime_snd
    have hSUn : IsPolyTime (fun a : A => unpackList (unpairRaw a.2).2.1) := isPolyTime_comp hSRaw isPolyTime_unpackList
    have hSUn1 : IsPolyTime (fun a : A => (unpackList (unpairRaw a.2).2.1).1) := isPolyTime_comp hSUn isPolyTime_fst
    have hSUn2 : IsPolyTime (fun a : A => (unpackList (unpairRaw a.2).2.1).2.1) :=
      isPolyTime_comp (isPolyTime_comp hSUn isPolyTime_snd) isPolyTime_fst
    have hSList : IsPolyTime (fun a : A => (unpackList (unpairRaw a.2).2.1).2.2) :=
      isPolyTime_comp (isPolyTime_comp hSUn isPolyTime_snd) isPolyTime_snd
    have hUUn : IsPolyTime (fun a : A => unpackList (unpairRaw (unpairRaw a.2).2.2).2.1) :=
      isPolyTime_comp hURaw isPolyTime_unpackList
    have hUUn1 : IsPolyTime (fun a : A => (unpackList (unpairRaw (unpairRaw a.2).2.2).2.1).1) :=
      isPolyTime_comp hUUn isPolyTime_fst
    have hUUn2 : IsPolyTime (fun a : A => (unpackList (unpairRaw (unpairRaw a.2).2.2).2.1).2.1) :=
      isPolyTime_comp (isPolyTime_comp hUUn isPolyTime_snd) isPolyTime_fst
    have hUList : IsPolyTime (fun a : A => (unpackList (unpairRaw (unpairRaw a.2).2.2).2.1).2.2) :=
      isPolyTime_comp (isPolyTime_comp hUUn isPolyTime_snd) isPolyTime_snd
    have hSLen : IsPolyTime (fun a : A => (unpackList (unpairRaw a.2).2.1).2.2.length) :=
      isPolyTime_comp hSList isPolyTime_listLength
    have hULen : IsPolyTime (fun a : A => (unpackList (unpairRaw (unpairRaw a.2).2.2).2.1).2.2.length) :=
      isPolyTime_comp hUList isPolyTime_listLength
    have hM : IsPolyTime (fun a : A => Nat.pair a.1.length ((unpackList (unpairRaw (unpairRaw a.2).2.2).2.1).2.2.length + 1)) :=
      combineP hN (combineP hULen (isPolyTime_const 1) isPolyTime_addNat) isPolyTime_natPair
    have hOkStruct :=
      combineP (combineP (combineP (combineP (combineP (combineP
        (combineP hR1p (isPolyTime_const 3) isPolyTime_eqNat)
        (combineP hR2p (isPolyTime_const 3) isPolyTime_eqNat) isPolyTime_and)
        (combineP hR3p (isPolyTime_const 3) isPolyTime_eqNat) isPolyTime_and)
        (combineP hSUn1 (isPolyTime_const 0) isPolyTime_eqNat) isPolyTime_and)
        (isPolyTime_comp hSUn2 isPolyTime_isEmpty) isPolyTime_and)
        (combineP hUUn1 (isPolyTime_const 0) isPolyTime_eqNat) isPolyTime_and)
        (isPolyTime_comp hUUn2 isPolyTime_isEmpty) isPolyTime_and
    have hItemS : IsPolyTime (fun q : A × List Bool =>
        let p0 := unpairRaw q.2
        decide (p0.1 = 3) && decide (p0.2.1.length = q.1.1.length) && !decide (p0.2.1 = q.1.1) &&
          chkL p0.2.1 p0.2.2) := by
      have qX : IsPolyTime (fun q : A × List Bool => q.1.1) := isPolyTime_comp isPolyTime_fst hX
      have qN : IsPolyTime (fun q : A × List Bool => q.1.1.length) := isPolyTime_comp qX isPolyTime_listLength
      have qP0 : IsPolyTime (fun q : A × List Bool => unpairRaw q.2) := isPolyTime_comp isPolyTime_snd isPolyTime_unpairRaw
      have qP01 : IsPolyTime (fun q : A × List Bool => (unpairRaw q.2).1) := isPolyTime_comp qP0 isPolyTime_fst
      have qZ : IsPolyTime (fun q : A × List Bool => (unpairRaw q.2).2.1) :=
        isPolyTime_comp (isPolyTime_comp qP0 isPolyTime_snd) isPolyTime_fst
      have qWZ : IsPolyTime (fun q : A × List Bool => (unpairRaw q.2).2.2) :=
        isPolyTime_comp (isPolyTime_comp qP0 isPolyTime_snd) isPolyTime_snd
      exact combineP (combineP (combineP
        (combineP qP01 (isPolyTime_const 3) isPolyTime_eqNat)
        (combineP (isPolyTime_comp qZ isPolyTime_listLength) qN isPolyTime_eqNat) isPolyTime_and)
        (isPolyTime_comp (combineP qZ qX isPolyTime_eqListBool) isPolyTime_not) isPolyTime_and)
        (combineP qZ qWZ hchkL) isPolyTime_and
    have hItemKey : IsPolyTime (fun item : List Bool => bitsToNat (unpairRaw item).2.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_unpairRaw isPolyTime_snd) isPolyTime_fst)
        isPolyTime_bitsToNat
    have hOkS := combineP
      (isPolyTime_allCtx hSList hItemS)
      (isPolyTime_comp (isPolyTime_comp hSList (isPolyTime_map hItemKey)) isPolyTime_strictlyInc)
      isPolyTime_and
    have hItemU : IsPolyTime (fun q : A × List Bool =>
        let p0 := unpairRaw q.2
        let p1 := unpairRaw p0.2.2
        let k := bitsToNat p0.2.1
        let r := bitsToNat p1.2.1
        decide (p0.1 = 3) && decide (p1.1 = 3) &&
          decide (p0.2.1.length = q.1.1.length + 1) && decide (p1.2.1.length = q.1.1.length + 1) &&
          decide (k ≤ (unpackList (unpairRaw q.1.2).2.1).2.2.length) &&
          decide (r ≤ k) && decide (k ≤ r + p.eval q.1.1.length) &&
          chkR p1.2.1 p1.2.2) := by
      have qN : IsPolyTime (fun q : A × List Bool => q.1.1.length) :=
        isPolyTime_comp (f := fun q : A × List Bool => q.1) (g := fun a : A => a.1.length) isPolyTime_fst hN
      have qN1 : IsPolyTime (fun q : A × List Bool => q.1.1.length + 1) :=
        combineP qN (isPolyTime_const 1) isPolyTime_addNat
      have qSLen : IsPolyTime (fun q : A × List Bool => (unpackList (unpairRaw q.1.2).2.1).2.2.length) :=
        isPolyTime_comp (f := fun q : A × List Bool => q.1)
          (g := fun a : A => (unpackList (unpairRaw a.2).2.1).2.2.length) isPolyTime_fst hSLen
      have qPN : IsPolyTime (fun q : A × List Bool => p.eval q.1.1.length) :=
        isPolyTime_comp qN (isPolyTime_evalPoly p)
      have qP0 : IsPolyTime (fun q : A × List Bool => unpairRaw q.2) := isPolyTime_comp isPolyTime_snd isPolyTime_unpairRaw
      have qP01 : IsPolyTime (fun q : A × List Bool => (unpairRaw q.2).1) := isPolyTime_comp qP0 isPolyTime_fst
      have qKb : IsPolyTime (fun q : A × List Bool => (unpairRaw q.2).2.1) :=
        isPolyTime_comp (isPolyTime_comp qP0 isPolyTime_snd) isPolyTime_fst
      have qP1 : IsPolyTime (fun q : A × List Bool => unpairRaw (unpairRaw q.2).2.2) :=
        isPolyTime_comp (isPolyTime_comp (isPolyTime_comp qP0 isPolyTime_snd) isPolyTime_snd) isPolyTime_unpairRaw
      have qP11 : IsPolyTime (fun q : A × List Bool => (unpairRaw (unpairRaw q.2).2.2).1) :=
        isPolyTime_comp qP1 isPolyTime_fst
      have qRb : IsPolyTime (fun q : A × List Bool => (unpairRaw (unpairRaw q.2).2.2).2.1) :=
        isPolyTime_comp (isPolyTime_comp qP1 isPolyTime_snd) isPolyTime_fst
      have qWR : IsPolyTime (fun q : A × List Bool => (unpairRaw (unpairRaw q.2).2.2).2.2) :=
        isPolyTime_comp (isPolyTime_comp qP1 isPolyTime_snd) isPolyTime_snd
      have qK : IsPolyTime (fun q : A × List Bool => bitsToNat (unpairRaw q.2).2.1) :=
        isPolyTime_comp qKb isPolyTime_bitsToNat
      have qR : IsPolyTime (fun q : A × List Bool => bitsToNat (unpairRaw (unpairRaw q.2).2.2).2.1) :=
        isPolyTime_comp qRb isPolyTime_bitsToNat
      exact combineP (combineP (combineP (combineP (combineP (combineP (combineP
        (combineP qP01 (isPolyTime_const 3) isPolyTime_eqNat)
        (combineP qP11 (isPolyTime_const 3) isPolyTime_eqNat) isPolyTime_and)
        (combineP (isPolyTime_comp qKb isPolyTime_listLength) qN1 isPolyTime_eqNat) isPolyTime_and)
        (combineP (isPolyTime_comp qRb isPolyTime_listLength) qN1 isPolyTime_eqNat) isPolyTime_and)
        (combineP qK qSLen isPolyTime_leNat) isPolyTime_and)
        (combineP qR qK isPolyTime_leNat) isPolyTime_and)
        (combineP qK (combineP qR qPN isPolyTime_addNat) isPolyTime_leNat) isPolyTime_and)
        (combineP qRb qWR hchkR) isPolyTime_and
    have hOkU := combineP
      (isPolyTime_allCtx hUList hItemU)
      (isPolyTime_comp (isPolyTime_comp hUList (isPolyTime_map hItemKey)) isPolyTime_strictlyInc)
      isPolyTime_and
    have hOkG := combineP (combineP (combineP
      (combineP hM (isPolyTime_comp hN (isPolyTime_evalPoly q)) isPolyTime_leNat)
      (combineP (isPolyTime_comp hGInp isPolyTime_listLength) hM isPolyTime_eqNat) isPolyTime_and)
      (isPolyTime_comp (isPolyTime_comp hGInp (isPolyTime_map isPolyTime_not)) isPolyTime_listAll) isPolyTime_and)
      (combineP hGInp hWG hchkG) isPolyTime_and
    exact combineP (combineP (combineP hOkStruct hOkS isPolyTime_and) hOkU isPolyTime_and) hOkG isPolyTime_and
  let Pwit : Polynomial ℕ :=
    Polynomial.C 12 + Polynomial.C 4 * Polynomial.X + pL + pR.comp (Polynomial.X + Polynomial.C 1) +
      pG.comp q + q
  refine inNEXP_of_polyTime_checker _ Pwit chkH4 hchkH4 ?_ ?_
  · -- Soundness: `chkH4 x w = true` implies the target predicate for `x`
    intro x w htrue
    dsimp only [chkH4] at htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
    obtain ⟨⟨⟨_, ⟨hSAll, hSInc⟩⟩, ⟨hUAll, hUInc⟩⟩, ⟨⟨⟨hMq, hGLen⟩, hGNot⟩, hGChk⟩⟩ := htrue
    set sList := (unpackList (unpairRaw w).2.1).2.2
    set uList := (unpackList (unpairRaw (unpairRaw w).2.2).2.1).2.2
    set gInp := (unpairRaw (unpairRaw (unpairRaw w).2.2).2.2).2.1
    set wG := (unpairRaw (unpairRaw (unpairRaw w).2.2).2.2).2.2
    let sVals : List (List Bool) := sList.map (fun item => (unpairRaw item).2.1)
    let uVals : List ℕ := uList.map (fun item => bitsToNat (unpairRaw item).2.1)
    have hSKeyNodup : (sVals.map bitsToNat).Nodup := by
      have hmap : sVals.map bitsToNat = sList.map (fun item => bitsToNat (unpairRaw item).2.1) := by
        simp [sVals, List.map_map]
      rw [hmap]
      exact strictlyInc_nodup hSInc
    have hSNodup : sVals.Nodup := List.Nodup.of_map bitsToNat hSKeyNodup
    have hUNodup : uVals.Nodup := strictlyInc_nodup hUInc
    let s : Finset (List Bool) := sVals.toFinset
    let u : Finset ℕ := uVals.toFinset
    have hsCard : s.card = sList.length := by
      rw [List.toFinset_card_of_nodup hSNodup]; simp [sVals]
    have huCard : u.card = uList.length := by
      rw [List.toFinset_card_of_nodup hUNodup]; simp [uVals]
    rw [listAll_eq_true] at hSAll hUAll
    refine ⟨s, u, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [List.mem_toFinset] at hz
      rcases List.mem_map.mp hz with ⟨item, hitem, rfl⟩
      have h := hSAll _ (List.mem_map.mpr ⟨item, hitem, rfl⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact ⟨h.1.1.2, hsoundL _ _ h.2⟩
    · intro k hk
      rw [List.mem_toFinset] at hk
      rcases List.mem_map.mp hk with ⟨item, hitem, rfl⟩
      have h := hUAll _ (List.mem_map.mpr ⟨item, hitem, rfl⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hrbLen⟩, hkLe⟩, hrLe⟩, hkUpper⟩, hRChk⟩ := h
      refine ⟨by rw [hsCard]; exact hkLe, bitsToNat (unpairRaw (unpairRaw item).2.2).2.1, hrLe, hkUpper, ?_⟩
      have hrbEq : (List.ofFn fun i : Fin (x.length + 1) =>
          (bitsToNat (unpairRaw (unpairRaw item).2.2).2.1).testBit i.val) =
          (unpairRaw (unpairRaw item).2.2).2.1 :=
        ofFnTestBit_bitsToNat_eq hrbLen
      rw [hrbEq]
      exact hsoundR _ _ hRChk
    · intro hx
      rw [List.mem_toFinset] at hx
      rcases List.mem_map.mp hx with ⟨item, hitem, heq⟩
      have h := hSAll _ (List.mem_map.mpr ⟨item, hitem, rfl⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h.1.2 heq
    · rw [huCard]; exact hMq
    · rw [huCard]
      have hgEq : gInp = List.replicate (Nat.pair x.length (uList.length + 1)) false :=
        replicate_false_of_all_not hGLen hGNot
      rw [← hgEq]
      exact hsoundG _ _ hGChk
  · -- Completeness: construct the canonical sorted packed witness `w` with `w.length ≤ 2 ^ Pwit.eval x.length`
    intro x ⟨s, u, hs, hu, hxs, hpairLe, hGTrue⟩
    let n := x.length
    have hsCardLe : s.card ≤ 2 ^ n := finset_card_le_two_pow s (fun z hz => (hs z hz).1)
    have huCardLe : u.card ≤ 2 ^ n + 1 := by
      have hsub : u ⊆ Finset.range (s.card + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hu k hk).1)
      have h1 := (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      omega
    -- Construct sorted witness entries for `s`
    let sNums : Finset ℕ := s.image bitsToNat
    have hsNumsCard : sNums.card = s.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      exact bitsToNat_inj_of_length_eq ((hs a ha).1.trans (hs b hb).1.symm) hab
    have hsNumLt : ∀ v ∈ sNums, v < 2 ^ n := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
      dsimp only [n]; rw [← (hs z hz).1]; exact bitsToNat_lt_two_pow z
    have hsNumMem : ∀ v ∈ sNums, ofFnTestBit n v ∈ s := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
      rw [ofFnTestBit_bitsToNat_eq (hs z hz).1]; exact hz
    let wLOf (v : ℕ) : List Bool :=
      if h : v ∈ sNums then Classical.choose (hcompL (ofFnTestBit n v) (hs _ (hsNumMem v h)).2) else []
    have hwLOf_spec : ∀ v ∈ sNums,
        (wLOf v).length ≤ 2 ^ pL.eval n ∧ chkL (ofFnTestBit n v) (wLOf v) = true := by
      intro v hv
      have hspec := Classical.choose_spec (hcompL (ofFnTestBit n v) (hs _ (hsNumMem v hv)).2)
      simp only [wLOf, hv, ↓reduceDIte, ofFnTestBit_length] at hspec ⊢
      exact hspec
    let sSorted : List ℕ := sNums.sort (· ≤ ·)
    let sList : List (List Bool) := sSorted.map (fun v => pair (ofFnTestBit n v) (wLOf v))
    have hsListLen : sList.length = s.card := by
      simp [sList, sSorted, hsNumsCard]
    -- Construct sorted witness entries for `u`
    let rOf (k : ℕ) : ℕ :=
      if h : k ∈ u then Classical.choose (hu k h).2 else 0
    have hrOf_spec : ∀ k ∈ u,
        rOf k ≤ k ∧ k ≤ rOf k + p.eval n ∧ R (ofFnTestBit (n + 1) (rOf k)) := by
      intro k hk
      have hspec := Classical.choose_spec (hu k hk).2
      simp only [rOf, hk, ↓reduceDIte]
      exact hspec
    let wROf (k : ℕ) : List Bool :=
      if h : k ∈ u then Classical.choose (hcompR (ofFnTestBit (n + 1) (rOf k)) (hrOf_spec k h).2.2) else []
    have hwROf_spec : ∀ k ∈ u,
        (wROf k).length ≤ 2 ^ pR.eval (n + 1) ∧ chkR (ofFnTestBit (n + 1) (rOf k)) (wROf k) = true := by
      intro k hk
      have hspec := Classical.choose_spec (hcompR (ofFnTestBit (n + 1) (rOf k)) (hrOf_spec k hk).2.2)
      simp only [wROf, hk, ↓reduceDIte, ofFnTestBit_length] at hspec ⊢
      exact hspec
    let uSorted : List ℕ := u.sort (· ≤ ·)
    let uList : List (List Bool) :=
      uSorted.map (fun k => pair (ofFnTestBit (n + 1) k) (pair (ofFnTestBit (n + 1) (rOf k)) (wROf k)))
    have huListLen : uList.length = u.card := by
      simp [uList, uSorted]
    -- Witness for `G`
    let m := Nat.pair n (u.card + 1)
    let gInp : List Bool := List.replicate m false
    obtain ⟨wG, hwGLen, hwGChk⟩ := hcompG gInp hGTrue
    have hwGLen' : wG.length ≤ 2 ^ (pG.comp q).eval n := by
      rw [List.length_replicate] at hwGLen
      rw [Polynomial.eval_comp]
      exact le_trans hwGLen (Nat.pow_le_pow_right (by decide) (poly_eval_mono pG hpairLe))
    let sRaw := packList sList
    let uRaw := packList uList
    let w := pair sRaw (pair uRaw (pair gInp wG))
    refine ⟨w, ?_, ?_⟩
    · -- Witness length bound: `w.length ≤ 2 ^ Pwit.eval n`
      have hsItemB : ∀ item ∈ sList, item.length ≤ 2 * n + 2 + 2 ^ pL.eval n := by
        intro item hitem
        rcases List.mem_map.mp hitem with ⟨v, hv, rfl⟩
        have hvS : v ∈ sNums := (Finset.mem_sort (· ≤ ·)).mp hv
        rw [pair_length, ofFnTestBit_length]
        have := (hwLOf_spec v hvS).1
        omega
      have huItemB : ∀ item ∈ uList, item.length ≤ 4 * n + 8 + 2 ^ pR.eval (n + 1) := by
        intro item hitem
        rcases List.mem_map.mp hitem with ⟨k, hk, rfl⟩
        have hkU : k ∈ u := (Finset.mem_sort (· ≤ ·)).mp hk
        rw [pair_length, pair_length, ofFnTestBit_length, ofFnTestBit_length]
        have := (hwROf_spec k hkU).1
        omega
      have hsRawB : sRaw.length ≤ 2 ^ n * (4 * n + 6 + 2 * 2 ^ pL.eval n) := by
        have h1 := packList_length_le sList (2 * n + 2 + 2 ^ pL.eval n) hsItemB
        rw [hsListLen] at h1
        have h2 : s.card * (2 * (2 * n + 2 + 2 ^ pL.eval n) + 2) ≤ 2 ^ n * (2 * (2 * n + 2 + 2 ^ pL.eval n) + 2) :=
          Nat.mul_le_mul_right _ hsCardLe
        nlinarith
      have huRawB : uRaw.length ≤ (2 ^ n + 1) * (8 * n + 18 + 2 * 2 ^ pR.eval (n + 1)) := by
        have h1 := packList_length_le uList (4 * n + 8 + 2 ^ pR.eval (n + 1)) huItemB
        rw [huListLen] at h1
        have h2 : u.card * (2 * (4 * n + 8 + 2 ^ pR.eval (n + 1)) + 2) ≤
            (2 ^ n + 1) * (2 * (4 * n + 8 + 2 ^ pR.eval (n + 1)) + 2) :=
          Nat.mul_le_mul_right _ huCardLe
        nlinarith
      have hwLen : w.length = 2 * sRaw.length + 2 + (2 * uRaw.length + 2 + (2 * m + 2 + wG.length)) := by
        simp [w, pair_length, gInp]
      set A := pL.eval n
      set B := pR.eval (n + 1)
      set C := (pG.comp q).eval n
      set D := q.eval n
      have hPwitEval : Pwit.eval n = 12 + 4 * n + A + B + C + D := by
        simp [Pwit, A, B, C, D, Polynomial.eval_comp]
      have h4n6 : 4 * n + 6 ≤ 2 ^ (2 * n + 3) := by
        have h2 : 2 ^ (2 * n + 3) = 2 * 2 ^ (2 * n + 2) := by rw [pow_succ']
        have h3 : 2 * n + 2 < 2 ^ (2 * n + 2) := Nat.lt_two_pow_self
        omega
      have h8n18 : 8 * n + 18 ≤ 2 ^ (3 * n + 5) := by
        have h1 : 3 * n + 2 < 2 ^ (3 * n + 2) := Nat.lt_two_pow_self
        have h2 : 2 ^ (3 * n + 5) = 8 * 2 ^ (3 * n + 2) := by
          rw [show 3 * n + 5 = (3 * n + 2) + 3 by omega, pow_add]; ring
        omega
      have hSbound : 2 * sRaw.length ≤ 2 ^ (3 * n + A + 6) := by
        have h1 : 4 * n + 6 + 2 * 2 ^ A ≤ 2 ^ (2 * n + A + 5) := by
          have ha : 2 ^ (2 * n + 3) ≤ 2 ^ (2 * n + A + 4) := Nat.pow_le_pow_right (by decide) (by omega)
          have hb : 2 * 2 ^ A ≤ 2 ^ (2 * n + A + 4) := by
            rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
          have hc : 2 ^ (2 * n + A + 5) = 2 ^ (2 * n + A + 4) + 2 ^ (2 * n + A + 4) := by
            rw [show 2 * n + A + 5 = (2 * n + A + 4) + 1 by omega, pow_succ]; omega
          omega
        calc 2 * sRaw.length
            ≤ 2 * (2 ^ n * (4 * n + 6 + 2 * 2 ^ A)) := Nat.mul_le_mul_left 2 hsRawB
          _ ≤ 2 * (2 ^ n * 2 ^ (2 * n + A + 5)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h1)
          _ = 2 ^ (3 * n + A + 6) := by
            rw [← pow_add, ← pow_succ']
            congr 1; omega
      have hUbound : 2 * uRaw.length ≤ 2 ^ (4 * n + B + 9) := by
        have h1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
          have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          rw [pow_succ]; omega
        have h2 : 8 * n + 18 + 2 * 2 ^ B ≤ 2 ^ (3 * n + B + 7) := by
          have ha : 2 ^ (3 * n + 5) ≤ 2 ^ (3 * n + B + 6) := Nat.pow_le_pow_right (by decide) (by omega)
          have hb : 2 * 2 ^ B ≤ 2 ^ (3 * n + B + 6) := by
            rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
          have hc : 2 ^ (3 * n + B + 7) = 2 ^ (3 * n + B + 6) + 2 ^ (3 * n + B + 6) := by
            rw [show 3 * n + B + 7 = (3 * n + B + 6) + 1 by omega, pow_succ]; omega
          omega
        calc 2 * uRaw.length
            ≤ 2 * ((2 ^ n + 1) * (8 * n + 18 + 2 * 2 ^ B)) := Nat.mul_le_mul_left 2 huRawB
          _ ≤ 2 * (2 ^ (n + 1) * 2 ^ (3 * n + B + 7)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
          _ = 2 ^ (4 * n + B + 9) := by
            rw [← pow_add, ← pow_succ']
            congr 1; omega
      have hGbound : 2 * m + wG.length + 6 ≤ 2 ^ (C + D + 5) := by
        have hmD : m ≤ D := hpairLe
        have hDpow : D ≤ 2 ^ D := le_of_lt Nat.lt_two_pow_self
        have h1 : 2 * D + 6 ≤ 2 ^ (D + 4) := by
          have h2d : 2 ^ (D + 4) = 16 * 2 ^ D := by rw [pow_add]; norm_num; ring
          have h1d : 1 ≤ 2 ^ D := Nat.one_le_two_pow
          omega
        have ha : 2 ^ (D + 4) ≤ 2 ^ (C + D + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        have hb : 2 ^ C ≤ 2 ^ (C + D + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        have hc : 2 ^ (C + D + 5) = 2 ^ (C + D + 4) + 2 ^ (C + D + 4) := by
          rw [show C + D + 5 = (C + D + 4) + 1 by omega, pow_succ]; omega
        omega
      have hE : 2 ^ (12 + 4 * n + A + B + C + D) = 4 * 2 ^ (10 + 4 * n + A + B + C + D) := by
        rw [show 12 + 4 * n + A + B + C + D = (10 + 4 * n + A + B + C + D) + 2 by omega, pow_add]; ring
      have hS' : 2 ^ (3 * n + A + 6) ≤ 2 ^ (10 + 4 * n + A + B + C + D) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hU' : 2 ^ (4 * n + B + 9) ≤ 2 ^ (10 + 4 * n + A + B + C + D) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hG' : 2 ^ (C + D + 5) ≤ 2 ^ (10 + 4 * n + A + B + C + D) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      change w.length ≤ 2 ^ Pwit.eval n
      rw [hPwitEval, hE, hwLen]
      omega
    · -- Verifier acceptance: `chkH4 x w = true`
      dsimp only [chkH4]
      simp only [w, sRaw, uRaw, unpairRaw_pair, unpackList_packList, List.isEmpty_nil,
        decide_true, Bool.and_true, Bool.true_and]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · -- `okS` listAll
        rw [listAll_eq_true]
        intro b hb
        rcases List.mem_map.mp hb with ⟨item, hitem, rfl⟩
        rcases List.mem_map.mp hitem with ⟨v, hv, rfl⟩
        have hvS : v ∈ sNums := (Finset.mem_sort (· ≤ ·)).mp hv
        rw [unpairRaw_pair]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, true_and]
        refine ⟨⟨ofFnTestBit_length n v, fun heq => hxs (heq ▸ hsNumMem v hvS)⟩, (hwLOf_spec v hvS).2⟩
      · -- `okS` strictlyInc
        have hmap : sList.map (fun item => bitsToNat (unpairRaw item).2.1) = sSorted := by
          simp only [sList, List.map_map]
          conv_rhs => rw [← List.map_id sSorted]
          apply List.map_congr_left
          intro v hv
          have hvS : v ∈ sNums := (Finset.mem_sort (· ≤ ·)).mp hv
          dsimp only [Function.comp_apply, id_eq]
          rw [unpairRaw_pair]
          exact bitsToNat_ofFnTestBit (hsNumLt v hvS)
        rw [hmap]
        exact strictlyInc_finset_sort sNums
      · -- `okU` listAll
        rw [listAll_eq_true]
        intro b hb
        rcases List.mem_map.mp hb with ⟨item, hitem, rfl⟩
        rcases List.mem_map.mp hitem with ⟨k, hk, rfl⟩
        have hkU : k ∈ u := (Finset.mem_sort (· ≤ ·)).mp hk
        have hkLt : k < 2 ^ (n + 1) := by
          have h1 := (hu k hkU).1
          have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          rw [pow_succ]; omega
        have hrSpec := hrOf_spec k hkU
        have hrLt : rOf k < 2 ^ (n + 1) := lt_of_le_of_lt hrSpec.1 hkLt
        rw [unpairRaw_pair, unpairRaw_pair]
        simp only [Bool.and_eq_true, decide_eq_true_eq, true_and, ofFnTestBit_length,
          bitsToNat_ofFnTestBit hkLt, bitsToNat_ofFnTestBit hrLt]
        exact ⟨⟨⟨⟨⟨rfl, rfl⟩, by rw [hsListLen]; exact (hu k hkU).1⟩, hrSpec.1⟩, hrSpec.2.1⟩, (hwROf_spec k hkU).2⟩
      · -- `okU` strictlyInc
        have hmap : uList.map (fun item => bitsToNat (unpairRaw item).2.1) = uSorted := by
          simp only [uList, List.map_map]
          conv_rhs => rw [← List.map_id uSorted]
          apply List.map_congr_left
          intro k hk
          have hkU : k ∈ u := (Finset.mem_sort (· ≤ ·)).mp hk
          have hkLt : k < 2 ^ (n + 1) := by
            have h1 := (hu k hkU).1
            have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
            rw [pow_succ]; omega
          dsimp only [Function.comp_apply, id_eq]
          rw [unpairRaw_pair]
          exact bitsToNat_ofFnTestBit hkLt
        rw [hmap]
        exact strictlyInc_finset_sort u
      · rw [huListLen]; exact hpairLe
      · rw [huListLen]; simp [gInp, m]; rfl
      · rw [listAll_eq_true]
        intro b hb
        rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
        rw [List.mem_replicate] at hc
        rw [hc.2]; rfl
      · exact hwGChk

end OMA.NEXP_H4.Main

theorem OMA.solution : OMA.R_nexp_vs_conexp_R1.H4 :=
  OMA.NEXP_H4.Main.prove_H4
