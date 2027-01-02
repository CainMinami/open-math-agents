import OMAReductions.R_dnf_deterministic_relative_counting_R1
import Mathlib

/-!
Deterministic Karp-Luby Additive-to-Relative DNF Counting Reduction

Proves `OMA.R_dnf_deterministic_relative_counting_R1.H2`: given any deterministic polynomial-time
additive approximator `g` for DNF model counting (`PolyTimeFun g`), constructs a deterministic
polynomial-time multiplicative `(1 +- 1/q)` approximator `g'` (`PolyTimeFun g'`).

Architecture:
- Part 1: Finite-alphabet-upgraded `PolyTimeLib` (MIT, Formal Conjectures / Robert Thomas Collins
  / @istamenkovic) and two-way `RawBits` <-> `List Bool` finite-alphabet TM2 bridge
  (`isPolyTime_of_polyTimeFun` and `polyTimeFun_of_isPolyTime`), allowing oracle calls to `g`
  directly via `isPolyTime_map`.
- Part 2: Pure Karp-Luby mathematics: term sanitization (`cleanDNF`), variable restriction
  (`freeVars`, `restrictDNF`), exact disjoint-union partition (`countSat_partition`), and exact
  rational error bound (`karp_luby_error_bound`).
- Part 3: Polynomial-time 2-bit symbol codecs (`pairBits`, `decodeInstancePoly`,
  `encodeInstancePoly`, `decodeRatPoly`, `encodeRatPoly`), full Karp-Luby verifier `karpLubyPoly`,
  correctness, `IsPolyTime` proof, and `theorem OMA.solution`.
-/

-- Step dnf-deterministic-relative-counting.R1.H2: hypothesis H2 of reduction dnf-deterministic-relative-counting.R1
-- Credit: @fullstackzach

/-! ## Part 1: Finite-Alphabet Polynomial-Time TM2 Library -/
-- PolyTime TM2 library: Formal Conjectures, Robert Thomas Collins (MIT), and @istamenkovic
-- Adapted here to carry `∀ k, Finite (m.tm.Γ k)` through every combinator.

namespace OMA.DnfRelCountH2.PT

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

end OMA.DnfRelCountH2.PT

/-! ## Part 3: Bridge from `IsPolyTime` to `PolyTimeBool` + Extra Combinators -/

namespace OMA.DnfRelCountH2.PolyBridge

open Computability Turing StateTransition OMA.DnfRelCountH2.PT
open OMA.DnfRelCountH2.PT.BitstringEncoding
open OMA.DnfRelCountH2.PT.ComplexityTheory
open OMA.DnfRelCountH2.PT.PolyTimeLib
open OMA.DnfRelCountH2.PT.PolyTimeRatLib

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
    (hg : OMA.S_dnf_deterministic_relative_counting.PolyTimeFun g) : IsPolyTime g := by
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
    OMA.S_dnf_deterministic_relative_counting.PolyTimeFun g := by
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

end OMA.DnfRelCountH2.PolyBridge

/-! ## Part 2: Karp-Luby Deterministic Reduction Mathematics -/

namespace OMA.DnfRelCountH2.Math

open OMA.S_dnf_deterministic_relative_counting

abbrev Lit := ℕ × Bool
abbrev Term := List Lit

def satTerm (n : ℕ) (t : Term) (a : Fin n → Bool) : Prop :=
  ∀ l ∈ t, ∃ h : l.1 < n, a ⟨l.1, h⟩ = l.2

def satDNF (n : ℕ) (φ : DNF) (a : Fin n → Bool) : Prop :=
  ∃ t ∈ φ, satTerm n t a

lemma countSat_eq_card (n : ℕ) (φ : DNF) :
    countSat n φ = Nat.card {a : Fin n → Bool // satDNF n φ a} := rfl

lemma foldl_and_eq_all {α : Type*} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x => acc && f x) init = (init && l.all f) := by
  induction l generalizing init with
  | nil => simp
  | cons x t ih => simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

lemma foldl_or_eq_any {α : Type*} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x => acc || f x) init = (init || l.any f) := by
  induction l generalizing init with
  | nil => simp
  | cons x t ih => simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

/-! ### 2.1 Term Consistency, Deduplication, and `cleanDNF` -/

def termConsistent (t : Term) : Bool :=
  t.foldl (fun acc l1 =>
    acc && t.foldl (fun acc2 l2 => acc2 && (!decide (l1.1 = l2.1) || decide (l1.2 = l2.2))) true) true

lemma termConsistent_iff (t : Term) :
    termConsistent t = true ↔ ∀ l1 ∈ t, ∀ l2 ∈ t, l1.1 = l2.1 → l1.2 = l2.2 := by
  unfold termConsistent
  rw [foldl_and_eq_all, Bool.true_and, List.all_eq_true]
  constructor
  · intro h l1 hl1 l2 hl2 hv
    have h1 := h l1 hl1
    rw [foldl_and_eq_all, Bool.true_and, List.all_eq_true] at h1
    have h2 := h1 l2 hl2
    simp only [hv, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
    exact h2
  · intro h l1 hl1
    rw [foldl_and_eq_all, Bool.true_and, List.all_eq_true]
    intro l2 hl2
    by_cases hv : l1.1 = l2.1
    · simp [hv, h l1 hl1 l2 hl2 hv]
    · simp [hv]

def hasVar (t : Term) (v : ℕ) : Bool :=
  t.foldl (fun acc l => acc || decide (l.1 = v)) false

lemma hasVar_iff (t : Term) (v : ℕ) :
    hasVar t v = true ↔ v ∈ t.map Prod.fst := by
  unfold hasVar
  rw [foldl_or_eq_any, Bool.false_or, List.any_eq_true]
  simp only [decide_eq_true_eq, List.mem_map]

def dedupStep (acc : Term) (l : Lit) : Term :=
  if hasVar acc l.1 then acc else acc ++ [l]

def dedupTerm (t : Term) : Term :=
  t.foldl dedupStep []

lemma foldl_dedupStep_spec (t acc : Term)
    (hnd : (acc.map Prod.fst).Nodup) :
    let res := t.foldl dedupStep acc
    (res.map Prod.fst).Nodup ∧
    (∀ l ∈ acc, l ∈ res) ∧
    (∀ l ∈ res, l ∈ acc ∨ l ∈ t) ∧
    (∀ l ∈ t, l.1 ∈ res.map Prod.fst) := by
  induction t generalizing acc with
  | nil =>
    exact ⟨hnd, fun _ h => h, fun _ h => Or.inl h, fun _ h => nomatch h⟩
  | cons x rest ih =>
    simp only [List.foldl_cons]
    by_cases hv : hasVar acc x.1 = true
    · have hstep : dedupStep acc x = acc := if_pos hv
      rw [hstep]
      obtain ⟨h1, h2, h3, h4⟩ := ih acc hnd
      refine ⟨h1, h2, fun l hl => ?_, fun l hl => ?_⟩
      · rcases h3 l hl with ha | hr
        · exact Or.inl ha
        · exact Or.inr (List.mem_cons_of_mem x hr)
      · rcases List.mem_cons.mp hl with rfl | hr
        · obtain ⟨y, hy, hyv⟩ := List.mem_map.mp ((hasVar_iff acc l.1).mp hv)
          exact List.mem_map.mpr ⟨y, h2 y hy, hyv⟩
        · exact h4 l hr
    · have hstep : dedupStep acc x = acc ++ [x] := if_neg hv
      rw [hstep]
      have hnotmem : x.1 ∉ acc.map Prod.fst := fun hm => hv ((hasVar_iff acc x.1).mpr hm)
      have hnd' : ((acc ++ [x]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨hnd, List.nodup_singleton x.1, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnotmem ha⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih (acc ++ [x]) hnd'
      refine ⟨h1, fun l hl => h2 l (List.mem_append_left [x] hl), fun l hl => ?_, fun l hl => ?_⟩
      · rcases h3 l hl with ha | hr
        · rcases List.mem_append.mp ha with ha1 | ha2
          · exact Or.inl ha1
          · simp only [List.mem_singleton] at ha2; subst ha2; exact Or.inr (List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem x hr)
      · rcases List.mem_cons.mp hl with rfl | hr
        · exact List.mem_map.mpr ⟨l, h2 l (by simp), rfl⟩
        · exact h4 l hr

lemma dedupTerm_nodup (t : Term) : ((dedupTerm t).map Prod.fst).Nodup :=
  (foldl_dedupStep_spec t [] List.nodup_nil).1

lemma dedupTerm_subset (t : Term) : ∀ l ∈ dedupTerm t, l ∈ t := by
  intro l hl
  rcases (foldl_dedupStep_spec t [] List.nodup_nil).2.2.1 l hl with h | h
  · cases h
  · exact h

lemma dedupTerm_mem_of_consistent (t : Term) (hc : termConsistent t = true) :
    ∀ l ∈ t, l ∈ dedupTerm t := by
  intro l hl
  have hmemv := (foldl_dedupStep_spec t [] List.nodup_nil).2.2.2 l hl
  obtain ⟨y, hy, hyv⟩ := List.mem_map.mp hmemv
  have hyt : y ∈ t := dedupTerm_subset t y hy
  have hpol : y.2 = l.2 := (termConsistent_iff t).mp hc y hyt l hl hyv
  have heq : y = l := Prod.ext hyv hpol
  exact heq ▸ hy

def cleanDNF (φ : DNF) : DNF :=
  φ.flatMap (fun t => if termConsistent t then [dedupTerm t] else [])

lemma cleanDNF_nodup (φ : DNF) : ∀ t ∈ cleanDNF φ, (t.map Prod.fst).Nodup := by
  intro t ht
  simp only [cleanDNF, List.mem_flatMap] at ht
  obtain ⟨t0, _, ht'⟩ := ht
  split_ifs at ht'
  · simp only [List.mem_singleton] at ht'; subst ht'; exact dedupTerm_nodup t0
  · cases ht'

lemma cleanDNF_vars_lt {n : ℕ} {φ : DNF} (hvars : ∀ t ∈ φ, ∀ l ∈ t, l.1 < n) :
    ∀ t ∈ cleanDNF φ, ∀ l ∈ t, l.1 < n := by
  intro t ht l hl
  simp only [cleanDNF, List.mem_flatMap] at ht
  obtain ⟨t0, ht0, ht'⟩ := ht
  split_ifs at ht'
  · simp only [List.mem_singleton] at ht'; subst ht'
    exact hvars t0 ht0 l (dedupTerm_subset t0 l hl)
  · cases ht'

lemma satDNF_cleanDNF (n : ℕ) (φ : DNF) (a : Fin n → Bool) :
    satDNF n (cleanDNF φ) a ↔ satDNF n φ a := by
  constructor
  · rintro ⟨t, ht, hsat⟩
    simp only [cleanDNF, List.mem_flatMap] at ht
    obtain ⟨t0, ht0, ht'⟩ := ht
    split_ifs at ht' with hc
    · simp only [List.mem_singleton] at ht'; subst ht'
      exact ⟨t0, ht0, fun l hl => hsat l (dedupTerm_mem_of_consistent t0 hc l hl)⟩
    · cases ht'
  · rintro ⟨t0, ht0, hsat⟩
    have hc : termConsistent t0 = true := by
      rw [termConsistent_iff]
      intro l1 hl1 l2 hl2 hv
      obtain ⟨h1, ha1⟩ := hsat l1 hl1
      obtain ⟨h2, ha2⟩ := hsat l2 hl2
      have hfin : (⟨l1.1, h1⟩ : Fin n) = ⟨l2.1, h2⟩ := Fin.ext hv
      rw [← ha1, ← ha2, hfin]
    refine ⟨dedupTerm t0, ?_, fun l hl => hsat l (dedupTerm_subset t0 l hl)⟩
    simp only [cleanDNF, List.mem_flatMap]
    exact ⟨t0, ht0, by simp [hc]⟩

lemma countSat_cleanDNF (n : ℕ) (φ : DNF) : countSat n (cleanDNF φ) = countSat n φ := by
  simp only [countSat_eq_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => satDNF_cleanDNF n φ a)

/-! ### 2.2 Variable Lookup, Free Variables, Restriction, and Exact Disjoint Partition -/

def lookupVarStep (v : ℕ) (st : Bool × Bool) (l : Lit) : Bool × Bool :=
  if st.1 then st else if decide (l.1 = v) then (true, l.2) else st

def lookupVar (t : Term) (v : ℕ) : Bool × Bool :=
  t.foldl (lookupVarStep v) (false, false)

lemma foldl_lookupVarStep_true (v : ℕ) (t : Term) (b : Bool) :
    t.foldl (lookupVarStep v) (true, b) = (true, b) := by
  induction t with
  | nil => rfl
  | cons l rest ih => simp [List.foldl_cons, lookupVarStep, ih]

lemma lookupVar_spec (t : Term) (v : ℕ) :
    ((lookupVar t v).1 = true → (v, (lookupVar t v).2) ∈ t) ∧
    (v ∉ t.map Prod.fst → lookupVar t v = (false, false)) ∧
    ((t.map Prod.fst).Nodup → ∀ b, (v, b) ∈ t → lookupVar t v = (true, b)) := by
  unfold lookupVar
  induction t with
  | nil => simp
  | cons l rest ih =>
    simp only [List.foldl_cons, lookupVarStep, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.nodup_cons, List.mem_cons]
    by_cases hv : l.1 = v
    · rw [if_pos (decide_eq_true hv), foldl_lookupVarStep_true]
      refine ⟨fun _ => Or.inl (Prod.ext hv.symm rfl), fun hnot => ?_, fun hnd b hb => ?_⟩
      · exfalso; exact hnot (Or.inl hv.symm)
      · rcases hb with rfl | hrest
        · rfl
        · exfalso; exact hnd.1 (hv.symm ▸ List.mem_map.mpr ⟨(v, b), hrest, rfl⟩)
    · rw [if_neg (by simp [hv])]
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨fun ht => Or.inr (h1 ht), fun hnot => h2 (fun hm => hnot (Or.inr hm)), fun hnd b hb => ?_⟩
      rcases hb with hEq | hrest
      · exfalso; exact hv (congrArg Prod.fst hEq.symm)
      · exact h3 hnd.2 b hrest

lemma lookupVar_fst_iff (t : Term) (v : ℕ) :
    (lookupVar t v).1 = true ↔ v ∈ t.map Prod.fst := by
  constructor
  · intro h
    have hm := (lookupVar_spec t v).1 h
    exact List.mem_map.mpr ⟨(v, (lookupVar t v).2), hm, rfl⟩
  · intro hm
    by_contra hne
    have hf : (lookupVar t v).1 = false := Bool.eq_false_iff.mpr hne
    -- Prove by induction that `v ∈ t.map Prod.fst → (lookupVar t v).1 = true`
    have haux : ∀ (u : Term), v ∈ u.map Prod.fst → (lookupVar u v).1 = true := by
      intro u
      induction u with
      | nil => intro h; cases h
      | cons l rest ihu =>
        intro h
        unfold lookupVar
        simp only [List.foldl_cons, lookupVarStep, Bool.false_eq_true, ↓reduceIte]
        by_cases hv : l.1 = v
        · simp [hv, foldl_lookupVarStep_true]
        · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
          simp only [List.map_cons, List.mem_cons] at h
          rcases h with hEq | hrest
          · exact absurd hEq.symm hv
          · exact ihu hrest
    exact hne (haux t hm)

def freeVars (n : ℕ) (t : Term) : List ℕ :=
  (List.range n).flatMap (fun v => if (lookupVar t v).1 then [] else [v])

lemma mem_freeVars (n : ℕ) (t : Term) (v : ℕ) :
    v ∈ freeVars n t ↔ v < n ∧ v ∉ t.map Prod.fst := by
  unfold freeVars
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨w, hw, hvw⟩
    split_ifs at hvw with hlu
    · cases hvw
    · simp only [List.mem_singleton] at hvw; subst hvw
      exact ⟨hw, fun hm => hlu ((lookupVar_fst_iff t v).mpr hm)⟩
  · rintro ⟨hvn, hnot⟩
    refine ⟨v, hvn, ?_⟩
    have hf : (lookupVar t v).1 = false := by
      rw [Bool.eq_false_iff]; intro ht; exact hnot ((lookupVar_fst_iff t v).mp ht)
    simp [hf]

lemma freeVars_nodup (n : ℕ) (t : Term) : (freeVars n t).Nodup := by
  have hsub : freeVars n t = (List.range n).filter (fun v => !(lookupVar t v).1) := by
    unfold freeVars
    have haux : ∀ (l : List ℕ),
        l.flatMap (fun v => if (lookupVar t v).1 then [] else [v]) =
        l.filter (fun v => !(lookupVar t v).1) := by
      intro l
      induction l with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.flatMap_cons, List.filter_cons, ih]
        cases (lookupVar t x).1 <;> simp
    exact haux (List.range n)
  rw [hsub]
  exact (List.nodup_range).filter _

def indexOfStep (v : ℕ) (st : Bool × ℕ) (x : ℕ) : Bool × ℕ :=
  if st.1 then st else if decide (x = v) then (true, st.2) else (false, st.2 + 1)

def indexOfVar (fv : List ℕ) (v : ℕ) : ℕ :=
  (fv.foldl (indexOfStep v) (false, 0)).2

lemma foldl_indexOfStep_true (v : ℕ) (l : List ℕ) (k : ℕ) :
    l.foldl (indexOfStep v) (true, k) = (true, k) := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp [List.foldl_cons, indexOfStep, ih]

lemma foldl_indexOfStep_spec (v : ℕ) (l : List ℕ) (k : ℕ) (hmem : v ∈ l) :
    let res := l.foldl (indexOfStep v) (false, k)
    res.1 = true ∧ k ≤ res.2 ∧ ∃ hlt : res.2 - k < l.length, l[res.2 - k]'hlt = v := by
  induction l generalizing k with
  | nil => cases hmem
  | cons x rest ih =>
    have hstep : indexOfStep v (false, k) x = if x = v then (true, k) else (false, k + 1) := by
      unfold indexOfStep; by_cases h : x = v <;> simp [h]
    rw [List.foldl_cons, hstep]
    by_cases hv : x = v
    · rw [if_pos hv, foldl_indexOfStep_true]
      dsimp only
      rw [Nat.sub_self]
      exact ⟨rfl, le_rfl, by simp, by simp [hv]⟩
    · rw [if_neg hv]
      have hrest : v ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hv
        · exact hr
      obtain ⟨h1, h2, hlt, hget⟩ := ih (k + 1) hrest
      have hsub : (rest.foldl (indexOfStep v) (false, k + 1)).2 - k =
          ((rest.foldl (indexOfStep v) (false, k + 1)).2 - (k + 1)) + 1 := by omega
      refine ⟨h1, by omega, by simp; omega, ?_⟩
      simpa [hsub] using hget

lemma indexOfVar_spec (fv : List ℕ) (v : ℕ) (hmem : v ∈ fv) :
    ∃ hlt : indexOfVar fv v < fv.length, fv[indexOfVar fv v]'hlt = v := by
  obtain ⟨_, _, hlt, hget⟩ := foldl_indexOfStep_spec v fv 0 hmem
  simpa only [indexOfVar, Nat.sub_zero] using ⟨hlt, hget⟩

lemma indexOfVar_getElem (fv : List ℕ) (hnd : fv.Nodup) (j : ℕ) (hj : j < fv.length) :
    indexOfVar fv (fv[j]'hj) = j := by
  obtain ⟨hlt, hget⟩ := indexOfVar_spec fv (fv[j]'hj) (List.getElem_mem hj)
  exact (List.Nodup.getElem_inj_iff hnd).mp hget

def restrictTerm (fv : List ℕ) (t s : Term) : List Term :=
  let contra := s.foldl (fun acc l =>
    acc || ((lookupVar t l.1).1 && !decide ((lookupVar t l.1).2 = l.2))) false
  if contra then []
  else [s.flatMap (fun l => if (lookupVar t l.1).1 then [] else [(indexOfVar fv l.1, l.2)])]

def restrictDNF (n : ℕ) (t : Term) (earlier : DNF) : DNF :=
  earlier.flatMap (restrictTerm (freeVars n t) t)

lemma restrictDNF_vars_lt {n : ℕ} {t : Term} {earlier : DNF}
    (hvars : ∀ s ∈ earlier, ∀ l ∈ s, l.1 < n) :
    ∀ s' ∈ restrictDNF n t earlier, ∀ l ∈ s', l.1 < (freeVars n t).length := by
  intro s' hs' l hl
  simp only [restrictDNF, List.mem_flatMap] at hs'
  obtain ⟨s, hs, hs''⟩ := hs'
  unfold restrictTerm at hs''
  dsimp only at hs''
  split_ifs at hs''
  · cases hs''
  · simp only [List.mem_singleton] at hs''; subst hs''
    simp only [List.mem_flatMap] at hl
    obtain ⟨l0, hl0, hl'⟩ := hl
    split_ifs at hl' with hlu
    · cases hl'
    · simp only [List.mem_singleton] at hl'; subst hl'
      have hmem : l0.1 ∈ freeVars n t := (mem_freeVars n t l0.1).mpr
        ⟨hvars s hs l0 hl0, fun hm => hlu ((lookupVar_fst_iff t l0.1).mpr hm)⟩
      exact (indexOfVar_spec (freeVars n t) l0.1 hmem).1

def extendAssign (n : ℕ) (t : Term) (a' : Fin (freeVars n t).length → Bool) : Fin n → Bool :=
  fun v =>
    if hlu : (lookupVar t v.1).1 = true then (lookupVar t v.1).2
    else
      have hmem : v.1 ∈ freeVars n t := (mem_freeVars n t v.1).mpr
        ⟨v.2, fun hm => hlu ((lookupVar_fst_iff t v.1).mpr hm)⟩
      a' ⟨indexOfVar (freeVars n t) v.1, (indexOfVar_spec (freeVars n t) v.1 hmem).1⟩

def projectAssign (n : ℕ) (t : Term) (a : Fin n → Bool) : Fin (freeVars n t).length → Bool :=
  fun j =>
    have hlt : (freeVars n t)[j.1] < n := ((mem_freeVars n t _).mp (List.getElem_mem j.2)).1
    a ⟨(freeVars n t)[j.1], hlt⟩

lemma extendAssign_satTerm {n : ℕ} {t : Term}
    (hnd : (t.map Prod.fst).Nodup) (hvars : ∀ l ∈ t, l.1 < n)
    (a' : Fin (freeVars n t).length → Bool) :
    satTerm n t (extendAssign n t a') := by
  rintro ⟨v, b⟩ hvb
  refine ⟨hvars (v, b) hvb, ?_⟩
  have hlu := (lookupVar_spec t v).2.2 hnd b hvb
  unfold extendAssign
  simp [hlu]

lemma project_extendAssign (n : ℕ) (t : Term) (a' : Fin (freeVars n t).length → Bool) :
    projectAssign n t (extendAssign n t a') = a' := by
  funext j
  unfold projectAssign extendAssign
  have hmem := List.getElem_mem j.2
  have hnot : (freeVars n t)[j.1] ∉ t.map Prod.fst := ((mem_freeVars n t _).mp hmem).2
  have hf : (lookupVar t (freeVars n t)[j.1]).1 ≠ true :=
    fun ht => hnot ((lookupVar_fst_iff t _).mp ht)
  rw [dif_neg hf]
  exact congrArg a' (Fin.ext (indexOfVar_getElem (freeVars n t) (freeVars_nodup n t) j.1 j.2))

lemma extend_projectAssign {n : ℕ} {t : Term} (a : Fin n → Bool) (hsat : satTerm n t a) :
    extendAssign n t (projectAssign n t a) = a := by
  funext v
  unfold extendAssign projectAssign
  by_cases hlu : (lookupVar t v.1).1 = true
  · rw [dif_pos hlu]
    have hmem := (lookupVar_spec t v.1).1 hlu
    obtain ⟨_, ha⟩ := hsat (v.1, (lookupVar t v.1).2) hmem
    exact ha.symm
  · rw [dif_neg hlu]
    have hmem : v.1 ∈ freeVars n t := (mem_freeVars n t v.1).mpr
      ⟨v.2, fun hm => hlu ((lookupVar_fst_iff t v.1).mpr hm)⟩
    exact congrArg a (Fin.ext (indexOfVar_spec (freeVars n t) v.1 hmem).2)

lemma satDNF_restrictDNF_iff {n : ℕ} {t : Term} {earlier : DNF}
    (hnd : (t.map Prod.fst).Nodup) (hvarsT : ∀ l ∈ t, l.1 < n)
    (hvarsE : ∀ s ∈ earlier, ∀ l ∈ s, l.1 < n)
    (a' : Fin (freeVars n t).length → Bool) :
    satDNF (freeVars n t).length (restrictDNF n t earlier) a' ↔
      satDNF n earlier (extendAssign n t a') := by
  have hsatT := extendAssign_satTerm hnd hvarsT a'
  constructor
  · rintro ⟨s', hs', hsat'⟩
    simp only [restrictDNF, List.mem_flatMap] at hs'
    obtain ⟨s, hs, hs''⟩ := hs'
    unfold restrictTerm at hs''
    dsimp only at hs''
    split_ifs at hs'' with hcontra
    · cases hs''
    · simp only [List.mem_singleton] at hs''; subst hs''
      refine ⟨s, hs, ?_⟩
      rintro ⟨v, b⟩ hvb
      have hvn : v < n := hvarsE s hs (v, b) hvb
      refine ⟨hvn, ?_⟩
      by_cases hlu : (lookupVar t v).1 = true
      · have hnotc : ((lookupVar t v).1 && !decide ((lookupVar t v).2 = b)) = false := by
          rw [foldl_or_eq_any, Bool.false_or] at hcontra
          have hall : ∀ l ∈ s, ((lookupVar t l.1).1 && !decide ((lookupVar t l.1).2 = l.2)) = false := by
            intro l hl
            by_contra hne
            have ht : ((lookupVar t l.1).1 && !decide ((lookupVar t l.1).2 = l.2)) = true :=
              Bool.eq_true_of_not_eq_false hne
            exact hcontra (List.any_eq_true.mpr ⟨l, hl, ht⟩)
          exact hall (v, b) hvb
        have hpol : (lookupVar t v).2 = b := by
          simp only [hlu, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq] at hnotc
          exact hnotc
        unfold extendAssign
        rw [dif_pos hlu]; exact hpol
      · have hlmem : (indexOfVar (freeVars n t) v, b) ∈
            s.flatMap (fun l => if (lookupVar t l.1).1 then [] else [(indexOfVar (freeVars n t) l.1, l.2)]) := by
          rw [List.mem_flatMap]
          exact ⟨(v, b), hvb, by simp [hlu]⟩
        obtain ⟨hidx, ha'⟩ := hsat' _ hlmem
        unfold extendAssign
        rw [dif_neg hlu]
        exact ha'
  · rintro ⟨s, hs, hsat⟩
    have hnotc : s.foldl (fun acc l =>
        acc || ((lookupVar t l.1).1 && !decide ((lookupVar t l.1).2 = l.2))) false = false := by
      rw [foldl_or_eq_any, Bool.false_or, Bool.eq_false_iff]
      intro hany
      rw [List.any_eq_true] at hany
      rcases hany with ⟨⟨v, b⟩, hvb, hc⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      obtain ⟨hlu, hne⟩ := hc
      obtain ⟨hv1, ha1⟩ := hsat (v, b) hvb
      have hmemT := (lookupVar_spec t v).1 hlu
      obtain ⟨hv2, ha2⟩ := hsatT (v, (lookupVar t v).2) hmemT
      exact hne (ha2.symm.trans ha1)
    let s' := s.flatMap (fun l => if (lookupVar t l.1).1 then [] else [(indexOfVar (freeVars n t) l.1, l.2)])
    refine ⟨s', ?_, ?_⟩
    · simp only [restrictDNF, List.mem_flatMap]
      exact ⟨s, hs, by unfold restrictTerm; simp [hnotc, s']⟩
    · intro l hl
      simp only [s', List.mem_flatMap] at hl
      obtain ⟨⟨v, b⟩, hvb, hl'⟩ := hl
      split_ifs at hl' with hlu
      · cases hl'
      · simp only [List.mem_singleton] at hl'; subst hl'
        have hmem : v ∈ freeVars n t := (mem_freeVars n t v).mpr
          ⟨hvarsE s hs (v, b) hvb, fun hm => hlu ((lookupVar_fst_iff t v).mpr hm)⟩
        obtain ⟨hvn, ha⟩ := hsat (v, b) hvb
        refine ⟨(indexOfVar_spec (freeVars n t) v hmem).1, ?_⟩
        unfold extendAssign at ha
        rw [dif_neg hlu] at ha
        exact ha

lemma card_satTerm {n : ℕ} {t : Term}
    (hnd : (t.map Prod.fst).Nodup) (hvars : ∀ l ∈ t, l.1 < n) :
    Nat.card {a : Fin n → Bool // satTerm n t a} = 2 ^ (freeVars n t).length := by
  let e : (Fin (freeVars n t).length → Bool) ≃ {a : Fin n → Bool // satTerm n t a} :=
    { toFun := fun a' => ⟨extendAssign n t a', extendAssign_satTerm hnd hvars a'⟩
      invFun := fun a => projectAssign n t a.1
      left_inv := fun a' => project_extendAssign n t a'
      right_inv := fun a => Subtype.ext (extend_projectAssign a.1 a.2) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma card_satTerm_and_satDNF {n : ℕ} {t : Term} {earlier : DNF}
    (hnd : (t.map Prod.fst).Nodup) (hvarsT : ∀ l ∈ t, l.1 < n)
    (hvarsE : ∀ s ∈ earlier, ∀ l ∈ s, l.1 < n) :
    Nat.card {a : Fin n → Bool // satTerm n t a ∧ satDNF n earlier a} =
      countSat (freeVars n t).length (restrictDNF n t earlier) := by
  let e : {a' : Fin (freeVars n t).length → Bool // satDNF (freeVars n t).length (restrictDNF n t earlier) a'} ≃
      {a : Fin n → Bool // satTerm n t a ∧ satDNF n earlier a} :=
    { toFun := fun a' => ⟨extendAssign n t a'.1, extendAssign_satTerm hnd hvarsT a'.1,
        (satDNF_restrictDNF_iff hnd hvarsT hvarsE a'.1).mp a'.2⟩
      invFun := fun a => ⟨projectAssign n t a.1,
        (satDNF_restrictDNF_iff hnd hvarsT hvarsE (projectAssign n t a.1)).mpr
          (by rw [extend_projectAssign a.1 a.2.1]; exact a.2.2)⟩
      left_inv := fun a' => Subtype.ext (project_extendAssign n t a'.1)
      right_inv := fun a => Subtype.ext (extend_projectAssign a.1 a.2.1) }
  rw [countSat_eq_card, Nat.card_congr e]

lemma countSat_le_two_pow (n : ℕ) (φ : DNF) : countSat n φ ≤ 2 ^ n := by
  classical
  rw [countSat_eq_card, Nat.card_eq_fintype_card]
  calc Fintype.card {a : Fin n → Bool // satDNF n φ a}
      ≤ Fintype.card (Fin n → Bool) := Fintype.card_subtype_le _
    _ = 2 ^ n := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma countSat_snoc {n : ℕ} {t : Term} {earlier : DNF}
    (hnd : (t.map Prod.fst).Nodup) (hvarsT : ∀ l ∈ t, l.1 < n)
    (hvarsE : ∀ s ∈ earlier, ∀ l ∈ s, l.1 < n) :
    countSat n (earlier ++ [t]) =
      countSat n earlier + (2 ^ (freeVars n t).length - countSat (freeVars n t).length (restrictDNF n t earlier)) := by
  classical
  have h1 : countSat n (earlier ++ [t]) + Nat.card {a : Fin n → Bool // satTerm n t a ∧ satDNF n earlier a} =
      countSat n earlier + Nat.card {a : Fin n → Bool // satTerm n t a} := by
    simp only [countSat_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsat_eq : (Finset.univ.filter fun a : Fin n → Bool => satDNF n (earlier ++ [t]) a) =
        (Finset.univ.filter fun a => satDNF n earlier a) ∪ (Finset.univ.filter fun a => satTerm n t a) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [satDNF, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨s, hs | rfl, hsat⟩
        · exact Or.inl ⟨s, hs, hsat⟩
        · exact Or.inr hsat
      · rintro (⟨s, hs, hsat⟩ | hsat)
        · exact ⟨s, Or.inl hs, hsat⟩
        · exact ⟨t, Or.inr rfl, hsat⟩
    have hinter_eq : (Finset.univ.filter fun a : Fin n → Bool => satTerm n t a ∧ satDNF n earlier a) =
        (Finset.univ.filter fun a => satDNF n earlier a) ∩ (Finset.univ.filter fun a => satTerm n t a) := by
      ext a; simp [and_comm]
    rw [hsat_eq, hinter_eq]
    exact Finset.card_union_add_card_inter _ _
  rw [card_satTerm hnd hvarsT, card_satTerm_and_satDNF hnd hvarsT hvarsE] at h1
  have hle := countSat_le_two_pow (freeVars n t).length (restrictDNF n t earlier)
  omega

lemma two_pow_freeVars_le_countSat {n : ℕ} {t : Term} {terms : DNF}
    (ht : t ∈ terms) (hnd : (t.map Prod.fst).Nodup) (hvars : ∀ l ∈ t, l.1 < n) :
    2 ^ (freeVars n t).length ≤ countSat n terms := by
  classical
  rw [← card_satTerm hnd hvars, countSat_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_le_of_injective (fun a => ⟨a.1, ⟨t, ht, a.2⟩⟩)
  intro a b h
  exact Subtype.ext (Subtype.mk.inj h)

/-! ### 2.3 Subproblem List Builder and Exact Rational Error Bound -/

def buildSubsStep (n : ℕ) (st : DNF × List (List Bool × DNF)) (t : Term) :
    DNF × List (List Bool × DNF) :=
  let fv := freeVars n t
  (st.1 ++ [t], st.2 ++ [(fv.map (fun _ => true), restrictDNF n t st.1)])

def buildSubs (n : ℕ) (terms : DNF) : List (List Bool × DNF) :=
  (terms.foldl (buildSubsStep n) ([], [])).2

lemma foldl_buildSubsStep_fst (n : ℕ) (terms earlier : DNF) (acc : List (List Bool × DNF)) :
    (terms.foldl (buildSubsStep n) (earlier, acc)).1 = earlier ++ terms := by
  induction terms generalizing earlier acc with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, buildSubsStep, ih, List.append_assoc, List.singleton_append]

lemma buildSubs_snoc (n : ℕ) (terms : DNF) (t : Term) :
    buildSubs n (terms ++ [t]) =
      buildSubs n terms ++ [((freeVars n t).map (fun _ => true), restrictDNF n t terms)] := by
  unfold buildSubs
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h1 := foldl_buildSubsStep_fst n terms [] []
  simp only [List.nil_append] at h1
  change (terms.foldl (buildSubsStep n) ([], [])).2 ++
      [((freeVars n t).map (fun _ => true), restrictDNF n t (terms.foldl (buildSubsStep n) ([], [])).1)] = _
  rw [h1]

lemma buildSubs_length (n : ℕ) (terms : DNF) : (buildSubs n terms).length = terms.length := by
  induction terms using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simp [buildSubs_snoc, ih]

lemma buildSubs_spec (n : ℕ) (terms : DNF)
    (hnd : ∀ t ∈ terms, (t.map Prod.fst).Nodup)
    (hvars : ∀ t ∈ terms, ∀ l ∈ t, l.1 < n) :
    (∀ sub ∈ buildSubs n terms,
      sub.1 = List.replicate sub.1.length true ∧
      (∀ s ∈ sub.2, ∀ l ∈ s, l.1 < sub.1.length) ∧
      countSat sub.1.length sub.2 ≤ 2 ^ sub.1.length ∧
      2 ^ sub.1.length ≤ countSat n terms) ∧
    countSat n terms = ((buildSubs n terms).map (fun sub => 2 ^ sub.1.length - countSat sub.1.length sub.2)).sum := by
  induction terms using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ h => by simp [buildSubs] at h, ?_⟩
    rw [countSat_eq_card]
    have hempty : IsEmpty {a : Fin n → Bool // satDNF n [] a} := ⟨fun ⟨_, t, ht, _⟩ => nomatch ht⟩
    simp [buildSubs]
  | append_singleton xs x ih =>
    have hndXs : ∀ t ∈ xs, (t.map Prod.fst).Nodup := fun t ht => hnd t (List.mem_append_left _ ht)
    have hvarsXs : ∀ t ∈ xs, ∀ l ∈ t, l.1 < n := fun t ht => hvars t (List.mem_append_left _ ht)
    have hndX : (x.map Prod.fst).Nodup := hnd x (by simp)
    have hvarsX : ∀ l ∈ x, l.1 < n := hvars x (by simp)
    obtain ⟨ihAll, ihSum⟩ := ih hndXs hvarsXs
    have hmono : countSat n xs ≤ countSat n (xs ++ [x]) := by
      rw [countSat_snoc hndX hvarsX hvarsXs]; omega
    rw [buildSubs_snoc]
    refine ⟨?_, ?_⟩
    · intro sub hsub
      rcases List.mem_append.mp hsub with h1 | h2
      · obtain ⟨a1, a2, a3, a4⟩ := ihAll sub h1
        exact ⟨a1, a2, a3, le_trans a4 hmono⟩
      · simp only [List.mem_singleton] at h2; subst h2
        dsimp only
        have hrep : (freeVars n x).map (fun _ => true) = List.replicate (freeVars n x).length true := by
          induction (freeVars n x) with
          | nil => rfl
          | cons _ r ihr => simp [List.replicate_succ, ihr]
        have hlen : ((freeVars n x).map (fun _ => true)).length = (freeVars n x).length := List.length_map _
        rw [hlen]
        exact ⟨hrep, restrictDNF_vars_lt hvarsXs, countSat_le_two_pow _ _,
          two_pow_freeVars_le_countSat (by simp) hndX hvarsX⟩
    · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← ihSum]
      have hlen : ((freeVars n x).map (fun _ => true)).length = (freeVars n x).length := List.length_map _
      rw [hlen]
      exact countSat_snoc hndX hvarsX hvarsXs

def ratSumStep (acc r : ℕ × ℕ) : ℕ × ℕ :=
  (acc.1 * r.2 + r.1 * acc.2, acc.2 * r.2)

def ratSum (rs : List (ℕ × ℕ)) : ℕ × ℕ :=
  rs.foldl ratSumStep (0, 1)

lemma foldl_ratSumStep_spec (rs : List (ℕ × ℕ)) (acc : ℕ × ℕ)
    (hacc : 0 < acc.2) (hrs : ∀ r ∈ rs, 0 < r.2) :
    let res := rs.foldl ratSumStep acc
    0 < res.2 ∧
    (res.1 : ℚ) / (res.2 : ℚ) =
      (acc.1 : ℚ) / (acc.2 : ℚ) + (rs.map (fun r => (r.1 : ℚ) / (r.2 : ℚ))).sum := by
  induction rs generalizing acc with
  | nil => simp [hacc]
  | cons r rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hrPos : 0 < r.2 := hrs r (by simp)
    have hstepPos : 0 < (ratSumStep acc r).2 := Nat.mul_pos hacc hrPos
    obtain ⟨h1, h2⟩ := ih (ratSumStep acc r) hstepPos (fun x hx => hrs x (by simp [hx]))
    refine ⟨h1, ?_⟩
    rw [h2]
    have ha0 : (acc.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr0 : (r.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold ratSumStep
    push_cast
    field_simp [ha0, hr0]
    ring

lemma ratSum_spec (rs : List (ℕ × ℕ)) (hrs : ∀ r ∈ rs, 0 < r.2) :
    0 < (ratSum rs).2 ∧
    ((ratSum rs).1 : ℚ) / ((ratSum rs).2 : ℚ) =
      (rs.map (fun r => (r.1 : ℚ) / (r.2 : ℚ))).sum := by
  obtain ⟨h1, h2⟩ := foldl_ratSumStep_spec rs (0, 1) (by omega) hrs
  simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add] at h2
  exact ⟨h1, h2⟩

lemma karp_luby_error_bound {m q C S U V : ℕ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hV : 0 < V)
    (hs : List (ℕ × (ℕ × (ℕ × ℕ)))) -- list of (n_i, (C_i, (u_i, v_i)))
    (hlen : hs.length = m)
    (hC : C = (hs.map (fun x => 2 ^ x.1 - x.2.1)).sum)
    (hS : S = (hs.map (fun x => 2 ^ x.1)).sum)
    (hSle : S ≤ m * C)
    (hUV : (U : ℚ) / (V : ℚ) = (hs.map (fun x => (x.2.2.1 : ℚ) / (x.2.2.2 : ℚ))).sum)
    (hEach : ∀ x ∈ hs, x.2.1 ≤ 2 ^ x.1 ∧
      |(x.2.2.1 : ℚ) / (x.2.2.2 : ℚ) - (x.2.1 : ℚ)| ≤ (2 : ℚ) ^ x.1 / ((m * q : ℕ) : ℚ)) :
    U ≤ S * V ∧
    (1 - 1 / (q : ℚ)) * (C : ℚ) ≤ ((S * V - U : ℕ) : ℚ) / (V : ℚ) ∧
    ((S * V - U : ℕ) : ℚ) / (V : ℚ) ≤ (1 + 1 / (q : ℚ)) * (C : ℚ) := by
  have hDiff : (S : ℚ) - (U : ℚ) / (V : ℚ) - (C : ℚ) =
      (hs.map (fun x => (x.2.1 : ℚ) - (x.2.2.1 : ℚ) / (x.2.2.2 : ℚ))).sum := by
    rw [hS, hUV, hC]
    have haux : ∀ (l : List (ℕ × (ℕ × (ℕ × ℕ)))),
        (∀ x ∈ l, x.2.1 ≤ 2 ^ x.1) →
        (((l.map (fun x => 2 ^ x.1)).sum : ℕ) : ℚ) -
          (l.map (fun x => (x.2.2.1 : ℚ) / (x.2.2.2 : ℚ))).sum -
          (((l.map (fun x => 2 ^ x.1 - x.2.1)).sum : ℕ) : ℚ) =
        (l.map (fun x => (x.2.1 : ℚ) - (x.2.2.1 : ℚ) / (x.2.2.2 : ℚ))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x rest ihl =>
        intro hx
        have hle := hx x (by simp)
        have hsub : ((2 ^ x.1 - x.2.1 : ℕ) : ℚ) = (2 ^ x.1 : ℚ) - (x.2.1 : ℚ) := by
          rw [Nat.cast_sub hle]; push_cast; rfl
        have hrec := ihl (fun y hy => hx y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hsub]
        linarith
    exact haux hs (fun x hx => (hEach x hx).1)
  have hAbs : |(S : ℚ) - (U : ℚ) / (V : ℚ) - (C : ℚ)| ≤ (C : ℚ) / (q : ℚ) := by
    rw [hDiff]
    have htri : ∀ (l : List (ℕ × (ℕ × (ℕ × ℕ)))),
        (∀ x ∈ l, |(x.2.2.1 : ℚ) / (x.2.2.2 : ℚ) - (x.2.1 : ℚ)| ≤ (2 : ℚ) ^ x.1 / ((m * q : ℕ) : ℚ)) →
        |(l.map (fun x => (x.2.1 : ℚ) - (x.2.2.1 : ℚ) / (x.2.2.2 : ℚ))).sum| ≤
          (((l.map (fun x => 2 ^ x.1)).sum : ℕ) : ℚ) / ((m * q : ℕ) : ℚ) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x rest ihl =>
        intro hl
        have h1 := hl x (by simp)
        rw [abs_sub_comm] at h1
        have h2 := ihl (fun y hy => hl y (by simp [hy]))
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_div]
        have h3 := abs_add_le ((x.2.1 : ℚ) - (x.2.2.1 : ℚ) / (x.2.2.2 : ℚ))
          ((rest.map (fun x => (x.2.1 : ℚ) - (x.2.2.1 : ℚ) / (x.2.2.2 : ℚ))).sum)
        linarith
    have hstep := htri hs (fun x hx => (hEach x hx).2)
    rw [← hS] at hstep
    have hmPos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
    have hqPos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (by omega)
    have hSleQ : (S : ℚ) ≤ (m : ℚ) * (C : ℚ) := by exact_mod_cast hSle
    have hbound : (S : ℚ) / ((m * q : ℕ) : ℚ) ≤ (C : ℚ) / (q : ℚ) := by
      push_cast
      rw [div_le_div_iff₀ (mul_pos hmPos hqPos) hqPos]
      nlinarith
    exact le_trans hstep hbound
  have hbounds := abs_le.mp hAbs
  have hqPos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (by omega)
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hCnonneg : (0 : ℚ) ≤ (C : ℚ) := Nat.cast_nonneg C
  have hLo : (1 - 1 / (q : ℚ)) * (C : ℚ) ≤ (S : ℚ) - (U : ℚ) / (V : ℚ) := by
    have : (1 - 1 / (q : ℚ)) * (C : ℚ) = (C : ℚ) - (C : ℚ) / (q : ℚ) := by ring
    linarith [hbounds.1]
  have hHi : (S : ℚ) - (U : ℚ) / (V : ℚ) ≤ (1 + 1 / (q : ℚ)) * (C : ℚ) := by
    have : (1 + 1 / (q : ℚ)) * (C : ℚ) = (C : ℚ) + (C : ℚ) / (q : ℚ) := by ring
    linarith [hbounds.2]
  have hnonneg : (0 : ℚ) ≤ (S : ℚ) - (U : ℚ) / (V : ℚ) := by
    have h1 : (0 : ℚ) ≤ 1 - 1 / (q : ℚ) := by
      have : 1 / (q : ℚ) ≤ 1 := by rw [div_le_one hqPos]; linarith
      linarith
    exact le_trans (mul_nonneg h1 hCnonneg) hLo
  have hVpos : (0 : ℚ) < (V : ℚ) := Nat.cast_pos.mpr hV
  have hUleQ : (U : ℚ) ≤ (S : ℚ) * (V : ℚ) := by
    have : (U : ℚ) / (V : ℚ) ≤ (S : ℚ) := by linarith
    exact (div_le_iff₀ hVpos).mp this
  have hUle : U ≤ S * V := by exact_mod_cast hUleQ
  have hCastEq : ((S * V - U : ℕ) : ℚ) / (V : ℚ) = (S : ℚ) - (U : ℚ) / (V : ℚ) := by
    rw [Nat.cast_sub hUle, Nat.cast_mul]
    have hVne : (V : ℚ) ≠ 0 := ne_of_gt hVpos
    field_simp [hVne]
  rw [hCastEq]
  exact ⟨hUle, hLo, hHi⟩

end OMA.DnfRelCountH2.Math

/-! ## Part 3: Polynomial-Time 2-Bit Codecs, `karpLubyPoly`, and `OMA.solution` -/

namespace OMA.DnfRelCountH2.Impl

open OMA.S_dnf_deterministic_relative_counting OMA.DnfRelCountH2.Math OMA.DnfRelCountH2.PT
open OMA.DnfRelCountH2.PT.BitstringEncoding
open OMA.DnfRelCountH2.PT.ComplexityTheory
open OMA.DnfRelCountH2.PT.PolyTimeLib
open OMA.DnfRelCountH2.PT.PolyTimeRatLib
open OMA.DnfRelCountH2.PolyBridge

/-! ### 3.0 Bit-Length Helpers, `natToBits`, `bitsToNat`, and `pairBits` -/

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

/-! ### 3.1 `pairBits`, `encodeRatPoly`, `decodeRatPoly` -/

private def pairBitsStep (st : Bool × (Bool × List (Bool × Bool))) (b : Bool) :
    Bool × (Bool × List (Bool × Bool)) :=
  if st.1 then (false, (false, [(st.2.1, b)] ++ st.2.2))
  else (true, (b, st.2.2))

private def pairBits (s : List Bool) : Bool × List (Bool × Bool) :=
  let st := s.foldl pairBitsStep (false, (false, []))
  (!st.1, st.2.2.reverse)

private lemma foldl_pairBitsStep_flatMap (ps : List (Bool × Bool)) (acc : List (Bool × Bool)) :
    (ps.flatMap (fun p => [p.1, p.2])).foldl pairBitsStep (false, (false, acc)) =
      (false, (false, ps.reverse ++ acc)) := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p t ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]
    have h1 : pairBitsStep (pairBitsStep (false, (false, acc)) p.1) p.2 = (false, (false, p :: acc)) := rfl
    rw [h1, ih (p :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma pairBits_flatMap (ps : List (Bool × Bool)) :
    pairBits (ps.flatMap (fun p => [p.1, p.2])) = (true, ps) := by
  unfold pairBits
  rw [foldl_pairBitsStep_flatMap, List.append_nil]
  dsimp only
  rw [List.reverse_reverse]
  rfl

private lemma foldl_pairBitsStep_len (s : List Bool) (st : Bool × (Bool × List (Bool × Bool))) :
    (s.foldl pairBitsStep st).2.2.length ≤ st.2.2.length + s.length := by
  induction s generalizing st with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 : (pairBitsStep st b).2.2.length ≤ st.2.2.length + 1 := by
      unfold pairBitsStep; split_ifs <;> simp
    have h2 := ih (pairBitsStep st b)
    omega

private lemma isPolyTime_pairBits : IsPolyTime pairBits := by
  let S := Bool × (Bool × List (Bool × Bool))
  have hSt : IsPolyTime (fun q : (Bool × S) × Bool => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hHas := isPolyTime_comp hSt isPolyTime_fst
  have hPend := isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_fst
  have hAcc := isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_snd
  have hStep : IsPolyTime (fun q : (Bool × S) × Bool => pairBitsStep q.1.2 q.2) :=
    isPolyTime_ite hHas
      (isPolyTime_pair (isPolyTime_const false)
        (isPolyTime_pair (isPolyTime_const false)
          (combineP (isPolyTime_comp (isPolyTime_pair hPend isPolyTime_snd) isPolyTime_singleton) hAcc isPolyTime_append)))
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair isPolyTime_snd hAcc))
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl pairBitsStep (false, (false, []))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (false, (false, ([] : List (Bool × Bool))))) hStep
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 10) ?_
    intro a done rem
    have hlen := foldl_pairBitsStep_len done (false, (false, []))
    have hdoneLe : 3 * done.length ≤ (bitEncode (a, done ++ rem)).length := by
      rw [bitEncode_pair_len, bitEncode_listBool_len, List.length_append]; omega
    change (bitEncode (done.foldl pairBitsStep (false, (false, [])))).length ≤ _
    rcases hst : done.foldl pairBitsStep (false, (false, [])) with ⟨h, pd, acc⟩
    rw [hst] at hlen; dsimp only at hlen
    have haccB : (bitEncode acc).length ≤ acc.length * (2 * 4 + 1) :=
      bitEncode_list_len_le acc 4 (fun q _ => by rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_bool_len])
    rw [bitEncode_pair_len, bitEncode_bool_len, bitEncode_pair_len, bitEncode_bool_len]
    simp only [List.length_nil, zero_add] at hlen
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hRun := combineP (isPolyTime_const false) isPolyTime_id hFold
  have hOut : IsPolyTime (fun st : S => (!st.1, st.2.2.reverse)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_not)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_reverse)
  unfold pairBits
  exact isPolyTime_comp hRun hOut

private def encodeRatPoly (p : ℕ × ℕ) : List Bool :=
  (Nat.bits p.1).flatMap (fun d => [true, d]) ++ [false, true] ++
    (Nat.bits p.2).flatMap (fun d => [true, d])

private lemma encodeRatPoly_eq (u v : ℕ) : encodeRatPoly (u, v) = encodeRat u v := rfl

private lemma isPolyTime_encodeRatPoly : IsPolyTime encodeRatPoly := by
  have hDigit : IsPolyTime (fun q : (ℕ × ℕ) × Bool => [true, q.2]) :=
    combineP (isPolyTime_const [true]) (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_append
  have hU := isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_natBits) hDigit
  have hV := isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_snd isPolyTime_natBits) hDigit
  unfold encodeRatPoly
  exact combineP (combineP hU (isPolyTime_const [false, true]) isPolyTime_append) hV isPolyTime_append

private def decRatStep (st : ℕ × (List Bool × List Bool)) (p : Bool × Bool) :
    ℕ × (List Bool × List Bool) :=
  if decide (st.1 = 0) then
    if p.1 then (0, ([p.2] ++ st.2.1, st.2.2))
    else if p.2 then (1, st.2)
    else (2, ([], []))
  else if decide (st.1 = 1) then
    if p.1 then (1, (st.2.1, [p.2] ++ st.2.2))
    else (2, ([], []))
  else (2, ([], []))

private def decodeRatPoly (s : List Bool) : ℕ × ℕ :=
  let pb := pairBits s
  if !pb.1 then (0, 1)
  else
    let st := pb.2.foldl decRatStep (0, ([], []))
    if decide (st.1 = 1) then (bitsToNat st.2.1.reverse, bitsToNat st.2.2.reverse) else (0, 1)

private lemma decodeRatPoly_encodeRat (u v : ℕ) : decodeRatPoly (encodeRat u v) = (u, v) := by
  have hfm : encodeRat u v =
      ((Nat.bits u).map (fun d => (true, d)) ++ [(false, true)] ++ (Nat.bits v).map (fun d => (true, d))).flatMap
        (fun p => [p.1, p.2]) := by
    unfold encodeRat digit endGroup
    simp only [List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
  have hmode0 : ∀ (bs acc : List Bool),
      (bs.map (fun d => (true, d))).foldl decRatStep (0, (acc, [])) = (0, (bs.reverse ++ acc, [])) := by
    intro bs
    induction bs with
    | nil => intro acc; rfl
    | cons d t ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have h1 : decRatStep (0, (acc, [])) (true, d) = (0, (d :: acc, [])) := rfl
      rw [h1, ih (d :: acc)]
  have hmode1 : ∀ (bs uAcc vAcc : List Bool),
      (bs.map (fun d => (true, d))).foldl decRatStep (1, (uAcc, vAcc)) = (1, (uAcc, bs.reverse ++ vAcc)) := by
    intro bs
    induction bs with
    | nil => intro uAcc vAcc; rfl
    | cons d t ih =>
      intro uAcc vAcc
      simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have h1 : decRatStep (1, (uAcc, vAcc)) (true, d) = (1, (uAcc, d :: vAcc)) := rfl
      rw [h1, ih uAcc (d :: vAcc)]
  unfold decodeRatPoly
  rw [hfm, pairBits_flatMap]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.foldl_append, List.foldl_cons,
    List.foldl_nil, hmode0, List.append_nil]
  have hsep : decRatStep (0, ((Nat.bits u).reverse, [])) (false, true) = (1, ((Nat.bits u).reverse, [])) := rfl
  rw [hsep, hmode1, List.append_nil]
  simp only [decide_true, ↓reduceIte, List.reverse_reverse, bitsToNat_bits]

private lemma isPolyTime_decodeRatPoly : IsPolyTime decodeRatPoly := by
  let S := ℕ × (List Bool × List Bool)
  have hSt : IsPolyTime (fun q : (Bool × S) × (Bool × Bool) => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hM := isPolyTime_comp hSt isPolyTime_fst
  have hP := isPolyTime_comp hSt isPolyTime_snd
  have hU := isPolyTime_comp hP isPolyTime_fst
  have hV := isPolyTime_comp hP isPolyTime_snd
  have hP1 : IsPolyTime (fun q : (Bool × S) × (Bool × Bool) => q.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hP2 : IsPolyTime (fun q : (Bool × S) × (Bool × Bool) => q.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hSing := isPolyTime_comp hP2 isPolyTime_singleton
  have hStep : IsPolyTime (fun q : (Bool × S) × (Bool × Bool) => decRatStep q.1.2 q.2) :=
    isPolyTime_ite (combineP hM (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat)
      (isPolyTime_ite hP1
        (isPolyTime_pair (isPolyTime_const (0 : ℕ)) (isPolyTime_pair (combineP hSing hU isPolyTime_append) hV))
        (isPolyTime_ite hP2 (isPolyTime_pair (isPolyTime_const (1 : ℕ)) hP)
          (isPolyTime_const ((2 : ℕ), (([] : List Bool), ([] : List Bool))))))
      (isPolyTime_ite (combineP hM (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat)
        (isPolyTime_ite hP1
          (isPolyTime_pair (isPolyTime_const (1 : ℕ)) (isPolyTime_pair hU (combineP hSing hV isPolyTime_append)))
          (isPolyTime_const ((2 : ℕ), (([] : List Bool), ([] : List Bool)))))
        (isPolyTime_const ((2 : ℕ), (([] : List Bool), ([] : List Bool)))))
  have hFold : IsPolyTime (fun p : Bool × List (Bool × Bool) => p.2.foldl decRatStep (0, ([], []))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), (([] : List Bool), ([] : List Bool)))) hStep
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 20) ?_
    intro a done rem
    have hinv : ∀ (l : List (Bool × Bool)) (st : S),
        st.1 ≤ 2 →
        (l.foldl decRatStep st).1 ≤ 2 ∧
        (l.foldl decRatStep st).2.1.length + (l.foldl decRatStep st).2.2.length ≤
          st.2.1.length + st.2.2.length + l.length := by
      intro l
      induction l with
      | nil => intro st h; exact ⟨h, by simp⟩
      | cons x t ih =>
        intro st h
        simp only [List.foldl_cons, List.length_cons]
        have hs1 : (decRatStep st x).1 ≤ 2 ∧
            (decRatStep st x).2.1.length + (decRatStep st x).2.2.length ≤ st.2.1.length + st.2.2.length + 1 := by
          unfold decRatStep; split_ifs <;> simp <;> omega
        have hs2 := ih (decRatStep st x) hs1.1
        exact ⟨hs2.1, by omega⟩
    have hi := hinv done (0, ([], [])) (by omega)
    have hdoneL : done.length ≤ (bitEncode (a, done ++ rem)).length := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 := bitEncode_snd_le a (done ++ rem)
      omega
    rcases hst : done.foldl decRatStep (0, ([], [])) with ⟨m, uR, vR⟩
    rw [hst] at hi; dsimp only at hi
    have hmB : (bitEncode m).length ≤ 2 := bitEncode_nat_le_of_lt_two_pow (by omega : m < 2 ^ 2)
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_listBool_len, bitEncode_listBool_len]
    simp only [List.length_nil, zero_add] at hi
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hOut : IsPolyTime (fun pb : Bool × List (Bool × Bool) =>
      if !pb.1 then (0, 1)
      else
        let st := pb.2.foldl decRatStep (0, ([], []))
        if decide (st.1 = 1) then (bitsToNat st.2.1.reverse, bitsToNat st.2.2.reverse) else (0, 1)) :=
    isPolyTime_ite (isPolyTime_comp isPolyTime_fst isPolyTime_not) (isPolyTime_const ((0 : ℕ), (1 : ℕ)))
      (isPolyTime_comp (combineP (isPolyTime_const false) isPolyTime_snd hFold)
        (isPolyTime_ite (combineP isPolyTime_fst (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat)
          (isPolyTime_pair
            (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_reverse) isPolyTime_bitsToNat)
            (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_reverse) isPolyTime_bitsToNat))
          (isPolyTime_const ((0 : ℕ), (1 : ℕ)))))
  unfold decodeRatPoly
  exact isPolyTime_comp isPolyTime_pairBits hOut

/-! ### 3.2 `encodeInstancePoly` and `decodeInstancePoly` -/

private def encodeInstancePoly (p : (List Bool × List Bool) × DNF) : List Bool :=
  p.1.1.flatMap (fun _ => [true, true]) ++ [false, true] ++
    p.1.2.flatMap (fun _ => [true, true]) ++ [false, true] ++
    p.2.flatMap (fun t =>
      t.flatMap (fun l => [true, l.2] ++ (Nat.bits l.1).flatMap (fun d => [true, d]) ++ [false, false]) ++
        [false, true])

private lemma encodeInstancePoly_eq (n q : ℕ) (φ : DNF) :
    encodeInstancePoly ((List.replicate n true, List.replicate q true), φ) = encodeInstance n q φ := by
  unfold encodeInstancePoly encodeInstance encodeLiteral digit endGroup
  have hrep : ∀ k : ℕ, (List.replicate k true).flatMap (fun _ => [true, true]) =
      (List.replicate k true).flatMap (fun d => [true, d]) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hrep n, hrep q]

private lemma isPolyTime_encodeInstancePoly : IsPolyTime encodeInstancePoly := by
  have hLit : IsPolyTime (fun l : Lit =>
      [true, l.2] ++ (Nat.bits l.1).flatMap (fun d => [true, d]) ++ [false, false]) :=
    combineP
      (combineP
        (combineP (isPolyTime_const [true]) (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_append)
        (isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_natBits)
          (combineP (isPolyTime_const [true]) (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_append))
        isPolyTime_append)
      (isPolyTime_const [false, false]) isPolyTime_append
  have hTerm : IsPolyTime (fun t : Term =>
      t.flatMap (fun l => [true, l.2] ++ (Nat.bits l.1).flatMap (fun d => [true, d]) ++ [false, false]) ++
        [false, true]) :=
    combineP (isPolyTime_flatMapCtx isPolyTime_id (isPolyTime_comp isPolyTime_snd hLit))
      (isPolyTime_const [false, true]) isPolyTime_append
  have hN := isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
    (isPolyTime_const (α := ((List Bool × List Bool) × DNF) × Bool) [true, true])
  have hQ := isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
    (isPolyTime_const (α := ((List Bool × List Bool) × DNF) × Bool) [true, true])
  have hPhi := isPolyTime_flatMapCtx isPolyTime_snd
    (isPolyTime_comp (isPolyTime_snd (α := (List Bool × List Bool) × DNF)) hTerm)
  unfold encodeInstancePoly
  exact combineP
    (combineP
      (combineP
        (combineP hN (isPolyTime_const [false, true]) isPolyTime_append)
        hQ isPolyTime_append)
      (isPolyTime_const [false, true]) isPolyTime_append)
    hPhi isPolyTime_append

private abbrev DecInstState :=
  ℕ × ((List Bool × List Bool) × (DNF × (Term × (Bool × List Bool))))

private def decInstErr : DecInstState := (4, (([], []), ([], ([], (false, [])))))

private def decInstStep (st : DecInstState) (p : Bool × Bool) : DecInstState :=
  let ph := st.1
  let nUn := st.2.1.1
  let qUn := st.2.1.2
  let termsRev := st.2.2.1
  let curTermRev := st.2.2.2.1
  let curPol := st.2.2.2.2.1
  let curBitsRev := st.2.2.2.2.2
  if decide (ph = 0) then
    if p.1 && p.2 then (0, (([true] ++ nUn, qUn), (termsRev, (curTermRev, (curPol, curBitsRev)))))
    else if !p.1 && p.2 then (1, ((nUn, qUn), (termsRev, (curTermRev, (curPol, curBitsRev)))))
    else decInstErr
  else if decide (ph = 1) then
    if p.1 && p.2 then (1, ((nUn, [true] ++ qUn), (termsRev, (curTermRev, (curPol, curBitsRev)))))
    else if !p.1 && p.2 then (2, ((nUn, qUn), (termsRev, (curTermRev, (curPol, curBitsRev)))))
    else decInstErr
  else if decide (ph = 2) then
    if p.1 then (3, ((nUn, qUn), (termsRev, (curTermRev, (p.2, [])))))
    else if p.2 then (2, ((nUn, qUn), ([curTermRev.reverse] ++ termsRev, ([], (false, [])))))
    else decInstErr
  else if decide (ph = 3) then
    if p.1 then (3, ((nUn, qUn), (termsRev, (curTermRev, (curPol, [p.2] ++ curBitsRev)))))
    else if !p.2 then
      (2, ((nUn, qUn), (termsRev, ([(bitsToNat curBitsRev.reverse, curPol)] ++ curTermRev, (false, [])))))
    else decInstErr
  else decInstErr

private def decodeInstancePoly (s : List Bool) : Bool × (List Bool × (List Bool × DNF)) :=
  let pb := pairBits s
  if !pb.1 then (false, ([], ([], [])))
  else
    let st := pb.2.foldl decInstStep (0, (([], []), ([], ([], (false, [])))))
    if decide (st.1 = 2) && st.2.2.2.1.isEmpty then
      (true, (st.2.1.1, (st.2.1.2, st.2.2.1.reverse)))
    else (false, ([], ([], [])))

private lemma decodeInstancePoly_encodeInstance (n q : ℕ) (φ : DNF) :
    decodeInstancePoly (encodeInstance n q φ) =
      (true, (List.replicate n true, (List.replicate q true, φ))) := by
  let litPairs : Lit → List (Bool × Bool) := fun l =>
    [(true, l.2)] ++ (Nat.bits l.1).map (fun d => (true, d)) ++ [(false, false)]
  let termPairs : Term → List (Bool × Bool) := fun t =>
    t.flatMap litPairs ++ [(false, true)]
  let instPairs : List (Bool × Bool) :=
    List.replicate n (true, true) ++ [(false, true)] ++
    List.replicate q (true, true) ++ [(false, true)] ++
    φ.flatMap termPairs
  have hfm : encodeInstance n q φ = instPairs.flatMap (fun p => [p.1, p.2]) := by
    unfold encodeInstance encodeLiteral digit endGroup
    have hrep : ∀ k : ℕ, (List.replicate k true).flatMap (fun d => [true, d]) =
        (List.replicate k (true, true)).flatMap (fun p => [p.1, p.2]) := by
      intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
    have hfmLit : ∀ l : Lit,
        [true, l.2] ++ (Nat.bits l.1).flatMap (fun d => [true, d]) ++ [false, false] =
        (litPairs l).flatMap (fun p => [p.1, p.2]) := by
      intro l
      simp only [litPairs, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    have hfmTerm : ∀ t : Term,
        t.flatMap (fun l => [true, l.2] ++ (Nat.bits l.1).flatMap (fun d => [true, d]) ++ [false, false]) ++ [false, true] =
        (termPairs t).flatMap (fun p => [p.1, p.2]) := by
      intro t
      simp only [termPairs, List.flatMap_append, List.flatMap_singleton]
      congr 1
      induction t with
      | nil => rfl
      | cons l rest ih => rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, hfmLit, ih]
    have hfmDnf : ∀ ψ : DNF,
        ψ.flatMap (fun t => t.flatMap (fun l => [true, l.2] ++ (Nat.bits l.1).flatMap (fun d => [true, d]) ++ [false, false]) ++ [false, true]) =
        (ψ.flatMap termPairs).flatMap (fun p => [p.1, p.2]) := by
      intro ψ
      induction ψ with
      | nil => rfl
      | cons t rest ih => rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, hfmTerm, ih]
    simp only [instPairs, List.flatMap_append, List.flatMap_singleton, hrep, hfmDnf]
  have hph0 : ∀ (k : ℕ) (acc : List Bool),
      (List.replicate k (true, true)).foldl decInstStep (0, ((acc, []), ([], ([], (false, []))))) =
        (0, ((List.replicate k true ++ acc, []), ([], ([], (false, []))))) := by
    intro k
    induction k with
    | zero => intro acc; rfl
    | succ k ih =>
      intro acc
      rw [List.replicate_succ, List.foldl_cons]
      have h1 : decInstStep (0, ((acc, []), ([], ([], (false, []))))) (true, true) =
          (0, ((true :: acc, []), ([], ([], (false, []))))) := rfl
      rw [h1, ih (true :: acc), List.replicate_succ', List.append_assoc, List.singleton_append]
  have hph1 : ∀ (k : ℕ) (nUn acc : List Bool),
      (List.replicate k (true, true)).foldl decInstStep (1, ((nUn, acc), ([], ([], (false, []))))) =
        (1, ((nUn, List.replicate k true ++ acc), ([], ([], (false, []))))) := by
    intro k
    induction k with
    | zero => intro nUn acc; rfl
    | succ k ih =>
      intro nUn acc
      rw [List.replicate_succ, List.foldl_cons]
      have h1 : decInstStep (1, ((nUn, acc), ([], ([], (false, []))))) (true, true) =
          (1, ((nUn, true :: acc), ([], ([], (false, []))))) := rfl
      rw [h1, ih nUn (true :: acc), List.replicate_succ', List.append_assoc, List.singleton_append]
  have hph3 : ∀ (bs : List Bool) (nUn qUn : List Bool) (tr : DNF) (ctr : Term) (pol : Bool) (acc : List Bool),
      (bs.map (fun d => (true, d))).foldl decInstStep (3, ((nUn, qUn), (tr, (ctr, (pol, acc))))) =
        (3, ((nUn, qUn), (tr, (ctr, (pol, bs.reverse ++ acc))))) := by
    intro bs
    induction bs with
    | nil => intros; rfl
    | cons d t ih =>
      intro nUn qUn tr ctr pol acc
      simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have h1 : decInstStep (3, ((nUn, qUn), (tr, (ctr, (pol, acc))))) (true, d) =
          (3, ((nUn, qUn), (tr, (ctr, (pol, d :: acc))))) := rfl
      rw [h1, ih nUn qUn tr ctr pol (d :: acc)]
  have hlit : ∀ (l : Lit) (nUn qUn : List Bool) (tr : DNF) (ctr : Term),
      (litPairs l).foldl decInstStep (2, ((nUn, qUn), (tr, (ctr, (false, []))))) =
        (2, ((nUn, qUn), (tr, (l :: ctr, (false, []))))) := by
    rintro ⟨v, b⟩ nUn qUn tr ctr
    simp only [litPairs, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 : decInstStep (2, ((nUn, qUn), (tr, (ctr, (false, []))))) (true, b) =
        (3, ((nUn, qUn), (tr, (ctr, (b, []))))) := rfl
    rw [h1, hph3, List.append_nil]
    have h2 : decInstStep (3, ((nUn, qUn), (tr, (ctr, (b, (Nat.bits v).reverse))))) (false, false) =
        (2, ((nUn, qUn), (tr, ((bitsToNat (Nat.bits v).reverse.reverse, b) :: ctr, (false, []))))) := rfl
    rw [h2, List.reverse_reverse, bitsToNat_bits]
  have htermLits : ∀ (t : Term) (nUn qUn : List Bool) (tr : DNF) (ctr : Term),
      (t.flatMap litPairs).foldl decInstStep (2, ((nUn, qUn), (tr, (ctr, (false, []))))) =
        (2, ((nUn, qUn), (tr, (t.reverse ++ ctr, (false, []))))) := by
    intro t
    induction t with
    | nil => intros; rfl
    | cons l rest ih =>
      intro nUn qUn tr ctr
      rw [List.flatMap_cons, List.foldl_append, hlit, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hterm : ∀ (t : Term) (nUn qUn : List Bool) (tr : DNF),
      (termPairs t).foldl decInstStep (2, ((nUn, qUn), (tr, ([], (false, []))))) =
        (2, ((nUn, qUn), (t :: tr, ([], (false, []))))) := by
    intro t nUn qUn tr
    simp only [termPairs, List.foldl_append, List.foldl_cons, List.foldl_nil, htermLits, List.append_nil]
    have h1 : decInstStep (2, ((nUn, qUn), (tr, (t.reverse, (false, []))))) (false, true) =
        (2, ((nUn, qUn), (t.reverse.reverse :: tr, ([], (false, []))))) := rfl
    rw [h1, List.reverse_reverse]
  have hdnf : ∀ (ψ : DNF) (nUn qUn : List Bool) (tr : DNF),
      (ψ.flatMap termPairs).foldl decInstStep (2, ((nUn, qUn), (tr, ([], (false, []))))) =
        (2, ((nUn, qUn), (ψ.reverse ++ tr, ([], (false, []))))) := by
    intro ψ
    induction ψ with
    | nil => intros; rfl
    | cons t rest ih =>
      intro nUn qUn tr
      rw [List.flatMap_cons, List.foldl_append, hterm, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  unfold decodeInstancePoly
  rw [hfm, pairBits_flatMap]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, instPairs, List.foldl_append,
    List.foldl_cons, List.foldl_nil, hph0, List.append_nil]
  have hsep0 : decInstStep (0, ((List.replicate n true, []), ([], ([], (false, []))))) (false, true) =
      (1, ((List.replicate n true, []), ([], ([], (false, []))))) := rfl
  rw [hsep0, hph1, List.append_nil]
  have hsep1 : decInstStep (1, ((List.replicate n true, List.replicate q true), ([], ([], (false, []))))) (false, true) =
      (2, ((List.replicate n true, List.replicate q true), ([], ([], (false, []))))) := rfl
  rw [hsep1, hdnf, List.append_nil]
  simp only [decide_true, List.isEmpty_nil, Bool.and_self, ↓reduceIte, List.reverse_reverse]

private lemma isPolyTime_decInstStep :
    IsPolyTime (fun q : (Bool × DecInstState) × (Bool × Bool) => decInstStep q.1.2 q.2) := by
  let Q := (Bool × DecInstState) × (Bool × Bool)
  have hSt : IsPolyTime (fun q : Q => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hPh := isPolyTime_comp hSt isPolyTime_fst
  have hNQ := isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_fst
  have hN := isPolyTime_comp hNQ isPolyTime_fst
  have hQ := isPolyTime_comp hNQ isPolyTime_snd
  have hRest := isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_snd
  have hTr := isPolyTime_comp hRest isPolyTime_fst
  have hCur := isPolyTime_comp hRest isPolyTime_snd
  have hCtr := isPolyTime_comp hCur isPolyTime_fst
  have hPolB := isPolyTime_comp hCur isPolyTime_snd
  have hPol := isPolyTime_comp hPolB isPolyTime_fst
  have hBits := isPolyTime_comp hPolB isPolyTime_snd
  have hP1 : IsPolyTime (fun q : Q => q.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hP2 : IsPolyTime (fun q : Q => q.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hErr : IsPolyTime (fun _ : Q => decInstErr) := isPolyTime_const decInstErr
  have hBr0 := isPolyTime_ite (combineP hP1 hP2 isPolyTime_and)
    (isPolyTime_pair (isPolyTime_const (0 : ℕ))
      (isPolyTime_pair (isPolyTime_pair (combineP (isPolyTime_const [true]) hN isPolyTime_append) hQ) hRest))
    (isPolyTime_ite (combineP (isPolyTime_comp hP1 isPolyTime_not) hP2 isPolyTime_and)
      (isPolyTime_pair (isPolyTime_const (1 : ℕ)) (isPolyTime_pair hNQ hRest)) hErr)
  have hBr1 := isPolyTime_ite (combineP hP1 hP2 isPolyTime_and)
    (isPolyTime_pair (isPolyTime_const (1 : ℕ))
      (isPolyTime_pair (isPolyTime_pair hN (combineP (isPolyTime_const [true]) hQ isPolyTime_append)) hRest))
    (isPolyTime_ite (combineP (isPolyTime_comp hP1 isPolyTime_not) hP2 isPolyTime_and)
      (isPolyTime_pair (isPolyTime_const (2 : ℕ)) (isPolyTime_pair hNQ hRest)) hErr)
  have hBr2 := isPolyTime_ite hP1
    (isPolyTime_pair (isPolyTime_const (3 : ℕ))
      (isPolyTime_pair hNQ (isPolyTime_pair hTr (isPolyTime_pair hCtr (isPolyTime_pair hP2 (isPolyTime_const ([] : List Bool)))))))
    (isPolyTime_ite hP2
      (isPolyTime_pair (isPolyTime_const (2 : ℕ))
        (isPolyTime_pair hNQ
          (isPolyTime_pair (combineP (isPolyTime_comp (isPolyTime_comp hCtr isPolyTime_reverse) isPolyTime_singleton) hTr isPolyTime_append)
            (isPolyTime_const (([] : Term), (false, ([] : List Bool)))))))
      hErr)
  have hBr3 := isPolyTime_ite hP1
    (isPolyTime_pair (isPolyTime_const (3 : ℕ))
      (isPolyTime_pair hNQ (isPolyTime_pair hTr (isPolyTime_pair hCtr
        (isPolyTime_pair hPol (combineP (isPolyTime_comp hP2 isPolyTime_singleton) hBits isPolyTime_append))))))
    (isPolyTime_ite (isPolyTime_comp hP2 isPolyTime_not)
      (isPolyTime_pair (isPolyTime_const (2 : ℕ))
        (isPolyTime_pair hNQ (isPolyTime_pair hTr
          (isPolyTime_pair
            (combineP
              (isPolyTime_comp (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp hBits isPolyTime_reverse) isPolyTime_bitsToNat) hPol)
                isPolyTime_singleton)
              hCtr isPolyTime_append)
            (isPolyTime_const (false, ([] : List Bool)))))))
      hErr)
  exact isPolyTime_ite (combineP hPh (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat) hBr0
    (isPolyTime_ite (combineP hPh (isPolyTime_const (1 : ℕ)) isPolyTime_eqNat) hBr1
      (isPolyTime_ite (combineP hPh (isPolyTime_const (2 : ℕ)) isPolyTime_eqNat) hBr2
        (isPolyTime_ite (combineP hPh (isPolyTime_const (3 : ℕ)) isPolyTime_eqNat) hBr3 hErr)))

private lemma decInstStep_inv (st : DecInstState) (p : Bool × Bool) (M K : ℕ)
    (hMK : M + 1 ≤ K)
    (hsum : st.2.1.1.length + st.2.1.2.length + st.2.2.1.length +
        (st.2.2.1.map List.length).sum + st.2.2.2.1.length + st.2.2.2.2.2.length ≤ M)
    (hbits : ∀ t ∈ st.2.2.1, ∀ l ∈ t, (bitEncode l.1).length ≤ K)
    (hcbits : ∀ l ∈ st.2.2.2.1, (bitEncode l.1).length ≤ K) :
    let st' := decInstStep st p
    st'.1 ≤ 4 ∧
    st'.2.1.1.length + st'.2.1.2.length + st'.2.2.1.length +
      (st'.2.2.1.map List.length).sum + st'.2.2.2.1.length + st'.2.2.2.2.2.length ≤ M + 1 ∧
    (∀ t ∈ st'.2.2.1, ∀ l ∈ t, (bitEncode l.1).length ≤ K) ∧
    (∀ l ∈ st'.2.2.2.1, (bitEncode l.1).length ≤ K) := by
  rcases st with ⟨ph, ⟨nUn, qUn⟩, ⟨tr, ⟨ctr, ⟨pol, bR⟩⟩⟩⟩
  rcases p with ⟨p1, p2⟩
  dsimp only at hsum hbits hcbits
  have herr : decInstErr.1 ≤ 4 ∧
      decInstErr.2.1.1.length + decInstErr.2.1.2.length + decInstErr.2.2.1.length +
        (decInstErr.2.2.1.map List.length).sum + decInstErr.2.2.2.1.length + decInstErr.2.2.2.2.2.length ≤ M + 1 ∧
      (∀ t ∈ decInstErr.2.2.1, ∀ l ∈ t, (bitEncode l.1).length ≤ K) ∧
      (∀ l ∈ decInstErr.2.2.2.1, (bitEncode l.1).length ≤ K) := by
    simp [decInstErr]
  unfold decInstStep
  by_cases h0 : ph = 0
  · simp only [h0, decide_true, ↓reduceIte]
    cases p1 <;> cases p2 <;> simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · exact herr
    · exact ⟨by omega, by omega, hbits, hcbits⟩
    · exact herr
    · exact ⟨by omega, by simp; omega, hbits, hcbits⟩
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : ph = 1
    · simp only [h1, decide_true, ↓reduceIte]
      cases p1 <;> cases p2 <;> simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · exact herr
      · exact ⟨by omega, by omega, hbits, hcbits⟩
      · exact herr
      · exact ⟨by omega, by simp; omega, hbits, hcbits⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ph = 2
      · simp only [h2, decide_true, ↓reduceIte]
        cases p1
        · cases p2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact herr
          · refine ⟨by omega, by simp; omega, ?_, fun _ h => nomatch h⟩
            intro t ht l hl
            simp only [List.singleton_append, List.mem_cons] at ht
            rcases ht with rfl | ht'
            · exact hcbits l (List.mem_reverse.mp hl)
            · exact hbits t ht' l hl
        · simp only [↓reduceIte]
          exact ⟨by omega, by simp; omega, hbits, hcbits⟩
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : ph = 3
        · simp only [h3, decide_true, ↓reduceIte]
          cases p1
          · cases p2 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            · refine ⟨by omega, by simp; omega, hbits, ?_⟩
              intro l hl
              simp only [List.singleton_append, List.mem_cons] at hl
              rcases hl with rfl | hl'
              · have hlt2 : bitsToNat bR.reverse < 2 ^ K := by
                  unfold bitsToNat
                  rw [List.reverse_reverse]
                  have ha := foldl_bitsToNatStep_lt bR 0
                  rw [zero_add, one_mul] at ha
                  exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
                exact bitEncode_nat_le_of_lt_two_pow hlt2
              · exact hcbits l hl'
            · exact herr
          · simp only [↓reduceIte]
            exact ⟨by omega, by simp; omega, hbits, hcbits⟩
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact herr

private lemma foldl_decInstStep_inv (ps : List (Bool × Bool)) (st : DecInstState) (M : ℕ)
    (hph : st.1 ≤ 4)
    (hsum : st.2.1.1.length + st.2.1.2.length + st.2.2.1.length +
        (st.2.2.1.map List.length).sum + st.2.2.2.1.length + st.2.2.2.2.2.length ≤ M)
    (hbits : ∀ t ∈ st.2.2.1, ∀ l ∈ t, (bitEncode l.1).length ≤ M + ps.length)
    (hcbits : ∀ l ∈ st.2.2.2.1, (bitEncode l.1).length ≤ M + ps.length) :
    let st' := ps.foldl decInstStep st
    st'.1 ≤ 4 ∧
    st'.2.1.1.length + st'.2.1.2.length + st'.2.2.1.length +
      (st'.2.2.1.map List.length).sum + st'.2.2.2.1.length + st'.2.2.2.2.2.length ≤ M + ps.length ∧
    (∀ t ∈ st'.2.2.1, ∀ l ∈ t, (bitEncode l.1).length ≤ M + ps.length) ∧
    (∀ l ∈ st'.2.2.2.1, (bitEncode l.1).length ≤ M + ps.length) := by
  induction ps generalizing st M with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, add_zero] at hbits hcbits ⊢
    exact ⟨hph, hsum, hbits, hcbits⟩
  | cons p rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hM : M + (rest.length + 1) = M + 1 + rest.length := by omega
    simp only [List.length_cons] at hbits hcbits
    rw [hM] at hbits hcbits
    have h1 := decInstStep_inv st p M (M + 1 + rest.length) (by omega) hsum hbits hcbits
    have h2 := ih (decInstStep st p) (M + 1) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
    rw [← hM] at h2
    exact h2

private lemma isPolyTime_decodeInstancePoly : IsPolyTime decodeInstancePoly := by
  have hFold : IsPolyTime (fun p : Bool × List (Bool × Bool) =>
      p.2.foldl decInstStep (0, (([], []), ([], ([], (false, [])))))) := by
    refine isPolyTime_foldlCtx
      (isPolyTime_const ((0 : ℕ), ((([] : List Bool), ([] : List Bool)), (([] : DNF), (([] : Term), (false, ([] : List Bool)))))))
      isPolyTime_decInstStep
      (Polynomial.C 40 * Polynomial.X * Polynomial.X * Polynomial.X +
       Polynomial.C 80 * Polynomial.X * Polynomial.X +
       Polynomial.C 80 * Polynomial.X + Polynomial.C 80) ?_
    intro a done rem
    set N := (bitEncode (a, done ++ rem)).length
    have hdoneL : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 := bitEncode_snd_le a (done ++ rem)
      omega
    have hi := foldl_decInstStep_inv done (0, (([], []), ([], ([], (false, []))))) 0
      (by omega) (by simp) (fun _ h => nomatch h) (fun _ h => nomatch h)
    dsimp only at hi
    rcases hst : done.foldl decInstStep (0, (([], []), ([], ([], (false, []))))) with
      ⟨ph, ⟨nUn, qUn⟩, ⟨tr, ⟨ctr, ⟨pol, bR⟩⟩⟩⟩
    rw [hst] at hi; dsimp only at hi
    have hphB : (bitEncode ph).length ≤ 3 := bitEncode_nat_le_of_lt_two_pow (by omega : ph < 2 ^ 3)
    have hnB : (bitEncode nUn).length ≤ 3 * N := by rw [bitEncode_listBool_len]; omega
    have hqB : (bitEncode qUn).length ≤ 3 * N := by rw [bitEncode_listBool_len]; omega
    have hbB : (bitEncode bR).length ≤ 3 * N := by rw [bitEncode_listBool_len]; omega
    have hctrB : (bitEncode ctr).length ≤ N * (2 * (2 * N + 4) + 1) := by
      have h1 := bitEncode_list_len_le ctr (2 * N + 4) (fun l hl => by
        rcases l with ⟨v, b⟩
        have hv := hi.2.2.2 (v, b) hl
        dsimp only at hv
        rw [bitEncode_pair_len, bitEncode_bool_len]; omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
    have htrB : (bitEncode tr).length ≤ N * (2 * (N * (2 * (2 * N + 4) + 1)) + 1) := by
      have h1 := bitEncode_list_len_le tr (N * (2 * (2 * N + 4) + 1)) (fun t ht => by
        have htLen : t.length ≤ (tr.map List.length).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
        have h2 := bitEncode_list_len_le t (2 * N + 4) (fun l hl => by
          rcases l with ⟨v, b⟩
          have hv := hi.2.2.1 t ht (v, b) hl
          dsimp only at hv
          rw [bitEncode_pair_len, bitEncode_bool_len]; omega)
        exact le_trans h2 (Nat.mul_le_mul_right _ (by omega)))
      exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
    rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len,
      bitEncode_pair_len, bitEncode_pair_len, bitEncode_bool_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hOut : IsPolyTime (fun pb : Bool × List (Bool × Bool) =>
      if !pb.1 then (false, (([] : List Bool), (([] : List Bool), ([] : DNF))))
      else
        let st := pb.2.foldl decInstStep (0, (([], []), ([], ([], (false, [])))))
        if decide (st.1 = 2) && st.2.2.2.1.isEmpty then
          (true, (st.2.1.1, (st.2.1.2, st.2.2.1.reverse)))
        else (false, (([] : List Bool), (([] : List Bool), ([] : DNF))))) :=
    isPolyTime_ite (isPolyTime_comp isPolyTime_fst isPolyTime_not)
      (isPolyTime_const (false, (([] : List Bool), (([] : List Bool), ([] : DNF)))))
      (isPolyTime_comp (combineP (isPolyTime_const false) isPolyTime_snd hFold)
        (isPolyTime_ite
          (combineP (combineP isPolyTime_fst (isPolyTime_const (2 : ℕ)) isPolyTime_eqNat)
            (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd) isPolyTime_fst) isPolyTime_isEmpty)
            isPolyTime_and)
          (isPolyTime_pair (isPolyTime_const true)
            (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_fst)
              (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_snd)
                (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst) isPolyTime_reverse))))
          (isPolyTime_const (false, (([] : List Bool), (([] : List Bool), ([] : DNF)))))))
  unfold decodeInstancePoly
  exact isPolyTime_comp isPolyTime_pairBits hOut

/-! ### 3.3 `IsPolyTime` Proofs for `cleanDNF`, `buildSubsPoly`, `ratSum`, and `karpLubyPoly` -/

private lemma isPolyTime_termConsistent : IsPolyTime termConsistent := by
  have hInStep : IsPolyTime (fun q : (Lit × Bool) × Lit =>
      q.1.2 && (!decide (q.1.1.1 = q.2.1) || decide (q.1.1.2 = q.2.2))) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP
        (isPolyTime_comp (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
          (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_eqNat) isPolyTime_not)
        (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_eqBool)
        isPolyTime_or)
      isPolyTime_and
  have hIn : IsPolyTime (fun p : Lit × Term =>
      p.2.foldl (fun acc2 l2 => acc2 && (!decide (p.1.1 = l2.1) || decide (p.1.2 = l2.2))) true) := by
    refine isPolyTime_foldlCtx (isPolyTime_const true) hInStep (Polynomial.C 1) ?_
    intro _ _ _; simp [bitEncode_bool_len]
  have hOutStep : IsPolyTime (fun q : (Term × Bool) × Lit =>
      q.1.2 && q.1.1.foldl (fun acc2 l2 => acc2 && (!decide (q.2.1 = l2.1) || decide (q.2.2 = l2.2))) true) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hIn)
      isPolyTime_and
  have hOut : IsPolyTime (fun p : Term × Term =>
      p.2.foldl (fun acc l1 =>
        acc && p.1.foldl (fun acc2 l2 => acc2 && (!decide (l1.1 = l2.1) || decide (l1.2 = l2.2))) true) true) := by
    refine isPolyTime_foldlCtx (isPolyTime_const true) hOutStep (Polynomial.C 1) ?_
    intro _ _ _; simp [bitEncode_bool_len]
  unfold termConsistent
  exact combineP isPolyTime_id isPolyTime_id hOut

private lemma isPolyTime_hasVar : IsPolyTime (fun p : Term × ℕ => hasVar p.1 p.2) := by
  have hStep : IsPolyTime (fun q : (ℕ × Bool) × Lit => q.1.2 || decide (q.2.1 = q.1.1)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_eqNat)
      isPolyTime_or
  have hFold : IsPolyTime (fun p : ℕ × Term => p.2.foldl (fun acc l => acc || decide (l.1 = p.1)) false) := by
    refine isPolyTime_foldlCtx (isPolyTime_const false) hStep (Polynomial.C 1) ?_
    intro _ _ _; simp [bitEncode_bool_len]
  exact combineP isPolyTime_snd isPolyTime_fst hFold

private lemma isPolyTime_dedupTerm : IsPolyTime dedupTerm := by
  have hAcc : IsPolyTime (fun q : (Bool × Term) × Lit => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hStep : IsPolyTime (fun q : (Bool × Term) × Lit => dedupStep q.1.2 q.2) :=
    isPolyTime_ite
      (combineP hAcc (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_hasVar)
      hAcc
      (combineP hAcc (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_append)
  have hFold : IsPolyTime (fun p : Bool × Term => p.2.foldl dedupStep []) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ([] : Term)) hStep
      (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 4 * Polynomial.X) ?_
    intro a done rem
    set N := (bitEncode (a, done ++ rem)).length
    have hinv : ∀ (l acc : Term),
        (l.foldl dedupStep acc).length ≤ acc.length + l.length ∧
        (∀ x ∈ l.foldl dedupStep acc, x ∈ acc ∨ x ∈ l) := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨by simp, fun _ h => Or.inl h⟩
      | cons x t ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        have hs1 : (dedupStep acc x).length ≤ acc.length + 1 ∧
            (∀ y ∈ dedupStep acc x, y ∈ acc ∨ y = x) := by
          unfold dedupStep; split_ifs
          · exact ⟨by omega, fun y hy => Or.inl hy⟩
          · exact ⟨by simp, fun y hy => by simpa using hy⟩
        obtain ⟨h1, h2⟩ := ih (dedupStep acc x)
        refine ⟨by omega, fun y hy => ?_⟩
        rcases h2 y hy with h2a | h2b
        · rcases hs1.2 y h2a with h3 | rfl
          · exact Or.inl h3
          · exact Or.inr (List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem x h2b)
    obtain ⟨hlen, hmem⟩ := hinv done []
    have hdoneL : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 := bitEncode_snd_le a (done ++ rem)
      omega
    have hb := bitEncode_list_len_le (done.foldl dedupStep []) N (fun x hx => by
      rcases hmem x hx with hnil | hxd
      · cases hnil
      · exact le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hxd)) (bitEncode_snd_le a (done ++ rem)))
    change (bitEncode (done.foldl dedupStep [])).length ≤ _
    simp only [List.length_nil, zero_add] at hlen
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  unfold dedupTerm
  exact combineP (isPolyTime_const false) isPolyTime_id hFold

private lemma isPolyTime_cleanDNF : IsPolyTime cleanDNF := by
  have hOne : IsPolyTime (fun q : DNF × Term => if termConsistent q.2 then [dedupTerm q.2] else []) :=
    isPolyTime_ite (isPolyTime_comp isPolyTime_snd isPolyTime_termConsistent)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_dedupTerm) isPolyTime_singleton)
      (isPolyTime_const ([] : DNF))
  unfold cleanDNF
  exact isPolyTime_flatMapCtx isPolyTime_id hOne

private lemma isPolyTime_lookupVar : IsPolyTime (fun p : Term × ℕ => lookupVar p.1 p.2) := by
  have hV : IsPolyTime (fun q : (ℕ × (Bool × Bool)) × Lit => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hSt : IsPolyTime (fun q : (ℕ × (Bool × Bool)) × Lit => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hStep : IsPolyTime (fun q : (ℕ × (Bool × Bool)) × Lit => lookupVarStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite (isPolyTime_comp hSt isPolyTime_fst) hSt
      (isPolyTime_ite (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst) hV isPolyTime_eqNat)
        (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp isPolyTime_snd isPolyTime_snd)) hSt)
  have hFold : IsPolyTime (fun p : ℕ × Term => p.2.foldl (lookupVarStep p.1) (false, false)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (false, false)) hStep (Polynomial.C 4) ?_
    intro a done rem
    change (bitEncode (done.foldl (lookupVarStep a) (false, false))).length ≤ _
    rcases done.foldl (lookupVarStep a) (false, false) with ⟨b1, b2⟩
    simp [bitEncode_pair_len, bitEncode_bool_len]
  exact combineP isPolyTime_snd isPolyTime_fst hFold

private def freeVarsPoly (p : List Bool × Term) : List ℕ :=
  (List.range p.1.length).flatMap (fun v => if (lookupVar p.2 v).1 then [] else [v])

private lemma freeVarsPoly_eq (nUn : List Bool) (t : Term) :
    freeVarsPoly (nUn, t) = freeVars nUn.length t := rfl

private lemma isPolyTime_freeVarsPoly : IsPolyTime freeVarsPoly := by
  have hElem : IsPolyTime (fun q : (List Bool × Term) × ℕ =>
      if (lookupVar q.1.2 q.2).1 then ([] : List ℕ) else [q.2]) :=
    isPolyTime_ite
      (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_lookupVar) isPolyTime_fst)
      (isPolyTime_const ([] : List ℕ))
      (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
  unfold freeVarsPoly
  exact isPolyTime_flatMapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_listIndices) hElem

private lemma foldl_indexOfStep_le (v : ℕ) (l : List ℕ) (st : Bool × ℕ) :
    (l.foldl (indexOfStep v) st).2 ≤ st.2 + l.length := by
  induction l generalizing st with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 : (indexOfStep v st x).2 ≤ st.2 + 1 := by unfold indexOfStep; split_ifs <;> simp
    have h2 := ih (indexOfStep v st x)
    omega

private lemma isPolyTime_indexOfVar : IsPolyTime (fun p : List ℕ × ℕ => indexOfVar p.1 p.2) := by
  have hV : IsPolyTime (fun q : (ℕ × (Bool × ℕ)) × ℕ => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hSt : IsPolyTime (fun q : (ℕ × (Bool × ℕ)) × ℕ => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hStep : IsPolyTime (fun q : (ℕ × (Bool × ℕ)) × ℕ => indexOfStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite (isPolyTime_comp hSt isPolyTime_fst) hSt
      (isPolyTime_ite (combineP isPolyTime_snd hV isPolyTime_eqNat)
        (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp hSt isPolyTime_snd))
        (isPolyTime_pair (isPolyTime_const false)
          (combineP (isPolyTime_comp hSt isPolyTime_snd) (isPolyTime_const (1 : ℕ)) isPolyTime_addNat)))
  have hFold : IsPolyTime (fun p : ℕ × List ℕ => p.2.foldl (indexOfStep p.1) (false, 0)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (false, (0 : ℕ))) hStep
      (Polynomial.X + Polynomial.C 4) ?_
    intro v done rem
    have hle := foldl_indexOfStep_le v done (false, 0)
    have hdoneL : done.length ≤ (bitEncode (v, done ++ rem)).length := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 := bitEncode_snd_le v (done ++ rem)
      omega
    rcases hst : done.foldl (indexOfStep v) (false, 0) with ⟨fnd, idx⟩
    rw [hst] at hle; dsimp only at hle
    have hidxB : (bitEncode idx).length ≤ (bitEncode (v, done ++ rem)).length :=
      bitEncode_nat_le_of_lt_two_pow (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
    rw [bitEncode_pair_len, bitEncode_bool_len]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  exact isPolyTime_comp (combineP isPolyTime_snd isPolyTime_fst hFold) isPolyTime_snd

private lemma isPolyTime_restrictTerm :
    IsPolyTime (fun p : (List ℕ × Term) × Term => restrictTerm p.1.1 p.1.2 p.2) := by
  have hContraStep : IsPolyTime (fun q : (Term × Bool) × Lit =>
      q.1.2 || ((lookupVar q.1.1 q.2.1).1 && !decide ((lookupVar q.1.1 q.2.1).2 = q.2.2))) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP
        (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
          (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_lookupVar) isPolyTime_fst)
        (isPolyTime_comp
          (combineP
            (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
              (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_lookupVar) isPolyTime_snd)
            (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_eqBool)
          isPolyTime_not)
        isPolyTime_and)
      isPolyTime_or
  have hContraFold : IsPolyTime (fun p : Term × Term =>
      p.2.foldl (fun acc l => acc || ((lookupVar p.1 l.1).1 && !decide ((lookupVar p.1 l.1).2 = l.2))) false) := by
    refine isPolyTime_foldlCtx (isPolyTime_const false) hContraStep (Polynomial.C 1) ?_
    intro _ _ _; simp [bitEncode_bool_len]
  have hContra : IsPolyTime (fun p : (List ℕ × Term) × Term =>
      p.2.foldl (fun acc l => acc || ((lookupVar p.1.2 l.1).1 && !decide ((lookupVar p.1.2 l.1).2 = l.2))) false) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd hContraFold
  have hRemapElem : IsPolyTime (fun q : ((List ℕ × Term) × Term) × Lit =>
      if (lookupVar q.1.1.2 q.2.1).1 then ([] : Term) else [(indexOfVar q.1.1.1 q.2.1, q.2.2)]) :=
    isPolyTime_ite
      (isPolyTime_comp (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_lookupVar) isPolyTime_fst)
      (isPolyTime_const ([] : Term))
      (isPolyTime_comp
        (isPolyTime_pair
          (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
            (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_indexOfVar)
          (isPolyTime_comp isPolyTime_snd isPolyTime_snd))
        isPolyTime_singleton)
  have hRemap := isPolyTime_flatMapCtx isPolyTime_snd hRemapElem
  exact isPolyTime_ite hContra (isPolyTime_const ([] : DNF)) (isPolyTime_comp hRemap isPolyTime_singleton)

private def restrictDNFPoly (p : (List Bool × Term) × DNF) : DNF :=
  p.2.flatMap (fun s => restrictTerm (freeVarsPoly p.1) p.1.2 s)

private lemma restrictDNFPoly_eq (nUn : List Bool) (t : Term) (earlier : DNF) :
    restrictDNFPoly ((nUn, t), earlier) = restrictDNF nUn.length t earlier := rfl

private lemma isPolyTime_restrictDNFPoly : IsPolyTime restrictDNFPoly := by
  have hElem : IsPolyTime (fun q : ((List Bool × Term) × DNF) × Term =>
      restrictTerm (freeVarsPoly q.1.1) q.1.1.2 q.2) :=
    combineP
      (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_freeVarsPoly)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd))
      isPolyTime_snd isPolyTime_restrictTerm
  unfold restrictDNFPoly
  exact isPolyTime_flatMapCtx isPolyTime_snd hElem

private def buildSubsStepPoly (nUn : List Bool) (st : DNF × List (List Bool × DNF)) (t : Term) :
    DNF × List (List Bool × DNF) :=
  (st.1 ++ [t], st.2 ++ [((freeVarsPoly (nUn, t)).map (fun _ => true), restrictDNFPoly ((nUn, t), st.1))])

private def buildSubsPoly (p : List Bool × DNF) : List (List Bool × DNF) :=
  (p.2.foldl (buildSubsStepPoly p.1) ([], [])).2

private lemma buildSubsPoly_eq (nUn : List Bool) (terms : DNF) :
    buildSubsPoly (nUn, terms) = buildSubs nUn.length terms := rfl

private lemma freeVars_length_le (n : ℕ) (t : Term) : (freeVars n t).length ≤ n := by
  unfold freeVars
  have haux : ∀ (l : List ℕ), (l.flatMap (fun v => if (lookupVar t v).1 then [] else [v])).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega
  exact le_trans (haux (List.range n)) (by simp)

private lemma restrictDNF_size_bound (n : ℕ) (t : Term) (earlier : DNF) (M : ℕ)
    (hLen : ∀ s ∈ earlier, s.length ≤ M) :
    (restrictDNF n t earlier).length ≤ earlier.length ∧
    (∀ s' ∈ restrictDNF n t earlier, s'.length ≤ M ∧ ∀ l ∈ s', l.1 ≤ n) := by
  have hrt : ∀ s : Term, (restrictTerm (freeVars n t) t s).length ≤ 1 ∧
      ∀ s' ∈ restrictTerm (freeVars n t) t s, s'.length ≤ s.length ∧ ∀ l ∈ s', l.1 ≤ n := by
    intro s
    unfold restrictTerm
    dsimp only
    split_ifs
    · exact ⟨by simp, fun _ h => nomatch h⟩
    · refine ⟨by simp, fun s' hs' => ?_⟩
      simp only [List.mem_singleton] at hs'; subst hs'
      have hlenS : ∀ u : Term,
          (u.flatMap (fun l => if (lookupVar t l.1).1 then [] else [(indexOfVar (freeVars n t) l.1, l.2)])).length ≤ u.length := by
        intro u
        induction u with
        | nil => simp
        | cons x rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega
      refine ⟨hlenS s, fun l hl => ?_⟩
      simp only [List.mem_flatMap] at hl
      obtain ⟨l0, _, hl'⟩ := hl
      split_ifs at hl'
      · cases hl'
      · simp only [List.mem_singleton] at hl'; subst hl'
        have h1 := foldl_indexOfStep_le l0.1 (freeVars n t) (false, 0)
        have h2 := freeVars_length_le n t
        unfold indexOfVar; dsimp only at h1 ⊢; omega
  unfold restrictDNF
  constructor
  · have haux : ∀ u : DNF, (u.flatMap (restrictTerm (freeVars n t) t)).length ≤ u.length := by
      intro u
      induction u with
      | nil => simp
      | cons s rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := (hrt s).1; omega
    exact haux earlier
  · intro s' hs'
    simp only [List.mem_flatMap] at hs'
    obtain ⟨s, hs, hs''⟩ := hs'
    obtain ⟨hl, hv⟩ := (hrt s).2 s' hs''
    exact ⟨le_trans hl (hLen s hs), hv⟩

private lemma isPolyTime_buildSubsPoly : IsPolyTime buildSubsPoly := by
  let S := DNF × List (List Bool × DNF)
  have hN : IsPolyTime (fun q : (List Bool × S) × Term => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hSt : IsPolyTime (fun q : (List Bool × S) × Term => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hEar := isPolyTime_comp hSt isPolyTime_fst
  have hOut := isPolyTime_comp hSt isPolyTime_snd
  have hFvUn : IsPolyTime (fun q : (List Bool × S) × Term => (freeVarsPoly (q.1.1, q.2)).map (fun _ => true)) :=
    isPolyTime_comp (combineP hN isPolyTime_snd isPolyTime_freeVarsPoly)
      (isPolyTime_map (isPolyTime_const true))
  have hRestr : IsPolyTime (fun q : (List Bool × S) × Term => restrictDNFPoly ((q.1.1, q.2), q.1.2.1)) :=
    combineP (isPolyTime_pair hN isPolyTime_snd) hEar isPolyTime_restrictDNFPoly
  have hStep : IsPolyTime (fun q : (List Bool × S) × Term => buildSubsStepPoly q.1.1 q.1.2 q.2) :=
    isPolyTime_pair
      (combineP hEar (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) isPolyTime_append)
      (combineP hOut (isPolyTime_comp (isPolyTime_pair hFvUn hRestr) isPolyTime_singleton) isPolyTime_append)
  have hFold : IsPolyTime (fun p : List Bool × DNF => p.2.foldl (buildSubsStepPoly p.1) ([], [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (([] : DNF), ([] : List (List Bool × DNF)))) hStep
      (Polynomial.C 40 * Polynomial.X ^ 4 + Polynomial.C 80 * Polynomial.X ^ 3 +
       Polynomial.C 80 * Polynomial.X ^ 2 + Polynomial.C 80 * Polynomial.X + Polynomial.C 80) ?_
    intro nUn done rem
    set N := (bitEncode (nUn, done ++ rem)).length
    have hnL : nUn.length ≤ N := by
      have h1 : (bitEncode nUn).length ≤ N := bitEncode_fst_le nUn (done ++ rem)
      rw [bitEncode_listBool_len] at h1; omega
    have hdoneN : (bitEncode done).length ≤ N := by
      have h1 := bitEncode_snd_le nUn (done ++ rem)
      rw [bitEncode_append, List.length_append] at h1; omega
    have hdoneL : done.length ≤ N := le_trans (list_length_le_bitEncode_length done) hdoneN
    have htermL : ∀ t ∈ done, t.length ≤ N := fun t ht =>
      le_trans (list_length_le_bitEncode_length t)
        (le_trans (elem_bitEncode_le_list_bitEncode ht) hdoneN)
    have hstepEq : buildSubsStepPoly nUn = buildSubsStep nUn.length := rfl
    have hfst : (done.foldl (buildSubsStepPoly nUn) ([], [])).1 = done := by
      rw [hstepEq]; simpa using foldl_buildSubsStep_fst nUn.length done [] []
    have hsnd : (done.foldl (buildSubsStepPoly nUn) ([], [])).2 = buildSubs nUn.length done := rfl
    have hsubBound : ∀ sub ∈ buildSubs nUn.length done,
        sub.1.length ≤ N ∧ sub.2.length ≤ N ∧
        (∀ s ∈ sub.2, s.length ≤ N ∧ ∀ l ∈ s, l.1 ≤ N) := by
      have haux : ∀ (u : DNF), (∀ t ∈ u, t.length ≤ N) → u.length ≤ N →
          ∀ sub ∈ buildSubs nUn.length u,
            sub.1.length ≤ N ∧ sub.2.length ≤ N ∧
            (∀ s ∈ sub.2, s.length ≤ N ∧ ∀ l ∈ s, l.1 ≤ N) := by
        intro u
        induction u using List.reverseRecOn with
        | nil => intro _ _ _ h; simp [buildSubs] at h
        | append_singleton xs x ih =>
          intro hlenU hlu sub hsub
          rw [buildSubs_snoc] at hsub
          rcases List.mem_append.mp hsub with h1 | h2
          · exact ih (fun t ht => hlenU t (List.mem_append_left _ ht)) (by simp at hlu; omega) sub h1
          · simp only [List.mem_singleton] at h2; subst h2
            dsimp only
            obtain ⟨hrL, hrAll⟩ := restrictDNF_size_bound nUn.length x xs N
              (fun s hs => hlenU s (List.mem_append_left _ hs))
            refine ⟨by rw [List.length_map]; exact le_trans (freeVars_length_le nUn.length x) hnL,
              by simp at hlu; omega,
              fun s hs => ⟨(hrAll s hs).1, fun l hl => le_trans ((hrAll s hs).2 l hl) hnL⟩⟩
      exact haux done htermL hdoneL
    have houtLen : (buildSubs nUn.length done).length = done.length := buildSubs_length nUn.length done
    have hsubEnc : ∀ sub ∈ buildSubs nUn.length done,
        (bitEncode sub).length ≤ 6 * N + 1 + N * (2 * (N * (2 * (2 * N + 4) + 1)) + 1) := by
      intro sub hsub
      obtain ⟨hs1, hs2, hsAll⟩ := hsubBound sub hsub
      have hb1 : (bitEncode sub.1).length ≤ 3 * N := by rw [bitEncode_listBool_len]; omega
      have hb2 : (bitEncode sub.2).length ≤ N * (2 * (N * (2 * (2 * N + 4) + 1)) + 1) := by
        have h1 := bitEncode_list_len_le sub.2 (N * (2 * (2 * N + 4) + 1)) (fun s hs => by
          obtain ⟨hsl, hsv⟩ := hsAll s hs
          have h2 := bitEncode_list_len_le s (2 * N + 4) (fun l hl => by
            rcases l with ⟨v, b⟩
            have hv := hsv (v, b) hl
            dsimp only at hv
            have hvb : (bitEncode v).length ≤ N + 1 :=
              bitEncode_nat_le_of_lt_two_pow (lt_of_le_of_lt hv (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))))
            rw [bitEncode_pair_len, bitEncode_bool_len]; omega)
          exact le_trans h2 (Nat.mul_le_mul_right _ hsl))
        exact le_trans h1 (Nat.mul_le_mul_right _ hs2)
      rcases sub with ⟨u1, u2⟩
      dsimp only at hb1 hb2
      rw [bitEncode_pair_len]; omega
    have hM := bitEncode_list_len_le (buildSubs nUn.length done)
      (6 * N + 1 + N * (2 * (N * (2 * (2 * N + 4) + 1)) + 1)) hsubEnc
    have hM' : (bitEncode (buildSubs nUn.length done)).length ≤
        N * (2 * (6 * N + 1 + N * (2 * (N * (2 * (2 * N + 4) + 1)) + 1)) + 1) :=
      le_trans hM (Nat.mul_le_mul_right _ (by omega))
    change (bitEncode (done.foldl (buildSubsStepPoly nUn) ([], []))).length ≤ _
    have hpair : done.foldl (buildSubsStepPoly nUn) ([], []) = (done, buildSubs nUn.length done) :=
      Prod.ext hfst hsnd
    rw [hpair, bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  unfold buildSubsPoly
  exact isPolyTime_comp hFold isPolyTime_snd

private lemma isPolyTime_ratSum : IsPolyTime ratSum := by
  have hAcc : IsPolyTime (fun q : (Bool × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hA1 := isPolyTime_comp hAcc isPolyTime_fst
  have hA2 := isPolyTime_comp hAcc isPolyTime_snd
  have hR1 : IsPolyTime (fun q : (Bool × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hR2 : IsPolyTime (fun q : (Bool × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hStep : IsPolyTime (fun q : (Bool × (ℕ × ℕ)) × (ℕ × ℕ) => ratSumStep q.1.2 q.2) :=
    isPolyTime_pair
      (combineP (combineP hA1 hR2 isPolyTime_mulNat) (combineP hR1 hA2 isPolyTime_mulNat) isPolyTime_addNat)
      (combineP hA2 hR2 isPolyTime_mulNat)
  have hFold : IsPolyTime (fun p : Bool × List (ℕ × ℕ) => p.2.foldl ratSumStep (0, 1)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), (1 : ℕ))) hStep
      (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 10 * Polynomial.X + Polynomial.C 10) ?_
    intro a done rem
    set N := (bitEncode (a, done ++ rem)).length
    have hdoneL : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 := bitEncode_snd_le a (done ++ rem)
      omega
    have hElt : ∀ r ∈ done, r.1 < 2 ^ N ∧ r.2 < 2 ^ N := by
      intro r hr
      have h1 := le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hr)) (bitEncode_snd_le a (done ++ rem))
      have h1a := le_trans (bitEncode_fst_le r.1 r.2) h1
      have h1b := le_trans (bitEncode_snd_le r.1 r.2) h1
      constructor
      · have hlt : r.1 < 2 ^ (bitEncode r.1).length := by
          rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat r.1)
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) h1a)
      · have hlt : r.2 < 2 ^ (bitEncode r.2).length := by
          rw [bitEncode_nat_eq]; simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (Computability.encodeNat r.2)
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) h1b)
    have hinv : ∀ (l : List (ℕ × ℕ)) (acc : ℕ × ℕ) (k : ℕ),
        (∀ r ∈ l, r.1 < 2 ^ N ∧ r.2 < 2 ^ N) →
        acc.2 ≤ 2 ^ (k * N) →
        acc.1 ≤ k * 2 ^ ((k + 1) * N) →
        (l.foldl ratSumStep acc).2 ≤ 2 ^ ((k + l.length) * N) ∧
        (l.foldl ratSumStep acc).1 ≤ (k + l.length) * 2 ^ ((k + l.length + 1) * N) := by
      intro l
      induction l with
      | nil => intro acc k _ h2 h1; simp [h1, h2]
      | cons r rest ih =>
        intro acc k hl h2 h1
        simp only [List.foldl_cons, List.length_cons]
        obtain ⟨hr1, hr2⟩ := hl r (by simp)
        have hstep2 : (ratSumStep acc r).2 ≤ 2 ^ ((k + 1) * N) := by
          unfold ratSumStep
          calc acc.2 * r.2 ≤ 2 ^ (k * N) * 2 ^ N := Nat.mul_le_mul h2 (le_of_lt hr2)
            _ = 2 ^ (k * N + N) := (pow_add 2 _ _).symm
            _ = 2 ^ ((k + 1) * N) := by congr 1; ring
        have hstep1 : (ratSumStep acc r).1 ≤ (k + 1) * 2 ^ ((k + 1 + 1) * N) := by
          unfold ratSumStep
          have hp1 : acc.1 * r.2 ≤ k * 2 ^ ((k + 2) * N) := by
            calc acc.1 * r.2 ≤ (k * 2 ^ ((k + 1) * N)) * 2 ^ N := Nat.mul_le_mul h1 (le_of_lt hr2)
              _ = k * (2 ^ ((k + 1) * N) * 2 ^ N) := by ring
              _ = k * 2 ^ ((k + 1) * N + N) := by rw [← pow_add]
              _ = k * 2 ^ ((k + 2) * N) := by congr 2; ring
          have hp2 : r.1 * acc.2 ≤ 2 ^ ((k + 2) * N) := by
            calc r.1 * acc.2 ≤ 2 ^ N * 2 ^ (k * N) := Nat.mul_le_mul (le_of_lt hr1) h2
              _ = 2 ^ (N + k * N) := (pow_add 2 _ _).symm
              _ ≤ 2 ^ ((k + 2) * N) := Nat.pow_le_pow_right (by omega) (by nlinarith)
          have hadd : k * 2 ^ ((k + 2) * N) + 2 ^ ((k + 2) * N) = (k + 1) * 2 ^ ((k + 1 + 1) * N) := by ring
          omega
        have hrec := ih (ratSumStep acc r) (k + 1) (fun x hx => hl x (by simp [hx])) hstep2 hstep1
        have heq : k + 1 + rest.length = k + (rest.length + 1) := by omega
        rw [heq] at hrec
        exact hrec
    have hi := hinv done (0, 1) 0 hElt (by simp) (by simp)
    simp only [zero_add] at hi
    rcases hst : done.foldl ratSumStep (0, 1) with ⟨U, V⟩
    rw [hst] at hi; dsimp only at hi
    have hVB : (bitEncode V).length ≤ N * N + 1 := by
      apply bitEncode_nat_le_of_lt_two_pow
      have hp : 2 ^ (done.length * N) ≤ 2 ^ (N * N) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right N hdoneL)
      rw [pow_succ]; have : 0 < 2 ^ (N * N) := pow_pos (by omega) _; omega
    have hUB : (bitEncode U).length ≤ N * N + 2 * N + 1 := by
      apply bitEncode_nat_le_of_lt_two_pow
      have hp1 : done.length < 2 ^ N := lt_of_le_of_lt hdoneL Nat.lt_two_pow_self
      have hp2 : 2 ^ ((done.length + 1) * N) ≤ 2 ^ ((N + 1) * N) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right N (by omega))
      calc U ≤ done.length * 2 ^ ((done.length + 1) * N) := hi.2
        _ < 2 ^ N * 2 ^ ((N + 1) * N) := by
          have hpos : 0 < 2 ^ ((N + 1) * N) := pow_pos (by omega) _
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hp2) (Nat.mul_lt_mul_of_pos_right hp1 hpos)
        _ = 2 ^ (N + (N + 1) * N) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (N * N + 2 * N + 1) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    rw [bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  unfold ratSum
  exact combineP (isPolyTime_const false) isPolyTime_id hFold

private def karpLubyStage2 (g : List Bool → List Bool) (p : List Bool × (List Bool × DNF)) : List Bool :=
  let nUn := p.1
  let qUn := p.2.1
  let terms := cleanDNF p.2.2
  if terms.isEmpty then encodeRatPoly (0, 1)
  else
    let mqUn := terms.flatMap (fun _ => qUn)
    let subs := buildSubsPoly (nUn, terms)
    let queries := subs.map (fun sub => encodeInstancePoly ((sub.1, mqUn), sub.2))
    let rats := (queries.map g).map decodeRatPoly
    let uv := ratSum rats
    let S := (subs.map (fun sub => 2 ^ sub.1.length)).sum
    let den := if decide (uv.2 = 0) then 1 else uv.2
    encodeRatPoly (S * uv.2 - uv.1, den)

private lemma isPolyTime_karpLubyStage2 {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime (karpLubyStage2 g) := by
  let P := List Bool × (List Bool × DNF)
  have hN : IsPolyTime (fun p : P => p.1) := isPolyTime_fst
  have hQ : IsPolyTime (fun p : P => p.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hTerms : IsPolyTime (fun p : P => cleanDNF p.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_cleanDNF
  have hMq : IsPolyTime (fun p : P => (cleanDNF p.2.2).flatMap (fun _ => p.2.1)) :=
    isPolyTime_flatMapCtx hTerms (isPolyTime_comp isPolyTime_fst hQ)
  have hSubs : IsPolyTime (fun p : P => buildSubsPoly (p.1, cleanDNF p.2.2)) :=
    combineP hN hTerms isPolyTime_buildSubsPoly
  have hQueries : IsPolyTime (fun p : P =>
      (buildSubsPoly (p.1, cleanDNF p.2.2)).map
        (fun sub => encodeInstancePoly ((sub.1, (cleanDNF p.2.2).flatMap (fun _ => p.2.1)), sub.2))) :=
    isPolyTime_mapCtx hSubs
      (isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_fst) (isPolyTime_comp isPolyTime_fst hMq))
          (isPolyTime_comp isPolyTime_snd isPolyTime_snd))
        isPolyTime_encodeInstancePoly)
  have hRats := isPolyTime_comp (isPolyTime_comp hQueries (isPolyTime_map hg)) (isPolyTime_map isPolyTime_decodeRatPoly)
  have hUV := isPolyTime_comp hRats isPolyTime_ratSum
  have hS := isPolyTime_comp
    (isPolyTime_comp hSubs (isPolyTime_map (isPolyTime_comp isPolyTime_fst isPolyTime_pow2Len)))
    isPolyTime_listSum
  have hDen := isPolyTime_ite (combineP (isPolyTime_comp hUV isPolyTime_snd) (isPolyTime_const (0 : ℕ)) isPolyTime_eqNat)
    (isPolyTime_const (1 : ℕ)) (isPolyTime_comp hUV isPolyTime_snd)
  have hNum := combineP (combineP hS (isPolyTime_comp hUV isPolyTime_snd) isPolyTime_mulNat)
    (isPolyTime_comp hUV isPolyTime_fst) isPolyTime_subNat
  have hOut := combineP hNum hDen isPolyTime_encodeRatPoly
  unfold karpLubyStage2
  exact isPolyTime_ite (isPolyTime_comp hTerms isPolyTime_isEmpty)
    (isPolyTime_const (encodeRatPoly (0, 1))) hOut

private def karpLubyPoly (g : List Bool → List Bool) (s : List Bool) : List Bool :=
  let dec := decodeInstancePoly s
  if !dec.1 then encodeRatPoly (0, 1)
  else karpLubyStage2 g dec.2

theorem isPolyTime_karpLubyPoly {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime (karpLubyPoly g) := by
  unfold karpLubyPoly
  exact isPolyTime_ite
    (isPolyTime_comp (isPolyTime_comp isPolyTime_decodeInstancePoly isPolyTime_fst) isPolyTime_not)
    (isPolyTime_const (encodeRatPoly (0, 1)))
    (isPolyTime_comp (isPolyTime_comp isPolyTime_decodeInstancePoly isPolyTime_snd) (isPolyTime_karpLubyStage2 hg))

theorem karpLubyPoly_correct (g : List Bool → List Bool)
    (hadd : ∀ (n q : ℕ) (φ : DNF), 2 ≤ q → (∀ t ∈ φ, ∀ l ∈ t, l.1 < n) →
      ∃ u v : ℕ, 0 < v ∧ g (encodeInstance n q φ) = encodeRat u v ∧
        |(u : ℚ) / v - (countSat n φ : ℚ)| ≤ (2 : ℚ) ^ n / (q : ℚ)) :
    ∀ (n q : ℕ) (φ : DNF), 2 ≤ q → (∀ t ∈ φ, ∀ l ∈ t, l.1 < n) →
      ∃ u v : ℕ, 0 < v ∧ karpLubyPoly g (encodeInstance n q φ) = encodeRat u v ∧
        (1 - 1 / (q : ℚ)) * countSat n φ ≤ (u : ℚ) / v ∧
        (u : ℚ) / v ≤ (1 + 1 / (q : ℚ)) * countSat n φ := by
  intro n q φ hq hvars
  unfold karpLubyPoly karpLubyStage2
  rw [decodeInstancePoly_encodeInstance]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  set terms := cleanDNF φ
  have hCountEq : countSat n terms = countSat n φ := countSat_cleanDNF n φ
  by_cases hempty : terms.isEmpty = true
  · rw [if_pos hempty]
    have hnil : terms = [] := List.isEmpty_iff.mp hempty
    have hC0 : countSat n φ = 0 := by
      rw [← hCountEq, hnil, countSat_eq_card]
      have : IsEmpty {a : Fin n → Bool // satDNF n [] a} := ⟨fun ⟨_, t, ht, _⟩ => nomatch ht⟩
      simp
    refine ⟨0, 1, by omega, rfl, ?_, ?_⟩ <;> simp [hC0]
  · rw [if_neg hempty]
    have hmPos : 1 ≤ terms.length := by
      cases h : terms with
      | nil => rw [h] at hempty; simp at hempty
      | cons _ _ => simp
    set m := terms.length
    have hmqGe2 : 2 ≤ m * q := by nlinarith
    have hmqRep : terms.flatMap (fun _ => List.replicate q true) = List.replicate (m * q) true := by
      have haux : ∀ (l : DNF), l.flatMap (fun _ => List.replicate q true) = List.replicate (l.length * q) true := by
        intro l
        induction l with
        | nil => simp
        | cons _ rest ih =>
          rw [List.flatMap_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm, List.replicate_add]
      exact haux terms
    set subs := buildSubs n terms
    have hSubsEq : buildSubsPoly (List.replicate n true, terms) = subs := by
      simp [buildSubsPoly_eq, subs]
    rw [hmqRep, hSubsEq]
    obtain ⟨hSubsAll, hSubsSum⟩ := buildSubs_spec n terms (cleanDNF_nodup φ) (cleanDNF_vars_lt hvars)
    have hSubOracle : ∀ sub ∈ subs,
        let r := decodeRatPoly (g (encodeInstancePoly ((sub.1, List.replicate (m * q) true), sub.2)))
        0 < r.2 ∧
        |(r.1 : ℚ) / (r.2 : ℚ) - (countSat sub.1.length sub.2 : ℚ)| ≤
          (2 : ℚ) ^ sub.1.length / ((m * q : ℕ) : ℚ) := by
      intro sub hsub
      obtain ⟨hrep, hsubVars, _, _⟩ := hSubsAll sub hsub
      have henc : encodeInstancePoly ((sub.1, List.replicate (m * q) true), sub.2) =
          encodeInstance sub.1.length (m * q) sub.2 := by
        conv_lhs => rw [hrep]
        exact encodeInstancePoly_eq sub.1.length (m * q) sub.2
      obtain ⟨u, v, hvPos, hgEq, hErr⟩ := hadd sub.1.length (m * q) sub.2 hmqGe2 hsubVars
      dsimp only
      rw [henc, hgEq, decodeRatPoly_encodeRat]
      exact ⟨hvPos, hErr⟩
    set queries := subs.map (fun sub => encodeInstancePoly ((sub.1, List.replicate (m * q) true), sub.2))
    set rats := (queries.map g).map decodeRatPoly
    have hRatsEq : rats = subs.map (fun sub => decodeRatPoly (g (encodeInstancePoly ((sub.1, List.replicate (m * q) true), sub.2)))) := by
      simp [rats, queries, List.map_map, Function.comp_def]
    have hRatsPos : ∀ r ∈ rats, 0 < r.2 := by
      rw [hRatsEq]
      intro r hr
      obtain ⟨sub, hsub, rfl⟩ := List.mem_map.mp hr
      exact (hSubOracle sub hsub).1
    obtain ⟨hVpos, hUVeq⟩ := ratSum_spec rats hRatsPos
    set uv := ratSum rats
    set S := (subs.map (fun sub => 2 ^ sub.1.length)).sum
    have hDenEq : (if decide (uv.2 = 0) = true then 1 else uv.2) = uv.2 := by
      rw [if_neg (by simp; omega)]
    rw [hDenEq]
    let hs : List (ℕ × (ℕ × (ℕ × ℕ))) :=
      subs.map (fun sub => (sub.1.length, (countSat sub.1.length sub.2,
        decodeRatPoly (g (encodeInstancePoly ((sub.1, List.replicate (m * q) true), sub.2))))))
    have hhsLen : hs.length = m := by simp [hs, subs, buildSubs_length, m]
    have hhsC : countSat n φ = (hs.map (fun x => 2 ^ x.1 - x.2.1)).sum := by
      rw [← hCountEq, hSubsSum]
      simp [hs, subs, List.map_map, Function.comp_def]
    have hhsS : S = (hs.map (fun x => 2 ^ x.1)).sum := by
      simp [S, hs, List.map_map, Function.comp_def]
    have hSle : S ≤ m * countSat n φ := by
      rw [← hCountEq]
      have haux : ∀ (l : List (List Bool × DNF)),
          (∀ sub ∈ l, 2 ^ sub.1.length ≤ countSat n terms) →
          (l.map (fun sub => 2 ^ sub.1.length)).sum ≤ l.length * countSat n terms := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons sub rest ih =>
          intro hl
          have h1 := hl sub (by simp)
          have h2 := ih (fun x hx => hl x (by simp [hx]))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      have hle := haux subs (fun sub hsub => (hSubsAll sub hsub).2.2.2)
      rwa [buildSubs_length] at hle
    have hhsUV : (uv.1 : ℚ) / (uv.2 : ℚ) = (hs.map (fun x => (x.2.2.1 : ℚ) / (x.2.2.2 : ℚ))).sum := by
      rw [hUVeq, hRatsEq]
      simp [hs, List.map_map, Function.comp_def]
    have hhsEach : ∀ x ∈ hs, x.2.1 ≤ 2 ^ x.1 ∧
        |(x.2.2.1 : ℚ) / (x.2.2.2 : ℚ) - (x.2.1 : ℚ)| ≤ (2 : ℚ) ^ x.1 / ((m * q : ℕ) : ℚ) := by
      intro x hx
      obtain ⟨sub, hsub, rfl⟩ := List.mem_map.mp hx
      exact ⟨(hSubsAll sub hsub).2.2.1, (hSubOracle sub hsub).2⟩
    obtain ⟨_, hLo, hHi⟩ := karp_luby_error_bound hmPos hq hVpos hs hhsLen hhsC hhsS hSle hhsUV hhsEach
    exact ⟨S * uv.2 - uv.1, uv.2, hVpos, encodeRatPoly_eq _ _, hLo, hHi⟩

end OMA.DnfRelCountH2.Impl

theorem OMA.solution : OMA.R_dnf_deterministic_relative_counting_R1.H2 := by
  intro g hg hadd
  exact ⟨OMA.DnfRelCountH2.Impl.karpLubyPoly g,
    OMA.DnfRelCountH2.PolyBridge.polyTimeFun_of_isPolyTime
      (OMA.DnfRelCountH2.Impl.isPolyTime_karpLubyPoly
        (OMA.DnfRelCountH2.PolyBridge.isPolyTime_of_polyTimeFun hg)),
    OMA.DnfRelCountH2.Impl.karpLubyPoly_correct g hadd⟩
