-- corrects: mo-271853-c2
import Mathlib

/-!
# Scalar approximation in the operator norm

Source: https://mathoverflow.net/questions/271853 (CC BY-SA).
The comparison search of mo-271853-c2 is implemented with entry arithmetic.
The algorithm searches two scalar coordinates with ternary search. It bisects
the norm using positive pivots on a Hermitian block matrix. Rational input
uses only rational arithmetic, including divisions and comparisons. The error
is relative to the objective at zero. The count charges each ordered-field operation, comparison, and natural-number
cast. The same loops compute the result and accumulate this count. The bound
uses the unit-cost arithmetic model on an ordered field, including the
rational field.

The Frobenius projection has the exact worst-case factor (1 + √(min m n))/2
in every positive rectangular dimension. The statement also gives the
minimizing scalar for the positive definite application.
-/

namespace OMA.S_mo_271853_c3

open Matrix Finset
open scoped Matrix.Norms.L2Operator

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
abbrev Pair (K : Type) [Ring K] := QuadraticAlgebra K (-1) 0
abbrev Input (K : Type) [Ring K] (m n : ℕ) := Matrix (Fin m) (Fin n) (Pair K)

def lift {K : Type} [Ring K] (e : K →+* ℝ) (z : Pair K) : ℂ :=
  ⟨e z.re, e z.im⟩

def tabulate {α : Type} {m n : ℕ} (f : Fin m → Fin n → α) : Matrix (Fin m) (Fin n) α :=
  let rows := Vector.ofFn (fun i => Vector.ofFn (f i))
  fun i j => (rows.get i).get j

def conjugate {K : Type} [Ring K] (z : Pair K) : Pair K := ⟨z.re, -z.im⟩

def pivotStep {K : Type} [Field K] {n : ℕ} (A : Input K (n+1) (n+1)) :
    Input K n n :=
  let inv := (A 0 0).re⁻¹
  tabulate fun i j => A i.succ j.succ - (⟨inv, 0⟩ : Pair K) * A i.succ 0 * A 0 j.succ

def positivePivots {K : Type} [Field K] [LinearOrder K] :
    (n : ℕ) → Input K n n → Bool
  | 0, _ => true
  | n+1, A => if 0 < (A 0 0).re then positivePivots n (pivotStep A) else false

def block {K : Type} [Field K] {m n : ℕ} (A : Input K m n) (t : K) :
    Input K (m+n) (m+n) :=
  tabulate <| Fin.addCases
    (fun i => Fin.addCases (fun j => if i = j then ⟨t, 0⟩ else 0) (A i))
    (fun i => Fin.addCases (fun j => conjugate (A j i))
      (fun j => if i = j then ⟨t, 0⟩ else 0))

def bisect {K : Type} [Field K] [LinearOrder K] (test : K → Bool) :
    ℕ → K → K → K
  | 0, _, b => b
  | d+1, a, b =>
    let t := (a+b)/2
    if test t then bisect test d a t else bisect test d t b

def search {K α : Type} [Field K] [LinearOrder K] (eval : K → α) (score : α → K) :
    ℕ → K → K → α
  | 0, a, _ => eval a
  | d+1, a, b =>
    let p := (2*a+b)/3
    let q := (a+2*b)/3
    if score (eval p) ≤ score (eval q)
    then search eval score d a q
    else search eval score d p b

def size {K : Type} [Field K] [LinearOrder K] {m n : ℕ} (A : Input K m n) : K :=
  ∑ i, ∑ j, (|(A i j).re| + |(A i j).im|)

def steps (m n k : ℕ) : ℕ := 4*(k + 4*((m+1)*(n+1)) + 4) + 16

def algorithmAtDepth {K : Type} [Field K] [LinearOrder K] {m n : ℕ}
    (X Y : Input K m n) (d : ℕ) : Pair K :=
  let S := size X
  let T := size Y
  if T = 0 then 0 else
  let D : K := 2 * ((m+1 : ℕ) : K) * ((n+1 : ℕ) : K)
  let R := 2 * D * S / T
  let U := S + 2*R*T
  let score := fun z =>
    let A := tabulate (fun i j => X i j - z * Y i j)
    bisect (fun t => positivePivots (m+n) (block A t)) d 0 U
  search (fun x => search (fun y => (⟨x,y⟩ : Pair K)) score d (-R) R) score d (-R) R

def algorithm {K : Type} [Field K] [LinearOrder K] {m n : ℕ}
    (X Y : Input K m n) (k : ℕ) : Pair K :=
  algorithmAtDepth X Y (steps m n k)

/-- The result of a computation and its count of ordered-field operations. -/
structure Metered (α : Type) where
  value : α
  count : ℕ

def Metered.ret {α : Type} (a : α) : Metered α := ⟨a, 0⟩

def Metered.seq {α β : Type} (a : Metered α) (f : α → Metered β) : Metered β :=
  let b := f a.value
  ⟨b.value, a.count + b.count⟩

instance : Monad Metered where
  pure := Metered.ret
  bind := Metered.seq

/-- Charge one for a single field operation or comparison. -/
def scalar {α : Type} (a : α) : Metered α := ⟨a, 1⟩

def tabulateCounted {α : Type} {m n : ℕ} (f : Fin m → Fin n → Metered α) :
    Metered (Matrix (Fin m) (Fin n) α) :=
  let entries := tabulate f
  ⟨tabulate (fun i j => (entries i j).value), ∑ i, ∑ j, (entries i j).count⟩

def sumCounted {K : Type} [AddCommMonoid K] {n : ℕ} (f : Fin n → Metered K) :
    Metered K :=
  let entries := Vector.ofFn f
  ⟨∑ i, (entries.get i).value, ∑ i, ((entries.get i).count + 1)⟩

def absCounted {K : Type} [Field K] [LinearOrder K] (a : K) : Metered K := do
  let negative ← scalar (decide (a < 0))
  if negative then scalar (-a) else pure a

def sizeCounted {K : Type} [Field K] [LinearOrder K] {m n : ℕ} (A : Input K m n) :
    Metered K :=
  sumCounted fun i => sumCounted fun j => do
    let a ← absCounted (A i j).re
    let b ← absCounted (A i j).im
    scalar (a + b)

def pairMulCounted {K : Type} [Field K] (a b : Pair K) : Metered (Pair K) := do
  let ac ← scalar (a.re * b.re)
  let bd ← scalar (a.im * b.im)
  let ad ← scalar (a.re * b.im)
  let bc ← scalar (a.im * b.re)
  let re ← scalar (ac - bd)
  let im ← scalar (ad + bc)
  pure ⟨re, im⟩

def pairSubCounted {K : Type} [Field K] (a b : Pair K) : Metered (Pair K) := do
  let re ← scalar (a.re - b.re)
  let im ← scalar (a.im - b.im)
  pure ⟨re, im⟩

def pivotStepCounted {K : Type} [Field K] {n : ℕ} (A : Input K (n+1) (n+1)) :
    Metered (Input K n n) := do
  let inv ← scalar ((A 0 0).re⁻¹)
  tabulateCounted fun i j => do
    let a ← pairMulCounted ⟨inv, 0⟩ (A i.succ 0)
    let b ← pairMulCounted a (A 0 j.succ)
    pairSubCounted (A i.succ j.succ) b

def positivePivotsCounted {K : Type} [Field K] [LinearOrder K] :
    (n : ℕ) → Input K n n → Metered Bool
  | 0, _ => pure true
  | n+1, A => do
    let positive ← scalar (decide (0 < (A 0 0).re))
    if positive then
      let B ← pivotStepCounted A
      positivePivotsCounted n B
    else pure false

def blockCounted {K : Type} [Field K] {m n : ℕ} (A : Input K m n) (t : K) :
    Metered (Input K (m+n) (m+n)) :=
  tabulateCounted <| Fin.addCases
    (fun i => Fin.addCases (fun j => pure (if i = j then ⟨t, 0⟩ else 0))
      (fun j => pure (A i j)))
    (fun i => Fin.addCases (fun j => do
      let im ← scalar (-(A j i).im)
      pure ⟨(A j i).re, im⟩)
      (fun j => pure (if i = j then ⟨t, 0⟩ else 0)))

def bisectCounted {K : Type} [Field K] (test : K → Metered Bool) :
    ℕ → K → K → Metered K
  | 0, _, b => pure b
  | d+1, a, b => do
    let ab ← scalar (a+b)
    let t ← scalar (ab/2)
    let ok ← test t
    if ok then bisectCounted test d a t else bisectCounted test d t b

def searchCounted {K α : Type} [Field K] [LinearOrder K]
    (eval : K → Metered α) (score : α → Metered K) :
    ℕ → K → K → Metered α
  | 0, a, _ => eval a
  | d+1, a, b => do
    let a₂ ← scalar (2*a)
    let b₂ ← scalar (2*b)
    let p₃ ← scalar (a₂+b)
    let q₃ ← scalar (a+b₂)
    let p ← scalar (p₃/3)
    let q ← scalar (q₃/3)
    let x ← eval p
    let u ← score x
    let y ← eval q
    let v ← score y
    let left ← scalar (decide (u ≤ v))
    if left then searchCounted eval score d a q else searchCounted eval score d p b

def residualCounted {K : Type} [Field K] {m n : ℕ} (X Y : Input K m n) (z : Pair K) :
    Metered (Input K m n) :=
  tabulateCounted fun i j => do
    let a ← pairMulCounted z (Y i j)
    pairSubCounted (X i j) a

def scoreCounted {K : Type} [Field K] [LinearOrder K] {m n : ℕ}
    (X Y : Input K m n) (d : ℕ) (U : K) (z : Pair K) : Metered K := do
  let A ← residualCounted X Y z
  bisectCounted (fun t => do
    let B ← blockCounted A t
    positivePivotsCounted (m+n) B) d 0 U

def setupCounted {K : Type} [Field K] [LinearOrder K] {m n : ℕ}
    (X Y : Input K m n) : Metered (Option (K × K × K)) := do
  let S ← sizeCounted X
  let T ← sizeCounted Y
  let zeroY ← scalar (decide (T = 0))
  if zeroY then pure none else
    let rows ← scalar (((m+1 : ℕ) : K))
    let cols ← scalar (((n+1 : ℕ) : K))
    let twoRows ← scalar (2 * rows)
    let D ← scalar (twoRows * cols)
    let twoD ← scalar (2 * D)
    let Rnum ← scalar (twoD * S)
    let R ← scalar (Rnum / T)
    let twoR ← scalar (2 * R)
    let RT ← scalar (twoR * T)
    let U ← scalar (S + RT)
    let L ← scalar (-R)
    pure (some (L, R, U))

def algorithmCountedAtDepth {K : Type} [Field K] [LinearOrder K] {m n : ℕ}
    (X Y : Input K m n) (d : ℕ) : Metered (Pair K) := do
  let bounds ← setupCounted X Y
  match bounds with
  | none => pure 0
  | some (L, R, U) =>
    let score := scoreCounted X Y d U
    searchCounted (fun x => searchCounted (fun y => pure (⟨x,y⟩ : Pair K)) score d L R)
      score d L R

def algorithmCounted {K : Type} [Field K] [LinearOrder K] {m n : ℕ}
    (X Y : Input K m n) (k : ℕ) : Metered (Pair K) :=
  algorithmCountedAtDepth X Y (steps m n k)

noncomputable def objective {m n : ℕ} (X Y : Mat m n) (z : ℂ) : ℝ := ‖X-z•Y‖

noncomputable def coef {m n : ℕ} (X Y : Mat m n) : ℂ :=
  (∑ i, ∑ j, star (Y i j) * X i j) / ((∑ i, ∑ j, ‖Y i j‖^2 : ℝ) : ℂ)

theorem main :
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (e : K →+* ℝ), StrictMono e →
      ∀ m n (X Y : Input K m n) k z,
        objective (X.map (lift e)) (Y.map (lift e)) (lift e (algorithm X Y k)) ≤
          objective (X.map (lift e)) (Y.map (lift e)) z + ‖X.map (lift e)‖ / 2^k) ∧
    (∃ C : ℕ, ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (m n : ℕ) (X Y : Input K m n) (k : ℕ),
      (algorithmCounted X Y k).value = algorithm X Y k ∧
      (algorithmCounted X Y k).count ≤ C*(m+n+k+1)^9) ∧
    (∀ m n (X Y : Mat m n), ∃ z, ∀ w, objective X Y z ≤ objective X Y w) ∧
    (∀ m n, 0 < m → 0 < n →
      IsLeast {c : ℝ | ∀ (X Y : Mat m n) (z : ℂ),
        objective X Y (coef X Y) ≤ c * objective X Y z}
        ((1+Real.sqrt (min m n))/2)) ∧
    (∀ n (Y : Mat n n) (hY : Y.IsHermitian) (lo hi : ℝ), 0<lo →
      (∀ i, lo≤hY.eigenvalues i ∧ hY.eigenvalues i≤hi) →
      (∃ i, hY.eigenvalues i=lo) → (∃ j, hY.eigenvalues j=hi) →
      objective (1 : Mat n n) Y ((2/(lo+hi):ℝ):ℂ) = (hi-lo)/(hi+lo) ∧
        ∀ z : ℂ, (hi-lo)/(hi+lo) ≤ objective (1 : Mat n n) Y z) := by
  sorry

end OMA.S_mo_271853_c3
