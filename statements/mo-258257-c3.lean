-- corrects: mo-258257-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/258257

The variance of a threshold count is not determined by lag-one Pearson correlation,
even for a fixed stationary marginal law and fixed thresholds. The finite-chain
reversal from mo-258257-c2 is supplemented by equal-correlation chains with unequal
count variances and by a negative exceedance covariance at positive correlation.
Stationary positive AR(1) processes also reverse monotonicity, even with a common
uniform marginal law and positive coefficients. The count formula applies on
arbitrary probability spaces, including infinite chains. The two-state-coordinate
variance and Pearson correlation of the finite chains are computed under their
stationary pair laws. The affine transition
formula works at either sign of the coefficient, including zero.

The AR(1) examples have X = 1 + U and evolve by U' = (U + J) / k, with fresh
independent uniform digits J in {0,...,k-1}. The stationary law of U is uniform
on [0,1]. These stationary processes are ergodic: on the two-sided iid digit
space U at each time is the base-k sum of the digits back from that time,
so the process is a factor of the ergodic iid shift. The affine transition
for X has coefficient 1/k and innovation (k-1+J)/k. The probabilities used
below are interval lengths averaged over the possible independent digits.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_258257_c3

noncomputable def hit {Ω : Type*} (X : Ω → ℝ) (i : ℝ) : Ω → ℝ :=
  Set.indicator {ω | i < X ω} (fun _ => 1)

noncomputable def tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (i : ℝ) : ℝ :=
  μ.real {ω | i < X ω}

noncomputable def jointTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (i j : ℝ) : ℝ :=
  μ.real {ω | i < X ω ∧ j < Y ω}

/-- An exact formula for the actual variance, with the diagonal included. -/
def CountFormula : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} (X : Fin N → Ω → ℝ) (i : Fin N → ℝ),
    (∀ n, Measurable (X n)) →
    variance (fun ω => ∑ n, hit (X n) (i n) ω) μ =
      ∑ n, ∑ m, (jointTail μ (X n) (X m) (i n) (i m) -
        tail μ (X n) (i n) * tail μ (X m) (i m))

/-- X is the current state, and Z is the independent innovation in an
affine transition. At lag d in an AR(1) model, a is the d-th power of
the coefficient and Z is the sum of the intervening weighted innovations. -/
def AffineFormula : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Z : Ω → ℝ) (a i j : ℝ), Measurable X → Measurable Z →
    IndepFun X Z μ →
    jointTail μ X (fun ω => a * X ω + Z ω) i j =
      ((μ.map X).prod (μ.map Z)).real {p | i < p.1 ∧ j < a * p.1 + p.2}

/-- For equal stationary marginal laws and positive finite variance, this
quotient is Pearson correlation. The formula covers every real coefficient. -/
def AffinePearson : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Z : Ω → ℝ) (a : ℝ), MemLp X 2 μ → MemLp Z 2 μ → IndepFun X Z μ →
      0 < variance X μ →
      covariance X (fun ω => a * X ω + Z ω) μ / variance X μ = a

def StationaryChain {k : ℕ} (π : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ a b, 0 ≤ P a b) ∧ (∀ a, ∑ b, P a b = 1) ∧
  (∃ d : ℕ, 0 < d ∧ ∀ a b, 0 < (P ^ d) a b) ∧
  (∀ a, 0 < π a) ∧ (∑ a, π a = 1) ∧ (∀ b, ∑ a, π a * P a b = π b)

noncomputable def stateVar {k : ℕ} (π x : Fin k → ℝ) : ℝ :=
  (∑ a, π a * x a ^ 2) - (∑ a, π a * x a) ^ 2

noncomputable def chainCorr {k : ℕ} (π x : Fin k → ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ((∑ a, ∑ b, π a * P a b * (x a * x b)) - (∑ a, π a * x a) ^ 2) / stateVar π x

noncomputable def chainTail {k : ℕ} (π x : Fin k → ℝ) (i : ℝ) : ℝ :=
  ∑ a, if i < x a then π a else 0

noncomputable def chainJoint {k : ℕ} (π x : Fin k → ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) (i j : ℝ) : ℝ :=
  ∑ a, ∑ b, if i < x a ∧ j < x b then π a * P a b else 0

def pairVar (p q r : ℝ) : ℝ :=
  p * (1 - p) + q * (1 - q) + 2 * (r - p * q)

noncomputable def chainPairVar {k : ℕ} (π x : Fin k → ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) (i j : ℝ) : ℝ :=
  pairVar (chainTail π x i) (chainTail π x j) (chainJoint π x P i j)

noncomputable def pairCount {Ω : Type*} (X Y : Ω → ℝ) (i j : ℝ) (ω : Ω) : ℝ :=
  hit X i ω + hit Y j ω

/-- The two consecutive states have the probability mass π(a) P(a,b).
The displayed quantities use the actual coordinate variables. The quotient is
Pearson correlation when the common variance is positive. -/
noncomputable def chainPairMeasure {k : ℕ} (π : Fin k → ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) : Measure (Fin k × Fin k) :=
  ∑ q : Fin k × Fin k, ENNReal.ofReal (π q.1 * P q.1 q.2) • Measure.dirac q

def MarkovPairFormula : Prop :=
  ∀ {k : ℕ} (π x : Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ),
    StationaryChain π P →
    let μ := chainPairMeasure π P
    let X := fun q : Fin k × Fin k => x q.1
    let Y := fun q : Fin k × Fin k => x q.2
    IsProbabilityMeasure μ ∧
    μ.map X = μ.map Y ∧
    variance X μ = stateVar π x ∧
    covariance X Y μ / variance X μ = chainCorr π x P ∧
    ∀ i j, variance (pairCount X Y i j) μ = chainPairVar π x P i j

def MarkovCounterexamples : Prop :=
  ∃ (π x : Fin 3 → ℝ) (P Q R : Matrix (Fin 3) (Fin 3) ℝ) (i : ℝ),
    (∀ a, 0 < x a) ∧ Function.Injective x ∧ 0 < stateVar π x ∧
    StationaryChain π P ∧ StationaryChain π Q ∧ StationaryChain π R ∧
    0 < chainCorr π x P ∧ chainCorr π x P < chainCorr π x Q ∧
    chainPairVar π x Q i i < chainPairVar π x P i i ∧
    chainCorr π x R = chainCorr π x P ∧
    chainPairVar π x R i i < chainPairVar π x P i i ∧
    chainJoint π x R i i < chainTail π x i ^ 2

noncomputable def uniformTail (i : ℝ) : ℝ := max 0 (1 - max 0 (i - 1))

/-- Given digit b, both hits occur when U exceeds the larger of
i - 1 and k * (j - 1) - b. The probability is the remaining length in [0,1]. -/
noncomputable def digitJoint (k : ℕ) (i j : ℝ) : ℝ :=
  (∑ b : Fin k, uniformTail (max i (1 + (k : ℝ) * (j - 1) - (b.val : ℝ)))) / k

noncomputable def digitPairVar (k : ℕ) (i j : ℝ) : ℝ :=
  pairVar (uniformTail i) (uniformTail j) (digitJoint k i j)

/-- The actual joint tail of the affine digit transition and the invariance
of the uniform law, tested on all upper half-lines. -/
def DigitFormula : Prop :=
  ∀ k : ℕ, 0 < k →
    (∀ i j, digitJoint k i j =
      (∑ b : Fin k, volume.real {u : ℝ | u ∈ Set.Ioc 0 1 ∧ i < 1 + u ∧
        j < 1 + (u + (b.val : ℝ)) / k}) / k) ∧
    ∀ j, digitJoint k 1 j = uniformTail j

def pathShift (x : ℕ → ℝ) : ℕ → ℝ := fun n => x (n + 1)

def StationaryAR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a : ℝ)
    (X Z : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Measurable (X n) ∧ Measurable (Z n)) ∧
  (∀ n ω, 0 < X n ω) ∧
  Ergodic pathShift (μ.map (fun ω n => X n ω)) ∧
  (∀ n, μ.map (X n) = volume.restrict (Set.Ioc 1 2)) ∧
  iIndepFun Z μ ∧ (∀ n, μ.map (Z n) = μ.map (Z 0)) ∧
  (∀ n, IndepFun (fun ω (m : Fin (n + 1)) => X m ω) (Z n) μ) ∧
  (∀ n ω, X (n + 1) ω = a * X n ω + Z n ω) ∧
  ∀ n, 0 < variance (X n) μ ∧ covariance (X n) (X (n + 1)) μ / variance (X n) μ = a

def ARWitness (k : ℕ) (v : ℝ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : @Measure Ω m)
    (_ : IsProbabilityMeasure μ) (X Z : ℕ → Ω → ℝ),
    StationaryAR μ ((k : ℝ)⁻¹) X Z ∧
    (∀ i j, variance (pairCount (X 0) (X 1) i j) μ = digitPairVar k i j) ∧
    variance (pairCount (X 0) (X 1) (3/2) (3/2)) μ = v

def ARCounterexample : Prop :=
  (0 : ℝ) < 1 / 3 ∧ (1 : ℝ) / 3 < 1 / 2 ∧
  ARWitness 3 (2/3) ∧ ARWitness 2 (1/2)

theorem main : CountFormula ∧ AffineFormula ∧ AffinePearson ∧
    MarkovPairFormula ∧ MarkovCounterexamples ∧ DigitFormula ∧ ARCounterexample := by
  sorry

end OMA.S_mo_258257_c3
