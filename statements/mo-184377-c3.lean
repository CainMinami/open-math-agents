-- corrects: mo-184377-c2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A determining equation for the mean of a random Riccati recursion

Source https://mathoverflow.net/questions/184377
See https://github.com/lefttosolve2/open-math-agents/issues/429986.

We take all entries at all times to be independent standard normal.
The previous edition shows why the marginal assumption alone is insufficient.
A is arbitrary, Z and W are positive definite. Matrix inequalities are in
Loewner order. The mean is the actual expectation over finite histories,
starting at zero.

Solve M + B(X) = X + E B(F_H(X)), B(0) = 0 on the positive semidefinite cone.
The expectation uses only the specified Gaussian law of a single H.
The equation is linear in M and B, and determines M uniquely among solutions
of at most linear growth. In particular M = B(W). The theorem proves that
the means converge entrywise to M and supplies two error bounds.

Take w > 0 with W ≥ wI. Choose s ≥ 1 by testing a single-step expected
trace at sW. Such s always exist. The error in any entry is bounded both
by (s+1) times the next increase in expected trace and by sw(s/(1+s))^l.
-/

namespace OMA.S_mo_184377_c3

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped MatrixOrder ENNReal NNReal Topology

variable {n : ℕ}

/- Model conventions from kent234535, https://github.com/lefttosolve2/open-math-agents/blob/2dfacdac67571fa5610a19c198fc8339610fe900/statements/mo-184377-c2.lean#L9-L28 -/

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def step (A Z W H X : Mat n) : Mat n :=
  A * (X - X * Hᵀ * (H * X * Hᵀ + Z)⁻¹ * H * X) * Aᵀ + W

abbrev Cone (n : ℕ) := {X : Mat n // 0 ≤ X}

instance coneMeasurableSpace (n : ℕ) : MeasurableSpace (Cone n) := borel _

instance coneBorel (n : ℕ) : BorelSpace (Cone n) := ⟨rfl⟩

/-- Arbitrary real A and positive definite observation and process covariances. -/
structure Model (n : ℕ) where
  A : Mat n
  Z : Mat n
  W : Mat n
  hz : Z.PosDef
  hw : W.PosDef

abbrev Noise (n : ℕ) := Fin n × Fin n → ℝ

/-- All entries of a single observation are independent standard normals. -/
noncomputable def law (n : ℕ) : Measure (Noise n) :=
  Measure.pi (fun _ => gaussianReal 0 1)

noncomputable def matrixOf (y : Noise n) : Mat n := Matrix.of fun i j => y (i,j)

noncomputable def update (D : Model n) (X : Mat n) (y : Noise n) : Mat n :=
  step D.A D.Z D.W (matrixOf y) X

/-- The one-step Markov operator on scalar functions. -/
noncomputable def T (D : Model n) (f : Mat n → ℝ) (X : Mat n) : ℝ :=
  ∫ y, f (update D X y) ∂law n

/-- Borel measurable on the positive semidefinite cone with at most linear growth. -/
def admissible (f : Mat n → ℝ) : Prop :=
  Measurable (fun X : Cone n => f X.val) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : Mat n, 0 ≤ X → |f X| ≤ K * (1 + X.trace)

/-- A finite observation history. -/
abbrev History (n k : ℕ) := Fin k → Noise n

/-- Independent observations over all time steps. -/
noncomputable def histories (n k : ℕ) : Measure (History n k) :=
  Measure.pi (fun _ => law n)

/-- Apply the first update, then the remaining ones in order. -/
noncomputable def path (D : Model n) : (k : ℕ) → Mat n → History n k → Mat n
  | 0, X, _ => X
  | k+1, X, ω => path D k (update D X (ω 0)) (fun i => ω i.succ)

noncomputable def moment (D : Model n) (k : ℕ) (f : Mat n → ℝ) : ℝ :=
  ∫ ω, f (path D k 0 ω) ∂histories n k

noncomputable def mean (D : Model n) (k : ℕ) : Mat n :=
  Matrix.of fun i j => moment D k (fun X => X i j)

/-- The constant M in the normalized Poisson equation for the identity cost. -/
def Poisson (D : Model n) (M : Mat n) : Prop :=
  ∃ B : Mat n → Mat n, B 0 = 0 ∧
    (∀ i j, admissible (fun X => B X i j)) ∧
    ∀ X, 0 ≤ X → ∀ i j, M i j + B X i j = X i j + T D (fun Y => B Y i j) X

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ D : Model n,
      (∀ (l : ℕ) (ω : History n l) (H : Mat n),
        IsUnit (H * path D l 0 ω * Hᵀ + D.Z).det) ∧
      (∀ (l : ℕ) (i j : Fin n),
        Integrable (fun ω => path D l 0 ω i j) (histories n l)) ∧
      (∃ M : Mat n,
        (∀ M', Poisson D M' ↔ M' = M) ∧
        (∀ i j, Tendsto (fun l => mean D l i j) atTop (𝓝 (M i j))) ∧
        (∃ w : ℝ, 0 < w ∧ w • (1 : Mat n) ≤ D.W) ∧
        ∀ w : ℝ, 0 < w → w • (1 : Mat n) ≤ D.W →
          (∃ s : ℕ, 0 < s ∧ T D Matrix.trace ((s:ℝ) • D.W) ≤ s*w/2) ∧
          ∀ s : ℕ, 0 < s → T D Matrix.trace ((s:ℝ) • D.W) ≤ s*w/2 →
          ∀ (l : ℕ) (i j : Fin n),
            |M i j - mean D l i j| ≤ (1+s) *
              (moment D (l+1) Matrix.trace - moment D l Matrix.trace) ∧
            |M i j - mean D l i j| ≤ s*w * ((s:ℝ)/(1+s))^l) := by
  sorry

end OMA.S_mo_184377_c3
