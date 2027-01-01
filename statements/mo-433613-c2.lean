-- corrects: mo-433613
import Mathlib

namespace OMA.S_mo_433613_c2
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Data (m n : ℕ) := Vec n →L[ℝ] Vec m
abbrev Entries (m n : ℕ) := Fin m × Fin n → ℝ

variable {m n : ℕ}

/-- A rectangular data matrix acting on Euclidean column vectors. -/
noncomputable def noise (z : Entries m n) : Data m n :=
  (Matrix.toEuclideanLin (Matrix.of fun i j => z (i,j))).toContinuousLinearMap

/-- S is a leading right singular subspace. The squared singular values
on S are at least a and those on its orthogonal complement at most b. -/
def Gap (X : Data m n) (S : Submodule ℝ (Vec n)) (a b : ℝ) : Prop :=
  b < a ∧
  (∀ u ∈ S, a * ‖u‖^2 ≤ ‖X u‖^2) ∧
  (∀ w ∈ Sᗮ, ‖X w‖^2 ≤ b * ‖w‖^2) ∧
  ∀ u ∈ S, ∀ w ∈ Sᗮ, ⟪X u, X w⟫ = 0

/-- Unit eigenvector of YᵀY with eigenvalue t among the k largest,
including ties, using the Courant-Fischer characterization. -/
def Leading (Y : Data m n) (k : ℕ) (v : Vec n) (t : ℝ) : Prop :=
  ‖v‖ = 1 ∧ (∀ w, ⟪Y v, Y w⟫ = t * ⟪v, w⟫) ∧
  ∀ T : Submodule ℝ (Vec n), Module.finrank ℝ T = k →
    ∃ x ∈ T, ‖x‖ = 1 ∧ ‖Y x‖^2 ≤ t

/-- Robustness of the first k right singular vectors under iid N(0,σ²)
entry noise, realized by scaling a standard Gaussian matrix. At each
confidence q below one the same event works for all noise scales.
For δ = σ C (2 ‖X‖ + σ C) smaller than the squared spectral gap,
the sine of the angle to S is at most δ / (a - b - δ).
For k = 1 this compares singular lines up to sign.
https://mathoverflow.net/questions/433613 -/
theorem main :
    ∀ (m n : ℕ), ∀ q : ENNReal, q < 1 →
    ∃ C : ℝ, 0 < C ∧ ∃ G : Set (Entries m n), MeasurableSet G ∧
      q < (Measure.pi fun _ : Fin m × Fin n => gaussianReal 0 1) G ∧
      ∀ (k : ℕ), 0 < k → k < n →
      ∀ (X : Data m n) (S : Submodule ℝ (Vec n)), Module.finrank ℝ S = k →
      ∀ a b : ℝ, Gap X S a b →
      ∀ z ∈ G, ∀ σ : ℝ, 0 ≤ σ →
      ∀ (v : Vec n) (t : ℝ), Leading (X + σ • noise z) k v t →
      let δ := σ * C * (2 * ‖X‖ + σ * C)
      (a - b - δ) * ‖v - S.starProjection v‖ ≤ δ := by sorry

end OMA.S_mo_433613_c2
