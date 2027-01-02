-- corrects: mo-371274
import Mathlib

/-!
For every column simultaneously, bound the squared Euclidean residual after
orthogonal projection onto the column space of X + W. On full column rank
inputs this is precisely the Gram projection in MO 371274. The estimate
also holds at deficient rank. The noise has common mean a and variance v.
No independence between the two matrices is required.
-/

namespace OMA.S_mo_371274_c2

open MeasureTheory ProbabilityTheory
open scoped NNReal

def col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => A i j)

def space {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :=
  Submodule.span ℝ (Set.range (col A))

theorem main : ∀ (m n : ℕ), 0 < n → n ≤ m →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X W : Ω → Matrix (Fin m) (Fin n) ℝ) (a : ℝ) (v : ℝ≥0),
    0 < v → v < 1 →
    iIndepFun (fun k : Fin m × Fin n => fun ω => X ω k.1 k.2) P →
    (∀ i j, HasLaw (fun ω => X ω i j) (gaussianReal 0 1) P) →
    iIndepFun (fun k : Fin m × Fin n => fun ω => W ω k.1 k.2) P →
    (∀ i j, HasLaw (fun ω => W ω i j) (gaussianReal a v) P) →
    ∀ t : ℝ, 0 ≤ t →
    P.real {ω | ∃ j : Fin n, (m : ℝ) * (|a| + t)^2 <
      ‖col (X ω) j - (space (X ω + W ω)).starProjection (col (X ω) j)‖^2} ≤
      2 * m * n * Real.exp (-(t^2) / (2 * (v : ℝ))) := by sorry

end OMA.S_mo_371274_c2
