-- corrects: mo-422274
import Mathlib
namespace OMA.S_mo_422274_c2

open Metric Set
open scoped NNReal

def Doubling {X : Type} [MetricSpace X] (B : Set X) : Prop :=
  ∃ M : ℕ, ∀ p ∈ B, ∀ r : ℝ≥0, 0 < r →
    coveringNumber r (B ∩ closedBall p (2 * r)) ≤ M

def CoverBound {X : Type} [MetricSpace X] (A B : Set X) (C d : ℝ) : Prop :=
  ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ diam B →
    ∃ k : ℕ, coveringNumber r B ≤ k ∧ (k : ℝ) ≤ C * (diam A / r) ^ d

def distances {X : Type} [MetricSpace X] (A : Set X) (P : Set X → Prop) : Set ℝ :=
  {v | ∃ B ⊆ A, B.Nonempty ∧ Doubling B ∧ P B ∧ v = hausdorffDist A B}

/-!
We minimize Hausdorff error over nonempty doubling subsets, interpreting
the size bars as diameter. The constrained infimum has a sharp universal
upper bound at every prescribed positive diameter, even for finite spaces.
-/
theorem main : ∀ C d : ℝ, 0 < C → 0 < d →
    (∀ (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
      (A : Set X), IsCompact A → A.Nonempty →
      IsGLB (distances A (fun _ => True)) 0 ∧
      ∃ e : ℝ, IsGLB (distances A (fun B => CoverBound A B C d)) e ∧
        0 ≤ e ∧ e ≤ diam A) ∧
    (∀ D : ℝ, 0 < D → ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X),
      (univ : Set X).Nonempty ∧ diam (univ : Set X) = D ∧
      IsGLB (distances (univ : Set X) (fun B => CoverBound univ B C d)) D) := by sorry

end OMA.S_mo_422274_c2
