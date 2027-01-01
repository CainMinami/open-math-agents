-- corrects: mo-238590
import Mathlib

/-!
MathOverflow 238590. On the plane we take maximal to mean maximal modulus.
We compare the radii and also the actual complex eigenvalues. A tie on the
peripheral circle can change the choice of eigenvalue even at zero error.
The bounds use the resolvent of the operator with smaller leading modulus.
No normality, simplicity or uniform Lipschitz constant is presumed.
-/

namespace OMA.S_mo_238590_c2
open MeasureTheory
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev H := Lp ℂ 2 (volume : Measure Plane)
abbrev Op := H →L[ℂ] H

def SmoothBounded (f : Plane → ℂ) : Prop :=
  ContDiff ℝ ⊤ f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- Hilbert-Schmidt integral kernel and its compact realization on L². -/
def ProductConvolution (g h : Plane → ℂ) (T : Op) : Prop :=
  MemLp (fun p : Plane × Plane => g p.1 * h (p.1 - p.2)) 2 volume ∧
  IsCompactOperator T ∧
  ∀ A : H, ∀ᵐ x ∂volume, T A x = g x * ∫ y, h (x - y) * A y

def Leading (T : Op) (z : ℂ) : Prop :=
  Module.End.HasEigenvalue T.toLinearMap z ∧
  ∀ w : ℂ, Module.End.HasEigenvalue T.toLinearMap w → ‖w‖ ≤ ‖z‖

def truncation (a : ℕ → Plane → ℂ) (n : ℕ) (x : Plane) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), a m x

/-- Peak resolvent norm on a region cut off at the common operator norm bound. -/
def peak (T : Op) (M : ℝ) (s : Set ℂ) : ℝ :=
  sSup ((fun z : ℂ => ‖resolvent T z‖) '' (Metric.closedBall 0 M ∩ s))

def radial (T : Op) (z : ℂ) (M ε : ℝ) : ℝ :=
  peak T M {w | ‖z‖ + ε ≤ ‖w‖}

def outerCap (T : Op) (z : ℂ) (M ε : ℝ) : ℝ :=
  peak T M {w | ‖z‖ ≤ ‖w‖ ∧ ε ≤ ‖z - w‖}

def tie (T : Op) (z : ℂ) (ε : ℝ) : Prop :=
  ∃ w : ℂ, Leading T w ∧ ε ≤ ‖z - w‖

/-- At each tolerance, exceeding it forces an explicit lower bound on the
operator error. The complex estimate allows a competing peripheral eigenvalue. -/
theorem main :
    ∀ (g h : Plane → ℂ) (a : ℕ → Plane → ℂ) (T : Op) (S : ℕ → Op),
    SmoothBounded g → SmoothBounded h →
    (∀ x, HasSum (fun m => a m x) (h x)) →
    ProductConvolution g h T →
    (∀ n, ProductConvolution g (truncation a n) (S n)) →
    ∀ (n : ℕ) (z w : ℂ), Leading T z → Leading (S n) w →
    ∀ M ε : ℝ, ‖T‖ ≤ M → ‖S n‖ ≤ M → 0 < ε →
    (ε ≤ |‖z‖ - ‖w‖| →
      1 ≤ max (radial T z M ε) (radial (S n) w M ε) * ‖T - S n‖) ∧
    (ε ≤ ‖z - w‖ → tie T z ε ∨ tie (S n) w ε ∨
      1 ≤ max (outerCap T z M ε) (outerCap (S n) w M ε) * ‖T - S n‖) := by sorry

end
end OMA.S_mo_238590_c2
