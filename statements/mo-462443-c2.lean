-- corrects: mo-462443
import Mathlib

/-!
MathOverflow 462443.  Use Bessel's angular integral (DLMF 10.9.1)
and reduce the primitive to a fixed square quadrature of elementary
sinc functions. The value at zero frequency is taken by continuity.
-/
namespace OMA.S_mo_462443_c2
open Real MeasureTheory Set
noncomputable section

/-- Zeroth-order Bessel function of the first kind, in Bessel's integral form. -/
def J₀ (z : ℝ) : ℝ := (∫ t in Icc (0 : ℝ) π, cos (z * cos t)) / π

def wave (w x : ℝ) : ℝ := x * sinc (w * x)

def kernel (a b k x : ℝ) : ℝ :=
  (wave (k + a + b) x + wave (k + a - b) x +
   wave (k - a + b) x + wave (k - a - b) x) / 4

/-- A primitive normalized to vanish at the origin. -/
def primitive (α β k x : ℝ) : ℝ :=
  (∫ p in (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π),
    kernel (α * cos p.1) (β * cos p.2) k x ∂(volume.prod volume)) / π ^ 2

theorem main : ∀ α β k : ℝ, primitive α β k 0 = 0 ∧
    ∀ x : ℝ, HasDerivAt (primitive α β k)
      (J₀ (α * x) * J₀ (β * x) * cos (k * x)) x := by sorry

end
end OMA.S_mo_462443_c2
