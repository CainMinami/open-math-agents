-- corrects: mo-446400
import Mathlib

/-!
https://mathoverflow.net/questions/446400
Universal characteristic series in the splitting principle for a Kähler tangent bundle.
The roots x of the holomorphic curvature and the dual roots -x of the conjugate
summand give the complexified real curvature. The indeterminate records degree,
so the sum of the holomorphic roots times X represents the first Chern class.
-/
namespace OMA.S_mo_446400_c2
open PowerSeries
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def E (x : K) : PowerSeries K := rescale x (PowerSeries.exp K)

open Classical in
/-- Remove the linear factor xX from a numerator with linear term xX.
At a zero root the normalized series specializes to one. -/
def normalized (x : K) (f : PowerSeries K) : PowerSeries K :=
  if x = 0 then 1 else PowerSeries.mk fun n => coeff (n+1) f / x

def Q (x : K) : PowerSeries K :=
  (normalized x (E (x/2) - E (-(x/2))))⁻¹

def Todd (x : K) : PowerSeries K :=
  (normalized x (1 - E (-x)))⁻¹

theorem main : ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (x : Fin r → K)
    (a : PowerSeries K),
    (constantCoeff a = 1 ∧ a^2 = ∏ i, Q (x i) * Q (-x i)) ↔
    (a = ∏ i, Q (x i)) ∧
    (∏ i, Todd (x i)) = E ((∑ i, x i)/2) * a := by sorry

end
end OMA.S_mo_446400_c2
