-- corrects: oeis-a227013
import Mathlib

/-!
OEIS A227013 https://oeis.org/A227013
Index corrections and definitions adapted from Blake Stone (2026),
https://github.com/blakestone-x/math/tree/main/A227013 (Apache-2.0).
The cosine factor 2 cos(2πn/3) takes the exact values 2 and −1.
The recurrence ends at index n+7 and the series starts with a(1).
-/
namespace OMA.S_oeis_a227013_c2
open Finset PowerSeries

def reciprocalSum (a : ℚ) (d : ℕ) : ℚ := ∑ j ∈ range d, (a+1+(j:ℚ))⁻¹
/-- The number of integers strictly above `(n-1)^4` and at most `n^4`. -/
def blockLen (n : ℕ) : ℕ := n^4-(n-1)^4

/-- The literal harmonic mean of the consecutive quartic block. -/
def harmonic (n : ℕ) : ℚ :=
  (blockLen n:ℚ) / reciprocalSum (((n-1)^4:ℕ):ℚ) (blockLen n)

def source (n : ℕ) : ℤ := ⌊harmonic n⌋

/-- The exact factored denominator printed in OEIS A227013. -/
noncomputable def sourceDenominator : PowerSeries ℤ := (X-1)^5*(1+X+X^2)

/-- The exact numerator printed in OEIS A227013. -/
noncomputable def sourceNumerator : PowerSeries ℤ :=
  -1-C 2*X-C 22*X^2-C 23*X^3-C 20*X^4-
    C 4*X^5+C 2*X^6-C 3*X^7+X^8

/-- The literal source series, with its positive-index first term at degree zero. -/
noncomputable def sourceSeries : PowerSeries ℤ := PowerSeries.mk (fun n => source (n+1))


def proposed (n : ℕ) : ℚ :=
  let x : ℚ := n
  47/9 + 14*x + 41*x^2/3 + 6*x^3 + x^4 - (if n%3 = 0 then 2 else -1)/9

theorem main :
    source 1 = 1 ∧ source 2 = 6 ∧
    (∀ n : ℕ, 1 ≤ n → (source (n+2) : ℚ) = proposed n) ∧
    (∀ n : ℕ, 3 ≤ n →
      source (n+7) = 4*source (n+6)-6*source (n+5)+5*source (n+4)-
        5*source (n+3)+6*source (n+2)-4*source (n+1)+source n) ∧
    (source 9 ≠ 4*source 8-6*source 7+5*source 6-5*source 5+
      6*source 4-4*source 3+source 2) ∧
    sourceDenominator * sourceSeries = sourceNumerator := by sorry

end OMA.S_oeis_a227013_c2
