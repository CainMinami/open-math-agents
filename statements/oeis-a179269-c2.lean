-- corrects: oeis-a179269
import Mathlib

/-!
OEIS A179269, https://oeis.org/A179269
Ilya Gutkovskiy's generating function, coefficientwise in ℚ⟦X⟧.
The first gap is measured from zero. The empty partition is included.
The length refinement identifies each rational summand separately.
-/
namespace OMA.S_oeis_a179269_c2
open PowerSeries

def valid (previous gap : ℕ) : List ℕ → Prop
  | [] => True
  | p :: ps => previous + gap < p ∧ valid p (p - previous) ps

noncomputable def term (k : ℕ) : PowerSeries ℚ :=
  (X : PowerSeries ℚ) ^ (k * (k+1) * (k+2) / 6) *
    (∏ i ∈ Finset.range k, ((1 : PowerSeries ℚ) - X ^ ((i+1)*(i+2)/2)))⁻¹

theorem main : ∀ n : ℕ,
    (∀ k : ℕ, ({ps : List ℕ | valid 0 0 ps ∧ ps.length = k ∧ ps.sum = n}.ncard : ℚ) =
      coeff n (term k)) ∧
    ({ps : List ℕ | valid 0 0 ps ∧ ps.sum = n}.ncard : ℚ) =
      ∑ k ∈ Finset.range (n+1), coeff n (term k) := by sorry

end OMA.S_oeis_a179269_c2
