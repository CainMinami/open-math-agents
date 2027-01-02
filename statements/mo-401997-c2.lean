-- corrects: mo-401997
import Mathlib

/-!
# Elementary affine Bézout bound

We take the alternative question in https://mathoverflow.net/questions/401997
asking for a down-to-earth proof. Every finite collection of distinct common
real points has size at most the product of the total degrees. This formulation
also rules out infinitely many points. Relative primality excludes common
polynomial components. No historical attribution is intended.
-/

namespace OMA.S_mo_401997_c2

open MvPolynomial

theorem main : ∀ f g : MvPolynomial (Fin 2) ℝ, f ≠ 0 → g ≠ 0 → IsRelPrime f g →
    ∀ s : Finset (Fin 2 → ℝ), (∀ p ∈ s, eval p f = 0 ∧ eval p g = 0) →
      s.card ≤ f.totalDegree * g.totalDegree := by sorry

end OMA.S_mo_401997_c2
