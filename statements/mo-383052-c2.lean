-- corrects: mo-383052
import Mathlib

/-!
https://mathoverflow.net/questions/383052 asks for geometric interpretations of GCH.
We give a Sierpiński-style partition characterization in weakly complete real spaces.
In E × E with E = ℝ^I, the red part has small sections on every translate of
the anti-diagonal and the blue part on every translate of the diagonal.
The parameters below run bijectively along these flats (the sum or difference
of the two coordinates is fixed). The assertion ranges over all infinite ranks.
-/

namespace OMA.S_mo_383052_c2
open Cardinal

theorem main :
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ) ↔
    ∀ I : Type, ℵ₀ ≤ #I →
      ∃ red : Set ((I → ℝ) × (I → ℝ)),
        (∀ x : I → ℝ, #{y : I → ℝ | (x + y, x - y) ∈ red} ≤ #I) ∧
        (∀ y : I → ℝ, #{x : I → ℝ | (x + y, x - y) ∉ red} ≤ #I) := by
  sorry

end OMA.S_mo_383052_c2
