-- corrects: mo-316812
import Mathlib

namespace OMA.S_mo_316812_c2

/-!
For the question at https://mathoverflow.net/questions/316812 we count a solution
as trivial exactly when X or Y vanishes. The nonzero values of the binary
parameterization 2 t (t² - b) s² give all exceptional twists. The base
hypothesis ensures that this list contains no squares.
-/

def OnlyTrivial {K : Type} [Field K] (a : K) : Prop :=
  ∀ x y z : K, x ^ 4 + a * y ^ 4 = z ^ 2 → x = 0 ∨ y = 0

def Exceptional {K : Type} [Field K] (b d : K) : Prop :=
  ∃ t s : K, d = 2 * t * (t ^ 2 - b) * s ^ 2

theorem main : ∀ (K : Type) [Field K] [NumberField K],
    Odd (Module.finrank ℚ K) → ∀ b : K, b ≠ 0 → OnlyTrivial b →
    (∀ d : K, d ≠ 0 → Exceptional b d → ¬ IsSquare d) ∧
    (∀ d : K, ¬ IsSquare d → (OnlyTrivial (d ^ 2 * b) ↔ ¬ Exceptional b d)) := by sorry

end OMA.S_mo_316812_c2
