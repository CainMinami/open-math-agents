-- corrects: mo-374137
import Mathlib

/-!
Linearly dependent vector fields not spanned by fewer continuous vector fields,
https://mathoverflow.net/questions/374137
Credit: @pankajarm
Partial answer (construction). With `p = (a, b, c, d)`, `w₁ = (a,b,0,0)`, `w₂ = (0,0,a,b)`,
`w₃ = (c,0,d,0)`, `w₄ = (0,c,0,d)`: there are three continuous fields `ℂ⁴ → ℂ⁴` whose span
contains every `wᵢ(p)` at each `p` off the plane `Π₂ = {c = d = 0}`, and three others that do this
off `Π₁ = {a = b = 0}`. This adapts the asker's real trivialization (using `c̄, d̄`). Whether one
continuous triple works on all of `ℂ⁴` is not covered.
-/

namespace OMA.S_mo_374137_c2

/-- The four fields of the post at `p = (p 0, p 1, p 2, p 3) = (a, b, c, d)`. -/
def w (p : Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![p 0, p 1, 0, 0], ![0, 0, p 0, p 1], ![p 2, 0, p 3, 0], ![0, p 2, 0, p 3]]

theorem main :
    (∃ v : Fin 3 → (Fin 4 → ℂ) → (Fin 4 → ℂ), (∀ j, Continuous (v j)) ∧
      ∀ p : Fin 4 → ℂ, (p 2 ≠ 0 ∨ p 3 ≠ 0) →
        ∀ i, w p i ∈ Submodule.span ℂ (Set.range fun j => v j p)) ∧
    (∃ v : Fin 3 → (Fin 4 → ℂ) → (Fin 4 → ℂ), (∀ j, Continuous (v j)) ∧
      ∀ p : Fin 4 → ℂ, (p 0 ≠ 0 ∨ p 1 ≠ 0) →
        ∀ i, w p i ∈ Submodule.span ℂ (Set.range fun j => v j p)) := by sorry

end OMA.S_mo_374137_c2
