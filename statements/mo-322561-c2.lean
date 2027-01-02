-- corrects: mo-322561
import Mathlib

/-!
Explicit Enriques involutions on the Fermat quartic surface, https://mathoverflow.net/questions/322561
Credit: @pankajarm
Background result: the cyclic coordinate shift `σ(x:y:z:w) = (y:z:w:x)` of `ℙ³(ℂ)` has order 4
(`σ⁴ = 1`, `σ²` is not a scalar), preserves the Fermat quartic `X = {∑ vᵢ⁴ = 0}`, and has no fixed
point on `X`. So fixed-point-free automorphisms of `X` do come from `ℙ³`, but not of order 2
(Polizzi's comment). Points are nonzero `v : Fin 4 → ℂ`, fixed means `σ v = μ v`.
An explicit Enriques involution of `X` (the question) is not covered.
-/

namespace OMA.S_mo_322561_c2

/-- The cyclic shift matrix: `(cyc.mulVec v) i = v (i + 1)`. -/
def cyc : Matrix (Fin 4) (Fin 4) ℂ := fun i j => if j = i + 1 then 1 else 0

theorem main :
    cyc ^ 4 = 1 ∧ (∀ c : ℂ, cyc ^ 2 ≠ c • 1) ∧
    (∀ v : Fin 4 → ℂ, ∑ i, v i ^ 4 = 0 → ∑ i, (cyc.mulVec v) i ^ 4 = 0) ∧
    ∀ v : Fin 4 → ℂ, v ≠ 0 → ∑ i, v i ^ 4 = 0 → ∀ μ : ℂ, cyc.mulVec v ≠ μ • v := by sorry

end OMA.S_mo_322561_c2
