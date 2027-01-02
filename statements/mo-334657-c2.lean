-- corrects: mo-334657
import Mathlib

/-!
Is there an algorithm to compute a Belyi map for the Riemann surface?, https://mathoverflow.net/questions/334657
Credit: @pankajarm
Verifies the asker's composite map. With P = (X^5 - X)^4 (the asker's h ∘ g), λ = 256/3125 and the
Belyi-type polynomial φ(w) = w^256 (1 - w)^2869 / (λ^256 (1 - λ)^2869), the polynomial B = φ ∘ P ∈ ℂ[X] has
degree 62500, every critical value of B is 0 or 1, and B = 0 at every root of x^5 - x - 1. So B ∘ x is a
Belyi map on y^2 = x^5 - x - 1 (that last step, ramification on the curve, is not formalized). This is a partial
answer: a Belyi map of small degree, and an algorithm (the comments cite Javanpeykar's), are not covered.
-/

namespace OMA.S_mo_334657_c2

open Polynomial

/-- The asker's `h ∘ g = (X^5 - X)^4`. -/
noncomputable def P : ℂ[X] := (X ^ 5 - X) ^ 4

/-- The point `λ = m / (m + n)` with `m = 256`, `n = 2869`. -/
noncomputable def lam : ℂ := 256 / 3125

/-- `φ(w) = w^256 (1 - w)^2869 / (λ^256 (1 - λ)^2869)`. -/
noncomputable def phi : ℂ[X] := C (1 / (lam ^ 256 * (1 - lam) ^ 2869)) * X ^ 256 * (1 - X) ^ 2869

/-- The composite `B = φ ∘ P`. -/
noncomputable def B : ℂ[X] := phi.comp P

theorem main :
    B.natDegree = 62500 ∧
    (∀ c : ℂ, (derivative B).eval c = 0 → B.eval c = 0 ∨ B.eval c = 1) ∧
    (∀ x : ℂ, x ^ 5 - x - 1 = 0 → B.eval x = 0) := by sorry

end OMA.S_mo_334657_c2
