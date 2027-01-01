-- corrects: mo-314857
import Mathlib

/-!
Stationary Navier-Stokes solutions, https://mathoverflow.net/questions/314857
Credit: @pankajarm
For every symmetric traceless real 3×3 matrix `A`, the linear strain flow `u(x) = A x` with pressure
`p = -|u|²/2` is a smooth solution on all of ℝ³ of the question's system `Δu = Σᵢ ∂ᵢ(uᵢ u) + ∇p`,
`∇·u = 0` (unit viscosity, partials as line derivatives); `A = diag(1, 1, -2)` is an admissible
nonzero choice (in cylindrical coordinates the flow `u_r = r, u_z = -2z`). This is a partial answer: these solutions are homogeneous of degree `+1`;
the (-1)-homogeneous case (excluded by Šverák's theorem, cited in Jean Duchon's answer), the Fourier
scaling `|û(cξ)| = c⁻²|û(ξ)|`, and other scalings are not covered.
-/

namespace OMA.S_mo_314857_c2

open Matrix

abbrev V := Fin 3 → ℝ

/-- Partial derivative `∂ᵢ f (x)`. -/
noncomputable def pd (i : Fin 3) (f : V → ℝ) (x : V) : ℝ := lineDeriv ℝ f x (Pi.single i 1)

/-- The stationary Navier-Stokes system of the question, `Δu = Σᵢ ∂ᵢ(uᵢ u) + ∇p`, `∇·u = 0`. -/
def IsStationaryNS (u : V → V) (p : V → ℝ) : Prop :=
  (∀ x, ∑ i, pd i (fun y => u y i) x = 0) ∧
  ∀ x j, ∑ i, pd i (pd i (fun y => u y j)) x = ∑ i, pd i (fun y => u y i * u y j) x + pd j p x

theorem main :
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A → A.trace = 0 →
      ContDiff ℝ ⊤ (fun x : V => A *ᵥ x) ∧ ContDiff ℝ ⊤ (fun x : V => -((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) / 2) ∧
      IsStationaryNS (fun x => A *ᵥ x) (fun x => -((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) / 2)) ∧
    (let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -2]
     A₀ᵀ = A₀ ∧ A₀.trace = 0 ∧ (fun x : V => A₀ *ᵥ x) ≠ 0) := by
  sorry

end OMA.S_mo_314857_c2
