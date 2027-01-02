-- corrects: mo-295120
import Mathlib

/-!
Proving that system is Hamiltonian, https://mathoverflow.net/questions/295120
Credit: @pankajarm
Pointwise algebra behind the asker's last step, at one point of the fluid. `D` is the velocity
gradient (D i j = ∂ⱼ vᵢ), `dp` the pressure gradient, `ρ ≠ 0` the density, gravity along e₂.
Proved: (1) the vector identity (v·∇)v = ∇(|v|²/2) − v × curl v; (2) hence the target equation
∂ₜv = −∇p/ρ − ∇(|v|²/2 + gz) + v × curl v is exactly Euler's ∂ₜv + (v·∇)v = −∇p/ρ − g e₂;
(3) if the target equation holds, the asker's derived equation (with (v × curl v)/ρ) holds too
iff ρ = 1 or v × curl v = 0, so the factor 1/ρ is an error unless ρ = 1 or v × curl v = 0.
This is a partial answer: the Poisson-bracket computation itself, with functional
derivatives and the Hodge projection, is not covered.
-/

namespace OMA.S_mo_295120_c2

open Matrix

/-- `curl v` from the velocity gradient `D i j = ∂ⱼ vᵢ`. -/
def curl (D : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![D 2 1 - D 1 2, D 0 2 - D 2 0, D 1 0 - D 0 1]

/-- The vertical unit vector. -/
def ez : Fin 3 → ℝ := ![0, 0, 1]

theorem main : ∀ (v vt dp : Fin 3 → ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (ρ g : ℝ), ρ ≠ 0 →
    (D *ᵥ v = Dᵀ *ᵥ v - v ⨯₃ curl D) ∧
    ((vt = fun i => -dp i / ρ - ((Dᵀ *ᵥ v) i + g * ez i) + (v ⨯₃ curl D) i) ↔
      (fun i => vt i + (D *ᵥ v) i) = fun i => -dp i / ρ - g * ez i) ∧
    ((vt = fun i => -dp i / ρ - ((Dᵀ *ᵥ v) i + g * ez i) + (v ⨯₃ curl D) i) →
      ((vt = fun i => -dp i / ρ - ((Dᵀ *ᵥ v) i + g * ez i) + (v ⨯₃ curl D) i / ρ) ↔
        (ρ = 1 ∨ v ⨯₃ curl D = 0))) := by
  sorry

end OMA.S_mo_295120_c2
