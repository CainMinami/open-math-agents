-- corrects: mo-515081
import Mathlib

/-!
Compressible Navier Stokes Equations: Counterexample extendable?, https://mathoverflow.net/questions/515081
Credit: @pankajarm
Background result on the low-Mach family the question asks for: it cannot have constant density. For the
isothermal compressible equations (pressure `ρ/ε²`, shear viscosity `ν`, zero bulk viscosity, force `f`), `main`
proves: if `ρ ≡ ρ₀ > 0` and `v` is `C²` on `ℝ × ℝ³`, the equations on `0 < t < T` force `div v = 0` and
`ρ₀ (∂ₜvᵢ + (v·∇)vᵢ) - ν Δvᵢ = fᵢ` there, i.e. incompressible Navier–Stokes with zero pressure gradient. So a
family tending to a blowup with nonconstant pressure needs nonconstant density. Existence of such a family is
not covered.
-/

namespace OMA.S_mo_515081_c2

abbrev Space := Fin 3 → ℝ
abbrev Spacetime := ℝ × Space

/-- A time derivative at fixed position. -/
noncomputable def dt (g : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  deriv (fun t ↦ g (t, z.2)) z.1

/-- A spatial coordinate derivative at fixed time. -/
noncomputable def dx (i : Fin 3) (g : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  fderiv ℝ (fun x ↦ g (z.1, x)) z.2 (Pi.single i 1)

/-- The scalar spatial Laplacian. -/
noncomputable def lap (g : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  ∑ j : Fin 3, dx j (dx j g) z

/-- The spatial divergence of a spacetime vector field. -/
noncomputable def divergence (v : Spacetime → Space) (z : Spacetime) : ℝ :=
  ∑ j : Fin 3, dx j (fun w ↦ v w j) z

/-- Continuity and conservative momentum equations for isothermal flow at `z`. -/
def CompressibleAt (ν ε : ℝ) (f v : Spacetime → Space) (ρ : Spacetime → ℝ) (z : Spacetime) : Prop :=
  dt ρ z + divergence (fun w ↦ ρ w • v w) z = 0 ∧
    ∀ i : Fin 3,
      dt (fun w ↦ ρ w * v w i) z +
        (∑ j : Fin 3, dx j (fun w ↦ ρ w * v w i * v w j) z) =
      -(dx i ρ z) / ε ^ 2 + ν * lap (fun w ↦ v w i) z +
        (ν / 3) * dx i (divergence v) z + f z i

theorem main : ∀ (ν ε ρ₀ T : ℝ) (f v : Spacetime → Space), 0 < ρ₀ → ContDiff ℝ 2 v →
    (∀ z : Spacetime, 0 < z.1 → z.1 < T → CompressibleAt ν ε f v (fun _ ↦ ρ₀) z) →
    ∀ z : Spacetime, 0 < z.1 → z.1 < T →
      divergence v z = 0 ∧
      ∀ i : Fin 3, ρ₀ * (dt (fun w ↦ v w i) z + ∑ j : Fin 3, v z j * dx j (fun w ↦ v w i) z) -
        ν * lap (fun w ↦ v w i) z = f z i := by
  sorry

end OMA.S_mo_515081_c2
