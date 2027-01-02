-- corrects: mo-321137
import Mathlib

/-!
What is variation of the Chern-Simons functional, and why can it be calculated as follows?,
https://mathoverflow.net/questions/321137
Credit: @pankajarm
Abelian (G = U(1)) case on ℝ³, pointwise. A connection is a differentiable A : ℝ³ → ℝ³ (a real 1-form), its
curvature is curl A, and the Chern-Simons density is cs(A) = A · curl A. Along the path A + sα, proved:
d/ds cs(A + sα)(x) at s = 0 equals 2 α·curl A(x) + div(α × A)(x); so at a flat A (curl A(x) = 0) the variation
is the divergence div(α × A)(x). This is a partial answer: integrating over X, Stokes turns this into the flux
of α × A through ∂X (the boundary pairing ∫_{∂X} α ∧ A behind the connection θ); Stokes, the nonabelian case,
the line bundle and parallel transport are not covered.
-/

namespace OMA.S_mo_321137_c2

/-- Partial derivative `∂_i f (x)`. -/
noncomputable def pd (f : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The `j`-th component of a vector field. -/
def comp (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (j : Fin 3) : (Fin 3 → ℝ) → ℝ := fun y => A y j

/-- `curl A`. -/
noncomputable def curl (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![pd (comp A 2) 1 x - pd (comp A 1) 2 x, pd (comp A 0) 2 x - pd (comp A 2) 0 x,
    pd (comp A 1) 0 x - pd (comp A 0) 1 x]

/-- `div W`. -/
noncomputable def div (W : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  pd (comp W 0) 0 x + pd (comp W 1) 1 x + pd (comp W 2) 2 x

/-- The cross product `u × v` of two vector fields. -/
def cross (u v : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u y 1 * v y 2 - u y 2 * v y 1, u y 2 * v y 0 - u y 0 * v y 2, u y 0 * v y 1 - u y 1 * v y 0]

/-- The abelian Chern-Simons density `A · curl A`. -/
noncomputable def cs (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j, A x j * curl A x j

theorem main : ∀ (A α : (Fin 3 → ℝ) → Fin 3 → ℝ), Differentiable ℝ A → Differentiable ℝ α →
    ∀ x : Fin 3 → ℝ,
      HasDerivAt (fun s : ℝ => cs (fun y => A y + s • α y) x)
        (2 * (∑ j, α x j * curl A x j) + div (cross α A) x) 0 ∧
      (curl A x = 0 →
        HasDerivAt (fun s : ℝ => cs (fun y => A y + s • α y) x) (div (cross α A) x) 0) := by sorry

end OMA.S_mo_321137_c2
