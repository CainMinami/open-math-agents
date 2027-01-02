-- corrects: mo-284413
import Mathlib

/-!
Riemann-Hilbert correspondence over nodal curve, https://mathoverflow.net/questions/284413
Credit: @pankajarm

This is a partial answer: it identifies the maps u_x, v_x at a node with multiplication by the coordinate and
differentiation in the local algebraic model; the global correspondence is not covered.
The branches at the node are the zero section and the cotangent fibre of a line, so microlocal sheaves there are
D-modules on the line. Let V be a module over the Weyl algebra: operators X, D with DX − XD = 1, and let W(λ)
be the generalized λ-eigenspace of XD. The residue data are E' = W(0), E'' = W(−1), u = D, v = X.
`main`: (1) D maps W(λ) to W(λ−1), X maps back, and for λ ≠ 0 both are bijections, so only the pair
W(0), W(−1) carries information. (2) ker D ≤ W(0) and ker X ≤ W(−1): u kills exactly the flat sections, v
exactly the sections killed by the coordinate (these are supported at the point). (3) The Fourier transform (X, D) ↦ (D, −X), which exchanges the branches,
exchanges W(0) and W(−1); so the residues on the two branches are vu and −uv. (4) Every pair u : E → F,
v : F → E with vu nilpotent comes from such a module.
This is the classical description of D-modules on a line by nearby and vanishing cycles, written out algebraically.
-/

namespace OMA.S_mo_284413_c2

/-- Generalized `μ`-eigenspace of the Euler (residue) operator `XD`. -/
noncomputable def W {V : Type} [AddCommGroup V] [Module ℂ V] (X D : Module.End ℂ V) (μ : ℂ) :
    Submodule ℂ V :=
  (X * D).maxGenEigenspace μ

theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (X D : Module.End ℂ V), D * X - X * D = 1 →
      (∀ μ, Set.MapsTo D (W X D μ) (W X D (μ - 1)) ∧ Set.MapsTo X (W X D (μ - 1)) (W X D μ)) ∧
      (∀ μ, μ ≠ 0 →
        Set.BijOn D (W X D μ) (W X D (μ - 1)) ∧ Set.BijOn X (W X D (μ - 1)) (W X D μ)) ∧
      (LinearMap.ker D ≤ W X D 0 ∧ LinearMap.ker X ≤ W X D (-1)) ∧
      (-X * D - D * -X = 1 ∧ W D (-X) 0 = W X D (-1) ∧ W D (-X) (-1) = W X D 0)) ∧
    (∀ (E F : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
      (u : E →ₗ[ℂ] F) (v : F →ₗ[ℂ] E), IsNilpotent (v ∘ₗ u : Module.End ℂ E) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (X D : Module.End ℂ V)
        (e : E ≃ₗ[ℂ] W X D 0) (f : F ≃ₗ[ℂ] W X D (-1)),
        D * X - X * D = 1 ∧ (∀ x, D (e x) = f (u x)) ∧ ∀ y, X (f y) = e (v y)) := by sorry

end OMA.S_mo_284413_c2
