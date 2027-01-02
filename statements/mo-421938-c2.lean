-- corrects: mo-421938
import Mathlib

/-!
Representation of heat kernel in general domains, https://mathoverflow.net/questions/421938
Credit: @pankajarm

An explicit formula (method of images) for the cones `{x | ⟪α i, x⟫ > 0 for all i}` in `ℝⁿ` that are chambers
of a finite group `W` of isometries containing the reflections in the walls; orthants and planar sectors of
angle `π / m` are of this kind. The kernel is `K(x,y,t) = ∑_{w ∈ W} ε(w) (4πt)^(-n/2) exp(-|x - w y|² / (4t))`
with a sign character `ε`. Proved: `K` solves the heat equation `∂_t K = Δ_x K` for `t > 0`; it vanishes on the
boundary if `ε = -1` on the wall reflections (Dirichlet), and its derivative normal to each wall vanishes there
if `ε = 1` on them (Neumann); and `∫_Ω K(x,y,t) f(y) dy → f(x)` as `t → 0+` for `x ∈ Ω` and integrable `f`
continuous at `x`. This is a partial answer: other cones are not covered, and the uniqueness theorem which
identifies `K` with the kernel of the semigroup is not proved.
-/

namespace OMA.S_mo_421938_c2

open MeasureTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The open cone cut out by the vectors `α i`. -/
def cone {n : ℕ} {ι : Type} (α : ι → E n) : Set (E n) := {x | ∀ i, 0 < ⟪α i, x⟫}

/-- The reflection in the hyperplane orthogonal to `v`. -/
noncomputable def refl {n : ℕ} (v : E n) : E n ≃ₗᵢ[ℝ] E n := (ℝ ∙ v)ᗮ.reflection

/-- The cone of `α` is a chamber of `W`: the wall reflections are in `W`, and the cone is disjoint from its
images under the other elements of `W`. -/
def IsChamber {n : ℕ} {ι : Type} (α : ι → E n) (W : Subgroup (E n ≃ₗᵢ[ℝ] E n)) : Prop :=
  (∀ i, refl (α i) ∈ W) ∧ ∀ w ∈ W, w ≠ 1 → ∀ x ∈ cone α, w x ∉ cone α

/-- The sum over images of the Gaussian kernel, with signs `ε`. -/
noncomputable def K {n : ℕ} (W : Subgroup (E n ≃ₗᵢ[ℝ] E n)) [Fintype W] (ε : W →* ℤˣ)
    (x y : E n) (t : ℝ) : ℝ :=
  ∑ w : W, (((ε w : ℤˣ) : ℤ) : ℝ) *
    ((4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - (w : E n ≃ₗᵢ[ℝ] E n) y‖ ^ 2 / (4 * t)))

theorem main :
    ∀ (n : ℕ) (ι : Type) [Finite ι] (α : ι → E n) (W : Subgroup (E n ≃ₗᵢ[ℝ] E n)) [Fintype W]
      (ε : W →* ℤˣ) (hW : IsChamber α W),
      (∀ (x y : E n) (t : ℝ), 0 < t →
        HasDerivAt (fun s => K W ε x y s) (Laplacian.laplacian (fun z => K W ε z y t) x) t) ∧
      ((∀ i, ε ⟨refl (α i), hW.1 i⟩ = -1) →
        ∀ x ∈ frontier (cone α), ∀ (y : E n) (t : ℝ), K W ε x y t = 0) ∧
      ((∀ i, ε ⟨refl (α i), hW.1 i⟩ = 1) →
        ∀ (i : ι) (x : E n), ⟪α i, x⟫ = 0 → ∀ (y : E n) (t : ℝ), 0 < t →
          HasDerivAt (fun s : ℝ => K W ε (x + s • α i) y t) 0 0) ∧
      (∀ f : E n → ℝ, IntegrableOn f (cone α) → ∀ x ∈ cone α, ContinuousAt f x →
        Tendsto (fun t => ∫ y in cone α, K W ε x y t * f y) (𝓝[>] 0) (𝓝 (f x))) := by sorry

end OMA.S_mo_421938_c2
