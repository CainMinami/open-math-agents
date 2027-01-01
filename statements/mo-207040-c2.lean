-- corrects: mo-207040
import Mathlib

/-!
In the analytic chart of the smooth ambient variety, P is the origin and
the hypersurface germ X has local equation f. The singular subscheme has
Jacobian ideal (f, ∂₁f, ..., ∂ₙf). Its general element is a f + df(V)
for an analytic scalar germ a and an analytic vector field germ V.
We linearize every element of this ideal, retaining the scheme structure.
The rank of the quadratic point is the ambient codimension of this tangent
space, even with arbitrary analytic terms of order at least three.
https://mathoverflow.net/questions/207040
-/
namespace OMA.S_mo_207040_c2

open Filter Topology

abbrev Coord (n : ℕ) := Fin n → ℂ

def inJacobianIdeal {n : ℕ} (f g : Coord n → ℂ) : Prop :=
  ∃ (a : Coord n → ℂ) (V : Coord n → Coord n),
    AnalyticAt ℂ a 0 ∧ AnalyticAt ℂ V 0 ∧
    g =ᶠ[𝓝 0] fun x => a x * f x + fderiv ℂ f x (V x)

noncomputable def equationTangent {n : ℕ} (f : Coord n → ℂ) : Submodule ℂ (Coord n) :=
  ⨅ g : Coord n → ℂ, ⨅ _ : inJacobianIdeal f g, LinearMap.ker (fderiv ℂ g 0).toLinearMap

def vanishesOnGerm {n : ℕ} (X : Set (Coord n)) (g : Coord n → ℂ) : Prop :=
  AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 0, x ∈ X → g x = 0

/-- Use all local equations of X, without choosing a generator. -/
noncomputable def singularTangent {n : ℕ} (X : Set (Coord n)) : Submodule ℂ (Coord n) :=
  ⨅ g : Coord n → ℂ, ⨅ _ : vanishesOnGerm X g, equationTangent g

theorem main : ∀ (n r : ℕ) (X : Set (Coord n)) (f h : Coord n → ℂ)
    (B : Coord n →L[ℂ] Coord n →L[ℂ] ℂ),
    (∀ᶠ x in 𝓝 0, x ∈ X ↔ f x = 0) →
    (∀ g, vanishesOnGerm X g → ∃ b, AnalyticAt ℂ b 0 ∧ g =ᶠ[𝓝 0] b * f) →
    AnalyticAt ℂ f 0 → AnalyticAt ℂ h 0 →
    h 0 = 0 → fderiv ℂ h 0 = 0 → fderiv ℂ (fderiv ℂ h) 0 = 0 →
    (f =ᶠ[𝓝 0] fun x => B x x + h x) →
    (∀ x y, B x y = B y x) →
    Module.finrank ℂ (LinearMap.range B.toLinearMap) = r →
    0 ∈ X ∧ fderiv ℂ f 0 = 0 ∧
    singularTangent X = LinearMap.ker B.toLinearMap ∧
    r + Module.finrank ℂ (singularTangent X) = n := by sorry

end OMA.S_mo_207040_c2
