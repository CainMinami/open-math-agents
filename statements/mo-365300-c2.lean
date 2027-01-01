-- corrects: mo-365300
import Mathlib

/-!
For https://mathoverflow.net/questions/365300 we propose preservation of
Poisson commutation and bracket orientation with a common positive response
factor for each observable. On P = T* M use the inverse bivector B of the
canonical symplectic form and identify each top form with its unique smooth
coefficient relative to μ = ω^n/n!. Symplectic self-maps preserve μ, so their
pullback in this representation is precomposition. In equal finite dimensions
preserving the inverse bivector is equivalent to preserving ω.

The result works for any phase manifold with a nondegenerate alternating
bivector, without needing the Jacobi identity. The order and zero conditions
preserve positive densities and nowhere vanishing forms. The bracket law
also controls pairs of noncommuting observables. No symplectic structure
on the infinite dimensional function space is assumed.
-/
namespace OMA.S_mo_365300_c2
open scoped Manifold ContDiff
noncomputable section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : Type) [TopologicalSpace P] [ChartedSpace E P]

abbrev Forms := ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, ℝ) P ℝ ∞
abbrev SelfMap := ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, E) P P ∞
abbrev Cov (x : P) := TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ

structure Tensor where
  pair : ∀ x : P, Cov E P x →ₗ[ℝ] Cov E P x →ₗ[ℝ] ℝ
  alt : ∀ x a, pair x a a = 0
  regular : ∀ x a, (∀ b, pair x a b = 0) → a = 0

variable (B : Tensor E P)

def Symplectic (g : SelfMap E P) : Prop :=
  ∀ (x : P) (a b : Cov E P (g x)),
    B.pair x (a.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x)) (b.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x)) =
      B.pair (g x) a b

def pb (g : SelfMap E P) (f : Forms E P) : Forms E P := f.comp g

def bracket (f h : Forms E P) (x : P) : ℝ :=
  B.pair x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h x)

def Compatible (T : Forms E P → Forms E P) : Prop :=
  ∃ (g : SelfMap E P) (w : ℝ → ℝ), (∀ t, 0 < w t) ∧
    T (ContMDiffMap.const 1) = ContMDiffMap.const 1 ∧
    (∀ f x, T f x = 0 ↔ f (g x) = 0) ∧
    (∀ f h x, T f x < T h x ↔ f (g x) < h (g x)) ∧
    ∀ f h x, bracket E P B (T f) (T h) x =
      w (f (g x)) * w (h (g x)) * bracket E P B f h (g x)

theorem main : ∀ [Nonempty P],
    (∀ g, Symplectic E P B g → Compatible E P B (pb E P g)) ∧
    (∀ c : Forms E P, ¬ Compatible E P B (fun _ => c)) ∧
    ∃ T, Compatible E P B T ∧ Function.Injective T ∧
      (∀ f x, T f x = (f x + (f x)^3) / 2) ∧
      ∀ g, T ≠ pb E P g := by sorry
end
end OMA.S_mo_365300_c2
