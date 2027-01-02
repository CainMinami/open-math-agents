-- corrects: mo-251895
import Mathlib

/-!
MathOverflow 251895.  The normal pairing calls for vector fields. A tangential
derivative lives on the boundary. Its zero extension has zero bulk L² norm,
so the literal bulk condition in the question gives no boundary control.

We use the graph definition of H¹ with trace and, separately, of H¹ on the
boundary. The two smooth approximations share the same limiting trace.
In particular the boundary derivative is not a trace of a weak bulk derivative.
The question of suitability is made precise as integrability of the whole
form. The negative results on solvability already hold on every bounded
Lipschitz domain with positive volume and surface area.
-/

namespace OMA.S_mo_251895_c2

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

def axis (i : Fin d) : Space d := EuclideanSpace.single i 1

/-- The open set lies locally above a Lipschitz graph in orthogonal coordinates.
Surface measure and outward unit normal are specified together by Gauss–Green. -/
structure Domain (d : ℕ) where
  Ω : Set (Space d)
  opened : IsOpen Ω
  connected : IsConnected Ω
  charts : ∀ x ∈ frontier Ω, ∃ (e : Space d) (r : ℝ) (g : Space d → ℝ),
    ‖e‖ = 1 ∧ 0 < r ∧ g 0 = 0 ∧ (∃ K, LipschitzWith K g) ∧
    ∀ z : Space d, ‖z‖ < r →
      (x + z ∈ Ω ↔ g (z - ⟪z, e⟫ • e) < ⟪z, e⟫)
  σ : Measure (Space d)
  supported : ∀ᵐ x ∂σ, x ∈ frontier Ω
  n : Space d → Space d
  measurable_n : ∀ i, AEStronglyMeasurable (fun x => n x i) σ
  unit_n : ∀ᵐ x ∂σ, ∑ i, n x i * n x i = 1
  green : ∀ (f : Space d → ℝ), ContDiff ℝ 1 f → HasCompactSupport f → ∀ i,
    (∫ x in Ω, fderiv ℝ f x (axis i)) = ∫ x, f x * n x i ∂σ

def bulk (D : Domain d) : Measure (Space d) := volume.restrict D.Ω

/-- Representatives of a vector field, its Jacobian, trace and surface Jacobian.
The first index selects the component of the field. -/
structure Field (d : ℕ) where
  val : Fin d → Space d → ℝ
  grad : Fin d → Fin d → Space d → ℝ
  tr : Fin d → Space d → ℝ
  tang : Fin d → Fin d → Space d → ℝ

def tangentAxis (D : Domain d) (j : Fin d) (x : Space d) : Space d :=
  axis j - D.n x j • D.n x

/-- V = { u ∈ H¹(Ω; ℝᵈ) | Tr u ∈ H¹(∂Ω; ℝᵈ) }. The projected axes give
the ambient coordinates of the tangential gradient. -/
structure InV (D : Domain d) (u : Field d) : Prop where
  val : ∀ i, MemLp (u.val i) 2 (bulk D)
  grad : ∀ i j, MemLp (u.grad i j) 2 (bulk D)
  tr : ∀ i, MemLp (u.tr i) 2 D.σ
  tang : ∀ i j, MemLp (u.tang i j) 2 D.σ
  approx : ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∃ f g : Space d → ℝ,
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
    eLpNorm (f - u.val i) 2 (bulk D) < ε ∧
    eLpNorm (f - u.tr i) 2 D.σ < ε ∧
    eLpNorm (g - u.tr i) 2 D.σ < ε ∧
    (∀ j, eLpNorm (fun x => fderiv ℝ f x (axis j) - u.grad i j x) 2 (bulk D) < ε) ∧
    (∀ j, eLpNorm (fun x => fderiv ℝ g x (tangentAxis D j x) - u.tang i j x) 2 D.σ < ε)

def energy (A B : Fin d → Fin d → Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i, ∑ j, A i j x * B i j x

def load (D : Domain d) (φ : Space d → ℝ) (v : Field d) (x : Space d) : ℝ :=
  ∑ i, φ x * D.n x i * v.tr i x

def Solves (D : Domain d) (φ : Space d → ℝ) (u : Field d) : Prop :=
  InV D u ∧ ∀ v, InV D v →
    (∫ x, energy u.grad v.grad x ∂bulk D) +
    (∫ x, energy u.tang v.tang x + load D φ v x ∂D.σ) = 0

theorem main : ∀ (d : ℕ) (_ : 2 ≤ d) (D : Domain d),
    (∀ F : Space d → ℝ, MemLp ((frontier D.Ω).indicator F) 2 (bulk D)) ∧
    (∀ φ, MemLp φ 2 D.σ → ∀ u v, InV D u → InV D v →
      Integrable (energy u.grad v.grad) (bulk D) ∧
      Integrable (energy u.tang v.tang) D.σ ∧ Integrable (load D φ v) D.σ) ∧
    (IsFiniteMeasure (bulk D) → NeZero (bulk D) → IsFiniteMeasure D.σ → NeZero D.σ →
      (∀ φ, MemLp φ 2 D.σ → ∀ u, Solves D φ u →
        (∀ i, (∫ x, φ x * D.n x i ∂D.σ) = 0) ∧
        ∃ w, Solves D φ w ∧ ¬ (∀ᵐ x ∂bulk D, ∀ i, w.val i x = u.val i x)) ∧
      (∃ φ, MemLp φ 2 D.σ ∧ ¬ ∃ u, Solves D φ u) ∧
      (∃ u, Solves D (fun _ => 0) u)) := by sorry

end
end OMA.S_mo_251895_c2
