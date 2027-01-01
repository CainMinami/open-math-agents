-- corrects: mo-236687
import Mathlib

/-!
MathOverflow 236687. A counterexample on the complex plane.
Identify Lie(S¹) and its dual with ℝ using t ↦ exp(it). We use
d⟨μ,a⟩ = ι(X_a)ω. The coadjoint action is trivial since S¹ is abelian.
-/
namespace OMA.S_mo_236687_c2
open scoped Manifold ContDiff
noncomputable section

def moment (z : ℂ) : ℝ := -Complex.normSq z / 2

def hamiltonian (form : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ContDiff ℝ ∞ form ∧ (∀ z, extDeriv form z = 0) ∧
  (∀ z u, (∀ v, form z ![u, v] = 0) → u = 0) ∧
  ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
    (fun p : Circle × ℂ => p.1 • p.2) ∧
  (∀ (g : Circle) (z u v : ℂ),
    form (g • z) ![fderiv ℝ (fun w : ℂ => g • w) z u,
      fderiv ℝ (fun w : ℂ => g • w) z v] = form z ![u,v]) ∧
  ContDiff ℝ ∞ moment ∧ (∀ (g : Circle) z, moment (g • z) = moment z) ∧
  ∀ (a : ℝ) (z : ℂ), ∃ X : ℂ,
    HasDerivAt (fun t : ℝ => Circle.exp (t * a) • z) X 0 ∧
    ∀ v : ℂ, HasDerivAt (fun t : ℝ => a * moment (z + t • v)) (form z ![X,v]) 0

abbrev Level := {z : ℂ // moment z = 0}

/-- Restrict the orbit relation to the invariant zero level. -/
def levelRel : Setoid Level :=
  Setoid.comap (fun z : Level => z.val) (MulAction.orbitRel Circle ℂ)

abbrev Reduced := Quotient levelRel

def sameType (H K : Subgroup Circle) : Prop :=
  ∃ g : Circle, ∀ h : Circle, h ∈ H ↔ g * h * g⁻¹ ∈ K

def stratum (H : Subgroup Circle) : Set ℂ :=
  {z | sameType (MulAction.stabilizer Circle z) H}

def piece (K : Subgroup Circle) : Set Reduced :=
  (Quotient.mk levelRel) '' {z : Level | z.val ∈ stratum K}

theorem main :
    CompactSpace Circle ∧ LieGroup (𝓡 1) ∞ Circle ∧ IsManifold 𝓘(ℝ, ℂ) ∞ ℂ ∧
    (∃ form, hamiltonian form) ∧
    ConnectedSpace Reduced ∧
    ∃ H K : Subgroup Circle, IsClosed (H : Set Circle) ∧ IsClosed (K : Set Circle) ∧
      IsOpen (stratum H) ∧ Dense (stratum H) ∧
      IsOpen (piece K) ∧ Dense (piece K) ∧ ¬ sameType H K := by
  sorry

end
end OMA.S_mo_236687_c2
