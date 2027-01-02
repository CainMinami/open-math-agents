-- corrects: mo-336462
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Equivalence between Gibbs measures and conformal measures, https://mathoverflow.net/questions/336462
Credit: @pankajarm

The earlier statement describes the double-tail relation. The question asks about
conditional Gibbs laws and conformality. Fix an exterior configuration, with S
the finite set of allowed fillings of a block. Let μ be their masses and w positive
Boltzmann weights, so w(y)/w(x) is the multiplicative cocycle for replacing x by y.
We prove that normalized event probabilities agree with the Gibbs specification
exactly when every injective partial replacement satisfies the conformality identity.
This also forces full support. The infinite-volume disintegration and construction
of the cocycle from a summable-variation potential are omitted.
-/

namespace OMA.S_mo_336462_c2

variable {B : Type} [DecidableEq B]

def GibbsLaw (S : Finset B) (μ w : B → ℝ) : Prop :=
  ∀ T : Finset B, T ⊆ S →
    (∑ x ∈ T, μ x) / (∑ x ∈ S, μ x) = (∑ x ∈ T, w x) / (∑ x ∈ S, w x)

def ConformalLaw (S : Finset B) (μ w : B → ℝ) : Prop :=
  ∀ (T : Finset B) (τ : B → B), T ⊆ S → Set.InjOn τ (↑T : Set B) →
    (∀ x ∈ T, τ x ∈ S) →
    (∑ y ∈ T.image τ, μ y) = ∑ x ∈ T, (w (τ x) / w x) * μ x

theorem main :
    ∀ (B : Type) [DecidableEq B] (S : Finset B) (μ w : B → ℝ),
      (∀ x ∈ S, 0 < w x) → 0 < (∑ x ∈ S, w x) → 0 < (∑ x ∈ S, μ x) →
      (GibbsLaw S μ w ↔ ConformalLaw S μ w) ∧
      (ConformalLaw S μ w → ∀ x ∈ S, 0 < μ x) := by sorry

end OMA.S_mo_336462_c2
