-- corrects: mo-500097
import Mathlib

/-!
Completeness property for eigenfunctions of time-periodic parabolic PDE, https://mathoverflow.net/questions/500097
Credit: @pankajarm
The source asks whether the generalized eigenfunctions of the monodromy `M` (the solution map over one period) of a
time-periodic parabolic equation `∂ₜ f = L(t) f` are dense in `L²`. `main` works in an abstract Hilbert space and proves:
(1) if `L(t)` switches between two generators at a time `τ` of the period, and both generate strongly continuous
semigroups of compact self-adjoint operators for one common inner product, then the answer is yes for
`M = S₂(1-τ) S₁(τ)`, although `M` itself need not be self-adjoint;
(2) compactness, injectivity and dense range of `M` are not enough: there is such an `M` whose only generalized
eigenvector is `0`. So a general positive answer has to use more about the equation.
This is a partial answer: a general drift `b(x,t)` is not covered, and (2) is not the monodromy of a given equation.
-/

namespace OMA.S_mo_500097_c2

/-- A strongly continuous semigroup of self-adjoint operators that are compact for `t > 0`, such as the Dirichlet
semigroup of a symmetric elliptic operator. -/
structure IsSymmetricCompactSemigroup {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℝ → H →L[ℂ] H) : Prop where
  zero : S 0 = 1
  add : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t
  selfAdjoint : ∀ t, 0 ≤ t → IsSelfAdjoint (S t)
  compact : ∀ t, 0 < t → IsCompactOperator (S t)
  continuous : ∀ v, ContinuousOn (fun t => S t v) (Set.Ici 0)

/-- The span of all generalized eigenvectors of `M`. -/
def generalizedEigenspan {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (M : H →L[ℂ] H) :
    Submodule ℂ H :=
  Submodule.span ℂ {v | ∃ (μ : ℂ) (k : ℕ), ((M - μ • (1 : H →L[ℂ] H)) ^ k) v = 0}

theorem main :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S₁ S₂ : ℝ → H →L[ℂ] H),
      IsSymmetricCompactSemigroup S₁ → IsSymmetricCompactSemigroup S₂ → ∀ τ : ℝ, 0 < τ → τ < 1 →
        Dense (generalizedEigenspan (S₂ (1 - τ) * S₁ τ) : Set H)) ∧
    (∃ M : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      IsCompactOperator M ∧ Function.Injective M ∧ DenseRange M ∧ generalizedEigenspan M = ⊥) := by sorry

end OMA.S_mo_500097_c2
