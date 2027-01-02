-- corrects: arxiv-1910.01095
import Mathlib

/-!
# Deciding lambda-reducibility when every block has one variable

Source: https://arxiv.org/abs/1910.01095
Credit: @pankajarm; the notion of lambda-reducibility and the question are due to M. Levent Doğan,
Alperen A. Ergür, Jake D. Mundo and Elias Tsigaridas (Definition 5).

A polynomial `p` in the variables of blocks of sizes `λ₁, …, λₘ` is `λ`-reducible when the zero
set of `p` contains a product `V₁ × ⋯ × Vₘ` of positive dimensional algebraic sets
`Vᵢ ⊆ ℂ^{λᵢ}`. Over `ℂ` an algebraic set is positive dimensional exactly when it is infinite, and
a product of infinite algebraic sets contains a product of positive dimensional irreducible
components, so positive dimensional is modelled as infinite. This is a partial answer: for the
partition `λ = (1, …, 1)` it proves that `p` is `λ`-reducible if and only if `p = 0`, so the
decision problem is trivial there. Partitions with a part at least 2 are not covered.
-/

namespace OMA.S_arxiv_1910_01095_c2

/-- The variables of the whole polynomial: block `i` has `widths i` variables. -/
abbrev Variables {m : ℕ} (widths : Fin m → ℕ) := Σ i : Fin m, Fin (widths i)

/-- `V` is the common zero set of a family of polynomials. -/
def IsAlgebraicSet {k : ℕ} (V : Set (Fin k → ℂ)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin k) ℂ), V = {z | ∀ f ∈ T, MvPolynomial.eval z f = 0}

/-- The zero set of `p` contains a product of infinite algebraic sets, one per block. -/
def IsLambdaReducible {m : ℕ} (widths : Fin m → ℕ) (p : MvPolynomial (Variables widths) ℂ) :
    Prop :=
  ∃ V : (i : Fin m) → Set (Fin (widths i) → ℂ),
    (∀ i, IsAlgebraicSet (V i) ∧ (V i).Infinite) ∧
    ∀ t : (i : Fin m) → Fin (widths i) → ℂ, (∀ i, t i ∈ V i) →
      MvPolynomial.eval (fun j => t j.1 j.2) p = 0

theorem main : ∀ (m : ℕ) (widths : Fin m → ℕ), (∀ i, widths i = 1) →
    ∀ p : MvPolynomial (Variables widths) ℂ, IsLambdaReducible widths p ↔ p = 0 := by
  sorry

end OMA.S_arxiv_1910_01095_c2
