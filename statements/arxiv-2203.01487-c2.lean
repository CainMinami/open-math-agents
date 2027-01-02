-- corrects: arxiv-2203.01487
import Mathlib

/-!
# Logarithmic Voronoi cells of the elliptope are not semi-algebraic

Source: https://arxiv.org/abs/2203.01487 (version 5), last section, Conjecture 27: "The logarithmic
Voronoi cells for general points on the elliptope are not semi-algebraic; in other words, their
boundary is defined by transcendental functions."

**What was wrong.** The statement was Proposition 4 (the cells are convex) and Corollary 10
(one-dimensional concentration models), two results that the source proves.

**What changed.** The conjecture is stated. The definitions of the log-likelihood and of the cell
are kept.

Notes.
* The elliptope is the set of positive definite 3 × 3 real matrices with ones on the diagonal (the
  case m = 3 of the unrestricted correlation model, as in the source).
* The cell of Σ is the set of positive definite S for which Σ maximises ℓ_n(·, S) over the model.
  The factor n/2 is positive, so the cell does not depend on n.
* "General points" means all points outside a proper algebraic subset. So there is a non-zero
  polynomial p in the three entries above the diagonal, and the claim is made for the points where p
  does not vanish. The open set of such points is not empty, since a non-zero polynomial does not
  vanish on an open set.
* A set is semi-algebraic if it is obtained from sets {p > 0} by finitely many complements and
  intersections. Sets {p = 0} are of this form.
* The source shows that the cells are semi-algebraic for 2 × 2 matrices.
-/

namespace OMA.S_arxiv_2203_01487_c2

/-- The Gaussian log-likelihood `ℓ_n(Σ, S) = -(n/2) log det Σ - (n/2) tr(S Σ⁻¹)`. -/
noncomputable def logLik {m : ℕ} (n : ℕ) (Sig S : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log Sig.det - ((n : ℝ) / 2) * (S * Sig⁻¹).trace

/-- The logarithmic Voronoi cell of `Sig` in the model `Θ`. -/
def logVor {m : ℕ} (n : ℕ) (Θ : Set (Matrix (Fin m) (Fin m) ℝ))
    (Sig : Matrix (Fin m) (Fin m) ℝ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  {S | S.PosDef ∧ ∀ T ∈ Θ, logLik n T S ≤ logLik n Sig S}

/-- The elliptope: positive definite 3 × 3 matrices with ones on the diagonal. -/
def elliptope : Set (Matrix (Fin 3) (Fin 3) ℝ) := {S | S.PosDef ∧ ∀ i, S i i = 1}

/-- Semi-algebraic subsets of a real coordinate space. -/
inductive IsSemialgebraic {σ : Type} : Set (σ → ℝ) → Prop
  | pos (p : MvPolynomial σ ℝ) : IsSemialgebraic {x | 0 < MvPolynomial.eval x p}
  | compl (s : Set (σ → ℝ)) : IsSemialgebraic s → IsSemialgebraic sᶜ
  | inter (s t : Set (σ → ℝ)) : IsSemialgebraic s → IsSemialgebraic t → IsSemialgebraic (s ∩ t)

/-- For general points of the elliptope, the logarithmic Voronoi cell is not semi-algebraic. -/
theorem main : ∀ n : ℕ, 0 < n →
    ∃ p : MvPolynomial (Fin 3) ℝ, p ≠ 0 ∧ ∀ Sig ∈ elliptope,
      MvPolynomial.eval ![Sig 0 1, Sig 0 2, Sig 1 2] p ≠ 0 →
      ¬ IsSemialgebraic {v : Fin 3 × Fin 3 → ℝ |
        (Matrix.of fun i j => v (i, j)) ∈ logVor n elliptope Sig} := by
  sorry

end OMA.S_arxiv_2203_01487_c2
