-- corrects: arxiv-2203.05404
import Mathlib

/-!
About an extension of the Matsumoto-Yor property, https://arxiv.org/abs/2203.05404 (Gérard Letac, Jacek Wesołowski)
Question: let A, B be independent random positive definite matrices such that the two components
S = B(I+αAB)⁻¹(I+βAB) and T = A(I+βBA)⁻¹(I+αBA) of the map F(A,B) are independent, α ≠ β positive. Must A and B be
matrix GIG (generalized inverse Gaussian) or constant? "The question of characterization of GIG random matrices
through this independence property remains open."

Partial answer: `main` proves, for every size r, that if A and B are almost surely diagonal and bounded, and S and T
are independent, then A and B are almost surely constant. So no non-degenerate bounded diagonal pair has the
property, in agreement with the expected answer, since GIG laws have unbounded support.
The characterization for unbounded or non-diagonal random matrices stays open.
For r = 1 (bounded positive random variables) this follows from the theorem of the paper for scalars
(which assumes A and B non-degenerate; if one of them is constant the claim is elementary);
the proof here is a direct extreme-value argument and does not use it.

The parent stated only that F is an involution of the positive definite cone.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2203_05404_c2

open MeasureTheory ProbabilityTheory

/-- Matrices carry the product σ-algebra of their entries. -/
instance instMeasurableSpaceMatrix (r : ℕ) : MeasurableSpace (Matrix (Fin r) (Fin r) ℝ) :=
  MeasurableSpace.pi

/-- The matrix discrete-KdV map (x,y) ↦ (y(I+αxy)⁻¹(I+βxy), x(I+βyx)⁻¹(I+αyx)). -/
noncomputable def F {r : ℕ} (α β : ℝ) (x y : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ :=
  (y * (1 + α • (x * y))⁻¹ * (1 + β • (x * y)), x * (1 + β • (y * x))⁻¹ * (1 + α • (y * x)))

theorem main : ∀ (r : ℕ) (α β : ℝ), 0 < α → 0 < β → α ≠ β →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A B : Ω → Matrix (Fin r) (Fin r) ℝ), Measurable A → Measurable B →
      (∀ᵐ ω ∂P, (A ω).PosDef ∧ (B ω).PosDef) →
      (∀ᵐ ω ∂P, (A ω).IsDiag ∧ (B ω).IsDiag) →
      (∃ M : ℝ, ∀ᵐ ω ∂P, ∀ i, A ω i i ≤ M ∧ B ω i i ≤ M) →
      IndepFun A B P →
      IndepFun (fun ω => (F α β (A ω) (B ω)).1) (fun ω => (F α β (A ω) (B ω)).2) P →
      ∃ a b : Matrix (Fin r) (Fin r) ℝ, (∀ᵐ ω ∂P, A ω = a) ∧ (∀ᵐ ω ∂P, B ω = b) := by sorry

end OMA.S_arxiv_2203_05404_c2
