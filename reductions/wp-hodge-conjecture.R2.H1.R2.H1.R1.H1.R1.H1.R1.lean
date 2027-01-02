import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H1.R2.H1.R1.H1.R1.H1.R1 of step
-- wp-hodge-conjecture.R2.H1.R2.H1.R1.H1.R1.H1

/-!
Decoupling Regular-Image Projective Elimination from Hyperplane Avoidance

Splits OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H1_R1.H1 into two independent
obligations for regular polynomial morphisms F : Z -> HSpace n:
1. H1: Projective elimination algebraicity ProjAlg n (F '' A).
2. H2: Existence of k + 1 hyperplanes avoiding the image F '' A.
Assembles SmallSupport n k (F '' A) unconditionally inline.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H1_R1_H1_R1

open Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical

/-- Regular-image projective elimination algebraicity. -/
def H1 : Prop :=
  ∀ (m n k : ℕ) (Z : Set (HSpace m)) (F : C(HSpace m, HSpace n)),
    SmoothProj m (k + 1) Z →
    (∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (T : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
        (∀ j, (T j).IsHomogeneous e) ∧ (fun j => MvPolynomial.eval z (T j)) ≠ 0 ∧
        ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun j => MvPolynomial.eval w (T j)) ≠ 0 →
          projPt (fun j => MvPolynomial.eval w (T j)) = F (projPt w)) →
    ∀ A : Set (HSpace m), A ⊆ Z → SmallSupport m k A → ProjAlg n (F '' A)

/-- Generic (k + 1)-hyperplane avoidance on regular polynomial images F '' A. -/
def H2 : Prop :=
  ∀ (m n k : ℕ) (Z : Set (HSpace m)) (F : C(HSpace m, HSpace n)),
    SmoothProj m (k + 1) Z →
    (∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (T : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
        (∀ j, (T j).IsHomogeneous e) ∧ (fun j => MvPolynomial.eval z (T j)) ≠ 0 ∧
        ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun j => MvPolynomial.eval w (T j)) ≠ 0 →
          projPt (fun j => MvPolynomial.eval w (T j)) = F (projPt w)) →
    ∀ A : Set (HSpace m), A ⊆ Z → SmallSupport m k A →
      ∃ L : Fin (k + 1) → Fin (n + 1) → ℂ,
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ F '' A →
          ∃ j : Fin (k + 1), (∑ i : Fin (n + 1), L j i * z i) ≠ 0

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro hAlg hAvoid m n k Z F hZ hReg A hAZ hASm
  exact ⟨hAlg m n k Z F hZ hReg A hAZ hASm,
    hAvoid m n k Z F hZ hReg A hAZ hASm⟩

end OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H1_R1_H1_R1
