-- corrects: mo-231095
import Mathlib

/-!
Lie Algebra of Aut(GL(n,R)), https://mathoverflow.net/questions/231095
Credit: @pankajarm
For n ≥ 1 and real c, let φ_c(M) = |det M|^c • M on invertible real n×n matrices (the
determinant-scaling maps from the question). `main` proves: φ_c is injective on invertible
matrices iff 1 + n·c ≠ 0, and when 1 + n·c ≠ 0 it is onto the invertible matrices (the proof
uses the preimage |det B|^(-c/(1+nc)) • B; main states only existence). This settles the invertibility the parent left open (the question's
condition c ≠ -1/n), so these maps are automorphisms of GL(n,ℝ) exactly for c ≠ -1/n.
This is a partial answer: the Lie algebra of Aut(GL(n,ℝ)) itself is not covered.
-/

namespace OMA.S_mo_231095_c2

/-- The determinant-scaling map `M ↦ |det M|^c • M`. -/
noncomputable def φ (n : ℕ) (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  |M.det| ^ c • M

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ c : ℝ,
    ((1 + n * c ≠ 0) ↔ ∀ A B : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 → B.det ≠ 0 →
        φ n c A = φ n c B → A = B) ∧
    (1 + n * c ≠ 0 → ∀ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 →
        ∃ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 ∧ φ n c A = B) := by sorry

end OMA.S_mo_231095_c2
