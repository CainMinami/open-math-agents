-- corrects: mo-227873
import Mathlib

/-!
MathOverflow 227873, Robust generalization of matrix rank.

Use Frobenius ε-rank. The noise bound is deterministic, so it also applies
to every realization of random noise satisfying that bound. For a nonzero
rank signal, half the distance to the nearest strictly lower rank matrix
is the sharp threshold for uniform recovery with matching tolerance.
-/

namespace OMA.S_mo_227873_c2

open scoped Matrix.Norms.Frobenius

noncomputable def toleranceRank {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (ε : ℝ) (hε : 0 ≤ ε) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, ∃ B : Matrix (Fin m) (Fin n) 𝕜, dist A B ≤ ε ∧ B.rank = k from
    ⟨A.rank, A, by simpa using hε, rfl⟩)

/-- Exact recovery under small noise, its sharp threshold, and full-rank
perturbations arbitrarily close to every square signal. -/
theorem main : ∀ (𝕜 : Type) [RCLike 𝕜],
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) 𝕜),
      toleranceRank A 0 le_rfl = A.rank ∧
      (∀ (ε : ℝ) (hε : 0 ≤ ε) (B : Matrix (Fin m) (Fin n) 𝕜),
        dist A B ≤ ε → toleranceRank B ε hε ≤ A.rank) ∧
      (0 < A.rank → ∃ C : Matrix (Fin m) (Fin n) 𝕜,
        C.rank < A.rank ∧ 0 < dist A C ∧
        (∀ D : Matrix (Fin m) (Fin n) 𝕜, D.rank < A.rank → dist A C ≤ dist A D) ∧
        ∀ (ε : ℝ) (hε : 0 ≤ ε),
          (∀ B : Matrix (Fin m) (Fin n) 𝕜, dist A B ≤ ε →
            toleranceRank B ε hε = A.rank) ↔ 2 * ε < dist A C)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜) (η : ℝ), 0 < η →
      ∃ B : Matrix (Fin n) (Fin n) 𝕜, dist A B < η ∧ B.rank = n ∧
        toleranceRank B (dist A B) dist_nonneg = A.rank) := by sorry

end OMA.S_mo_227873_c2
