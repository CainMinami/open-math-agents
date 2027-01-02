-- corrects: mo-164163
import Mathlib

/-!
Efficiently factorize a KKT system with block diagonal upper corner, https://mathoverflow.net/questions/164163
Credit: @pankajarm
`main` proves two facts about `A = [[Q̃, Bᵀ], [B, 0]]`, where `Q̃` is `k` diagonal copies of a positive definite `Q` and
`Bᵀ` is injective. (1) The Schur complement `S = B Q̃⁻¹ Bᵀ` is positive definite and the system `A (x, y) = (b, c)` is
equivalent to an explicit procedure whose only solves are with the single block `Q`, copy by copy, and one with `S`.
(2) The asker's worry about `S` is justified: for all sizes there are a tridiagonal positive definite `Q` and a `B` with
one nonzero entry per column and `k` per row for which every entry of `S` is positive, so `S` has no sparsity at all.
This is a partial answer: it treats the Schur complement route from the question and comments. It does not decide whether
another elimination order gives a factorization that is sparse and reuses the repeated block, and makes no cost claim.
-/

namespace OMA.S_mo_164163_c2

open Matrix

/-- `k` diagonal copies of `Q`. -/
def repeated {n : ℕ} (k : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n × Fin k) (Fin n × Fin k) ℝ :=
  blockDiagonal fun _ => Q

/-- Solve with `Q` separately in each of the `k` copies. -/
noncomputable def solveCopies {n k : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n × Fin k → ℝ) :
    Fin n × Fin k → ℝ := fun p => (Q⁻¹ *ᵥ fun j => v (j, p.2)) p.1

/-- The Schur complement `B Q̃⁻¹ Bᵀ`. -/
noncomputable def schur {n k m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n × Fin k) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := B * (repeated k Q)⁻¹ * Bᵀ

theorem main :
    (∀ (n k m : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n × Fin k) ℝ), Q.PosDef →
      Function.Injective Bᵀ.mulVec → (schur Q B).PosDef ∧
      ∀ (b x : Fin n × Fin k → ℝ) (c y : Fin m → ℝ),
        fromBlocks (repeated k Q) Bᵀ B 0 *ᵥ Sum.elim x y = Sum.elim b c ↔
          y = (schur Q B)⁻¹ *ᵥ (B *ᵥ solveCopies Q b - c) ∧ x = solveCopies Q (b - Bᵀ *ᵥ y)) ∧
    (∀ n k : ℕ, 0 < n → 0 < k → ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n × Fin k) ℝ),
      Q.PosDef ∧ Function.Injective Bᵀ.mulVec ∧
      (∀ i j, Q i j ≠ 0 → (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1) ∧
      (∀ p, (Finset.univ.filter fun i => B i p ≠ 0).card = 1) ∧
      (∀ i, (Finset.univ.filter fun p => B i p ≠ 0).card = k) ∧
      ∀ i j, 0 < schur Q B i j) := by sorry

end OMA.S_mo_164163_c2
