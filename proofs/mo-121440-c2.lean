import OMAStatements.S_mo_121440_c2
import Mathlib

open Matrix
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_121440_c2.main := by
  intro n m A₁ N₁ A₂ N₂ q h1 h2 r1 r2
  have c : Commute (N₁ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ N₂) := by
    show _ * _ = _ * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp
  have p1 : ∀ k : ℕ, (N₁ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) ^ k = (N₁ ^ k) ⊗ₖ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, pow_succ, mul_one]
  have p2 : ∀ k : ℕ, ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ N₂) ^ k = 1 ⊗ₖ (N₂ ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, pow_succ, mul_one]
  have n1 : IsNilpotent (N₁ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, by rw [p1, hk]; simp⟩
  have n2 : IsNilpotent ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ N₂) := by
    obtain ⟨k, hk⟩ := h2
    exact ⟨k, by rw [p2, hk]; simp⟩
  have pb : ∀ k : ℕ, (fromBlocks N₁ 0 0 N₂) ^ k = fromBlocks (N₁ ^ k) 0 0 (N₂ ^ k) := by
    intro k
    induction k with
    | zero => simp [fromBlocks_one]
    | succ k ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [pow_succ]
  have nb : IsNilpotent (fromBlocks N₁ 0 0 N₂) := by
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    refine ⟨k₁ + k₂, ?_⟩
    rw [pb, pow_eq_zero_of_le (Nat.le_add_right k₁ k₂) hk₁,
      pow_eq_zero_of_le (Nat.le_add_left k₂ k₁) hk₂]
    simp
  refine ⟨⟨c.isNilpotent_add n1 n2, ?_, trace_kronecker A₁ A₂⟩, nb, ?_, ?_⟩
  · rw [mul_add, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, r1, r2, smul_add, mul_one, one_mul, mul_one,
      one_mul, smul_kronecker, kronecker_smul]
  · rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp [r1, r2]
  · simp [Matrix.trace, Fintype.sum_sum_type]
