import OMAStatements.S_mo_336712_c2
import Mathlib

open OMA.S_mo_336712_c2 Matrix

namespace W6Roots

variable {R : Type} [CommRing R] {k : Type} [Fintype k] [DecidableEq k]

lemma sq_blocks (p q : Matrix k k R) :
    (fromBlocks p q 0 p) ^ 2 = fromBlocks (p * p) (p * q + q * p) 0 (p * p) := by
  rw [sq, fromBlocks_multiply]; simp

lemma fwd (A : Matrix (k ⊕ k) (k ⊕ k) R) (h : A ^ 2 = B R k) :
    ∃ p q : Matrix k k R, A = fromBlocks p q 0 p ∧ p * p = 0 ∧ p * q + q * p = 1 := by
  have hc : A * B R k = B R k * A := by rw [← h, ← pow_succ, ← pow_succ']
  set a := A.toBlocks₁₁
  set b := A.toBlocks₁₂
  set c := A.toBlocks₂₁
  set d := A.toBlocks₂₂
  have hA : A = fromBlocks a b c d := (fromBlocks_toBlocks A).symm
  rw [hA, B, fromBlocks_multiply, fromBlocks_multiply] at hc
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul] at hc
  obtain ⟨hc1, hc2, hc3, -⟩ := fromBlocks_inj.1 hc
  have hc0 : c = 0 := hc1.symm
  have had : d = a := hc2.symm
  rw [hA, hc0, had, sq_blocks, B] at h
  obtain ⟨h1, h2, -, -⟩ := fromBlocks_inj.1 h
  exact ⟨a, b, by rw [hA, hc0, had], h1, h2⟩

end W6Roots

theorem OMA.solution : type_of% @OMA.S_mo_336712_c2.main := by
  refine ⟨fun R _ k _ _ A => ⟨⟨W6Roots.fwd A, ?_⟩, fun h => ?_⟩, fun R _ => ?_⟩
  · rintro ⟨p, q, rfl, h1, h2⟩
    rw [W6Roots.sq_blocks, h1, h2, B]
  · rw [show A ^ 4 = (A ^ 2) ^ 2 by rw [← pow_mul], h, B, sq, fromBlocks_multiply]
    simp
  · rw [rootEx, W6Roots.sq_blocks, B]
    congr 1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
