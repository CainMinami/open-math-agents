import OMAStatements.S_arxiv_2101_01879_c2
import Mathlib

namespace W2101_01879

theorem b1 (x : ℚ) : (Polynomial.bernoulli 1).eval x = x - 1 / 2 := by
  simp [Polynomial.bernoulli_one]

theorem b2 (x : ℚ) : (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  simp [Polynomial.bernoulli_def, Finset.sum_range_succ, _root_.bernoulli, bernoulli'_one,
    bernoulli'_two, bernoulli'_zero]
  ring

theorem s1 (M : ℕ) : ∑ j ∈ Finset.range M, (j : ℚ) = M * (M - 1) / 2 := by
  induction M with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem s2 (M : ℕ) : ∑ j ∈ Finset.range M, (j : ℚ) ^ 2 = M * (M - 1) * (2 * M - 1) / 6 := by
  induction M with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

end W2101_01879

open OMA.S_arxiv_2101_01879_c2 W2101_01879 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01879_c2.main := by
  intro N M hN hM a
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  constructor
  · have h : ∀ j ∈ Finset.range M, E 1 (N * M) (a + j * N) =
        a / (N * M) - 1 / 2 + (1 / M) * (j : ℚ) := by
      intro j _
      simp only [E, b1]; push_cast; field_simp; ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, s1]
    simp only [E, b1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  · have h : ∀ j ∈ Finset.range M, E 2 (N * M) (a + j * N) =
        (a ^ 2 / (N * M) - a + N * M / 6) / 2 + (a / M - N / 2) * (j : ℚ)
          + (N / (2 * M)) * (j : ℚ) ^ 2 := by
      intro j _
      simp only [E, b2]; push_cast; field_simp; ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, s1, s2]
    simp only [E, b2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp; ring
