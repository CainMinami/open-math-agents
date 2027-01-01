import OMAStatements.S_mo_404475_c2
import Mathlib

namespace MoM404475

open Complex Finset

noncomputable def E (M n : ℕ) : ℂ := exp (2 * Real.pi * I * ((n : ℂ) ^ 2 / (2 * M)))

lemma E_reflect (M n : ℕ) (hM : 0 < M) (he : Even M) (hn : n ≤ M) : E M (M - n) = E M n := by
  obtain ⟨m, rfl⟩ := he
  unfold E
  have hM' : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  have key : 2 * Real.pi * I * ((((m + m - n : ℕ) : ℂ)) ^ 2 / (2 * ((m + m : ℕ) : ℂ))) =
      2 * Real.pi * I * ((n : ℂ) ^ 2 / (2 * ((m + m : ℕ) : ℂ))) +
        ((m : ℤ) - n : ℤ) * (2 * Real.pi * I) := by
    rw [Nat.cast_sub hn]
    push_cast at hM' ⊢
    field_simp
    ring
  rw [key, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma E_zero (M : ℕ) : E M 0 = 1 := by simp [E]

lemma E_self (M : ℕ) (hM : 0 < M) (he : Even M) : E M M = 1 := by
  have := E_reflect M M hM he le_rfl
  simpa [E_zero] using this.symm

lemma S_eq (d M : ℕ) : OMA.S_mo_404475_c2.S d M = ∑ k ∈ range M, ((k + 1 : ℕ) : ℂ) ^ d * E M (k + 1) := by
  unfold OMA.S_mo_404475_c2.S E
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm 1 k]

end MoM404475

open MoM404475 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_404475_c2.main := by
  intro M hM he
  have refl : ∀ d : ℕ, OMA.S_mo_404475_c2.S d M = ∑ k ∈ range M, ((M : ℂ) - k) ^ d * E M k := by
    intro d
    rw [S_eq, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have h1 : M - 1 - j + 1 = M - j := by omega
    rw [h1, E_reflect M j hM he hj'.le, Nat.cast_sub hj'.le]
  refine ⟨fun d => refl d, ?_⟩
  -- S 0 = A, S 1 = M A - (S 1 - M)
  have hS0 : OMA.S_mo_404475_c2.S 0 M = ∑ k ∈ range M, E M k := by
    rw [S_eq]
    have := Finset.sum_range_succ (fun k => E M k) M
    rw [Finset.sum_range_succ'] at this
    simp only [pow_zero, one_mul]
    rw [E_self M hM he, E_zero] at this
    linear_combination this
  have hk : ∑ k ∈ range M, (k : ℂ) * E M k = OMA.S_mo_404475_c2.S 1 M - M := by
    rw [S_eq]
    have := Finset.sum_range_succ (fun k => (k : ℂ) * E M k) M
    rw [Finset.sum_range_succ'] at this
    simp only [pow_one, CharP.cast_eq_zero, zero_mul, add_zero] at this ⊢
    rw [E_self M hM he] at this
    push_cast at this ⊢
    linear_combination -this
  have h1 := refl 1
  simp only [pow_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  rw [hk, ← hS0] at h1
  linear_combination h1
