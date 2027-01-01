import OMAStatements.S_mo_343200_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343200_c2.main := by
  intro A _ _ d r c u integral h hr hc htop hrr
  set b : ℕ → ℚ := fun j => integral (u * c ^ j) / j.factorial with hb
  have hchi : ∀ n : ℕ, (∑ k ∈ Finset.range (d + 1), (-1 : ℚ) ^ k * h n k) =
      ∑ j ∈ Finset.range (d + 1), (n : ℚ) ^ j * b j := by
    intro n
    rw [hrr n, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, hb]
    ring
  have hbd : 0 < b d := by
    rw [hb]
    dsimp only
    rw [htop]
    have : (0 : ℚ) < r := by exact_mod_cast hr
    positivity
  cases d with
  | zero =>
    refine ⟨0, fun n _ => ?_⟩
    rw [hchi n]
    simpa using hbd
  | succ e =>
    set S : ℚ := ∑ j ∈ Finset.range (e + 1), |b j| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
    obtain ⟨N, hN⟩ := exists_nat_gt (S / b (e + 1))
    refine ⟨N + 1, fun n hn => ?_⟩
    rw [hchi n, Finset.sum_range_succ]
    have hn1 : (1 : ℚ) ≤ n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hn0 : (0 : ℚ) < n := by linarith
    have hlow : -((n : ℚ) ^ e * S) ≤ ∑ j ∈ Finset.range (e + 1), (n : ℚ) ^ j * b j := by
      rw [hS, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hp : (n : ℚ) ^ j ≤ (n : ℚ) ^ e := pow_le_pow_right₀ hn1 hje
      have hpj : (0 : ℚ) ≤ (n : ℚ) ^ j := by positivity
      have h1 : -((n : ℚ) ^ j * |b j|) ≤ (n : ℚ) ^ j * b j := by
        have := neg_abs_le (b j)
        nlinarith
      have h2 : (n : ℚ) ^ j * |b j| ≤ (n : ℚ) ^ e * |b j| :=
        mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      linarith
    have hgt : S < n * b (e + 1) := by
      have hNn : (N : ℚ) < n := by
        have : N < n := by omega
        exact_mod_cast this
      have := (div_lt_iff₀ hbd).mp (lt_trans hN hNn)
      linarith
    have hpe : (0 : ℚ) < (n : ℚ) ^ e := by positivity
    have key : 0 < (n : ℚ) ^ e * (n * b (e + 1) - S) := mul_pos hpe (by linarith)
    have hsplit : (n : ℚ) ^ (e + 1) * b (e + 1) = (n : ℚ) ^ e * (n * b (e + 1)) := by ring
    nlinarith
