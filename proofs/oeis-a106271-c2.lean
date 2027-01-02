import OMAStatements.S_oeis_a106271_c2
import Mathlib

open OMA.S_oeis_a106271_c2 PowerSeries

namespace OMA_Proof_oeis_a106271_c2

private lemma a_eq (n : ℕ) : a n = 2 - ∑ j ∈ Finset.range (n + 1), (catalan j : ℤ) := by
  unfold a T
  have h1 : ∀ k ∈ Finset.range (n + 1),
      (if k ≤ n then (if n = k then (2 : ℤ) else 0) - (catalan (n - k) : ℤ) else 0) =
      (if k = n then (2 : ℤ) else 0) - (catalan (n - k) : ℤ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_pos (by omega)]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn, Ne.symm hkn]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have h2 : ∑ k ∈ Finset.range (n + 1), (if k = n then (2 : ℤ) else 0) = 2 := by
    rw [Finset.sum_ite_eq']
    simp
  have h3 : ∑ k ∈ Finset.range (n + 1), (catalan (n - k) : ℤ) =
      ∑ j ∈ Finset.range (n + 1), (catalan j : ℤ) := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  rw [h2, h3]

private lemma a_sub_pred (n : ℕ) : a (n + 1) - a n = -(catalan (n + 1) : ℤ) := by
  rw [a_eq (n + 1), a_eq n, Finset.sum_range_succ]
  ring

private lemma succ_mul_catalan (n : ℕ) : (n + 1) * catalan n = Nat.centralBinom n := by
  rw [catalan_eq_centralBinom_div]
  exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)

private lemma catalan_rec (m : ℕ) :
    ((m : ℤ) + 2) * (catalan (m + 1) : ℤ) = (4 * (m : ℤ) + 2) * (catalan m : ℤ) := by
  have hnat : (m + 2) * catalan (m + 1) = (4 * m + 2) * catalan m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
    calc (m + 1) * ((m + 2) * catalan (m + 1))
        = (m + 1) * Nat.centralBinom (m + 1) := by rw [succ_mul_catalan (m + 1)]
      _ = 2 * (2 * m + 1) * Nat.centralBinom m := by
          have := Nat.succ_mul_centralBinom_succ m
          linarith
      _ = 2 * (2 * m + 1) * ((m + 1) * catalan m) := by rw [succ_mul_catalan m]
      _ = (m + 1) * ((4 * m + 2) * catalan m) := by ring
  exact_mod_cast hnat

lemma part1 (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℤ) + 1) * a n + (1 - 5 * (n : ℤ)) * a (n - 1) +
      2 * (2 * (n : ℤ) - 1) * a (n - 2) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : a (m + 2) - a (m + 1) = -(catalan (m + 2) : ℤ) := a_sub_pred (m + 1)
  have h2 : a (m + 1) - a m = -(catalan (m + 1) : ℤ) := a_sub_pred m
  have hrec := catalan_rec (m + 1)
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1, hsub2]
  push_cast at hrec ⊢
  linear_combination ((m : ℤ) + 3) * h1 - (4 * (m : ℤ) + 6) * h2 - hrec

lemma part2 :
    PowerSeries.mk (fun n => (a n : ℚ)) * (1 - X) =
      2 - PowerSeries.mk (fun n => (catalan n : ℚ)) := by
  ext n
  rw [mul_sub, mul_one, map_sub, map_sub]
  have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  rcases n with _ | n
  · rw [h2]; simp [a_eq 0, catalan_zero]; norm_num
  · rw [coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_mk, h2, coeff_C, if_neg (Nat.succ_ne_zero n),
      zero_sub]
    have hsub := a_sub_pred n
    have hsubq : (a (n + 1) : ℚ) - (a n : ℚ) = -(catalan (n + 1) : ℚ) := by
      exact_mod_cast hsub
    exact hsubq

end OMA_Proof_oeis_a106271_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a106271_c2.main :=
  ⟨OMA_Proof_oeis_a106271_c2.part1, OMA_Proof_oeis_a106271_c2.part2⟩
