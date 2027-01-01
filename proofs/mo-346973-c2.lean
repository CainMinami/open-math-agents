import OMAStatements.S_mo_346973_c2

open OMA.S_mo_346973_c2

private theorem bound (x y z n : ℕ) (hy : y ≠ z)
    (hne : (x : ℤ)^n + (y : ℤ)^n ≠ (z : ℤ)^n) :
    residueBound x n |(z : ℤ) - y| ≤ |(x : ℤ)^n + (y : ℤ)^n - (z : ℤ)^n| := by
  let m := |(z : ℤ) - y|
  have hm : 0 < m := abs_pos.mpr (sub_ne_zero.mpr (by omega))
  have hdiv : m ∣ (z : ℤ)^n - (y : ℤ)^n := by
    unfold m
    rw [abs_dvd]
    exact sub_dvd_pow_sub_pow _ _ _
  obtain ⟨k, hk⟩ := hdiv
  let r := (x : ℤ)^n % m
  have hr : 0 ≤ r := Int.emod_nonneg _ hm.ne'
  have hr' : r < m := Int.emod_lt_of_pos _ hm
  let q := (x : ℤ)^n / m - k
  have he : (x : ℤ)^n + (y : ℤ)^n - (z : ℤ)^n = r + m*q := by
    dsimp [q, r]
    rw [mul_sub]
    linarith only [hk, Int.emod_add_mul_ediv ((x : ℤ)^n) m]
  change (if r = 0 then m else min r (m - r)) ≤ _
  rw [he, abs_eq_max_neg]
  by_cases h : q < 0
  · have hq := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) hm.le
    rw [mul_neg_one] at hq
    split <;> omega
  · by_cases h0 : q = 0
    · rw [h0, mul_zero] at he ⊢
      split <;> omega
    · have hq := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) hm.le
      rw [mul_one] at hq
      split <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_346973_c2.main := by
  intro a b c n _ _ hac hbc h
  have H : (a : ℤ)^n + (b : ℤ)^n ≠ (c : ℤ)^n := by exact_mod_cast h
  refine max_le (bound a b c n hbc H) ?_
  rw [add_comm] at H ⊢
  exact bound b a c n hac H
