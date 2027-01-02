import OMAReductions.R_Singmaster_singmaster_R1_H3_R3_H2_R1
-- Credit: @Qwert-ly

private theorem fourthRootBound (x : ℝ) (hx : 0 ≤ x)
    (h : x < 300 * x ^ ((3 : ℝ) / 4)) : x ≤ (300 : ℝ) ^ 4 := by
  let y := x ^ ((1 : ℝ) / 4)
  have hy : 0 ≤ y := Real.rpow_nonneg hx _
  have hpow (m : ℕ) : y ^ m = x ^ ((1 : ℝ) / 4 * m) := by
    rw [Real.rpow_mul hx, Real.rpow_natCast]
  have hy4 : y ^ 4 = x := by
    rw [hpow, show (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hy3 : y ^ 3 = x ^ ((3 : ℝ) / 4) := by
    rw [hpow, show (1 : ℝ) / 4 * ((3 : ℕ) : ℝ) = 3 / 4 by norm_num]
  have hylt : y < 300 := by
    apply lt_of_not_ge
    intro hge
    apply h.not_ge
    calc
      300 * x ^ ((3 : ℝ) / 4) = 300 * y ^ 3 := by rw [hy3]
      _ ≤ y * y ^ 3 := mul_le_mul_of_nonneg_right hge (pow_nonneg hy 3)
      _ = y ^ 4 := (pow_succ' y 3).symm
      _ = x := hy4
  calc
    x = y ^ 4 := hy4.symm
    _ ≤ (300 : ℝ) ^ 4 := pow_le_pow_left₀ hy hylt.le 4

private theorem firstCoordBound {d n k : ℕ} (hd : d ≤ 300)
    (hk : 1 ≤ k) (hkn : k < n)
    (hedge : (k : ℝ) < Real.exp (Real.log (n : ℝ) ^ ((3 : ℝ) / 4)))
    (hpow : n ≤ k ^ d) : n ≤ Nat.ceil (Real.exp ((300 : ℝ) ^ 4)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn.le
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn'
  have hlogk := Real.log_lt_log (lt_of_lt_of_le zero_lt_one hk') hedge
  rw [Real.log_exp] at hlogk
  have hlog : Real.log (n : ℝ) < 300 * Real.log (n : ℝ) ^ ((3 : ℝ) / 4) := by
    calc
      Real.log (n : ℝ) ≤ Real.log ((k : ℝ) ^ d) :=
        Real.log_le_log hnpos (by exact_mod_cast hpow)
      _ = (d : ℝ) * Real.log (k : ℝ) := Real.log_pow _ _
      _ ≤ 300 * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Real.log_nonneg hk')
      _ < _ := mul_lt_mul_of_pos_left hlogk (by norm_num)
  have hbound := fourthRootBound _ (Real.log_nonneg hn') hlog
  have hnB : (n : ℝ) ≤ (Nat.ceil (Real.exp ((300 : ℝ) ^ 4)) : ℝ) := by
    calc
      (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hnpos).symm
      _ ≤ Real.exp ((300 : ℝ) ^ 4) := Real.exp_le_exp.mpr hbound
      _ ≤ _ := Nat.le_ceil _
  exact_mod_cast hnB

theorem OMA.solution : OMA.R_Singmaster_singmaster_R1_H3_R3_H2_R1.H1 := by
  intro d hd
  let B := Nat.ceil (Real.exp ((300 : ℝ) ^ 4))
  let box := Finset.range (B + 1) ×ˢ Finset.range (B + 1)
  refine ⟨(B + 1) ^ 2, ?_⟩
  intro t
  have hcard : (↑box : Set (ℕ × ℕ)).ncard = (B + 1) ^ 2 := by
    unfold box
    rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range, pow_two]
  refine (Set.ncard_le_ncard ?_ box.finite_toSet).trans hcard.le
  rintro ⟨n, k⟩ ⟨hsol, -, hedge, hpow⟩
  change 1 ≤ k ∧ k < n ∧ Nat.choose n k = t at hsol
  have hn : n ≤ B := firstCoordBound hd hsol.1 hsol.2.1 hedge hpow
  have hk : k ≤ B := hsol.2.1.le.trans hn
  change (n, k) ∈ Finset.range (B + 1) ×ˢ Finset.range (B + 1)
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le hn, Nat.lt_succ_of_le hk⟩
