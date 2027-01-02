import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Empty case of the band (450, 600]: no quadruple meets all conditions.
`u + v = s ^ 5` with `450 < u ≤ 600` and `v < u` forces `s = 4` and
`u + v = 1024`, hence `513 ≤ u ≤ 600`. The norm equation then gives
`4 * t ^ 5 ≤ (1024 * 316352) ^ 2 + 7 * 46137168 ^ 2 < 4 * 1975 ^ 5`,
so `t < 1975`, while `s ^ 30 ≤ 64 * t ^ 5` gives `1783 ≤ t`. With
`t % 56 = 15` only `1807`, `1863`, `1919` remain; each has a prime
divisor (`13`, `3`, `19`) whose predecessor is not divisible by 14.
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2
  intro u v s t hu450 hu600 hv0 hvlt hcop h7uv h7s h7t hsuv hs3 ht337 ht14 ht2 huc hvc hst hpr ht6 hs30 heq h2s h3s
  exfalso
  -- s = 4
  have hs_lt5 : s < 5 := by
    by_contra h
    have h5 : 5 ≤ s := by omega
    have hle : 5 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left h5 5
    have h55 : (5 : ℕ) ^ 5 = 3125 := by norm_num
    rw [h55] at hle
    have huv1199 : u + v ≤ 1199 := by omega
    omega
  have hs_ge4 : 4 ≤ s := by
    by_contra h
    have hs3eq : s = 3 := by omega
    subst hs3eq
    norm_num at hsuv
    omega
  have hs4 : s = 4 := by omega
  -- u + v and u bounds
  have huv : u + v = 1024 := by
    rw [hsuv, hs4]
    norm_num
  have hu513 : 513 ≤ u := by omega
  -- lower bound on t
  have ht_ge : 1783 ≤ t := by
    by_contra h
    have htle : t ≤ 1782 := by omega
    have hpow : t ^ 5 ≤ 1782 ^ 5 := Nat.pow_le_pow_left htle 5
    have hs30' : 4 ^ 30 ≤ 64 * t ^ 5 := by rwa [hs4] at hs30
    have h1 : (4 : ℕ) ^ 30 = 64 * 2 ^ 54 := by norm_num
    rw [h1] at hs30'
    have hd : 2 ^ 54 ≤ t ^ 5 := Nat.le_of_mul_le_mul_left hs30' (by norm_num)
    have h2 : (1782 : ℕ) ^ 5 < 2 ^ 54 := by norm_num
    omega
  -- cast facts
  have huI : (513 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu513
  have huI2 : (u : ℤ) ≤ 600 := by exact_mod_cast hu600
  have hvI0 : (0 : ℤ) < (v : ℤ) := by exact_mod_cast hv0
  have hvIlt : (v : ℤ) < (u : ℤ) := by exact_mod_cast hvlt
  have hsumI : (u : ℤ) + (v : ℤ) = 1024 := by exact_mod_cast huv
  -- bounds on uv
  have huv_ub : (u : ℤ) * (v : ℤ) ≤ 262143 := by
    have h : 0 ≤ ((u : ℤ) - 513) * ((u : ℤ) - 511) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [h, hsumI]
  have huv_lb : (254400 : ℤ) ≤ (u : ℤ) * (v : ℤ) := by
    have h : ((u : ℤ) - 600) * ((u : ℤ) - 424) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith only [h, hsumI]
  -- bounds on A and B
  have hA_lo : (262151 : ℤ) ≤ 2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2 := by
    nlinarith only [hsumI, huv_ub]
  have hA_ub : 2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2 ≤ 316352 := by
    nlinarith only [hsumI, huv_lb]
  have hA0 : (0 : ℤ) ≤ 1024 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2) := by
    have hA0' : (0 : ℤ) ≤ 2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2 := by linarith
    exact mul_nonneg (by norm_num) hA0'
  have hAub1024 : 1024 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2) ≤ 1024 * 316352 :=
    mul_le_mul_of_nonneg_left hA_ub (by norm_num)
  have hd0 : (0 : ℤ) ≤ (u : ℤ) - (v : ℤ) := by linarith
  have hd176 : (u : ℤ) - (v : ℤ) ≤ 176 := by linarith
  have huv0 : (0 : ℤ) ≤ (u : ℤ) * (v : ℤ) := by linarith
  have hB_ub : (u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ 46137168 := by
    have h := mul_le_mul huv_ub hd176 hd0 (by norm_num : (0 : ℤ) ≤ 262143)
    norm_num at h
    exact h
  have hB_lo : (0 : ℤ) ≤ (u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ)) :=
    mul_nonneg huv0 hd0
  -- squared bounds
  have hA2 : (1024 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2
      ≤ (1024 * 316352) ^ 2 := by
    have hm := mul_le_mul hAub1024 hAub1024 hA0 (by norm_num : (0 : ℤ) ≤ 1024 * 316352)
    simpa only [pow_two] using hm
  have hB2 : ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 ≤ (46137168 : ℤ) ^ 2 := by
    have hm := mul_le_mul hB_ub hB_ub hB_lo (by norm_num : (0 : ℤ) ≤ 46137168)
    simpa only [pow_two] using hm
  -- the norm equation with s = 4
  have heq' : 4 * (t : ℤ) ^ 5 =
      (1024 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
        7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 := by
    have h := heq
    rw [hs4] at h
    norm_num at h
    exact h
  have hR0 : 4 * (t : ℤ) ^ 5 ≤ 119840473287446272 := by
    rw [heq']
    have hc1 : (1024 * 316352 : ℤ) ^ 2 = 104940005390024704 := by norm_num
    have hc2 : (46137168 : ℤ) ^ 2 = 2128638271060224 := by norm_num
    linarith [hA2, hB2, hc1, hc2]
  have ht5_lt : (t : ℤ) ^ 5 < (1975 : ℤ) ^ 5 := by
    have h1975 : (1975 : ℤ) ^ 5 = 30049378896484375 := by norm_num
    linarith
  have ht_lt : t < 1975 := by
    by_contra h
    have hge : 1975 ≤ t := by omega
    have hnat : 1975 ^ 5 ≤ t ^ 5 := Nat.pow_le_pow_left hge 5
    have hcast : ((1975 : ℕ) : ℤ) ^ 5 ≤ ((t : ℕ) : ℤ) ^ 5 := by exact_mod_cast hnat
    have hleft : ((1975 : ℕ) : ℤ) ^ 5 = 30049378896484375 := by norm_num
    linarith
  have h56 : t % 56 = 15 := h2s (by rw [hs4]; norm_num)
  have ht_cases : t = 1807 ∨ t = 1863 ∨ t = 1919 := by omega
  rcases ht_cases with rfl | rfl | rfl
  · exact absurd (hpr 13 (by norm_num) (by norm_num : 13 ∣ 1807)) (by norm_num)
  · exact absurd (hpr 3 (by norm_num) (by norm_num : 3 ∣ 1863)) (by norm_num)
  · exact absurd (hpr 19 (by norm_num) (by norm_num : 19 ∣ 1919)) (by norm_num)
