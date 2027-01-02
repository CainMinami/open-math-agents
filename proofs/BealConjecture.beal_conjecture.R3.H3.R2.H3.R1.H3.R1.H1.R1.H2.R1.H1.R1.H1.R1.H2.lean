import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

theorem oma_aux11_L (B X Y : ZMod 11) (hX : X ^ 10 = 1) (hY : Y ^ 5 = 1)
    (h : Y ^ 5 = B ^ 2 - 854296875 * B * X ^ 10 + 145964630126953125 * X ^ 20) : False := by
  have hX20 : X ^ 20 = 1 := by
    rw [show X ^ 20 = (X ^ 10) ^ 2 by ring, hX, one_pow]
  rw [hX, hX20, hY] at h
  revert h
  revert B
  decide

theorem oma_aux_cases_L (x y : ℤ) (h1 : 75 < 5 * x * y) (h2 : 5 * x * y ≤ 150)
    (hy30 : y % 30 = 1) :
    (y = 1 ∧ 16 ≤ x ∧ x ≤ 30) ∨ (y = -29 ∧ x = -1) := by
  have hm : 5 * x * y = 5 * (x * y) := by ring
  have hP : 16 ≤ x * y ∧ x * y ≤ 30 := by
    rw [hm] at h1 h2
    generalize x * y = p at h1 h2 ⊢
    omega
  obtain ⟨hP1, hP2⟩ := hP
  obtain ⟨k, hk⟩ : ∃ k : ℤ, y = 30 * k + 1 := ⟨y / 30, by omega⟩
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · right
    have hy' : y ≤ -29 := by omega
    have hxn : x ≤ -1 := by
      by_contra hc
      have hc' : 0 ≤ x := by omega
      nlinarith [mul_nonneg hc' (show (0:ℤ) ≤ -29 - y by omega)]
    have hx1 : x = -1 := by
      by_contra hc
      have hc' : x ≤ -2 := by omega
      nlinarith [mul_nonneg (show (0:ℤ) ≤ -2 - x by omega) (show (0:ℤ) ≤ -29 - y by omega)]
    subst hx1
    refine ⟨?_, rfl⟩
    have : (-1 : ℤ) * y = -y := by ring
    omega
  · left
    subst hk0
    have hy1 : y = 1 := by omega
    subst hy1
    have : x * 1 = x := mul_one x
    refine ⟨rfl, by omega, by omega⟩
  · exfalso
    have hy' : 31 ≤ y := by omega
    have hxp : 1 ≤ x := by
      by_contra hc
      have hc' : x ≤ 0 := by omega
      nlinarith [mul_nonneg (show (0:ℤ) ≤ -x by omega) (show (0:ℤ) ≤ y - 31 by omega)]
    nlinarith [mul_nonneg (show (0:ℤ) ≤ x - 1 by omega) (show (0:ℤ) ≤ y - 31 by omega)]

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b t h1 h2 u x y ha hb ht hab h3b hq6 hax hxy hux hxy' h3u h5u h5y h11y hx2 hy30 hy8 hm1 hm2 hm3 hu25 hb25 hb11 hb11a hb11b h2187 h625 hbx hyb heq
  have h11 : (y : ZMod 11) ^ 5 = (b : ZMod 11) ^ 2 - 854296875 * (b : ZMod 11) * (x : ZMod 11) ^ 10 + 145964630126953125 * (x : ZMod 11) ^ 20 := by
    have h0 := congrArg (Int.cast : ℤ → ZMod 11) hyb
    push_cast at h0
    linear_combination h0
  have hA1 : (75 : ℤ) < 5 * x * y := by rw [← hax]; exact_mod_cast h1
  have hA2 : 5 * x * y ≤ (150 : ℤ) := by rw [← hax]; exact_mod_cast h2
  rcases oma_aux_cases_L x y hA1 hA2 hy30 with ⟨rfl, hxl, hxu⟩ | ⟨rfl, rfl⟩
  · interval_cases x <;> first
      | omega
      | exact oma_aux11_L _ _ _ (by first | decide | decide +kernel | (push_cast; decide) | simp) (by first | decide | decide +kernel | (push_cast; decide) | simp) h11
  · exact oma_aux11_L _ _ _ (by first | decide | decide +kernel | (push_cast; decide) | simp) (by first | decide | decide +kernel | (push_cast; decide) | simp) h11
