import OMAStatements.S_oeis_a392059_c2

open OMA.S_oeis_a392059_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392059_c2.main) := by
  intro h
  have h2 := (h 2 (by omega)).1
  have ha2 : a 2 = 2 := by
    simp [a]
    decide
  rw [ha2] at h2
  have hx := h2.2 0
  rcases hx with ⟨c, hc⟩
  have hval : falling ((0 : ℤ) + ((2 : ℕ) : GaussianInt) * imaginaryUnit) 2 -
      falling ((0 : ℤ) : GaussianInt) 2 = ⟨-4, -2⟩ := by
    simp [falling, Finset.prod_range_succ, imaginaryUnit]
    ext <;> norm_num
  rw [hval] at hc
  have hre := congr_arg Zsqrtd.re hc
  have him := congr_arg Zsqrtd.im hc
  simp [imaginaryUnit, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
  omega
