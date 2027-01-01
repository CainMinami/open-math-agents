import OMAStatements.S_mo_319719_c2

theorem OMA.solution : type_of% @OMA.S_mo_319719_c2.main := by
  intro c hc a s err
  let b := max a ⌈c⌉₊
  have hab : a ≤ b := le_max_left _ _
  have hb : b ∈ s := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
  refine ⟨Finset.exists_min_image s err ⟨b, hb⟩, ?_⟩
  intro k hk hmin
  have hmono : Monotone (fun i : ℕ => (harmonic i : ℝ)) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [harmonic_succ, Rat.cast_add]
    exact le_add_of_nonneg_right (by positivity)
  have hcb : c ≤ (b : ℝ) :=
    (Nat.le_ceil c).trans (Nat.cast_le.mpr (le_max_right a ⌈c⌉₊))
  have hbpos : 0 < b := by exact_mod_cast hc.trans_le hcb
  have hone : (1 : ℝ) ≤ (harmonic b : ℝ) := by
    simpa [harmonic] using hmono (show 1 ≤ b from hbpos)
  have hnonneg : 0 ≤ (harmonic b : ℝ) - c / ((b : ℝ) + 1) := by
    apply sub_nonneg.mpr
    refine le_trans ?_ hone
    rw [div_le_iff₀ (by positivity : 0 < (b : ℝ) + 1)]
    linarith
  have hglobal : ∀ n : ℕ, a ≤ n → err k ≤ err n := by
    intro n han
    by_cases hn : n ≤ b
    · exact hmin n (Finset.mem_Icc.mpr ⟨han, hn⟩)
    have hbn := le_of_not_ge hn
    refine (hmin b hb).trans ?_
    dsimp only [err]
    rw [abs_of_nonneg hnonneg]
    refine le_trans (sub_le_sub (hmono hbn) ?_) (le_abs_self _)
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hbn) _)
  refine ⟨hglobal, ?_, fun he => ⟨k, (Finset.mem_Icc.mp hk).1, he⟩⟩
  rintro ⟨n, hn, he⟩
  have h := hglobal n hn
  dsimp only [err] at h
  rw [he, sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
