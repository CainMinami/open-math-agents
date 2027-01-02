import OMAStatements.S_mo_403322_c2

open Polynomial OMA.S_mo_403322_c2

theorem OMA.solution : type_of% @OMA.S_mo_403322_c2.main := by
  intro K _ _ _ hchar hq f hm hs hd hsym
  obtain ⟨n, hn⟩ := hsym
  have he : -(f.comp (-X)) = f := by
    apply eq_of_monic_of_dvd_of_natDegree_le hm
    · unfold Monic
      rw [leadingCoeff_neg, leadingCoeff_comp (by simp), hm.leadingCoeff, hd]
      norm_num
    · exact dvd_neg.mpr (hs.isRadical n _ hn)
    · simp [natDegree_comp]
  have ho (x : K) : f.eval (-x) = -f.eval x := by
    have h := congrArg (eval x) he
    simp only [eval_neg, eval_comp, eval_X] at h
    exact neg_eq_iff_eq_neg.mp h
  have hm1 : quadraticChar K (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by
      rw [FiniteField.isSquare_neg_one_iff]
      exact not_not.mpr hq)
  have hz : ∑ x : K, quadraticChar K (f.eval x) = 0 := by
    have h := Equiv.sum_comp (Equiv.neg K) (fun x => quadraticChar K (f.eval x))
    have hneg (x : K) : quadraticChar K (f.eval (-x)) = -quadraticChar K (f.eval x) := by
      rw [ho, ← neg_one_mul, map_mul, hm1, neg_one_mul]
    simp only [Equiv.neg_apply, hneg, Finset.sum_neg_distrib] at h
    omega
  have hp : points f = (Fintype.card K : ℤ) + 1 := by
    unfold points
    simp_rw [quadraticChar_card_sqrts hchar]
    rw [Finset.sum_add_distrib, hz]
    simp [add_comm]
  refine ⟨hp, ?_⟩
  rintro a b c d ⟨hab, hcd, counts⟩
  have ht := counts K
  simp [hp] at ht
  have heq : (c + a) * (c + b) = 0 := by
    linear_combination c * ht + hab - hcd
  have shape : (c = -a ∧ d = -b) ∨ (c = -b ∧ d = -a) := by
    rcases mul_eq_zero.mp heq with h | h
    · left
      exact ⟨eq_neg_of_add_eq_zero_left h, by linear_combination ht - h⟩
    · right
      exact ⟨eq_neg_of_add_eq_zero_left h, by linear_combination ht - h⟩
  refine ⟨shape, ?_⟩
  intro σ ha
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_mul] at hab
    exact (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := K)).ne') hab.symm
  have hb : σ b = b := by
    apply mul_left_cancel₀ ha0
    rw [← ha, ← map_mul, hab, map_natCast, ha, hab]
  refine ⟨hb, ?_⟩
  rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hb]
