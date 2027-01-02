import OMAStatements.S_mo_380192_c2
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_380192_c2.main := by
  intro K _ _ _ a b hb ha R hR hA k p hp hgen i
  let D := k.factorial * b^k
  let s := ∑ j ∈ Finset.range (k+1), a^j / (j.factorial : K)
  let y := (D : K) * s
  have hD : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (pow_pos hb _)
  have hy : IsIntegral ℤ y := by
    unfold y s
    rw [Finset.mul_sum]
    apply IsIntegral.sum
    intro j hj
    have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hjk
    have he : (D : K) * (a^j / (j.factorial : K)) =
        ((m * b^(k-j) : ℕ) : K) * ((b : K) * a)^j := by
      have hn : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      unfold D
      rw [hm, show b^k = b^(k-j)*b^j from by rw [← pow_add, Nat.sub_add_cancel hjk]]
      push_cast
      rw [mul_pow]
      field_simp
    rw [he]
    exact (isIntegral_natCast (R := ℤ) _).mul (ha.pow _)
  let f := minpoly ℤ y
  have hf : f.map (algebraMap ℤ ℚ) = minpoly ℚ y := by
    simpa [f] using (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hy).symm
  have hd : f.natDegree ≤ Module.finrank ℚ K := by
    have h := minpoly.natDegree_le (A := ℚ) y
    rw [← hf, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at h
    exact h
  let q := f.comp (C (D : ℤ) * X)
  have hdq : (C (D : ℤ) * X).natDegree = 1 := natDegree_C_mul_X _ (by positivity)
  have hl : q.leadingCoeff = (D : ℤ)^f.natDegree := by
    unfold q
    rw [leadingCoeff_comp (by omega), leadingCoeff_C_mul_X,
      (show f.Monic from minpoly.monic hy).leadingCoeff, one_mul]
  have hq : q ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hl]; positivity)
  have hv : p ∣ q := by
    apply (hgen q).mpr
    change aeval s q = 0
    unfold q
    rw [aeval_comp]
    simp [f, y]
  have hdp : p.natDegree ≤ Module.finrank ℚ K := by
    apply (natDegree_le_of_dvd hv hq).trans
    unfold q
    rwa [natDegree_comp, hdq, mul_one]
  let P := p.map (algebraMap ℤ ℂ)
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  have hP : P ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    unfold P
    rw [leadingCoeff_map_of_injective hinj]
    exact (map_ne_zero_iff _ hinj).mpr (leadingCoeff_ne_zero.mpr hp)
  have hdP : P.natDegree ≤ Module.finrank ℚ K := by
    unfold P
    rwa [natDegree_map_eq_of_injective hinj]
  have hlead : ‖P.leadingCoeff‖ ≤ (D : ℝ)^Module.finrank ℚ K := by
    have hv' : p.leadingCoeff ∣ (D : ℤ)^f.natDegree := by
      obtain ⟨t, ht⟩ := hv
      rw [← hl, ht, leadingCoeff_mul]
      exact dvd_mul_right _ _
    have hh := Int.natAbs_le_of_dvd_ne_zero hv' (by positivity)
    unfold P
    rw [leadingCoeff_map_of_injective hinj]
    simp at hh ⊢
    have ht : |p.leadingCoeff| ≤ ((D ^ Module.finrank ℚ K : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hh.trans (Nat.pow_le_pow_right hD hd)
    exact_mod_cast ht
  let B := ((k : ℝ)+1)*R^k
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hR)
  have hr : ∀ z ∈ P.roots, max 1 ‖z‖ ≤ B := by
    intro z hz
    have hz' : aeval z p = 0 := by
      rw [aeval_def, ← eval_map]
      exact (mem_roots hP).mp hz
    have hzq : aeval z q = 0 := by
      obtain ⟨t, ht⟩ := hv
      rw [ht, map_mul, hz', zero_mul]
    unfold q at hzq
    rw [aeval_comp] at hzq
    have hzmin : aeval ((D : ℂ)*z) (minpoly ℚ y) = 0 := by
      rw [← hf, aeval_map_algebraMap]
      simpa using hzq
    obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun x : K => ⟨IsIntegral.of_finite ℚ x, IsAlgClosed.splits _⟩) hzmin
    unfold y at hσ
    rw [map_mul, map_natCast] at hσ
    rw [← mul_left_cancel₀ (show (D : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hD.ne') hσ]
    apply max_le hB
    unfold s
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (k+1), R^k := by
        apply Finset.sum_le_sum
        intro j hj
        rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast]
        apply (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)).trans
        exact (pow_le_pow_left₀ (norm_nonneg _) (hA σ) j).trans
          (pow_le_pow_right₀ hR (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      _ = B := by simp [B]
  have hm : P.mahlerMeasure ≤ (D : ℝ)^Module.finrank ℚ K * B^Module.finrank ℚ K := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    refine mul_le_mul hlead ?_ (zero_le_one.trans (one_le_prod_max_one_norm_roots P)) (by positivity)
    let g : ContinuousMap ℂ ℝ := ⟨fun z => max 1 ‖z‖, by fun_prop⟩
    exact (Multiset.prod_map_le_pow_card (f := g) (t := P.roots) (r := B)
      (fun z _ => zero_le_one.trans (le_max_left (1 : ℝ) ‖z‖)) hr).trans
      (pow_le_pow_right₀ hB ((card_roots' P).trans hdP))
  have hc : (P.natDegree.choose i : ℝ) ≤ (2 : ℝ)^Module.finrank ℚ K := by
    exact_mod_cast (Nat.choose_le_two_pow _ i).trans (Nat.pow_le_pow_right (by decide) hdP)
  have H := (norm_coeff_le_choose_mul_mahlerMeasure i P).trans
    (mul_le_mul hc hm P.mahlerMeasure_nonneg (by positivity))
  rw [← mul_pow, ← mul_pow] at H
  simpa [P, D, B, mul_assoc] using H
