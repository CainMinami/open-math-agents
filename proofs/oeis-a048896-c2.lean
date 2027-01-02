import OMAStatements.S_oeis_a048896_c2

open OMA.S_oeis_a048896_c2

private def q (m : ℕ) : ℚ :=
  2 ^ (2 * m - 1) / (Nat.factorial (2 * m) : ℚ)

private theorem reduceQ (n : ℕ) :
    (q (n+1)).num = (a n : ℤ) ∧ (q (n+1)).den = (signedDen (n+1)).natAbs := by
  let m := n+1
  let f := Nat.factorial (2*m)
  let v := padicValNat 2 f
  have hf : 0 < f := Nat.factorial_pos _
  have hv : 1 ≤ v := by
    apply (padicValNat_dvd_iff_le hf.ne').mp
    rw [pow_one]
    exact Nat.dvd_factorial (by decide) (by omega)
  have hl := sub_one_mul_padicValNat_factorial (p := 2) (2*m)
  rw [Nat.digits_base_mul (by decide) (show 0 < m by omega)] at hl
  simp only [List.sum_cons, zero_add, Nat.reduceSub, one_mul] at hl
  change v = _ at hl
  have hu : v < 2*m := padicValNat_factorial_lt_of_ne_zero 2 (n := 2*m) (by omega)
  let e := (Nat.digits 2 m).sum - 1
  have he : 2*m-1 = v+e := by dsimp [e]; omega
  obtain ⟨d, hd⟩ : 2^v ∣ f := (padicValNat_dvd_iff_le hf.ne').mpr le_rfl
  have hdp : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [hd,h,mul_zero] at hf; omega)
  have hc : Nat.Coprime 2 d := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    apply pow_succ_padicValNat_not_dvd (p := 2) hf.ne'
    change 2^(v+1) ∣ f
    rw [pow_succ,hd]
    exact Nat.mul_dvd_mul_left _ h
  have hq : q m = ((↑(2^e : ℕ) : ℤ) : ℚ) / (↑d : ℤ) := by
    change (2:ℚ)^(2*m-1) / f = _
    rw [he, pow_add, hd]
    push_cast
    field_simp
  have hr : (f : ℚ) / 2^(2*m+1) = ((d : ℤ) : ℚ) / (↑(2^(e+2) : ℕ) : ℤ) := by
    rw [show 2*m+1 = v+(e+2) by omega, pow_add, hd]
    push_cast
    field_simp
  have cop : Nat.Coprime (↑(2^e : ℕ) : ℤ).natAbs (d : ℤ).natAbs := by
    simpa using hc.pow_left e
  have dp : (0:ℤ) < d := by positivity
  change (q m).num = _ ∧ (q m).den = (signedDen m).natAbs
  rw [hq, Rat.num_div_eq_of_coprime dp cop]
  refine ⟨rfl, ?_⟩
  have hden := Rat.den_div_eq_of_coprime dp cop
  unfold signedDen
  change _ = ((-1:ℤ)^m * ((f:ℚ) / 2^(2*m+1)).num).natAbs
  rw [hr, Rat.num_div_eq_of_coprime (by positivity) (by simpa using (hc.pow_left (e+2)).symm)]
  simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hden

theorem OMA.solution : type_of% @OMA.S_oeis_a048896_c2.main := by
  refine ⟨fun k => (-1)^(k+2) * q (k+2), ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      simp
    have h := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_cos (2*x))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    have hs := h.div_const (2*x^2)
    rw [Real.sinc_of_ne_zero hx]
    convert hs using 1 <;> try rfl
    · funext k
      simp only [q, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_div,
        Rat.cast_ofNat, Rat.cast_natCast, mul_pow]
      rw [show 2*(k+2) = 2*(k+1)+2 by omega]
      rw [show 2*(k+1)+2-1 = 2*(k+1)+1 by omega]
      simp only [pow_add]
      field_simp
    · rw [Real.cos_two_mul]
      norm_num [Nat.factorial]
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq x]
  · intro k
    have ⟨hn,hd⟩ := reduceQ (k+1)
    rcases Nat.even_or_odd (k+2) with h|h
    · simp [h.neg_one_pow, hn, hd]
    · simp [h.neg_one_pow, hn, hd]
