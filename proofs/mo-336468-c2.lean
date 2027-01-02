import OMAStatements.S_mo_336468_c2

open OMA.S_mo_336468_c2

private lemma integralRoot (A B : ℤ) (h : hasTwo A B) :
    ∃ z : ℤ, z^3 + A*z + B = 0 := by
  obtain ⟨x,hx⟩ := h
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have e : (x.num : ℚ)^3 + A*x.num*x.den^2 + B*x.den^3 = 0 := by
    have t : ((x.num : ℚ) / x.den)^3 + A*((x.num : ℚ) / x.den) + B = 0 := by
      rw [Rat.num_div_den]; exact hx
    field_simp at t
    linarith
  have f : x.num^3 + A*x.num*(x.den : ℤ)^2 + B*(x.den : ℤ)^3 = 0 := by
    exact_mod_cast e
  have d : (x.den : ℤ) ∣ x.num^3 := by
    refine ⟨-A*x.num*x.den - B*(x.den : ℤ)^2, ?_⟩
    linarith
  have g := Int.natAbs_dvd_natAbs.mpr d
  simp only [Int.natAbs_natCast, Int.natAbs_pow] at g
  have one := (x.reduced.pow_left 3).symm.eq_one_of_dvd g
  exact ⟨x.num, by simpa [one] using f⟩

private lemma noRoot (k : ℤ) :
    ¬ hasTwo (-3*(21*k+3)^2) (2*(21*k+3)^3+1) := by
  intro h
  obtain ⟨z,hz⟩ := integralRoot _ _ h
  have t := congrArg (fun a : ℤ => (a : ZMod 7)) hz
  push_cast at t
  have q : (21 : ZMod 7) = 0 := by decide
  rw [q, zero_mul, zero_add] at t
  have bad : ∀ u : ZMod 7, u^3 + -3*3^2*u + (2*3^3+1) ≠ 0 := by decide
  exact bad _ t

private lemma bounds (n : ℝ) (hn : 3 ≤ n) :
    4*(1-3*n^2)^3 + 27*(2*n^3-n)^2 < 0 ∧
    n < |1728*(4*(1-3*n^2)^3)/(4*(1-3*n^2)^3 + 27*(2*n^3-n)^2)| ∧
    0 < 4*(-3*n^2)^3 + 27*(2*n^3+1)^2 ∧
    n < |1728*(4*(-3*n^2)^3)/(4*(-3*n^2)^3 + 27*(2*n^3+1)^2)| := by
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hn
  have a : 4*(1-3*(3+t)^2)^3 + 27*(2*(3+t)^3-(3+t))^2 < 0 := by
    rw [← sub_pos]; ring_nf; positivity
  have b : 0 < 4*(-3*(3+t)^2)^3 + 27*(2*(3+t)^3+1)^2 := by
    ring_nf; positivity
  refine ⟨a, lt_of_lt_of_le ?_ (le_abs_self _), b, lt_of_lt_of_le ?_ (neg_le_abs _)⟩
  · rw [lt_div_iff_of_neg a, ← sub_pos]; ring_nf; positivity
  · rw [← neg_div, lt_div_iff₀ b, ← sub_pos]; ring_nf; positivity

theorem OMA.solution : type_of% @OMA.S_mo_336468_c2.main := by
  intro M
  obtain ⟨k,hk⟩ := exists_nat_gt M
  let n : ℤ := 21*k+3
  have hn : (n : ℝ) = 21*(k : ℝ)+3 := by unfold n; push_cast; rfl
  have lo : (3 : ℝ) ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have big : M < (n : ℝ) := by rw [hn]; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨a,b,c,d⟩ := bounds n lo
  constructor
  · refine ⟨1-3*n^2, 2*n^3-n, ⟨⟨1-6*n^2,-9*n,by ring⟩, ?_, ?_⟩, ?_⟩
    · exact_mod_cast a.ne
    · push_cast; exact big.trans b
    · refine ⟨n, ?_⟩
      push_cast; ring
  · refine ⟨-3*n^2, 2*n^3+1, ⟨⟨2*(7*(k : ℤ)+1),1,by unfold n; ring⟩, ?_, ?_⟩, noRoot k⟩
    · exact_mod_cast c.ne'
    · push_cast; exact big.trans d
