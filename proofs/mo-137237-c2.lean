import OMAStatements.S_mo_137237_c2

open Real OMA.S_mo_137237_c2

private theorem axis (s : ℝ) (hs : 0 < s) :
    expAtOrigin (s, 0) = (cosh s, sinh s, 0) := by
  simp [expAtOrigin, sqrt_sq hs.le, div_mul_cancel₀ _ hs.ne']

private theorem pairing_bound (s x y z : ℝ) (hx : 0 < x)
    (hq : x ^ 2 - y ^ 2 - z ^ 2 = 1) :
    1 ≤ cosh s * x - sinh s * y := by
  have h : (1 + sinh s * y)^2 ≤ (cosh s * x)^2 := by
    rw [mul_pow, show cosh s ^ 2 = 1 + sinh s ^ 2 by linarith [cosh_sq_sub_sinh_sq s],
      show x ^ 2 = 1 + y ^ 2 + z ^ 2 by linarith]
    nlinarith only [sq_nonneg (sinh s - y), sq_nonneg z, sq_nonneg (sinh s * z)]
  have hp := mul_pos (cosh_pos s) hx
  by_contra! hn
  nlinarith only [h, hp, hn]

private theorem plane (a x y z : ℝ) (ha : 0 < a) :
    (x, y, z) ∈ bisector a ↔
    0 < x ∧ x ^ 2 - y ^ 2 - z ^ 2 = 1 ∧ sinh a * x = cosh a * y := by
  simp only [bisector, Set.mem_ofPred_eq, axis (2*a) (by positivity), hyperbolicDist,
    one_mul, zero_mul, sub_zero]
  refine and_congr_right fun hx => and_congr_right fun hq => ?_
  have hs := sinh_pos_iff.mpr ha
  have iden : cosh (2*a) * x - sinh (2*a) * y - x =
      2 * sinh a * (sinh a * x - cosh a * y) := by
    rw [cosh_two_mul, sinh_two_mul]
    linear_combination x * cosh_sq_sub_sinh_sq a
  constructor
  · intro he
    have he' := congrArg cosh he
    rw [cosh_arcosh (show 1 ≤ x by nlinarith [sq_nonneg y, sq_nonneg z]),
      cosh_arcosh (pairing_bound _ _ _ _ hx hq)] at he'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (iden.symm.trans (sub_eq_zero.mpr he'.symm))).resolve_left
      (by positivity))
  · intro h
    congr 1
    rw [h, sub_self, mul_zero] at iden
    exact (sub_eq_zero.mp iden).symm

theorem OMA.solution : type_of% @OMA.S_mo_137237_c2.main := by
  intro a ha
  constructor
  · intro he
    have hr : sqrt (a^2 + (sqrt (3*a^2))^2) = 2*a := by
      rw [sq_sqrt (by positivity), show a^2 + 3*a^2 = (2*a)^2 by ring,
        sqrt_sq (by positivity)]
    have hm : expAtOrigin (a, sqrt (3*a^2)) ∈ bisector a := by
      rw [← he]
      exact ⟨_, rfl, rfl⟩
    simp only [expAtOrigin, hr, plane _ _ _ _ ha] at hm
    have h := hm.2.2
    rw [show sinh (2*a) / (2*a) * a = sinh (2*a) / 2 by field_simp,
      cosh_two_mul, sinh_two_mul] at h
    have hs := sinh_pos_iff.mpr ha
    have : 0 < sinh a ^ 3 := by positivity
    linarith
  · ext ⟨x, y, z⟩
    rw [plane _ _ _ _ ha]
    constructor
    · rintro ⟨t, ht⟩
      simp only [expNormalAtMidpoint, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      refine ⟨mul_pos (cosh_pos _) (cosh_pos _), ?_, by ring⟩
      linear_combination cosh t ^ 2 * cosh_sq_sub_sinh_sq a + cosh_sq_sub_sinh_sq t
    · rintro ⟨hx, hq, hp⟩
      let t := arsinh z
      have hz : sinh t = z := sinh_arsinh z
      have ht := cosh_sq_sub_sinh_sq t
      rw [hz] at ht
      have hsq : (cosh a * cosh t)^2 = x^2 := by
        linear_combination cosh a ^ 2 * (ht - hq) +
          x ^ 2 * cosh_sq_sub_sinh_sq a + (sinh a * x + cosh a * y) * hp
      have h1 : cosh a * cosh t = x := by
        nlinarith only [hsq, hx, mul_pos (cosh_pos a) (cosh_pos t)]
      refine ⟨t, ?_⟩
      simp only [expNormalAtMidpoint, h1, hz, Prod.mk.injEq, true_and, and_true]
      apply mul_left_cancel₀ (cosh_pos a).ne'
      rw [← hp, ← h1]
      ring
