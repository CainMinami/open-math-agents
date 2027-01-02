import OMAStatements.S_mo_48394_c2

open OMA.S_mo_48394_c2

private def B : Matrix (Fin 3) (Fin 2) ℤ := !![1, 1; 1, 0; 1, 0]

private lemma image_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖op B x‖ ^ 2 = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i, ((B.map (fun a => (a : ℝ))).mulVec (WithLp.ofLp x) i) ^ 2) = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, B]
  ring

private lemma gap (x : EuclideanSpace ℝ (Fin 2)) :
    (1 + √2) * ((2 + √2) * ‖x‖ ^ 2 - ‖op B x‖ ^ 2) =
      (x 0 - (1 + √2) * x 1) ^ 2 := by
  rw [image_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  linear_combination (x 0) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma lower : 2 + √2 ≤ ‖op B‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + √2, 1]
  have hu : u ≠ 0 := by
    intro h
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    change (1 : ℝ) = 0 at e
    norm_num at e
  have he := gap u
  rw [show u 0 = (1 + √2) * u 1 from (mul_one _).symm, sub_self, zero_pow (by decide : 2 ≠ 0)] at he
  have he' := (mul_eq_zero.mp he).resolve_left (by positivity)
  have h := pow_le_pow_left₀ (norm_nonneg _) ((op B).le_opNorm u) 2
  rw [mul_pow] at h
  exact le_of_mul_le_mul_right (le_trans (sub_eq_zero.mp he').le h)
    (by have := norm_pos_iff.mpr hu; positivity)

private lemma strict (z : Fin 2 → ℤ) (hz : z ≠ 0) :
    ‖op B (vec z)‖ < ‖op B‖ * ‖vec z‖ := by
  have hn : vec z 0 - (1 + √2) * vec z 1 ≠ 0 := by
    change (z 0 : ℝ) - (1 + √2) * (z 1 : ℝ) ≠ 0
    intro e
    by_cases hb : z 1 = 0
    · rw [hb, Int.cast_zero, mul_zero, sub_zero] at e
      have ha : z 0 = 0 := by exact_mod_cast e
      apply hz
      funext i
      fin_cases i
      · exact ha
      · exact hb
    · apply irrational_sqrt_two.ne_rational (z 0 - z 1) (z 1)
      rw [eq_div_iff (by exact_mod_cast hb : (z 1 : ℝ) ≠ 0), Int.cast_sub]
      linarith
  have hp := sq_pos_of_ne_zero hn
  rw [← gap] at hp
  have h := pos_of_mul_pos_right hp (by positivity)
  have hi := lt_of_lt_of_le (sub_pos.mp h)
    (mul_le_mul_of_nonneg_right lower (sq_nonneg ‖vec z‖))
  rw [← mul_pow] at hi
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hi

private lemma rounding {n k : ℕ} (hk : n ≤ k ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < 1) :
    ∃ z : Fin n → ℤ, (∀ i, |z i| ≤ 4 * (k : ℤ)) ∧
      ‖(4 * (k : ℝ)) • x - vec z‖ ≤ (k : ℝ) := by
  let y := (4 * (k : ℝ)) • x
  let z : Fin n → ℤ := fun i => ⌊y i⌋
  refine ⟨z, fun i => ?_, ?_⟩
  · have hi : |x i| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans hx.le
    have hy : |y i| ≤ 4 * (k : ℝ) := by
      change |4 * (k : ℝ) * x i| ≤ _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (k : ℝ))]
      exact mul_le_of_le_one_right (by positivity) hi
    obtain ⟨hl, hr⟩ := abs_le.mp hy
    apply abs_le.mpr
    constructor
    · apply Int.le_floor.mpr
      push_cast
      exact hl
    · have hh := (Int.floor_le (y i)).trans hr
      have hc : (z i : ℝ) ≤ ((4 * (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        exact hh
      exact Int.cast_le.mp hc
  · change ‖y - vec z‖ ≤ _
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change (y i - (⌊y i⌋ : ℝ)) ^ 2 ≤ 1
        apply pow_le_one₀ (sub_nonneg.mpr (Int.floor_le _))
        linarith [Int.lt_floor_add_one (y i)]
      _ = (n : ℝ) := by simp
      _ ≤ (k : ℝ) ^ 2 := by exact_mod_cast hk

theorem OMA.solution : type_of% @OMA.S_mo_48394_c2.main := by
  constructor
  · refine ⟨3, 2, by decide, by decide, B, ?_, strict⟩
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  intro m n hn A k hk
  have hk0 : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega] at hk
    simp at hk
    omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
  let T := op A
  rcases (norm_nonneg T).eq_or_lt with hT | hT
  · refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    · intro h
      have hh := congrFun h ⟨0, hn⟩
      exact one_ne_zero hh
    · intro i
      simp only [abs_one]
      omega
    · change 1 / 10 * ‖T‖ * _ ≤ _
      rw [← hT, mul_zero, zero_mul]
      exact norm_nonneg _
  obtain ⟨x, hx, hTx⟩ := T.exists_lt_apply_of_lt_opNorm
    (show ‖T‖ / 2 < ‖T‖ by linarith)
  obtain ⟨z, hz, herr⟩ := rounding hk x hx
  let y := (4 * (k : ℝ)) • x
  have hy : ‖y‖ ≤ 4 * (k : ℝ) := by
    dsimp only [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hx.le
  have hz' : ‖vec z‖ ≤ 5 * (k : ℝ) := by
    have h := norm_sub_norm_le (vec z) y
    rw [norm_sub_rev] at h
    change ‖y - vec z‖ ≤ (k : ℝ) at herr
    linarith
  have him : ‖T‖ * (k : ℝ) < ‖T (vec z)‖ := by
    have h := (T.le_opNorm (y - vec z)).trans
      (mul_le_mul_of_nonneg_left herr hT.le)
    rw [map_sub] at h
    have h' := (norm_sub_norm_le _ _).trans h
    dsimp only [y] at h'
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h'
    linarith [mul_lt_mul_of_pos_left hTx hkR]
  refine ⟨z, ?_, hz, ?_⟩
  · intro he
    have hv : vec z = 0 := by
      ext i
      change (z i : ℝ) = 0
      simp [he]
    rw [hv, map_zero, norm_zero] at him
    exact (not_lt_of_ge (by positivity)) him
  · apply le_trans _ him.le
    change 1 / 10 * ‖T‖ * ‖vec z‖ ≤ _
    linarith [mul_le_mul_of_nonneg_left hz' hT.le, mul_pos hT hkR]
