import OMAStatements.S_mo_355607_c2

open OMA.S_mo_355607_c2

private lemma peak {g : ℝ → ℝ} {t : ℝ} (hc : ConcaveOn ℝ Set.univ g)
    (hd : HasDerivAt g 0 t) (z : ℝ) : g z ≤ g t := by
  rcases lt_trichotomy z t with h | rfl | h
  · have e := hc.le_slope_of_hasDerivAt (Set.mem_univ z) (Set.mem_univ t) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at e
    linarith
  · exact le_rfl
  · have e := hc.slope_le_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ z) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at e
    linarith

private def w (x : ℝ) := (x^2 - 4)^2 + x^2 - 2
private def F (x y : ℝ) := (x^2 - 1)^2 - w x * (y-x)^2

private lemma wp (x : ℝ) : 0 < w x := by
  unfold w
  nlinarith [sq_nonneg (2*x^2 - 7)]

private lemma rows (x y : ℝ) : F x y ≤ F x x := by
  simp only [F, sub_self, show (0:ℝ)^2 = 0 by norm_num,
    mul_zero, sub_zero]
  exact sub_le_self _ (mul_nonneg (wp x).le (sq_nonneg _))

private lemma conc (x : ℝ) : ConcaveOn ℝ Set.univ (F x) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b ha hb hab
  simp only [smul_eq_mul, F]
  have p := mul_nonneg (mul_nonneg (mul_nonneg ha hb) (wp x).le) (sq_nonneg (y-z))
  have : b = 1-a := by linarith
  subst b
  linarith only [p]

private lemma dy (x y : ℝ) : HasDerivAt (F x) (-(w x * (2 * (y-x)))) y := by
  simpa [F] using! ((((hasDerivAt_id' y).sub_const x).fun_pow 2).const_mul
    (w x)).const_sub ((x^2-1)^2)

private lemma diag (x : ℝ) : HasDerivAt (F x) 0 x := by
  simpa using dy x x

private lemma dx (x : ℝ) : HasDerivAt (fun z => F z x) (4*x*(x^2-1)) x := by
  have h := (hasDerivAt_id' x).fun_pow 2
  have hw := ((((h.sub_const 4).fun_pow 2).add h).sub_const 2)
  convert! ((h.sub_const 1).fun_pow 2).sub
    (hw.mul (((hasDerivAt_id' x).const_sub x).fun_pow 2)) using 1
  simp
  ring

private lemma cols (y : ℝ) : ∃ x, ∀ z, F z y ≤ F x y := by
  have hy : y ∈ Set.Icc (y-4) (y+4) := ⟨by linarith, by linarith⟩
  have hc : Continuous (fun x => F x y) := by unfold F w; fun_prop
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy⟩ hc.continuousOn
  refine ⟨x, fun z => ?_⟩
  by_cases hz : z ∈ Set.Icc (y-4) (y+4)
  · exact hx hz
  apply le_trans _ (hx hy)
  have h : 10 ≤ (y-z)^2 := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hz
    rcases hz with hz | hz <;> nlinarith [sq_nonneg (y-z-4), sq_nonneg (y-z+4)]
  have e : (z^2-1)^2 ≤ 10 * w z := by
    unfold w
    nlinarith [sq_nonneg (9*z^2-34)]
  simp only [F, sub_self, show (0:ℝ)^2 = 0 by norm_num, mul_zero, sub_zero]
  nlinarith only [e, mul_le_mul_of_nonneg_left h (wp z).le, sq_nonneg (y^2-1)]

private lemma colLower (y : ℝ) : ∃ x, 1 ≤ F x y := by
  by_cases h : 2 ≤ y^2
  · refine ⟨y, ?_⟩
    simp [F]
    linarith [le_abs_self (y^2-1)]
  rcases le_total 0 y with k | k
  · refine ⟨2, ?_⟩
    norm_num [F, w]
    nlinarith [mul_nonneg k (show 0 ≤ 4-y by nlinarith)]
  · refine ⟨-2, ?_⟩
    norm_num [F, w]
    nlinarith [mul_nonneg (neg_nonneg.mpr k) (show 0 ≤ 4+y by nlinarith)]

theorem OMA.solution : type_of% @OMA.S_mo_355607_c2.main := by
  constructor
  · intro f a b c d hy hx hr hc hab hcd
    obtain ⟨y, h⟩ := hr.2.2 c
    obtain ⟨x, k⟩ := hc.2.2 b
    exact le_antisymm (h.trans (peak (hy c) hcd.2 y)) (k.trans (peak (hx b) hab.1 x))
  · have h0 : F 0 0 = 1 := by norm_num [F, w]
    have h1 : F 1 1 = 0 := by norm_num [F, w]
    refine ⟨F, 1, 1, 0, 0, ?_, conc, ?_, ?_, ?_, ⟨?_, diag 1⟩, ⟨?_, diag 0⟩, ?_⟩
    · unfold F w
      fun_prop
    · intro y
      refine ⟨y, diag y, fun x hx => ?_⟩
      have e := (dy x y).unique hx
      simp [ne_of_gt (wp x)] at e
      linarith
    · refine ⟨fun x => ⟨x, rows x⟩, rows 1, fun x => ⟨x, ?_⟩⟩
      rw [h1]
      simpa [F] using sq_nonneg (x^2-1)
    · refine ⟨cols, ?_, ?_⟩
      · intro x
        change F x 0 ≤ F 0 0
        rw [h0]
        unfold F w
        nlinarith only [sq_nonneg (x*(x^2-4))]
      · intro y
        change ∃ x, F 0 0 ≤ F x y
        rw [h0]
        exact colLower y
    · simpa using dx 1
    · simpa using dx 0
    · rw [h0, h1]
      norm_num
