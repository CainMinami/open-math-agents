import OMAStatements.S_mo_397027_c2

open OMA.S_mo_397027_c2 MeasureTheory

private theorem loss_dist {N} (v y : Data N) : loss v y = dist y v ^ 2 := by
  rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [loss, Real.norm_eq_abs, sq_abs]

private theorem lsq {N} (w y : Vec N) (hw : 0 < ∑ i, w i ^ 2) (b : ℝ) :
    (∀ c : ℝ, (∑ i, (b * w i - y i)^2) ≤ ∑ i, (c * w i - y i)^2) ↔
      b = estimate w y := by
  let r := estimate w y
  have normal : r * (∑ i, w i ^ 2) = ∑ i, w i * y i :=
    div_mul_cancel₀ _ hw.ne'
  have gap (c : ℝ) : (∑ i, (c * w i - y i)^2) =
      (∑ i, (r * w i - y i)^2) + (c-r)^2 * ∑ i, w i ^ 2 := by
    calc
      _ = (∑ i, (r * w i - y i)^2) + (c-r)^2 * (∑ i, w i ^ 2) +
          2*(c-r)*(r * (∑ i, w i ^ 2) - ∑ i, w i * y i) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [normal]; ring
  constructor
  · intro h
    have hb := h r
    rw [gap b] at hb
    by_contra hn
    have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (show b ≠ r from hn))) hw
    linarith
  · rintro rfl c
    rw [gap c]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hw.le)

theorem OMA.solution : type_of% @OMA.S_mo_397027_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k N m
    simp only [loss_dist]
    constructor
    · constructor
      · intro hc y
        obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hc.exists_infDist_eq_dist (Set.range_nonempty _) y
        refine ⟨a, fun b => pow_le_pow_left₀ dist_nonneg ?_ 2⟩
        rw [← ha]
        exact Metric.infDist_le_dist_of_mem (Set.mem_range_self b)
      · intro h
        apply isClosed_of_closure_subset
        intro y hy
        obtain ⟨a, ha⟩ := h y
        have hs : Set.range (sample m) ⊆
            {z | dist y (sample m a) ^ 2 ≤ dist y z ^ 2} := by
          rintro _ ⟨b, rfl⟩
          exact ha b
        have hz : dist y (sample m a) ^ 2 ≤ dist y y ^ 2 :=
          closure_minimal hs (isClosed_le continuous_const (by fun_prop)) hy
        rw [dist_self] at hz
        exact ⟨a, (dist_eq_zero.mp (by nlinarith : dist y (sample m a) = 0)).symm⟩
    · intro a b ε h
      have hb := h a
      rw [dist_eq_norm (sample m a + ε) (sample m a), add_sub_cancel_left] at hb
      have he : dist (sample m a + ε) (sample m b) ≤ ‖ε‖ := by
        nlinarith [norm_nonneg ε]
      have ht := dist_triangle (sample m a) (sample m a + ε) (sample m b)
      rw [dist_comm (sample m a) (sample m a + ε), dist_eq_norm (sample m a + ε) (sample m a),
        add_sub_cancel_left] at ht
      calc
        _ ≤ (‖ε‖ + ‖ε‖)^2 := pow_le_pow_left₀ dist_nonneg (by linarith) 2
        _ = _ := by ring
  · intro a t
    refine ⟨by simp [heat], by simp [heat], by simp [heat], ?_⟩
    intro x _
    have dx (z : ℝ) : HasDerivAt (heat a t) (a * (t * (1-z) - t*z)) z := by
      unfold heat
      convert! ((((hasDerivAt_id' z).const_mul t).mul
        ((hasDerivAt_id' z).const_sub 1)).const_mul a) using 1
      ring
    refine ⟨_, -2*a*t, dx x, ?_, ?_⟩
    · rw [show deriv (heat a t) = fun z => a * (t * (1-z) - t*z) from
        funext fun z => (dx z).deriv]
      convert! (((((hasDerivAt_id' x).const_sub 1).const_mul t).sub
        ((hasDerivAt_id' x).const_mul t)).const_mul a) using 1
      ring
    · unfold heat
      convert! ((((hasDerivAt_id' t).mul_const x).mul_const (1-x)).const_mul a) using 1
      ring
  · intro N t x hx ht
    let w : Vec N := fun i => heat 1 (t i) (x i)
    have hw : 0 < ∑ i, w i ^ 2 := by
      obtain ⟨i, hi⟩ := ht
      apply Finset.sum_pos' (fun j _ => sq_nonneg _)
      refine ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero ?_⟩
      simp only [w, heat, one_mul]
      exact mul_ne_zero (mul_ne_zero hi (hx i).1.ne') (sub_pos.mpr (hx i).2).ne'
    have scale (a : ℝ) (i : Fin N) : heat a (t i) (x i) = a * w i := by
      simp [w, heat]
    constructor
    · intro y b
      simp only [scale, one_mul]
      exact lsq w y hw b
    · intro a μ hμ hi hz
      let g := fun i (e : Vec N) => w i * (heat a (t i) (x i) + e i)
      have hg (i) : Integrable (g i) μ :=
        ((integrable_const _).add (hi i)).const_mul _
      change Integrable (fun e => (∑ i, g i e) / (∑ i, w i ^ 2)) μ ∧
        (∫ e, (∑ i, g i e) / (∑ i, w i ^ 2) ∂μ) = a
      refine ⟨(integrable_finsetSum _ (fun i _ => hg i)).div_const _, ?_⟩
      rw [integral_div, integral_finsetSum _ (fun i _ => hg i), div_eq_iff hw.ne',
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold g
      rw [integral_const_mul, integral_add (integrable_const _) (hi i), hz i, scale]
      simp
      ring
