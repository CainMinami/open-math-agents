import OMAStatements.S_mo_118879_c2

open Set Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118879_c2.main) := by
  intro h
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨u, ⟨hc, hb, ht⟩, _⟩ := h ℝ (Ioo 0 1) isOpen_Ioo (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
    (isConnected_Ioo h01) (fun x s => 10 * (1 + Real.exp s) / x)
    (by
      intro x hx s
      have := hx.1
      positivity)
    (by
      intro x hx a b hab
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (add_lt_add_right (Real.exp_lt_exp.mpr hab) _) (by norm_num))
        hx.1)
  rw [closure_Ioo h01.ne] at hc
  have hz : u 0 = 0 := hb 0 (by rw [frontier_Ioo h01]; simp)
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hc 0 (show (0 : ℝ) ∈ Icc 0 1 by simp)) (1/4) (by norm_num)
  obtain ⟨r, hr, hr'⟩ := exists_between (show (0 : ℝ) < min (δ/2) (1/2) by positivity)
  obtain ⟨hrd, hr1⟩ := lt_min_iff.mp hr'
  have sub : Icc 0 (2*r) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc le_rfl (by linarith)
  have small (y : ℝ) (hy : y ∈ Icc 0 (2*r)) : |u y| < 1/4 := by
    have hh := hδ (sub hy) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      linarith [hy.2])
    rwa [Real.dist_eq, hz, sub_zero] at hh
  -- The quadratic penalty forces an upper contact strictly inside this interval.
  let φ : ℝ → ℝ := fun y => ((y-r)/r)^2
  have hφ : ContDiff ℝ 1 φ := by unfold φ; fun_prop
  have rm : r ∈ Icc 0 (2*r) := ⟨hr.le, by linarith⟩
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨r, rm⟩
    ((hc.mono sub).sub hφ.continuous.continuousOn)
  have cmp : u r - φ r ≤ u x - φ x := hm rm
  have low : φ x < 1 := by
    rw [show φ r = 0 by simp [φ]] at cmp
    linarith [(abs_lt.mp (small r rm)).1, (abs_lt.mp (small x hx)).2]
  have hi : x ∈ Ioo 0 (2*r) := by
    constructor
    · refine hx.1.lt_of_ne ?_
      intro he
      rw [← he] at low
      simp [φ, hr.ne'] at low
    · refine hx.2.lt_of_ne ?_
      intro he
      rw [he] at low
      simp [φ, show 2*r-r = r by ring, hr.ne'] at low
  have loc : IsLocalMax (fun y => u y - φ y) x :=
    hm.isLocalMax (Icc_mem_nhds hi.1 hi.2)
  have bound := (ht x ⟨hi.1, by linarith [hi.2]⟩ φ hφ.contDiffAt).1 loc
  have der : HasDerivAt φ (2 * ((x-r)/r) * (1/r)) x := by
    simpa [φ] using! (((hasDerivAt_id' x).sub_const r).div_const r).pow 2
  rw [← norm_deriv_eq_norm_fderiv, der.deriv, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
    abs_of_pos (show 0 < 1/r by positivity)] at bound
  have ha : |(x-r)/r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul, abs_le]
    constructor <;> linarith [hi.1, hi.2]
  have hxpos := hi.1
  have hh := (div_le_iff₀ hxpos).mp bound
  have hh' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ 1/r)) hxpos.le
  have hh'' : 2 * 1 * (1/r) * x ≤ 4 := by
    field_simp
    linarith [hi.2]
  linarith [Real.exp_pos (u x)]
