import OMAStatements.S_mo_377385_c2

open Filter Topology ENNReal OMA.S_mo_377385_c2

namespace SlopeProof
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [Nonempty ι] {M : ℝ}

omit [NormedSpace ℝ E] in
private theorem upper (f : E → ℝ) (x : E) (hM : 0 ≤ M)
    (h : ∀ y, f x - f y ≤ M * dist x y) :
    strongSlope f x ≤ ENNReal.ofReal M := by
  unfold strongSlope
  refine limsup_le_of_le (h := ?_)
  exact Eventually.of_forall fun y => by
    change ENNReal.ofReal (max (f x - f y) 0 / dist x y) ≤ ENNReal.ofReal M
    apply ENNReal.ofReal_le_ofReal
    by_cases he : x = y
    · simpa [he] using hM
    exact (div_le_iff₀ (dist_pos.mpr he)).2 (max_le (h y) (mul_nonneg hM dist_nonneg))

private theorem lower (f : E → ℝ) (x : E)
    (h : ∀ r : ℝ, 0 < r → r < M → ∃ v : E, ‖v‖ = 1 ∧
      ∀ t : ℝ, 0 < t → t * r ≤ f x - f (x + t • v)) :
    ENNReal.ofReal M ≤ strongSlope f x := by
  by_contra! hl
  have hn := ne_top_of_lt (hl.trans_le le_top)
  obtain ⟨r, hr, hrM⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt hn).mp hl)
  obtain ⟨v, hv, hd⟩ := h r (ENNReal.toReal_nonneg.trans_lt hr) hrM
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  have hs : strongSlope f x < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt hn).mpr hr
  unfold strongSlope at hs
  obtain ⟨t, ht0, hlt⟩ := ((eventually_mem_nhdsWithin).and
    (ht.eventually (eventually_lt_of_limsup_lt hs))).exists
  change 0 < t at ht0
  apply (not_le.mpr hlt)
  apply ENNReal.ofReal_le_ofReal
  rw [dist_self_add_right, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
  exact (le_div_iff₀ ht0).2 (by rw [mul_comm]; exact (hd t ht0).trans (le_max_left _ _))

private theorem attained (a : ι → E →L[ℝ] ℝ) (x : E) :
    ∃ i, envelope a x = a i x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => a i x)
  exact ⟨i, hi⟩

private theorem below (a : ι → E →L[ℝ] ℝ) (i : ι) (x : E) :
    a i x ≤ envelope a x :=
  Finset.le_sup' (fun j => a j x) (Finset.mem_univ i)

private theorem bound (a : ι → E →L[ℝ] ℝ) (ha : ∀ i, ‖a i‖ ≤ M) (x y : E) :
    envelope a x - envelope a y ≤ M * dist x y := by
  obtain ⟨i, hi⟩ := attained a x
  rw [hi, dist_eq_norm]
  refine (sub_le_sub_left (below a i y) _).trans ?_
  rw [← map_sub]
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact ((a i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)))

theorem sufficient (a : ι → E →L[ℝ] ℝ) (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M)
    (hv : ∀ r : ℝ, 0 < r → r < M → ∃ v : E, ‖v‖ = 1 ∧ ∀ i, r ≤ a i v)
    (x : E) : strongSlope (envelope a) x = strongSlope (fun y => -envelope a y) x ∧
      strongSlope (envelope a) x = ENNReal.ofReal M := by
  have hp : strongSlope (envelope a) x = ENNReal.ofReal M := by
    refine le_antisymm (upper _ _ hM (bound a ha x)) (lower _ _ ?_)
    intro r hr hrM
    obtain ⟨v, hv1, hi⟩ := hv r hr hrM
    refine ⟨-v, by rwa [norm_neg], fun t ht => ?_⟩
    obtain ⟨i, he⟩ := attained a (x + t • -v)
    rw [he, map_add, map_smul, map_neg, smul_eq_mul]
    linarith [below a i x, mul_le_mul_of_nonneg_left (hi i) ht.le]
  refine ⟨hp.trans (Eq.symm (le_antisymm (upper _ _ hM ?_) (lower _ _ ?_))), hp⟩
  · intro y
    simpa [dist_comm x y, add_comm] using bound a ha y x
  · intro r hr hrM
    obtain ⟨v, hv1, hi⟩ := hv r hr hrM
    refine ⟨v, hv1, fun t ht => ?_⟩
    obtain ⟨i, he⟩ := attained a x
    have hb := below a i (x + t • v)
    rw [map_add, map_smul, smul_eq_mul] at hb
    linarith [mul_le_mul_of_nonneg_left (hi i) ht.le]

private theorem zero_value (a : ι → E →L[ℝ] ℝ) : envelope a 0 = 0 := by
  obtain ⟨i, hi⟩ := attained a 0
  rw [hi, map_zero]

private theorem rising (a : ι → E →L[ℝ] ℝ) (i : ι) :
    ENNReal.ofReal ‖a i‖ ≤ strongSlope (fun y => -envelope a y) 0 := by
  apply lower
  intro r hr hrM
  have hex : ∃ v : E, ‖v‖ = 1 ∧ r ≤ a i v := by
    by_contra! h
    apply hrM.not_ge
    apply (a i).opNorm_le_bound hr.le
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have hp := norm_pos_iff.mpr hy
    have hv : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have h₁ := h _ hv
    have h₂ := h (-(‖y‖⁻¹ • y)) (by rwa [norm_neg])
    rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ hp] at h₁
    rw [map_neg, map_smul, smul_eq_mul, ← mul_neg, inv_mul_lt_iff₀ hp] at h₂
    rw [Real.norm_eq_abs, abs_le, mul_comm]
    exact ⟨by linarith, h₁.le⟩
  obtain ⟨v, hv, hi⟩ := hex
  refine ⟨v, hv, fun t ht => ?_⟩
  simp only [zero_add, zero_value, neg_zero, zero_sub, neg_neg]
  refine le_trans ?_ (below a i (t • v))
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hi ht.le


theorem necessary (a : ι → E →L[ℝ] ℝ) (j : ι)
    (he : strongSlope (envelope a) 0 = strongSlope (fun y => -envelope a y) 0)
    (r : ℝ) (hr : 0 < r) (hrM : r < ‖a j‖) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ i, r ≤ a i v := by
  by_contra! h
  have hu : strongSlope (envelope a) 0 ≤ ENNReal.ofReal r := by
    apply upper _ _ hr.le
    intro y
    rw [zero_value, dist_zero_left]
    by_cases hy : y = 0
    · simp [hy, zero_value]
    have hp := norm_pos_iff.mpr hy
    obtain ⟨i, hi⟩ := h (-(‖y‖⁻¹ • y)) (by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
        inv_mul_cancel₀ hp.ne'])
    rw [map_neg, map_smul, smul_eq_mul, ← mul_neg, inv_mul_lt_iff₀ hp] at hi
    linarith [below a i y]
  rw [he] at hu
  exact ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrM)).mpr hrM).not_ge
    ((rising a j).trans hu)

end SlopeProof

theorem OMA.solution : type_of% @OMA.S_mo_377385_c2.main := by
  intro E _ _ _ ι _ _ a
  dsimp only
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖a i‖)
  constructor
  · intro he r hr hrM
    exact SlopeProof.necessary a j (he 0) r hr (hrM.trans_eq hj)
  · intro hv x
    exact (SlopeProof.sufficient a (hj.symm ▸ norm_nonneg (a j))
      (fun i => Finset.le_sup' (fun k => ‖a k‖) (Finset.mem_univ i)) hv x).1
