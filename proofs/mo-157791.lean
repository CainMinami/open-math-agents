import OMAStatements.S_mo_157791
section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

private lemma mo_sum_bounds (μ ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (h : Measure.conv μ μ = ρ) (x : ℝ) :
    cdf μ x * cdf μ x ≤ cdf ρ (2*x) ∧ cdf ρ (2*x) ≤ cdf μ x + cdf μ x := by
  rw [cdf_eq_real, cdf_eq_real, ← h, Measure.conv,
    map_measureReal_apply (by fun_prop) measurableSet_Iic, ← measureReal_prod_prod]
  refine ⟨measureReal_mono fun p hp => (add_le_add hp.1 hp.2).trans_eq (two_mul x).symm,
    (measureReal_mono (s₂ := Iic x ×ˢ univ ∪ univ ×ˢ Iic x) fun p (hp : p.1 + p.2 ≤ 2*x) => ?_).trans
      ((measureReal_union_le _ _).trans_eq (by simp))⟩
  rcases le_or_gt p.1 x with h | h
  exacts [.inl ⟨h, trivial⟩, .inr ⟨trivial, show p.2 ≤ x by linarith⟩]

private lemma mo_tail_sum (μ ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (h : Measure.conv μ μ = ρ) (s d : ℝ) :
    1 - cdf ρ (s+d) ≤ 2 * (1 - cdf μ s) + (1 - cdf μ d)^2 := by
  simp only [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  rw [← h, Measure.conv, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  refine (measureReal_mono (s₂ := (Ioi s ×ˢ univ ∪ univ ×ˢ Ioi s) ∪ Ioi d ×ˢ Ioi d)
    fun p (hp : s+d < p.1+p.2) => ?_).trans ((measureReal_union_le _ _).trans <|
      (add_le_add (measureReal_union_le _ _) le_rfl).trans_eq (by simp [two_mul, sq]))
  by_cases ha : s < p.1
  · exact .inl (.inl ⟨ha, trivial⟩)
  by_cases hb : s < p.2
  · exact .inl (.inr ⟨trivial, hb⟩)
  exact .inr ⟨show d < p.1 by linarith, show d < p.2 by linarith⟩

private lemma mo_strict (μ ρ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (h : Measure.conv μ μ = ρ) (h0 : cdf μ 0 = 0) (t : ℝ) (ht : 0 ≤ t) (hd : cdf μ (t/2) < cdf μ t) :
    cdf ρ t < (cdf μ t)^2 := by
  have h1 : ∀ᵐ a ∂μ, 0 < a := by
    simp only [ae_iff, not_lt]
    exact (ofReal_cdf μ 0).symm.trans (by simp [h0])
  have hpos : 0 < (μ.prod μ).real (Ioc (t/2) t ×ˢ Ioc (t/2) t) := by
    rw [measureReal_prod_prod, ← Iic_sdiff_Iic,
      measureReal_sdiff (Iic_subset_Iic.2 (by linarith)) measurableSet_Iic]
    simp only [← cdf_eq_real]
    exact mul_pos (sub_pos.2 hd) (sub_pos.2 hd)
  rw [cdf_eq_real, cdf_eq_real, ← h, Measure.conv,
    map_measureReal_apply (by fun_prop) measurableSet_Iic, sq, ← measureReal_prod_prod]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans_lt
    ((measureReal_sdiff (Set.prod_mono Ioc_subset_Iic_self Ioc_subset_Iic_self)
      (measurableSet_Ioc.prod measurableSet_Ioc)).trans_lt (sub_lt_self _ hpos))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h1]
    with p ha hb (hp : p.1 + p.2 ≤ t)
  exact ⟨⟨show p.1 ≤ t by linarith, show p.2 ≤ t by linarith⟩, fun hh => by linarith [hh.1.1, hh.2.1]⟩

private lemma mo_decay_impossible (p : ℝ → ℝ) (a N k : ℝ) (hN : 0 ≤ N) (hk : 2 < k)
    (hp : ∀ t ≥ 0, 0 < p t) (hm : Antitone p) (hlim : Tendsto p atTop (nhds 0))
    (hd : ∀ t ≥ a, p t ≤ N * p (2*t))
    (hs : ∀ᶠ t in atTop, ∀ s d : ℝ, t = s+d → k * p t ≤ 2*p s + (p d)^2) : False := by
  obtain ⟨m, hm'⟩ := pow_unbounded_of_one_lt N (show 1 < (k+2)/4 by linarith)
  have hn := hm'.trans_le (pow_le_pow_right₀ (by linarith) (Nat.lt_two_pow_self (n := m)).le)
  obtain ⟨A, hA⟩ := eventually_atTop.1 hs
  obtain ⟨R, hRA, hR, hRa, hsmall⟩ := ((eventually_ge_atTop A).and <| (eventually_ge_atTop 1).and <|
    (eventually_ge_atTop a).and <| (hlim.mul_const (N^(m+1))).eventually_lt_const
      (show 0 * N^(m+1) < (k-2)/2 by linarith)).exists
  have hR0 : 0 < R := by linarith
  have hR2 (j : ℕ) : a ≤ 2^j * R := hRa.trans (le_mul_of_one_le_left hR0.le (one_le_pow₀ one_le_two))
  have hdy : Monotone fun j : ℕ => N^j * p (2^j * R) := monotone_nat_of_le_succ fun j => by
    rw [pow_succ, mul_assoc, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd _ (hR2 j)) (pow_nonneg hN _)
  have herr : p R ^ 2 ≤ (k-2)/2 * p (2^(m+1) * R) := by
    have h := hdy (Nat.zero_le (m+1))
    simp only [pow_zero, one_mul] at h
    linarith [mul_le_mul_of_nonneg_left h (hp R hR0.le).le,
      mul_le_mul_of_nonneg_right hsmall.le (hp (2^(m+1) * R) (by positivity)).le]
  have hi := geom_le (u := fun j : ℕ => p ((2^(m+1) - j)*R)) (c := (k+2)/4) (by linarith) (2^m)
    fun j hj => by
      have hj' : (j:ℝ) + 1 ≤ 2^m := by exact_mod_cast hj
      have hj0 := j.cast_nonneg (α := ℝ)
      have h1 := hA ((2^(m+1) - j)*R)
        (hRA.trans (le_mul_of_one_le_left hR0.le (by rw [pow_succ]; linarith)))
        ((2^(m+1) - (j+1:ℕ))*R) R (by push_cast; ring)
      have h2 := mul_le_mul_of_nonneg_left
        (hm (mul_le_mul_of_nonneg_right (sub_le_self (2^(m+1)) hj0) hR0.le))
        (show 0 ≤ (k-2)/2 by linarith)
      linarith
  have e : (2:ℝ)^(m+1) - (2^m : ℕ) = 2^m := by rw [pow_succ]; push_cast; ring
  simp only [Nat.cast_zero, sub_zero, e] at hi
  have hd' := hd _ (hR2 m)
  rw [← mul_assoc, ← pow_succ'] at hd'
  linarith [mul_lt_mul_of_pos_right hn (hp (2^(m+1) * R) (by positivity))]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157791.main) := by
  rintro ⟨μ, hprob, hzero, hrange, hpow, hclosed⟩
  set F : ℝ → ℝ := ⇑(cdf (μ 1))
  have hF1 : ∀ t, 0 ≤ t → F t < 1 := fun t ht => (hrange.subset (mem_image_of_mem _ ht)).2
  have hmono : Monotone F := monotone_cdf (μ 1)
  have hlim : Tendsto F atTop (nhds 1) := tendsto_cdf_atTop _
  obtain ⟨a, ha : 0 ≤ a, hFa : F a = 1/2⟩ := hrange.symm.subset (show (1/2:ℝ) ∈ Ico 0 1 by norm_num)
  have ha' : 0 < a := lt_of_not_ge fun h => by linarith [hzero a h]
  have hFa' : 0 < F a := by linarith
  have hF2a : 0 < F (2*a) := hFa'.trans_le (hmono (by linarith))
  have hF2a' : F (2*a) < 1 := hF1 _ (by linarith)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (mul_pos hFa' hFa') hF2a'
  have hbound : ∀ l g : ℝ, 0 < l → 0 < g → Measure.conv (μ l) (μ l) = μ g → g ≤ M*l := by
    intro l g hl hg hconv
    have := hprob l hl
    have := hprob g hg
    have hb := (mo_sum_bounds _ _ hconv a).1
    rw [hpow l hl, hpow g hg] at hb
    rw [← Real.rpow_le_rpow_left_iff_of_base_lt_one hF2a hF2a', Real.rpow_natCast_mul hF2a.le]
    refine (Real.rpow_le_rpow (pow_nonneg hF2a.le _) hM.le hl.le).trans ?_
    rwa [Real.mul_rpow hFa'.le hFa'.le]
  obtain ⟨g, hg, hconv⟩ := hclosed 1 1 one_pos one_pos
  have := hprob 1 one_pos
  have := hprob g hg
  have hg2 : 2 < g := by
    obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 ≤ t ∧ F (t/2) < F t := by
      by_contra! hh
      have hiter (n : ℕ) : F (2^n*a) ≤ F a := by
        induction n with
        | zero => simp
        | succ n ih =>
          refine le_trans ?_ ih
          simpa [pow_succ', mul_assoc] using hh (2*(2^n*a)) (by positivity)
      have := le_of_tendsto'
        (hlim.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const ha')) hiter
      linarith
    have hh := mo_strict (μ 1) (μ g) hconv (hzero 0 le_rfl) t ht ht'
    rw [hpow g hg, ← Real.rpow_two] at hh
    exact (Real.rpow_lt_rpow_left_iff_of_base_lt_one ((cdf_nonneg _ _).trans_lt ht') (hF1 t ht)).1 hh
  refine mo_decay_impossible (fun t => 1 - F t) a (M*2 : ℕ) ((g+2)/2) (by positivity) (by linarith)
    (fun t ht => sub_pos.2 (hF1 t ht)) (fun s t h => sub_le_sub_left (hmono h) 1)
    (by simpa using hlim.const_sub 1) (fun t ht => ?_) ?_
  · have ht0 : 0 ≤ t := ha.trans ht
    have hFt : 0 < F t := hFa'.trans_le (hmono ht)
    have hFtt : 0 < F (2*t) := hFt.trans_le (hmono (by linarith))
    let l := Real.logb (F t) (1/4)
    have hl : 0 < l := Real.logb_pos_of_base_lt_one hFt (hF1 t ht0) (by norm_num) (by norm_num)
    have hval : F t ^ l = 1/4 := Real.rpow_logb hFt (hF1 t ht0).ne (by norm_num)
    obtain ⟨g, hg, hconv⟩ := hclosed l l hl hl
    have := hprob l hl
    have := hprob g hg
    have hb := (mo_sum_bounds _ _ hconv t).2
    rw [hpow l hl, hpow g hg, hval] at hb
    have hh : F (2*t) ^ (M*l) ≤ 1/2 :=
      (Real.rpow_le_rpow_of_exponent_ge hFtt (cdf_le_one _ _) (hbound l g hl hg hconv)).trans
        (by linarith)
    have hh2 : F (2*t) ^ (M*2) ≤ F t := by
      rw [← Real.rpow_le_rpow_iff (pow_nonneg hFtt.le _) hFt.le hl, hval,
        ← Real.rpow_natCast_mul hFtt.le, Nat.cast_mul, mul_right_comm, Real.rpow_mul_natCast hFtt.le]
      exact (pow_le_pow_left₀ (Real.rpow_nonneg hFtt.le _) hh 2).trans_eq (by norm_num)
    have := one_add_mul_sub_le_pow (show -1 ≤ F (2*t) by linarith) (M*2)
    show 1 - F t ≤ (M*2 : ℕ) * (1 - F (2*t))
    linarith
  · have hd : HasDerivAt (fun x : ℝ => x ^ g) g 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := 1) (p := g) (.inl one_ne_zero)
    have hm : Tendsto F atTop (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, (eventually_ge_atTop 0).mono fun t ht => (hF1 t ht).ne⟩
    filter_upwards [(hd.tendsto_slope.comp hm).eventually_const_lt (show (g+2)/2 < g by linarith),
      eventually_ge_atTop 0] with t hk ht s d htd
    rw [Function.comp_apply, slope_comm, slope_def_field, Real.one_rpow,
      lt_div_iff₀ (sub_pos.2 (hF1 t ht))] at hk
    have T := mo_tail_sum (μ 1) (μ g) hconv s d
    rw [← htd, hpow g hg] at T
    exact hk.le.trans T

end
