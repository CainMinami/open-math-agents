import OMAStatements.S_arxiv_2603_19824_c2

/-!
Proof of `arxiv-2603.19824-c2`:
- Part A: Elementary convexity bounds, dominated convergence, strict monotonicity,
  endpoint limits, unique solvability of `V₁`, `V₂`, `V₃` (Conjunct 2), and the
  exact dilation relation `errZ p m x = m² * errZ p 1 (x / m²)` (Conjunct 5).
- Part B: Linear Sturm-Liouville ODE existence/uniqueness via weighted contraction,
  Prüfer angle characterization `IsNthDirichletEigenvalue q m λ ↔ θ(q, λ, 1) = m π`,
  and continuity under uniform convergence of potential antiderivatives.
- Part C: Weak-* sequential compactness in `L^p(0, 1)` (`1 < p ≤ ∞`) via
  Arzelà-Ascoli on antiderivatives, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`,
  and dyadic-secant Fatou (`eLpNorm_lim_le_liminf_eLpNorm`), yielding Parent
  Theorem 2.1 verbatim (Conjunct 1).
- Part D: Inverse-time `Φ⁻¹` construction of the `(1/m)`-anti-periodic critical
  solutions across all 5 regimes and exact `L^p` error (Conjunct 4).
- Part E: Global optimality and a.e. uniqueness for `m = 1` (Conjunct 3) via
  Picone's identity (`x > π²`) and sharp Sobolev minimization + Du Bois-Reymond
  + critical ODE uniqueness (`x < π²`).
-/

open OMA.S_arxiv_2603_19824_c2 MeasureTheory Filter Topology
open scoped ENNReal Classical

namespace LP5_2603

/-! ### Part A: Convexity, Period Integrals `V₁, V₂, V₃`, and Dilation -/

private lemma conjExp_gt_one {p : ℝ} (hp : 1 < p) : 1 < conjExp p := by
  unfold conjExp
  rw [one_lt_div (by linarith)]
  linarith

private lemma conjExp_pos {p : ℝ} (hp : 1 < p) : 0 < conjExp p :=
  (by norm_num : (0 : ℝ) < 1).trans (conjExp_gt_one hp)

private lemma two_conjExp_sub_two {p : ℝ} (hp : 1 < p) :
    2 * conjExp p - 2 = 2 / (p - 1) := by
  unfold conjExp
  have hne : p - 1 ≠ 0 := by linarith
  field_simp [hne]; ring

private lemma one_sub_rpow_bounds {q s : ℝ} (hq : 1 < q) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 - s ≤ 1 - s ^ q ∧ 1 - s ^ q ≤ q * (1 - s) := by
  constructor
  · have : s ^ q ≤ s := by
      rcases eq_or_lt_of_le hs0 with rfl | hpos
      · rw [Real.zero_rpow (by linarith)]
      · calc s ^ q ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hs1 hq.le
          _ = s := Real.rpow_one s
    linarith
  · -- Bernoulli/MVT: g(s) = q*(1-s) - (1-s^q) has g'(s) = q*(s^(q-1) - 1) ≤ 0 on [0,1] and g(1)=0
    let g : ℝ → ℝ := fun u => q * (1 - u) - (1 - u ^ q)
    have hcont : ContinuousOn g (Set.Icc s 1) :=
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub
        (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)))
    have hderiv : ∀ u ∈ Set.Ioo s 1, HasDerivAt g (q * (u ^ (q - 1) - 1)) u := by
      intro u hu
      have hpos : 0 < u := lt_of_le_of_lt hs0 hu.1
      have h1 : HasDerivAt (fun x => q * (1 - x)) (-q) u := by
        have := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
        simpa using this.const_mul q
      have h2 : HasDerivAt (fun x => 1 - x ^ q) (-(q * u ^ (q - 1))) u := by
        have := (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos.ne'))
        simpa [Pi.sub_def] using this
      have hsub := h1.sub h2
      have hval : -q - -(q * u ^ (q - 1)) = q * (u ^ (q - 1) - 1) := by ring
      rwa [hval] at hsub
    have hmono : AntitoneOn g (Set.Icc s 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc s 1) hcont
        (fun u hu => (hderiv u (by rwa [interior_Icc] at hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hderiv u hu).deriv]
          have hpos : 0 < u := lt_of_le_of_lt hs0 hu.1
          have hle1 : u ^ (q - 1) ≤ 1 := Real.rpow_le_one hpos.le hu.2.le (by linarith)
          nlinarith)
    have hge : g 1 ≤ g s := hmono ⟨le_rfl, hs1⟩ ⟨hs1, le_rfl⟩ hs1
    simp only [g, sub_self, mul_zero, Real.one_rpow] at hge
    linarith

private lemma one_sub_rpow_strict_lt {q s : ℝ} (hq : 1 < q) (hs0 : 0 < s) (hs1 : s < 1) :
    s ^ q < s ∧ 1 - s ^ q < q * (1 - s) := by
  constructor
  · calc s ^ q < s ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 hq
      _ = s := Real.rpow_one s
  · let g : ℝ → ℝ := fun u => q * (1 - u) - (1 - u ^ q)
    have hcont : ContinuousOn g (Set.Icc s 1) :=
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub
        (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)))
    have hderiv : ∀ u ∈ Set.Ioo s 1, HasDerivAt g (q * (u ^ (q - 1) - 1)) u := by
      intro u hu
      have hpos : 0 < u := lt_trans hs0 hu.1
      have h1 : HasDerivAt (fun x => q * (1 - x)) (-q) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul q
      have h2 : HasDerivAt (fun x => 1 - x ^ q) (-(q * u ^ (q - 1))) u := by
        have := (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos.ne'))
        simpa [Pi.sub_def] using this
      have hsub := h1.sub h2
      have hval : -q - -(q * u ^ (q - 1)) = q * (u ^ (q - 1) - 1) := by ring
      rwa [hval] at hsub
    have hanti : StrictAntiOn g (Set.Icc s 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc s 1) hcont
        (fun u hu => by
          rw [interior_Icc] at hu
          rw [(hderiv u hu).deriv]
          have hpos : 0 < u := lt_trans hs0 hu.1
          have hlt1 : u ^ (q - 1) < 1 := Real.rpow_lt_one hpos.le hu.2 (by linarith)
          nlinarith)
    have hgt : g 1 < g s := hanti ⟨le_rfl, hs1.le⟩ ⟨hs1.le, le_rfl⟩ hs1
    simp only [g, sub_self, mul_zero, Real.one_rpow] at hgt
    linarith

private lemma t_rpow_two_conjExp {p t : ℝ} (ht : 0 ≤ t) :
    t ^ (2 * conjExp p) = (t ^ 2) ^ conjExp p := by
  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]; norm_num

private lemma ae_Ioo_uIoc : ∀ᵐ t ∂volume.restrict (Set.uIoc (0 : ℝ) 1), t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hne : ∀ᵐ t ∂volume.restrict (Set.uIoc (0 : ℝ) 1), t ≠ (1 : ℝ) :=
    ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton (1 : ℝ)]))
  filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with t ht hne1
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  exact ⟨ht.1, lt_of_le_of_ne ht.2 hne1⟩

private lemma intervalIntegrable_inv_sqrt_one_sub :
    IntervalIntegrable (fun t : ℝ => (Real.sqrt (1 - t))⁻¹) volume 0 1 := by
  have h : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    have h0 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa using (h0.comp_sub_left 1).symm
  refine h.congr fun t ht => ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hnn : 0 ≤ 1 - t := by linarith [ht.2]
  rw [Real.rpow_neg hnn, ← Real.sqrt_eq_rpow]

private lemma integral_inv_sqrt_one_sub_sq :
    ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2))⁻¹ = Real.pi / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := Real.arcsin)
    (f' := fun t => (Real.sqrt (1 - t ^ 2))⁻¹) (by norm_num : (0 : ℝ) ≤ 1)
    Real.continuous_arcsin.continuousOn
    (fun t ht => by
      simpa only [one_div] using Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2]))
    (intervalIntegrable_inv_sqrt_one_sub.mono_fun'
      (((measurable_const.sub (measurable_id.pow_const 2)).sqrt.inv).aestronglyMeasurable)
      (by
        filter_upwards [ae_Ioo_uIoc] with t ht
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        refine inv_anti₀ (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])) ?_
        exact Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])))
  simpa [Real.arcsin_one, Real.arcsin_zero] using h

private lemma integral_inv_sqrt_one_sub_sq_nonneg {f : ℝ → ℝ}
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ (Real.sqrt (1 - t))⁻¹)
    (hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1))) :
    IntervalIntegrable f volume 0 1 := by
  refine intervalIntegrable_inv_sqrt_one_sub.mono_fun' ?_ ?_
  · rwa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  · filter_upwards [ae_Ioo_uIoc] with t hmem
    rw [Real.norm_of_nonneg (hbound t hmem).1]
    exact (hbound t hmem).2

-- Generalized period integral family: J(q, s, t) = (√((1 - t^2) + s * (1 - t^(2q))))⁻¹
-- Covers V1 (s > 0), V2 (-1/q < s < 0), and I0 (s = 0)!
private lemma rad_pos_V12 {q s t : ℝ} (hq : 1 < q) (hs : -1 / q < s) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < (1 - t ^ 2) + s * (1 - t ^ (2 * q)) ∧
    min 1 (1 + s * q) * (1 - t) ≤ (1 - t ^ 2) + s * (1 - t ^ (2 * q)) := by
  have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_1 : t ^ 2 < 1 := by nlinarith
  have hpow : t ^ (2 * q) = (t ^ 2) ^ q := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0]; norm_num
  rw [hpow]
  have ⟨hlo, hhi⟩ := one_sub_rpow_bounds hq ht2_0 ht2_1.le
  have h1mt : 1 - t ≤ 1 - t ^ 2 := by nlinarith
  have h1mq : 0 < min 1 (1 + s * q) := by
    rw [lt_min_iff]; refine ⟨by norm_num, ?_⟩
    have : -1 < s * q := by
      have := mul_lt_mul_of_pos_right hs (by linarith : 0 < q)
      field_simp at this; linarith
    linarith
  by_cases hsn : 0 ≤ s
  · have hge : 1 - t ^ 2 ≤ (1 - t ^ 2) + s * (1 - (t ^ 2) ^ q) := by
      have : 0 ≤ 1 - (t ^ 2) ^ q := by linarith
      nlinarith
    have hmin : min 1 (1 + s * q) ≤ 1 := min_le_left _ _
    exact ⟨by linarith, by nlinarith⟩
  · push Not at hsn
    have hge : (1 + s * q) * (1 - t ^ 2) ≤ (1 - t ^ 2) + s * (1 - (t ^ 2) ^ q) := by nlinarith
    have hmin : min 1 (1 + s * q) ≤ 1 + s * q := min_le_right _ _
    have hpos_m : 0 < 1 + s * q := by
      have := mul_lt_mul_of_pos_right hs (by linarith : 0 < q)
      field_simp at this; linarith
    exact ⟨by nlinarith, by nlinarith⟩

private lemma V12_integrable {q s : ℝ} (hq : 1 < q) (hs : -1 / q < s) :
    IntervalIntegrable (fun t : ℝ => (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹)
      volume 0 1 := by
  let c := min 1 (1 + s * q)
  have hc_pos : 0 < c := by
    rw [lt_min_iff]; refine ⟨by norm_num, ?_⟩
    have := mul_lt_mul_of_pos_right hs (by linarith : 0 < q)
    field_simp at this; linarith
  have hdom : IntervalIntegrable (fun t : ℝ => (Real.sqrt c)⁻¹ * (Real.sqrt (1 - t))⁻¹) volume 0 1 :=
    intervalIntegrable_inv_sqrt_one_sub.const_mul _
  refine hdom.mono_fun' ?_ ?_
  · exact (((measurable_const.sub (measurable_id.pow_const 2)).add
      (measurable_const.mul (measurable_const.sub
        (measurable_id.pow_const (2 * q))))).sqrt.inv).aestronglyMeasurable
  · filter_upwards [ae_Ioo_uIoc] with t ht
    have ⟨_, hge⟩ := rad_pos_V12 hq hs ht.1.le ht.2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_inv,
        ← Real.sqrt_mul hc_pos.le]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc_pos (by linarith [ht.2])))
      (Real.sqrt_le_sqrt hge)

-- Continuity of s ↦ ∫₀¹ (√((1-t^2) + s*(1-t^(2q))))⁻¹ on (-1/q, ∞)
private lemma V12_continuousOn {q : ℝ} (hq : 1 < q) :
    ContinuousOn (fun s => ∫ t in (0 : ℝ)..1,
      (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹) (Set.Ioi (-1 / q)) := by
  intro s0 hs0
  have hmid : -1 / q < s0 := hs0
  let lo := (-1 / q + s0) / 2
  have hlo_gt : -1 / q < lo := by dsimp [lo]; linarith
  have hlo_lt : lo < s0 := by dsimp [lo]; linarith
  let c := min 1 (1 + lo * q)
  have hc_pos : 0 < c := by
    rw [lt_min_iff]; refine ⟨by norm_num, ?_⟩
    have := mul_lt_mul_of_pos_right hlo_gt (by linarith : 0 < q)
    field_simp at this; linarith
  have hcontAt : ContinuousAt (fun s => ∫ t in (0 : ℝ)..1,
      (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹) s0 := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun t => (Real.sqrt c)⁻¹ * (Real.sqrt (1 - t))⁻¹) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun s =>
        (((measurable_const.sub (measurable_id.pow_const 2)).add
          (measurable_const.mul (measurable_const.sub
            (measurable_id.pow_const (2 * q))))).sqrt.inv).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds hlo_lt] with s hs
      filter_upwards [ae_iff.mpr (by simp [measure_singleton (1 : ℝ)] : volume {t : ℝ | ¬ t ≠ 1} = 0)] with t hne ht_mem
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht_mem
        exact ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 hne⟩
      have hge1 : (1 - t ^ 2) + lo * (1 - t ^ (2 * q)) ≤ (1 - t ^ 2) + s * (1 - t ^ (2 * q)) := by
        have htq : t ^ (2 * q) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by linarith)
        nlinarith [hs.out]
      have hge2 := (rad_pos_V12 hq hlo_gt ht.1.le ht.2).2
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_inv,
          ← Real.sqrt_mul hc_pos.le]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc_pos (by linarith [ht.2])))
        (Real.sqrt_le_sqrt (hge2.trans hge1))
    · exact intervalIntegrable_inv_sqrt_one_sub.const_mul _
    · filter_upwards [ae_iff.mpr (by simp [measure_singleton (1 : ℝ)] : volume {t : ℝ | ¬ t ≠ 1} = 0)] with t hne ht_mem
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht_mem
        exact ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 hne⟩
      have hpos := (rad_pos_V12 hq hmid ht.1.le ht.2).1
      exact (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).sqrt.inv₀
        (Real.sqrt_ne_zero'.mpr hpos)
  exact hcontAt.continuousWithinAt

private lemma V12_strictAntiOn {q : ℝ} (hq : 1 < q) :
    StrictAntiOn (fun s => ∫ t in (0 : ℝ)..1,
      (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹) (Set.Ioi (-1 / q)) := by
  intro s1 hs1 s2 hs2 hlt
  have h1 := V12_integrable hq hs1
  have h2 := V12_integrable hq hs2
  have hs0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hs12 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsub1 : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hs0, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl hs12
  have hsub2 : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hs12, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc hs0 le_rfl
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (h2.mono_set hsub1) (h2.mono_set hsub2),
      ← intervalIntegral.integral_add_adjacent_intervals (h1.mono_set hsub1) (h1.mono_set hsub2)]
  have hcont : ∀ s ∈ Set.Ioi (-1 / q), ContinuousOn (fun t : ℝ =>
      (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹) (Set.Icc 0 (1 / 2)) := by
    intro s hs t ht
    have hpos := (rad_pos_V12 hq hs ht.1 (by linarith [ht.2])).1
    exact (((continuousAt_const.sub (continuousAt_id.pow 2)).add
      (continuousAt_const.mul (continuousAt_const.sub
        (continuousAt_id.rpow_const (Or.inr (by linarith)))))).sqrt.inv₀
        (Real.sqrt_ne_zero'.mpr hpos)).continuousWithinAt
  have hlt_left : (∫ t in (0 : ℝ)..(1 / 2), (Real.sqrt ((1 - t ^ 2) + s2 * (1 - t ^ (2 * q))))⁻¹) <
      ∫ t in (0 : ℝ)..(1 / 2), (Real.sqrt ((1 - t ^ 2) + s1 * (1 - t ^ (2 * q))))⁻¹ := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (0 : ℝ) < 1 / 2) (hcont s2 hs2) (hcont s1 hs1) ?_ ?_
    · intro t ht
      have htq : t ^ (2 * q) ≤ 1 := Real.rpow_le_one ht.1.le (by linarith [ht.2]) (by linarith)
      have hpos := (rad_pos_V12 hq hs1 ht.1.le (by linarith [ht.2])).1
      exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by nlinarith))
    · refine ⟨(1 : ℝ) / 4, by constructor <;> norm_num, ?_⟩
      have htq : ((1 : ℝ) / 4) ^ (2 * q) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
      have hpos1 := (rad_pos_V12 hq hs1 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).1
      exact inv_strictAnti₀ (Real.sqrt_pos.mpr hpos1) (Real.sqrt_lt_sqrt hpos1.le (by nlinarith))
  have hle_right : (∫ t in (1 / 2 : ℝ)..1, (Real.sqrt ((1 - t ^ 2) + s2 * (1 - t ^ (2 * q))))⁻¹) ≤
      ∫ t in (1 / 2 : ℝ)..1, (Real.sqrt ((1 - t ^ 2) + s1 * (1 - t ^ (2 * q))))⁻¹ := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hs12 (h2.mono_set hsub2) (h1.mono_set hsub2) ?_
    intro t ht
    have htq : t ^ (2 * q) ≤ 1 := Real.rpow_le_one (by linarith [ht.1]) ht.2.le (by linarith)
    have hpos := (rad_pos_V12 hq hs1 (by linarith [ht.1]) ht.2).1
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by nlinarith))
  linarith

private lemma V12_tendsto_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (fun s => ∫ t in (0 : ℝ)..1,
      (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun s => (Real.sqrt s)⁻¹ * (Real.pi / 2)) ?_ ?_ ?_
  · simpa using (Real.tendsto_sqrt_atTop.inv_tendsto_atTop).mul_const (Real.pi / 2)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
    exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ =>
      inv_nonneg.mpr (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [← integral_inv_sqrt_one_sub_sq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (V12_integrable hq (by linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (by linarith : 0 < q)]))
      (by
        have hbase : IntervalIntegrable (fun t : ℝ => (Real.sqrt (1 - t ^ 2))⁻¹) volume 0 1 := by
          refine intervalIntegrable_inv_sqrt_one_sub.mono_fun'
            (((measurable_const.sub (measurable_id.pow_const 2)).sqrt.inv).aestronglyMeasurable) ?_
          filter_upwards [ae_Ioo_uIoc] with t ht
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          exact inv_anti₀ (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2]))
            (Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2]))
        exact hbase.const_mul _) ?_
    intro t ht
    have hpow : 1 - t ^ 2 ≤ 1 - t ^ (2 * q) := by
      have h1 := (one_sub_rpow_bounds hq (sq_nonneg t) (by nlinarith [ht.1, ht.2])).1
      have h2 : (t ^ 2) ^ q = t ^ (2 * q) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le]; norm_num
      linarith
    rw [← mul_inv, ← Real.sqrt_mul hs.le]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hs (by nlinarith [ht.1, ht.2])))
      (Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2]))

private lemma V12_tendsto_neg_inv_q {q : ℝ} (hq : 1 < q) :
    Tendsto (fun s => ∫ t in (0 : ℝ)..1,
      (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹) (𝓝[>] (-1 / q)) atTop := by
  -- At s = -1/q, Taylor bound: (1-t^2) - (1/q)(1-t^(2q)) ≤ 2*q*(1-t)^2 on [0,1]!
  have htaylor : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t ^ 2) - (1 / q) * (1 - t ^ (2 * q)) ≤ 4 * q * (1 - t) ^ 2 := by
    intro t ht
    let u := t ^ 2
    have hu0 : 0 ≤ u := sq_nonneg t
    have hu1 : u ≤ 1 := by nlinarith [ht.1, ht.2]
    have hpow : t ^ (2 * q) = u ^ q := by
      dsimp [u]; rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1]; norm_num
    rw [hpow]
    -- Show h(u) = (1 - u) - (1/q)(1 - u^q) ≤ q * (1 - u)^2 via h(1) = 0, h'(u) = u^(q-1) - 1 ≥ -q(1-u)
    have hkey : (1 - u) - (1 / q) * (1 - u ^ q) ≤ q * (1 - u) ^ 2 := by
      let g : ℝ → ℝ := fun v => q * (1 - v) ^ 2 - ((1 - v) - (1 / q) * (1 - v ^ q))
      have hcont : ContinuousOn g (Set.Icc u 1) :=
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).sub
          ((continuousOn_const.sub continuousOn_id).sub
            (continuousOn_const.mul (continuousOn_const.sub
              (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))))))
      have hderiv : ∀ v ∈ Set.Ioo u 1, HasDerivAt g (-2 * q * (1 - v) + (1 - v ^ (q - 1))) v := by
        intro v hv
        have hpos : 0 < v := lt_of_le_of_lt hu0 hv.1
        have h1 : HasDerivAt (fun x => q * (1 - x) ^ 2) (-2 * q * (1 - v)) v := by
          have := ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).pow 2
          simpa [mul_comm, mul_left_comm, mul_assoc] using this.const_mul q
        have h2 : HasDerivAt (fun x => 1 - x) (-1) v := by
          simpa [Pi.sub_def] using (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)
        have h3 : HasDerivAt (fun x => (1 / q) * (1 - x ^ q)) (-(v ^ (q - 1))) v := by
          have := (hasDerivAt_const v (1 : ℝ)).sub (Real.hasDerivAt_rpow_const (p := q) (Or.inl hpos.ne'))
          have hm := this.const_mul (1 / q)
          have hdv : (1 / q) * (0 - q * v ^ (q - 1)) = -(v ^ (q - 1)) := by
            rw [zero_sub]; field_simp [show q ≠ 0 by linarith]
          rw [hdv] at hm; exact hm
        have hsub := h1.sub (h2.sub h3)
        have hval : -2 * q * (1 - v) - (-1 - -(v ^ (q - 1))) = -2 * q * (1 - v) + (1 - v ^ (q - 1)) := by ring
        rwa [hval] at hsub
      have hanti : AntitoneOn g (Set.Icc u 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc u 1) hcont
          (fun v hv => (hderiv v (by rwa [interior_Icc] at hv)).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            rw [interior_Icc] at hv
            rw [(hderiv v hv).deriv]
            have hpos : 0 < v := lt_of_le_of_lt hu0 hv.1
            have hq_bd : 1 - v ^ (q - 1) ≤ max 1 (q - 1) * (1 - v) := by
              by_cases hq2 : 2 ≤ q
              · rcases eq_or_lt_of_le hq2 with rfl | hq2_lt
                · norm_num
                · have := (one_sub_rpow_bounds (by linarith : 1 < q - 1) hpos.le hv.2.le).2
                  have hm : max 1 (q - 1) = q - 1 := max_eq_right (by linarith)
                  rw [hm]; exact this
              · push Not at hq2
                have hv_le : v ≤ v ^ (q - 1) := by
                  calc v = v ^ (1 : ℝ) := (Real.rpow_one v).symm
                    _ ≤ v ^ (q - 1) := Real.rpow_le_rpow_of_exponent_ge hpos hv.2.le (by linarith)
                have hm : max 1 (q - 1) = 1 := max_eq_left (by linarith)
                rw [hm]; linarith
            have hm_le : max 1 (q - 1) ≤ 2 * q := max_le (by linarith) (by linarith)
            nlinarith [hv.2])
      have := hanti ⟨le_rfl, hu1⟩ ⟨hu1, le_rfl⟩ hu1
      simp only [g, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.one_rpow] at this
      linarith
    have h1mu : 1 - u ≤ 2 * (1 - t) := by dsimp [u]; nlinarith [ht.1, ht.2]
    have h1mu_nn : 0 ≤ 1 - u := by linarith
    have hsq : (1 - u) ^ 2 ≤ 4 * (1 - t) ^ 2 := by nlinarith
    have hq_nn : 0 ≤ q := by linarith
    calc (1 - u) - 1 / q * (1 - u ^ q) ≤ q * (1 - u) ^ 2 := hkey
      _ ≤ q * (4 * (1 - t) ^ 2) := mul_le_mul_of_nonneg_left hsq hq_nn
      _ = 4 * q * (1 - t) ^ 2 := by ring
  rw [Filter.tendsto_atTop]
  intro M
  let C := 2 * Real.sqrt q
  have hC_pos : 0 < C := by positivity
  let δ := min (1 / 2 : ℝ) (Real.exp (-(2 * C * (max M 0 + 1))))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hlog_ge : 2 * C * (max M 0 + 1) ≤ -Real.log δ := by
    have hle : δ ≤ Real.exp (-(2 * C * (max M 0 + 1))) := min_le_right _ _
    have := Real.log_le_log hδ_pos hle
    rw [Real.log_exp] at this; linarith
  -- Choose ε > 0 so that on [0, 1 - δ], ε * (1 - t^(2q)) ≤ 4*q*(1-t)^2
  let ε := 4 * q * δ ^ 2
  have hε_pos : 0 < ε := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show -1 / q < -1 / q + ε by linarith)] with s hs
  have hs_gt : -1 / q < s := hs.1
  have hs_lt : s < -1 / q + ε := hs.2
  have hlow : (∫ t in (0 : ℝ)..(1 - δ), (Real.sqrt (8 * q * (1 - t) ^ 2))⁻¹) ≤
      ∫ t in (0 : ℝ)..1, (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹ := by
    have hsplit : (∫ t in (0 : ℝ)..(1 - δ), (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹) ≤
        ∫ t in (0 : ℝ)..1, (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹ := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := 1 - δ) (c := 1)
        ((V12_integrable hq hs_gt).mono_set (by
          rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - δ), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc le_rfl (by linarith)))
        ((V12_integrable hq hs_gt).mono_set (by
          rw [Set.uIcc_of_le (by linarith : (1 - δ : ℝ) ≤ 1), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc (by linarith) le_rfl))
      have : 0 ≤ ∫ t in (1 - δ)..1, (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * q))))⁻¹ :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
      linarith
    refine le_trans ?_ hsplit
    refine intervalIntegral.integral_mono_on (by linarith) ?_
      ((V12_integrable hq hs_gt).mono_set (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (by linarith))) ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      intro t ht
      refine ((continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2)).sqrt.inv₀ ?_).continuousWithinAt
      exact Real.sqrt_ne_zero'.mpr (by dsimp; exact mul_pos (mul_pos (by norm_num) (by linarith)) (sq_pos_of_pos (by linarith [ht.2])))
    · intro t ht
      have ht1 : t < 1 := by linarith [ht.2]
      have hpos := (rad_pos_V12 hq hs_gt ht.1 ht1).1
      refine inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt ?_)
      have ht_bd := htaylor t ⟨ht.1, ht1.le⟩
      have htq_le : 1 - t ^ (2 * q) ≤ 1 := by
        have := Real.rpow_nonneg ht.1 (2 * q); linarith
      have hd_le : δ ≤ 1 - t := by linarith [ht.2]
      have hε_bd : (s + 1 / q) * (1 - t ^ (2 * q)) ≤ 4 * q * (1 - t) ^ 2 := by
        have hs1 : s + 1 / q ≤ ε := by linarith [show 1 / q = -(-1 / q) by ring]
        have hnn : 0 ≤ 1 - t ^ (2 * q) := by
          have := Real.rpow_le_one ht.1 ht1.le (by linarith : 0 ≤ 2 * q); linarith
        have h1 : (s + 1 / q) * (1 - t ^ (2 * q)) ≤ ε := by nlinarith
        have hsq : δ ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
        dsimp [ε] at h1; nlinarith
      nlinarith
  have heval : (∫ t in (0 : ℝ)..(1 - δ), (Real.sqrt (8 * q * (1 - t) ^ 2))⁻¹) =
      (Real.sqrt (8 * q))⁻¹ * (-Real.log δ) := by
    have hcongr : ∫ t in (0 : ℝ)..(1 - δ), (Real.sqrt (8 * q * (1 - t) ^ 2))⁻¹ =
        (Real.sqrt (8 * q))⁻¹ * ∫ t in (0 : ℝ)..(1 - δ), (1 - t)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith [ht.2]), mul_inv]
    rw [hcongr]
    have hlog := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t => -Real.log (1 - t)) (f' := fun t => (1 - t)⁻¹) (by linarith : (0 : ℝ) ≤ 1 - δ)
      (fun t ht => ((Real.continuousAt_log (by dsimp; linarith [ht.2])).comp
        (continuousAt_const.sub continuousAt_id)).neg.continuousWithinAt)
      (fun t ht => by
        have hd := (Real.hasDerivAt_log (show 1 - t ≠ 0 by linarith [ht.2])).comp t
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
        have hneg := hd.neg
        have hv : -((1 - t)⁻¹ * (0 - 1)) = (1 - t)⁻¹ := by ring
        rwa [hv] at hneg)
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by linarith)]
        intro t ht
        exact ((continuousAt_const.sub continuousAt_id).inv₀ (by dsimp; linarith [ht.2])).continuousWithinAt))
    simp only [sub_sub_cancel, sub_zero, Real.log_one, neg_zero, sub_zero] at hlog
    rw [hlog]
  rw [heval] at hlow
  have hsqrt8 : Real.sqrt (8 * q) ≤ 2 * C := by
    dsimp [C]
    rw [show 2 * (2 * Real.sqrt q) = Real.sqrt (16 * q) by
      rw [Real.sqrt_mul (by norm_num)]; norm_num; ring]
    exact Real.sqrt_le_sqrt (by linarith)
  have hstep : max M 0 + 1 ≤ (Real.sqrt (8 * q))⁻¹ * (-Real.log δ) := by
    have h1 : (2 * C)⁻¹ ≤ (Real.sqrt (8 * q))⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt8
    have h2 : (2 * C)⁻¹ * (2 * C * (max M 0 + 1)) = max M 0 + 1 := by field_simp
    have h3 : (2 * C)⁻¹ * (2 * C * (max M 0 + 1)) ≤ (Real.sqrt (8 * q))⁻¹ * (-Real.log δ) :=
      mul_le_mul h1 hlog_ge (by positivity) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    linarith
  have := le_max_left M 0
  linarith

-- For V3: K(q, ν, t) = (√(ν * (1 - t^(2q)) - (1 - t^2)))⁻¹ for ν > 1!
private lemma rad_pos_V3 {q ν t : ℝ} (hq : 1 < q) (hν : 1 < ν) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < ν * (1 - t ^ (2 * q)) - (1 - t ^ 2) ∧
    (ν - 1) * (1 - t) ≤ ν * (1 - t ^ (2 * q)) - (1 - t ^ 2) := by
  have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_1 : t ^ 2 < 1 := by nlinarith
  have hpow : t ^ (2 * q) = (t ^ 2) ^ q := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0]; norm_num
  rw [hpow]
  have hlo := (one_sub_rpow_bounds hq ht2_0 ht2_1.le).1
  have h1mt : 1 - t ≤ 1 - t ^ 2 := by nlinarith
  have hge : (ν - 1) * (1 - t ^ 2) ≤ ν * (1 - (t ^ 2) ^ q) - (1 - t ^ 2) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma V3_integrable {q ν : ℝ} (hq : 1 < q) (hν : 1 < ν) :
    IntervalIntegrable (fun t : ℝ => (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹)
      volume 0 1 := by
  have hdom : IntervalIntegrable (fun t : ℝ => (Real.sqrt (ν - 1))⁻¹ * (Real.sqrt (1 - t))⁻¹) volume 0 1 :=
    intervalIntegrable_inv_sqrt_one_sub.const_mul _
  refine hdom.mono_fun' ?_ ?_
  · exact (((measurable_const.mul (measurable_const.sub
      (measurable_id.pow_const (2 * q)))).sub
      (measurable_const.sub (measurable_id.pow_const 2))).sqrt.inv).aestronglyMeasurable
  · filter_upwards [ae_Ioo_uIoc] with t ht
    have ⟨_, hge⟩ := rad_pos_V3 hq hν ht.1.le ht.2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_inv,
        ← Real.sqrt_mul (by linarith : 0 ≤ ν - 1)]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith [ht.2])))
      (Real.sqrt_le_sqrt hge)

private lemma V3_continuousOn {q : ℝ} (hq : 1 < q) :
    ContinuousOn (fun ν => ∫ t in (0 : ℝ)..1,
      (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) (Set.Ioi 1) := by
  intro ν0 hν0
  let lo := (1 + ν0) / 2
  have hlo_gt : 1 < lo := by dsimp [lo]; linarith [hν0.out]
  have hlo_lt : lo < ν0 := by dsimp [lo]; linarith [hν0.out]
  have hcontAt : ContinuousAt (fun ν => ∫ t in (0 : ℝ)..1,
      (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) ν0 := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun t => (Real.sqrt (lo - 1))⁻¹ * (Real.sqrt (1 - t))⁻¹) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun ν =>
        (((measurable_const.mul (measurable_const.sub
          (measurable_id.pow_const (2 * q)))).sub
          (measurable_const.sub (measurable_id.pow_const 2))).sqrt.inv).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds hlo_lt] with ν hν
      filter_upwards [ae_iff.mpr (by simp [measure_singleton (1 : ℝ)] : volume {t : ℝ | ¬ t ≠ 1} = 0)] with t hne ht_mem
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht_mem
        exact ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 hne⟩
      have hge1 : lo * (1 - t ^ (2 * q)) - (1 - t ^ 2) ≤ ν * (1 - t ^ (2 * q)) - (1 - t ^ 2) := by
        have htq : t ^ (2 * q) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by linarith)
        nlinarith [hν.out]
      have hge2 := (rad_pos_V3 hq hlo_gt ht.1.le ht.2).2
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_inv,
          ← Real.sqrt_mul (by linarith : 0 ≤ lo - 1)]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith [ht.2])))
        (Real.sqrt_le_sqrt (hge2.trans hge1))
    · exact intervalIntegrable_inv_sqrt_one_sub.const_mul _
    · filter_upwards [ae_iff.mpr (by simp [measure_singleton (1 : ℝ)] : volume {t : ℝ | ¬ t ≠ 1} = 0)] with t hne ht_mem
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht_mem
        exact ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 hne⟩
      have hpos := (rad_pos_V3 hq hν0 ht.1.le ht.2).1
      exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).sqrt.inv₀
        (Real.sqrt_ne_zero'.mpr hpos)
  exact hcontAt.continuousWithinAt

private lemma V3_strictAntiOn {q : ℝ} (hq : 1 < q) :
    StrictAntiOn (fun ν => ∫ t in (0 : ℝ)..1,
      (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) (Set.Ioi 1) := by
  intro ν1 hν1 ν2 hν2 hlt
  have h1 := V3_integrable hq hν1
  have h2 := V3_integrable hq hν2
  have hsub1 : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by norm_num)
  have hsub2 : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (by norm_num) le_rfl
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (h2.mono_set hsub1) (h2.mono_set hsub2),
      ← intervalIntegral.integral_add_adjacent_intervals (h1.mono_set hsub1) (h1.mono_set hsub2)]
  have hcont : ∀ ν ∈ Set.Ioi (1 : ℝ), ContinuousOn (fun t : ℝ =>
      (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) (Set.Icc 0 (1 / 2)) := by
    intro ν hν t ht
    have hpos := (rad_pos_V3 hq hν ht.1 (by linarith [ht.2])).1
    exact (((continuousAt_const.mul (continuousAt_const.sub
      (continuousAt_id.rpow_const (Or.inr (by linarith))))).sub
      (continuousAt_const.sub (continuousAt_id.pow 2))).sqrt.inv₀
      (Real.sqrt_ne_zero'.mpr hpos)).continuousWithinAt
  have hlt_left : (∫ t in (0 : ℝ)..(1 / 2), (Real.sqrt (ν2 * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) <
      ∫ t in (0 : ℝ)..(1 / 2), (Real.sqrt (ν1 * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹ := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (0 : ℝ) < 1 / 2) (hcont ν2 hν2) (hcont ν1 hν1) ?_ ?_
    · intro t ht
      have htq : t ^ (2 * q) ≤ 1 := Real.rpow_le_one ht.1.le (by linarith [ht.2]) (by linarith)
      have hpos := (rad_pos_V3 hq hν1 ht.1.le (by linarith [ht.2])).1
      exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by nlinarith))
    · refine ⟨(1 : ℝ) / 4, by constructor <;> norm_num, ?_⟩
      have htq : ((1 : ℝ) / 4) ^ (2 * q) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
      have hpos1 := (rad_pos_V3 hq hν1 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).1
      exact inv_strictAnti₀ (Real.sqrt_pos.mpr hpos1) (Real.sqrt_lt_sqrt hpos1.le (by nlinarith))
  have hle_right : (∫ t in (1 / 2 : ℝ)..1, (Real.sqrt (ν2 * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) ≤
      ∫ t in (1 / 2 : ℝ)..1, (Real.sqrt (ν1 * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹ := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (h2.mono_set hsub2) (h1.mono_set hsub2) ?_
    intro t ht
    have htq : t ^ (2 * q) ≤ 1 := Real.rpow_le_one (by linarith [ht.1]) ht.2.le (by linarith)
    have hpos := (rad_pos_V3 hq hν1 (by linarith [ht.1]) ht.2).1
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by nlinarith))
  linarith

private lemma V3_tendsto_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (fun ν => ∫ t in (0 : ℝ)..1,
      (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun ν => (Real.sqrt (ν - 1))⁻¹ * (Real.pi / 2)) ?_ ?_ ?_
  · have hsub : Tendsto (fun ν : ℝ => ν - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) tendsto_id
    simpa using (Real.tendsto_sqrt_atTop.comp hsub).inv_tendsto_atTop.mul_const (Real.pi / 2)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with ν _
    exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with ν hν
    rw [← integral_inv_sqrt_one_sub_sq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (V3_integrable hq hν)
      ((intervalIntegrable_inv_sqrt_one_sub.mono_fun'
        (((measurable_const.sub (measurable_id.pow_const 2)).sqrt.inv).aestronglyMeasurable)
        (by
          filter_upwards [ae_Ioo_uIoc] with t ht
          dsimp only [Pi.inv_apply, Pi.sub_apply, id_eq]
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          exact inv_anti₀ (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2]))
            (Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])))).const_mul _) ?_
    intro t ht
    have hpow : 1 - t ^ 2 ≤ 1 - t ^ (2 * q) := by
      have h1 := (one_sub_rpow_bounds hq (sq_nonneg t) (by nlinarith [ht.1, ht.2])).1
      have h2 : (t ^ 2) ^ q = t ^ (2 * q) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le]; norm_num
      linarith
    rw [← mul_inv, ← Real.sqrt_mul (by linarith : 0 ≤ ν - 1)]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (by linarith) (by nlinarith [ht.1, ht.2])))
      (Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2]))

private lemma V3_tendsto_one {q : ℝ} (hq : 1 < q) :
    Tendsto (fun ν => ∫ t in (0 : ℝ)..1,
      (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) (𝓝[>] 1) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let δ := min (1 / 4 : ℝ) (Real.exp (-(2 * max M 0 + 2)) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlog_ge : 2 * max M 0 + 2 ≤ Real.log ((1 / 2) / δ) := by
    have hle : δ ≤ Real.exp (-(2 * max M 0 + 2)) / 2 := min_le_right _ _
    have h2 : Real.exp (2 * max M 0 + 2) ≤ (1 / 2) / δ := by
      rw [le_div_iff₀ hδ_pos]
      have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (2 * max M 0 + 2)).le
      rw [mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      linarith
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  let ε := (Real.sqrt 2 - 1) ^ 2 * δ ^ 2
  have hε_pos : 0 < ε := by
    have : 1 < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    positivity
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + ε by linarith)] with ν hν
  have hsplit : (∫ t in δ..(1 / 2 : ℝ), (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) ≤
      ∫ t in (0 : ℝ)..1, (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹ := by
    have hi := V3_integrable hq hν.1
    have hI01 : (∫ t in (0 : ℝ)..δ, (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) +
        (∫ t in δ..(1 / 2 : ℝ), (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) +
        (∫ t in (1 / 2 : ℝ)..1, (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) =
        ∫ t in (0 : ℝ)..1, (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹ := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (by rw [Set.uIcc_of_le hδ_pos.le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by linarith)))
        (hi.mono_set (by rw [Set.uIcc_of_le hδ_lt.le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc hδ_pos.le (by norm_num))),
        intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by norm_num)))
        (hi.mono_set (by rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (by norm_num) le_rfl))]
    rw [← hI01]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..δ, (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹ :=
      intervalIntegral.integral_nonneg hδ_pos.le fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
    have h2 : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹ :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
    linarith
  have hlow : (∫ t in δ..(1 / 2 : ℝ), (Real.sqrt 2 * t)⁻¹) ≤
      ∫ t in δ..(1 / 2 : ℝ), (Real.sqrt (ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹ := by
    refine intervalIntegral.integral_mono_on hδ_lt.le ?_
      ((V3_integrable hq hν.1).mono_set (by
        rw [Set.uIcc_of_le hδ_lt.le, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc hδ_pos.le (by norm_num))) ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hδ_lt.le]
      intro t ht
      exact (continuousAt_const.mul continuousAt_id).inv₀ (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (lt_of_lt_of_le hδ_pos ht.1).ne') |>.continuousWithinAt
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
      have hpos := (rad_pos_V3 hq hν.1 ht_pos.le (by linarith [ht.2])).1
      refine inv_anti₀ (Real.sqrt_pos.mpr hpos) ?_
      rw [show Real.sqrt 2 * t = Real.sqrt (2 * t ^ 2) by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ht_pos.le]]
      refine Real.sqrt_le_sqrt ?_
      have h1 : ν - 1 ≤ ε := by linarith [hν.2]
      have h2 : ε ≤ δ ^ 2 := by
        dsimp [ε]
        have : Real.sqrt 2 - 1 ≤ 1 := by
          have : Real.sqrt 2 ≤ 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        have hnn : 0 ≤ Real.sqrt 2 - 1 := by
          have : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        have hsq : (Real.sqrt 2 - 1) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg δ]
      have htq_nn : 0 ≤ t ^ (2 * q) := Real.rpow_nonneg ht_pos.le _
      have htq_le : 1 - t ^ (2 * q) ≤ 1 := by linarith
      have hd_le : δ ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
      have hterm1 : (ν - 1) * (1 - t ^ (2 * q)) ≤ t ^ 2 := by
        have hν_nn : 0 ≤ ν - 1 := by linarith [hν.1]
        have h1t_nn : 0 ≤ 1 - t ^ (2 * q) := by linarith [Real.rpow_le_one ht_pos.le (by linarith [ht.2]) (by linarith : 0 ≤ 2 * q)]
        calc (ν - 1) * (1 - t ^ (2 * q)) ≤ (ν - 1) * 1 := mul_le_mul_of_nonneg_left htq_le hν_nn
          _ = ν - 1 := mul_one _
          _ ≤ ε := h1
          _ ≤ δ ^ 2 := h2
          _ ≤ t ^ 2 := hd_le
      have hterm2 : 1 - t ^ (2 * q) ≤ 1 := htq_le
      calc ν * (1 - t ^ (2 * q)) - (1 - t ^ 2)
          = (ν - 1) * (1 - t ^ (2 * q)) + (1 - t ^ (2 * q)) - 1 + t ^ 2 := by ring
        _ ≤ t ^ 2 + 1 - 1 + t ^ 2 := by linarith
        _ = 2 * t ^ 2 := by ring
  have heval : (∫ t in δ..(1 / 2 : ℝ), (Real.sqrt 2 * t)⁻¹) = (Real.sqrt 2)⁻¹ * Real.log ((1 / 2) / δ) := by
    simp_rw [mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ_pos (by norm_num)]
  have : (Real.sqrt 2)⁻¹ * (2 * max M 0 + 2) ≤ (Real.sqrt 2)⁻¹ * Real.log ((1 / 2) / δ) :=
    mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hinv_ge : (1 : ℝ) / 2 ≤ (Real.sqrt 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsqrt2_le
  have hM_le : M ≤ (Real.sqrt 2)⁻¹ * (2 * max M 0 + 2) := by
    have h1 := le_max_left M 0
    have h2 := le_max_right M 0
    nlinarith
  linarith [hsplit, hlow, heval.symm ▸ this]

-- Conjunct 2: unique solvability of V1, V2, V3!
private lemma V2_existsUnique {p m x : ℝ} (hp : 1 < p) (hm : 0 < m)
    (hx : x > m ^ 2 * Real.pi ^ 2) :
    ∃! α : ℝ, α ∈ Set.Ioo 0 (x ^ ((p - 1) / 2)) ∧ V2 p x α = Real.sqrt x / (2 * m) := by
  have hx_pos : 0 < x := lt_trans (by positivity) hx
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq_pos : 0 < conjExp p := conjExp_pos hp
  have hexp : 2 * conjExp p - 2 = 2 / (p - 1) := two_conjExp_sub_two hp
  have hexp_pos : 0 < 2 * conjExp p - 2 := by rw [hexp]; positivity
  -- Map α ∈ (0, x^((p-1)/2)) strictly increasingly to s = -α^(2q-2)/(q*x) ∈ (-1/q, 0)
  let φ : ℝ → ℝ := fun α => -(α ^ (2 * conjExp p - 2) / (conjExp p * x))
  have hφ_bij : Set.BijOn φ (Set.Ioo 0 (x ^ ((p - 1) / 2))) (Set.Ioo (-1 / conjExp p) 0) := by
    refine ⟨fun α hα => ?_, fun a ha b hb hab => ?_, fun s hs => ?_⟩
    · constructor
      · dsimp [φ]
        have hlt : α ^ (2 * conjExp p - 2) < x := by
          calc α ^ (2 * conjExp p - 2)
              < (x ^ ((p - 1) / 2)) ^ (2 * conjExp p - 2) :=
                Real.rpow_lt_rpow hα.1.le hα.2 hexp_pos
            _ = x ^ (((p - 1) / 2) * (2 / (p - 1))) := by
                rw [← Real.rpow_mul hx_pos.le, hexp]
            _ = x := by rw [show ((p - 1) / 2) * (2 / (p - 1)) = 1 by field_simp [show p - 1 ≠ 0 by linarith], Real.rpow_one]
        have h1 : α ^ (2 * conjExp p - 2) / (conjExp p * x) < 1 / conjExp p := by
          rw [div_lt_div_iff₀ (by positivity) hq_pos]; nlinarith
        rw [show -1 / conjExp p = -(1 / conjExp p) by ring]; linarith
      · dsimp [φ]
        have : 0 < α ^ (2 * conjExp p - 2) / (conjExp p * x) :=
          div_pos (Real.rpow_pos_of_pos hα.1 _) (by positivity)
        linarith
    · dsimp [φ] at hab
      have heq : a ^ (2 * conjExp p - 2) = b ^ (2 * conjExp p - 2) := by
        have h1 := neg_injective hab
        have := congrArg (· * (conjExp p * x)) h1
        have hne : conjExp p * x ≠ 0 := by positivity
        rwa [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at this
      have := congrArg (· ^ ((p - 1) / 2)) heq
      have hsimp : ∀ u : ℝ, 0 < u → (u ^ (2 * conjExp p - 2)) ^ ((p - 1) / 2) = u := fun u hu => by
        rw [← Real.rpow_mul hu.le, hexp,
            show (2 / (p - 1)) * ((p - 1) / 2) = 1 by field_simp [show p - 1 ≠ 0 by linarith],
            Real.rpow_one]
      rwa [hsimp a ha.1, hsimp b hb.1] at this
    · let val := (-s) * (conjExp p * x)
      have hval_pos : 0 < val := mul_pos (by linarith [hs.2]) (by positivity)
      have hval_lt : val < x := by
        dsimp [val]
        have := mul_lt_mul_of_pos_right (show -s < 1 / conjExp p by
          have hs1 : -1 / conjExp p = -(1 / conjExp p) := by ring
          linarith [hs.1]) hq_pos
        field_simp at this
        nlinarith
      refine ⟨val ^ ((p - 1) / 2), ⟨Real.rpow_pos_of_pos hval_pos _,
        Real.rpow_lt_rpow hval_pos.le hval_lt (by linarith)⟩, ?_⟩
      dsimp [φ]
      rw [← Real.rpow_mul hval_pos.le, hexp,
          show ((p - 1) / 2) * (2 / (p - 1)) = 1 by field_simp [show p - 1 ≠ 0 by linarith],
          Real.rpow_one]
      dsimp [val]; field_simp [hq_pos.ne', hx_pos.ne']
  let F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1,
    (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * conjExp p))))⁻¹
  have htarget_gt : Real.pi / 2 < Real.sqrt x / (2 * m) := by
    have : m * Real.pi < Real.sqrt x := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ m * Real.pi)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hF0 : F 0 = Real.pi / 2 := by
    dsimp [F]; simpa using integral_inv_sqrt_one_sub_sq
  have hcont0 : ContinuousWithinAt F (Set.Iic 0) 0 :=
    ((V12_continuousOn hq).continuousAt (Ioi_mem_nhds (by
      exact div_neg_of_neg_of_pos (by norm_num) hq_pos))).continuousWithinAt
  have hF_lim0 : Tendsto F (𝓝[<] 0) (𝓝 (Real.pi / 2)) := by
    rw [← hF0]
    exact hcont0.mono fun _ hx => Set.mem_Iic.mpr (le_of_lt hx)
  obtain ⟨s_hi, hs_hi_mem, hs_hi_lt⟩ : ∃ s ∈ Set.Ioo (-1 / conjExp p) 0, F s < Real.sqrt x / (2 * m) := by
    have hmem := hF_lim0.eventually (Iio_mem_nhds htarget_gt)
    have hmem2 := Ioo_mem_nhdsLT (show -1 / conjExp p < 0 from div_neg_of_neg_of_pos (by norm_num) hq_pos)
    exact (hmem.and hmem2).exists.imp fun s hs => ⟨hs.2, hs.1⟩
  obtain ⟨s_lo, hs_lo_mem, hs_lo_gt⟩ : ∃ s ∈ Set.Ioo (-1 / conjExp p) s_hi, Real.sqrt x / (2 * m) < F s := by
    have hmem := (V12_tendsto_neg_inv_q hq).eventually (eventually_gt_atTop (Real.sqrt x / (2 * m)))
    have hmem2 := Ioo_mem_nhdsGT hs_hi_mem.1
    exact (hmem.and hmem2).exists.imp fun s hs => ⟨hs.2, hs.1⟩
  have hIVT : Real.sqrt x / (2 * m) ∈ F '' Set.Icc s_lo s_hi :=
    intermediate_value_Icc' hs_lo_mem.2.le
      ((V12_continuousOn hq).mono fun s hs => lt_of_lt_of_le hs_lo_mem.1 hs.1)
      ⟨hs_hi_lt.le, hs_lo_gt.le⟩
  rcases hIVT with ⟨s0, hs0_icc, hs0_eq⟩
  have hs0_ioo : s0 ∈ Set.Ioo (-1 / conjExp p) 0 :=
    ⟨lt_of_lt_of_le hs_lo_mem.1 hs0_icc.1, lt_of_le_of_lt hs0_icc.2 hs_hi_mem.2⟩
  obtain ⟨α0, hα0_mem, hα0_φ⟩ := hφ_bij.surjOn hs0_ioo
  have hV2_eq : ∀ α, V2 p x α = F (φ α) := fun α => by
    dsimp [V2, F, φ]; congr 1; ext t; ring_nf
  refine ⟨α0, ⟨hα0_mem, by rw [hV2_eq, hα0_φ, hs0_eq]⟩, fun α ⟨hα_mem, hα_eq⟩ => ?_⟩
  rw [hV2_eq] at hα_eq
  have hφ_eq : φ α = s0 :=
    (V12_strictAntiOn hq).injOn (hφ_bij.mapsTo hα_mem).1 hs0_ioo.1 (hα_eq.trans hs0_eq.symm)
  exact hφ_bij.injOn hα_mem hα0_mem (hφ_eq.trans hα0_φ.symm)

private lemma V1_existsUnique {p m x : ℝ} (hp : 1 < p) (hm : 0 < m)
    (hx0 : 0 < x) (hx1 : x < m ^ 2 * Real.pi ^ 2) :
    ∃! α : ℝ, α ∈ Set.Ioi 0 ∧ V1 p x α = Real.sqrt x / (2 * m) := by
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq_pos : 0 < conjExp p := conjExp_pos hp
  have hexp : 2 * conjExp p - 2 = 2 / (p - 1) := two_conjExp_sub_two hp
  have hexp_pos : 0 < 2 * conjExp p - 2 := by rw [hexp]; positivity
  let φ : ℝ → ℝ := fun α => α ^ (2 * conjExp p - 2) / (conjExp p * x)
  have hφ_bij : Set.BijOn φ (Set.Ioi 0) (Set.Ioi 0) := by
    refine ⟨fun α hα => div_pos (Real.rpow_pos_of_pos hα _) (by positivity),
      fun a ha b hb hab => ?_, fun s hs => ?_⟩
    · dsimp [φ] at hab
      have heq : a ^ (2 * conjExp p - 2) = b ^ (2 * conjExp p - 2) := by
        have := congrArg (· * (conjExp p * x)) hab
        have hne : conjExp p * x ≠ 0 := by positivity
        rwa [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at this
      have := congrArg (· ^ ((p - 1) / 2)) heq
      have hsimp : ∀ u : ℝ, 0 < u → (u ^ (2 * conjExp p - 2)) ^ ((p - 1) / 2) = u := fun u hu => by
        rw [← Real.rpow_mul hu.le, hexp,
            show (2 / (p - 1)) * ((p - 1) / 2) = 1 by field_simp [show p - 1 ≠ 0 by linarith],
            Real.rpow_one]
      rwa [hsimp a ha, hsimp b hb] at this
    · let val := s * (conjExp p * x)
      have hval_pos : 0 < val := mul_pos hs (by positivity)
      refine ⟨val ^ ((p - 1) / 2), Real.rpow_pos_of_pos hval_pos _, ?_⟩
      dsimp [φ]
      rw [← Real.rpow_mul hval_pos.le, hexp,
          show ((p - 1) / 2) * (2 / (p - 1)) = 1 by field_simp [show p - 1 ≠ 0 by linarith],
          Real.rpow_one]
      dsimp [val]; field_simp [hq_pos.ne', hx0.ne']
  let F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1,
    (Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * conjExp p))))⁻¹
  have htarget_pos : 0 < Real.sqrt x / (2 * m) := div_pos (Real.sqrt_pos.mpr hx0) (by positivity)
  have htarget_lt : Real.sqrt x / (2 * m) < Real.pi / 2 := by
    have : Real.sqrt x < m * Real.pi := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ m * Real.pi)]
      exact Real.sqrt_lt_sqrt hx0.le (by nlinarith)
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hF0 : F 0 = Real.pi / 2 := by
    dsimp [F]; simpa using integral_inv_sqrt_one_sub_sq
  have hF_lim0 : Tendsto F (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    rw [← hF0]
    exact ((V12_continuousOn hq).continuousAt (Ioi_mem_nhds
      (div_neg_of_neg_of_pos (by norm_num) hq_pos))).continuousWithinAt.mono fun _ hx =>
        le_of_lt (show (0 : ℝ) < _ from hx)
  obtain ⟨s_lo, hs_lo_pos, hs_lo_gt⟩ : ∃ s ∈ Set.Ioi (0 : ℝ), Real.sqrt x / (2 * m) < F s := by
    exact ((hF_lim0.eventually (Ioi_mem_nhds htarget_lt)).and self_mem_nhdsWithin).exists.imp
      fun s hs => ⟨hs.2, hs.1⟩
  obtain ⟨s_hi, hs_hi_gt, hs_hi_lt⟩ : ∃ s ∈ Set.Ioi s_lo, F s < Real.sqrt x / (2 * m) := by
    exact (((V12_tendsto_atTop hq).eventually (Iio_mem_nhds htarget_pos)).and
      (eventually_gt_atTop s_lo)).exists.imp fun s hs => ⟨hs.2, hs.1⟩
  have hIVT : Real.sqrt x / (2 * m) ∈ F '' Set.Icc s_lo s_hi :=
    intermediate_value_Icc' hs_hi_gt.le
      ((V12_continuousOn hq).mono fun s hs =>
        lt_trans (div_neg_of_neg_of_pos (by norm_num) hq_pos) (lt_of_lt_of_le hs_lo_pos hs.1))
      ⟨hs_hi_lt.le, hs_lo_gt.le⟩
  rcases hIVT with ⟨s0, hs0_icc, hs0_eq⟩
  have hs0_pos : s0 ∈ Set.Ioi 0 := lt_of_lt_of_le hs_lo_pos hs0_icc.1
  obtain ⟨α0, hα0_mem, hα0_φ⟩ := hφ_bij.surjOn hs0_pos
  have hV1_eq : ∀ α, V1 p x α = F (φ α) := fun α => rfl
  refine ⟨α0, ⟨hα0_mem, by rw [hV1_eq, hα0_φ, hs0_eq]⟩, fun α ⟨hα_mem, hα_eq⟩ => ?_⟩
  rw [hV1_eq] at hα_eq
  have hφ_eq : φ α = s0 :=
    (V12_strictAntiOn hq).injOn
      (lt_trans (div_neg_of_neg_of_pos (by norm_num) hq_pos) (hφ_bij.mapsTo hα_mem))
      (lt_trans (div_neg_of_neg_of_pos (by norm_num) hq_pos) hs0_pos)
      (hα_eq.trans hs0_eq.symm)
  exact hφ_bij.injOn hα_mem hα0_mem (hφ_eq.trans hα0_φ.symm)

private lemma V3_existsUnique {p m d : ℝ} (hp : 1 < p) (hm : 0 < m) (hd : 0 < d) :
    ∃! α : ℝ, α ∈ Set.Ioi ((conjExp p * d) ^ ((p - 1) / 2)) ∧
      V3 p d α = Real.sqrt d / (2 * m) := by
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq_pos : 0 < conjExp p := conjExp_pos hp
  have hexp : 2 * conjExp p - 2 = 2 / (p - 1) := two_conjExp_sub_two hp
  have hexp_pos : 0 < 2 * conjExp p - 2 := by rw [hexp]; positivity
  let φ : ℝ → ℝ := fun α => α ^ (2 * conjExp p - 2) / (conjExp p * d)
  have hφ_bij : Set.BijOn φ (Set.Ioi ((conjExp p * d) ^ ((p - 1) / 2))) (Set.Ioi 1) := by
    refine ⟨fun α hα => ?_, fun a ha b hb hab => ?_, fun ν hν => ?_⟩
    · dsimp [φ]
      show 1 < α ^ (2 * conjExp p - 2) / (conjExp p * d)
      have hgt : conjExp p * d < α ^ (2 * conjExp p - 2) := by
        calc conjExp p * d
            = ((conjExp p * d) ^ ((p - 1) / 2)) ^ (2 * conjExp p - 2) := by
              rw [← Real.rpow_mul (by positivity), hexp,
                  show ((p - 1) / 2) * (2 / (p - 1)) = 1 by field_simp [show p - 1 ≠ 0 by linarith],
                  Real.rpow_one]
          _ < α ^ (2 * conjExp p - 2) :=
              Real.rpow_lt_rpow (by positivity) hα hexp_pos
      rw [one_lt_div (by positivity)]; exact hgt
    · dsimp [φ] at hab
      have ha_pos : 0 < a := lt_trans (by positivity) ha
      have hb_pos : 0 < b := lt_trans (by positivity) hb
      have heq : a ^ (2 * conjExp p - 2) = b ^ (2 * conjExp p - 2) := by
        have := congrArg (· * (conjExp p * d)) hab
        have hne : conjExp p * d ≠ 0 := by positivity
        rwa [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at this
      have := congrArg (· ^ ((p - 1) / 2)) heq
      have hsimp : ∀ u : ℝ, 0 < u → (u ^ (2 * conjExp p - 2)) ^ ((p - 1) / 2) = u := fun u hu => by
        rw [← Real.rpow_mul hu.le, hexp,
            show (2 / (p - 1)) * ((p - 1) / 2) = 1 by field_simp [show p - 1 ≠ 0 by linarith],
            Real.rpow_one]
      rwa [hsimp a ha_pos, hsimp b hb_pos] at this
    · let val := ν * (conjExp p * d)
      have hval_gt : conjExp p * d < val := by
        dsimp [val]; have hν1 : 1 < ν := hν; nlinarith [mul_pos hq_pos hd]
      have hlt' : (conjExp p * d) ^ ((p - 1) / 2) < val ^ ((p - 1) / 2) :=
        Real.rpow_lt_rpow (by positivity) hval_gt (by linarith)
      refine ⟨val ^ ((p - 1) / 2), hlt', ?_⟩
      dsimp [φ]
      have hval_pos : 0 < val := lt_trans (by positivity) hval_gt
      rw [← Real.rpow_mul hval_pos.le, hexp,
          show ((p - 1) / 2) * (2 / (p - 1)) = 1 by field_simp [show p - 1 ≠ 0 by linarith],
          Real.rpow_one]
      dsimp [val]; field_simp [hq_pos.ne', hd.ne']
  let F : ℝ → ℝ := fun ν => ∫ t in (0 : ℝ)..1,
    (Real.sqrt (ν * (1 - t ^ (2 * conjExp p)) - (1 - t ^ 2)))⁻¹
  have htarget_pos : 0 < Real.sqrt d / (2 * m) := div_pos (Real.sqrt_pos.mpr hd) (by positivity)
  obtain ⟨ν_lo, hν_lo_gt, hν_lo_gt'⟩ : ∃ ν ∈ Set.Ioi (1 : ℝ), Real.sqrt d / (2 * m) < F ν := by
    exact (((V3_tendsto_one hq).eventually (eventually_gt_atTop (Real.sqrt d / (2 * m)))).and
      self_mem_nhdsWithin).exists.imp fun ν hν => ⟨hν.2, hν.1⟩
  obtain ⟨ν_hi, hν_hi_gt, hν_hi_lt⟩ : ∃ ν ∈ Set.Ioi ν_lo, F ν < Real.sqrt d / (2 * m) := by
    exact (((V3_tendsto_atTop hq).eventually (Iio_mem_nhds htarget_pos)).and
      (eventually_gt_atTop ν_lo)).exists.imp fun ν hν => ⟨hν.2, hν.1⟩
  have hIVT : Real.sqrt d / (2 * m) ∈ F '' Set.Icc ν_lo ν_hi :=
    intermediate_value_Icc' hν_hi_gt.le
      ((V3_continuousOn hq).mono fun ν hν => lt_of_lt_of_le hν_lo_gt hν.1)
      ⟨hν_hi_lt.le, hν_lo_gt'.le⟩
  rcases hIVT with ⟨ν0, hν0_icc, hν0_eq⟩
  have hν0_gt1 : ν0 ∈ Set.Ioi 1 := lt_of_lt_of_le hν_lo_gt hν0_icc.1
  obtain ⟨α0, hα0_mem, hα0_φ⟩ := hφ_bij.surjOn hν0_gt1
  have hV3_eq : ∀ α, V3 p d α = F (φ α) := fun α => rfl
  refine ⟨α0, ⟨hα0_mem, by rw [hV3_eq, hα0_φ, hν0_eq]⟩, fun α ⟨hα_mem, hα_eq⟩ => ?_⟩
  rw [hV3_eq] at hα_eq
  have hφ_eq : φ α = ν0 :=
    (V3_strictAntiOn hq).injOn (hφ_bij.mapsTo hα_mem) hν0_gt1 (hα_eq.trans hν0_eq.symm)
  exact hφ_bij.injOn hα_mem hα0_mem (hφ_eq.trans hα0_φ.symm)

-- Conjunct 5: Exact Dilation Relation errZ p m x = m^2 * errZ p 1 (x / m^2)!
private lemma part5_dilation :
    ∀ (p : ℝ) (m : ℕ) (x : ℝ), 1 < p → 0 < m →
      errZ p m x = (m : ℝ) ^ 2 * errZ p 1 (x / (m : ℝ) ^ 2) := by
  intro p m x hp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq_pos : 0 < conjExp p := conjExp_pos hp
  have hexp : 2 * conjExp p - 2 = 2 / (p - 1) := two_conjExp_sub_two hp
  have hm_scale : ∀ {α : ℝ}, 0 < α →
      ((m : ℝ) ^ (-(p - 1)) * α) ^ (2 * conjExp p - 2) = α ^ (2 * conjExp p - 2) / (m : ℝ) ^ 2 := by
    intro α hα
    rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) hα.le, ← Real.rpow_mul hm_pos.le, hexp,
        show -(p - 1) * (2 / (p - 1)) = -2 by field_simp [show p - 1 ≠ 0 by linarith],
        Real.rpow_neg hm_pos.le, show (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ 2 by norm_cast,
        inv_mul_eq_div]
  have hm_scale2 : ∀ {α : ℝ}, 0 < α →
      ((m : ℝ) ^ (-(p - 1)) * α) ^ (2 * conjExp p) = α ^ (2 * conjExp p) / (m : ℝ) ^ (2 * p) := by
    intro α hα
    rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) hα.le, ← Real.rpow_mul hm_pos.le]
    have h1 : -(p - 1) * (2 * conjExp p) = -(2 * p) := by
      unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith]
    rw [h1, Real.rpow_neg hm_pos.le, inv_mul_eq_div]
  unfold errZ
  by_cases hgt : x > (m : ℝ) ^ 2 * Real.pi ^ 2
  · have hgt' : x / (m : ℝ) ^ 2 > ((1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 := by
      rw [Nat.cast_one, one_pow, one_mul, gt_iff_lt, lt_div_iff₀ hm2_pos]; linarith
    have hx_pos : 0 < x := lt_trans (by positivity) hgt
    rw [if_pos hgt, if_pos hgt']
    have hex := (V2_existsUnique hp hm_pos hgt).exists
    have hex' := (V2_existsUnique hp (by norm_num : (0 : ℝ) < 1) (by simpa using hgt')).exists
    simp only [Nat.cast_one]
    rw [dif_pos hex, dif_pos hex']
    have hα_spec := Classical.choose_spec hex
    have hα'_spec := Classical.choose_spec hex'
    let α := Classical.choose hex
    let α' := Classical.choose hex'
    change α ∈ Set.Ioo 0 (x ^ ((p - 1) / 2)) ∧ V2 p x α = Real.sqrt x / (2 * (m : ℝ)) at hα_spec
    change α' ∈ Set.Ioo 0 ((x / (m : ℝ) ^ 2) ^ ((p - 1) / 2)) ∧ V2 p (x / (m : ℝ) ^ 2) α' = Real.sqrt (x / (m : ℝ) ^ 2) / (2 * 1) at hα'_spec
    have hscale_mem : (m : ℝ) ^ (-(p - 1)) * α ∈ Set.Ioo 0 ((x / (m : ℝ) ^ 2) ^ ((p - 1) / 2)) := by
      refine ⟨mul_pos (Real.rpow_pos_of_pos hm_pos _) hα_spec.1.1, ?_⟩
      rw [Real.div_rpow hx_pos.le hm2_pos.le, ← Real.rpow_natCast (m : ℝ) 2, Nat.cast_ofNat,
          ← Real.rpow_mul hm_pos.le, show (2 : ℝ) * ((p - 1) / 2) = p - 1 by ring,
          div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
      rw [mul_comm ((m : ℝ) ^ (-(p - 1))) α]
      exact mul_lt_mul_of_pos_right hα_spec.1.2 (Real.rpow_pos_of_pos hm_pos _)
    have hV2_inv : V2 p (x / (m : ℝ) ^ 2) ((m : ℝ) ^ (-(p - 1)) * α) =
        Real.sqrt (x / (m : ℝ) ^ 2) / (2 * 1) := by
      have harg : ((m : ℝ) ^ (-(p - 1)) * α) ^ (2 * conjExp p - 2) / (conjExp p * (x / (m : ℝ) ^ 2)) =
          α ^ (2 * conjExp p - 2) / (conjExp p * x) := by
        rw [hm_scale hα_spec.1.1]; field_simp [hm2_pos.ne', hq_pos.ne', hx_pos.ne']
      unfold V2; simp_rw [harg]
      rw [show (∫ t in (0 : ℝ)..1, (Real.sqrt ((1 - t ^ 2) - α ^ (2 * conjExp p - 2) / (conjExp p * x) * (1 - t ^ (2 * conjExp p))))⁻¹) = V2 p x α from rfl,
          hα_spec.2, Real.sqrt_div hx_pos.le, Real.sqrt_sq hm_pos.le]
      field_simp [hm_pos.ne']
    have hα'_eq : α' = (m : ℝ) ^ (-(p - 1)) * α :=
      (V2_existsUnique hp (by norm_num : (0 : ℝ) < 1) (by simpa using hgt')).unique
        hα'_spec ⟨hscale_mem, hV2_inv⟩
    have hU2_eq : U2 p (x / (m : ℝ) ^ 2) α' = U2 p x α := by
      rw [hα'_eq]; unfold U2
      have harg : ((m : ℝ) ^ (-(p - 1)) * α) ^ (2 * conjExp p - 2) / (conjExp p * (x / (m : ℝ) ^ 2)) =
          α ^ (2 * conjExp p - 2) / (conjExp p * x) := by
        rw [hm_scale hα_spec.1.1]; field_simp [hm2_pos.ne', hq_pos.ne', hx_pos.ne']
      simp_rw [harg]
      rw [hm_scale2 hα_spec.1.1, Real.div_rpow hx_pos.le hm2_pos.le,
          ← Real.rpow_natCast (m : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le,
          show (2 : ℝ) * (-p) = -(2 * p) by ring, Real.rpow_neg hm_pos.le]
      congr 1; field_simp [Real.rpow_pos_of_pos hm_pos (2 * p) |>.ne']
    rw [hU2_eq]
    have hcoeff : (m : ℝ) ^ (2 * p) * (2 * 1 * (x / (m : ℝ) ^ 2) ^ (p - 1 / 2) * U2 p x α) =
        2 * (m : ℝ) * x ^ (p - 1 / 2) * U2 p x α := by
      rw [Real.div_rpow hx_pos.le hm2_pos.le, ← Real.rpow_natCast (m : ℝ) 2, Nat.cast_ofNat,
          ← Real.rpow_mul hm_pos.le, show (2 : ℝ) * (p - 1 / 2) = 2 * p - 1 by ring,
          Real.rpow_sub hm_pos, Real.rpow_one]
      have := (Real.rpow_pos_of_pos hm_pos (2 * p)).ne'
      field_simp [this, hm_pos.ne']
    have hU2_nn : 0 ≤ U2 p x α := by
      unfold U2
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hα_spec.1.1.le _) (Real.rpow_nonneg hx_pos.le _))
        (intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
          div_nonneg (Real.rpow_nonneg ht.1 _) (Real.sqrt_nonneg _))
    rw [← hcoeff, Real.mul_rpow (Real.rpow_nonneg hm_pos.le _)
      (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_pos hx_pos hm2_pos).le _)) hU2_nn),
      ← Real.rpow_mul hm_pos.le, show 2 * p * (1 / p) = 2 by field_simp [show p ≠ 0 by linarith]]
    norm_cast
  · rw [if_neg hgt]
    have hgt' : ¬ x / (m : ℝ) ^ 2 > ((1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 := by
      intro h; rw [Nat.cast_one, one_pow, one_mul, gt_iff_lt, lt_div_iff₀ hm2_pos] at h; exact hgt (by linarith)
    rw [if_neg hgt']
    by_cases heq : x = (m : ℝ) ^ 2 * Real.pi ^ 2
    · have heq' : x / (m : ℝ) ^ 2 = ((1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 := by
        rw [heq, Nat.cast_one, one_pow, one_mul]; field_simp [hm2_pos.ne']
      rw [if_pos heq, if_pos heq', mul_zero]
    · have heq' : x / (m : ℝ) ^ 2 ≠ ((1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 := by
        intro h; rw [Nat.cast_one, one_pow, one_mul, div_eq_iff hm2_pos.ne'] at h; exact heq (by linarith)
      rw [if_neg heq, if_neg heq']
      by_cases hpos : 0 < x
      · have hpos' : 0 < x / (m : ℝ) ^ 2 := div_pos hpos hm2_pos
        rw [if_pos hpos, if_pos hpos']
        have hlt_pi : x < (m : ℝ) ^ 2 * Real.pi ^ 2 := lt_of_le_of_ne (not_lt.mp hgt) heq
        have hlt_pi' : x / (m : ℝ) ^ 2 < 1 ^ 2 * Real.pi ^ 2 := by
          rw [one_pow, one_mul, div_lt_iff₀ hm2_pos]; linarith
        have hex := (V1_existsUnique hp hm_pos hpos hlt_pi).exists
        have hex' := (V1_existsUnique hp (by norm_num : (0 : ℝ) < 1) hpos' hlt_pi').exists
        simp only [Nat.cast_one]
        rw [dif_pos hex, dif_pos hex']
        have hα_spec := Classical.choose_spec hex
        have hα'_spec := Classical.choose_spec hex'
        let α := Classical.choose hex
        let α' := Classical.choose hex'
        change α ∈ Set.Ioi 0 ∧ V1 p x α = Real.sqrt x / (2 * (m : ℝ)) at hα_spec
        change α' ∈ Set.Ioi 0 ∧ V1 p (x / (m : ℝ) ^ 2) α' = Real.sqrt (x / (m : ℝ) ^ 2) / (2 * 1) at hα'_spec
        have hV1_inv : V1 p (x / (m : ℝ) ^ 2) ((m : ℝ) ^ (-(p - 1)) * α) =
            Real.sqrt (x / (m : ℝ) ^ 2) / (2 * 1) := by
          have harg : ((m : ℝ) ^ (-(p - 1)) * α) ^ (2 * conjExp p - 2) / (conjExp p * (x / (m : ℝ) ^ 2)) =
              α ^ (2 * conjExp p - 2) / (conjExp p * x) := by
            rw [hm_scale hα_spec.1]; field_simp [hm2_pos.ne', hq_pos.ne', hpos.ne']
          unfold V1; simp_rw [harg]
          rw [show (∫ t in (0 : ℝ)..1, (Real.sqrt ((1 - t ^ 2) + α ^ (2 * conjExp p - 2) / (conjExp p * x) * (1 - t ^ (2 * conjExp p))))⁻¹) = V1 p x α from rfl,
              hα_spec.2, Real.sqrt_div hpos.le, Real.sqrt_sq hm_pos.le]
          field_simp [hm_pos.ne']
        have hα'_eq : α' = (m : ℝ) ^ (-(p - 1)) * α :=
          (V1_existsUnique hp (by norm_num : (0 : ℝ) < 1) hpos' hlt_pi').unique
            hα'_spec ⟨mul_pos (Real.rpow_pos_of_pos hm_pos _) hα_spec.1, hV1_inv⟩
        have hU1_eq : U1 p (x / (m : ℝ) ^ 2) α' = U1 p x α := by
          rw [hα'_eq]; unfold U1
          have harg : ((m : ℝ) ^ (-(p - 1)) * α) ^ (2 * conjExp p - 2) / (conjExp p * (x / (m : ℝ) ^ 2)) =
              α ^ (2 * conjExp p - 2) / (conjExp p * x) := by
            rw [hm_scale hα_spec.1]; field_simp [hm2_pos.ne', hq_pos.ne', hpos.ne']
          simp_rw [harg]
          rw [hm_scale2 hα_spec.1, Real.div_rpow hpos.le hm2_pos.le,
              ← Real.rpow_natCast (m : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le,
              show (2 : ℝ) * (-p) = -(2 * p) by ring, Real.rpow_neg hm_pos.le]
          congr 1; field_simp [Real.rpow_pos_of_pos hm_pos (2 * p) |>.ne']
        rw [hU1_eq]
        have hcoeff : (m : ℝ) ^ (2 * p) * (2 * 1 * (x / (m : ℝ) ^ 2) ^ (p - 1 / 2) * U1 p x α) =
            2 * (m : ℝ) * x ^ (p - 1 / 2) * U1 p x α := by
          rw [Real.div_rpow hpos.le hm2_pos.le, ← Real.rpow_natCast (m : ℝ) 2, Nat.cast_ofNat,
              ← Real.rpow_mul hm_pos.le, show (2 : ℝ) * (p - 1 / 2) = 2 * p - 1 by ring,
              Real.rpow_sub hm_pos, Real.rpow_one]
          have := (Real.rpow_pos_of_pos hm_pos (2 * p)).ne'
          field_simp [this, hm_pos.ne']
        have hU1_nn : 0 ≤ U1 p x α := by
          unfold U1
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hα_spec.1.le _) (Real.rpow_nonneg hpos.le _))
            (intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
              div_nonneg (Real.rpow_nonneg ht.1 _) (Real.sqrt_nonneg _))
        rw [← hcoeff, Real.mul_rpow (Real.rpow_nonneg hm_pos.le _)
          (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_pos hpos hm2_pos).le _)) hU1_nn),
          ← Real.rpow_mul hm_pos.le, show 2 * p * (1 / p) = 2 by field_simp [show p ≠ 0 by linarith]]
        norm_cast
      · have hpos' : ¬ 0 < x / (m : ℝ) ^ 2 := fun h => hpos (by rw [lt_div_iff₀ hm2_pos] at h; linarith)
        rw [if_neg hpos, if_neg hpos']
        by_cases hx0 : x = 0
        · rw [if_pos hx0, hx0, zero_div, if_pos rfl, Nat.cast_one, one_pow, mul_one]
          have hI0_nn : 0 ≤ I0 p := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
          have hI1_nn : 0 ≤ I1 p := intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
            div_nonneg (Real.rpow_nonneg ht.1 _) (Real.sqrt_nonneg _)
          have hcoeff : (m : ℝ) ^ (2 * p) * ((4 * 1 * conjExp p) ^ p * I0 p ^ (2 * p - 1) * I1 p) =
              (4 * (m : ℝ) ^ 2 * conjExp p) ^ p * I0 p ^ (2 * p - 1) * I1 p := by
            have : (m : ℝ) ^ (2 * p) * (4 * 1 * conjExp p) ^ p = (4 * (m : ℝ) ^ 2 * conjExp p) ^ p := by
              rw [show (m : ℝ) ^ (2 * p) = ((m : ℝ) ^ 2) ^ p by
                rw [← Real.rpow_natCast (m : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le],
                ← Real.mul_rpow hm2_pos.le (by positivity)]
              congr 1; ring
            rw [← mul_assoc, ← mul_assoc, this]
          rw [← hcoeff, Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) (by positivity),
              ← Real.rpow_mul hm_pos.le, show 2 * p * (1 / p) = 2 by field_simp [show p ≠ 0 by linarith]]
          norm_cast
        · have hx0' : x / (m : ℝ) ^ 2 ≠ 0 := div_ne_zero hx0 hm2_pos.ne'
          rw [if_neg hx0, if_neg hx0']
          set d := -x
          have hd : 0 < d := by dsimp [d]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hx0]
          have hd' : -(x / (m : ℝ) ^ 2) = d / (m : ℝ) ^ 2 := by dsimp [d]; ring
          have hd'_pos : 0 < d / (m : ℝ) ^ 2 := div_pos hd hm2_pos
          simp only [hd']
          have hex := (V3_existsUnique hp hm_pos hd).exists
          have hex' := (V3_existsUnique hp (by norm_num : (0 : ℝ) < 1) hd'_pos).exists
          simp only [Nat.cast_one]
          rw [dif_pos hex, dif_pos hex']
          have hα_spec := Classical.choose_spec hex
          have hα'_spec := Classical.choose_spec hex'
          let α := Classical.choose hex
          let α' := Classical.choose hex'
          change α ∈ Set.Ioi ((conjExp p * d) ^ ((p - 1) / 2)) ∧ V3 p d α = Real.sqrt d / (2 * (m : ℝ)) at hα_spec
          change α' ∈ Set.Ioi ((conjExp p * (d / (m : ℝ) ^ 2)) ^ ((p - 1) / 2)) ∧ V3 p (d / (m : ℝ) ^ 2) α' = Real.sqrt (d / (m : ℝ) ^ 2) / (2 * 1) at hα'_spec
          have hα_pos : 0 < α := lt_trans (Real.rpow_pos_of_pos (by positivity) _) hα_spec.1
          have hscale_mem : (m : ℝ) ^ (-(p - 1)) * α ∈ Set.Ioi ((conjExp p * (d / (m : ℝ) ^ 2)) ^ ((p - 1) / 2)) := by
            rw [Set.mem_Ioi]
            have hEq : (conjExp p * (d / (m : ℝ) ^ 2)) ^ ((p - 1) / 2) =
                (m : ℝ) ^ (-(p - 1)) * (conjExp p * d) ^ ((p - 1) / 2) := by
              rw [show conjExp p * (d / (m : ℝ) ^ 2) = (conjExp p * d) / (m : ℝ) ^ 2 by ring,
                  Real.div_rpow (by positivity) hm2_pos.le,
                  ← Real.rpow_natCast (m : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le,
                  show (2 : ℝ) * ((p - 1) / 2) = p - 1 by ring,
                  div_eq_mul_inv, ← Real.rpow_neg hm_pos.le, mul_comm]
            rw [hEq]; exact mul_lt_mul_of_pos_left hα_spec.1 (Real.rpow_pos_of_pos hm_pos _)
          have hV3_inv : V3 p (d / (m : ℝ) ^ 2) ((m : ℝ) ^ (-(p - 1)) * α) =
              Real.sqrt (d / (m : ℝ) ^ 2) / (2 * 1) := by
            have harg : ((m : ℝ) ^ (-(p - 1)) * α) ^ (2 * conjExp p - 2) / (conjExp p * (d / (m : ℝ) ^ 2)) =
                α ^ (2 * conjExp p - 2) / (conjExp p * d) := by
              rw [hm_scale hα_pos]; field_simp [hm2_pos.ne', hq_pos.ne', hd.ne']
            unfold V3; simp_rw [harg]
            rw [show (∫ t in (0 : ℝ)..1, (Real.sqrt (α ^ (2 * conjExp p - 2) / (conjExp p * d) * (1 - t ^ (2 * conjExp p)) - (1 - t ^ 2)))⁻¹) = V3 p d α from rfl,
                hα_spec.2, Real.sqrt_div hd.le, Real.sqrt_sq hm_pos.le]
            field_simp [hm_pos.ne']
          have hα'_eq : α' = (m : ℝ) ^ (-(p - 1)) * α :=
            (V3_existsUnique hp (by norm_num : (0 : ℝ) < 1) hd'_pos).unique
              hα'_spec ⟨hscale_mem, hV3_inv⟩
          have hU3_eq : U3 p (d / (m : ℝ) ^ 2) α' = U3 p d α := by
            rw [hα'_eq]; unfold U3
            have harg : ((m : ℝ) ^ (-(p - 1)) * α) ^ (2 * conjExp p - 2) / (conjExp p * (d / (m : ℝ) ^ 2)) =
                α ^ (2 * conjExp p - 2) / (conjExp p * d) := by
              rw [hm_scale hα_pos]; field_simp [hm2_pos.ne', hq_pos.ne', hd.ne']
            simp_rw [harg]
            rw [hm_scale2 hα_pos, Real.div_rpow hd.le hm2_pos.le,
                ← Real.rpow_natCast (m : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le,
                show (2 : ℝ) * (-p) = -(2 * p) by ring, Real.rpow_neg hm_pos.le]
            congr 1; field_simp [Real.rpow_pos_of_pos hm_pos (2 * p) |>.ne']
          rw [hU3_eq]
          have hcoeff : (m : ℝ) ^ (2 * p) * (2 * 1 * (d / (m : ℝ) ^ 2) ^ (p - 1 / 2) * U3 p d α) =
              2 * (m : ℝ) * d ^ (p - 1 / 2) * U3 p d α := by
            rw [Real.div_rpow hd.le hm2_pos.le, ← Real.rpow_natCast (m : ℝ) 2, Nat.cast_ofNat,
                ← Real.rpow_mul hm_pos.le, show (2 : ℝ) * (p - 1 / 2) = 2 * p - 1 by ring,
                Real.rpow_sub hm_pos, Real.rpow_one]
            have := (Real.rpow_pos_of_pos hm_pos (2 * p)).ne'
            field_simp [this, hm_pos.ne']
          have hU3_nn : 0 ≤ U3 p d α := by
            unfold U3
            exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg hd.le _))
              (intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
                div_nonneg (Real.rpow_nonneg ht.1 _) (Real.sqrt_nonneg _))
          rw [← hcoeff, Real.mul_rpow (Real.rpow_nonneg hm_pos.le _)
            (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hd'_pos.le _)) hU3_nn),
            ← Real.rpow_mul hm_pos.le, show 2 * p * (1 / p) = 2 by field_simp [show p ≠ 0 by linarith]]
          norm_cast


-- ============================================================
-- Part B: Linear ODE existence/uniqueness, Prüfer angle theory,
--         and weak-* continuity of Dirichlet eigenvalues
-- ============================================================

private lemma unitMeasure_isFinite : IsFiniteMeasure unitMeasure :=
  ⟨by unfold unitMeasure OMA.S_arxiv_2603_19824_c2.unitInterval; simp⟩

private lemma ac_const (c a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
  (LipschitzOnWith.of_dist_le_mul (K := 0) fun _ _ _ _ => by simp).absolutelyContinuousOnInterval

private lemma intervalIntegral_tendsto_dom {a b : ℝ} {F : ℕ → ℝ → ℝ} {f bound : ℝ → ℝ}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc a b)))
    (hbound_int : IntervalIntegrable bound volume a b)
    (h_bound : ∀ n, ∀ᵐ t ∂volume.restrict (Set.uIoc a b), ‖F n t‖ ≤ bound t)
    (h_lim : ∀ᵐ t ∂volume.restrict (Set.uIoc a b), Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ t in a..b, F n t) atTop (𝓝 (∫ t in a..b, f t)) := by
  rcases le_total a b with hab | hba
  · simp_rw [intervalIntegral.integral_of_le hab]
    rw [Set.uIoc_of_le hab] at hF_meas h_bound h_lim
    exact tendsto_integral_of_dominated_convergence bound hF_meas hbound_int.1 h_bound h_lim
  · have hswap : ∀ n, ∫ t in a..b, F n t = -(∫ t in Set.Ioc b a, F n t) := fun n => by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba]
    have hswapf : ∫ t in a..b, f t = -(∫ t in Set.Ioc b a, f t) := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba]
    simp_rw [hswap]; rw [hswapf]
    rw [Set.uIoc_of_ge hba] at hF_meas h_bound h_lim
    exact (tendsto_integral_of_dominated_convergence bound hF_meas hbound_int.symm.1 h_bound h_lim).neg

private lemma ii_aem {a b : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    AEStronglyMeasurable f (volume.restrict (Set.uIoc a b)) := by
  rcases le_total a b with h | h
  · rw [Set.uIoc_of_le h]; exact hf.1.aestronglyMeasurable
  · rw [Set.uIoc_of_ge h]; exact hf.2.aestronglyMeasurable

private lemma ac_congr_uIcc {a b : ℝ} {f g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (heq : ∀ x ∈ Set.uIcc a b, f x = g x) : AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε; obtain ⟨η, hη, H⟩ := hf ε hε
  refine ⟨η, hη, fun E hE hlen => ?_⟩
  have hsum : ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) =
      ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) :=
    Finset.sum_congr rfl fun i hi => by rw [heq _ (hE.1 i hi).1, heq _ (hE.1 i hi).2]
  rw [hsum]; exact H E hE hlen

private lemma ae_ne_zero_one : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ 1 := by
  rw [ae_iff]
  have h : {t : ℝ | ¬ (t ≠ 0 ∧ t ≠ 1)} = ({0, 1} : Set ℝ) := by ext t; simp; tauto
  rw [h]; exact (Set.toFinite _).measure_zero volume

private lemma intervalIntegral_tendsto_dom_forall {a b : ℝ} {F : ℕ → ℝ → ℝ} {f bound : ℝ → ℝ}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc a b)))
    (hbound_int : IntervalIntegrable bound volume a b)
    (h_bound : ∀ n, ∀ t ∈ Set.uIoc a b, ‖F n t‖ ≤ bound t)
    (h_lim : ∀ t ∈ Set.uIoc a b, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ t in a..b, F n t) atTop (𝓝 (∫ t in a..b, f t)) :=
  intervalIntegral_tendsto_dom hF_meas hbound_int
    (fun n => by filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht; exact h_bound n t ht)
    (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht; exact h_lim t ht)

private lemma ac_exp_of_ac {F : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (F x)) a b := by
  have hcomp : IsCompact (Set.uIcc a b) := isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image hF.continuousOn
  have hlip : ∀ u v : ℝ, u ≤ M → v ≤ M → |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
    have hL : LipschitzOnWith (Real.nnabs (Real.exp M)) Real.exp (Set.Iic M) := by
      refine (convex_Iic M).lipschitzOnWith_of_nnnorm_deriv_le
        (fun x _ => (Real.hasDerivAt_exp x).differentiableAt) (fun x hx => ?_)
      rw [Real.deriv_exp]
      change ‖Real.exp x‖ ≤ |Real.exp M|
      rw [Real.norm_of_nonneg (Real.exp_pos x).le, abs_of_pos (Real.exp_pos M)]
      exact Real.exp_le_exp.mpr hx
    intro u v hu hv
    have := hL.dist_le_mul u hu v hv
    simpa [Real.dist_eq, abs_of_pos (Real.exp_pos M)] using this
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := hF (ε / Real.exp M) (div_pos hε (Real.exp_pos M))
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have hle : ∑ i ∈ Finset.range E.1, dist (Real.exp (F (E.2 i).1)) (Real.exp (F (E.2 i).2)) ≤
      Real.exp M * ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hmem := hE.1 i hi
    simpa [Real.dist_eq] using hlip _ _ (hM ⟨_, hmem.1, rfl⟩) (hM ⟨_, hmem.2, rfl⟩)
  calc ∑ i ∈ Finset.range E.1, dist (Real.exp (F (E.2 i).1)) (Real.exp (F (E.2 i).2))
      ≤ Real.exp M * ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) := hle
    _ < Real.exp M * (ε / Real.exp M) := mul_lt_mul_of_pos_left (hFδ E hE hlen) (Real.exp_pos M)
    _ = ε := mul_div_cancel₀ ε (Real.exp_pos M).ne'

private lemma ac_comp_lipschitz {F φ : ℝ → ℝ} {K : NNReal} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) (hφ : LipschitzWith K φ) :
    AbsolutelyContinuousOnInterval (fun x => φ (F x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := hF (ε / ((K : ℝ) + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have hle : ∑ i ∈ Finset.range E.1, dist (φ (F (E.2 i).1)) (φ (F (E.2 i).2)) ≤
      ((K : ℝ) + 1) * ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hφ.dist_le_mul (F (E.2 i).1) (F (E.2 i).2)
    have hnn : 0 ≤ dist (F (E.2 i).1) (F (E.2 i).2) := dist_nonneg
    nlinarith
  calc ∑ i ∈ Finset.range E.1, dist (φ (F (E.2 i).1)) (φ (F (E.2 i).2))
      ≤ ((K : ℝ) + 1) * ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) := hle
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := mul_lt_mul_of_pos_left (hFδ E hE hlen) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma ac_sin_of_ac {F : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.sin (F x)) a b :=
  ac_comp_lipschitz hF Real.lipschitzWith_sin

private lemma ac_cos_of_ac {F : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.cos (F x)) a b :=
  ac_comp_lipschitz hF Real.lipschitzWith_cos

private lemma memLp_one_intervalIntegrable {p : ℝ≥0∞} {q : ℝ → ℝ}
    (hp : 1 ≤ p) (hq : MemLp q p unitMeasure) :
    IntervalIntegrable q volume 0 1 := by
  have := unitMeasure_isFinite
  have h1 : MemLp q 1 unitMeasure :=
    hq.mono_exponent hp
  have hint : IntegrableOn q (Set.Icc (0 : ℝ) 1) volume := memLp_one_iff_integrable.mp h1
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hint

private lemma intervalIntegrable_abs_sub {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => 1 + |f t|) volume a b :=
  intervalIntegrable_const.add hf.norm

private lemma integral_weight_exp {a b x0 x : ℝ} {w : ℝ → ℝ}
    (hab : a ≤ b) (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hw : IntervalIntegrable w volume a b) :
    (x0 ≤ x → ∫ t in x0..x, w t * Real.exp (2 * ∫ s in x0..t, w s) =
      (Real.exp (2 * ∫ s in x0..x, w s) - 1) / 2) ∧
    (x ≤ x0 → ∫ t in x..x0, w t * Real.exp (-(2 * ∫ s in x0..t, w s)) =
      (Real.exp (-(2 * ∫ s in x0..x, w s)) - 1) / 2) := by
  have hW_ac : AbsolutelyContinuousOnInterval (fun t => ∫ s in x0..t, w s) a b :=
    hw.absolutelyContinuousOnInterval_intervalIntegral (by rwa [Set.uIcc_of_le hab])
  constructor
  · intro hle
    let F : ℝ → ℝ := fun t => Real.exp (2 * ∫ s in x0..t, w s) / 2
    have hF_ac : AbsolutelyContinuousOnInterval F x0 x :=
      ((ac_exp_of_ac (hW_ac.const_mul 2)).const_mul (1 / 2)).mono (by
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hx0.1 hx.2) |> fun h => by
        convert h using 1; ext t; dsimp [F]; ring
    have hFTC := hF_ac.integral_deriv_eq_sub
    have hcongr : ∫ t in x0..x, deriv F t =
        ∫ t in x0..x, w t * Real.exp (2 * ∫ s in x0..t, w s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hw.ae_hasDerivAt_integral] with t ht ht_mem
      have ht_icc : t ∈ Set.uIcc a b := by
        have ht' := Set.uIoc_subset_uIcc ht_mem
        rw [Set.uIcc_of_le hle] at ht'; rw [Set.uIcc_of_le hab]
        exact ⟨le_trans hx0.1 ht'.1, le_trans ht'.2 hx.2⟩
      have hx0_icc : x0 ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
      have hd1 := ((ht ht_icc x0 hx0_icc).const_mul 2).exp.div_const 2
      have hval : (Real.exp (2 * ∫ s in x0..t, w s) * (2 * w t)) / 2 =
          w t * Real.exp (2 * ∫ s in x0..t, w s) := by ring
      exact hd1.deriv.trans hval
    rw [hcongr] at hFTC
    simpa [F, sub_div] using hFTC
  · intro hle
    let F : ℝ → ℝ := fun t => -(Real.exp (-(2 * ∫ s in x0..t, w s)) / 2)
    have hF_ac : AbsolutelyContinuousOnInterval F x x0 :=
      ac_congr_uIcc ((((ac_exp_of_ac ((hW_ac.const_mul 2).neg)).const_mul (1 / 2)).neg).mono (by
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hx.1 hx0.2)) fun t _ => by
        change -(1 / 2 * Real.exp (-(2 * ∫ s in x0..t, w s))) = F t; dsimp [F]; ring
    have hFTC := hF_ac.integral_deriv_eq_sub
    have hcongr : ∫ t in x..x0, deriv F t =
        ∫ t in x..x0, w t * Real.exp (-(2 * ∫ s in x0..t, w s)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hw.ae_hasDerivAt_integral] with t ht ht_mem
      have ht_icc : t ∈ Set.uIcc a b := by
        have ht' := Set.uIoc_subset_uIcc ht_mem
        rw [Set.uIcc_of_le hle] at ht'; rw [Set.uIcc_of_le hab]
        exact ⟨le_trans hx.1 ht'.1, le_trans ht'.2 hx0.2⟩
      have hx0_icc : x0 ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
      have hd1 := (((ht ht_icc x0 hx0_icc).const_mul 2).neg.exp.div_const 2).neg
      have hval : -(Real.exp (-(2 * ∫ s in x0..t, w s)) * -(2 * w t) / 2) =
          w t * Real.exp (-(2 * ∫ s in x0..t, w s)) := by ring
      exact hd1.deriv.trans hval
    rw [hcongr] at hFTC
    simp only [F, intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero] at hFTC
    linarith

private lemma ode_scalar_formula {a b : ℝ} {g r w : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hr : IntervalIntegrable r volume a b)
    (hw : AbsolutelyContinuousOnInterval w a b)
    (hd : ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt w (g x * w x + r x) x) :
    w b * Real.exp (-(∫ t in a..b, g t)) - w a =
      ∫ t in a..b, Real.exp (-(∫ s in a..t, g s)) * r t := by
  let E : ℝ → ℝ := fun x => Real.exp (-(∫ s in a..x, g s))
  have hE_ac : AbsolutelyContinuousOnInterval E a b :=
    ac_exp_of_ac ((hg.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).neg)
  have hFTC := (hw.fun_mul hE_ac).integral_deriv_eq_sub
  have hcongr : ∫ t in a..b, deriv (fun i => w i * E i) t = ∫ t in a..b, E t * r t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd, hg.ae_hasDerivAt_integral] with t hdt hgt ht_mem
    have ht_icc : t ∈ Set.uIcc a b := Set.uIoc_subset_uIcc ht_mem
    have hE_d : HasDerivAt E (-(g t) * E t) t := by
      have := (hgt ht_icc a Set.left_mem_uIcc).neg.exp
      simpa [E, mul_comm] using this
    have hprod := (hdt ht_icc).mul hE_d
    have hval : (g t * w t + r t) * E t + w t * (-(g t) * E t) = E t * r t := by ring
    exact hprod.deriv.trans hval
  rw [hcongr] at hFTC
  simpa [E, Pi.mul_apply] using hFTC.symm

private lemma ode_scalar_zero {a b x0 : ℝ} {g w : ℝ → ℝ}
    (hab : a ≤ b) (hx0 : x0 ∈ Set.Icc a b)
    (hg : IntervalIntegrable g volume a b) (hw : AbsolutelyContinuousOnInterval w a b)
    (hw0 : w x0 = 0)
    (hd : ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt w (g x * w x) x) :
    ∀ x ∈ Set.Icc a b, w x = 0 := by
  have hsub : ∀ x ∈ Set.Icc a b,
      w x * Real.exp (-(∫ t in a..x, g t)) - w a = 0 := by
    intro x hx
    have hmono : Set.uIcc a x ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl hx.2
    have := ode_scalar_formula (hg.mono_set hmono) intervalIntegrable_const (r := fun _ => 0)
      (hw.mono hmono) (by
        filter_upwards [hd] with t ht ht_mem
        simpa using ht (hmono ht_mem))
    simpa using this
  have hwa : w a = 0 := by
    have := hsub x0 hx0; rw [hw0, zero_mul, zero_sub, neg_eq_zero] at this; exact this
  intro x hx
  have := hsub x hx; rw [hwa, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_right (Real.exp_pos _).ne'

private lemma linODE_unique {a b x0 : ℝ} {f y1 z1 y2 z2 : ℝ → ℝ}
    (hab : a ≤ b) (hx0 : x0 ∈ Set.Icc a b) (hf : IntervalIntegrable f volume a b)
    (hc1 : ContinuousOn y1 (Set.Icc a b)) (hc2 : ContinuousOn z1 (Set.Icc a b))
    (hc3 : ContinuousOn y2 (Set.Icc a b)) (hc4 : ContinuousOn z2 (Set.Icc a b))
    (h1 : ∀ x ∈ Set.Icc a b, y1 x = y2 x0 + ∫ t in x0..x, z1 t ∧ z1 x = z2 x0 + ∫ t in x0..x, f t * y1 t)
    (h2 : ∀ x ∈ Set.Icc a b, y2 x = y2 x0 + ∫ t in x0..x, z2 t ∧ z2 x = z2 x0 + ∫ t in x0..x, f t * y2 t) :
    Set.EqOn y1 y2 (Set.Icc a b) ∧ Set.EqOn z1 z2 (Set.Icc a b) := by
  let w : ℝ → ℝ := fun t => 1 + |f t|
  have hw_int : IntervalIntegrable w volume a b := intervalIntegrable_abs_sub hf
  let W : ℝ → ℝ := fun x => ∫ t in x0..x, w t
  let d : ℝ → ℝ := fun x => Real.exp (-(2 * |W x|)) * (|y1 x - y2 x| + |z1 x - z2 x|)
  have hW_cont : ContinuousOn W (Set.Icc a b) := by
    have h := (hw_int.absolutelyContinuousOnInterval_intervalIntegral (c := x0) (by rwa [Set.uIcc_of_le hab])).continuousOn
    rwa [Set.uIcc_of_le hab] at h
  have hd_cont : ContinuousOn d (Set.Icc a b) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hW_cont.abs).neg).mul ((hc1.sub hc3).abs.add (hc2.sub hc4).abs)
  obtain ⟨xm, hxm_mem, hxm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x0, hx0⟩ hd_cont
  let M := d xm
  have hM_nn : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hbound : ∀ x ∈ Set.Icc a b, |y1 x - y2 x| + |z1 x - z2 x| ≤ M * Real.exp (2 * |W x|) := by
    intro x hx
    have := hxm_max hx
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos (2 * |W x|)).le
    have hmul : Real.exp (2 * |W x|) * d x = |y1 x - y2 x| + |z1 x - z2 x| := by
      dsimp [d]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hmul, mul_comm] at this; exact this
  have hhalf : M ≤ M / 2 := by
    have hd_le : ∀ x ∈ Set.Icc a b, |y1 x - y2 x| + |z1 x - z2 x| ≤ (M / 2) * Real.exp (2 * |W x|) := by
      intro x hx
      have hdy : y1 x - y2 x = ∫ t in x0..x, (z1 t - z2 t) := by
        rw [(h1 x hx).1, (h2 x hx).1, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
        · exact (hc2.mono (Set.uIcc_subset_Icc hx0 hx)).intervalIntegrable
        · exact (hc4.mono (Set.uIcc_subset_Icc hx0 hx)).intervalIntegrable
      have hdz : z1 x - z2 x = ∫ t in x0..x, f t * (y1 t - y2 t) := by
        have hsub_icc : Set.uIcc x0 x ⊆ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc hx0 hx
        rw [(h1 x hx).2, (h2 x hx).2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
        · refine intervalIntegral.integral_congr fun t _ => by ring
        · exact (hf.mono_set hsub_icc).mul_continuousOn (hc1.mono (by rw [← Set.uIcc_of_le hab]; exact hsub_icc))
        · exact (hf.mono_set hsub_icc).mul_continuousOn (hc3.mono (by rw [← Set.uIcc_of_le hab]; exact hsub_icc))
      by_cases hle : x0 ≤ x
      · have hsub_icc : Set.uIcc x0 x ⊆ Set.uIcc a b := by
          rw [Set.uIcc_of_le hle, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hx0.1 hx.2
        have hW_nn : ∀ t ∈ Set.Icc x0 x, 0 ≤ W t := fun t ht =>
          intervalIntegral.integral_nonneg ht.1 fun _ _ => by dsimp [w]; positivity
        have hsum_le : |y1 x - y2 x| + |z1 x - z2 x| ≤
            ∫ t in x0..x, w t * (M * Real.exp (2 * W t)) := by
          have hi1 : IntervalIntegrable (fun t => |z1 t - z2 t|) volume x0 x :=
            ((hc2.sub hc4).abs.mono (Set.Icc_subset_Icc hx0.1 hx.2)).intervalIntegrable_of_Icc hle
          have hi2 : IntervalIntegrable (fun t => |f t| * |y1 t - y2 t|) volume x0 x :=
            (hf.mono_set hsub_icc).norm.mul_continuousOn
              (by rw [Set.uIcc_of_le hle]; exact (hc1.sub hc3).abs.mono (Set.Icc_subset_Icc hx0.1 hx.2))
          have hiM : IntervalIntegrable (fun t => w t * (M * Real.exp (2 * W t))) volume x0 x :=
            (hw_int.mono_set hsub_icc).mul_continuousOn
              (by rw [Set.uIcc_of_le hle]; exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hW_cont.mono (Set.Icc_subset_Icc hx0.1 hx.2)))))
          calc |y1 x - y2 x| + |z1 x - z2 x|
              ≤ (∫ t in x0..x, |z1 t - z2 t|) + ∫ t in x0..x, |f t| * |y1 t - y2 t| := by
                rw [hdy, hdz]
                refine add_le_add (intervalIntegral.abs_integral_le_integral_abs hle) ?_
                calc |∫ t in x0..x, f t * (y1 t - y2 t)|
                    ≤ ∫ t in x0..x, |f t * (y1 t - y2 t)| := intervalIntegral.abs_integral_le_integral_abs hle
                  _ = ∫ t in x0..x, |f t| * |y1 t - y2 t| := by simp_rw [abs_mul]
            _ = ∫ t in x0..x, (|z1 t - z2 t| + |f t| * |y1 t - y2 t|) :=
                (intervalIntegral.integral_add hi1 hi2).symm
            _ ≤ ∫ t in x0..x, w t * (M * Real.exp (2 * W t)) := by
                refine intervalIntegral.integral_mono_on hle (hi1.add hi2) hiM fun t ht => ?_
                have ht_icc : t ∈ Set.Icc a b := ⟨le_trans hx0.1 ht.1, le_trans ht.2 hx.2⟩
                have hb := hbound t ht_icc
                rw [abs_of_nonneg (hW_nn t ht)] at hb
                have hstep' : |z1 t - z2 t| + |f t| * |y1 t - y2 t| ≤ w t * (|y1 t - y2 t| + |z1 t - z2 t|) := by
                  dsimp [w]; nlinarith [abs_nonneg (f t), abs_nonneg (y1 t - y2 t), abs_nonneg (z1 t - z2 t)]
                exact hstep'.trans (mul_le_mul_of_nonneg_left hb (by dsimp [w]; positivity))
        have heval := (integral_weight_exp hab hx0 hx hw_int).1 hle
        rw [abs_of_nonneg (hW_nn x ⟨hle, le_rfl⟩)]
        calc |y1 x - y2 x| + |z1 x - z2 x|
            ≤ ∫ t in x0..x, w t * (M * Real.exp (2 * W t)) := hsum_le
          _ = M * ∫ t in x0..x, w t * Real.exp (2 * W t) := by
              rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
          _ = M * ((Real.exp (2 * W x) - 1) / 2) := by rw [heval]
          _ ≤ (M / 2) * Real.exp (2 * W x) := by nlinarith
      · push Not at hle
        have hsub_icc : Set.uIcc x x0 ⊆ Set.uIcc a b := by
          rw [Set.uIcc_of_le hle.le, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc hx.1 hx0.2
        have hW_np : ∀ t ∈ Set.Icc x x0, W t ≤ 0 := fun t ht => by
          dsimp [W]; rw [intervalIntegral.integral_symm]
          exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ht.2 fun _ _ => by dsimp [w]; positivity)
        have hsum_le : |y1 x - y2 x| + |z1 x - z2 x| ≤
            ∫ t in x..x0, w t * (M * Real.exp (-(2 * W t))) := by
          have hi1 : IntervalIntegrable (fun t => |z1 t - z2 t|) volume x x0 :=
            ((hc2.sub hc4).abs.mono (Set.Icc_subset_Icc hx.1 hx0.2)).intervalIntegrable_of_Icc hle.le
          have hi2 : IntervalIntegrable (fun t => |f t| * |y1 t - y2 t|) volume x x0 :=
            (hf.mono_set hsub_icc).norm.mul_continuousOn
              (by rw [Set.uIcc_of_le hle.le]; exact (hc1.sub hc3).abs.mono (Set.Icc_subset_Icc hx.1 hx0.2))
          have hiM : IntervalIntegrable (fun t => w t * (M * Real.exp (-(2 * W t)))) volume x x0 :=
            (hw_int.mono_set hsub_icc).mul_continuousOn
              (by rw [Set.uIcc_of_le hle.le]; exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hW_cont.mono (Set.Icc_subset_Icc hx.1 hx0.2))).neg))
          calc |y1 x - y2 x| + |z1 x - z2 x|
              ≤ (∫ t in x..x0, |z1 t - z2 t|) + ∫ t in x..x0, |f t| * |y1 t - y2 t| := by
                rw [hdy, hdz, intervalIntegral.integral_symm x x0, abs_neg,
                    intervalIntegral.integral_symm x x0, abs_neg]
                refine add_le_add (intervalIntegral.abs_integral_le_integral_abs hle.le) ?_
                calc |∫ t in x..x0, f t * (y1 t - y2 t)|
                    ≤ ∫ t in x..x0, |f t * (y1 t - y2 t)| := intervalIntegral.abs_integral_le_integral_abs hle.le
                  _ = ∫ t in x..x0, |f t| * |y1 t - y2 t| := by simp_rw [abs_mul]
            _ = ∫ t in x..x0, (|z1 t - z2 t| + |f t| * |y1 t - y2 t|) :=
                (intervalIntegral.integral_add hi1 hi2).symm
            _ ≤ ∫ t in x..x0, w t * (M * Real.exp (-(2 * W t))) := by
                refine intervalIntegral.integral_mono_on hle.le (hi1.add hi2) hiM fun t ht => ?_
                have ht_icc : t ∈ Set.Icc a b := ⟨le_trans hx.1 ht.1, le_trans ht.2 hx0.2⟩
                have hb := hbound t ht_icc
                rw [abs_of_nonpos (hW_np t ht), mul_neg] at hb
                have hstep' : |z1 t - z2 t| + |f t| * |y1 t - y2 t| ≤ w t * (|y1 t - y2 t| + |z1 t - z2 t|) := by
                  dsimp [w]; nlinarith [abs_nonneg (f t), abs_nonneg (y1 t - y2 t), abs_nonneg (z1 t - z2 t)]
                exact hstep'.trans (mul_le_mul_of_nonneg_left hb (by dsimp [w]; positivity))
        have heval := (integral_weight_exp hab hx0 hx hw_int).2 hle.le
        rw [abs_of_nonpos (hW_np x ⟨le_rfl, hle.le⟩), mul_neg]
        calc |y1 x - y2 x| + |z1 x - z2 x|
            ≤ ∫ t in x..x0, w t * (M * Real.exp (-(2 * W t))) := hsum_le
          _ = M * ∫ t in x..x0, w t * Real.exp (-(2 * W t)) := by
              rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
          _ = M * ((Real.exp (-(2 * W x)) - 1) / 2) := by rw [heval]
          _ ≤ (M / 2) * Real.exp (-(2 * W x)) := by nlinarith
    have := hd_le xm hxm_mem
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos (-(2 * |W xm|))).le
    have hmul : Real.exp (-(2 * |W xm|)) * ((M / 2) * Real.exp (2 * |W xm|)) = M / 2 := by
      rw [← mul_assoc, mul_comm _ (M / 2), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hmul] at this; exact this
  have hM0 : M = 0 := by linarith
  have hzero : ∀ x ∈ Set.Icc a b, |y1 x - y2 x| + |z1 x - z2 x| = 0 := fun x hx =>
    le_antisymm (by simpa [hM0] using hbound x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := hzero x hx; linarith [abs_nonneg (y1 x - y2 x), abs_nonneg (z1 x - z2 x), abs_eq_zero.mp (by linarith [abs_nonneg (y1 x - y2 x), abs_nonneg (z1 x - z2 x)] : |y1 x - y2 x| = 0)]
  · have := hzero x hx; linarith [abs_nonneg (y1 x - y2 x), abs_nonneg (z1 x - z2 x), abs_eq_zero.mp (by linarith [abs_nonneg (y1 x - y2 x), abs_nonneg (z1 x - z2 x)] : |z1 x - z2 x| = 0)]


private lemma linODE_exists {a b x0 y0 z0 : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hx0 : x0 ∈ Set.Icc a b) (hf : IntervalIntegrable f volume a b) :
    ∃ y z : ℝ → ℝ, ContinuousOn y (Set.Icc a b) ∧ ContinuousOn z (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b,
        y x = y0 + ∫ t in x0..x, z t ∧
        z x = z0 + ∫ t in x0..x, f t * y t) ∧
      (∀ x ∈ Set.Icc a b,
        |y x| + |z x| ≤ 3 * (|y0| + |z0|) * Real.exp (2 * ∫ t in a..b, (1 + |f t|))) := by
  let w : ℝ → ℝ := fun t => 1 + |f t|
  have hw_int : IntervalIntegrable w volume a b := intervalIntegrable_abs_sub hf
  have hw_nn : ∀ t, 0 ≤ w t := fun t => by dsimp [w]; positivity
  let W : ℝ → ℝ := fun x => ∫ t in x0..x, w t
  have hW_ac : AbsolutelyContinuousOnInterval W a b :=
    hw_int.absolutelyContinuousOnInterval_intervalIntegral (by rwa [Set.uIcc_of_le hab])
  have hW_cont : ContinuousOn W (Set.Icc a b) := by
    have := hW_ac.continuousOn; rwa [Set.uIcc_of_le hab] at this
  have hW_le_tot : ∀ x ∈ Set.Icc a b, |W x| ≤ ∫ t in a..b, w t := by
    intro x hx
    by_cases hle : x0 ≤ x
    · have hnn : 0 ≤ W x := intervalIntegral.integral_nonneg hle fun t _ => hw_nn t
      rw [abs_of_nonneg hnn]
      exact intervalIntegral.integral_mono_interval hx0.1 hle hx.2
        (Filter.Eventually.of_forall hw_nn) hw_int
    · push Not at hle
      have hnp : W x ≤ 0 := by
        dsimp [W]; rw [intervalIntegral.integral_symm]
        exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hle.le fun t _ => hw_nn t)
      rw [abs_of_nonpos hnp]; dsimp [W]; rw [intervalIntegral.integral_symm, neg_neg]
      exact intervalIntegral.integral_mono_interval hx.1 hle.le hx0.2
        (Filter.Eventually.of_forall hw_nn) hw_int
  -- Define Picard iterates on ℝ (only used on Icc a b)
  let step : (ℝ → ℝ) × (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ) := fun p =>
    (fun x => y0 + ∫ t in x0..x, p.2 t, fun x => z0 + ∫ t in x0..x, f t * p.1 t)
  let u : ℕ → (ℝ → ℝ) × (ℝ → ℝ) := fun n => step^[n] (fun _ => y0, fun _ => z0)
  have hu_cont : ∀ n, ContinuousOn (u n).1 (Set.Icc a b) ∧ ContinuousOn (u n).2 (Set.Icc a b) := by
    intro n
    induction n with
    | zero => exact ⟨continuousOn_const, continuousOn_const⟩
    | succ n ih =>
      have hu_eq : u (n + 1) = step (u n) := Function.iterate_succ_apply' step n _
      rw [hu_eq]
      have h1 : IntervalIntegrable (u n).2 volume a b := ih.2.intervalIntegrable_of_Icc hab
      have h2 : IntervalIntegrable (fun t => f t * (u n).1 t) volume a b :=
        hf.mul_continuousOn (by rw [Set.uIcc_of_le hab]; exact ih.1)
      have hI1 := h1.absolutelyContinuousOnInterval_intervalIntegral (c := x0) (by rwa [Set.uIcc_of_le hab])
      have hI2 := h2.absolutelyContinuousOnInterval_intervalIntegral (c := x0) (by rwa [Set.uIcc_of_le hab])
      constructor
      · exact continuousOn_const.add (by have := hI1.continuousOn; rwa [Set.uIcc_of_le hab] at this)
      · exact continuousOn_const.add (by have := hI2.continuousOn; rwa [Set.uIcc_of_le hab] at this)
  have hu_diff : ∀ n x, x ∈ Set.Icc a b →
      |(u (n + 1)).1 x - (u n).1 x| + |(u (n + 1)).2 x - (u n).2 x| ≤
        (|y0| + |z0|) * ((1 / 2 : ℝ) ^ n) * Real.exp (2 * |W x|) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have h1 : (u 1).1 x - (u 0).1 x = ∫ t in x0..x, z0 := by simp [u, step]
      have h2 : (u 1).2 x - (u 0).2 x = ∫ t in x0..x, f t * y0 := by simp [u, step]
      rw [h1, h2, pow_zero, mul_one]
      have hsub_icc : Set.uIcc x0 x ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc hx0 hx
      have hbd1 : |∫ t in x0..x, z0| + |∫ t in x0..x, f t * y0| ≤ (|y0| + |z0|) * |W x| := by
        by_cases hle : x0 ≤ x
        · have hW_nn : 0 ≤ W x := intervalIntegral.integral_nonneg hle fun t _ => hw_nn t
          rw [abs_of_nonneg hW_nn]
          calc |∫ t in x0..x, z0| + |∫ t in x0..x, f t * y0|
              ≤ (∫ t in x0..x, |z0|) + ∫ t in x0..x, |f t| * |y0| := by
                refine add_le_add (intervalIntegral.abs_integral_le_integral_abs hle) ?_
                calc |∫ t in x0..x, f t * y0|
                    ≤ ∫ t in x0..x, |f t * y0| := intervalIntegral.abs_integral_le_integral_abs hle
                  _ = ∫ t in x0..x, |f t| * |y0| := by simp_rw [abs_mul]
            _ = ∫ t in x0..x, (|z0| + |f t| * |y0|) :=
                (intervalIntegral.integral_add intervalIntegrable_const ((hf.mono_set hsub_icc).norm.mul_const _)).symm
            _ ≤ ∫ t in x0..x, w t * (|y0| + |z0|) := by
                refine intervalIntegral.integral_mono_on hle
                  (intervalIntegrable_const.add ((hf.mono_set hsub_icc).norm.mul_const _))
                  ((hw_int.mono_set hsub_icc).mul_const _) fun t _ => by
                  dsimp [w]; nlinarith [abs_nonneg (f t), abs_nonneg y0, abs_nonneg z0]
            _ = (|y0| + |z0|) * W x := by rw [intervalIntegral.integral_mul_const, mul_comm]
        · push Not at hle
          have hW_np : W x ≤ 0 := by
            dsimp [W]; rw [intervalIntegral.integral_symm]
            exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hle.le fun t _ => hw_nn t)
          have hW_eq : |W x| = ∫ t in x..x0, w t := by
            rw [abs_of_nonpos hW_np]; dsimp [W]; rw [intervalIntegral.integral_symm x0 x]
          rw [hW_eq]
          rw [show |∫ t in x0..x, f t * y0| = |∫ t in x..x0, f t * y0| by rw [intervalIntegral.integral_symm x x0, abs_neg]]
          rw [show |∫ t in x0..x, z0| = |∫ t in x..x0, z0| by rw [intervalIntegral.integral_symm x x0, abs_neg]]
          calc |∫ t in x..x0, z0| + |∫ t in x..x0, f t * y0|
              ≤ (∫ t in x..x0, |z0|) + ∫ t in x..x0, |f t| * |y0| := by
                refine add_le_add (intervalIntegral.abs_integral_le_integral_abs hle.le) ?_
                calc |∫ t in x..x0, f t * y0|
                    ≤ ∫ t in x..x0, |f t * y0| := intervalIntegral.abs_integral_le_integral_abs hle.le
                  _ = ∫ t in x..x0, |f t| * |y0| := by simp_rw [abs_mul]
            _ = ∫ t in x..x0, (|z0| + |f t| * |y0|) :=
                (intervalIntegral.integral_add intervalIntegrable_const ((hf.mono_set (by rwa [Set.uIcc_comm] at hsub_icc)).norm.mul_const _)).symm
            _ ≤ ∫ t in x..x0, w t * (|y0| + |z0|) := by
                have hsub_s : Set.uIcc x x0 ⊆ Set.uIcc a b := by rwa [Set.uIcc_comm]
                refine intervalIntegral.integral_mono_on hle.le
                  (intervalIntegrable_const.add ((hf.mono_set hsub_s).norm.mul_const _))
                  ((hw_int.mono_set hsub_s).mul_const _) fun t _ => by
                  dsimp [w]; nlinarith [abs_nonneg (f t), abs_nonneg y0, abs_nonneg z0]
            _ = (|y0| + |z0|) * ∫ t in x..x0, w t := by rw [intervalIntegral.integral_mul_const, mul_comm]
      have hexp_ge : |W x| ≤ Real.exp (2 * |W x|) := by
        have := Real.add_one_le_exp (2 * |W x|); linarith [abs_nonneg (W x)]
      exact hbd1.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
    | succ n ih =>
      intro x hx
      have hsub_icc : Set.uIcc x0 x ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc hx0 hx
      have hsu1 : u (n + 2) = step (u (n + 1)) := Function.iterate_succ_apply' step (n + 1) _
      have hsu0 : u (n + 1) = step (u n) := Function.iterate_succ_apply' step n _
      have hc_n := hu_cont n
      have hc_n1 := hu_cont (n + 1)
      have hsub_c : Set.uIcc x0 x ⊆ Set.Icc a b := Set.uIcc_of_le hab ▸ hsub_icc
      have hdy : (u (n + 2)).1 x - (u (n + 1)).1 x = ∫ t in x0..x, ((u (n + 1)).2 t - (u n).2 t) := by
        have h1 : (u (n + 2)).1 x = y0 + ∫ t in x0..x, (u (n + 1)).2 t := by rw [hsu1]
        have h2 : (u (n + 1)).1 x = y0 + ∫ t in x0..x, (u n).2 t := by rw [hsu0]
        rw [h1, h2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
        · exact (hc_n1.2.mono hsub_c).intervalIntegrable
        · exact (hc_n.2.mono hsub_c).intervalIntegrable
      have hdz : (u (n + 2)).2 x - (u (n + 1)).2 x = ∫ t in x0..x, f t * ((u (n + 1)).1 t - (u n).1 t) := by
        have h1 : (u (n + 2)).2 x = z0 + ∫ t in x0..x, f t * (u (n + 1)).1 t := by rw [hsu1]
        have h2 : (u (n + 1)).2 x = z0 + ∫ t in x0..x, f t * (u n).1 t := by rw [hsu0]
        rw [h1, h2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
        · exact intervalIntegral.integral_congr fun t _ => by ring
        · exact (hf.mono_set hsub_icc).mul_continuousOn (hc_n1.1.mono hsub_c)
        · exact (hf.mono_set hsub_icc).mul_continuousOn (hc_n.1.mono hsub_c)
      let C := (|y0| + |z0|) * ((1 / 2 : ℝ) ^ n)
      have hC_nn : 0 ≤ C := by dsimp [C]; positivity
      by_cases hle : x0 ≤ x
      · have hW_nn : ∀ t ∈ Set.Icc x0 x, 0 ≤ W t := fun t ht =>
          intervalIntegral.integral_nonneg ht.1 fun _ _ => hw_nn _
        have hi1 : IntervalIntegrable (fun t => |(u (n + 1)).2 t - (u n).2 t|) volume x0 x :=
          ((hc_n1.2.sub hc_n.2).abs.mono (Set.Icc_subset_Icc hx0.1 hx.2)).intervalIntegrable_of_Icc hle
        have hi2 : IntervalIntegrable (fun t => |f t| * |(u (n + 1)).1 t - (u n).1 t|) volume x0 x :=
          (hf.mono_set hsub_icc).norm.mul_continuousOn
            (by rw [Set.uIcc_of_le hle]; exact (hc_n1.1.sub hc_n.1).abs.mono (Set.Icc_subset_Icc hx0.1 hx.2))
        have hiM : IntervalIntegrable (fun t => w t * (C * Real.exp (2 * W t))) volume x0 x :=
          (hw_int.mono_set hsub_icc).mul_continuousOn
            (by rw [Set.uIcc_of_le hle]; exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hW_cont.mono (Set.Icc_subset_Icc hx0.1 hx.2)))))
        have heval := (integral_weight_exp hab hx0 hx hw_int).1 hle
        rw [abs_of_nonneg (hW_nn x ⟨hle, le_rfl⟩)]
        calc |(u (n + 2)).1 x - (u (n + 1)).1 x| + |(u (n + 2)).2 x - (u (n + 1)).2 x|
            ≤ (∫ t in x0..x, |(u (n + 1)).2 t - (u n).2 t|) +
                ∫ t in x0..x, |f t| * |(u (n + 1)).1 t - (u n).1 t| := by
              rw [hdy, hdz]
              refine add_le_add (intervalIntegral.abs_integral_le_integral_abs hle) ?_
              calc |∫ t in x0..x, f t * ((u (n + 1)).1 t - (u n).1 t)|
                  ≤ ∫ t in x0..x, |f t * ((u (n + 1)).1 t - (u n).1 t)| :=
                    intervalIntegral.abs_integral_le_integral_abs hle
                _ = ∫ t in x0..x, |f t| * |(u (n + 1)).1 t - (u n).1 t| := by simp_rw [abs_mul]
          _ = ∫ t in x0..x, (|(u (n + 1)).2 t - (u n).2 t| + |f t| * |(u (n + 1)).1 t - (u n).1 t|) :=
              (intervalIntegral.integral_add hi1 hi2).symm
          _ ≤ ∫ t in x0..x, w t * (C * Real.exp (2 * W t)) := by
              refine intervalIntegral.integral_mono_on hle (hi1.add hi2) hiM fun t ht => ?_
              have ht_icc : t ∈ Set.Icc a b := ⟨le_trans hx0.1 ht.1, le_trans ht.2 hx.2⟩
              have hb := ih t ht_icc
              rw [abs_of_nonneg (hW_nn t ht)] at hb
              have h1 : |(u (n + 1)).2 t - (u n).2 t| + |f t| * |(u (n + 1)).1 t - (u n).1 t| ≤
                  w t * (|(u (n + 1)).1 t - (u n).1 t| + |(u (n + 1)).2 t - (u n).2 t|) := by
                dsimp [w]; nlinarith [abs_nonneg (f t), abs_nonneg ((u (n + 1)).1 t - (u n).1 t), abs_nonneg ((u (n + 1)).2 t - (u n).2 t)]
              exact h1.trans (mul_le_mul_of_nonneg_left hb (hw_nn t))
          _ = C * ∫ t in x0..x, w t * Real.exp (2 * W t) := by
              rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
          _ = C * ((Real.exp (2 * W x) - 1) / 2) := by rw [heval]
          _ ≤ (|y0| + |z0|) * (1 / 2) ^ (n + 1) * Real.exp (2 * W x) := by
              dsimp [C]; rw [pow_succ]; nlinarith
      · push Not at hle
        have hW_np : ∀ t ∈ Set.Icc x x0, W t ≤ 0 := fun t ht => by
          dsimp [W]; rw [intervalIntegral.integral_symm]
          exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ht.2 fun _ _ => hw_nn _)
        have hi1 : IntervalIntegrable (fun t => |(u (n + 1)).2 t - (u n).2 t|) volume x x0 :=
          ((hc_n1.2.sub hc_n.2).abs.mono (Set.Icc_subset_Icc hx.1 hx0.2)).intervalIntegrable_of_Icc hle.le
        have hsub_icc_neg : Set.uIcc x x0 ⊆ Set.uIcc a b := Set.uIcc_comm x0 x ▸ hsub_icc
        have hi2 : IntervalIntegrable (fun t => |f t| * |(u (n + 1)).1 t - (u n).1 t|) volume x x0 :=
          (hf.mono_set hsub_icc_neg).norm.mul_continuousOn
            (by rw [Set.uIcc_of_le hle.le]; exact (hc_n1.1.sub hc_n.1).abs.mono (Set.Icc_subset_Icc hx.1 hx0.2))
        have hiM : IntervalIntegrable (fun t => w t * (C * Real.exp (-(2 * W t)))) volume x x0 :=
          (hw_int.mono_set hsub_icc_neg).mul_continuousOn
            (by rw [Set.uIcc_of_le hle.le]; exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hW_cont.mono (Set.Icc_subset_Icc hx.1 hx0.2))).neg))
        have heval := (integral_weight_exp hab hx0 hx hw_int).2 hle.le
        rw [abs_of_nonpos (hW_np x ⟨le_rfl, hle.le⟩), mul_neg]
        calc |(u (n + 2)).1 x - (u (n + 1)).1 x| + |(u (n + 2)).2 x - (u (n + 1)).2 x|
            ≤ (∫ t in x..x0, |(u (n + 1)).2 t - (u n).2 t|) +
                ∫ t in x..x0, |f t| * |(u (n + 1)).1 t - (u n).1 t| := by
              rw [hdy, hdz, intervalIntegral.integral_symm x x0, abs_neg,
                  intervalIntegral.integral_symm x x0, abs_neg]
              refine add_le_add (intervalIntegral.abs_integral_le_integral_abs hle.le) ?_
              calc |∫ t in x..x0, f t * ((u (n + 1)).1 t - (u n).1 t)|
                  ≤ ∫ t in x..x0, |f t * ((u (n + 1)).1 t - (u n).1 t)| :=
                    intervalIntegral.abs_integral_le_integral_abs hle.le
                _ = ∫ t in x..x0, |f t| * |(u (n + 1)).1 t - (u n).1 t| := by simp_rw [abs_mul]
          _ = ∫ t in x..x0, (|(u (n + 1)).2 t - (u n).2 t| + |f t| * |(u (n + 1)).1 t - (u n).1 t|) :=
              (intervalIntegral.integral_add hi1 hi2).symm
          _ ≤ ∫ t in x..x0, w t * (C * Real.exp (-(2 * W t))) := by
              refine intervalIntegral.integral_mono_on hle.le (hi1.add hi2) hiM fun t ht => ?_
              have ht_icc : t ∈ Set.Icc a b := ⟨le_trans hx.1 ht.1, le_trans ht.2 hx0.2⟩
              have hb := ih t ht_icc
              rw [abs_of_nonpos (hW_np t ht), mul_neg] at hb
              have h1 : |(u (n + 1)).2 t - (u n).2 t| + |f t| * |(u (n + 1)).1 t - (u n).1 t| ≤
                  w t * (|(u (n + 1)).1 t - (u n).1 t| + |(u (n + 1)).2 t - (u n).2 t|) := by
                dsimp [w]; nlinarith [abs_nonneg (f t), abs_nonneg ((u (n + 1)).1 t - (u n).1 t), abs_nonneg ((u (n + 1)).2 t - (u n).2 t)]
              exact h1.trans (mul_le_mul_of_nonneg_left hb (hw_nn t))
          _ = C * ∫ t in x..x0, w t * Real.exp (-(2 * W t)) := by
              rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
          _ = C * ((Real.exp (-(2 * W x)) - 1) / 2) := by rw [heval]
          _ ≤ (|y0| + |z0|) * (1 / 2) ^ (n + 1) * Real.exp (-(2 * W x)) := by
              dsimp [C]; rw [pow_succ]; nlinarith
  -- Package into BoundedContinuousFunction (Set.Icc a b) ℝ
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Y : ℕ → BoundedContinuousFunction (Set.Icc a b) ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => (u n).1 x.1, continuousOn_iff_continuous_domRestrict.mp (hu_cont n).1⟩
  let Z : ℕ → BoundedContinuousFunction (Set.Icc a b) ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => (u n).2 x.1, continuousOn_iff_continuous_domRestrict.mp (hu_cont n).2⟩
  let K := (|y0| + |z0|) * Real.exp (2 * ∫ t in a..b, w t)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hY_step : ∀ n, dist (Y n) (Y (n + 1)) ≤ K * (1 / 2 : ℝ) ^ n := fun n => by
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x => ?_
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := hu_diff n x.1 x.2
    have h2 : Real.exp (2 * |W x.1|) ≤ Real.exp (2 * ∫ t in a..b, w t) :=
      Real.exp_le_exp.mpr (by linarith [hW_le_tot x.1 x.2])
    have h3 : |(u (n + 1)).1 x.1 - (u n).1 x.1| ≤ (|y0| + |z0|) * (1 / 2) ^ n * Real.exp (2 * |W x.1|) := by
      linarith [abs_nonneg ((u (n + 1)).2 x.1 - (u n).2 x.1)]
    exact h3.trans (by
      dsimp [K]
      have h1 : (|y0| + |z0|) * (1 / 2 : ℝ) ^ n * Real.exp (2 * |W x.1|) ≤
          (|y0| + |z0|) * (1 / 2 : ℝ) ^ n * Real.exp (2 * ∫ t in a..b, w t) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith [h1])
  have hZ_step : ∀ n, dist (Z n) (Z (n + 1)) ≤ K * (1 / 2 : ℝ) ^ n := fun n => by
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x => ?_
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := hu_diff n x.1 x.2
    have h2 : Real.exp (2 * |W x.1|) ≤ Real.exp (2 * ∫ t in a..b, w t) :=
      Real.exp_le_exp.mpr (by linarith [hW_le_tot x.1 x.2])
    have h3 : |(u (n + 1)).2 x.1 - (u n).2 x.1| ≤ (|y0| + |z0|) * (1 / 2) ^ n * Real.exp (2 * |W x.1|) := by
      linarith [abs_nonneg ((u (n + 1)).1 x.1 - (u n).1 x.1)]
    exact h3.trans (by
      dsimp [K]
      have h1 : (|y0| + |z0|) * (1 / 2 : ℝ) ^ n * Real.exp (2 * |W x.1|) ≤
          (|y0| + |z0|) * (1 / 2 : ℝ) ^ n * Real.exp (2 * ∫ t in a..b, w t) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith [h1])
  obtain ⟨Ylim, hYlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) K (by norm_num) hY_step)
  obtain ⟨Zlim, hZlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) K (by norm_num) hZ_step)
  let y : ℝ → ℝ := fun x => if hx : x ∈ Set.Icc a b then Ylim ⟨x, hx⟩ else 0
  let z : ℝ → ℝ := fun x => if hx : x ∈ Set.Icc a b then Zlim ⟨x, hx⟩ else 0
  have hy_cont : ContinuousOn y (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.Icc a b).domRestrict y = Ylim := funext fun ⟨x, hx⟩ => by dsimp [y]; rw [dif_pos hx]
    rw [hfun]; exact Ylim.continuous
  have hz_cont : ContinuousOn z (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.Icc a b).domRestrict z = Zlim := funext fun ⟨x, hx⟩ => by dsimp [z]; rw [dif_pos hx]
    rw [hfun]; exact Zlim.continuous
  have hY_pt : ∀ x ∈ Set.Icc a b, Tendsto (fun n => (u n).1 x) atTop (𝓝 (y x)) := fun x hx => by
    have h := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hYlim).tendsto_at ⟨x, hx⟩
    have hyx : y x = Ylim ⟨x, hx⟩ := by dsimp [y]; rw [dif_pos hx]
    rw [hyx]; exact h
  have hZ_pt : ∀ x ∈ Set.Icc a b, Tendsto (fun n => (u n).2 x) atTop (𝓝 (z x)) := fun x hx => by
    have h := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hZlim).tendsto_at ⟨x, hx⟩
    have hzx : z x = Zlim ⟨x, hx⟩ := by dsimp [z]; rw [dif_pos hx]
    rw [hzx]; exact h
  have hsum_n : ∀ n t, t ∈ Set.Icc a b → |(u n).1 t| + |(u n).2 t| ≤ 3 * K := by
    intro n t ht
    have hsum_diff : ∀ m, (|(u m).1 t - (u 0).1 t| + |(u m).2 t - (u 0).2 t|) ≤
        ∑ k ∈ Finset.range m, (|(u (k + 1)).1 t - (u k).1 t| + |(u (k + 1)).2 t - (u k).2 t|) := by
      intro m
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ]
        linarith [abs_sub_le ((u (k + 1)).1 t) ((u k).1 t) ((u 0).1 t),
                  abs_sub_le ((u (k + 1)).2 t) ((u k).2 t) ((u 0).2 t)]
    have hgeom : ∑ k ∈ Finset.range n, (|(u (k + 1)).1 t - (u k).1 t| + |(u (k + 1)).2 t - (u k).2 t|) ≤ 2 * K := by
      calc ∑ k ∈ Finset.range n, (|(u (k + 1)).1 t - (u k).1 t| + |(u (k + 1)).2 t - (u k).2 t|)
          ≤ ∑ k ∈ Finset.range n, K * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum fun k _ => by
            have h1 := hu_diff k t ht
            have h2 : Real.exp (2 * |W t|) ≤ Real.exp (2 * ∫ s in a..b, w s) :=
              Real.exp_le_exp.mpr (by linarith [hW_le_tot t ht])
            exact h1.trans (by
              dsimp [K]
              have hle' : (|y0| + |z0|) * (1 / 2 : ℝ) ^ k * Real.exp (2 * |W t|) ≤
                  (|y0| + |z0|) * (1 / 2 : ℝ) ^ k * Real.exp (2 * ∫ s in a..b, w s) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
              linarith)
        _ = K * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := (Finset.mul_sum ..).symm
        _ ≤ K * 2 := mul_le_mul_of_nonneg_left (by simpa [one_div] using sum_geometric_two_le n) hK_nn
        _ = 2 * K := mul_comm _ _
    have h0_le : |y0| + |z0| ≤ K := by
      dsimp [K]
      have h1 : 1 ≤ Real.exp (2 * ∫ s in a..b, w s) :=
        Real.one_le_exp (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab fun s _ => hw_nn s))
      have h2 := mul_le_mul_of_nonneg_left h1 (add_nonneg (abs_nonneg y0) (abs_nonneg z0))
      linarith [h2]
    have h1 := abs_sub_abs_le_abs_sub ((u n).1 t) ((u 0).1 t)
    have h2 := abs_sub_abs_le_abs_sub ((u n).2 t) ((u 0).2 t)
    have h01 : (u 0).1 t = y0 := rfl
    have h02 : (u 0).2 t = z0 := rfl
    rw [h01] at h1; rw [h02] at h2
    have hsd := hsum_diff n
    rw [h01, h02] at hsd
    linarith [h1, h2, hsd, hgeom, h0_le]
  have h_eq : ∀ x ∈ Set.Icc a b, y x = y0 + ∫ t in x0..x, z t ∧ z x = z0 + ∫ t in x0..x, f t * y t := by
    intro x hx
    have hsub_icc : Set.uIcc x0 x ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc hx0 hx
    have hsub_icc' : Set.uIcc x0 x ⊆ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at hsub_icc
    constructor
    · have hRHS : Tendsto (fun n => y0 + ∫ t in x0..x, (u n).2 t) atTop (𝓝 (y0 + ∫ t in x0..x, z t)) := by
        refine tendsto_const_nhds.add ?_
        exact intervalIntegral_tendsto_dom_forall (bound := fun _ => 3 * K)
          (fun n => (((hu_cont n).2.mono hsub_icc').aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
          intervalIntegrable_const
          (fun n t ht => by
            rw [Real.norm_eq_abs]
            have h := hsum_n n t (hsub_icc' (Set.uIoc_subset_uIcc ht))
            linarith [abs_nonneg ((u n).1 t)])
          (fun t ht => hZ_pt t (hsub_icc' (Set.uIoc_subset_uIcc ht)))
      have hLHS : Tendsto (fun n => (u (n + 1)).1 x) atTop (𝓝 (y x)) := (hY_pt x hx).comp (tendsto_add_atTop_nat 1)
      have hEq : (fun n => (u (n + 1)).1 x) = fun n => y0 + ∫ t in x0..x, (u n).2 t := by
        ext n; dsimp only [u]; rw [Function.iterate_succ_apply']
      exact tendsto_nhds_unique hLHS (hEq ▸ hRHS)
    · have hRHS : Tendsto (fun n => z0 + ∫ t in x0..x, f t * (u n).1 t) atTop (𝓝 (z0 + ∫ t in x0..x, f t * y t)) := by
        refine tendsto_const_nhds.add ?_
        exact intervalIntegral_tendsto_dom_forall (bound := fun t => |f t| * (3 * K))
          (fun n => ii_aem ((hf.mono_set hsub_icc).mul_continuousOn ((hu_cont n).1.mono hsub_icc')))
          ((hf.mono_set hsub_icc).norm.mul_const (3 * K))
          (fun n t ht => by
            rw [Real.norm_eq_abs, abs_mul]
            have h := hsum_n n t (hsub_icc' (Set.uIoc_subset_uIcc ht))
            exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg ((u n).2 t)]) (abs_nonneg _))
          (fun t ht => tendsto_const_nhds.mul (hY_pt t (hsub_icc' (Set.uIoc_subset_uIcc ht))))
      have hLHS : Tendsto (fun n => (u (n + 1)).2 x) atTop (𝓝 (z x)) := (hZ_pt x hx).comp (tendsto_add_atTop_nat 1)
      have hEq : (fun n => (u (n + 1)).2 x) = fun n => z0 + ∫ t in x0..x, f t * (u n).1 t := by
        ext n; dsimp only [u]; rw [Function.iterate_succ_apply']
      exact tendsto_nhds_unique hLHS (hEq ▸ hRHS)
  have hbd : ∀ x ∈ Set.Icc a b, |y x| + |z x| ≤ 3 * (|y0| + |z0|) * Real.exp (2 * ∫ t in a..b, (1 + |f t|)) := fun x hx => by
    have := le_of_tendsto ((hY_pt x hx).abs.add (hZ_pt x hx).abs) (Filter.Eventually.of_forall fun n => hsum_n n x hx)
    dsimp [K, w] at this; linarith
  exact ⟨y, z, hy_cont, hz_cont, h_eq, hbd⟩


private lemma linODE_nonvanishing {f y z : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hy : ContinuousOn y (Set.Icc (0 : ℝ) 1)) (hz : ContinuousOn z (Set.Icc (0 : ℝ) 1))
    (hODE : ∀ x ∈ Set.Icc (0 : ℝ) 1, y x = ∫ t in 0..x, z t ∧ z x = 1 + ∫ t in 0..x, f t * y t) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < y x ^ 2 + z x ^ 2 := by
  intro x0 hx0
  by_contra hnp
  have h0 : y x0 ^ 2 + z x0 ^ 2 = 0 := le_antisymm (not_lt.mp hnp) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hy0 : y x0 = 0 := by nlinarith [sq_nonneg (y x0), sq_nonneg (z x0)]
  have hz0 : z x0 = 0 := by nlinarith [sq_nonneg (y x0), sq_nonneg (z x0)]
  have hshift : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      y x = (0 : ℝ) + ∫ t in x0..x, z t ∧ z x = (0 : ℝ) + ∫ t in x0..x, f t * y t := by
    intro x hx
    have hsub1 : Set.uIcc 0 x0 ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le hx0.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl hx0.2
    have hsub2 : Set.uIcc x0 x ⊆ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Set.uIcc_subset_Icc hx0 hx
    have hi_z : IntervalIntegrable z volume 0 1 := hz.intervalIntegrable_of_Icc (by norm_num)
    have hi_fy : IntervalIntegrable (fun t => f t * y t) volume 0 1 :=
      hf.mul_continuousOn (by rwa [Set.uIcc_of_le (by norm_num)])
    constructor
    · have := intervalIntegral.integral_add_adjacent_intervals (hi_z.mono_set hsub1) (hi_z.mono_set hsub2)
      rw [← (hODE x0 hx0).1, hy0, zero_add, ← (hODE x hx).1] at this; linarith
    · have := intervalIntegral.integral_add_adjacent_intervals (hi_fy.mono_set hsub1) (hi_fy.mono_set hsub2)
      have hz_eq := (hODE x0 hx0).2; rw [hz0] at hz_eq
      have hzx := (hODE x hx).2
      linarith
  have ⟨hyeq, hzeq⟩ := linODE_unique (a := 0) (b := 1) (x0 := x0) (by norm_num) hx0 hf
    hy hz continuousOn_const continuousOn_const hshift (fun _ _ => by simp)
  have h1 : z 0 = 0 := hzeq ⟨le_rfl, by norm_num⟩
  have h2 : z 0 = 1 := by simpa using (hODE 0 ⟨le_rfl, by norm_num⟩).2
  linarith

private lemma linODE_01_exists {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ∃ y z : ℝ → ℝ, ContinuousOn y (Set.Icc (0 : ℝ) 1) ∧ ContinuousOn z (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, y x = ∫ t in 0..x, z t ∧ z x = 1 + ∫ t in 0..x, f t * y t) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |y x| + |z x| ≤ 3 * Real.exp (2 * ∫ t in (0 : ℝ)..1, (1 + |f t|))) := by
  obtain ⟨y, z, hy, hz, hODE, hbd⟩ :=
    linODE_exists (a := 0) (b := 1) (x0 := 0) (y0 := 0) (z0 := 1) (by norm_num) ⟨le_rfl, by norm_num⟩ hf
  exact ⟨y, z, hy, hz, fun x hx => by simpa using hODE x hx, fun x hx => by simpa using hbd x hx⟩

private noncomputable def linY (f : ℝ → ℝ) : ℝ → ℝ :=
  if h : IntervalIntegrable f volume 0 1 then Classical.choose (linODE_01_exists h) else fun _ => 0

private noncomputable def linZ (f : ℝ → ℝ) : ℝ → ℝ :=
  if h : IntervalIntegrable f volume 0 1 then Classical.choose (Classical.choose_spec (linODE_01_exists h)) else fun _ => 1

private noncomputable def pruferR (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (linY f x ^ 2 + linZ f x ^ 2)

private noncomputable def pruferTheta (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (linZ f t ^ 2 - f t * linY f t ^ 2) / (linY f t ^ 2 + linZ f t ^ 2)

private lemma linSol_spec {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ContinuousOn (linY f) (Set.Icc (0 : ℝ) 1) ∧ ContinuousOn (linZ f) (Set.Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, linY f x = ∫ t in 0..x, linZ f t ∧ linZ f x = 1 + ∫ t in 0..x, f t * linY f t) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < linY f x ^ 2 + linZ f x ^ 2) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, |linY f x| + |linZ f x| ≤ 3 * Real.exp (2 * ∫ t in (0 : ℝ)..1, (1 + |f t|))) := by
  have hs := Classical.choose_spec (Classical.choose_spec (linODE_01_exists hf))
  have hy_eq : linY f = Classical.choose (linODE_01_exists hf) := dif_pos hf
  have hz_eq : linZ f = Classical.choose (Classical.choose_spec (linODE_01_exists hf)) := dif_pos hf
  rw [hy_eq, hz_eq]
  exact ⟨hs.1, hs.2.1, hs.2.2.1, linODE_nonvanishing hf hs.1 hs.2.1 hs.2.2.1, hs.2.2.2⟩

private lemma linSol_eq_of_isSol {f y z : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hy : ContinuousOn y (Set.Icc (0 : ℝ) 1)) (hz : ContinuousOn z (Set.Icc (0 : ℝ) 1))
    (hODE : ∀ x ∈ Set.Icc (0 : ℝ) 1, y x = ∫ t in 0..x, z t ∧ z x = 1 + ∫ t in 0..x, f t * y t) :
    Set.EqOn y (linY f) (Set.Icc (0 : ℝ) 1) ∧ Set.EqOn z (linZ f) (Set.Icc (0 : ℝ) 1) := by
  have hs := linSol_spec hf
  exact linODE_unique (a := 0) (b := 1) (x0 := 0) (by norm_num) ⟨le_rfl, by norm_num⟩ hf
    hy hz hs.1 hs.2.1
    (fun x hx => by
      have h0 := hs.2.2.1 0 ⟨le_rfl, by norm_num⟩
      simp only [intervalIntegral.integral_same, add_zero] at h0
      rw [h0.1, h0.2]; simpa using hODE x hx)
    (fun x hx => by
      have h0 := hs.2.2.1 0 ⟨le_rfl, by norm_num⟩
      simp only [intervalIntegral.integral_same, add_zero] at h0
      rw [h0.1, h0.2]; simpa using hs.2.2.1 x hx)

private lemma prufer_rep {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    AbsolutelyContinuousOnInterval (pruferTheta f) 0 1 ∧
    pruferTheta f 0 = 0 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      linY f x = pruferR f x * Real.sin (pruferTheta f x) ∧
      linZ f x = pruferR f x * Real.cos (pruferTheta f x)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      pruferTheta f x = ∫ t in (0 : ℝ)..x,
        (Real.cos (pruferTheta f t) ^ 2 - f t * Real.sin (pruferTheta f t) ^ 2)) := by
  have ⟨hy_c, hz_c, hODE, hpos, _⟩ := linSol_spec hf
  let y := linY f
  let z := linZ f
  let r2 : ℝ → ℝ := fun t => y t ^ 2 + z t ^ 2
  have hr2_c : ContinuousOn r2 (Set.Icc (0 : ℝ) 1) := (hy_c.pow 2).add (hz_c.pow 2)
  have hinv_c : ContinuousOn (fun t => (r2 t)⁻¹) (Set.Icc (0 : ℝ) 1) := hr2_c.inv₀ fun t ht => (hpos t ht).ne'
  let θ' : ℝ → ℝ := fun t => (z t ^ 2 - f t * y t ^ 2) / r2 t
  have hθ'_int : IntervalIntegrable θ' volume 0 1 := by
    have hnum : IntervalIntegrable (fun t => z t ^ 2 - f t * y t ^ 2) volume 0 1 :=
      ((hz_c.pow 2).intervalIntegrable_of_Icc (by norm_num)).sub
        (hf.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c.pow 2))
    simpa [θ', div_eq_mul_inv] using hnum.mul_continuousOn (by rwa [Set.uIcc_of_le (by norm_num)])
  have hθ_ac : AbsolutelyContinuousOnInterval (pruferTheta f) 0 1 :=
    hθ'_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have hy_ac : AbsolutelyContinuousOnInterval y 0 1 := by
    have := (hz_c.intervalIntegrable_of_Icc (by norm_num)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
    exact ac_congr_uIcc this fun x hx => by rw [Set.uIcc_of_le (by norm_num)] at hx; exact (hODE x hx).1.symm
  have hz_ac : AbsolutelyContinuousOnInterval z 0 1 := by
    have := (hf.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
    exact ac_congr_uIcc (ac_const (1 : ℝ) 0 1 |>.add this) fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; exact (hODE x hx).2.symm
  let w1 : ℝ → ℝ := fun t => z t * Real.sin (pruferTheta f t) - y t * Real.cos (pruferTheta f t)
  have hw1_ac : AbsolutelyContinuousOnInterval w1 0 1 :=
    (hz_ac.fun_mul (ac_sin_of_ac hθ_ac)).sub (hy_ac.fun_mul (ac_cos_of_ac hθ_ac))
  have hw1_0 : w1 0 = 0 := by
    have h0 := hODE 0 ⟨le_rfl, by norm_num⟩
    simp [w1, y, z, pruferTheta, h0.1, h0.2]
  let g : ℝ → ℝ := fun t => y t * z t * (1 + f t) / r2 t
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have h1 : IntervalIntegrable (fun t => 1 + f t) volume 0 1 := intervalIntegrable_const.add hf
    have hc : ContinuousOn (fun t => y t * z t / r2 t) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact ((hy_c.mul hz_c).mul hinv_c).congr fun t _ => by dsimp [Pi.mul_apply]; ring
    simpa [g, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.mul_continuousOn hc
  have hw1_d : ∀ᵐ x, x ∈ Set.uIcc 0 1 → HasDerivAt w1 (g x * w1 x) x := by
    have hy_int : IntervalIntegrable z volume 0 1 := hz_c.intervalIntegrable_of_Icc (by norm_num)
    have hz_int : IntervalIntegrable (fun t => f t * y t) volume 0 1 :=
      hf.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c)
    filter_upwards [hy_int.ae_hasDerivAt_integral, hz_int.ae_hasDerivAt_integral,
      hθ'_int.ae_hasDerivAt_integral, ae_ne_zero_one]
      with x hdx hdz hdθ hne hx_mem
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num)] at hx_mem
      exact ⟨lt_of_le_of_ne hx_mem.1 hne.1.symm, lt_of_le_of_ne hx_mem.2 hne.2⟩
    have hye : HasDerivAt y (z x) x :=
      (hdx hx_mem 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hx_ioo.1 hx_ioo.2] with t ht
        exact (hODE t ⟨ht.1.le, ht.2.le⟩).1)
    have hze : HasDerivAt z (f x * y x) x := by
      have := (hasDerivAt_const x (1 : ℝ)).add (hdz hx_mem 0 Set.left_mem_uIcc)
      rw [zero_add] at this
      exact this.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hx_ioo.1 hx_ioo.2] with t ht
        exact (hODE t ⟨ht.1.le, ht.2.le⟩).2)
    have hθe : HasDerivAt (pruferTheta f) (θ' x) x := hdθ hx_mem 0 Set.left_mem_uIcc
    have hw_d := (hze.mul hθe.sin).sub (hye.mul hθe.cos)
    have hval : (f x * y x * Real.sin (pruferTheta f x) + z x * (Real.cos (pruferTheta f x) * θ' x)) -
        (z x * Real.cos (pruferTheta f x) + y x * (-Real.sin (pruferTheta f x) * θ' x)) = g x * w1 x := by
      have hne_r : y x ^ 2 + z x ^ 2 ≠ 0 := (hpos x ⟨hx_ioo.1.le, hx_ioo.2.le⟩).ne'
      dsimp [θ', g, w1, r2]; field_simp [hne_r]; ring
    rwa [hval] at hw_d
  have hw1_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, w1 x = 0 :=
    ode_scalar_zero (by norm_num) ⟨le_rfl, by norm_num⟩ hg_int hw1_ac hw1_0 hw1_d
  let w2 : ℝ → ℝ := fun t => y t * Real.sin (pruferTheta f t) + z t * Real.cos (pruferTheta f t)
  have hw2_sq : ∀ x ∈ Set.Icc (0 : ℝ) 1, w2 x ^ 2 = r2 x := fun x hx => by
    have h1 := hw1_zero x hx
    have h2 : w2 x ^ 2 + w1 x ^ 2 = r2 x * (Real.sin (pruferTheta f x) ^ 2 + Real.cos (pruferTheta f x) ^ 2) := by
      dsimp [w1, w2, r2]; ring
    rw [h1, zero_pow (by norm_num), add_zero, Real.sin_sq_add_cos_sq, mul_one] at h2
    exact h2
  have hw2_c : ContinuousOn w2 (Set.Icc (0 : ℝ) 1) :=
    (hy_c.mul (by have := hθ_ac.continuousOn; rw [Set.uIcc_of_le (by norm_num)] at this; exact Real.continuous_sin.comp_continuousOn this)).add
    (hz_c.mul (by have := hθ_ac.continuousOn; rw [Set.uIcc_of_le (by norm_num)] at this; exact Real.continuous_cos.comp_continuousOn this))
  have hw2_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < w2 x := by
    intro x hx
    by_contra hnp
    have h0_pos : 0 < w2 0 := by
      have h0 := hODE 0 ⟨le_rfl, by norm_num⟩
      simp [w2, y, z, pruferTheta, h0.1, h0.2]
    have hIVT : (0 : ℝ) ∈ w2 '' Set.Icc 0 x :=
      intermediate_value_Icc' hx.1 (hw2_c.mono (Set.Icc_subset_Icc le_rfl hx.2)) ⟨not_lt.mp hnp, h0_pos.le⟩
    rcases hIVT with ⟨t, ht, hwt⟩
    have := hw2_sq t ⟨ht.1, le_trans ht.2 hx.2⟩
    rw [hwt, zero_pow (by norm_num)] at this
    linarith [hpos t ⟨ht.1, le_trans ht.2 hx.2⟩]
  have hw2_eq_r : ∀ x ∈ Set.Icc (0 : ℝ) 1, w2 x = pruferR f x := fun x hx => by
    unfold pruferR
    change w2 x = Real.sqrt (r2 x)
    rw [← hw2_sq x hx, Real.sqrt_sq (hw2_pos x hx).le]
  have hrep : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      y x = pruferR f x * Real.sin (pruferTheta f x) ∧ z x = pruferR f x * Real.cos (pruferTheta f x) := by
    intro x hx
    have h1 := hw1_zero x hx
    have h2 := hw2_eq_r x hx
    have hsc := Real.sin_sq_add_cos_sq (pruferTheta f x)
    constructor
    · have : pruferR f x * Real.sin (pruferTheta f x) = w2 x * Real.sin (pruferTheta f x) - w1 x * Real.cos (pruferTheta f x) := by
        rw [h1, h2]; ring
      rw [this]; dsimp [w1, w2]; linear_combination -y x * hsc
    · have : pruferR f x * Real.cos (pruferTheta f x) = w2 x * Real.cos (pruferTheta f x) + w1 x * Real.sin (pruferTheta f x) := by
        rw [h1, h2]; ring
      rw [this]; dsimp [w1, w2]; linear_combination -z x * hsc
  refine ⟨hθ_ac, by simp [pruferTheta], hrep, fun x hx => ?_⟩
  conv_lhs => unfold pruferTheta
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hx.1] at ht
  have ht_u : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hx.2⟩
  have ⟨hyt, hzt⟩ := hrep t ht_u
  have hrt : 0 < pruferR f t := Real.sqrt_pos.mpr (hpos t ht_u)
  have hrt2 : linY f t ^ 2 + linZ f t ^ 2 = pruferR f t ^ 2 := (Real.sq_sqrt (hpos t ht_u).le).symm
  dsimp only [y, z] at hyt hzt
  rw [hrt2, hyt, hzt]
  field_simp [hrt.ne']

private lemma isDirichletEigenvalue_iff_pruferTheta {q : ℝ → ℝ} {lam : ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    IsDirichletEigenvalue q lam ↔
      Real.sin (pruferTheta (fun t => q t - lam) 1) = 0 := by
  have hf : IntervalIntegrable (fun t => q t - lam) volume 0 1 := hq.sub intervalIntegrable_const
  have hs := linSol_spec hf
  have hrep := (prufer_rep hf).2.2.1 1 ⟨by norm_num, le_rfl⟩
  have hr_pos : 0 < pruferR (fun t => q t - lam) 1 :=
    Real.sqrt_pos.mpr (hs.2.2.2.1 1 ⟨by norm_num, le_rfl⟩)
  constructor
  · rintro ⟨y, z, hy, hz, hy1, hODE⟩
    have ⟨hyeq, _⟩ := linSol_eq_of_isSol hf hy hz hODE
    have : linY (fun t => q t - lam) 1 = 0 := by rw [← hyeq ⟨by norm_num, le_rfl⟩, hy1]
    rw [hrep.1] at this
    exact (mul_eq_zero.mp this).resolve_left hr_pos.ne'
  · intro hsin
    refine ⟨linY (fun t => q t - lam), linZ (fun t => q t - lam), hs.1, hs.2.1, ?_, hs.2.2.1⟩
    rw [hrep.1, hsin, mul_zero]

private noncomputable def sinc (u : ℝ) : ℝ := if u = 0 then 1 else Real.sin u / u

private lemma sinc_measurable : Measurable sinc :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (Real.continuous_sin.measurable.div measurable_id)

private lemma sinc_mul (u : ℝ) : sinc u * u = Real.sin u := by
  unfold sinc; split_ifs with h
  · simp [h]
  · exact div_mul_cancel₀ _ h

private lemma abs_sinc_le_one (u : ℝ) : |sinc u| ≤ 1 := by
  unfold sinc; split_ifs with h
  · norm_num
  · rw [abs_div, div_le_one (abs_pos.mpr h)]
    exact Real.abs_sin_le_abs

private lemma pruferTheta_gt_of_eq_int_pi {f θ : ℝ → ℝ} {t0 : ℝ} {k : ℤ}
    (hf : IntervalIntegrable f volume 0 1) (hθ_ac : AbsolutelyContinuousOnInterval θ 0 1)
    (hODE : ∀ x ∈ Set.Icc (0 : ℝ) 1, θ x = ∫ t in (0 : ℝ)..x, (Real.cos (θ t) ^ 2 - f t * Real.sin (θ t) ^ 2))
    (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1) (hθ0 : θ t0 = (k : ℝ) * Real.pi) :
    ∀ x ∈ Set.Ioc t0 1, (k : ℝ) * Real.pi < θ x := by
  intro x hx
  have hθ_c : ContinuousOn θ (Set.Icc (0 : ℝ) 1) := by
    have := hθ_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this
  let w : ℝ → ℝ := fun t => θ t - (k : ℝ) * Real.pi
  have hw_ac : AbsolutelyContinuousOnInterval w t0 x :=
    (hθ_ac.sub (ac_const _ _ _)).mono (by
      rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ht0.1 hx.2)
  have hw_c : ContinuousOn w (Set.uIcc t0 x) := by
    have := hw_ac.continuousOn; exact this
  let g : ℝ → ℝ := fun t => -f t * Real.sin (w t) * sinc (w t)
  have hg_int : IntervalIntegrable g volume t0 x := by
    have hsub : Set.uIcc t0 x ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ht0.1 hx.2
    refine (hf.mono_set hsub).norm.mono_fun' ?_ ?_
    · have hw_aem : AEMeasurable w (volume.restrict (Set.uIoc t0 x)) :=
        (hw_c.aestronglyMeasurable measurableSet_uIcc).aemeasurable.mono_set Set.uIoc_subset_uIcc
      have hsin_aem : AEStronglyMeasurable (fun t => Real.sin (w t)) (volume.restrict (Set.uIoc t0 x)) :=
        (Real.continuous_sin.measurable.comp_aemeasurable hw_aem).aestronglyMeasurable
      have hsinc_aem : AEStronglyMeasurable (fun t => sinc (w t)) (volume.restrict (Set.uIoc t0 x)) :=
        (sinc_measurable.comp_aemeasurable hw_aem).aestronglyMeasurable
      exact (((ii_aem (hf.mono_set hsub)).neg).mul hsin_aem).mul hsinc_aem
    · refine Filter.Eventually.of_forall fun t => ?_
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
      have h1 : |Real.sin (w t)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : |sinc (w t)| ≤ 1 := abs_sinc_le_one _
      calc |f t| * |Real.sin (w t)| * |sinc (w t)| ≤ |f t| * 1 * 1 := by gcongr
        _ = |f t| := by ring
  let r : ℝ → ℝ := fun t => Real.cos (θ t) ^ 2
  have hr_c : ContinuousOn r (Set.Icc t0 x) :=
    (Real.continuous_cos.comp_continuousOn (hθ_c.mono (Set.Icc_subset_Icc ht0.1 hx.2))).pow 2
  have hr_int : IntervalIntegrable r volume t0 x := hr_c.intervalIntegrable_of_Icc hx.1.le
  have hrhs_int : IntervalIntegrable (fun t => Real.cos (θ t) ^ 2 - f t * Real.sin (θ t) ^ 2) volume 0 1 := by
    have hs_c : ContinuousOn (fun t => Real.sin (θ t) ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num)]; exact (Real.continuous_sin.comp_continuousOn hθ_c).pow 2
    have hc_c : ContinuousOn (fun t => Real.cos (θ t) ^ 2) (Set.Icc 0 1) :=
      (Real.continuous_cos.comp_continuousOn hθ_c).pow 2
    exact (hc_c.intervalIntegrable_of_Icc (by norm_num)).sub (hf.mul_continuousOn hs_c)
  have hform := ode_scalar_formula hg_int hr_int hw_ac (by
    filter_upwards [hrhs_int.ae_hasDerivAt_integral,
      ae_ne_zero_one]
      with t hdt hne ht_mem
    rw [Set.uIcc_of_le hx.1.le] at ht_mem
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (le_trans ht0.1 ht_mem.1) hne.1.symm, lt_of_le_of_ne (le_trans ht_mem.2 hx.2) hne.2⟩
    have hθ_d : HasDerivAt θ (Real.cos (θ t) ^ 2 - f t * Real.sin (θ t) ^ 2) t :=
      (hdt (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩) 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
        exact hODE s ⟨hs.1.le, hs.2.le⟩)
    have hw_d : HasDerivAt w (Real.cos (θ t) ^ 2 - f t * Real.sin (θ t) ^ 2) t := by
      have := hθ_d.sub (hasDerivAt_const t ((k : ℝ) * Real.pi))
      rw [sub_zero] at this; exact this
    have hsin_eq : Real.sin (θ t) ^ 2 = Real.sin (w t) ^ 2 := by
      have : θ t = w t + (k : ℝ) * Real.pi := by dsimp [w]; ring
      rw [this, Real.sin_add_int_mul_pi]
      rw [mul_pow, ← zpow_natCast ((-1 : ℝ) ^ k) 2, ← zpow_mul, show k * (2 : ℕ) = 2 * k by push_cast; ring, zpow_mul]; norm_num
    have hval : Real.cos (θ t) ^ 2 - f t * Real.sin (θ t) ^ 2 = g t * w t + r t := by
      rw [hsin_eq]; dsimp [g, r]
      have hs := sinc_mul (w t)
      have : Real.sin (w t) ^ 2 = Real.sin (w t) * (sinc (w t) * w t) := by rw [hs]; ring
      rw [this]; ring
    rwa [hval] at hw_d)
  have hwa : w t0 = 0 := by simp [w, hθ0]
  rw [hwa, sub_zero] at hform
  have hpos_int : 0 < ∫ t in t0..x, Real.exp (-(∫ s in t0..t, g s)) * r t := by
    have hE_c : ContinuousOn (fun t => Real.exp (-(∫ s in t0..t, g s))) (Set.Icc t0 x) := by
      have := (hg_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).neg.continuousOn
      rw [Set.uIcc_of_le hx.1.le] at this
      exact Real.continuous_exp.comp_continuousOn this
    refine intervalIntegral.integral_pos hx.1 (hE_c.mul hr_c)
      (fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
    refine ⟨t0, ⟨le_rfl, hx.1.le⟩, ?_⟩
    dsimp [r]; rw [hθ0, Real.cos_int_mul_pi]
    have : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    rw [this]; positivity
  have hwx_pos : 0 < w x := by
    have := hpos_int.trans_eq hform.symm
    exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp this
  dsimp [w] at hwx_pos; linarith


private lemma pruferTheta_pos {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < pruferTheta f x := by
  have ⟨hθ_ac, hθ0, _, hODE⟩ := prufer_rep hf
  have := pruferTheta_gt_of_eq_int_pi (k := 0) hf hθ_ac hODE ⟨le_rfl, by norm_num⟩ (by simpa using hθ0)
  simpa using this

private lemma pruferTheta_diff_formula {q : ℝ → ℝ} {l1 l2 : ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 1 ∧
      (∀ t, |g t| ≤ 1 + |l1| + |q t|) ∧
      (pruferTheta (fun t => q t - l2) 1 - pruferTheta (fun t => q t - l1) 1) *
        Real.exp (-(∫ t in (0 : ℝ)..1, g t)) =
      (l2 - l1) * ∫ t in (0 : ℝ)..1,
        Real.exp (-(∫ s in (0 : ℝ)..t, g s)) * Real.sin (pruferTheta (fun t => q t - l2) t) ^ 2 := by
  have hf1 : IntervalIntegrable (fun t => q t - l1) volume 0 1 := hq.sub intervalIntegrable_const
  have hf2 : IntervalIntegrable (fun t => q t - l2) volume 0 1 := hq.sub intervalIntegrable_const
  have ⟨h1_ac, h1_0, _, h1_ODE⟩ := prufer_rep hf1
  have ⟨h2_ac, h2_0, _, h2_ODE⟩ := prufer_rep hf2
  let θ1 := pruferTheta (fun t => q t - l1)
  let θ2 := pruferTheta (fun t => q t - l2)
  let w : ℝ → ℝ := fun t => θ2 t - θ1 t
  have hw_ac : AbsolutelyContinuousOnInterval w 0 1 := h2_ac.sub h1_ac
  have hθ1_c : ContinuousOn θ1 (Set.uIcc 0 1) := h1_ac.continuousOn
  have hθ2_c : ContinuousOn θ2 (Set.uIcc 0 1) := h2_ac.continuousOn
  let g : ℝ → ℝ := fun t => (l1 - q t - 1) * Real.sin (θ2 t + θ1 t) * sinc (w t)
  have hg_bd : ∀ t, |g t| ≤ 1 + |l1| + |q t| := fun t => by
    dsimp [g]; rw [abs_mul, abs_mul]
    have hs1 : |Real.sin (θ2 t + θ1 t)| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |sinc (w t)| ≤ 1 := abs_sinc_le_one _
    have hq_bd : |l1 - q t - 1| ≤ 1 + |l1| + |q t| := by
      have h1 := abs_sub (l1 - q t) 1
      have h2 := abs_sub l1 (q t)
      simp only [abs_one] at h1; linarith
    calc |l1 - q t - 1| * |Real.sin (θ2 t + θ1 t)| * |sinc (w t)|
        ≤ |l1 - q t - 1| * 1 * 1 := by
          gcongr
      _ = |l1 - q t - 1| := by ring
      _ ≤ 1 + |l1| + |q t| := hq_bd
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have hdom : IntervalIntegrable (fun t => 1 + |l1| + |q t|) volume 0 1 :=
      intervalIntegrable_const.add hq.norm
    refine hdom.mono_fun' ?_ (Filter.Eventually.of_forall fun t => by dsimp only; rw [Real.norm_eq_abs]; exact hg_bd t)
    have h1_aem : AEMeasurable θ1 (volume.restrict (Set.uIoc 0 1)) :=
      (hθ1_c.aestronglyMeasurable measurableSet_uIcc).aemeasurable.mono_set Set.uIoc_subset_uIcc
    have h2_aem : AEMeasurable θ2 (volume.restrict (Set.uIoc 0 1)) :=
      (hθ2_c.aestronglyMeasurable measurableSet_uIcc).aemeasurable.mono_set Set.uIoc_subset_uIcc
    have hlin : AEStronglyMeasurable (fun t => l1 - q t - 1) (volume.restrict (Set.uIoc 0 1)) :=
      ii_aem (((intervalIntegrable_const (c := l1)).sub hq).sub (intervalIntegrable_const (c := (1 : ℝ))))
    have hsa := (Real.continuous_sin.measurable.comp_aemeasurable (h2_aem.add h1_aem)).aestronglyMeasurable
    have hsc := (sinc_measurable.comp_aemeasurable (h2_aem.sub h1_aem)).aestronglyMeasurable
    exact (hlin.mul hsa).mul hsc
  have hr_c : ContinuousOn (fun t => (l2 - l1) * Real.sin (θ2 t) ^ 2) (Set.uIcc 0 1) :=
    continuousOn_const.mul ((Real.continuous_sin.comp_continuousOn hθ2_c).pow 2)
  have hr_int : IntervalIntegrable (fun t => (l2 - l1) * Real.sin (θ2 t) ^ 2) volume 0 1 :=
    hr_c.intervalIntegrable
  have hi1 : IntervalIntegrable (fun t => Real.cos (θ1 t) ^ 2 - (q t - l1) * Real.sin (θ1 t) ^ 2) volume 0 1 :=
    ((Real.continuous_cos.comp_continuousOn hθ1_c).pow 2).intervalIntegrable.sub
      (hf1.mul_continuousOn ((Real.continuous_sin.comp_continuousOn hθ1_c).pow 2))
  have hi2 : IntervalIntegrable (fun t => Real.cos (θ2 t) ^ 2 - (q t - l2) * Real.sin (θ2 t) ^ 2) volume 0 1 :=
    ((Real.continuous_cos.comp_continuousOn hθ2_c).pow 2).intervalIntegrable.sub
      (hf2.mul_continuousOn ((Real.continuous_sin.comp_continuousOn hθ2_c).pow 2))
  have hform := ode_scalar_formula hg_int hr_int hw_ac (by
    filter_upwards [hi1.ae_hasDerivAt_integral, hi2.ae_hasDerivAt_integral,
      ae_ne_zero_one]
      with t hd1 hd2 hne ht_mem
    rw [Set.uIcc_of_le (by norm_num)] at ht_mem
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht_mem.1 hne.1.symm, lt_of_le_of_ne ht_mem.2 hne.2⟩
    have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩
    have hθ1_d : HasDerivAt θ1 (Real.cos (θ1 t) ^ 2 - (q t - l1) * Real.sin (θ1 t) ^ 2) t :=
      (hd1 ht_u 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
        exact h1_ODE s ⟨hs.1.le, hs.2.le⟩)
    have hθ2_d : HasDerivAt θ2 (Real.cos (θ2 t) ^ 2 - (q t - l2) * Real.sin (θ2 t) ^ 2) t :=
      (hd2 ht_u 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
        exact h2_ODE s ⟨hs.1.le, hs.2.le⟩)
    have hwd := hθ2_d.sub hθ1_d
    have hsin_diff : Real.sin (θ2 t) ^ 2 - Real.sin (θ1 t) ^ 2 = Real.sin (θ2 t + θ1 t) * Real.sin (w t) := by
      rw [Real.sin_add, Real.sin_sub]
      have hsc1 := Real.sin_sq_add_cos_sq (θ1 t)
      have hsc2 := Real.sin_sq_add_cos_sq (θ2 t)
      linear_combination Real.sin (θ1 t) ^ 2 * hsc2 - Real.sin (θ2 t) ^ 2 * hsc1
    have hcos_diff : Real.cos (θ2 t) ^ 2 - Real.cos (θ1 t) ^ 2 = -(Real.sin (θ2 t) ^ 2 - Real.sin (θ1 t) ^ 2) := by
      linarith [Real.sin_sq_add_cos_sq (θ1 t), Real.sin_sq_add_cos_sq (θ2 t)]
    have hval : (Real.cos (θ2 t) ^ 2 - (q t - l2) * Real.sin (θ2 t) ^ 2) -
        (Real.cos (θ1 t) ^ 2 - (q t - l1) * Real.sin (θ1 t) ^ 2) =
        g t * w t + (l2 - l1) * Real.sin (θ2 t) ^ 2 := by
      have hs := sinc_mul (w t)
      dsimp [g]
      calc (Real.cos (θ2 t) ^ 2 - (q t - l2) * Real.sin (θ2 t) ^ 2) -
            (Real.cos (θ1 t) ^ 2 - (q t - l1) * Real.sin (θ1 t) ^ 2)
          = (Real.cos (θ2 t) ^ 2 - Real.cos (θ1 t) ^ 2) + (l1 - q t) * (Real.sin (θ2 t) ^ 2 - Real.sin (θ1 t) ^ 2) +
              (l2 - l1) * Real.sin (θ2 t) ^ 2 := by ring
        _ = (l1 - q t - 1) * (Real.sin (θ2 t) ^ 2 - Real.sin (θ1 t) ^ 2) + (l2 - l1) * Real.sin (θ2 t) ^ 2 := by
            rw [hcos_diff]; ring
        _ = (l1 - q t - 1) * (Real.sin (θ2 t + θ1 t) * (sinc (w t) * w t)) + (l2 - l1) * Real.sin (θ2 t) ^ 2 := by
            rw [hsin_diff, hs]
        _ = (l1 - q t - 1) * Real.sin (θ2 t + θ1 t) * sinc (w t) * w t + (l2 - l1) * Real.sin (θ2 t) ^ 2 := by ring
    rwa [hval] at hwd)
  have hw0 : w 0 = 0 := by simp [w, θ1, θ2, h1_0, h2_0]
  rw [hw0, sub_zero] at hform
  have hRHS_eq : ∫ t in (0 : ℝ)..1, Real.exp (-(∫ s in (0 : ℝ)..t, g s)) * ((l2 - l1) * Real.sin (θ2 t) ^ 2) =
      (l2 - l1) * ∫ t in (0 : ℝ)..1, Real.exp (-(∫ s in (0 : ℝ)..t, g s)) * Real.sin (θ2 t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  exact ⟨g, hg_int, hg_bd, hform.trans hRHS_eq⟩

private lemma pruferTheta_strictMono {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    StrictMono (fun lam => pruferTheta (fun t => q t - lam) 1) := by
  intro l1 l2 hlt
  obtain ⟨g, hg_int, _, hform⟩ := pruferTheta_diff_formula hq (l1 := l1) (l2 := l2)
  have hf2 : IntervalIntegrable (fun t => q t - l2) volume 0 1 := hq.sub intervalIntegrable_const
  have ⟨h2_ac, h2_0, _, _⟩ := prufer_rep hf2
  have h2_c : ContinuousOn (pruferTheta (fun t => q t - l2)) (Set.Icc (0 : ℝ) 1) := by
    have := h2_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this
  have h2_pos : 0 < pruferTheta (fun t => q t - l2) 1 := pruferTheta_pos hf2 1 ⟨by norm_num, le_rfl⟩
  let target := min (pruferTheta (fun t => q t - l2) 1 / 2) (Real.pi / 2)
  have htarget_pos : 0 < target := lt_min (by linarith) (by positivity)
  have htarget_le : target ≤ pruferTheta (fun t => q t - l2) 1 := le_trans (min_le_left _ _) (by linarith)
  have htarget_lt_pi : target < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  obtain ⟨tstar, htstar_mem, htstar_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) h2_c ⟨by rw [h2_0]; exact htarget_pos.le, htarget_le⟩
  have hE_c : ContinuousOn (fun t => Real.exp (-(∫ s in (0 : ℝ)..t, g s))) (Set.Icc (0 : ℝ) 1) := by
    have := (hg_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).neg.continuousOn
    rw [Set.uIcc_of_le (by norm_num)] at this; exact Real.continuous_exp.comp_continuousOn this
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1,
      Real.exp (-(∫ s in (0 : ℝ)..t, g s)) * Real.sin (pruferTheta (fun t => q t - l2) t) ^ 2 :=
    intervalIntegral.integral_pos (by norm_num) (hE_c.mul ((Real.continuous_sin.comp_continuousOn h2_c).pow 2))
      (fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ⟨tstar, htstar_mem, mul_pos (Real.exp_pos _) (sq_pos_of_pos (by
        rw [htstar_eq]; exact Real.sin_pos_of_pos_of_lt_pi htarget_pos htarget_lt_pi))⟩
  have hRHS_pos : 0 < (l2 - l1) * ∫ t in (0 : ℝ)..1,
      Real.exp (-(∫ s in (0 : ℝ)..t, g s)) * Real.sin (pruferTheta (fun t => q t - l2) t) ^ 2 :=
    mul_pos (by linarith) hint_pos
  rw [← hform] at hRHS_pos
  have := (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hRHS_pos
  linarith

private lemma pruferTheta_continuous {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Continuous (fun lam => pruferTheta (fun t => q t - lam) 1) := by
  rw [Metric.continuous_iff]
  intro l1 ε hε
  let B := ∫ t in (0 : ℝ)..1, (1 + |l1| + |q t|)
  let C := Real.exp (2 * B)
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun l2 hl2 => ?_⟩
  obtain ⟨g, hg_int, hg_bd, hform⟩ := pruferTheta_diff_formula hq (l1 := l1) (l2 := l2)
  have hdom : IntervalIntegrable (fun t => 1 + |l1| + |q t|) volume 0 1 :=
    intervalIntegrable_const.add hq.norm
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
  have hg_abs_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |∫ s in (0 : ℝ)..t, g s| ≤ B := fun t ht => by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl ht.2
    calc |∫ s in (0 : ℝ)..t, g s|
        ≤ ∫ s in (0 : ℝ)..t, |g s| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (1 + |l1| + |q s|) :=
          intervalIntegral.integral_mono_on ht.1 (hg_int.mono_set hsub).norm (hdom.mono_set hsub) fun s _ => hg_bd s
      _ ≤ B := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun _ => by positivity) hdom
  have hE1 : Real.exp (∫ s in (0 : ℝ)..1, g s) ≤ Real.exp B :=
    Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hg_abs_le 1 ⟨by norm_num, le_rfl⟩))
  have hint_bd : |∫ t in (0 : ℝ)..1,
      Real.exp (-(∫ s in (0 : ℝ)..t, g s)) * Real.sin (pruferTheta (fun t => q t - l2) t) ^ 2| ≤ Real.exp B := by
    have h2_c : ContinuousOn (pruferTheta (fun t => q t - l2)) (Set.Icc (0 : ℝ) 1) := by
      have := (prufer_rep (hq.sub (intervalIntegrable_const (c := l2)))).1.continuousOn
      rwa [Set.uIcc_of_le (by norm_num)] at this
    have hE_c : ContinuousOn (fun t => Real.exp (-(∫ s in (0 : ℝ)..t, g s))) (Set.Icc (0 : ℝ) 1) := by
      have := (hg_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).neg.continuousOn
      rw [Set.uIcc_of_le (by norm_num)] at this; exact Real.continuous_exp.comp_continuousOn this
    calc |∫ t in (0 : ℝ)..1, Real.exp (-(∫ s in (0 : ℝ)..t, g s)) * Real.sin (pruferTheta (fun t => q t - l2) t) ^ 2|
        ≤ ∫ t in (0 : ℝ)..1, |Real.exp (-(∫ s in (0 : ℝ)..t, g s)) * Real.sin (pruferTheta (fun t => q t - l2) t) ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _ in (0 : ℝ)..1, Real.exp B := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((hE_c.mul ((Real.continuous_sin.comp_continuousOn h2_c).pow 2)).abs.intervalIntegrable_of_Icc (by norm_num))
            intervalIntegrable_const fun t ht => ?_
          rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
          have hs_le : Real.sin (pruferTheta (fun t => q t - l2) t) ^ 2 ≤ 1 := by
            nlinarith [Real.sin_sq_add_cos_sq (pruferTheta (fun t => q t - l2) t),
                       sq_nonneg (Real.cos (pruferTheta (fun t => q t - l2) t))]
          have hE_le : Real.exp (-(∫ s in (0 : ℝ)..t, g s)) ≤ Real.exp B :=
            Real.exp_le_exp.mpr (by linarith [neg_le_abs (∫ s in (0 : ℝ)..t, g s), hg_abs_le t ht])
          nlinarith [Real.exp_pos (-(∫ s in (0 : ℝ)..t, g s))]
      _ = Real.exp B := by simp
  have hdiff_eq : pruferTheta (fun t => q t - l2) 1 - pruferTheta (fun t => q t - l1) 1 =
      Real.exp (∫ t in (0 : ℝ)..1, g t) * ((l2 - l1) * ∫ t in (0 : ℝ)..1,
        Real.exp (-(∫ s in (0 : ℝ)..t, g s)) * Real.sin (pruferTheta (fun t => q t - l2) t) ^ 2) := by
    have := congrArg (Real.exp (∫ t in (0 : ℝ)..1, g t) * ·) hform
    rw [show Real.exp (∫ t in (0 : ℝ)..1, g t) * ((pruferTheta (fun t => q t - l2) 1 - pruferTheta (fun t => q t - l1) 1) *
          Real.exp (-(∫ t in (0 : ℝ)..1, g t))) =
        pruferTheta (fun t => q t - l2) 1 - pruferTheta (fun t => q t - l1) 1 by
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]] at this
    exact this
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [Real.dist_eq] at hl2
  calc Real.exp (∫ t in (0 : ℝ)..1, g t) * (|l2 - l1| * |∫ t in (0 : ℝ)..1,
          Real.exp (-(∫ s in (0 : ℝ)..t, g s)) * Real.sin (pruferTheta (fun t => q t - l2) t) ^ 2|)
      ≤ Real.exp B * (|l2 - l1| * Real.exp B) := by gcongr
    _ = C * |l2 - l1| := by dsimp [C]; rw [show 2 * B = B + B by ring, Real.exp_add]; ring
    _ ≤ (C + 1) * |l2 - l1| := by nlinarith [abs_nonneg (l2 - l1)]
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hl2 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma pruferTheta_lt_pi_of_small {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ lam : ℝ, lam < -M → pruferTheta (fun t => q t - lam) 1 < Real.pi := by
  have hlim : Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..1, max (|q t| - (n : ℝ)) 0) atTop (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) by simp]
    refine intervalIntegral_tendsto_dom_forall (F := fun n t => max (|q t| - (n : ℝ)) 0) (f := fun _ => (0 : ℝ)) (bound := fun t => |q t|)
      (fun n => (ii_aem (hq.norm.sub (intervalIntegrable_const (c := (n : ℝ))))).sup (aestronglyMeasurable_const (b := (0 : ℝ))))
      hq.norm
      (fun n t _ => by
        change ‖max (|q t| - (n : ℝ)) 0‖ ≤ |q t|
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (abs_nonneg _))
      (fun t _ => by
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |q t|) fun n hn => ?_
        have hle : |q t| ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
        change max (|q t| - (n : ℝ)) 0 = 0
        exact max_eq_right (by linarith))
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine ⟨(N : ℝ), Nat.cast_nonneg N, fun lam hlam => ?_⟩
  by_contra hge
  push Not at hge
  have hf : IntervalIntegrable (fun t => q t - lam) volume 0 1 := hq.sub intervalIntegrable_const
  have ⟨hθ_ac, hθ0, hrep, _⟩ := prufer_rep hf
  have ⟨hy_c, hz_c, hODE, hpos, _⟩ := linSol_spec hf
  have hθ_c : ContinuousOn (pruferTheta (fun t => q t - lam)) (Set.Icc (0 : ℝ) 1) := by
    have := hθ_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this
  obtain ⟨x1, hx1_mem, hx1_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hθ_c ⟨by rw [hθ0]; exact Real.pi_pos.le, hge⟩
  have hx1_pos : 0 < x1 := lt_of_le_of_ne hx1_mem.1 fun h => by
    rw [← h, hθ0] at hx1_eq; linarith [Real.pi_pos]
  let y := linY (fun t => q t - lam)
  let z := linZ (fun t => q t - lam)
  have hy0 : y 0 = 0 := by simpa [y] using (hODE 0 ⟨le_rfl, by norm_num⟩).1
  have hy1 : y x1 = 0 := by
    dsimp only [y]; rw [(hrep x1 hx1_mem).1, hx1_eq, Real.sin_pi, mul_zero]
  have hy_ac : AbsolutelyContinuousOnInterval y 0 x1 := by
    have := (hz_c.intervalIntegrable_of_Icc (by norm_num)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
    exact ac_congr_uIcc (this.mono (by rw [Set.uIcc_of_le hx1_pos.le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl hx1_mem.2)) fun t ht => by
      rw [Set.uIcc_of_le hx1_pos.le] at ht; exact (hODE t ⟨ht.1, le_trans ht.2 hx1_mem.2⟩).1.symm
  have hz_ac : AbsolutelyContinuousOnInterval z 0 x1 := by
    have := (hf.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
    exact ac_congr_uIcc ((ac_const (1 : ℝ) 0 1 |>.add this).mono (by
      rw [Set.uIcc_of_le hx1_pos.le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl hx1_mem.2)) fun t ht => by
      rw [Set.uIcc_of_le hx1_pos.le] at ht; exact (hODE t ⟨ht.1, le_trans ht.2 hx1_mem.2⟩).2.symm
  have hIBP := hy_ac.integral_deriv_mul_eq_sub hz_ac
  have hsub01 : Set.uIcc 0 x1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hx1_pos.le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl hx1_mem.2
  have hIBP_eq : ∫ t in (0 : ℝ)..x1, (z t ^ 2 + (q t - lam) * y t ^ 2) = 0 := by
    have hcongr : ∫ t in (0 : ℝ)..x1, (deriv y t * z t + y t * deriv z t) =
        ∫ t in (0 : ℝ)..x1, (z t ^ 2 + (q t - lam) * y t ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(hz_c.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral,
        (hf.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c)).ae_hasDerivAt_integral,
        ae_ne_zero_one]
        with t hdy hdz hne ht_mem
      rw [Set.uIoc_of_le hx1_pos.le] at ht_mem
      have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_mem.1, lt_of_le_of_ne (le_trans ht_mem.2 hx1_mem.2) hne.2⟩
      have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩
      have hye : HasDerivAt y (z t) t := (hdy ht_u 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; exact (hODE s ⟨hs.1.le, hs.2.le⟩).1)
      have hze : HasDerivAt z ((q t - lam) * y t) t := by
        have := (hasDerivAt_const t (1 : ℝ)).add (hdz ht_u 0 Set.left_mem_uIcc)
        rw [zero_add] at this
        refine this.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
        exact (hODE s ⟨hs.1.le, hs.2.le⟩).2
      rw [hye.deriv, hze.deriv]; ring
    rw [← hcongr, hIBP, hy0, hy1]; ring
  have hz2_int : IntervalIntegrable (fun t => z t ^ 2) volume 0 x1 :=
    ((hz_c.mono (Set.Icc_subset_Icc le_rfl hx1_mem.2)).pow 2).intervalIntegrable_of_Icc hx1_pos.le
  have hy2_int : IntervalIntegrable (fun t => y t ^ 2) volume 0 x1 :=
    ((hy_c.mono (Set.Icc_subset_Icc le_rfl hx1_mem.2)).pow 2).intervalIntegrable_of_Icc hx1_pos.le
  have hy2_pos : 0 < ∫ t in (0 : ℝ)..x1, y t ^ 2 := by
    have hmem : Real.pi / 2 ∈ pruferTheta (fun t => q t - lam) '' Set.Icc 0 x1 :=
      intermediate_value_Icc hx1_pos.le (hθ_c.mono (Set.Icc_subset_Icc le_rfl hx1_mem.2))
        ⟨by rw [hθ0]; positivity, by linarith [hx1_eq, Real.pi_pos]⟩
    obtain ⟨tm, htm_mem, htm_eq⟩ := hmem
    refine intervalIntegral.integral_pos hx1_pos ((hy_c.mono (Set.Icc_subset_Icc le_rfl hx1_mem.2)).pow 2)
      (fun _ _ => sq_nonneg _) ⟨tm, htm_mem, sq_pos_of_ne_zero ?_⟩
    have htm_u : tm ∈ Set.Icc (0 : ℝ) 1 := ⟨htm_mem.1, le_trans htm_mem.2 hx1_mem.2⟩
    dsimp only [y]; rw [(hrep tm htm_u).1, htm_eq, Real.sin_pi_div_two, mul_one]
    exact (Real.sqrt_pos.mpr (hpos tm htm_u)).ne'
  have hy_sup_le : ∀ t ∈ Set.Icc (0 : ℝ) x1, y t ^ 2 ≤ ∫ s in (0 : ℝ)..x1, z s ^ 2 := by
    intro t ht
    have ht_u : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hx1_mem.2⟩
    have hyt := (hODE t ht_u).1
    have hz_t_int : IntervalIntegrable z volume 0 t :=
      (hz_c.mono (Set.Icc_subset_Icc le_rfl ht_u.2)).intervalIntegrable_of_Icc ht.1
    have hcs : (∫ s in (0 : ℝ)..t, z s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, z s ^ 2 := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        set c := (∫ u in (0 : ℝ)..t, z u) / t
        have heq_0 : ∫ s in (0 : ℝ)..t, (z s - c) ^ 2 = (∫ s in (0 : ℝ)..t, z s ^ 2) - 2 * c * (∫ s in (0 : ℝ)..t, z s) + c ^ 2 * t := by
          have hi_z2 : IntervalIntegrable (fun s => z s ^ 2) volume 0 t :=
            ((hz_c.mono (Set.Icc_subset_Icc le_rfl ht_u.2)).pow 2).intervalIntegrable_of_Icc ht.1
          have hfn : (fun s => (z s - c) ^ 2) = fun s => (z s ^ 2 - 2 * c * z s) + c ^ 2 := by ext s; ring
          rw [hfn, intervalIntegral.integral_add (hi_z2.sub (hz_t_int.const_mul _)) intervalIntegrable_const,
              intervalIntegral.integral_sub hi_z2 (hz_t_int.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          ring
        have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (z s - c) ^ 2 := intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
        rw [heq_0] at hnn
        have hc_eq : c * t = ∫ u in (0 : ℝ)..t, z u := div_mul_cancel₀ _ ht_pos.ne'
        nlinarith
    calc y t ^ 2 = (∫ s in (0 : ℝ)..t, z s) ^ 2 := by dsimp only [y, z]; rw [hyt]
      _ ≤ t * ∫ s in (0 : ℝ)..t, z s ^ 2 := hcs
      _ ≤ 1 * ∫ s in (0 : ℝ)..t, z s ^ 2 :=
          mul_le_mul_of_nonneg_right ht_u.2 (intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _)
      _ = ∫ s in (0 : ℝ)..t, z s ^ 2 := one_mul _
      _ ≤ ∫ s in (0 : ℝ)..x1, z s ^ 2 :=
          intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Filter.Eventually.of_forall fun _ => sq_nonneg _) hz2_int
  have htail_int : IntervalIntegrable (fun t => max (|q t| - (N : ℝ)) 0) volume 0 1 :=
    ⟨(hq.norm.sub intervalIntegrable_const).1.sup (intervalIntegrable_const (c := (0 : ℝ))).1,
     (hq.norm.sub intervalIntegrable_const).2.sup (intervalIntegrable_const (c := (0 : ℝ))).2⟩
  have hq_bd : -(∫ t in (0 : ℝ)..x1, q t * y t ^ 2) ≤
      (N : ℝ) * (∫ t in (0 : ℝ)..x1, y t ^ 2) + (1 / 2) * (∫ t in (0 : ℝ)..x1, z t ^ 2) := by
    have hZ_nn : 0 ≤ ∫ t in (0 : ℝ)..x1, z t ^ 2 := intervalIntegral.integral_nonneg hx1_pos.le fun _ _ => sq_nonneg _
    have h1 : -(∫ t in (0 : ℝ)..x1, q t * y t ^ 2) ≤ ∫ t in (0 : ℝ)..x1, |q t| * y t ^ 2 := by
      have := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hx1_pos.le (f := fun t => q t * y t ^ 2)
      calc -(∫ t in (0 : ℝ)..x1, q t * y t ^ 2) ≤ |∫ t in (0 : ℝ)..x1, q t * y t ^ 2| := neg_le_abs _
        _ ≤ ∫ t in (0 : ℝ)..x1, |q t * y t ^ 2| := this
        _ = ∫ t in (0 : ℝ)..x1, |q t| * y t ^ 2 :=
            intervalIntegral.integral_congr fun t _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (y t))]
    have h2 : ∫ t in (0 : ℝ)..x1, |q t| * y t ^ 2 ≤
        ∫ t in (0 : ℝ)..x1, ((N : ℝ) * y t ^ 2 + max (|q t| - (N : ℝ)) 0 * (∫ s in (0 : ℝ)..x1, z s ^ 2)) := by
      refine intervalIntegral.integral_mono_on hx1_pos.le
        ((hq.mono_set hsub01).norm.mul_continuousOn (by rw [Set.uIcc_of_le hx1_pos.le]; exact (hy_c.mono (Set.Icc_subset_Icc le_rfl hx1_mem.2)).pow 2))
        ((hy2_int.const_mul _).add ((htail_int.mono_set hsub01).mul_const _)) fun t ht => ?_
      have hqt : |q t| ≤ (N : ℝ) + max (|q t| - (N : ℝ)) 0 := by linarith [le_max_left (|q t| - (N : ℝ)) 0]
      have hy_le := hy_sup_le t ht
      have htm_nn : 0 ≤ max (|q t| - (N : ℝ)) 0 := le_max_right _ _
      nlinarith [sq_nonneg (y t)]
    have h3 : ∫ t in (0 : ℝ)..x1, max (|q t| - (N : ℝ)) 0 ≤ 1 / 2 :=
      le_trans (intervalIntegral.integral_mono_interval le_rfl hx1_pos.le hx1_mem.2
        (Filter.Eventually.of_forall fun _ => le_max_right _ _) htail_int) hN.le
    rw [intervalIntegral.integral_add (hy2_int.const_mul _) ((htail_int.mono_set hsub01).mul_const _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at h2
    nlinarith
  have hsplit_IBP : ∫ t in (0 : ℝ)..x1, (z t ^ 2 + (q t - lam) * y t ^ 2) =
      (∫ t in (0 : ℝ)..x1, z t ^ 2) + (∫ t in (0 : ℝ)..x1, q t * y t ^ 2) - lam * ∫ t in (0 : ℝ)..x1, y t ^ 2 := by
    have hqy_int : IntervalIntegrable (fun t => q t * y t ^ 2) volume 0 x1 :=
      (hq.mono_set hsub01).mul_continuousOn (by rw [Set.uIcc_of_le hx1_pos.le]; exact (hy_c.mono (Set.Icc_subset_Icc le_rfl hx1_mem.2)).pow 2)
    have hfn : (fun t => z t ^ 2 + (q t - lam) * y t ^ 2) = fun t => (z t ^ 2 + q t * y t ^ 2) - lam * y t ^ 2 := by ext t; ring
    rw [hfn, intervalIntegral.integral_sub (hz2_int.add hqy_int) (hy2_int.const_mul _),
        intervalIntegral.integral_add hz2_int hqy_int, intervalIntegral.integral_const_mul]
  have hZ_nn : 0 ≤ ∫ t in (0 : ℝ)..x1, z t ^ 2 := intervalIntegral.integral_nonneg hx1_pos.le fun _ _ => sq_nonneg _
  nlinarith

private lemma pruferTheta_tendsto_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (fun lam => pruferTheta (fun t => q t - lam) 1) atTop atTop := by
  have hge : ∀ lam : ℝ, 0 < lam →
      Real.sqrt lam - (∫ t in (0 : ℝ)..1, |q t|) / Real.sqrt lam - Real.pi / 2 ≤
      pruferTheta (fun t => q t - lam) 1 := by
    intro lam hlam
    let κ := Real.sqrt lam
    have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hlam
    have hκ2 : κ ^ 2 = lam := Real.sq_sqrt hlam.le
    let f : ℝ → ℝ := fun t => q t - lam
    have hf : IntervalIntegrable f volume 0 1 := hq.sub intervalIntegrable_const
    have ⟨hy_c, hz_c, hODE, hpos, _⟩ := linSol_spec hf
    have ⟨hθ_ac, hθ0, hrep, _⟩ := prufer_rep hf
    let y := linY f
    let z := linZ f
    let r2ψ : ℝ → ℝ := fun t => (κ * y t) ^ 2 + z t ^ 2
    have hr2ψ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r2ψ t := fun t ht => by
      have hp := hpos t ht
      by_contra hnp
      have h0 : (κ * y t) ^ 2 + z t ^ 2 = 0 := le_antisymm (not_lt.mp hnp) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hz0 : z t = 0 := by nlinarith [sq_nonneg (κ * y t), sq_nonneg (z t)]
      have hy0 : y t = 0 := by
        have : κ * y t = 0 := by nlinarith [sq_nonneg (κ * y t), sq_nonneg (z t)]
        exact (mul_eq_zero.mp this).resolve_left hκ_pos.ne'
      nlinarith
    have hr2ψ_c : ContinuousOn r2ψ (Set.Icc (0 : ℝ) 1) := ((continuousOn_const.mul hy_c).pow 2).add (hz_c.pow 2)
    have hinvψ_c : ContinuousOn (fun t => (r2ψ t)⁻¹) (Set.Icc (0 : ℝ) 1) := hr2ψ_c.inv₀ fun t ht => (hr2ψ_pos t ht).ne'
    let ψ' : ℝ → ℝ := fun t => (κ * z t ^ 2 - f t * κ * y t ^ 2) / r2ψ t
    let ψ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, ψ' t
    have hψ'_int : IntervalIntegrable ψ' volume 0 1 := by
      have hnum : IntervalIntegrable (fun t => κ * z t ^ 2 - f t * κ * y t ^ 2) volume 0 1 :=
        ((hz_c.pow 2).const_mul κ |>.intervalIntegrable_of_Icc (by norm_num)).sub
          ((hf.mul_const κ).mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c.pow 2))
      simpa [ψ', div_eq_mul_inv] using hnum.mul_continuousOn (by rwa [Set.uIcc_of_le (by norm_num)])
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 1 :=
      hψ'_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
    have hy_ac : AbsolutelyContinuousOnInterval y 0 1 := by
      have := (hz_c.intervalIntegrable_of_Icc (by norm_num)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
      exact ac_congr_uIcc this fun x hx => by rw [Set.uIcc_of_le (by norm_num)] at hx; exact (hODE x hx).1.symm
    have hz_ac : AbsolutelyContinuousOnInterval z 0 1 := by
      have := (hf.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
      exact ac_congr_uIcc (ac_const (1 : ℝ) 0 1 |>.add this) fun x hx => by
        rw [Set.uIcc_of_le (by norm_num)] at hx; exact (hODE x hx).2.symm
    let u1 : ℝ → ℝ := fun t => z t * Real.sin (ψ t) - κ * y t * Real.cos (ψ t)
    have hu1_ac : AbsolutelyContinuousOnInterval u1 0 1 :=
      (hz_ac.fun_mul (ac_sin_of_ac hψ_ac)).sub ((hy_ac.const_mul κ).fun_mul (ac_cos_of_ac hψ_ac))
    have hu1_0 : u1 0 = 0 := by
      have h0 := hODE 0 ⟨le_rfl, by norm_num⟩; simp [u1, y, z, ψ, h0.1, h0.2]
    let gψ : ℝ → ℝ := fun t => y t * z t * (κ ^ 2 + f t) / r2ψ t
    have hgψ_int : IntervalIntegrable gψ volume 0 1 := by
      have h1 : IntervalIntegrable (fun t => κ ^ 2 + f t) volume 0 1 := intervalIntegrable_const.add hf
      have hc : ContinuousOn (fun t => y t * z t / r2ψ t) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le (by norm_num)]; exact ((hy_c.mul hz_c).mul hinvψ_c).congr fun t _ => by dsimp [Pi.mul_apply]; ring
      simpa [gψ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.mul_continuousOn hc
    have hu1_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, u1 x = 0 :=
      ode_scalar_zero (by norm_num) ⟨le_rfl, by norm_num⟩ hgψ_int hu1_ac hu1_0 (by
        filter_upwards [(hz_c.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral,
          (hf.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c)).ae_hasDerivAt_integral,
          hψ'_int.ae_hasDerivAt_integral,
          ae_ne_zero_one]
          with t hdy hdz hdψ hne ht_mem
        rw [Set.uIcc_of_le (by norm_num)] at ht_mem
        have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht_mem.1 hne.1.symm, lt_of_le_of_ne ht_mem.2 hne.2⟩
        have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩
        have hye : HasDerivAt y (z t) t := (hdy ht_u 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; exact (hODE s ⟨hs.1.le, hs.2.le⟩).1)
        have hze : HasDerivAt z (f t * y t) t := by
          have := (hasDerivAt_const t (1 : ℝ)).add (hdz ht_u 0 Set.left_mem_uIcc)
          rw [zero_add] at this
          refine this.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
          exact (hODE s ⟨hs.1.le, hs.2.le⟩).2
        have hψe : HasDerivAt ψ (ψ' t) t := hdψ ht_u 0 Set.left_mem_uIcc
        have hud : HasDerivAt u1 ((f t * y t * Real.sin (ψ t) + z t * (Real.cos (ψ t) * ψ' t)) -
            (κ * (z t * Real.cos (ψ t) + y t * (-Real.sin (ψ t) * ψ' t)))) t := by
          have h1 := (hze.mul hψe.sin).sub ((hye.mul hψe.cos).const_mul κ)
          have h2 : HasDerivAt (fun s => z s * Real.sin (ψ s) - κ * y s * Real.cos (ψ s)) _ t :=
            h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring)
          refine h2.congr_deriv (by ring)
        have hval : (f t * y t * Real.sin (ψ t) + z t * (Real.cos (ψ t) * ψ' t)) -
            (κ * (z t * Real.cos (ψ t) + y t * (-Real.sin (ψ t) * ψ' t))) = gψ t * u1 t := by
          have hne_r : r2ψ t ≠ 0 := (hr2ψ_pos t ⟨ht_ioo.1.le, ht_ioo.2.le⟩).ne'
          dsimp [ψ', gψ, u1]; field_simp [hne_r]; dsimp [r2ψ]; ring
        exact hud.congr_deriv hval)
    let u2 : ℝ → ℝ := fun t => κ * y t * Real.sin (ψ t) + z t * Real.cos (ψ t)
    have hu2_sq : ∀ x ∈ Set.Icc (0 : ℝ) 1, u2 x ^ 2 = r2ψ x := fun x hx => by
      have h1 := hu1_zero x hx
      have h2 : u2 x ^ 2 + u1 x ^ 2 = r2ψ x * (Real.sin (ψ x) ^ 2 + Real.cos (ψ x) ^ 2) := by
        dsimp [u1, u2, r2ψ]; ring
      rw [h1, zero_pow (by norm_num), add_zero, Real.sin_sq_add_cos_sq, mul_one] at h2; exact h2
    have hu2_c : ContinuousOn u2 (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const.mul hy_c).mul (Real.continuous_sin.comp_continuousOn (by have := hψ_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this))).add
      (hz_c.mul (Real.continuous_cos.comp_continuousOn (by have := hψ_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this)))
    have hu2_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u2 x := by
      intro x hx; by_contra hnp
      have h0_pos : 0 < u2 0 := by have h0 := hODE 0 ⟨le_rfl, by norm_num⟩; simp [u2, y, z, ψ, h0.1, h0.2]
      obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc' hx.1 (hu2_c.mono (Set.Icc_subset_Icc le_rfl hx.2)) ⟨not_lt.mp hnp, h0_pos.le⟩
      have := hu2_sq t ⟨ht.1, le_trans ht.2 hx.2⟩
      rw [hwt, zero_pow (by norm_num)] at this; linarith [hr2ψ_pos t ⟨ht.1, le_trans ht.2 hx.2⟩]
    have hψ_rep : ∀ x ∈ Set.Icc (0 : ℝ) 1, κ * y x = u2 x * Real.sin (ψ x) ∧ z x = u2 x * Real.cos (ψ x) := by
      intro x hx
      have h1 := hu1_zero x hx
      have hsc := Real.sin_sq_add_cos_sq (ψ x)
      constructor
      · have : u2 x * Real.sin (ψ x) = u2 x * Real.sin (ψ x) - u1 x * Real.cos (ψ x) := by rw [h1]; ring
        rw [this]; dsimp [u1, u2]; linear_combination -(κ * y x) * hsc
      · have : u2 x * Real.cos (ψ x) = u2 x * Real.cos (ψ x) + u1 x * Real.sin (ψ x) := by rw [h1]; ring
        rw [this]; dsimp [u1, u2]; linear_combination -z x * hsc
    have hψ_lb : κ - (∫ t in (0 : ℝ)..1, |q t|) / κ ≤ ψ 1 := by
      have hcongr : ψ 1 = ∫ t in (0 : ℝ)..1, (κ - q t / κ * Real.sin (ψ t) ^ 2) := by
        conv_lhs => dsimp [ψ]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have ⟨hyt, hzt⟩ := hψ_rep t ht
        have hne_u : u2 t ≠ 0 := (hu2_pos t ht).ne'
        have hr_eq : r2ψ t = u2 t ^ 2 := (hu2_sq t ht).symm
        have hyt' : y t = u2 t * Real.sin (ψ t) / κ := by field_simp [hκ_pos.ne']; linarith
        dsimp [ψ', f]; rw [hr_eq, hyt', hzt]; field_simp [hne_u, hκ_pos.ne']
        rw [← hκ2, show Real.cos (ψ t) ^ 2 = 1 - Real.sin (ψ t) ^ 2 by linarith [Real.sin_sq_add_cos_sq (ψ t)]]; ring
      rw [hcongr]
      have hψ_c : ContinuousOn ψ (Set.uIcc 0 1) := hψ_ac.continuousOn
      have hsin_c : ContinuousOn (fun t => Real.sin (ψ t) ^ 2) (Set.uIcc 0 1) :=
        (Real.continuous_sin.comp_continuousOn hψ_c).pow 2
      have hterm_int : IntervalIntegrable (fun t => q t / κ * Real.sin (ψ t) ^ 2) volume 0 1 :=
        (hq.div_const κ).mul_continuousOn hsin_c
      rw [intervalIntegral.integral_sub intervalIntegrable_const hterm_int, intervalIntegral.integral_const,
          smul_eq_mul, sub_zero, one_mul]
      have hbd : ∫ t in (0 : ℝ)..1, q t / κ * Real.sin (ψ t) ^ 2 ≤ (∫ t in (0 : ℝ)..1, |q t|) / κ := by
        calc ∫ t in (0 : ℝ)..1, q t / κ * Real.sin (ψ t) ^ 2
            ≤ ∫ t in (0 : ℝ)..1, |q t| / κ := by
              refine intervalIntegral.integral_mono_on (by norm_num) hterm_int (hq.norm.div_const κ) fun t _ => ?_
              have h1 : q t / κ * Real.sin (ψ t) ^ 2 ≤ |q t / κ * Real.sin (ψ t) ^ 2| := le_abs_self _
              rw [abs_mul, abs_div, abs_of_pos hκ_pos, abs_of_nonneg (sq_nonneg (Real.sin (ψ t)))] at h1
              have hs_le : Real.sin (ψ t) ^ 2 ≤ 1 := by
                nlinarith [Real.sin_sq_add_cos_sq (ψ t), sq_nonneg (Real.cos (ψ t))]
              nlinarith [div_nonneg (abs_nonneg (q t)) hκ_pos.le]
          _ = (∫ t in (0 : ℝ)..1, |q t|) / κ := intervalIntegral.integral_div κ _
      linarith
    have hdiff_bd : |pruferTheta f 1 - ψ 1| < Real.pi / 2 := by
      have hcos_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.cos (pruferTheta f x - ψ x) := fun x hx => by
        rw [Real.cos_sub]
        have ⟨hy1, hz1⟩ := hrep x hx
        have ⟨hy2, hz2⟩ := hψ_rep x hx
        have hr1 : 0 < pruferR f x := Real.sqrt_pos.mpr (hpos x hx)
        have hr2 : 0 < u2 x := hu2_pos x hx
        have hdot : Real.cos (pruferTheta f x) * Real.cos (ψ x) + Real.sin (pruferTheta f x) * Real.sin (ψ x) =
            (z x ^ 2 + κ * y x ^ 2) / (pruferR f x * u2 x) := by
          field_simp [hr1.ne', hr2.ne']
          rw [show z x ^ 2 = (pruferR f x * Real.cos (pruferTheta f x)) * (u2 x * Real.cos (ψ x)) by rw [← hz1, ← hz2]; ring,
              show κ * y x ^ 2 = (pruferR f x * Real.sin (pruferTheta f x)) * (u2 x * Real.sin (ψ x)) by rw [← hy1, ← hy2]; ring]; ring
        rw [hdot]; exact div_pos (by nlinarith [hpos x hx, sq_nonneg (y x), sq_nonneg (z x)]) (mul_pos hr1 hr2)
      have hd_c : ContinuousOn (fun x => pruferTheta f x - ψ x) (Set.Icc (0 : ℝ) 1) := by
        have h1 := hθ_ac.continuousOn; have h2 := hψ_ac.continuousOn
        rw [Set.uIcc_of_le (by norm_num)] at h1 h2; exact h1.sub h2
      have hd0 : pruferTheta f 0 - ψ 0 = 0 := by simp [hθ0, ψ]
      by_contra hge
      push Not at hge
      rcases le_or_gt 0 (pruferTheta f 1 - ψ 1) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hge
        have hmem : Real.pi / 2 ∈ (fun x => pruferTheta f x - ψ x) '' Set.Icc (0 : ℝ) 1 :=
          intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hd_c ⟨by rw [hd0]; positivity, hge⟩
        obtain ⟨t, ht, hte⟩ := hmem
        have hct := hcos_pos t ht; dsimp only at hte; rw [hte, Real.cos_pi_div_two] at hct; linarith
      · rw [abs_of_neg hneg] at hge
        have hmem : -(Real.pi / 2) ∈ (fun x => pruferTheta f x - ψ x) '' Set.Icc (0 : ℝ) 1 :=
          intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hd_c ⟨by linarith, by rw [hd0]; linarith [Real.pi_pos]⟩
        obtain ⟨t, ht, hte⟩ := hmem
        have hct := hcos_pos t ht; dsimp only at hte; rw [hte, Real.cos_neg, Real.cos_pi_div_two] at hct; linarith
    have := abs_lt.mp hdiff_bd
    linarith
  rw [Filter.tendsto_atTop]
  intro M
  let Q := max (∫ t in (0 : ℝ)..1, |q t|) 0
  let R := max (M + Real.pi / 2 + Q + 1) 1
  filter_upwards [eventually_ge_atTop (R ^ 2)] with lam hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hκ_ge : R ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by linarith [le_max_right (M + Real.pi / 2 + Q + 1) 1] : 0 ≤ R)]
    exact Real.sqrt_le_sqrt hlam
  have hκ_ge1 : 1 ≤ Real.sqrt lam := le_trans (le_max_right _ _) hκ_ge
  have hdiv_le : (∫ t in (0 : ℝ)..1, |q t|) / Real.sqrt lam ≤ Q := by
    calc (∫ t in (0 : ℝ)..1, |q t|) / Real.sqrt lam
        ≤ Q / Real.sqrt lam := div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ Q / 1 := div_le_div_of_nonneg_left (le_max_right _ _) (by norm_num) hκ_ge1
      _ = Q := div_one Q
  have := hge lam hlam_pos
  have := le_max_left (M + Real.pi / 2 + Q + 1) 1
  linarith

private lemma isNthDirichletEigenvalue_iff_pruferTheta {q : ℝ → ℝ} {m : ℕ} {lam : ℝ}
    (hq : IntervalIntegrable q volume 0 1) (hm : 0 < m) :
    IsNthDirichletEigenvalue q m lam ↔
      pruferTheta (fun t => q t - lam) 1 = (m : ℝ) * Real.pi := by
  let θ : ℝ → ℝ := fun t => pruferTheta (fun s => q s - t) 1
  have hmono : StrictMono θ := pruferTheta_strictMono hq
  have hcont : Continuous θ := pruferTheta_continuous hq
  have hpos : ∀ t, 0 < θ t := fun t => pruferTheta_pos (hq.sub intervalIntegrable_const) 1 ⟨by norm_num, le_rfl⟩
  obtain ⟨M, _, hsmall⟩ := pruferTheta_lt_pi_of_small hq
  have htop : Tendsto θ atTop atTop := pruferTheta_tendsto_atTop hq
  have hbelow_eq : ∀ lam0 : ℝ, ∀ k : ℕ, 0 < k → θ lam0 = (k : ℝ) * Real.pi →
      let below := {t : ℝ | t < lam0 ∧ IsDirichletEigenvalue q t}
      below.Finite ∧ below.ncard = k - 1 := by
    intro lam0 k hk hθk
    let S : Set ℝ := (fun j : ℕ => ((j : ℝ) * Real.pi)) '' (Set.Ico 1 k)
    have hbij : Set.BijOn θ {t : ℝ | t < lam0 ∧ IsDirichletEigenvalue q t} S := by
      refine ⟨fun t ⟨hlt, heig⟩ => ?_, hmono.injective.injOn, fun y ⟨j, hj, hy⟩ => ?_⟩
      · have hsin : Real.sin (θ t) = 0 := (isDirichletEigenvalue_iff_pruferTheta hq).mp heig
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
        have hn_pos : 0 < n := by
          have := hpos t; rw [← hn] at this
          have : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
          exact_mod_cast this
        have hn_lt : n < k := by
          have := hmono hlt; rw [← hn, hθk] at this
          have : (n : ℝ) < k := by nlinarith [Real.pi_pos]
          exact_mod_cast this
        exact ⟨n.toNat, ⟨by omega, by omega⟩, by dsimp only; rw [← hn]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hn_pos.le)⟩
      · subst hy
        have hlo_val : θ (-M - 1) < (j : ℝ) * Real.pi := by
          have := hsmall (-M - 1) (by linarith)
          have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj.1
          nlinarith [Real.pi_pos]
        have hhi_val : (j : ℝ) * Real.pi < θ lam0 := by
          rw [hθk]; have : (j : ℝ) < k := Nat.cast_lt.mpr hj.2; nlinarith [Real.pi_pos]
        have hlo_lt_hi : -M - 1 < lam0 := by
          by_contra hge; exact absurd (hmono.monotone (not_lt.mp hge)) (not_le.mpr (hlo_val.trans hhi_val))
        obtain ⟨t, ht_icc, hte⟩ := intermediate_value_Icc hlo_lt_hi.le hcont.continuousOn ⟨hlo_val.le, hhi_val.le⟩
        have ht_lt : t < lam0 := lt_of_le_of_ne ht_icc.2 fun h => by rw [h] at hte; linarith
        refine ⟨t, ⟨ht_lt, (isDirichletEigenvalue_iff_pruferTheta hq).mpr ?_⟩, hte⟩
        change Real.sin (θ t) = 0; rw [hte, Real.sin_nat_mul_pi]
    have hS_fin : S.Finite := (Set.finite_Ico 1 k).image _
    have hfin' : {t : ℝ | t < lam0 ∧ IsDirichletEigenvalue q t}.Finite :=
      Set.Finite.of_injOn (fun x hx => hbij.mapsTo hx) hmono.injective.injOn hS_fin
    have hncard_S : S.ncard = k - 1 := by
      rw [Set.ncard_image_of_injective _ fun a b hab => by
        exact_mod_cast (mul_right_cancel₀ Real.pi_pos.ne' hab)]
      rw [Set.ncard_eq_toFinset_card' (Set.Ico 1 k)]
      simp [Set.toFinset_Ico]
    have hncard_eq : {t : ℝ | t < lam0 ∧ IsDirichletEigenvalue q t}.ncard = S.ncard := by
      rw [← hbij.image_eq, Set.ncard_image_of_injective _ hmono.injective]
    exact ⟨hfin', hncard_eq.trans hncard_S⟩
  constructor
  · rintro ⟨heig, _, hcard⟩
    have hsin : Real.sin (θ lam) = 0 := (isDirichletEigenvalue_iff_pruferTheta hq).mp heig
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hn_pos : 0 < n := by
      have := hpos lam; rw [← hn] at this
      have : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hkn : θ lam = (n.toNat : ℝ) * Real.pi := by rw [← hn]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hn_pos.le).symm
    have hcard' := (hbelow_eq lam n.toNat (by omega) hkn).2
    have hm_eq : n.toNat = m := by omega
    rwa [hm_eq] at hkn
  · intro hθm
    refine ⟨(isDirichletEigenvalue_iff_pruferTheta hq).mpr (by rw [hθm, Real.sin_nat_mul_pi]),
      hbelow_eq lam m hm hθm⟩

-- ============================================================
-- Part C: Weak-* compactness in L^p(0,1) (1 < p ≤ ∞),
--         weak-* continuity of eigenvalues, and Parent Thm 2.1
-- ============================================================

private lemma holder_setIntegral_Icc {p : ℝ} {g : ℝ → ℝ} {B : ℝ} {a b : ℝ}
    (hp : 1 < p) (hg : MemLp g (ENNReal.ofReal p) unitMeasure)
    (hB : eLpNorm g (ENNReal.ofReal p) unitMeasure ≤ ENNReal.ofReal B)
    (hB_nn : 0 ≤ B) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in a..b, |g t| ≤ B * (b - a) ^ (1 / conjExp p) := by
  have hp_pos : 0 < p := by linarith
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hpq : p.HolderConjugate (conjExp p) := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith, hp_pos.ne']; ring
  have hle_lint : ∫⁻ t in Set.Icc a b, ‖g t‖ₑ ≤
      eLpNorm g (ENNReal.ofReal p) unitMeasure * (volume (Set.Icc a b)) ^ (1 / conjExp p) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Icc a b)) hpq
      (hg.aestronglyMeasurable.aemeasurable.enorm.mono_set (Set.Icc_subset_Icc ha hb))
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at h1
    have h1' : ∫⁻ t in Set.Icc a b, ‖g t‖ₑ ≤ (∫⁻ t in Set.Icc a b, ‖g t‖ₑ ^ p) ^ (1 / p) * volume (Set.Icc a b) ^ (1 / conjExp p) := by simpa using h1
    have hmono : (∫⁻ t in Set.Icc a b, ‖g t‖ₑ ^ p) ^ (1 / p) ≤
        (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g t‖ₑ ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (lintegral_mono_set (Set.Icc_subset_Icc ha hb)) (by positivity)
    have heLp : (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g t‖ₑ ^ p) ^ (1 / p) = eLpNorm g (ENNReal.ofReal p) unitMeasure := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by simp [hp_pos]) ENNReal.ofReal_ne_top]
      simp [ENNReal.toReal_ofReal hp_pos.le, unitMeasure]
    rw [heLp] at hmono
    exact h1'.trans (mul_le_mul' hmono le_rfl)
  have hvol : volume (Set.Icc a b) = ENNReal.ofReal (b - a) := Real.volume_Icc
  rw [hvol] at hle_lint
  have hfin_rhs : ENNReal.ofReal B * ENNReal.ofReal (b - a) ^ (1 / conjExp p) =
      ENNReal.ofReal (B * (b - a) ^ (1 / conjExp p)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity),
        ← ENNReal.ofReal_mul hB_nn]
  have hle_rhs : ∫⁻ t in Set.Icc a b, ‖g t‖ₑ ≤ ENNReal.ofReal (B * (b - a) ^ (1 / conjExp p)) := by
    rw [← hfin_rhs]; exact hle_lint.trans (mul_le_mul_left hB _)
  rw [intervalIntegral.integral_of_le hab]
  have hint : IntegrableOn (fun t => |g t|) (Set.Ioc a b) volume :=
    (memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) hg).norm.mono_set
      (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb) |>.left
  calc ∫ t in Set.Ioc a b, |g t|
      = (∫⁻ t in Set.Ioc a b, ‖g t‖ₑ).toReal := by
          rw [← integral_norm_eq_lintegral_enorm ((memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) hg).mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb)).1.aestronglyMeasurable]; simp only [Real.norm_eq_abs]
    _ ≤ (∫⁻ t in Set.Icc a b, ‖g t‖ₑ).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_rhs)
            (lintegral_mono_set Set.Ioc_subset_Icc_self)
    _ ≤ (ENNReal.ofReal (B * (b - a) ^ (1 / conjExp p))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_rhs
    _ = B * (b - a) ^ (1 / conjExp p) := ENNReal.toReal_ofReal (by positivity)

private lemma weakStar_compact_Lp {p : ℝ≥0∞} {g : ℕ → ℝ → ℝ} {B : ℝ}
    (hp : 1 < p) (hB_nn : 0 ≤ B)
    (hg : ∀ n, MemLp (g n) p unitMeasure)
    (hB : ∀ n, eLpNorm (g n) p unitMeasure ≤ ENNReal.ofReal B) :
    ∃ (g_lim : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      MemLp g_lim p unitMeasure ∧
      (∀ C : ℝ, 0 ≤ C → (∀ᶠ k in atTop, eLpNorm (g (φ k)) p unitMeasure ≤ ENNReal.ofReal C) →
        eLpNorm g_lim p unitMeasure ≤ ENNReal.ofReal C) ∧
      TendstoUniformlyOn (fun k x => ∫ t in (0 : ℝ)..x, g (φ k) t)
        (fun x => ∫ t in (0 : ℝ)..x, g_lim t) atTop (Set.Icc (0 : ℝ) 1) := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let R : ℕ → ℝ → ℝ := fun n x => ∫ t in (0 : ℝ)..x, g n t
  have hg_int : ∀ n, IntervalIntegrable (g n) volume 0 1 := fun n =>
    memLp_one_intervalIntegrable hp.le (hg n)
  have hholder_all : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ n a b, 0 ≤ a → a ≤ b → b ≤ 1 → ∫ t in a..b, |g n t| ≤ B * (b - a) ^ α := by
    by_cases htop : p = ∞
    · subst htop
      refine ⟨1, by norm_num, le_rfl, fun n a b ha hab hb => ?_⟩
      rw [Real.rpow_one]
      have hae : ∀ᵐ t ∂unitMeasure, |g n t| ≤ B := by
        have h := hB n
        rw [eLpNorm_exponent_top] at h
        have := ae_le_eLpNormEssSup (f := g n) (μ := unitMeasure)
        filter_upwards [this] with t ht
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans h)
        rw [ENNReal.toReal_ofReal hB_nn] at this
        simpa [Real.norm_eq_abs] using this
      rw [intervalIntegral.integral_of_le hab]
      have hsub_ae : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), |g n t| ≤ B :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)) hae
      calc ∫ t in Set.Ioc a b, |g n t|
          ≤ ∫ _ in Set.Ioc a b, B :=
            integral_mono_ae ((hg_int n).mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb)).norm.left
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hsub_ae
        _ = B * (b - a) := by simp [mul_comm, max_eq_left (sub_nonneg.mpr hab)]
    · have hp_gt : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono htop hp
      have hpeq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal htop
      refine ⟨1 / conjExp p.toReal, div_pos one_pos (conjExp_pos hp_gt), ?_, fun n a b ha hab hb =>
        holder_setIntegral_Icc hp_gt (hpeq.symm ▸ hg n) (hpeq.symm ▸ hB n) hB_nn ha hab hb⟩
      have := conjExp_gt_one hp_gt; rw [div_le_one (by linarith)]; linarith
  obtain ⟨α, hα_pos, hα_le, hhol⟩ := hholder_all
  have hR_lip : ∀ n x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → |R n x - R n y| ≤ B * |x - y| ^ α := by
    intro n x y hx hy
    have hdiff : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → |R n b - R n a| ≤ B * (b - a) ^ α := fun a b ha hab hb => by
      have hsub1 : Set.uIcc 0 a ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le ha, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (le_trans hab hb)
      have hsub2 : Set.uIcc a b ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb
      have hadj := intervalIntegral.integral_add_adjacent_intervals ((hg_int n).mono_set hsub1) ((hg_int n).mono_set hsub2)
      have heq : R n b - R n a = ∫ t in a..b, g n t := by dsimp [R]; linarith
      rw [heq]
      exact (intervalIntegral.abs_integral_le_integral_abs hab).trans (hhol n a b ha hab hb)
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (R n x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hdiff x y hx.1 hxy hy.2
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hdiff y x hy.1 hyx hx.2
  let RB : ℕ → BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => R n x.1, by
      have := (hg_int n).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc |>.continuousOn
      rw [Set.uIcc_of_le (by norm_num)] at this; exact continuousOn_iff_continuous_domRestrict.mp this⟩
  have hK_comp : IsCompact (closure (Set.range RB)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B) B) isCompact_Icc (Set.range RB) ?_ ?_
    · rintro _ x ⟨n, rfl⟩
      have h1 := hR_lip n x.1 0 x.2 ⟨le_rfl, by norm_num⟩
      have hR0 : R n 0 = 0 := intervalIntegral.integral_same
      rw [hR0, sub_zero, sub_zero, abs_of_nonneg x.2.1] at h1
      have hxp : x.1 ^ α ≤ 1 := Real.rpow_le_one x.2.1 x.2.2 hα_pos.le
      exact abs_le.mp (h1.trans (by nlinarith))
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      let δ := (ε / (B + 1)) ^ (1 / α)
      refine ⟨δ, by positivity, fun y hy ⟨_, n, rfl⟩ => ?_⟩
      change dist (R n x.1) (R n y.1) < ε
      rw [dist_comm]
      rw [Real.dist_eq]
      have hdist : |y.1 - x.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
      have hpow : |y.1 - x.1| ^ α < ε / (B + 1) := by
        calc |y.1 - x.1| ^ α < δ ^ α := Real.rpow_lt_rpow (abs_nonneg _) hdist hα_pos
          _ = ε / (B + 1) := by
              dsimp [δ]; rw [← Real.rpow_mul (by positivity), show (1 / α) * α = 1 by field_simp [hα_pos.ne'], Real.rpow_one]
      calc |R n y.1 - R n x.1| ≤ B * |y.1 - x.1| ^ α := hR_lip n y.1 x.1 y.2 x.2
        _ ≤ (B + 1) * |y.1 - x.1| ^ α := by nlinarith [Real.rpow_nonneg (abs_nonneg (y.1 - x.1)) α]
        _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hpow (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨Rlim, _, φ, hφ_mono, hφ_lim⟩ :=
    hK_comp.tendsto_subseq fun n => subset_closure ⟨n, rfl⟩
  let R_f : ℝ → ℝ := fun x => if hx : x ∈ Set.Icc (0 : ℝ) 1 then Rlim ⟨x, hx⟩ else 0
  have hR_unif : TendstoUniformlyOn (fun k x => R (φ k) x) R_f atTop (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine eventually_atTop.mpr ⟨N, fun k hk x hx => ?_⟩
    have := lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hx⟩) (hN k hk)
    rw [show R_f x = Rlim ⟨x, hx⟩ by dsimp [R_f]; rw [dif_pos hx], dist_comm]; exact this
  have hR_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k => R (φ k) x) atTop (𝓝 (R_f x)) := fun x hx =>
    hR_unif.tendsto_at hx
  have hR_0 : R_f 0 = 0 := tendsto_nhds_unique (hR_pt 0 ⟨le_rfl, by norm_num⟩) (by simp [R])
  -- Prove R_f is AC on [0, 1] and identify deriv R_f as g_lim!
  have hR_ac : AbsolutelyContinuousOnInterval R_f 0 1 := by
    by_cases htop : p = ∞
    · subst htop
      have hlip : LipschitzOnWith (Real.toNNReal B) R_f (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le (by norm_num)]
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal B hB_nn]
        refine le_of_tendsto ((hR_pt x hx).sub (hR_pt y hy)).abs (Filter.Eventually.of_forall fun k => ?_)
        have hstep : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → |R (φ k) b - R (φ k) a| ≤ B * (b - a) := fun a b ha hab hb => by
          have hae : ∀ᵐ t ∂unitMeasure, |g (φ k) t| ≤ B := by
            have h := hB (φ k); rw [eLpNorm_exponent_top] at h
            filter_upwards [ae_le_eLpNormEssSup (f := g (φ k)) (μ := unitMeasure)] with t ht
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans h)
            rw [ENNReal.toReal_ofReal hB_nn] at this; simpa [Real.norm_eq_abs] using this
          have hsub1 : Set.uIcc 0 a ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le ha, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (le_trans hab hb)
          have hsub2 : Set.uIcc a b ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb
          have hadj := intervalIntegral.integral_add_adjacent_intervals ((hg_int (φ k)).mono_set hsub1) ((hg_int (φ k)).mono_set hsub2)
          rw [show R (φ k) b - R (φ k) a = ∫ t in a..b, g (φ k) t by dsimp [R]; linarith]
          refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
          rw [intervalIntegral.integral_of_le hab]
          calc ∫ t in Set.Ioc a b, |g (φ k) t|
              ≤ ∫ _ in Set.Ioc a b, B := integral_mono_ae ((hg_int (φ k)).mono_set hsub2).norm.left (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                  (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)) hae)
            _ = B * (b - a) := by simp [mul_comm, max_eq_left (sub_nonneg.mpr hab)]
        rcases le_total x y with hxy | hyx
        · rw [abs_sub_comm (R (φ k) x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hstep x y hx.1 hxy hy.2
        · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hstep y x hy.1 hyx hx.2
      exact hlip.absolutelyContinuousOnInterval
    · have hp_gt : 1 < p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono htop hp
      have hpeq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal htop
      rw [absolutelyContinuousOnInterval_iff]
      intro ε hε
      let δ := (ε / (B + 1)) ^ (conjExp p.toReal)
      refine ⟨δ, by positivity, fun E hE hlen => ?_⟩
      have hbd_k : ∀ k, ∑ i ∈ Finset.range E.1, dist (R (φ k) (E.2 i).1) (R (φ k) (E.2 i).2) ≤
          B * (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / conjExp p.toReal) := by
        intro k
        let U : Set ℝ := ⋃ i ∈ Finset.range E.1, Set.uIoc (E.2 i).1 (E.2 i).2
        have hU_sub : U ⊆ Set.Icc (0 : ℝ) 1 := Set.iUnion₂_subset fun i hi => by
          have hm := hE.1 i hi; rw [Set.uIcc_of_le (by norm_num)] at hm
          exact Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hm.1 hm.2)
        have hsum_le : ∑ i ∈ Finset.range E.1, ENNReal.ofReal (dist (R (φ k) (E.2 i).1) (R (φ k) (E.2 i).2)) ≤
            ∫⁻ t in U, ‖g (φ k) t‖ₑ := by
          have hdisj : Set.Pairwise (Finset.range E.1 : Set ℕ) (fun i j => Disjoint (Set.uIoc (E.2 i).1 (E.2 i).2) (Set.uIoc (E.2 j).1 (E.2 j).2)) :=
            fun i hi j hj hij => hE.2 hi hj hij
          rw [lintegral_biUnion_finset hdisj (fun i _ => measurableSet_uIoc)]
          refine Finset.sum_le_sum fun i hi => ?_
          have hm := hE.1 i hi; rw [Set.uIcc_of_le (by norm_num)] at hm
          have hstep : dist (R (φ k) (E.2 i).1) (R (φ k) (E.2 i).2) ≤ ∫ t in Set.uIoc (E.2 i).1 (E.2 i).2, |g (φ k) t| := by
            rcases le_total (E.2 i).1 (E.2 i).2 with hle | hle
            · have hsub1 : Set.uIcc 0 (E.2 i).1 ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le hm.1.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl hm.1.2
              have hsub2 : Set.uIcc (E.2 i).1 (E.2 i).2 ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le hle, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc hm.1.1 hm.2.2
              have hadj := intervalIntegral.integral_add_adjacent_intervals ((hg_int (φ k)).mono_set hsub1) ((hg_int (φ k)).mono_set hsub2)
              rw [Real.dist_eq, abs_sub_comm, show R (φ k) (E.2 i).2 - R (φ k) (E.2 i).1 = ∫ t in (E.2 i).1..(E.2 i).2, g (φ k) t by dsimp [R]; linarith,
                  Set.uIoc_of_le hle, ← intervalIntegral.integral_of_le hle]
              exact intervalIntegral.abs_integral_le_integral_abs hle
            · have hsub1 : Set.uIcc 0 (E.2 i).2 ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le hm.2.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl hm.2.2
              have hsub2 : Set.uIcc (E.2 i).2 (E.2 i).1 ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le hle, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc hm.2.1 hm.1.2
              have hadj := intervalIntegral.integral_add_adjacent_intervals ((hg_int (φ k)).mono_set hsub1) ((hg_int (φ k)).mono_set hsub2)
              rw [Real.dist_eq, show R (φ k) (E.2 i).1 - R (φ k) (E.2 i).2 = ∫ t in (E.2 i).2..(E.2 i).1, g (φ k) t by dsimp [R]; linarith,
                  Set.uIoc_of_ge hle, ← intervalIntegral.integral_of_le hle]
              exact intervalIntegral.abs_integral_le_integral_abs hle
          have hint_i : IntegrableOn (fun t => |g (φ k) t|) (Set.uIoc (E.2 i).1 (E.2 i).2) volume := by
            have hsub : Set.uIcc (E.2 i).1 (E.2 i).2 ⊆ Set.uIcc 0 1 :=
              (Set.uIcc_subset_Icc hm.1 hm.2).trans (by rw [Set.uIcc_of_le (by norm_num)])
            have hn := ((hg_int (φ k)).mono_set hsub).norm
            rcases le_total (E.2 i).1 (E.2 i).2 with hle | hle
            · rw [Set.uIoc_of_le hle]; exact hn.1
            · rw [Set.uIoc_of_ge hle]; exact hn.2
          calc ENNReal.ofReal (dist (R (φ k) (E.2 i).1) (R (φ k) (E.2 i).2))
              ≤ ENNReal.ofReal (∫ t in Set.uIoc (E.2 i).1 (E.2 i).2, |g (φ k) t|) := ENNReal.ofReal_le_ofReal hstep
            _ = ∫⁻ t in Set.uIoc (E.2 i).1 (E.2 i).2, ‖g (φ k) t‖ₑ := by
                rw [ofReal_integral_eq_lintegral_ofReal hint_i (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
                refine lintegral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
                exact Real.enorm_eq_ofReal_abs (g (φ k) t) |> Eq.symm
        have hU_vol : volume U ≤ ENNReal.ofReal (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) := by
          calc volume U ≤ ∑ i ∈ Finset.range E.1, volume (Set.uIoc (E.2 i).1 (E.2 i).2) := measure_biUnion_finset_le _ _
            _ = ∑ i ∈ Finset.range E.1, ENNReal.ofReal (dist (E.2 i).1 (E.2 i).2) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Real.volume_uIoc, Real.dist_eq, abs_sub_comm]
            _ = ENNReal.ofReal (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) :=
                (ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg).symm
        have hpq : p.toReal.HolderConjugate (conjExp p.toReal) :=
          Real.holderConjugate_iff.mpr ⟨hp_gt, by unfold conjExp; field_simp [show p.toReal - 1 ≠ 0 by linarith, (by linarith : p.toReal ≠ 0)]; ring⟩
        have hhol_U : ∫⁻ t in U, ‖g (φ k) t‖ₑ ≤
            ENNReal.ofReal (B * (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / conjExp p.toReal)) := by
          have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict U) hpq
            ((hpeq.symm ▸ hg (φ k)).aestronglyMeasurable.aemeasurable.enorm.mono_set (show U ⊆ Set.Icc (0 : ℝ) 1 from hU_sub))
            (aemeasurable_const (b := (1 : ℝ≥0∞)))
          simp only [ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at h1
          have h1' : ∫⁻ t in U, ‖g (φ k) t‖ₑ ≤ (∫⁻ t in U, ‖g (φ k) t‖ₑ ^ p.toReal) ^ (1 / p.toReal) * volume U ^ (1 / conjExp p.toReal) := by simpa using h1
          have h2 : (∫⁻ t in U, ‖g (φ k) t‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤ ENNReal.ofReal B := by
            calc (∫⁻ t in U, ‖g (φ k) t‖ₑ ^ p.toReal) ^ (1 / p.toReal)
                ≤ (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g (φ k) t‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
                  ENNReal.rpow_le_rpow (lintegral_mono_set hU_sub) (by positivity)
              _ = eLpNorm (g (φ k)) p unitMeasure := by
                  rw [← hpeq, eLpNorm_eq_lintegral_rpow_enorm (by simp [show 0 < p.toReal by linarith]) ENNReal.ofReal_ne_top]
                  simp [ENNReal.toReal_ofReal (show 0 ≤ p.toReal by linarith), unitMeasure]
              _ ≤ ENNReal.ofReal B := hB (φ k)
          have h3 : volume U ^ (1 / conjExp p.toReal) ≤
              ENNReal.ofReal ((∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / conjExp p.toReal)) := by
            have hcq : 0 < conjExp p.toReal := conjExp_pos hp_gt
            rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (by positivity)]
            exact ENNReal.rpow_le_rpow hU_vol (by positivity)
          rw [ENNReal.ofReal_mul hB_nn]
          exact h1'.trans (mul_le_mul' h2 h3)
        have htot := hsum_le.trans hhol_U
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg] at htot
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
        rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => dist_nonneg),
             ENNReal.toReal_ofReal (mul_nonneg hB_nn (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) _))] at this
      have hlim_sum : Tendsto (fun k => ∑ i ∈ Finset.range E.1, dist (R (φ k) (E.2 i).1) (R (φ k) (E.2 i).2))
          atTop (𝓝 (∑ i ∈ Finset.range E.1, dist (R_f (E.2 i).1) (R_f (E.2 i).2))) :=
        tendsto_finsetSum _ fun i hi => by
          have hm := hE.1 i hi; rw [Set.uIcc_of_le (by norm_num)] at hm
          exact (hR_pt (E.2 i).1 hm.1).dist (hR_pt (E.2 i).2 hm.2)
      have hle_R := le_of_tendsto hlim_sum (Filter.Eventually.of_forall hbd_k)
      have hpow_lt : (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / conjExp p.toReal) < ε / (B + 1) := by
        calc (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / conjExp p.toReal)
            < δ ^ (1 / conjExp p.toReal) :=
              Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ => dist_nonneg) hlen (div_pos one_pos (conjExp_pos hp_gt))
          _ = ε / (B + 1) := by
              dsimp [δ]; rw [← Real.rpow_mul (by positivity),
                show conjExp p.toReal * (1 / conjExp p.toReal) = 1 by field_simp [(conjExp_pos hp_gt).ne'], Real.rpow_one]
      calc ∑ i ∈ Finset.range E.1, dist (R_f (E.2 i).1) (R_f (E.2 i).2)
          ≤ B * (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / conjExp p.toReal) := hle_R
        _ ≤ (B + 1) * (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / conjExp p.toReal) := by
            have hnn : 0 ≤ (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ^ (1 / conjExp p.toReal) :=
              Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) _
            exact mul_le_mul_of_nonneg_right (by linarith) hnn
        _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hpow_lt (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  let g_lim : ℝ → ℝ := deriv R_f
  have hR_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, g_lim t = R_f x := fun x hx => by
    have hsub : Set.uIcc 0 x ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl hx.2
    rw [(hR_ac.mono hsub).integral_deriv_eq_sub, hR_0, sub_zero]
  -- Lower semicontinuity of eLpNorm via difference quotients!
  have hg_lsc : ∀ C : ℝ, 0 ≤ C → (∀ᶠ k in atTop, eLpNorm (g (φ k)) p unitMeasure ≤ ENNReal.ofReal C) →
      eLpNorm g_lim p unitMeasure ≤ ENNReal.ofReal C := by
    intro C hC_nn hC_ev
    by_cases htop : p = ∞
    · subst htop
      rw [eLpNorm_exponent_top]
      have hlip_C : ∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → |R_f x - R_f y| ≤ C * |x - y| := by
        intro x y hx hy
        refine le_of_tendsto ((hR_pt x hx).sub (hR_pt y hy)).abs ?_
        filter_upwards [hC_ev] with k hk
        have hae : ∀ᵐ t ∂unitMeasure, |g (φ k) t| ≤ C := by
          rw [eLpNorm_exponent_top] at hk
          filter_upwards [ae_le_eLpNormEssSup (f := g (φ k)) (μ := unitMeasure)] with t ht
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans hk)
          rw [ENNReal.toReal_ofReal hC_nn] at this; simpa [Real.norm_eq_abs] using this
        have hstep : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → |R (φ k) b - R (φ k) a| ≤ C * (b - a) := fun a b ha hab hb => by
          have hsub1 : Set.uIcc 0 a ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le ha, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (le_trans hab hb)
          have hsub2 : Set.uIcc a b ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb
          have hadj := intervalIntegral.integral_add_adjacent_intervals ((hg_int (φ k)).mono_set hsub1) ((hg_int (φ k)).mono_set hsub2)
          rw [show R (φ k) b - R (φ k) a = ∫ t in a..b, g (φ k) t by dsimp [R]; linarith]
          refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
          rw [intervalIntegral.integral_of_le hab]
          calc ∫ t in Set.Ioc a b, |g (φ k) t|
              ≤ ∫ _ in Set.Ioc a b, C := integral_mono_ae ((hg_int (φ k)).mono_set hsub2).norm.left (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                  (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)) hae)
            _ = C * (b - a) := by simp [mul_comm, max_eq_left (sub_nonneg.mpr hab)]
        rcases le_total x y with hxy | hyx
        · rw [abs_sub_comm (R (φ k) x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hstep x y hx.1 hxy hy.2
        · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hstep y x hy.1 hyx hx.2
      refine eLpNormEssSup_le_of_ae_bound ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hR_ac.ae_differentiableAt,
        ae_restrict_of_ae (ae_ne_zero_one)]
        with x hx hdiff hne
      have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 hne.1.symm, lt_of_le_of_ne hx.2 hne.2⟩
      have hd : HasDerivAt R_f (g_lim x) x := (hdiff (by rwa [Set.uIcc_of_le (by norm_num)])).hasDerivAt
      have hslope : Tendsto (fun n : ℕ => (R_f (x + (1 - x) / ((n : ℝ) + 2)) - R_f x) / ((1 - x) / ((n : ℝ) + 2))) atTop (𝓝 (g_lim x)) := by
        have ht0 : Tendsto (fun n : ℕ => x + (1 - x) / ((n : ℝ) + 2)) atTop (𝓝[≠] x) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Filter.Eventually.of_forall fun n => by
              have : 0 < (1 - x) / ((n : ℝ) + 2) := div_pos (by linarith [hx_ioo.2]) (by positivity)
              show _ ≠ x; linarith)
          simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := 1 - x)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        refine (hd.tendsto_slope.comp ht0).congr fun n => ?_
        have hne : (1 - x) / ((n : ℝ) + 2) ≠ 0 := (div_pos (by linarith [hx_ioo.2]) (by positivity)).ne'
        simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
      have hnorm : ‖g_lim x‖ ≤ C := by
        rw [Real.norm_eq_abs]
        refine le_of_tendsto hslope.abs (Filter.Eventually.of_forall fun n => ?_)
        have hh_pos : 0 < (1 - x) / ((n : ℝ) + 2) := div_pos (by linarith [hx_ioo.2]) (by positivity)
        have hh_le : (1 - x) / ((n : ℝ) + 2) ≤ 1 - x := div_le_self (by linarith [hx_ioo.2]) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
        have := hlip_C (x + (1 - x) / ((n : ℝ) + 2)) x ⟨by linarith [hx_ioo.1], by linarith⟩ hx
        simpa [abs_of_pos hh_pos] using this
      exact hnorm
    · have hp_gt : 1 < p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono htop hp
      have hp_pos : 0 < p.toReal := by linarith
      have hpeq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal htop
      -- For each h = 1/(m+2), difference quotient D_h R_f has L^p norm ≤ C!
      let D : ℕ → ℝ → ℝ := fun m x =>
        let h : ℝ := 1 / ((m : ℝ) + 2)
        if x ∈ Set.Icc 0 (1 - h) then (R_f (x + h) - R_f x) / h else 0
      have hD_meas : ∀ m, AEStronglyMeasurable (D m) unitMeasure := fun m => by
        let h : ℝ := 1 / ((m : ℝ) + 2)
        have hRc : ContinuousOn R_f (Set.Icc (0 : ℝ) 1) := by
          have := hR_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this
        have hsub : ContinuousOn (fun x => (R_f (x + h) - R_f x) / h) (Set.Icc 0 (1 - h)) :=
          (((hRc.comp (continuousOn_id.add continuousOn_const) fun x hx => ⟨by dsimp; linarith [hx.1, (by positivity : 0 < h)], by dsimp; linarith [hx.2]⟩).sub
            (hRc.mono (Set.Icc_subset_Icc le_rfl (by linarith [(by positivity : 0 < h)])))).div_const h)
        have h1 : AEStronglyMeasurable (Set.indicator (Set.Icc 0 (1 - h)) fun x => (R_f (x + h) - R_f x) / h) volume :=
          (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr (hsub.aestronglyMeasurable measurableSet_Icc)
        exact h1.restrict.congr (Filter.Eventually.of_forall fun x => by dsimp [D, Set.indicator, h]; split_ifs <;> rfl)
      have hD_bd : ∀ m, eLpNorm (D m) p unitMeasure ≤ ENNReal.ofReal C := by
        intro m
        let h : ℝ := 1 / ((m : ℝ) + 2)
        have hh_pos : 0 < h := by dsimp [h]; positivity
        have hh_lt1 : h < 1 := by dsimp [h]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
        let Dk : ℕ → ℝ → ℝ := fun k x =>
          if x ∈ Set.Icc 0 (1 - h) then (R (φ k) (x + h) - R (φ k) x) / h else 0
        have hDk_meas : ∀ k, AEStronglyMeasurable (Dk k) unitMeasure := fun k => by
          have hRc : ContinuousOn (R (φ k)) (Set.Icc (0 : ℝ) 1) := by
            have := (hg_int (φ k)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc |>.continuousOn
            rwa [Set.uIcc_of_le (by norm_num)] at this
          have hsub : ContinuousOn (fun x => (R (φ k) (x + h) - R (φ k) x) / h) (Set.Icc 0 (1 - h)) :=
            (((hRc.comp (continuousOn_id.add continuousOn_const) fun x hx => ⟨by dsimp; linarith [hx.1], by dsimp; linarith [hx.2]⟩).sub
              (hRc.mono (Set.Icc_subset_Icc le_rfl (by linarith)))).div_const h)
          have h1 : AEStronglyMeasurable (Set.indicator (Set.Icc 0 (1 - h)) fun x => (R (φ k) (x + h) - R (φ k) x) / h) volume :=
            (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr (hsub.aestronglyMeasurable measurableSet_Icc)
          exact h1.restrict.congr (Filter.Eventually.of_forall fun x => by dsimp [Dk, Set.indicator]; split_ifs <;> rfl)
        have hDk_lim : ∀ᵐ x ∂unitMeasure, Tendsto (fun k => Dk k x) atTop (𝓝 (D m x)) := by
          refine Filter.Eventually.of_forall fun x => ?_
          dsimp [Dk, D]; split_ifs with hx
          · exact ((hR_pt (x + h) ⟨by linarith [hx.1], by linarith [hx.2]⟩).sub
              (hR_pt x ⟨hx.1, by linarith [hx.2]⟩)).div_const h
          · exact tendsto_const_nhds
        refine MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := Dk) (g := D m) (p := p) (μ := unitMeasure) ?_
          hDk_meas hDk_lim
        filter_upwards [hC_ev] with k hk
        -- Prove ∫₀^{1-h} |(1/h) ∫_x^{x+h} g| ^ p dx ≤ ∫₀¹ |g| ^ p dt ≤ C ^ p via Jensen + Tonelli!
        have hgp_int : IntegrableOn (fun t => |g (φ k) t| ^ p.toReal) (Set.Icc (0 : ℝ) 1) volume := by
          have := (hpeq.symm ▸ hg (φ k)).integrable_norm_rpow (by simp [hp_pos]) ENNReal.ofReal_ne_top
          have h1 : Integrable (fun x => |g (φ k) x| ^ p.toReal) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
            simpa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs, unitMeasure, OMA.S_arxiv_2603_19824_c2.unitInterval] using this
          exact h1
        have hgp_le : ∫ t in Set.Icc (0 : ℝ) 1, |g (φ k) t| ^ p.toReal ≤ C ^ p.toReal := by
          rw [← hpeq, eLpNorm_eq_lintegral_rpow_enorm (by simp [hp_pos]) ENNReal.ofReal_ne_top] at hk
          simp only [ENNReal.toReal_ofReal hp_pos.le] at hk
          have hpow := ENNReal.rpow_le_rpow hk hp_pos.le
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
              ENNReal.ofReal_rpow_of_nonneg hC_nn hp_pos.le] at hpow
          have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
          rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hC_nn _)] at hto
          have heq : ∫ t in Set.Icc (0 : ℝ) 1, |g (φ k) t| ^ p.toReal =
              (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g (φ k) t‖ₑ ^ p.toReal).toReal := by
            have hlin : ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g (φ k) t‖ₑ ^ p.toReal =
                ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, |g (φ k) t| ^ p.toReal) := by
              rw [ofReal_integral_eq_lintegral_ofReal hgp_int (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
              refine lintegral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
              dsimp only
              rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
            rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
          exact heq ▸ hto
        have hpt_jensen : ∀ x ∈ Set.Icc (0 : ℝ) (1 - h),
            |(R (φ k) (x + h) - R (φ k) x) / h| ^ p.toReal ≤
              h⁻¹ * ∫ s in (0 : ℝ)..h, |g (φ k) (x + s)| ^ p.toReal := by
          intro x hx
          have hsub1 : Set.uIcc 0 x ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by linarith [hx.2])
          have hsub2 : Set.uIcc x (x + h) ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc hx.1 (by linarith [hx.2])
          have hadj := intervalIntegral.integral_add_adjacent_intervals ((hg_int (φ k)).mono_set hsub1) ((hg_int (φ k)).mono_set hsub2)
          have hdiff : R (φ k) (x + h) - R (φ k) x = ∫ t in x..(x + h), g (φ k) t := by dsimp [R]; linarith
          rw [hdiff, abs_div, abs_of_pos hh_pos, Real.div_rpow (abs_nonneg _) hh_pos.le]
          have hhol_x : |∫ t in x..(x + h), g (φ k) t| ≤
              (∫ t in x..(x + h), |g (φ k) t| ^ p.toReal) ^ (1 / p.toReal) * h ^ (1 / conjExp p.toReal) := by
            have hpq : p.toReal.HolderConjugate (conjExp p.toReal) :=
              Real.holderConjugate_iff.mpr ⟨hp_gt, by unfold conjExp; field_simp [show p.toReal - 1 ≠ 0 by linarith, hp_pos.ne']; ring⟩
            have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioc x (x + h))) hpq
              ((hpeq.symm ▸ hg (φ k)).aestronglyMeasurable.aemeasurable.enorm.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hx.1 (by linarith [hx.2]))))
              (aemeasurable_const (b := (1 : ℝ≥0∞)))
            simp only [ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
              Real.volume_Ioc, add_sub_cancel_left] at h1
            have h1' : ∫⁻ t in Set.Ioc x (x + h), ‖g (φ k) t‖ₑ ≤ (∫⁻ t in Set.Ioc x (x + h), ‖g (φ k) t‖ₑ ^ p.toReal) ^ (1 / p.toReal) * ENNReal.ofReal h ^ (1 / conjExp p.toReal) := by simpa using h1
            have hsub_int : IntegrableOn (fun t => |g (φ k) t| ^ p.toReal) (Set.Ioc x (x + h)) volume :=
              hgp_int.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hx.1 (by linarith [hx.2])))
            have hto := ENNReal.toReal_mono (by
              have hcq : 0 < conjExp p.toReal := conjExp_pos hp_gt
              rw [ENNReal.ofReal_rpow_of_nonneg hh_pos.le (by positivity)]
              refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_) ENNReal.ofReal_ne_top
              rw [show ∫⁻ t in Set.Ioc x (x + h), ‖g (φ k) t‖ₑ ^ p.toReal =
                  ENNReal.ofReal (∫ t in Set.Ioc x (x + h), |g (φ k) t| ^ p.toReal) by
                rw [ofReal_integral_eq_lintegral_ofReal hsub_int (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
                simp [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, Real.enorm_eq_ofReal_abs]]
              exact ENNReal.ofReal_ne_top) h1'
            rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hh_pos.le] at hto
            have hLHS : |∫ t in x..(x + h), g (φ k) t| ≤ (∫⁻ t in Set.Ioc x (x + h), ‖g (φ k) t‖ₑ).toReal := by
              refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
              rw [intervalIntegral.integral_of_le (by linarith),
                  ← integral_norm_eq_lintegral_enorm ((hg_int (φ k)).mono_set hsub2).left.aestronglyMeasurable]
              simp [Real.norm_eq_abs]
            have hRHS_eq : (∫⁻ t in Set.Ioc x (x + h), ‖g (φ k) t‖ₑ ^ p.toReal).toReal =
                ∫ t in x..(x + h), |g (φ k) t| ^ p.toReal := by
              rw [intervalIntegral.integral_of_le (by linarith),
                  show ∫ t in Set.Ioc x (x + h), |g (φ k) t| ^ p.toReal = (ENNReal.ofReal (∫ t in Set.Ioc x (x + h), |g (φ k) t| ^ p.toReal)).toReal from
                    (ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)).symm,
                  ofReal_integral_eq_lintegral_ofReal hsub_int (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
              refine congrArg ENNReal.toReal (lintegral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
              dsimp only
              rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
            rw [hRHS_eq] at hto
            exact hLHS.trans hto
          have hpow := Real.rpow_le_rpow (abs_nonneg _) hhol_x hp_pos.le
          rw [Real.mul_rpow (Real.rpow_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
                (Real.rpow_nonneg hh_pos.le _),
              ← Real.rpow_mul (intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
              one_div_mul_cancel hp_pos.ne', Real.rpow_one, ← Real.rpow_mul hh_pos.le] at hpow
          have hexp_h : (1 / conjExp p.toReal) * p.toReal = p.toReal - 1 := by
            unfold conjExp; field_simp [hp_pos.ne', show p.toReal - 1 ≠ 0 by linarith]
          rw [hexp_h] at hpow
          have hshift : ∫ t in x..(x + h), |g (φ k) t| ^ p.toReal = ∫ s in (0 : ℝ)..h, |g (φ k) (x + s)| ^ p.toReal := by
            simpa [add_comm] using (intervalIntegral.integral_comp_add_left (fun t => |g (φ k) t| ^ p.toReal) x (a := 0) (b := h)).symm
          rw [hshift] at hpow
          calc |∫ t in x..(x + h), g (φ k) t| ^ p.toReal / h ^ p.toReal
              ≤ ((∫ s in (0 : ℝ)..h, |g (φ k) (x + s)| ^ p.toReal) * h ^ (p.toReal - 1)) / h ^ p.toReal :=
                div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hh_pos.le _)
            _ = h⁻¹ * ∫ s in (0 : ℝ)..h, |g (φ k) (x + s)| ^ p.toReal := by
                rw [Real.rpow_sub hh_pos, Real.rpow_one]
                field_simp [(Real.rpow_pos_of_pos hh_pos p.toReal).ne', hh_pos.ne']
        -- Integrate hpt_jensen over x ∈ [0, 1 - h] via Tonelli (lintegral_lintegral_swap)!
        have hlint_le : ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖Dk k x‖ₑ ^ p.toReal ≤ ENNReal.ofReal (C ^ p.toReal) := by
          have hmeas_g : AEMeasurable (fun t => ‖g (φ k) t‖ₑ ^ p.toReal) unitMeasure :=
            ((hpeq.symm ▸ hg (φ k)).aestronglyMeasurable.aemeasurable.enorm).pow_const p.toReal
          have htonelli : ∫⁻ x in Set.Icc (0 : ℝ) (1 - h),
              ∫⁻ s in Set.Icc (0 : ℝ) h, ‖g (φ k) (x + s)‖ₑ ^ p.toReal ≤
              ENNReal.ofReal h * ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g (φ k) t‖ₑ ^ p.toReal := by
            have hadd_meas : AEMeasurable (fun q : ℝ × ℝ => ‖g (φ k) (q.1 + q.2)‖ₑ ^ p.toReal)
                ((volume.restrict (Set.Icc 0 (1 - h))).prod (volume.restrict (Set.Icc 0 h))) := by
              have hmap : Measure.map (fun q : ℝ × ℝ => q.1 + q.2)
                  ((volume.restrict (Set.Icc 0 (1 - h))).prod (volume.restrict (Set.Icc 0 h))) ≪ unitMeasure := by
                refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
                rw [Measure.map_apply measurable_add hs]
                rw [Measure.prod_apply (measurable_add hs)]
                have : ∀ x ∈ Set.Icc (0 : ℝ) (1 - h),
                    volume (Set.Icc 0 h ∩ ((fun s => x + s) ⁻¹' s)) = 0 := fun x hx => by
                  have hsub : (fun s => x + s) '' (Set.Icc 0 h ∩ ((fun s => x + s) ⁻¹' s)) ⊆ s ∩ Set.Icc (0 : ℝ) 1 := by
                    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨hu2, by linarith [hx.1, hu1.1], by linarith [hx.2, hu1.2]⟩
                  have hzero : volume (s ∩ Set.Icc (0 : ℝ) 1) = 0 := by
                    simpa [unitMeasure, Measure.restrict_apply hs] using hs0
                  have hvol_eq : volume ((fun s => x + s) '' (Set.Icc 0 h ∩ ((fun s => x + s) ⁻¹' s))) =
                      volume (Set.Icc 0 h ∩ ((fun s => x + s) ⁻¹' s)) := by
                    rw [Set.image_add_left, measure_preimage_add]
                  exact le_antisymm (hvol_eq ▸ (measure_mono hsub).trans hzero.le) (bot_le)
                refine (setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_).trans lintegral_zero
                rw [Measure.restrict_apply (measurable_prodMk_left (measurable_add hs))]
                have heq_s : Prod.mk x ⁻¹' ((fun q : ℝ × ℝ => q.1 + q.2) ⁻¹' s) ∩ Set.Icc 0 h = Set.Icc 0 h ∩ ((fun s => x + s) ⁻¹' s) := Set.inter_comm _ _
                rw [heq_s]; exact this x hx
              exact (hmeas_g.mono_ac hmap).comp_measurable measurable_add
            rw [lintegral_lintegral_swap hadd_meas]
            calc ∫⁻ s in Set.Icc (0 : ℝ) h, ∫⁻ x in Set.Icc (0 : ℝ) (1 - h), ‖g (φ k) (x + s)‖ₑ ^ p.toReal
                ≤ ∫⁻ _ in Set.Icc (0 : ℝ) h, ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g (φ k) t‖ₑ ^ p.toReal := by
                  refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun s hs => ?_)
                  have hshift : ∫⁻ x in Set.Icc (0 : ℝ) (1 - h), ‖g (φ k) (x + s)‖ₑ ^ p.toReal =
                      ∫⁻ t in Set.Icc s (1 - h + s), ‖g (φ k) t‖ₑ ^ p.toReal := by
                    have heq_set : (fun x => x + s) ⁻¹' Set.Icc s (1 - h + s) = Set.Icc (0 : ℝ) (1 - h) := by
                      ext x; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
                    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
                    have hind : (fun x => Set.indicator (Set.Icc 0 (1 - h)) (fun x => ‖g (φ k) (x + s)‖ₑ ^ p.toReal) x) =
                        fun x => Set.indicator (Set.Icc s (1 - h + s)) (fun t => ‖g (φ k) t‖ₑ ^ p.toReal) (x + s) := by
                      ext x; by_cases h1 : 0 ≤ x ∧ x ≤ 1 - h
                      · have h2 : s ≤ x + s ∧ x + s ≤ 1 - h + s := ⟨by linarith [h1.1], by linarith [h1.2]⟩
                        simp [Set.indicator, h1, h2]
                      · have _h2 : ¬ (s ≤ x + s ∧ x + s ≤ 1 - h + s) := fun h => h1 ⟨by linarith [h.1], by linarith [h.2]⟩
                        simp [Set.indicator, h1]
                    rw [hind, lintegral_add_right_eq_self]
                  rw [hshift]
                  exact lintegral_mono_set (Set.Icc_subset_Icc hs.1 (by linarith [hs.2]))
              _ = ENNReal.ofReal h * ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g (φ k) t‖ₑ ^ p.toReal := by
                  rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]
          have hstep1 : ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖Dk k x‖ₑ ^ p.toReal ≤
              ENNReal.ofReal h⁻¹ * ∫⁻ x in Set.Icc (0 : ℝ) (1 - h),
                ∫⁻ s in Set.Icc (0 : ℝ) h, ‖g (φ k) (x + s)‖ₑ ^ p.toReal := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            have heq_set : ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖Dk k x‖ₑ ^ p.toReal =
                ∫⁻ x in Set.Icc (0 : ℝ) (1 - h), ‖(R (φ k) (x + h) - R (φ k) x) / h‖ₑ ^ p.toReal := by
              rw [show ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖Dk k x‖ₑ ^ p.toReal =
                  ∫⁻ x in Set.Icc (0 : ℝ) 1, Set.indicator (Set.Icc 0 (1 - h))
                    (fun x => ‖(R (φ k) (x + h) - R (φ k) x) / h‖ₑ ^ p.toReal) x by
                refine setLIntegral_congr_fun measurableSet_Icc fun x _ => ?_
                dsimp [Dk, Set.indicator]; split_ifs <;> simp [enorm_zero, ENNReal.zero_rpow_of_pos hp_pos]]
              rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
                  Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl (by linarith))]
            rw [heq_set]
            refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun x hx => ?_)
            have hpt := hpt_jensen x hx
            have h1 : ‖(R (φ k) (x + h) - R (φ k) x) / h‖ₑ ^ p.toReal =
                ENNReal.ofReal (|(R (φ k) (x + h) - R (φ k) x) / h| ^ p.toReal) := by
              rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
            rw [h1]
            have hsub_int : IntegrableOn (fun s => |g (φ k) (x + s)| ^ p.toReal) (Set.Icc 0 h) volume := by
              have hcomp : IntegrableOn (fun t => |g (φ k) t| ^ p.toReal) (Set.Icc x (x + h)) volume :=
                hgp_int.mono_set (Set.Icc_subset_Icc hx.1 (by linarith [hx.2]))
              have hp' : (fun s => x + s) ⁻¹' Set.Icc x (x + h) = Set.Icc (0 : ℝ) h := by
                ext s; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h' <;> constructor <;> linarith
              exact hp' ▸ (measurePreserving_add_left volume x).integrableOn_comp_preimage (measurableEmbedding_addLeft x) |>.mpr hcomp
            have h2 : ENNReal.ofReal (h⁻¹ * ∫ s in (0 : ℝ)..h, |g (φ k) (x + s)| ^ p.toReal) =
                ENNReal.ofReal h⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) h, ‖g (φ k) (x + s)‖ₑ ^ p.toReal := by
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr hh_pos.le), intervalIntegral.integral_of_le hh_pos.le,
                  ofReal_integral_eq_lintegral_ofReal (hsub_int.mono_set Set.Ioc_subset_Icc_self)
                    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
              congr 1
              rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
              simp [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, Real.enorm_eq_ofReal_abs]
            exact (ENNReal.ofReal_le_ofReal hpt).trans_eq h2
          calc ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖Dk k x‖ₑ ^ p.toReal
              ≤ ENNReal.ofReal h⁻¹ * (ENNReal.ofReal h * ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g (φ k) t‖ₑ ^ p.toReal) :=
                hstep1.trans (mul_le_mul' le_rfl htonelli)
            _ = ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g (φ k) t‖ₑ ^ p.toReal := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh_pos.le), inv_mul_cancel₀ hh_pos.ne',
                    ENNReal.ofReal_one, one_mul]
            _ ≤ ENNReal.ofReal (C ^ p.toReal) := by
                have he := ofReal_integral_eq_lintegral_ofReal hgp_int (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
                have he' : ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, |g (φ k) t| ^ p.toReal) = ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖g (φ k) t‖ₑ ^ p.toReal := by
                  simpa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, Real.enorm_eq_ofReal_abs] using he
                rw [← he']
                exact ENNReal.ofReal_le_ofReal hgp_le
        rw [← hpeq, eLpNorm_eq_lintegral_rpow_enorm (by simp [hp_pos]) ENNReal.ofReal_ne_top]
        simp only [ENNReal.toReal_ofReal hp_pos.le]
        calc (∫⁻ x in Set.Icc (0 : ℝ) 1, ‖Dk k x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
            ≤ ENNReal.ofReal (C ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hlint_le (by positivity)
          _ = ENNReal.ofReal C := by
              rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC_nn _) (by positivity),
                  ← Real.rpow_mul hC_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have hD_lim : ∀ᵐ x ∂unitMeasure, Tendsto (fun m => D m x) atTop (𝓝 (g_lim x)) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hR_ac.ae_differentiableAt,
          ae_restrict_of_ae (ae_ne_zero_one)]
          with x hx hdiff hne
        have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 hne.1.symm, lt_of_le_of_ne hx.2 hne.2⟩
        have hd : HasDerivAt R_f (g_lim x) x := (hdiff (by rwa [Set.uIcc_of_le (by norm_num)])).hasDerivAt
        have hslope : Tendsto (fun m : ℕ => (R_f (x + 1 / ((m : ℝ) + 2)) - R_f x) / (1 / ((m : ℝ) + 2))) atTop (𝓝 (g_lim x)) := by
          have ht0 : Tendsto (fun m : ℕ => x + 1 / ((m : ℝ) + 2)) atTop (𝓝[≠] x) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
              (Filter.Eventually.of_forall fun m => by
                have : 0 < 1 / ((m : ℝ) + 2) := by positivity
                show _ ≠ x; linarith)
            simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          refine (hd.tendsto_slope.comp ht0).congr fun m => ?_
          simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
        refine hslope.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 - x))
        filter_upwards [eventually_ge_atTop M] with m hm
        have hh_le : 1 / ((m : ℝ) + 2) ≤ 1 - x := by
          rw [div_le_iff₀ (by positivity)]
          have : 1 / (1 - x) < (m : ℝ) + 2 := lt_of_lt_of_le hM (by linarith [Nat.cast_le (α := ℝ).mpr hm])
          have := (div_lt_iff₀ (by linarith [hx_ioo.2] : 0 < 1 - x)).mp this
          linarith
        dsimp [D]; rw [if_pos ⟨hx_ioo.1.le, by linarith⟩]
      exact MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall hD_bd) hD_meas hD_lim
  have hg_memLp : MemLp g_lim p unitMeasure := by
    have hle := hg_lsc B hB_nn (Filter.Eventually.of_forall fun k => hB (φ k))
    refine ⟨?_, lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩
    have := hR_ac.intervalIntegrable_deriv
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at this
    exact this.aestronglyMeasurable
  exact ⟨g_lim, φ, hφ_mono, hg_memLp, hg_lsc, by
    simpa [R, R_f, hR_eq] using hR_unif.congr_right fun x hx => (hR_eq x hx).symm⟩


private lemma isNthDirichletEigenvalue_of_antideriv_tendsto
    {p : ℝ≥0∞} {m : ℕ} {lam : ℝ} {q₀ q : ℝ → ℝ} {qs : ℕ → ℝ → ℝ} {B : ℝ}
    (hp : 1 < p) (hm : 0 < m) (hB_nn : 0 ≤ B)
    (hq₀ : MemLp q₀ p unitMeasure) (hq : MemLp q p unitMeasure)
    (hqs : ∀ k, MemLp (qs k) p unitMeasure)
    (hB : ∀ k, eLpNorm (qs k - q₀) p unitMeasure ≤ ENNReal.ofReal B)
    (heig : ∀ k, IsNthDirichletEigenvalue (qs k) m lam)
    (hR_unif : TendstoUniformlyOn (fun k x => ∫ t in (0 : ℝ)..x, (qs k t - q₀ t))
      (fun x => ∫ t in (0 : ℝ)..x, (q t - q₀ t)) atTop (Set.Icc (0 : ℝ) 1)) :
    IsNthDirichletEigenvalue q m lam := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hq₀_int : IntervalIntegrable q₀ volume 0 1 := memLp_one_intervalIntegrable hp.le hq₀
  have hq_int : IntervalIntegrable q volume 0 1 := memLp_one_intervalIntegrable hp.le hq
  have hqs_int : ∀ k, IntervalIntegrable (qs k) volume 0 1 := fun k => memLp_one_intervalIntegrable hp.le (hqs k)
  let fs : ℕ → ℝ → ℝ := fun k t => qs k t - lam
  let f : ℝ → ℝ := fun t => q t - lam
  have hfs_int : ∀ k, IntervalIntegrable (fs k) volume 0 1 := fun k => (hqs_int k).sub intervalIntegrable_const
  have hf_int : IntervalIntegrable f volume 0 1 := hq_int.sub intervalIntegrable_const
  let ys : ℕ → ℝ → ℝ := fun k => linY (fs k)
  let zs : ℕ → ℝ → ℝ := fun k => linZ (fs k)
  have hholder_all : ∃ α : ℝ, 0 < α ∧
      ∀ k a b, 0 ≤ a → a ≤ b → b ≤ 1 → ∫ t in a..b, |qs k t - q₀ t| ≤ B * (b - a) ^ α := by
    by_cases htop : p = ∞
    · subst htop
      refine ⟨1, by norm_num, fun k a b ha hab hb => ?_⟩
      rw [Real.rpow_one, intervalIntegral.integral_of_le hab]
      have hae : ∀ᵐ t ∂unitMeasure, |qs k t - q₀ t| ≤ B := by
        have h := hB k; rw [eLpNorm_exponent_top] at h
        filter_upwards [ae_le_eLpNormEssSup (f := qs k - q₀) (μ := unitMeasure)] with t ht
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans h)
        rw [ENNReal.toReal_ofReal hB_nn] at this; simpa [Real.norm_eq_abs, Pi.sub_apply] using this
      calc ∫ t in Set.Ioc a b, |qs k t - q₀ t|
          ≤ ∫ _ in Set.Ioc a b, B := integral_mono_ae
              (((hqs_int k).sub hq₀_int).mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb)).norm.left
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)) hae)
        _ = B * (b - a) := by simp [mul_comm, max_eq_left (sub_nonneg.mpr hab)]
    · have hp_gt : 1 < p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono htop hp
      have hpeq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal htop
      refine ⟨1 / conjExp p.toReal, div_pos one_pos (conjExp_pos hp_gt), fun k a b ha hab hb =>
        holder_setIntegral_Icc hp_gt (hpeq.symm ▸ (hqs k).sub hq₀) (hpeq.symm ▸ hB k) hB_nn ha hab hb⟩
  obtain ⟨α, hα_pos, hhol⟩ := hholder_all
  let L0 := ∫ t in (0 : ℝ)..1, |q₀ t - lam|
  have hL0_nn : 0 ≤ L0 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _
  have hf_L1 : ∀ k, ∫ t in (0 : ℝ)..1, (1 + |fs k t|) ≤ 1 + B + L0 := fun k => by
    have h1 := hhol k 0 1 le_rfl (by norm_num) le_rfl
    rw [sub_zero, Real.one_rpow, mul_one] at h1
    have htri : ∫ t in (0 : ℝ)..1, (1 + |fs k t|) ≤
        ∫ t in (0 : ℝ)..1, ((1 + |qs k t - q₀ t|) + |q₀ t - lam|) :=
      intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_abs_sub (hfs_int k))
        ((intervalIntegrable_const.add ((hqs_int k).sub hq₀_int).norm).add (hq₀_int.sub intervalIntegrable_const).norm)
        fun t _ => by
          have : |fs k t| ≤ |qs k t - q₀ t| + |q₀ t - lam| := by
            have := abs_add_le (qs k t - q₀ t) (q₀ t - lam)
            simpa [fs] using this
          linarith
    have hrew : ∫ t in (0 : ℝ)..1, ((1 + |qs k t - q₀ t|) + |q₀ t - lam|) =
        1 + (∫ t in (0 : ℝ)..1, |qs k t - q₀ t|) + L0 := by
      dsimp [L0]
      rw [intervalIntegral.integral_add (f := fun t => 1 + |qs k t - q₀ t|) (g := fun t => |q₀ t - lam|)
            ((intervalIntegrable_const (c := (1 : ℝ))).add ((hqs_int k).sub hq₀_int).norm)
            (hq₀_int.sub (intervalIntegrable_const (c := lam))).norm,
          intervalIntegral.integral_add (f := fun _ => (1 : ℝ)) (g := fun t => |qs k t - q₀ t|)
            (intervalIntegrable_const (c := (1 : ℝ))) ((hqs_int k).sub hq₀_int).norm,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    rw [hrew] at htri
    linarith
  let M : ℝ := 3 * Real.exp (2 * (1 + B + L0))
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hbd_k : ∀ k, ∀ x ∈ Set.Icc (0 : ℝ) 1, |ys k x| + |zs k x| ≤ M := fun k x hx => by
    have h := (linSol_spec (hfs_int k)).2.2.2.2 x hx
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hf_L1 k])) (by norm_num))
  -- Arzelà-Ascoli on ys and zs!
  let YB : ℕ → BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ := fun k =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => ys k x.1, continuousOn_iff_continuous_domRestrict.mp (linSol_spec (hfs_int k)).1⟩
  let ZB : ℕ → BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ := fun k =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => zs k x.1, continuousOn_iff_continuous_domRestrict.mp (linSol_spec (hfs_int k)).2.1⟩
  have hY_comp : IsCompact (closure (Set.range YB)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc (Set.range YB) ?_ ?_
    · rintro _ x ⟨k, rfl⟩
      exact abs_le.mp (by change |ys k x.1| ≤ M; linarith [hbd_k k x.1 x.2, abs_nonneg (zs k x.1)])
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε / (M + 1), div_pos hε (by positivity), fun y hy ⟨_, k, rfl⟩ => ?_⟩
      change dist (ys k x.1) (ys k y.1) < ε
      rw [dist_comm]
      rw [Real.dist_eq]
      have hdiff : |ys k y.1 - ys k x.1| ≤ M * |y.1 - x.1| := by
        have hstep : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → |ys k b - ys k a| ≤ M * (b - a) := fun a b ha hab hb => by
          have hODE := (linSol_spec (hfs_int k)).2.2.1
          have hz_int : IntervalIntegrable (zs k) volume 0 1 := (linSol_spec (hfs_int k)).2.1.intervalIntegrable_of_Icc (by norm_num)
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hz_int.mono_set (by rw [Set.uIcc_of_le ha, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (le_trans hab hb)))
            (hz_int.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb))
          rw [show ys k b - ys k a = ∫ t in a..b, zs k t by linarith [(hODE b ⟨le_trans ha hab, hb⟩).1, (hODE a ⟨ha, le_trans hab hb⟩).1]]
          calc |∫ t in a..b, zs k t|
              ≤ ∫ t in a..b, |zs k t| := intervalIntegral.abs_integral_le_integral_abs hab
            _ ≤ ∫ _ in a..b, M := intervalIntegral.integral_mono_on hab
                ((hz_int.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb)).norm)
                intervalIntegrable_const fun t ht => by linarith [hbd_k k t ⟨le_trans ha ht.1, le_trans ht.2 hb⟩, abs_nonneg (ys k t)]
            _ = M * (b - a) := by simp [mul_comm]
        rcases le_total y.1 x.1 with h | h
        · rw [abs_sub_comm (ys k y.1), abs_sub_comm y.1 x.1, abs_of_nonneg (sub_nonneg.mpr h)]; exact hstep y.1 x.1 y.2.1 h x.2.2
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hstep x.1 y.1 x.2.1 h y.2.2
      have hdist : |y.1 - x.1| < ε / (M + 1) := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
      nlinarith [abs_nonneg (y.1 - x.1), mul_div_cancel₀ ε (by positivity : M + 1 ≠ 0)]
  have hZ_comp : IsCompact (closure (Set.range ZB)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc (Set.range ZB) ?_ ?_
    · rintro _ x ⟨k, rfl⟩
      exact abs_le.mp (by change |zs k x.1| ≤ M; linarith [hbd_k k x.1 x.2, abs_nonneg (ys k x.1)])
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      have hAC0 : AbsolutelyContinuousOnInterval (fun t => ∫ s in (0 : ℝ)..t, |q₀ s - lam|) 0 1 :=
        (hq₀_int.sub intervalIntegrable_const).norm.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
      rw [absolutelyContinuousOnInterval_iff] at hAC0
      obtain ⟨δ0, hδ0_pos, hδ0⟩ := hAC0 (ε / (2 * M)) (div_pos hε (by positivity))
      let δ1 := (ε / (2 * M * (B + 1))) ^ (1 / α)
      refine ⟨min δ0 δ1, lt_min hδ0_pos (by positivity), fun y hy ⟨_, k, rfl⟩ => ?_⟩
      change dist (zs k x.1) (zs k y.1) < ε
      rw [dist_comm]
      rw [Real.dist_eq]
      have hstep : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → b - a < min δ0 δ1 → |zs k b - zs k a| < ε := fun a b ha hab hb hlen => by
        have hODE := (linSol_spec (hfs_int k)).2.2.1
        have hfy_int : IntervalIntegrable (fun t => fs k t * ys k t) volume 0 1 :=
          (hfs_int k).mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact (linSol_spec (hfs_int k)).1)
        have hsub1 : Set.uIcc 0 a ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le ha, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (le_trans hab hb)
        have hsub2 : Set.uIcc a b ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb
        have hadj := intervalIntegral.integral_add_adjacent_intervals (hfy_int.mono_set hsub1) (hfy_int.mono_set hsub2)
        have heq : zs k b - zs k a = ∫ t in a..b, fs k t * ys k t := by
          linarith [(hODE b ⟨le_trans ha hab, hb⟩).2, (hODE a ⟨ha, le_trans hab hb⟩).2]
        rw [heq]
        have h1 : |∫ t in a..b, fs k t * ys k t| ≤ M * ∫ t in a..b, (|qs k t - q₀ t| + |q₀ t - lam|) := by
          calc |∫ t in a..b, fs k t * ys k t|
              ≤ ∫ t in a..b, |fs k t * ys k t| := intervalIntegral.abs_integral_le_integral_abs hab
            _ ≤ ∫ t in a..b, M * (|qs k t - q₀ t| + |q₀ t - lam|) := by
                refine intervalIntegral.integral_mono_on hab (hfy_int.mono_set hsub2).norm
                  (((((hqs_int k).sub hq₀_int).mono_set hsub2).norm.add
                    ((hq₀_int.sub intervalIntegrable_const).mono_set hsub2).norm).const_mul M) fun t ht => ?_
                rw [abs_mul]
                have hyt : |ys k t| ≤ M := by linarith [hbd_k k t ⟨le_trans ha ht.1, le_trans ht.2 hb⟩, abs_nonneg (zs k t)]
                have hft : |fs k t| ≤ |qs k t - q₀ t| + |q₀ t - lam| := by
                  simpa [fs] using abs_add_le (qs k t - q₀ t) (q₀ t - lam)
                nlinarith [abs_nonneg (fs k t), abs_nonneg (ys k t)]
            _ = M * ∫ t in a..b, (|qs k t - q₀ t| + |q₀ t - lam|) := intervalIntegral.integral_const_mul _ _
        rw [intervalIntegral.integral_add (f := fun t => |qs k t - q₀ t|) (g := fun t => |q₀ t - lam|)
              (((hqs_int k).sub hq₀_int).mono_set hsub2).norm
              ((hq₀_int.sub (intervalIntegrable_const (c := lam))).mono_set hsub2).norm] at h1
        have hterm1 : ∫ t in a..b, |qs k t - q₀ t| < ε / (2 * M) := by
          have hh := hhol k a b ha hab hb
          have hpow : (b - a) ^ α < ε / (2 * M * (B + 1)) := by
            calc (b - a) ^ α < δ1 ^ α := Real.rpow_lt_rpow (sub_nonneg.mpr hab) (lt_of_lt_of_le hlen (min_le_right _ _)) hα_pos
              _ = ε / (2 * M * (B + 1)) := by
                  dsimp [δ1]; rw [← Real.rpow_mul (by positivity), show (1 / α) * α = 1 by field_simp [hα_pos.ne'], Real.rpow_one]
          have : B * (b - a) ^ α < (B + 1) * (ε / (2 * M * (B + 1))) := by
            have h1' : B * (b - a) ^ α ≤ (B + 1) * (b - a) ^ α := by nlinarith [Real.rpow_nonneg (sub_nonneg.mpr hab) α]
            exact h1'.trans_lt (mul_lt_mul_of_pos_left hpow (by positivity))
          have hsimp : (B + 1) * (ε / (2 * M * (B + 1))) = ε / (2 * M) := by field_simp [hM_pos.ne', (by positivity : B + 1 ≠ 0)]
          linarith
        have hterm2 : ∫ t in a..b, |q₀ t - lam| < ε / (2 * M) := by
          let E : ℕ × (ℕ → ℝ × ℝ) := (1, fun _ => (a, b))
          have hE : E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := ⟨fun i hi => by
            rw [Set.uIcc_of_le (by norm_num)]; exact ⟨⟨ha, le_trans hab hb⟩, ⟨le_trans ha hab, hb⟩⟩,
            fun i hi j hj hij => by simp [E] at hi hj; omega⟩
          have hEl : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 < δ0 := by
            simp only [E, Finset.range_one, Finset.sum_singleton, Real.dist_eq]
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
            exact lt_of_lt_of_le hlen (min_le_left _ _)
          have := hδ0 E hE hEl
          simp only [E, Finset.range_one, Finset.sum_singleton, Real.dist_eq, abs_sub_comm] at this
          have hsub0 : Set.uIcc 0 a ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le ha, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (le_trans hab hb)
          have hsub1' : Set.uIcc a b ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb
          have hadj0 := intervalIntegral.integral_add_adjacent_intervals
            ((hq₀_int.sub (intervalIntegrable_const (c := lam))).norm.mono_set hsub0)
            ((hq₀_int.sub (intervalIntegrable_const (c := lam))).norm.mono_set hsub1')
          have hnn0 : 0 ≤ ∫ t in a..b, |q₀ t - lam| := intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
          have hfl : ∀ u : ℝ, ∫ s in (0 : ℝ)..u, |lam - q₀ s| = ∫ s in (0 : ℝ)..u, |q₀ s - lam| := fun u =>
            intervalIntegral.integral_congr fun s _ => abs_sub_comm _ _
          rw [hfl a, hfl b, abs_sub_comm,
              show (∫ s in (0 : ℝ)..b, |q₀ s - lam|) - (∫ s in (0 : ℝ)..a, |q₀ s - lam|) = ∫ t in a..b, |q₀ t - lam| by
                have := hadj0; simp only [Real.norm_eq_abs] at this; linarith,
              abs_of_nonneg hnn0] at this
          exact this
        have hsum_lt : M * ((∫ t in a..b, |qs k t - q₀ t|) + (∫ t in a..b, |q₀ t - lam|)) < M * (ε / (2 * M) + ε / (2 * M)) :=
          mul_lt_mul_of_pos_left (add_lt_add hterm1 hterm2) hM_pos
        have hM_simp : M * (ε / (2 * M) + ε / (2 * M)) = ε := by field_simp [hM_pos.ne']; ring
        linarith
      have hdist : |y.1 - x.1| < min δ0 δ1 := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
      rcases le_total y.1 x.1 with h | h
      · rw [abs_sub_comm (zs k y.1)]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hdist
        exact hstep y.1 x.1 y.2.1 h x.2.2 hdist
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdist
        exact hstep x.1 y.1 x.2.1 h y.2.2 hdist
  obtain ⟨Ylim, _, φ1, hφ1_mono, hφ1_lim⟩ := hY_comp.tendsto_subseq fun k => subset_closure ⟨k, rfl⟩
  have hZ_sub : ∀ j, ZB (φ1 j) ∈ closure (Set.range ZB) := fun j => subset_closure ⟨φ1 j, rfl⟩
  obtain ⟨Zlim, _, φ2, hφ2_mono, hφ2_lim⟩ := hZ_comp.tendsto_subseq hZ_sub
  let φ := φ1 ∘ φ2
  have hY_lim' : Tendsto (fun j => YB (φ j)) atTop (𝓝 Ylim) := hφ1_lim.comp hφ2_mono.tendsto_atTop
  have hZ_lim' : Tendsto (fun j => ZB (φ j)) atTop (𝓝 Zlim) := hφ2_lim
  let y : ℝ → ℝ := fun x => if hx : x ∈ Set.Icc (0 : ℝ) 1 then Ylim ⟨x, hx⟩ else 0
  let z : ℝ → ℝ := fun x => if hx : x ∈ Set.Icc (0 : ℝ) 1 then Zlim ⟨x, hx⟩ else 0
  have hy_c : ContinuousOn y (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.Icc (0 : ℝ) 1).domRestrict y = Ylim := funext fun ⟨x, hx⟩ => by dsimp [y]; rw [dif_pos hx]
    rw [hfun]; exact Ylim.continuous
  have hz_c : ContinuousOn z (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Set.Icc (0 : ℝ) 1).domRestrict z = Zlim := funext fun ⟨x, hx⟩ => by dsimp [z]; rw [dif_pos hx]
    rw [hfun]; exact Zlim.continuous
  have hY_unif : TendstoUniformlyOn (fun j x => ys (φ j) x) y atTop (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hY_lim' ε hε
    refine eventually_atTop.mpr ⟨N, fun j hj x hx => ?_⟩
    rw [show y x = Ylim ⟨x, hx⟩ by dsimp [y]; rw [dif_pos hx], dist_comm]
    exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := YB (φ j)) (g := Ylim) ⟨x, hx⟩) (hN j hj)
  have hZ_unif : TendstoUniformlyOn (fun j x => zs (φ j) x) z atTop (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hZ_lim' ε hε
    refine eventually_atTop.mpr ⟨N, fun j hj x hx => ?_⟩
    rw [show z x = Zlim ⟨x, hx⟩ by dsimp [z]; rw [dif_pos hx], dist_comm]
    exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := ZB (φ j)) (g := Zlim) ⟨x, hx⟩) (hN j hj)
  let Rs : ℕ → ℝ → ℝ := fun k x => ∫ t in (0 : ℝ)..x, (qs k t - q₀ t)
  let R : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (q t - q₀ t)
  have hR_sub : TendstoUniformlyOn (fun j x => Rs (φ j) x) R atTop (Set.Icc (0 : ℝ) 1) :=
    by rw [Metric.tendstoUniformlyOn_iff] at hR_unif ⊢; intro ε hε; exact (hφ1_mono.comp hφ2_mono).tendsto_atTop.eventually (hR_unif ε hε)
  -- Pass to limit in integral ODE via integration by parts!
  have hODE_lim : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      y x = ∫ t in (0 : ℝ)..x, z t ∧ z x = 1 + ∫ t in (0 : ℝ)..x, f t * y t := by
    intro x hx
    have hsub : Set.uIcc 0 x ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl hx.2
    have hsub' : Set.uIcc 0 x ⊆ Set.Icc (0 : ℝ) 1 := by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc le_rfl hx.2
    constructor
    · have hRHS : Tendsto (fun j => ∫ t in (0 : ℝ)..x, zs (φ j) t) atTop (𝓝 (∫ t in (0 : ℝ)..x, z t)) :=
        intervalIntegral_tendsto_dom_forall (bound := fun _ => M)
          (fun j => (((linSol_spec (hfs_int (φ j))).2.1.mono hsub').aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
          intervalIntegrable_const
          (fun j t ht => by
            rw [Real.norm_eq_abs]; linarith [hbd_k (φ j) t (hsub' (Set.uIoc_subset_uIcc ht)), abs_nonneg (ys (φ j) t)])
          (fun t ht => hZ_unif.tendsto_at (hsub' (Set.uIoc_subset_uIcc ht)))
      have hLHS : Tendsto (fun j => ys (φ j) x) atTop (𝓝 (y x)) := hY_unif.tendsto_at hx
      have hEq : (fun j => ys (φ j) x) = fun j => ∫ t in (0 : ℝ)..x, zs (φ j) t := by
        ext j; exact ((linSol_spec (hfs_int (φ j))).2.2.1 x hx).1
      exact tendsto_nhds_unique hLHS (hEq ▸ hRHS)
    · -- IBP identity: ∫₀ˣ (qs_k - q₀) y_k = R_k x * y_k x - ∫₀ˣ R_k z_k
      have hIBP_k : ∀ j, ∫ t in (0 : ℝ)..x, (qs (φ j) t - q₀ t) * ys (φ j) t =
          Rs (φ j) x * ys (φ j) x - ∫ t in (0 : ℝ)..x, Rs (φ j) t * zs (φ j) t := fun j => by
        have hR_ac : AbsolutelyContinuousOnInterval (Rs (φ j)) 0 x :=
          (((hqs_int (φ j)).sub hq₀_int).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).mono hsub
        have hy_ac : AbsolutelyContinuousOnInterval (ys (φ j)) 0 x := by
          have := ((linSol_spec (hfs_int (φ j))).2.1.intervalIntegrable_of_Icc (by norm_num)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
          exact ac_congr_uIcc (this.mono hsub) fun t ht => ((linSol_spec (hfs_int (φ j))).2.2.1 t (hsub' ht)).1.symm
        have hIBP := hR_ac.integral_deriv_mul_eq_sub hy_ac
        have hc1 : ∫ t in (0 : ℝ)..x, deriv (Rs (φ j)) t * ys (φ j) t =
            ∫ t in (0 : ℝ)..x, (qs (φ j) t - q₀ t) * ys (φ j) t := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [((hqs_int (φ j)).sub hq₀_int).ae_hasDerivAt_integral] with t hdt ht_mem
          rw [Set.uIoc_of_le hx.1] at ht_mem
          have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := hsub (by rw [Set.uIcc_of_le hx.1]; exact ⟨ht_mem.1.le, ht_mem.2⟩)
          rw [(hdt ht_u 0 Set.left_mem_uIcc).deriv]
        have hc2 : ∫ t in (0 : ℝ)..x, Rs (φ j) t * deriv (ys (φ j)) t =
            ∫ t in (0 : ℝ)..x, Rs (φ j) t * zs (φ j) t := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [((linSol_spec (hfs_int (φ j))).2.1.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral,
            ae_ne_zero_one]
            with t hdt hne ht_mem
          rw [Set.uIoc_of_le hx.1] at ht_mem
          have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_mem.1, lt_of_le_of_ne (le_trans ht_mem.2 hx.2) hne.2⟩
          have hye : HasDerivAt (ys (φ j)) (zs (φ j) t) t :=
            (hdt (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩) 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
              filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
              exact ((linSol_spec (hfs_int (φ j))).2.2.1 s ⟨hs.1.le, hs.2.le⟩).1)
          rw [hye.deriv]
        have hadd := intervalIntegral.integral_add
          (f := fun t => deriv (Rs (φ j)) t * ys (φ j) t) (g := fun t => Rs (φ j) t * deriv (ys (φ j)) t)
          ((((hqs_int (φ j)).sub hq₀_int).mono_set hsub).mul_continuousOn ((linSol_spec (hfs_int (φ j))).1.mono hsub') |>.congr_ae (by
            filter_upwards [ae_restrict_of_ae ((hqs_int (φ j)).sub hq₀_int).ae_hasDerivAt_integral, ae_restrict_mem measurableSet_uIoc] with t hdt ht_mem
            change (qs (φ j) t - q₀ t) * ys (φ j) t = deriv (Rs (φ j)) t * ys (φ j) t
            rw [(hdt (hsub (Set.uIoc_subset_uIcc ht_mem)) 0 Set.left_mem_uIcc).deriv]))
          (by
            have hRc : ContinuousOn (Rs (φ j)) (Set.uIcc 0 x) := hR_ac.continuousOn
            have hzc : ContinuousOn (zs (φ j)) (Set.uIcc 0 x) := (linSol_spec (hfs_int (φ j))).2.1.mono hsub'
            refine (hRc.mul hzc).intervalIntegrable.congr_ae ?_
            filter_upwards [ae_restrict_of_ae ((linSol_spec (hfs_int (φ j))).2.1.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral,
              ae_restrict_of_ae ae_ne_zero_one, ae_restrict_mem measurableSet_uIoc]
              with t hdt hne ht_mem
            rw [Set.uIoc_of_le hx.1] at ht_mem
            have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_mem.1, lt_of_le_of_ne (le_trans ht_mem.2 hx.2) hne.2⟩
            have hye : HasDerivAt (ys (φ j)) (zs (φ j) t) t :=
              (hdt (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩) 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
                filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
                exact ((linSol_spec (hfs_int (φ j))).2.2.1 s ⟨hs.1.le, hs.2.le⟩).1)
            change Rs (φ j) t * zs (φ j) t = Rs (φ j) t * deriv (ys (φ j)) t
            rw [hye.deriv])
        rw [hadd, hc1, hc2] at hIBP
        have hR0 : Rs (φ j) 0 = 0 := intervalIntegral.integral_same
        rw [hR0, zero_mul, sub_zero] at hIBP; linarith
      have hIBP_lim : ∫ t in (0 : ℝ)..x, (q t - q₀ t) * y t =
          R x * y x - ∫ t in (0 : ℝ)..x, R t * z t := by
        have hR_ac : AbsolutelyContinuousOnInterval R 0 x :=
          ((hq_int.sub hq₀_int).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).mono hsub
        have hy_ac : AbsolutelyContinuousOnInterval y 0 x := by
          have := (hz_c.intervalIntegrable_of_Icc (by norm_num)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
          refine ac_congr_uIcc (this.mono hsub) fun t ht => ?_
          have hRHS : Tendsto (fun j => ∫ s in (0 : ℝ)..t, zs (φ j) s) atTop (𝓝 (∫ s in (0 : ℝ)..t, z s)) := by
            have hst : Set.uIcc 0 t ⊆ Set.Icc (0 : ℝ) 1 := (by
              rw [Set.uIcc_of_le (hsub' ht).1]; exact Set.Icc_subset_Icc le_rfl (hsub' ht).2)
            exact intervalIntegral_tendsto_dom_forall (bound := fun _ => M)
              (fun j => (((linSol_spec (hfs_int (φ j))).2.1.mono hst).aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
              intervalIntegrable_const
              (fun j s hs => by
                rw [Real.norm_eq_abs]; linarith [hbd_k (φ j) s (hst (Set.uIoc_subset_uIcc hs)), abs_nonneg (ys (φ j) s)])
              (fun s hs => hZ_unif.tendsto_at (hst (Set.uIoc_subset_uIcc hs)))
          exact (tendsto_nhds_unique (hY_unif.tendsto_at (hsub' ht))
            ((funext fun j => ((linSol_spec (hfs_int (φ j))).2.2.1 t (hsub' ht)).1) ▸ hRHS)).symm
        have hIBP := hR_ac.integral_deriv_mul_eq_sub hy_ac
        have hyeq_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, y t = ∫ s in (0 : ℝ)..t, z s := fun t ht => by
          have hst : Set.uIcc 0 t ⊆ Set.Icc (0 : ℝ) 1 := by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2
          have hRHS : Tendsto (fun j => ∫ s in (0 : ℝ)..t, zs (φ j) s) atTop (𝓝 (∫ s in (0 : ℝ)..t, z s)) :=
            intervalIntegral_tendsto_dom_forall (bound := fun _ => M)
              (fun j => (((linSol_spec (hfs_int (φ j))).2.1.mono hst).aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
              intervalIntegrable_const
              (fun j s hs => by
                rw [Real.norm_eq_abs]; linarith [hbd_k (φ j) s (hst (Set.uIoc_subset_uIcc hs)), abs_nonneg (ys (φ j) s)])
              (fun s hs => hZ_unif.tendsto_at (hst (Set.uIoc_subset_uIcc hs)))
          exact tendsto_nhds_unique (hY_unif.tendsto_at ht)
            ((funext fun j => ((linSol_spec (hfs_int (φ j))).2.2.1 t ht).1) ▸ hRHS)
        have hc1 : ∫ t in (0 : ℝ)..x, deriv R t * y t = ∫ t in (0 : ℝ)..x, (q t - q₀ t) * y t := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(hq_int.sub hq₀_int).ae_hasDerivAt_integral] with t hdt ht_mem
          rw [(hdt (hsub (Set.uIoc_subset_uIcc ht_mem)) 0 Set.left_mem_uIcc).deriv]
        have hc2 : ∫ t in (0 : ℝ)..x, R t * deriv y t = ∫ t in (0 : ℝ)..x, R t * z t := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(hz_c.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral,
            ae_ne_zero_one]
            with t hdt hne ht_mem
          rw [Set.uIoc_of_le hx.1] at ht_mem
          have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_mem.1, lt_of_le_of_ne (le_trans ht_mem.2 hx.2) hne.2⟩
          have hye : HasDerivAt y (z t) t :=
            (hdt (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩) 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
              filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; exact hyeq_all s ⟨hs.1.le, hs.2.le⟩)
          rw [hye.deriv]
        have hadd := intervalIntegral.integral_add
          (f := fun t => deriv R t * y t) (g := fun t => R t * deriv y t)
          (((hq_int.sub hq₀_int).mono_set hsub).mul_continuousOn (hy_c.mono hsub') |>.congr_ae (by
            filter_upwards [ae_restrict_of_ae (hq_int.sub hq₀_int).ae_hasDerivAt_integral, ae_restrict_mem measurableSet_uIoc] with t hdt ht_mem
            change (q t - q₀ t) * y t = deriv R t * y t
            rw [(hdt (hsub (Set.uIoc_subset_uIcc ht_mem)) 0 Set.left_mem_uIcc).deriv]))
          ((hR_ac.continuousOn.mul (hz_c.mono hsub')).intervalIntegrable.congr_ae (by
            filter_upwards [ae_restrict_of_ae (hz_c.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral,
              ae_restrict_of_ae ae_ne_zero_one, ae_restrict_mem measurableSet_uIoc]
              with t hdt hne ht_mem
            rw [Set.uIoc_of_le hx.1] at ht_mem
            have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_mem.1, lt_of_le_of_ne (le_trans ht_mem.2 hx.2) hne.2⟩
            have hye : HasDerivAt y (z t) t :=
              (hdt (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩) 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
                filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; exact hyeq_all s ⟨hs.1.le, hs.2.le⟩)
            change R t * z t = R t * deriv y t
            rw [hye.deriv]))
        rw [hadd, hc1, hc2] at hIBP
        have hR0 : R 0 = 0 := intervalIntegral.integral_same
        rw [hR0, zero_mul, sub_zero] at hIBP; linarith
      have hRz_lim : Tendsto (fun j => ∫ t in (0 : ℝ)..x, Rs (φ j) t * zs (φ j) t) atTop
          (𝓝 (∫ t in (0 : ℝ)..x, R t * z t)) :=
        intervalIntegral_tendsto_dom_forall (bound := fun _ => B * M)
          (fun j => (((((hqs_int (φ j)).sub hq₀_int).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).continuousOn.mono hsub |>.mul
            ((linSol_spec (hfs_int (φ j))).2.1.mono hsub')).aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
          intervalIntegrable_const
          (fun j t ht => by
            have ht_u := hsub' (Set.uIoc_subset_uIcc ht)
            rw [Real.norm_eq_abs, abs_mul]
            have hR_bd : |Rs (φ j) t| ≤ B := by
              have h1 := (intervalIntegral.abs_integral_le_integral_abs ht_u.1).trans (hhol (φ j) 0 t le_rfl ht_u.1 ht_u.2)
              rw [sub_zero] at h1
              exact h1.trans (by nlinarith [Real.rpow_le_one ht_u.1 ht_u.2 hα_pos.le])
            have hz_bd : |zs (φ j) t| ≤ M := by linarith [hbd_k (φ j) t ht_u, abs_nonneg (ys (φ j) t)]
            exact mul_le_mul hR_bd hz_bd (abs_nonneg _) hB_nn)
          (fun t ht =>
            (hR_sub.tendsto_at (hsub' (Set.uIoc_subset_uIcc ht))).mul (hZ_unif.tendsto_at (hsub' (Set.uIoc_subset_uIcc ht))))
      have h0y_lim : Tendsto (fun j => ∫ t in (0 : ℝ)..x, (q₀ t - lam) * ys (φ j) t) atTop
          (𝓝 (∫ t in (0 : ℝ)..x, (q₀ t - lam) * y t)) :=
        intervalIntegral_tendsto_dom_forall (bound := fun t => |q₀ t - lam| * M)
          (fun j => ii_aem (((hq₀_int.sub intervalIntegrable_const).mono_set hsub).mul_continuousOn
            ((linSol_spec (hfs_int (φ j))).1.mono hsub')))
          (((hq₀_int.sub intervalIntegrable_const).mono_set hsub).norm.mul_const M)
          (fun j t ht => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (by linarith [hbd_k (φ j) t (hsub' (Set.uIoc_subset_uIcc ht)), abs_nonneg (zs (φ j) t)]) (abs_nonneg _))
          (fun t ht =>
            tendsto_const_nhds.mul (hY_unif.tendsto_at (hsub' (Set.uIoc_subset_uIcc ht))))
      have hsplit_k : ∀ j, zs (φ j) x = 1 + (Rs (φ j) x * ys (φ j) x - ∫ t in (0 : ℝ)..x, Rs (φ j) t * zs (φ j) t) +
          ∫ t in (0 : ℝ)..x, (q₀ t - lam) * ys (φ j) t := fun j => by
        have h := ((linSol_spec (hfs_int (φ j))).2.2.1 x hx).2
        have hfn : (fun t => fs (φ j) t * ys (φ j) t) = fun t => (qs (φ j) t - q₀ t) * ys (φ j) t + (q₀ t - lam) * ys (φ j) t := by
          ext t; dsimp [fs]; ring
        rw [hfn, intervalIntegral.integral_add
              (((hqs_int (φ j)).sub hq₀_int).mono_set hsub |>.mul_continuousOn ((linSol_spec (hfs_int (φ j))).1.mono hsub'))
              ((hq₀_int.sub intervalIntegrable_const).mono_set hsub |>.mul_continuousOn ((linSol_spec (hfs_int (φ j))).1.mono hsub')),
            hIBP_k j] at h
        linarith
      have hRHS_lim : Tendsto (fun j => 1 + (Rs (φ j) x * ys (φ j) x - ∫ t in (0 : ℝ)..x, Rs (φ j) t * zs (φ j) t) +
          ∫ t in (0 : ℝ)..x, (q₀ t - lam) * ys (φ j) t) atTop
          (𝓝 (1 + (R x * y x - ∫ t in (0 : ℝ)..x, R t * z t) + ∫ t in (0 : ℝ)..x, (q₀ t - lam) * y t)) :=
        (tendsto_const_nhds.add (((hR_sub.tendsto_at hx).mul (hY_unif.tendsto_at hx)).sub hRz_lim)).add h0y_lim
      have hz_eq := tendsto_nhds_unique (hZ_unif.tendsto_at hx) ((funext hsplit_k) ▸ hRHS_lim)
      have hfn : (fun t => f t * y t) = fun t => (q t - q₀ t) * y t + (q₀ t - lam) * y t := by ext t; dsimp [f]; ring
      rw [hfn, intervalIntegral.integral_add
            ((hq_int.sub hq₀_int).mono_set hsub |>.mul_continuousOn (hy_c.mono hsub'))
            ((hq₀_int.sub intervalIntegrable_const).mono_set hsub |>.mul_continuousOn (hy_c.mono hsub')),
          hIBP_lim]
      linarith
  -- Identify (y, z) = (linY f, linZ f) and prove |θ_k(1) - θ(1)| < π/2 for large j!
  have ⟨hyeq, hzeq⟩ := linSol_eq_of_isSol hf_int hy_c hz_c hODE_lim
  have hr_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < pruferR f x := fun x hx =>
    Real.sqrt_pos.mpr ((linSol_spec hf_int).2.2.2.1 x hx)
  have hr_c : ContinuousOn (pruferR f) (Set.Icc (0 : ℝ) 1) :=
    (((linSol_spec hf_int).1.pow 2).add ((linSol_spec hf_int).2.1.pow 2)).sqrt
  obtain ⟨xm, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, by norm_num⟩⟩ hr_c
  let δ := pruferR f xm
  have hδ_pos : 0 < δ := hr_pos xm hxm_mem
  have hdot_pos' : ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < ys (φ j) x * linY f x + zs (φ j) x * linZ f x := by
    have hε : 0 < δ ^ 2 / (4 * M) := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hY_unif (δ ^ 2 / (4 * M)) hε,
                    Metric.tendstoUniformlyOn_iff.mp hZ_unif (δ ^ 2 / (4 * M)) hε] with j hjY hjZ x hx
    have h1 := hjY x hx; rw [Real.dist_eq, hyeq hx, abs_sub_comm] at h1
    have h2 := hjZ x hx; rw [Real.dist_eq, hzeq hx, abs_sub_comm] at h2
    have hsum_lim : |linY f x| + |linZ f x| ≤ M := by
      rw [← hyeq hx, ← hzeq hx]
      exact le_of_tendsto ((hY_unif.tendsto_at hx).abs.add (hZ_unif.tendsto_at hx).abs)
        (Filter.Eventually.of_forall fun k => hbd_k (φ k) x hx)
    have hlin : δ ^ 2 ≤ linY f x ^ 2 + linZ f x ^ 2 := by
      have hm := hxm_min hx
      have hsq : δ ^ 2 ≤ pruferR f x ^ 2 := pow_le_pow_left₀ hδ_pos.le hm 2
      simpa [pruferR, Real.sq_sqrt ((linSol_spec hf_int).2.2.2.1 x hx).le] using hsq
    have hdiff : |(ys (φ j) x - linY f x) * linY f x + (zs (φ j) x - linZ f x) * linZ f x| < δ ^ 2 := by
      calc |(ys (φ j) x - linY f x) * linY f x + (zs (φ j) x - linZ f x) * linZ f x|
          ≤ |ys (φ j) x - linY f x| * |linY f x| + |zs (φ j) x - linZ f x| * |linZ f x| := by
            linarith [abs_add_le ((ys (φ j) x - linY f x) * linY f x) ((zs (φ j) x - linZ f x) * linZ f x),
                      abs_mul (ys (φ j) x - linY f x) (linY f x),
                      abs_mul (zs (φ j) x - linZ f x) (linZ f x)]
        _ ≤ (δ ^ 2 / (4 * M)) * (|linY f x| + |linZ f x|) := by
            nlinarith [abs_nonneg (linY f x), abs_nonneg (linZ f x)]
        _ ≤ (δ ^ 2 / (4 * M)) * M := by gcongr
        _ = δ ^ 2 / 4 := by field_simp [hM_pos.ne']
        _ < δ ^ 2 := by linarith [sq_pos_of_pos hδ_pos]
    have := abs_lt.mp hdiff; linarith
  obtain ⟨j, hj⟩ := hdot_pos'.exists
  have hθj_eq : pruferTheta (fs (φ j)) 1 = (m : ℝ) * Real.pi :=
    (isNthDirichletEigenvalue_iff_pruferTheta (hqs_int (φ j)) hm).mp (heig (φ j))
  have ⟨hθj_ac, hθj_0, hrep_j, _⟩ := prufer_rep (hfs_int (φ j))
  have ⟨hθ_ac, hθ_0, hrep_f, _⟩ := prufer_rep hf_int
  have hcos_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.cos (pruferTheta (fs (φ j)) x - pruferTheta f x) := fun x hx => by
    rw [Real.cos_sub]
    have ⟨hy1, hz1⟩ := hrep_j x hx
    have ⟨hy2, hz2⟩ := hrep_f x hx
    have hr1 : 0 < pruferR (fs (φ j)) x := Real.sqrt_pos.mpr ((linSol_spec (hfs_int (φ j))).2.2.2.1 x hx)
    have hr2 : 0 < pruferR f x := hr_pos x hx
    have hdot : Real.cos (pruferTheta (fs (φ j)) x) * Real.cos (pruferTheta f x) +
        Real.sin (pruferTheta (fs (φ j)) x) * Real.sin (pruferTheta f x) =
        (ys (φ j) x * linY f x + zs (φ j) x * linZ f x) / (pruferR (fs (φ j)) x * pruferR f x) := by
      field_simp [hr1.ne', hr2.ne']
      rw [show ys (φ j) x * linY f x = (pruferR (fs (φ j)) x * Real.sin (pruferTheta (fs (φ j)) x)) * (pruferR f x * Real.sin (pruferTheta f x)) by rw [← hy1, ← hy2],
          show zs (φ j) x * linZ f x = (pruferR (fs (φ j)) x * Real.cos (pruferTheta (fs (φ j)) x)) * (pruferR f x * Real.cos (pruferTheta f x)) by rw [← hz1, ← hz2]]; ring
    rw [hdot]; exact div_pos (hj x hx) (mul_pos hr1 hr2)
  have hd_c : ContinuousOn (fun x => pruferTheta (fs (φ j)) x - pruferTheta f x) (Set.Icc (0 : ℝ) 1) := by
    have h1 := hθj_ac.continuousOn; have h2 := hθ_ac.continuousOn
    rw [Set.uIcc_of_le (by norm_num)] at h1 h2; exact h1.sub h2
  have hdiff_lt : |pruferTheta (fs (φ j)) 1 - pruferTheta f 1| < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hd0 : pruferTheta (fs (φ j)) 0 - pruferTheta f 0 = 0 := by simp [hθj_0, hθ_0]
    rcases le_or_gt 0 (pruferTheta (fs (φ j)) 1 - pruferTheta f 1) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hge
      have hmem : Real.pi / 2 ∈ (fun x => pruferTheta (fs (φ j)) x - pruferTheta f x) '' Set.Icc (0 : ℝ) 1 :=
        intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hd_c ⟨by rw [hd0]; positivity, hge⟩
      obtain ⟨t, ht, hte⟩ := hmem
      have hct := hcos_pos t ht; dsimp only at hte; rw [hte, Real.cos_pi_div_two] at hct; linarith
    · rw [abs_of_neg hneg] at hge
      have hmem : -(Real.pi / 2) ∈ (fun x => pruferTheta (fs (φ j)) x - pruferTheta f x) '' Set.Icc (0 : ℝ) 1 :=
        intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hd_c ⟨by linarith, by rw [hd0]; linarith [Real.pi_pos]⟩
      obtain ⟨t, ht, hte⟩ := hmem
      have hct := hcos_pos t ht; dsimp only at hte; rw [hte, Real.cos_neg, Real.cos_pi_div_two] at hct; linarith
  have hsin_f : Real.sin (pruferTheta f 1) = 0 := by
    have : linY f 1 = 0 := by rw [← hyeq ⟨by norm_num, le_rfl⟩]; exact tendsto_nhds_unique (hY_unif.tendsto_at ⟨by norm_num, le_rfl⟩) (by
      have heq_0 : ∀ k, ys (φ k) 1 = 0 := fun k => by
        dsimp only [ys]; rw [((prufer_rep (hfs_int (φ k))).2.2.1 1 ⟨by norm_num, le_rfl⟩).1,
            (isNthDirichletEigenvalue_iff_pruferTheta (hqs_int (φ k)) hm).mp (heig (φ k)),
            Real.sin_nat_mul_pi, mul_zero]
      simp [heq_0])
    rw [(hrep_f 1 ⟨by norm_num, le_rfl⟩).1] at this
    exact (mul_eq_zero.mp this).resolve_left (hr_pos 1 ⟨by norm_num, le_rfl⟩).ne'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin_f
  rw [hθj_eq, ← hn] at hdiff_lt
  have hnm : |(m : ℝ) - (n : ℝ)| < 1 / 2 := by
    have h1 : |((m : ℝ) - (n : ℝ)) * Real.pi| < Real.pi / 2 := by
      simpa [sub_mul] using hdiff_lt
    rw [abs_mul, abs_of_pos Real.pi_pos] at h1
    nlinarith [Real.pi_pos]
  have hmn_int : (m : ℤ) = n := by
    have := abs_lt.mp hnm
    have h1 : (m : ℝ) - 1 < n := by linarith
    have h2 : (n : ℝ) < (m : ℝ) + 1 := by linarith
    have h1' : (m : ℤ) - 1 < n := by exact_mod_cast h1
    have h2' : n < (m : ℤ) + 1 := by exact_mod_cast h2
    omega
  refine (isNthDirichletEigenvalue_iff_pruferTheta hq_int hm).mpr ?_
  rw [← hn, ← hmn_int]; push_cast; rfl

private lemma isNthDirichletEigenvalue_const {m : ℕ} {c : ℝ} (hm : 0 < m) :
    IsNthDirichletEigenvalue (fun _ => c) m (c + (m : ℝ) ^ 2 * Real.pi ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmp_pos : 0 < (m : ℝ) * Real.pi := by positivity
  let f : ℝ → ℝ := fun _ => c - (c + (m : ℝ) ^ 2 * Real.pi ^ 2)
  have hf : IntervalIntegrable f volume 0 1 := intervalIntegrable_const
  let y : ℝ → ℝ := fun t => Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi)
  let z : ℝ → ℝ := fun t => Real.cos ((m : ℝ) * Real.pi * t)
  have hODE : ∀ x ∈ Set.Icc (0 : ℝ) 1, y x = ∫ t in (0 : ℝ)..x, z t ∧ z x = 1 + ∫ t in (0 : ℝ)..x, f t * y t := by
    intro x _
    constructor
    · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := y) (f' := z) (a := 0) (b := x)
        (fun t _ => by
          have hd := ((hasDerivAt_id t).const_mul ((m : ℝ) * Real.pi)).sin.div_const ((m : ℝ) * Real.pi)
          have hval : Real.cos ((m : ℝ) * Real.pi * id t) * ((m : ℝ) * Real.pi * 1) / ((m : ℝ) * Real.pi) = z t := by
            dsimp [z]; field_simp [hmp_pos.ne']
          rwa [hval] at hd)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      simpa [y] using this.symm
    · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := z) (f' := fun t => f t * y t) (a := 0) (b := x)
        (fun t _ => by
          have hd := ((hasDerivAt_id t).const_mul ((m : ℝ) * Real.pi)).cos
          have hval : -Real.sin ((m : ℝ) * Real.pi * id t) * ((m : ℝ) * Real.pi * 1) = f t * y t := by
            dsimp [f, y]; field_simp [hmp_pos.ne']; ring
          rwa [hval] at hd)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have h0 : z 0 = 1 := by simp [z]
      linarith
  have ⟨hyeq, hzeq⟩ := linSol_eq_of_isSol hf (by fun_prop) (by fun_prop) hODE
  have ⟨hθ_ac, hθ_0, hrep_f, _⟩ := prufer_rep hf
  have hcos_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.cos (pruferTheta f x - (m : ℝ) * Real.pi * x) := fun x hx => by
    rw [Real.cos_sub]
    have ⟨hy1, hz1⟩ := hrep_f x hx
    have hr1 : 0 < pruferR f x := Real.sqrt_pos.mpr ((linSol_spec hf).2.2.2.1 x hx)
    have hye := (hyeq hx).symm
    have hze := (hzeq hx).symm
    have hs_eq : Real.sin ((m : ℝ) * Real.pi * x) = (m : ℝ) * Real.pi * linY f x := by
      rw [hye]; dsimp [y]; field_simp [hmp_pos.ne']
    have hc_eq : Real.cos ((m : ℝ) * Real.pi * x) = linZ f x := by rw [hze]
    have hdot : Real.cos (pruferTheta f x) * Real.cos ((m : ℝ) * Real.pi * x) +
        Real.sin (pruferTheta f x) * Real.sin ((m : ℝ) * Real.pi * x) =
        (linZ f x ^ 2 + (m : ℝ) * Real.pi * linY f x ^ 2) / pruferR f x := by
      field_simp [hr1.ne']
      have hs' : Real.sin ((m : ℝ) * Real.pi * x) = (m : ℝ) * Real.pi * linY f x := by rw [← hyeq hx]; dsimp [y]; field_simp [hmp_pos.ne']
      have hc' : Real.cos ((m : ℝ) * Real.pi * x) = linZ f x := (hzeq hx)
      rw [hs', hc', hy1, hz1]; ring
    rw [hdot]; refine div_pos ?_ hr1
    have h1 := (linSol_spec hf).2.2.2.1 x hx
    rcases (sq_nonneg (linY f x)).eq_or_lt with hy0 | hyp
    · rw [← hy0] at h1 ⊢; linarith
    · linarith [mul_pos hmp_pos hyp, sq_nonneg (linZ f x)]
  have hd_c : ContinuousOn (fun x => pruferTheta f x - (m : ℝ) * Real.pi * x) (Set.Icc (0 : ℝ) 1) := by
    have h1 := hθ_ac.continuousOn; rw [Set.uIcc_of_le (by norm_num)] at h1
    exact h1.sub (by fun_prop)
  have hdiff_lt : |pruferTheta f 1 - (m : ℝ) * Real.pi| < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hd0 : pruferTheta f 0 - (m : ℝ) * Real.pi * 0 = 0 := by simp [hθ_0]
    rcases le_or_gt 0 (pruferTheta f 1 - (m : ℝ) * Real.pi) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hge
      have hmem : Real.pi / 2 ∈ (fun x => pruferTheta f x - (m : ℝ) * Real.pi * x) '' Set.Icc (0 : ℝ) 1 :=
        intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hd_c ⟨by rw [hd0]; positivity, by simpa using hge⟩
      obtain ⟨t, ht, hte⟩ := hmem
      have hct := hcos_pos t ht; dsimp only at hte; rw [hte, Real.cos_pi_div_two] at hct; linarith
    · rw [abs_of_neg hneg] at hge
      have hmem : -(Real.pi / 2) ∈ (fun x => pruferTheta f x - (m : ℝ) * Real.pi * x) '' Set.Icc (0 : ℝ) 1 :=
        intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hd_c ⟨by linarith, by rw [hd0]; linarith [Real.pi_pos]⟩
      obtain ⟨t, ht, hte⟩ := hmem
      have hct := hcos_pos t ht; dsimp only at hte; rw [hte, Real.cos_neg, Real.cos_pi_div_two] at hct; linarith
  have hsin_f : Real.sin (pruferTheta f 1) = 0 := by
    have hy1 : linY f 1 = 0 := by rw [← hyeq ⟨by norm_num, le_rfl⟩]; simp [y]
    rw [(hrep_f 1 ⟨by norm_num, le_rfl⟩).1] at hy1
    exact (mul_eq_zero.mp hy1).resolve_left (Real.sqrt_pos.mpr ((linSol_spec hf).2.2.2.1 1 ⟨by norm_num, le_rfl⟩)).ne'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin_f
  rw [← hn] at hdiff_lt
  have hnm : |(n : ℝ) - (m : ℝ)| < 1 / 2 := by
    have h1 : |((n : ℝ) - (m : ℝ)) * Real.pi| < Real.pi / 2 := by simpa [sub_mul] using hdiff_lt
    rw [abs_mul, abs_of_pos Real.pi_pos] at h1; nlinarith [Real.pi_pos]
  have hnm_int : n = (m : ℤ) := by
    have := abs_lt.mp hnm
    have h1 : (m : ℤ) - 1 < n := by exact_mod_cast (show (m : ℝ) - 1 < n by linarith)
    have h2 : n < (m : ℤ) + 1 := by exact_mod_cast (show (n : ℝ) < (m : ℝ) + 1 by linarith)
    omega
  refine (isNthDirichletEigenvalue_iff_pruferTheta intervalIntegrable_const hm).mpr ?_
  rw [show (fun t => (fun _ => c) t - (c + (m : ℝ) ^ 2 * Real.pi ^ 2)) = f from rfl, ← hn, hnm_int]
  push_cast; rfl

-- Conjunct 1: Parent Theorem 2.1 verbatim!
private lemma part1_parent_thm21 :
    ∀ (p : ℝ≥0∞) (m : ℕ) (q₀ : ℝ → ℝ) (eigenvalue : ℝ),
      1 < p → 0 < m → MemLp q₀ p unitMeasure →
      ∃ q : ℝ → ℝ, MemLp q p unitMeasure ∧ IsNthDirichletEigenvalue q m eigenvalue ∧
        ∀ r : ℝ → ℝ, MemLp r p unitMeasure → IsNthDirichletEigenvalue r m eigenvalue →
          eLpNorm (q - q₀) p unitMeasure ≤ eLpNorm (r - q₀) p unitMeasure := by
  intro p m q₀ eigenvalue hp hm hq₀
  let S : Set ℝ≥0∞ := {d | ∃ r : ℝ → ℝ, MemLp r p unitMeasure ∧ IsNthDirichletEigenvalue r m eigenvalue ∧
    d = eLpNorm (r - q₀) p unitMeasure}
  have := unitMeasure_isFinite
  have hS_ne : S.Nonempty := by
    let c := eigenvalue - (m : ℝ) ^ 2 * Real.pi ^ 2
    refine ⟨eLpNorm ((fun _ => c) - q₀) p unitMeasure, fun _ => c, memLp_const c, ?_, rfl⟩
    simpa [c] using isNthDirichletEigenvalue_const (c := c) hm
  let d := sInf S
  have hd_lt_top : d < ⊤ := by
    obtain ⟨d0, r0, hr0, heig0, rfl⟩ := hS_ne
    exact lt_of_le_of_lt (sInf_le ⟨r0, hr0, heig0, rfl⟩) ((hr0.sub hq₀).eLpNorm_lt_top)
  have hseq : ∀ n : ℕ, ∃ r : ℝ → ℝ, MemLp r p unitMeasure ∧ IsNthDirichletEigenvalue r m eigenvalue ∧
      eLpNorm (r - q₀) p unitMeasure ≤ d + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hlt : d < d + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.lt_add_right hd_lt_top.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨y, ⟨r, hr, heig, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨r, hr, heig, hy.le⟩
  choose rs hrs_lp hrs_eig hrs_bd using hseq
  let B := d.toReal + 1
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hB_bd : ∀ n, eLpNorm (rs n - q₀) p unitMeasure ≤ ENNReal.ofReal B := fun n => by
    refine (hrs_bd n).trans ?_
    have hd_eq : d = ENNReal.ofReal d.toReal := (ENNReal.ofReal_toReal hd_lt_top.ne).symm
    rw [hd_eq, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp [B]; linarith
  obtain ⟨g_lim, φ, hφ_mono, hg_lp, hg_lsc, hR_unif⟩ :=
    weakStar_compact_Lp hp hB_nn (fun n => (hrs_lp n).sub hq₀) hB_bd
  let q := q₀ + g_lim
  have hq_lp : MemLp q p unitMeasure := hq₀.add hg_lp
  have hq_sub : q - q₀ = g_lim := by ext t; simp [q]
  have hq_eig : IsNthDirichletEigenvalue q m eigenvalue :=
    isNthDirichletEigenvalue_of_antideriv_tendsto hp hm hB_nn hq₀ hq_lp
      (fun k => hrs_lp (φ k)) (fun k => hB_bd (φ k)) (fun k => hrs_eig (φ k))
      (by simpa [show (fun t => q t - q₀ t) = g_lim by ext t; simp [q]] using hR_unif)
  have hg_le_d : eLpNorm g_lim p unitMeasure ≤ d := by
    have hall : ∀ k : ℕ, eLpNorm g_lim p unitMeasure ≤ ENNReal.ofReal (d.toReal + 1 / ((k : ℝ) + 1)) := by
      intro k
      refine hg_lsc _ (by positivity) ?_
      filter_upwards [eventually_ge_atTop k] with j hj
      have hge_k : k ≤ φ j := le_trans hj (hφ_mono.id_le j)
      refine (hrs_bd (φ j)).trans ?_
      rw [show d = ENNReal.ofReal d.toReal from (ENNReal.ofReal_toReal hd_lt_top.ne).symm,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 / ((φ j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hge_k])
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; exact add_le_add le_rfl h1
    by_contra hgt; push Not at hgt
    have hfin : eLpNorm g_lim p unitMeasure ≠ ⊤ := hg_lp.eLpNorm_lt_top.ne
    have hpos : 0 < (eLpNorm g_lim p unitMeasure).toReal - d.toReal := by
      have := ENNReal.toReal_strict_mono hfin hgt; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ((eLpNorm g_lim p unitMeasure).toReal - d.toReal))
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hall k)
    rw [ENNReal.toReal_ofReal (by positivity)] at hle
    have : 1 / ((k : ℝ) + 1) < (eLpNorm g_lim p unitMeasure).toReal - d.toReal := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hpos).mp hk; nlinarith
    linarith
  refine ⟨q, hq_lp, hq_eig, fun r hr heig => ?_⟩
  rw [hq_sub]
  exact hg_le_d.trans (sInf_le ⟨r, hr, heig, rfl⟩)


-- ============================================================
-- Part D: Master phase-portrait construction & Conjunct 4
-- ============================================================

private lemma two_conjExp_mul_p {p : ℝ} (hp : 1 < p) :
    p * (2 * conjExp p - 2) = 2 * conjExp p := by
  unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith]; ring

set_option maxHeartbeats 600000 in
private lemma phase_portrait_sol {p : ℝ} {m : ℕ} {eps x a : ℝ}
    (hp : 1 < p) (hm : 0 < m) (ha_pos : 0 < a)
    (heps_abs : |eps| = 1)
    (hG_pos : ∀ u ∈ Set.Ico (0 : ℝ) a,
      0 < (x * a ^ 2 - eps / conjExp p * a ^ (2 * conjExp p)) - x * u ^ 2 +
          eps / conjExp p * u ^ (2 * conjExp p))
    (hG_lb : ∃ c > 0, ∀ u ∈ Set.Icc (0 : ℝ) a,
      c * (a - u) ≤ (x * a ^ 2 - eps / conjExp p * a ^ (2 * conjExp p)) - x * u ^ 2 +
          eps / conjExp p * u ^ (2 * conjExp p))
    (hperiod : ∫ u in (0 : ℝ)..a,
      (Real.sqrt ((x * a ^ 2 - eps / conjExp p * a ^ (2 * conjExp p)) - x * u ^ 2 +
        eps / conjExp p * u ^ (2 * conjExp p)))⁻¹ = 1 / (2 * (m : ℝ))) :
    let q := conjExp p
    let G : ℝ → ℝ := fun u => (x * a ^ 2 - eps / q * a ^ (2 * q)) - x * u ^ 2 + eps / q * u ^ (2 * q)
    ∃ y z : ℝ → ℝ,
      let qhat : ℝ → ℝ := fun t => eps * |y t| ^ (2 * q - 2)
      Continuous y ∧ Continuous z ∧ y 0 = 0 ∧ z 0 ≠ 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / (m : ℝ)), 0 < y t) ∧
      (∀ t : ℝ, y (t + 1 / (m : ℝ)) = -y t ∧ z (t + 1 / (m : ℝ)) = -z t) ∧
      (∀ t : ℝ, y t = ∫ s in (0 : ℝ)..t, z s ∧ z t = z 0 + ∫ s in (0 : ℝ)..t, (qhat s - x) * y s) ∧
      (∀ t : ℝ, |y t| ≤ a) ∧
      y (1 / (2 * (m : ℝ))) = a ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / (2 * (m : ℝ))),
        z t = Real.sqrt (G (y t)) ∧
        z t ^ 2 + x * y t ^ 2 - eps / q * |y t| ^ (2 * q) = z 0 ^ 2) ∧
      IntervalIntegrable qhat volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, |qhat t| ^ p = 2 * (m : ℝ) * ∫ u in (0 : ℝ)..a, u ^ (2 * q) / Real.sqrt (G u)) := by
  intro q G
  have hq : 1 < q := conjExp_gt_one hp
  have hq_pos : 0 < q := conjExp_pos hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let H : ℝ := 1 / (2 * (m : ℝ))
  let T : ℝ := 1 / (m : ℝ)
  have hH_pos : 0 < H := by dsimp [H]; positivity
  have hT_eq : T = 2 * H := by dsimp [T, H]; field_simp [hm_pos.ne']
  have hT_pos : 0 < T := by linarith
  obtain ⟨c, hc_pos, hG_c⟩ := hG_lb
  have hG_cont : ContinuousOn G (Set.Icc 0 a) :=
    ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).add
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))))
  have hG_a : G a = 0 := by dsimp [G]; ring
  have hG_nn : ∀ u ∈ Set.Icc (0 : ℝ) a, 0 ≤ G u := fun u hu => by
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · rw [hG_a]
    · exact (hG_pos u ⟨hu.1, hlt⟩).le
  have hinv_int : IntervalIntegrable (fun u => (Real.sqrt (G u))⁻¹) volume 0 a := by
    have hdom : IntervalIntegrable (fun u => (Real.sqrt c)⁻¹ * (Real.sqrt (a - u))⁻¹) volume 0 a := by
      have h1 : IntervalIntegrable (fun t : ℝ => (Real.sqrt (1 - t))⁻¹) volume 0 1 := intervalIntegrable_inv_sqrt_one_sub
      have h2 := h1.comp_mul_left (c := a⁻¹)
      have hscale : (fun u => (Real.sqrt (a - u))⁻¹) = fun u => (Real.sqrt a)⁻¹ * (Real.sqrt (1 - a⁻¹ * u))⁻¹ := by
        ext u
        by_cases hu : u ≤ a
        · rw [← mul_inv, ← Real.sqrt_mul ha_pos.le]; congr 2; field_simp [ha_pos.ne']
        · have hlt1 : a - u < 0 := by linarith
          have hlt2 : 1 - a⁻¹ * u < 0 := by
            have := mul_lt_mul_of_pos_left (lt_of_not_ge hu) (inv_pos.mpr ha_pos)
            rw [inv_mul_cancel₀ ha_pos.ne'] at this; linarith
          simp [Real.sqrt_eq_zero_of_nonpos hlt1.le, Real.sqrt_eq_zero_of_nonpos hlt2.le]
      have hsub := h2.const_mul ((Real.sqrt c)⁻¹ * (Real.sqrt a)⁻¹)
      have ha0 : (0 : ℝ) / a⁻¹ = 0 := by simp
      have haa : (1 : ℝ) / a⁻¹ = a := by simp
      rw [ha0, haa] at hsub
      exact hsub.congr fun u _ => by rw [show (Real.sqrt (a - u))⁻¹ = (Real.sqrt a)⁻¹ * (Real.sqrt (1 - a⁻¹ * u))⁻¹ from congrFun hscale u]; ring
    refine hdom.mono_fun' ?_ ?_
    · have hGm : AEMeasurable G (volume.restrict (Set.uIoc 0 a)) :=
        (hG_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable.mono_set
          (by rw [Set.uIoc_of_le ha_pos.le]; exact Set.Ioc_subset_Icc_self)
      exact (hGm.sqrt.inv).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc,
        ae_restrict_of_ae (show ∀ᵐ u : ℝ, u ≠ a by rw [ae_iff]; simp)] with u hu hne
      rw [Set.uIoc_of_le ha_pos.le] at hu
      have hlt : u < a := lt_of_le_of_ne hu.2 hne
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_inv, ← Real.sqrt_mul hc_pos.le]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc_pos (by linarith)))
        (Real.sqrt_le_sqrt (hG_c u ⟨hu.1.le, hu.2⟩))
  let Φ : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, (Real.sqrt (G v))⁻¹
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 a :=
    hinv_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 a) := by
    have := hΦ_ac.continuousOn; rwa [Set.uIcc_of_le ha_pos.le] at this
  have hΦ_0 : Φ 0 = 0 := intervalIntegral.integral_same
  have hΦ_a : Φ a = H := hperiod
  have hΦ_strict : StrictMonoOn Φ (Set.Icc 0 a) := by
    intro u1 hu1 u2 hu2 hlt
    have hsub1 : Set.uIcc 0 u1 ⊆ Set.uIcc 0 a := by rw [Set.uIcc_of_le hu1.1, Set.uIcc_of_le ha_pos.le]; exact Set.Icc_subset_Icc le_rfl hu1.2
    have hsub2 : Set.uIcc u1 u2 ⊆ Set.uIcc 0 a := by rw [Set.uIcc_of_le hlt.le, Set.uIcc_of_le ha_pos.le]; exact Set.Icc_subset_Icc hu1.1 hu2.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hinv_int.mono_set hsub1) (hinv_int.mono_set hsub2)
    have hpos_mid : 0 < ∫ v in u1..u2, (Real.sqrt (G v))⁻¹ := by
      let mid := (u1 + u2) / 2
      have hmid1 : u1 < mid := by dsimp [mid]; linarith
      have hmid2 : mid < u2 := by dsimp [mid]; linarith
      have hsub_l : Set.uIcc u1 mid ⊆ Set.uIcc 0 a := by
        rw [Set.uIcc_of_le hmid1.le, Set.uIcc_of_le ha_pos.le]; exact Set.Icc_subset_Icc hu1.1 (by linarith [hu2.2])
      have hsub_r : Set.uIcc mid u2 ⊆ Set.uIcc 0 a := by
        rw [Set.uIcc_of_le hmid2.le, Set.uIcc_of_le ha_pos.le]; exact Set.Icc_subset_Icc (by linarith [hu1.1]) hu2.2
      rw [← intervalIntegral.integral_add_adjacent_intervals (hinv_int.mono_set hsub_l) (hinv_int.mono_set hsub_r)]
      have hl_pos : 0 < ∫ v in u1..mid, (Real.sqrt (G v))⁻¹ :=
        intervalIntegral.integral_pos hmid1
          (((hG_cont.mono (Set.Icc_subset_Icc hu1.1 (by linarith [hu2.2]))).sqrt).inv₀ fun v hv =>
            (Real.sqrt_pos.mpr (hG_pos v ⟨le_trans hu1.1 hv.1, by linarith [hv.2, hu2.2]⟩)).ne')
          (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
          ⟨u1, ⟨le_rfl, hmid1.le⟩, inv_pos.mpr (Real.sqrt_pos.mpr (hG_pos u1 ⟨hu1.1, lt_of_lt_of_le hlt hu2.2⟩))⟩
      have hr_nn : 0 ≤ ∫ v in mid..u2, (Real.sqrt (G v))⁻¹ :=
        intervalIntegral.integral_nonneg hmid2.le fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
      linarith
    dsimp [Φ]; linarith
  -- Construct inverse y0 : [0, H] → [0, a] using OrderIso / Intermediate Value Theorem!
  have hΦ_surj : ∀ t ∈ Set.Icc (0 : ℝ) H, ∃ u ∈ Set.Icc (0 : ℝ) a, Φ u = t := fun t ht =>
    intermediate_value_Icc ha_pos.le hΦ_cont ⟨by rw [hΦ_0]; exact ht.1, by rw [hΦ_a]; exact ht.2⟩
  let y0 : ℝ → ℝ := fun t => if h : ∃ u ∈ Set.Icc (0 : ℝ) a, Φ u = t then Classical.choose h else 0
  have hy0_spec : ∀ t ∈ Set.Icc (0 : ℝ) H, y0 t ∈ Set.Icc (0 : ℝ) a ∧ Φ (y0 t) = t := fun t ht => by
    have h := hΦ_surj t ht
    dsimp only [y0]; rw [dif_pos h]; exact Classical.choose_spec h
  have hy0_inv : ∀ u ∈ Set.Icc (0 : ℝ) a, y0 (Φ u) = u := fun u hu => by
    have hmem : Φ u ∈ Set.Icc (0 : ℝ) H :=
      ⟨by rw [← hΦ_0]; exact hΦ_strict.monotoneOn ⟨le_rfl, ha_pos.le⟩ hu hu.1,
       by rw [← hΦ_a]; exact hΦ_strict.monotoneOn hu ⟨ha_pos.le, le_rfl⟩ hu.2⟩
    exact hΦ_strict.injOn (hy0_spec (Φ u) hmem).1 hu (hy0_spec (Φ u) hmem).2
  have hy0_0 : y0 0 = 0 := by conv_lhs => rw [← hΦ_0]; exact hy0_inv 0 ⟨le_rfl, ha_pos.le⟩
  have hy0_H : y0 H = a := by conv_lhs => rw [← hΦ_a]; exact hy0_inv a ⟨ha_pos.le, le_rfl⟩
  have hy0_strict : StrictMonoOn y0 (Set.Icc 0 H) := fun t1 ht1 t2 ht2 hlt => by
    by_contra hge; push Not at hge
    have := hΦ_strict.monotoneOn (hy0_spec t2 ht2).1 (hy0_spec t1 ht1).1 hge
    rw [(hy0_spec t1 ht1).2, (hy0_spec t2 ht2).2] at this; linarith
  have hy0_cont : ContinuousOn y0 (Set.Icc 0 H) := by
    have : CompactSpace (Set.Icc (0 : ℝ) a) := isCompact_iff_compactSpace.mp isCompact_Icc
    let e : Set.Icc (0 : ℝ) a ≃ₜ Set.Icc (0 : ℝ) H :=
      (Continuous.homeoOfEquivCompactToT2 (f := {
        toFun := fun u => ⟨Φ u.1, ⟨by have h := hΦ_strict.monotoneOn ⟨le_rfl, ha_pos.le⟩ u.2 u.2.1; rwa [hΦ_0] at h,
                                   by have h := hΦ_strict.monotoneOn u.2 ⟨ha_pos.le, le_rfl⟩ u.2.2; rwa [hΦ_a] at h⟩⟩
        invFun := fun t => ⟨y0 t.1, (hy0_spec t.1 t.2).1⟩
        left_inv := fun u => Subtype.ext (hy0_inv u.1 u.2)
        right_inv := fun t => Subtype.ext (hy0_spec t.1 t.2).2
      }) (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hΦ_cont) _))
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.symm.continuous using 1
    ext ⟨t, ht⟩; rfl
  let z0 : ℝ → ℝ := fun t => Real.sqrt (G (y0 t))
  have hz0_cont : ContinuousOn z0 (Set.Icc 0 H) :=
    (hG_cont.comp hy0_cont fun t ht => (hy0_spec t ht).1).sqrt
  have hz0_0 : z0 0 = Real.sqrt (G 0) := by simp [z0, hy0_0]
  have hz0_0_pos : 0 < z0 0 := by rw [hz0_0]; exact Real.sqrt_pos.mpr (hG_pos 0 ⟨le_rfl, ha_pos⟩)
  have hz0_H : z0 H = 0 := by simp [z0, hy0_H, hG_a]
  -- Derivatives on Ioo 0 H (only interior HasDerivAt needed!)
  have hΦ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) a, HasDerivAt Φ ((Real.sqrt (G u))⁻¹) u := fun u hu => by
    have hcont_I : ContinuousOn (fun v => (Real.sqrt (G v))⁻¹) (Set.Ioo 0 a) :=
      (hG_cont.mono Set.Ioo_subset_Icc_self).sqrt.inv₀ fun v hv => (Real.sqrt_pos.mpr (hG_pos v ⟨hv.1.le, hv.2⟩)).ne'
    have hca : ContinuousAt (fun v => (Real.sqrt (G v))⁻¹) u := hcont_I.continuousAt (Ioo_mem_nhds hu.1 hu.2)
    have hsm : StronglyMeasurableAtFilter (fun v => (Real.sqrt (G v))⁻¹) (𝓝 u) volume :=
      ⟨Set.Ioo 0 a, Ioo_mem_nhds hu.1 hu.2, hcont_I.aestronglyMeasurable measurableSet_Ioo⟩
    exact intervalIntegral.integral_hasDerivAt_right
      (hinv_int.mono_set (by rw [Set.uIcc_of_le hu.1.le, Set.uIcc_of_le ha_pos.le]; exact Set.Icc_subset_Icc le_rfl hu.2.le))
      hsm hca
  have hy0_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) H, HasDerivAt y0 (z0 t) t := by
    intro t ht
    have hu_lt : y0 t < a := by rw [← hy0_H]; exact hy0_strict ⟨ht.1.le, ht.2.le⟩ ⟨hH_pos.le, le_rfl⟩ ht.2
    have hu_gt : 0 < y0 t := by rw [← hy0_0]; exact hy0_strict ⟨le_rfl, hH_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    have hΦd : HasDerivAt Φ ((Real.sqrt (G (y0 t)))⁻¹) (y0 t) := hΦ_deriv (y0 t) ⟨hu_gt, hu_lt⟩
    have hne : (Real.sqrt (G (y0 t)))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hG_pos (y0 t) ⟨hu_gt.le, hu_lt⟩)).ne'
    have hinv := HasDerivAt.of_local_left_inverse (hy0_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)) hΦd hne
      (by filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs; exact (hy0_spec s hs).2)
    simpa [z0, inv_inv] using hinv
  have hz0_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) H,
      HasDerivAt z0 ((eps * y0 t ^ (2 * q - 2) - x) * y0 t) t := by
    intro t ht
    have hu_lt : y0 t < a := by rw [← hy0_H]; exact hy0_strict ⟨ht.1.le, ht.2.le⟩ ⟨hH_pos.le, le_rfl⟩ ht.2
    have hu_gt : 0 < y0 t := by rw [← hy0_0]; exact hy0_strict ⟨le_rfl, hH_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    have hG_d : HasDerivAt G (2 * (eps * y0 t ^ (2 * q - 2) - x) * y0 t) (y0 t) := by
      have h1 : HasDerivAt (fun u : ℝ => x * a ^ 2 - eps / q * a ^ (2 * q)) 0 (y0 t) := hasDerivAt_const _ _
      have h2 : HasDerivAt (fun u : ℝ => x * u ^ 2) (2 * x * y0 t) (y0 t) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 (y0 t)).const_mul x)
      have h3 : HasDerivAt (fun u : ℝ => eps / q * u ^ (2 * q)) (2 * eps * y0 t ^ (2 * q - 1)) (y0 t) := by
        have := (Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl hu_gt.ne')).const_mul (eps / q)
        have hv : eps / q * (2 * q * y0 t ^ (2 * q - 1)) = 2 * eps * y0 t ^ (2 * q - 1) := by field_simp [hq_pos.ne']
        rwa [hv] at this
      have htot := (h1.sub h2).add h3
      have hpow : y0 t ^ (2 * q - 1) = y0 t ^ (2 * q - 2) * y0 t := by
        rw [show 2 * q - 1 = (2 * q - 2) + 1 by ring, Real.rpow_add hu_gt, Real.rpow_one]
      have hv : (0 - 2 * x * y0 t) + 2 * eps * y0 t ^ (2 * q - 1) =
          2 * (eps * y0 t ^ (2 * q - 2) - x) * y0 t := by rw [hpow]; ring
      rwa [hv] at htot
    have hcomp := (hG_d.comp t (hy0_deriv t ht)).sqrt (hG_pos (y0 t) ⟨hu_gt.le, hu_lt⟩).ne'
    have hzne : z0 t ≠ 0 := (Real.sqrt_pos.mpr (hG_pos (y0 t) ⟨hu_gt.le, hu_lt⟩)).ne'
    have hv : (2 * (eps * y0 t ^ (2 * q - 2) - x) * y0 t * z0 t) / (2 * Real.sqrt ((G ∘ y0) t)) =
        (eps * y0 t ^ (2 * q - 2) - x) * y0 t := by
      change (2 * (eps * y0 t ^ (2 * q - 2) - x) * y0 t * z0 t) / (2 * z0 t) = _
      field_simp [hzne]
    exact hcomp.congr_deriv hv
  have hq0_cont : ContinuousOn (fun t => (eps * y0 t ^ (2 * q - 2) - x) * y0 t) (Set.Icc 0 H) :=
    ((continuousOn_const.mul (hy0_cont.rpow_const fun _ _ => Or.inr (by linarith))).sub continuousOn_const).mul hy0_cont
  have hy0_int : ∀ t ∈ Set.Icc (0 : ℝ) H, y0 t = ∫ s in (0 : ℝ)..t, z0 s := fun t ht => by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hy0_cont.mono (Set.Icc_subset_Icc le_rfl ht.2))
      (fun s hs => hy0_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      ((hz0_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    rw [hy0_0, sub_zero] at this; exact this.symm
  have hz0_int : ∀ t ∈ Set.Icc (0 : ℝ) H, z0 t = z0 0 + ∫ s in (0 : ℝ)..t, (eps * y0 s ^ (2 * q - 2) - x) * y0 s := fun t ht => by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hz0_cont.mono (Set.Icc_subset_Icc le_rfl ht.2))
      (fun s hs => hz0_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      ((hq0_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    linarith
  -- Extend (y0, z0) by even reflection to [0, T] and anti-periodically to ℝ!
  let y1 : ℝ → ℝ := fun r => if r ≤ H then y0 r else y0 (T - r)
  let z1 : ℝ → ℝ := fun r => if r ≤ H then z0 r else -z0 (T - r)
  have hy1_cont : ContinuousOn y1 (Set.Icc 0 T) := by
    have hsplit : Set.Icc (0 : ℝ) T = Set.Icc 0 H ∪ Set.Icc H T := by
      ext r; simp only [Set.mem_Icc, Set.mem_union]; constructor
      · intro ⟨h0, hT⟩; rcases le_or_gt r H with h | h <;> [exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨h.le, hT⟩]
      · rintro (⟨h0, hH⟩ | ⟨hH, hT⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hsplit]
    exact ContinuousOn.union_of_isClosed
      (hy0_cont.congr fun r hr => by simp [y1, hr.2])
      ((hy0_cont.comp ((continuousOn_const (c := T)).sub continuousOn_id) (s := Set.Icc H T) fun r hr => ⟨by dsimp only [Pi.sub_apply, id_eq]; linarith [hr.2], by dsimp only [Pi.sub_apply, id_eq]; linarith [hr.1]⟩).congr fun r hr => by
        dsimp only [y1, Function.comp_apply, Pi.sub_apply, id_eq]; split_ifs with h
        · have heq : r = H := le_antisymm h hr.1; subst heq; congr 1; linarith
        · rfl)
      isClosed_Icc isClosed_Icc
  have hz1_cont : ContinuousOn z1 (Set.Icc 0 T) := by
    have hsplit : Set.Icc (0 : ℝ) T = Set.Icc 0 H ∪ Set.Icc H T := by
      ext r; simp only [Set.mem_Icc, Set.mem_union]; constructor
      · intro ⟨h0, hT⟩; rcases le_or_gt r H with h | h <;> [exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨h.le, hT⟩]
      · rintro (⟨h0, hH⟩ | ⟨hH, hT⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hsplit]
    exact ContinuousOn.union_of_isClosed
      (hz0_cont.congr fun r hr => by simp [z1, hr.2])
      (((hz0_cont.comp ((continuousOn_const (c := T)).sub continuousOn_id) (s := Set.Icc H T) fun r hr => ⟨by dsimp only [Pi.sub_apply, id_eq]; linarith [hr.2], by dsimp only [Pi.sub_apply, id_eq]; linarith [hr.1]⟩).neg).congr fun r hr => by
        dsimp only [z1, Pi.neg_apply, Function.comp_apply, Pi.sub_apply, id_eq]; split_ifs with h
        · have heq : r = H := le_antisymm h hr.1; subst heq
          have : T - H = H := by linarith
          change z0 H = -z0 (T - H)
          rw [this, hz0_H, neg_zero]
        · rfl)
      isClosed_Icc isClosed_Icc
  let y : ℝ → ℝ := fun t => (-1 : ℝ) ^ ⌊t / T⌋ * y1 (t - (⌊t / T⌋ : ℝ) * T)
  let z : ℝ → ℝ := fun t => (-1 : ℝ) ^ ⌊t / T⌋ * z1 (t - (⌊t / T⌋ : ℝ) * T)
  have hrem : ∀ t : ℝ, t - (⌊t / T⌋ : ℝ) * T ∈ Set.Ico (0 : ℝ) T := fun t => by
    have h1 := Int.floor_le (t / T)
    have h2 := Int.lt_floor_add_one (t / T)
    have := (le_div_iff₀ hT_pos).mp h1
    have := (div_lt_iff₀ hT_pos).mp h2
    exact ⟨by linarith, by linarith⟩
  have hanti : ∀ t : ℝ, y (t + T) = -y t ∧ z (t + T) = -z t := fun t => by
    have hfl : ⌊(t + T) / T⌋ = ⌊t / T⌋ + 1 := by
      rw [add_div, div_self hT_pos.ne', Int.floor_add_one]
    have hrm : (t + T) - (⌊(t + T) / T⌋ : ℝ) * T = t - (⌊t / T⌋ : ℝ) * T := by
      rw [hfl]; push_cast; ring
    have hsign : (-1 : ℝ) ^ (⌊t / T⌋ + 1) = -((-1 : ℝ) ^ ⌊t / T⌋) := by
      rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
    constructor <;> (dsimp only [y, z]; rw [hrm, hfl, hsign]; ring)
  have hperiod_eq : ∀ t : ℝ, ∀ k : ℤ,
      y (t + (k : ℝ) * T) = (-1 : ℝ) ^ k * y t ∧ z (t + (k : ℝ) * T) = (-1 : ℝ) ^ k * z t := fun t k => by
    have hfl : ⌊(t + (k : ℝ) * T) / T⌋ = ⌊t / T⌋ + k := by
      rw [add_div, mul_div_cancel_right₀ _ hT_pos.ne', Int.floor_add_intCast]
    have hrm : (t + (k : ℝ) * T) - (⌊(t + (k : ℝ) * T) / T⌋ : ℝ) * T = t - (⌊t / T⌋ : ℝ) * T := by
      rw [hfl]; push_cast; ring
    have hsign : (-1 : ℝ) ^ (⌊t / T⌋ + k) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ ⌊t / T⌋ := by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_comm]
    constructor <;> (dsimp only [y, z]; rw [hrm, hfl, hsign]; ring)
  have hy_on_T : ∀ t ∈ Set.Icc (0 : ℝ) T, y t = y1 t ∧ z t = z1 t := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have h1 := hanti 0; rw [zero_add] at h1
      have h0 : ⌊(0 : ℝ) / T⌋ = 0 := by simp
      have hT1 : ⌊T / T⌋ = 1 := by rw [div_self hT_pos.ne']; norm_num
      simp only [y, z, h0, hT1, zero_div, zpow_zero, zpow_one, Int.cast_zero, Int.cast_one, zero_mul, one_mul, sub_zero, sub_self, neg_one_mul,
        y1, z1, if_pos hH_pos.le, if_neg (by linarith : ¬ T ≤ H), hy0_0, hz0_0] at h1 ⊢
      exact ⟨by simp, by simp⟩
    · have hfl : ⌊t / T⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hT_pos.le, (div_lt_one hT_pos).mpr hlt⟩
      simp [y, z, hfl]
  have hy_on_HT : ContinuousOn y (Set.Icc (-H) T) ∧ ContinuousOn z (Set.Icc (-H) T) := by
    have hsplit : Set.Icc (-H) T = Set.Icc (-H) 0 ∪ Set.Icc 0 T := by
      ext r; simp only [Set.mem_Icc, Set.mem_union]; constructor
      · intro ⟨h1, h2⟩; rcases le_or_gt r 0 with h | h <;> [exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h.le, h2⟩]
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    constructor
    · rw [hsplit]
      refine ContinuousOn.union_of_isClosed ?_ (hy1_cont.congr fun r hr => (hy_on_T r hr).1) isClosed_Icc isClosed_Icc
      refine (hy1_cont.comp (continuousOn_id.add (continuousOn_const (c := T))) (s := Set.Icc (-H) 0) fun r hr => ⟨by dsimp only [Pi.add_apply, id_eq]; linarith [hr.1], by dsimp only [Pi.add_apply, id_eq]; linarith [hr.2]⟩).neg.congr fun r hr => ?_
      have h1 := (hanti r).1
      have h2 := (hy_on_T (r + T) ⟨by linarith [hr.1], by linarith [hr.2]⟩).1
      dsimp only [Pi.neg_apply, Function.comp_apply, Pi.add_apply, id_eq]; linarith
    · rw [hsplit]
      refine ContinuousOn.union_of_isClosed ?_ (hz1_cont.congr fun r hr => (hy_on_T r hr).2) isClosed_Icc isClosed_Icc
      refine (hz1_cont.comp (continuousOn_id.add (continuousOn_const (c := T))) (s := Set.Icc (-H) 0) fun r hr => ⟨by dsimp only [Pi.add_apply, id_eq]; linarith [hr.1], by dsimp only [Pi.add_apply, id_eq]; linarith [hr.2]⟩).neg.congr fun r hr => ?_
      have h1 := (hanti r).2
      have h2 := (hy_on_T (r + T) ⟨by linarith [hr.1], by linarith [hr.2]⟩).2
      dsimp only [Pi.neg_apply, Function.comp_apply, Pi.add_apply, id_eq]; linarith
  have hy_cont : Continuous y := by
    rw [continuous_iff_continuousAt]; intro t
    let k := ⌊t / T⌋
    have hr := hrem t
    have hmem : t ∈ Set.Ioo ((k : ℝ) * T - H) ((k : ℝ) * T + T) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hc : ContinuousAt (fun s => (-1 : ℝ) ^ k * y (s - (k : ℝ) * T)) t :=
      continuousAt_const.mul ((hy_on_HT.1.continuousAt (Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2]))).comp
        (continuousAt_id.sub continuousAt_const))
    refine hc.congr (Filter.Eventually.of_forall fun s => ?_)
    have h := (hperiod_eq (s - (k : ℝ) * T) k).1
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
    rw [sub_add_cancel] at h
    exact h.symm
  have hz_cont : Continuous z := by
    rw [continuous_iff_continuousAt]; intro t
    let k := ⌊t / T⌋
    have hr := hrem t
    have hc : ContinuousAt (fun s => (-1 : ℝ) ^ k * z (s - (k : ℝ) * T)) t :=
      continuousAt_const.mul ((hy_on_HT.2.continuousAt (Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2]))).comp
        (continuousAt_id.sub continuousAt_const))
    refine hc.congr (Filter.Eventually.of_forall fun s => ?_)
    have h := (hperiod_eq (s - (k : ℝ) * T) k).2
    rw [sub_add_cancel] at h
    exact h.symm
  -- Check ODE on [0, T], then all ℝ!
  have hODE_T : ∀ t ∈ Set.Icc (0 : ℝ) T,
      y t = ∫ s in (0 : ℝ)..t, z s ∧ z t = z 0 + ∫ s in (0 : ℝ)..t, (eps * |y s| ^ (2 * q - 2) - x) * y s := by
    intro t ht
    have hq1_c : ContinuousOn (fun s => (eps * |y1 s| ^ (2 * q - 2) - x) * y1 s) (Set.Icc 0 T) :=
      ((continuousOn_const.mul (hy1_cont.abs.rpow_const fun _ _ => Or.inr (by linarith))).sub continuousOn_const).mul hy1_cont
    have hy1_int_T : ∀ u ∈ Set.Icc (0 : ℝ) T, y1 u = ∫ s in (0 : ℝ)..u, z1 s := fun u hu => by
      by_cases hle : u ≤ H
      · rw [show y1 u = y0 u by simp [y1, hle], hy0_int u ⟨hu.1, hle⟩]
        exact intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le hu.1] at hs; simp [z1, le_trans hs.2 hle]
      · push Not at hle
        have h1 : ∫ s in (0 : ℝ)..H, z1 s = a := by
          rw [← hy0_H, hy0_int H ⟨hH_pos.le, le_rfl⟩]
          exact intervalIntegral.integral_congr fun s hs => by rw [Set.uIcc_of_le hH_pos.le] at hs; simp [z1, hs.2]
        have h2 : ∫ s in H..u, z1 s = y0 (T - u) - a := by
          have hc : ∫ s in H..u, z1 s = ∫ s in H..u, -z0 (T - s) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [show ∀ᵐ s : ℝ, s ≠ H by rw [ae_iff]; simp] with s hne hs
            rw [Set.uIoc_of_le hle.le] at hs
            have : ¬ s ≤ H := not_le.mpr hs.1
            simp [z1, this]
          rw [hc, intervalIntegral.integral_neg,
              intervalIntegral.integral_comp_sub_left z0 T (a := H) (b := u)]
          rw [show T - H = H by linarith]
          have hsub : ∫ s in (0 : ℝ)..H, z0 s = (∫ s in (0 : ℝ)..(T - u), z0 s) + ∫ s in (T - u)..H, z0 s :=
            (intervalIntegral.integral_add_adjacent_intervals
              ((hz0_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith [hu.2]))
              ((hz0_cont.mono (Set.Icc_subset_Icc (by linarith [hu.2]) le_rfl)).intervalIntegrable_of_Icc (by linarith))).symm
          linarith [hy0_H, hy0_int H ⟨hH_pos.le, le_rfl⟩, hy0_int (T - u) ⟨by linarith [hu.2], by linarith⟩]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((hz1_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith : H ≤ T))).intervalIntegrable_of_Icc (μ := volume) hH_pos.le)
          ((hz1_cont.mono (Set.Icc_subset_Icc hH_pos.le hu.2)).intervalIntegrable_of_Icc (μ := volume) hle.le)
        rw [← hadj, h1, h2]; simp [y1, not_le.mpr hle]
    have hz1_int_T : ∀ u ∈ Set.Icc (0 : ℝ) T, z1 u = z0 0 + ∫ s in (0 : ℝ)..u, (eps * |y1 s| ^ (2 * q - 2) - x) * y1 s := fun u hu => by
      by_cases hle : u ≤ H
      · rw [show z1 u = z0 u by simp [z1, hle], hz0_int u ⟨hu.1, hle⟩]; congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hu.1] at hs
        have hsy : y1 s = y0 s := by simp [y1, le_trans hs.2 hle]
        rw [hsy, abs_of_nonneg (hy0_spec s ⟨hs.1, le_trans hs.2 hle⟩).1.1]
      · push Not at hle
        have h1 : z0 0 + ∫ s in (0 : ℝ)..H, (eps * |y1 s| ^ (2 * q - 2) - x) * y1 s = 0 := by
          have hc' : ∫ s in (0 : ℝ)..H, (eps * |y1 s| ^ (2 * q - 2) - x) * y1 s =
              ∫ s in (0 : ℝ)..H, (eps * y0 s ^ (2 * q - 2) - x) * y0 s :=
            intervalIntegral.integral_congr fun s hs => by
              rw [Set.uIcc_of_le hH_pos.le] at hs
              rw [show y1 s = y0 s by simp [y1, hs.2], abs_of_nonneg (hy0_spec s hs).1.1]
          rw [hc', ← hz0_int H ⟨hH_pos.le, le_rfl⟩, hz0_H]
        have h2 : ∫ s in H..u, (eps * |y1 s| ^ (2 * q - 2) - x) * y1 s = -z0 (T - u) := by
          have hc : ∫ s in H..u, (eps * |y1 s| ^ (2 * q - 2) - x) * y1 s =
              ∫ s in H..u, (eps * y0 (T - s) ^ (2 * q - 2) - x) * y0 (T - s) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [show ∀ᵐ s : ℝ, s ≠ H by rw [ae_iff]; simp] with s _ hs
            rw [Set.uIoc_of_le hle.le] at hs
            have : ¬ s ≤ H := not_le.mpr hs.1
            rw [show y1 s = y0 (T - s) by simp [y1, this],
                abs_of_nonneg (hy0_spec (T - s) ⟨by linarith [hs.2, hu.2], by linarith [hs.1]⟩).1.1]
          rw [hc, intervalIntegral.integral_comp_sub_left (fun r => (eps * y0 r ^ (2 * q - 2) - x) * y0 r) T (a := H) (b := u),
              show T - H = H by linarith]
          have hH_eq := hz0_int H ⟨hH_pos.le, le_rfl⟩
          have hu_eq := hz0_int (T - u) ⟨by linarith [hu.2], by linarith⟩
          have hsub := intervalIntegral.integral_add_adjacent_intervals
            ((hq0_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith [hu.2] : T - u ≤ H))).intervalIntegrable_of_Icc (μ := volume) (by linarith [hu.2]))
            ((hq0_cont.mono (Set.Icc_subset_Icc (by linarith [hu.2] : 0 ≤ T - u) le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by linarith))
          linarith [hz0_H]
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((hq1_c.mono (Set.Icc_subset_Icc le_rfl (by linarith : H ≤ T))).intervalIntegrable_of_Icc (μ := volume) hH_pos.le)
          ((hq1_c.mono (Set.Icc_subset_Icc hH_pos.le hu.2)).intervalIntegrable_of_Icc (μ := volume) hle.le)
        rw [show z1 u = -z0 (T - u) by simp [z1, not_le.mpr hle]]; linarith
    constructor
    · rw [(hy_on_T t ht).1, hy1_int_T t ht]
      exact intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le ht.1] at hs; exact ((hy_on_T s ⟨hs.1, le_trans hs.2 ht.2⟩).2).symm
    · have hz0_eq : z 0 = z0 0 := (hy_on_T 0 ⟨le_rfl, hT_pos.le⟩).2.trans (by simp [z1, hH_pos.le])
      rw [(hy_on_T t ht).2, hz0_eq, hz1_int_T t ht]; congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs; rw [((hy_on_T s ⟨hs.1, le_trans hs.2 ht.2⟩).1)]
  -- Extend ODE to all ℝ using (hperiod_eq)!
  let qf : ℝ → ℝ := fun s => (eps * |y s| ^ (2 * q - 2) - x) * y s
  have hqf_cont : Continuous qf :=
    ((continuous_const.mul (hy_cont.abs.rpow_const fun _ => Or.inr (by linarith))).sub continuous_const).mul hy_cont
  have hqf_anti : ∀ s : ℝ, qf (s + T) = -qf s := fun s => by
    dsimp [qf]; rw [(hanti s).1, abs_neg]; ring
  have hInt_T_z : ∫ s in (0 : ℝ)..T, z s = 0 := by
    have h1 := (hODE_T T ⟨hT_pos.le, le_rfl⟩).1
    have h2 := (hanti 0).1; rw [zero_add] at h2
    have hy0 : y 0 = 0 := (hy_on_T 0 ⟨le_rfl, hT_pos.le⟩).1.trans (by simp [y1, hH_pos.le, hy0_0])
    linarith
  have hInt_T_qf : ∫ s in (0 : ℝ)..T, qf s = -2 * z 0 := by
    have h1 := (hODE_T T ⟨hT_pos.le, le_rfl⟩).2
    have h2 := (hanti 0).2; rw [zero_add] at h2
    linarith
  have hODE_shift : ∀ k : ℤ, ∀ r ∈ Set.Icc (0 : ℝ) T,
      y ((k : ℝ) * T + r) = ∫ s in (0 : ℝ)..((k : ℝ) * T + r), z s ∧
      z ((k : ℝ) * T + r) = z 0 + ∫ s in (0 : ℝ)..((k : ℝ) * T + r), qf s := by
    have hstep_pos : ∀ t : ℝ,
        (y t = ∫ s in (0 : ℝ)..t, z s ∧ z t = z 0 + ∫ s in (0 : ℝ)..t, qf s) →
        (y (t + T) = ∫ s in (0 : ℝ)..(t + T), z s ∧ z (t + T) = z 0 + ∫ s in (0 : ℝ)..(t + T), qf s) := by
      intro t ⟨hy_t, hz_t⟩
      constructor
      · have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hz_cont.intervalIntegrable (μ := volume) 0 T) (hz_cont.intervalIntegrable (μ := volume) T (t + T))
        have h2 : ∫ s in T..(t + T), z s = -(∫ s in (0 : ℝ)..t, z s) := by
          have := intervalIntegral.integral_comp_add_right z T (a := 0) (b := t)
          simp only [zero_add] at this
          rw [← this]; simp_rw [(hanti _).2, intervalIntegral.integral_neg]
        rw [← h1, hInt_T_z, zero_add, h2, ← hy_t, (hanti t).1]
      · have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hqf_cont.intervalIntegrable (μ := volume) 0 T) (hqf_cont.intervalIntegrable (μ := volume) T (t + T))
        have h2 : ∫ s in T..(t + T), qf s = -(∫ s in (0 : ℝ)..t, qf s) := by
          have := intervalIntegral.integral_comp_add_right qf T (a := 0) (b := t)
          simp only [zero_add] at this
          rw [← this]; simp_rw [hqf_anti, intervalIntegral.integral_neg]
        rw [← h1, hInt_T_qf, h2, (hanti t).2]; linarith
    have hstep_neg : ∀ t : ℝ,
        (y (t + T) = ∫ s in (0 : ℝ)..(t + T), z s ∧ z (t + T) = z 0 + ∫ s in (0 : ℝ)..(t + T), qf s) →
        (y t = ∫ s in (0 : ℝ)..t, z s ∧ z t = z 0 + ∫ s in (0 : ℝ)..t, qf s) := by
      intro t ⟨hy_t, hz_t⟩
      constructor
      · have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hz_cont.intervalIntegrable (μ := volume) 0 T) (hz_cont.intervalIntegrable (μ := volume) T (t + T))
        have h2 : ∫ s in T..(t + T), z s = -(∫ s in (0 : ℝ)..t, z s) := by
          have := intervalIntegral.integral_comp_add_right z T (a := 0) (b := t)
          simp only [zero_add] at this
          rw [← this]; simp_rw [(hanti _).2, intervalIntegral.integral_neg]
        rw [← h1, hInt_T_z, zero_add, h2, (hanti t).1] at hy_t; linarith
      · have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hqf_cont.intervalIntegrable (μ := volume) 0 T) (hqf_cont.intervalIntegrable (μ := volume) T (t + T))
        have h2 : ∫ s in T..(t + T), qf s = -(∫ s in (0 : ℝ)..t, qf s) := by
          have := intervalIntegral.integral_comp_add_right qf T (a := 0) (b := t)
          simp only [zero_add] at this
          rw [← this]; simp_rw [hqf_anti, intervalIntegral.integral_neg]
        rw [← h1, hInt_T_qf, h2, (hanti t).2] at hz_t; linarith
    intro k r hr
    induction k using Int.induction_on with
    | zero => simpa using hODE_T r hr
    | succ n ih =>
      have h1 := hstep_pos ((n : ℝ) * T + r) (by simpa only [Int.cast_natCast] using ih)
      have hcast : ((↑(n : ℕ) + 1 : ℤ) : ℝ) * T + r = (n : ℝ) * T + r + T := by push_cast; ring
      exact (show ((↑(n : ℕ) + 1 : ℤ) : ℝ) * T + r = (n : ℝ) * T + r + T from hcast) ▸ h1
    | pred n ih =>
      refine hstep_neg (((-(n : ℤ) - 1 : ℤ) : ℝ) * T + r) ?_
      have heq : ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + r + T = ((-(n : ℤ) : ℤ) : ℝ) * T + r := by push_cast; ring
      rw [heq]; exact ih
  have hODE_all : ∀ t : ℝ, y t = ∫ s in (0 : ℝ)..t, z s ∧ z t = z 0 + ∫ s in (0 : ℝ)..t, (eps * |y s| ^ (2 * q - 2) - x) * y s := fun t => by
    have := hODE_shift ⌊t / T⌋ (t - (⌊t / T⌋ : ℝ) * T) ⟨(hrem t).1, (hrem t).2.le⟩
    simpa [qf, add_sub_cancel] using this
  refine ⟨y, z, hy_cont, hz_cont, ?_, ?_, ?_, hanti, hODE_all, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hy_on_T 0 ⟨le_rfl, hT_pos.le⟩).1.trans (by simp [y1, hH_pos.le, hy0_0])
  · rw [(hy_on_T 0 ⟨le_rfl, hT_pos.le⟩).2]; simp [z1, hH_pos.le]; exact hz0_0_pos.ne'
  · intro t ht; rw [(hy_on_T t ⟨ht.1.le, ht.2.le⟩).1]; dsimp [y1]; split_ifs with h
    · rw [← hy0_0]; exact hy0_strict ⟨le_rfl, hH_pos.le⟩ ⟨ht.1.le, h⟩ ht.1
    · rw [← hy0_0]; exact hy0_strict ⟨le_rfl, hH_pos.le⟩ ⟨by linarith [ht.2], by linarith⟩ (by linarith [ht.2])
  · intro t
    set r := t - (⌊t / T⌋ : ℝ) * T
    have hr := hrem t
    change |(-1 : ℝ) ^ ⌊t / T⌋ * y1 r| ≤ a
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    dsimp only [y1]; split_ifs with h
    · have hm' := (hy0_spec r ⟨hr.1, h⟩).1; rw [abs_of_nonneg hm'.1]; exact hm'.2
    · have hm' := (hy0_spec (T - r) ⟨by linarith [hr.2], by linarith⟩).1; rw [abs_of_nonneg hm'.1]; exact hm'.2
  · rw [(hy_on_T H ⟨hH_pos.le, by linarith⟩).1]; dsimp only [y1]; rw [if_pos le_rfl, hy0_H]
  · intro t ht
    have hT_mem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, le_trans ht.2 (by linarith)⟩
    have hyt : y t = y0 t := (hy_on_T t hT_mem).1.trans (by dsimp only [y1]; rw [if_pos ht.2])
    have hzt : z t = z0 t := (hy_on_T t hT_mem).2.trans (by dsimp only [z1]; rw [if_pos ht.2])
    have hz0e : z 0 = z0 0 := (hy_on_T 0 ⟨le_rfl, hT_pos.le⟩).2.trans (by dsimp only [z1]; rw [if_pos hH_pos.le])
    rw [hyt, hzt, hz0e, abs_of_nonneg (hy0_spec t ht).1.1]
    refine ⟨rfl, ?_⟩
    rw [show z0 t ^ 2 = G (y0 t) from Real.sq_sqrt (hG_nn _ (hy0_spec t ht).1),
        show z0 0 ^ 2 = G 0 from by rw [hz0_0, Real.sq_sqrt (hG_pos 0 ⟨le_rfl, ha_pos⟩).le]]
    dsimp [G]; rw [zero_pow (by norm_num), Real.zero_rpow (by linarith)]; ring
  · exact ((continuous_const.mul (hy_cont.abs.rpow_const fun _ => Or.inr (by linarith))).intervalIntegrable 0 1)
  · -- Compute ∫₀¹ |eps * |y t|^(2q-2)|^p = 2 m ∫₀^a u^(2q) / √G(u) du!
    have hpow_eq : ∀ t : ℝ, |eps * |y t| ^ (2 * q - 2)| ^ p = |y t| ^ (2 * q) := fun t => by
      rw [abs_mul, heps_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_comm, two_conjExp_mul_p hp]
    simp_rw [hpow_eq]
    have hper_pow : ∀ t : ℝ, |y (t + T)| ^ (2 * q) = |y t| ^ (2 * q) := fun t => by
      rw [(hanti t).1, abs_neg]
    have hmul_m : ∫ t in (0 : ℝ)..1, |y t| ^ (2 * q) = (m : ℝ) * ∫ t in (0 : ℝ)..T, |y t| ^ (2 * q) := by
      have hind : ∀ n : ℕ, ∫ t in (0 : ℝ)..((n : ℝ) * T), |y t| ^ (2 * q) = (n : ℝ) * ∫ t in (0 : ℝ)..T, |y t| ^ (2 * q) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          have hcy : Continuous (fun t => |y t| ^ (2 * q)) := hy_cont.abs.rpow_const fun _ => Or.inr (by linarith)
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hcy.intervalIntegrable (μ := volume) 0 ((n : ℝ) * T))
            (hcy.intervalIntegrable (μ := volume) ((n : ℝ) * T) (((n : ℝ) + 1) * T))
          have h2 : ∫ t in ((n : ℝ) * T)..(((n : ℝ) + 1) * T), |y t| ^ (2 * q) = ∫ t in (0 : ℝ)..T, |y t| ^ (2 * q) := by
            have := intervalIntegral.integral_comp_add_right (fun t => |y t| ^ (2 * q)) ((n : ℝ) * T) (a := 0) (b := T)
            simp only [zero_add] at this
            have hshift : ∀ s : ℝ, |y (s + (n : ℝ) * T)| ^ (2 * q) = |y s| ^ (2 * q) := fun s => by
              have h := (hperiod_eq s n).1; rw [show ((n : ℤ) : ℝ) = (n : ℝ) by norm_cast] at h
              rw [h, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
            rw [show ((n : ℝ) + 1) * T = T + (n : ℝ) * T by ring, ← this]; simp_rw [hshift]
          push_cast; rw [← h1, ih, h2]; ring
      have h1 := hind m; rw [show (m : ℝ) * T = 1 by dsimp [T]; field_simp [hm_pos.ne']] at h1; exact h1
    have hrefl : ∫ t in (0 : ℝ)..T, |y t| ^ (2 * q) = 2 * ∫ s in (0 : ℝ)..H, y0 s ^ (2 * q) := by
      have hc : Continuous (fun t => |y t| ^ (2 * q)) := hy_cont.abs.rpow_const fun _ => Or.inr (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 H) (hc.intervalIntegrable H T)]
      have hl : ∫ t in (0 : ℝ)..H, |y t| ^ (2 * q) = ∫ s in (0 : ℝ)..H, y0 s ^ (2 * q) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le hH_pos.le] at hs
          rw [(hy_on_T s ⟨hs.1, by linarith [hs.2]⟩).1, show y1 s = y0 s by simp [y1, hs.2],
              abs_of_nonneg (hy0_spec s hs).1.1]
      have hr : ∫ t in H..T, |y t| ^ (2 * q) = ∫ s in (0 : ℝ)..H, y0 s ^ (2 * q) := by
        have hc' : ∫ t in H..T, |y t| ^ (2 * q) = ∫ t in H..T, y0 (T - t) ^ (2 * q) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [show ∀ᵐ t : ℝ, t ≠ H by rw [ae_iff]; simp] with t _ ht
          rw [Set.uIoc_of_le (by linarith : H ≤ T)] at ht
          have hgt : H < t := ht.1
          rw [(hy_on_T t ⟨by linarith, ht.2⟩).1, show y1 t = y0 (T - t) by simp [y1, not_le.mpr hgt],
              abs_of_nonneg (hy0_spec (T - t) ⟨by linarith [ht.2], by linarith⟩).1.1]
        rw [hc', intervalIntegral.integral_comp_sub_left (fun s => y0 s ^ (2 * q)) T (a := H) (b := T),
            show T - H = H by linarith, sub_self]
      rw [hl, hr]; ring
    have hcov : ∫ s in (0 : ℝ)..H, y0 s ^ (2 * q) = ∫ u in (0 : ℝ)..a, u ^ (2 * q) / Real.sqrt (G u) := by
      have hInt_u : IntervalIntegrable (fun u => u ^ (2 * q) / Real.sqrt (G u)) volume 0 a := by
        refine (hinv_int.const_mul (a ^ (2 * q))).mono_fun' ?_ ?_
        · have hGm : AEMeasurable G (volume.restrict (Set.uIoc 0 a)) :=
            (hG_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable.mono_set
              (by rw [Set.uIoc_of_le ha_pos.le]; exact Set.Ioc_subset_Icc_self)
          have hpm : AEMeasurable (fun u : ℝ => u ^ (2 * q)) (volume.restrict (Set.uIoc 0 a)) :=
            (measurable_id.pow_const (2 * q)).aemeasurable
          exact (hpm.div hGm.sqrt).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
          rw [Set.uIoc_of_le ha_pos.le] at hu
          rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu.1.le _) (Real.sqrt_nonneg _)), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu.1.le hu.2 (by linarith)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hstep : ∀ n : ℕ,
          let ε : ℝ := H / ((n : ℝ) + 4)
          ∫ s in ε..(H - ε), y0 s ^ (2 * q) = ∫ u in y0 ε..y0 (H - ε), u ^ (2 * q) / Real.sqrt (G u) := by
        intro n ε
        have hε_pos : 0 < ε := by dsimp [ε]; positivity
        have hε_lt : ε < H - ε := by
          dsimp [ε]
          have : 2 * H < H * ((n : ℝ) + 4) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have h1 : 2 * (H / ((n : ℝ) + 4)) < H := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; exact this
          linarith
        have hsub : ∀ s ∈ Set.Icc ε (H - ε), s ∈ Set.Ioo (0 : ℝ) H := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hc_g : ContinuousOn (fun u => u ^ (2 * q) / Real.sqrt (G u)) (y0 '' Set.Icc ε (H - ε)) := by
          rintro _ ⟨s, hs, rfl⟩
          have hs_o := hsub s hs
          have hu_lt : y0 s < a := by rw [← hy0_H]; exact hy0_strict ⟨hs_o.1.le, hs_o.2.le⟩ ⟨hH_pos.le, le_rfl⟩ hs_o.2
          have hu_gt : 0 < y0 s := by rw [← hy0_0]; exact hy0_strict ⟨le_rfl, hH_pos.le⟩ ⟨hs_o.1.le, hs_o.2.le⟩ hs_o.1
          exact ((continuousAt_id.rpow_const (Or.inl hu_gt.ne')).div
            ((hG_cont.continuousAt (Icc_mem_nhds hu_gt hu_lt)).sqrt)
            (Real.sqrt_pos.mpr (hG_pos (y0 s) ⟨hu_gt.le, hu_lt⟩)).ne').continuousWithinAt
        have hcv := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := H - ε)
          (f := y0) (f' := z0) (g := fun u => u ^ (2 * q) / Real.sqrt (G u))
          (fun s hs => hy0_deriv s (hsub s (by rwa [Set.uIcc_of_le hε_lt.le] at hs)))
          (hz0_cont.mono (by rw [Set.uIcc_of_le hε_lt.le]; exact Set.Icc_subset_Icc hε_pos.le (by linarith)))
          (by rwa [Set.uIcc_of_le hε_lt.le])
        have hcongr : ∫ s in ε..(H - ε), (y0 s ^ (2 * q) / Real.sqrt (G (y0 s))) * z0 s =
            ∫ s in ε..(H - ε), y0 s ^ (2 * q) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le hε_lt.le] at hs
          have hs_o := hsub s hs
          have hu_lt : y0 s < a := by rw [← hy0_H]; exact hy0_strict ⟨hs_o.1.le, hs_o.2.le⟩ ⟨hH_pos.le, le_rfl⟩ hs_o.2
          have hu_gt : 0 < y0 s := by rw [← hy0_0]; exact hy0_strict ⟨le_rfl, hH_pos.le⟩ ⟨hs_o.1.le, hs_o.2.le⟩ hs_o.1
          exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hG_pos (y0 s) ⟨hu_gt.le, hu_lt⟩)).ne'
        exact hcongr.symm.trans hcv
      have hε_lim : Tendsto (fun n : ℕ => H / ((n : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hHε_lim : Tendsto (fun n : ℕ => H - H / ((n : ℝ) + 4)) atTop (𝓝 H) := by
        simpa using tendsto_const_nhds.sub hε_lim
      have hFL_c : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, y0 t ^ (2 * q)) (Set.Icc 0 H) := by
        have := ((hy0_cont.rpow_const fun _ _ => Or.inr (by linarith : (0 : ℝ) ≤ 2 * q)).intervalIntegrable_of_Icc hH_pos.le).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc |>.continuousOn
        rwa [Set.uIcc_of_le hH_pos.le] at this
      have hFR_c : ContinuousOn (fun u => ∫ v in (0 : ℝ)..u, v ^ (2 * q) / Real.sqrt (G v)) (Set.Icc 0 a) := by
        have := hInt_u.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc |>.continuousOn
        rwa [Set.uIcc_of_le ha_pos.le] at this
      have hε_mem : ∀ n : ℕ, H / ((n : ℝ) + 4) ∈ Set.Icc (0 : ℝ) H := fun n =>
        ⟨by positivity, div_le_self hH_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      have hHε_mem : ∀ n : ℕ, H - H / ((n : ℝ) + 4) ∈ Set.Icc (0 : ℝ) H := fun n =>
        ⟨by linarith [(hε_mem n).2], by linarith [(hε_mem n).1]⟩
      have hLHS_lim : Tendsto (fun n : ℕ => ∫ s in (H / ((n : ℝ) + 4))..(H - H / ((n : ℝ) + 4)), y0 s ^ (2 * q))
          atTop (𝓝 (∫ s in (0 : ℝ)..H, y0 s ^ (2 * q))) := by
        have hEq : (fun n : ℕ => ∫ s in (H / ((n : ℝ) + 4))..(H - H / ((n : ℝ) + 4)), y0 s ^ (2 * q)) =
            fun n : ℕ => (∫ s in (0 : ℝ)..(H - H / ((n : ℝ) + 4)), y0 s ^ (2 * q)) -
                         (∫ s in (0 : ℝ)..(H / ((n : ℝ) + 4)), y0 s ^ (2 * q)) := by
          ext n
          have hi := (hy0_cont.rpow_const fun _ _ => Or.inr (by linarith : (0 : ℝ) ≤ 2 * q)).intervalIntegrable_of_Icc (μ := volume) hH_pos.le
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hi.mono_set (by rw [Set.uIcc_of_le (hε_mem n).1, Set.uIcc_of_le hH_pos.le]; exact Set.Icc_subset_Icc le_rfl (hε_mem n).2))
            (hi.mono_set (by rw [Set.uIcc_of_le hH_pos.le]; exact Set.uIcc_subset_Icc (hε_mem n) (hHε_mem n)))
          linarith
        rw [hEq]
        have h1 := (hFL_c.continuousWithinAt ⟨hH_pos.le, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hHε_lim (Filter.Eventually.of_forall hHε_mem))
        have h2 := (hFL_c.continuousWithinAt ⟨le_rfl, hH_pos.le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim (Filter.Eventually.of_forall hε_mem))
        simpa using h1.sub h2
      have hRHS_lim : Tendsto (fun n : ℕ => ∫ u in y0 (H / ((n : ℝ) + 4))..y0 (H - H / ((n : ℝ) + 4)), u ^ (2 * q) / Real.sqrt (G u))
          atTop (𝓝 (∫ u in (0 : ℝ)..a, u ^ (2 * q) / Real.sqrt (G u))) := by
        have hEq : (fun n : ℕ => ∫ u in y0 (H / ((n : ℝ) + 4))..y0 (H - H / ((n : ℝ) + 4)), u ^ (2 * q) / Real.sqrt (G u)) =
            fun n : ℕ => (∫ u in (0 : ℝ)..y0 (H - H / ((n : ℝ) + 4)), u ^ (2 * q) / Real.sqrt (G u)) -
                         (∫ u in (0 : ℝ)..y0 (H / ((n : ℝ) + 4)), u ^ (2 * q) / Real.sqrt (G u)) := by
          ext n
          have ha_n : y0 (H / ((n : ℝ) + 4)) ∈ Set.Icc (0 : ℝ) a := (hy0_spec _ (hε_mem n)).1
          have hb_n : y0 (H - H / ((n : ℝ) + 4)) ∈ Set.Icc (0 : ℝ) a := (hy0_spec _ (hHε_mem n)).1
          have h0a : (0 : ℝ) ∈ Set.Icc (0 : ℝ) a := ⟨le_rfl, ha_pos.le⟩
          have hadj := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := y0 (H / ((n : ℝ) + 4))) (c := y0 (H - H / ((n : ℝ) + 4)))
            (hInt_u.mono_set (by rw [Set.uIcc_of_le ha_pos.le]; exact Set.uIcc_subset_Icc h0a ha_n))
            (hInt_u.mono_set (by rw [Set.uIcc_of_le ha_pos.le]; exact Set.uIcc_subset_Icc ha_n hb_n))
          linarith
        rw [hEq]
        have hy_lo : Tendsto (fun n : ℕ => y0 (H / ((n : ℝ) + 4))) atTop (𝓝 0) := by
          rw [← hy0_0]; exact (hy0_cont.continuousWithinAt ⟨le_rfl, hH_pos.le⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim (Filter.Eventually.of_forall hε_mem))
        have hy_hi : Tendsto (fun n : ℕ => y0 (H - H / ((n : ℝ) + 4))) atTop (𝓝 a) := by
          rw [← hy0_H]; exact (hy0_cont.continuousWithinAt ⟨hH_pos.le, le_rfl⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hHε_lim (Filter.Eventually.of_forall hHε_mem))
        have h1 := (hFR_c.continuousWithinAt ⟨ha_pos.le, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_hi (Filter.Eventually.of_forall fun n => (hy0_spec _ (hHε_mem n)).1))
        have h2 := (hFR_c.continuousWithinAt ⟨le_rfl, ha_pos.le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lo (Filter.Eventually.of_forall fun n => (hy0_spec _ (hε_mem n)).1))
        simpa using h1.sub h2
      exact tendsto_nhds_unique hLHS_lim ((funext fun n => hstep n) ▸ hRHS_lim)
    rw [hmul_m, hrefl, hcov]; ring


private lemma isNthDirichletEigenvalue_of_antiperiodic {qhat y z : ℝ → ℝ} {m : ℕ} {lam : ℝ}
    (hm : 0 < m) (hqhat : IntervalIntegrable qhat volume 0 1)
    (hy_c : Continuous y) (hz_c : Continuous z)
    (hy0 : y 0 = 0) (hz0 : z 0 ≠ 0)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / (m : ℝ)), 0 < y t)
    (hanti : ∀ t : ℝ, y (t + 1 / (m : ℝ)) = -y t ∧ z (t + 1 / (m : ℝ)) = -z t)
    (hODE : ∀ t : ℝ, y t = ∫ s in (0 : ℝ)..t, z s ∧ z t = z 0 + ∫ s in (0 : ℝ)..t, (qhat s - lam) * y s) :
    IsNthDirichletEigenvalue qhat m lam := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let T : ℝ := 1 / (m : ℝ)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  let f : ℝ → ℝ := fun t => qhat t - lam
  have hf : IntervalIntegrable f volume 0 1 := hqhat.sub intervalIntegrable_const
  let yn : ℝ → ℝ := fun t => y t / z 0
  let zn : ℝ → ℝ := fun t => z t / z 0
  have hODE_n : ∀ t ∈ Set.Icc (0 : ℝ) 1, yn t = ∫ s in (0 : ℝ)..t, zn s ∧ zn t = 1 + ∫ s in (0 : ℝ)..t, f s * yn s := by
    intro t _
    constructor
    · dsimp [yn, zn]; rw [intervalIntegral.integral_div, ← (hODE t).1]
    · dsimp [yn, zn, f]
      have hfn : (fun s => (qhat s - lam) * (y s / z 0)) = fun s => ((qhat s - lam) * y s) / z 0 := by ext s; ring
      rw [hfn, intervalIntegral.integral_div, show 1 + (∫ s in (0 : ℝ)..t, (qhat s - lam) * y s) / z 0 =
          (z 0 + ∫ s in (0 : ℝ)..t, (qhat s - lam) * y s) / z 0 by field_simp [hz0], ← (hODE t).2]
  have ⟨hyeq, _⟩ := linSol_eq_of_isSol hf (hy_c.div_const _).continuousOn (hz_c.div_const _).continuousOn hODE_n
  have ⟨hθ_ac, hθ0, hrep, hθ_ODE⟩ := prufer_rep hf
  have hθ_c : ContinuousOn (pruferTheta f) (Set.Icc 0 1) := by
    have := hθ_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this
  have hper_k : ∀ k : ℕ, ∀ s : ℝ, y (s + (k : ℝ) * T) = (-1 : ℝ) ^ k * y s := by
    intro k; induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      have heq : s + ((k + 1 : ℕ) : ℝ) * T = (s + (k : ℝ) * T) + T := by push_cast; ring
      rw [heq, (hanti _).1, ih s, pow_succ]; ring
  have hθ_k : ∀ k : ℕ, k ≤ m → pruferTheta f ((k : ℝ) * T) = (k : ℝ) * Real.pi := by
    intro k; induction k with
    | zero => intro _; simp [hθ0]
    | succ k ih =>
      intro hkm
      have hk_le : (k : ℝ) * T ≤ 1 := by
        dsimp [T]; rw [mul_one_div, div_le_one hm_pos]; exact_mod_cast (Nat.le_of_succ_le hkm)
      have hk1_le : ((k + 1 : ℕ) : ℝ) * T ≤ 1 := by
        dsimp [T]; rw [mul_one_div, div_le_one hm_pos]; exact_mod_cast hkm
      have ht_lt : (k : ℝ) * T < ((k + 1 : ℕ) : ℝ) * T := by push_cast; linarith
      have ht0_mem : (k : ℝ) * T ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hk_le⟩
      have ht1_mem : ((k + 1 : ℕ) : ℝ) * T ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hk1_le⟩
      have hgt_all : ∀ t ∈ Set.Ioc ((k : ℝ) * T) 1, (k : ℝ) * Real.pi < pruferTheta f t :=
        pruferTheta_gt_of_eq_int_pi (k := (k : ℤ)) hf hθ_ac hθ_ODE ht0_mem (by simpa using ih (Nat.le_of_succ_le hkm))
      have hne_mid : ∀ t ∈ Set.Ioo ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T),
          pruferTheta f t ≠ ((k + 1 : ℕ) : ℝ) * Real.pi := by
        intro t ht heq_pi
        have ht_u : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht0_mem.1, ht.1], by linarith [ht.2, ht1_mem.2]⟩
        have h1 : y t / z 0 = linY f t := hyeq ht_u
        have hy_zero : y t / z 0 = 0 := by
          rw [h1, (hrep t ht_u).1, heq_pi, Real.sin_nat_mul_pi, mul_zero]
        have hyt_zero : y t = 0 := (div_eq_zero_iff.mp hy_zero).resolve_right hz0
        have hs_mem : t - (k : ℝ) * T ∈ Set.Ioo (0 : ℝ) T := ⟨by linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩
        have hsh := hper_k k (t - (k : ℝ) * T)
        rw [sub_add_cancel] at hsh
        rw [hsh] at hyt_zero
        have : y (t - (k : ℝ) * T) = 0 := (mul_eq_zero.mp hyt_zero).resolve_left (pow_ne_zero k (by norm_num))
        linarith [hpos _ hs_mem]
      have hlt_mid : ∀ t ∈ Set.Ioo ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T),
          pruferTheta f t < ((k + 1 : ℕ) : ℝ) * Real.pi := by
        intro t ht; by_contra hge; push Not at hge
        have hgt_t : ((k + 1 : ℕ) : ℝ) * Real.pi < pruferTheta f t := lt_of_le_of_ne hge (hne_mid t ht).symm
        have hmem : ((k + 1 : ℕ) : ℝ) * Real.pi ∈ pruferTheta f '' Set.Icc ((k : ℝ) * T) t :=
          intermediate_value_Icc ht.1.le
            (hθ_c.mono (Set.Icc_subset_Icc ht0_mem.1 (by linarith [ht.2, ht1_mem.2])))
            ⟨by rw [ih (Nat.le_of_succ_le hkm)]; push_cast; linarith [Real.pi_pos], hgt_t.le⟩
        obtain ⟨u, hu, hu_eq⟩ := hmem
        have hu_gt : (k : ℝ) * T < u := lt_of_le_of_ne hu.1 fun h => by
          rw [← h, ih (Nat.le_of_succ_le hkm)] at hu_eq; push_cast at hu_eq; linarith [Real.pi_pos]
        have hu_lt : u < t := lt_of_le_of_ne hu.2 fun h => by rw [h] at hu_eq; linarith
        exact hne_mid u ⟨hu_gt, hu_lt.trans ht.2⟩ hu_eq
      have hle_t1 : pruferTheta f (((k + 1 : ℕ) : ℝ) * T) ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := by
        let seq : ℕ → ℝ := fun n => ((k + 1 : ℕ) : ℝ) * T - T / ((n : ℝ) + 2)
        have hseq_lim : Tendsto seq atTop (𝓝 (((k + 1 : ℕ) : ℝ) * T)) := by
          have hdiv : Tendsto (fun n : ℕ => T / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [seq] using (tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ) * T)).sub hdiv
        have hseq_mem : ∀ n, seq n ∈ Set.Ioo ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) := fun n => by
          have hd_pos : 0 < T / ((n : ℝ) + 2) := by positivity
          have hd_lt : T / ((n : ℝ) + 2) < T := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact ⟨by dsimp [seq]; push_cast; linarith, by dsimp [seq]; linarith⟩
        have hθ_lim : Tendsto (fun n => pruferTheta f (seq n)) atTop (𝓝 (pruferTheta f (((k + 1 : ℕ) : ℝ) * T))) :=
          (hθ_c.continuousWithinAt ht1_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
              (Filter.Eventually.of_forall fun n => ⟨by linarith [ht0_mem.1, (hseq_mem n).1], by linarith [(hseq_mem n).2, ht1_mem.2]⟩))
        exact le_of_tendsto hθ_lim (Filter.Eventually.of_forall fun n => (hlt_mid (seq n) (hseq_mem n)).le)
      have hgt_t1 : (k : ℝ) * Real.pi < pruferTheta f (((k + 1 : ℕ) : ℝ) * T) := hgt_all _ ⟨ht_lt, hk1_le⟩
      have hsin_t1 : Real.sin (pruferTheta f (((k + 1 : ℕ) : ℝ) * T)) = 0 := by
        have hy_t1 : y (((k + 1 : ℕ) : ℝ) * T) = 0 := by
          have := hper_k (k + 1) 0; rw [zero_add] at this; rw [this, hy0, mul_zero]
        have h1 : y (((k + 1 : ℕ) : ℝ) * T) / z 0 = linY f (((k + 1 : ℕ) : ℝ) * T) := hyeq ht1_mem
        have hprod : pruferR f (((k + 1 : ℕ) : ℝ) * T) * Real.sin (pruferTheta f (((k + 1 : ℕ) : ℝ) * T)) = 0 := by
          rw [← (hrep _ ht1_mem).1, ← h1, hy_t1, zero_div]
        exact (mul_eq_zero.mp hprod).resolve_left (Real.sqrt_pos.mpr ((linSol_spec hf).2.2.2.1 _ ht1_mem)).ne'
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin_t1
      rw [← hn] at hgt_t1 hle_t1
      have h1 : (k : ℤ) < n := by exact_mod_cast (show (k : ℝ) < n by nlinarith [Real.pi_pos])
      have h2 : n ≤ (k : ℤ) + 1 := by exact_mod_cast (show (n : ℝ) ≤ (k : ℝ) + 1 by push_cast at hle_t1; nlinarith [Real.pi_pos])
      have hn_eq : n = (k : ℤ) + 1 := by omega
      rw [← hn, hn_eq]; push_cast; rfl
  refine (isNthDirichletEigenvalue_iff_pruferTheta hqhat hm).mpr ?_
  have := hθ_k m le_rfl
  rwa [show (m : ℝ) * T = 1 by dsimp [T]; field_simp [hm_pos.ne']] at this

private lemma sSup_abs_eq_of_peak {y : ℝ → ℝ} {m : ℕ} {a : ℝ} (hm : 0 < m)
    (hbd : ∀ t : ℝ, |y t| ≤ a) (hpeak : y (1 / (2 * (m : ℝ))) = a) :
    sSup ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1) = a := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmem : 1 / (2 * (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith
  have ha_nn : 0 ≤ a := le_trans (abs_nonneg _) (hbd 0)
  exact IsGreatest.csSup_eq ⟨⟨1 / (2 * (m : ℝ)), hmem, by dsimp only; rw [hpeak, abs_of_nonneg ha_nn]⟩,
    fun _ ⟨t, _, ht⟩ => ht ▸ hbd t⟩

-- Conjunct 4: (1/m)-anti-periodic critical solution across all 5 regimes!
private lemma part4_antiperiodic :
    ∀ (p : ℝ) (m : ℕ) (q₀ eigenvalue : ℝ), 1 < p → 0 < m →
      ∃ y z : ℝ → ℝ,
        let eps := epsSign m (eigenvalue - q₀)
        let qhat : ℝ → ℝ := fun t => q₀ + eps * |y t| ^ (2 * conjExp p - 2)
        let x := eigenvalue - q₀
        Continuous y ∧ Continuous z ∧ y 0 = 0 ∧ z 0 ≠ 0 ∧
        (∀ t : ℝ, y (t + 1 / (m : ℝ)) = -y t ∧ z (t + 1 / (m : ℝ)) = -z t) ∧
        (∀ t : ℝ,
          y t = (∫ s in 0..t, z s) ∧
          z t = z 0 + ∫ s in 0..t, (qhat s - eigenvalue) * y s) ∧
        MemLp qhat (ENNReal.ofReal p) unitMeasure ∧
        IsNthDirichletEigenvalue qhat m eigenvalue ∧
        (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal =
          errZ p m x ∧
        (x > (m : ℝ) ^ 2 * Real.pi ^ 2 →
          V2 p x (sSup ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1)) = Real.sqrt x / (2 * (m : ℝ))) ∧
        (0 < x → x < (m : ℝ) ^ 2 * Real.pi ^ 2 →
          V1 p x (sSup ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1)) = Real.sqrt x / (2 * (m : ℝ))) ∧
        (x = 0 →
          sSup ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1) =
            (2 * (m : ℝ) * Real.sqrt (conjExp p) * I0 p) ^ (p - 1)) ∧
        (x < 0 →
          V3 p (-x) (sSup ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1)) = Real.sqrt (-x) / (2 * (m : ℝ))) := by
  intro p m q₀ eigenvalue hp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp_pos : 0 < p := by linarith
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq_pos : 0 < conjExp p := conjExp_pos hp
  set x := eigenvalue - q₀
  have hmemLp_of_cont : ∀ g : ℝ → ℝ, Continuous g → MemLp g (ENNReal.ofReal p) unitMeasure := fun g hg => by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hg.abs.continuousOn (s := Set.Icc (0 : ℝ) 1))
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hM ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
    have htop : MemLp g ∞ unitMeasure := memLp_top_of_bound hg.aestronglyMeasurable M (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [Real.norm_eq_abs] using hM ⟨t, ht, rfl⟩)
    have := unitMeasure_isFinite
    exact htop.mono_exponent le_top
  have hnorm_eq : ∀ g : ℝ → ℝ, Continuous g →
      (eLpNorm g (ENNReal.ofReal p) unitMeasure).toReal = (∫ t in (0 : ℝ)..1, |g t| ^ p) ^ (1 / p) := fun g hg => by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by simp [hp_pos]) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_rpow]
    congr 1
    have hint : IntegrableOn (fun t => |g t| ^ p) (Set.Icc 0 1) volume :=
      (hg.abs.rpow_const fun _ => Or.inr hp_pos.le).integrableOn_Icc
    have hlin : ∫⁻ t, ‖g t‖ₑ ^ p ∂unitMeasure = ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, |g t| ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint.mono_set Set.Ioc_subset_Icc_self)
          (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      unfold unitMeasure; rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact lintegral_congr fun t => by
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [intervalIntegral.integral_of_le (by norm_num), hlin,
        ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  -- Helper for scaling u = a * t in period and error integrals
  have hcov_per : ∀ (a : ℝ) (F : ℝ → ℝ), 0 < a →
      ∫ u in (0 : ℝ)..a, (Real.sqrt (F (u / a)))⁻¹ = a * ∫ t in (0 : ℝ)..1, (Real.sqrt (F t))⁻¹ := fun a F ha => by
    have := intervalIntegral.integral_comp_div (fun t => (Real.sqrt (F t))⁻¹) ha.ne' (a := 0) (b := a)
    simpa [div_self ha.ne'] using this
  have hcov_err : ∀ (a : ℝ) (F : ℝ → ℝ), 0 < a →
      ∫ u in (0 : ℝ)..a, u ^ (2 * conjExp p) / Real.sqrt (F (u / a)) =
        a ^ (2 * conjExp p + 1) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt (F t) := fun a F ha => by
    have h1 : ∫ u in (0 : ℝ)..a, u ^ (2 * conjExp p) / Real.sqrt (F (u / a)) =
        ∫ u in (0 : ℝ)..a, a ^ (2 * conjExp p) * ((u / a) ^ (2 * conjExp p) / Real.sqrt (F (u / a))) :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le ha.le] at hu
        show u ^ (2 * conjExp p) / Real.sqrt (F (u / a)) =
          a ^ (2 * conjExp p) * ((u / a) ^ (2 * conjExp p) / Real.sqrt (F (u / a)))
        rw [Real.div_rpow hu.1 ha.le]; field_simp [(Real.rpow_pos_of_pos ha (2 * conjExp p)).ne']
    rw [h1, intervalIntegral.integral_const_mul]
    have h2 := intervalIntegral.integral_comp_div (fun t => t ^ (2 * conjExp p) / Real.sqrt (F t)) ha.ne' (a := 0) (b := a)
    simp only [zero_div, div_self ha.ne', smul_eq_mul] at h2
    rw [h2, ← mul_assoc, show a ^ (2 * conjExp p) * a = a ^ (2 * conjExp p + 1) by
      rw [Real.rpow_add ha, Real.rpow_one]]
  by_cases hgt : x > (m : ℝ) ^ 2 * Real.pi ^ 2
  · -- Regime 1: x > m² π², eps = 1, V2!
    have hx_pos : 0 < x := lt_trans (by positivity) hgt
    have heps : epsSign m x = 1 := by unfold epsSign; rw [if_pos hgt]
    have hex := (V2_existsUnique hp hm_pos hgt).exists
    let α := Classical.choose hex
    have hα_spec := Classical.choose_spec hex
    change α ∈ Set.Ioo 0 (x ^ ((p - 1) / 2)) ∧ V2 p x α = Real.sqrt x / (2 * (m : ℝ)) at hα_spec
    have hα_pos : 0 < α := hα_spec.1.1
    let s := α ^ (2 * conjExp p - 2) / (conjExp p * x)
    have hs_lt : s < 1 / conjExp p := by
      have hlt : α ^ (2 * conjExp p - 2) < x := by
        calc α ^ (2 * conjExp p - 2) < (x ^ ((p - 1) / 2)) ^ (2 * conjExp p - 2) :=
              Real.rpow_lt_rpow hα_pos.le hα_spec.1.2 (by rw [two_conjExp_sub_two hp]; positivity)
          _ = x := by
              rw [← Real.rpow_mul hx_pos.le, two_conjExp_sub_two hp,
                  show ((p - 1) / 2) * (2 / (p - 1)) = 1 by field_simp [show p - 1 ≠ 0 by linarith], Real.rpow_one]
      dsimp [s]; rw [div_lt_div_iff₀ (by positivity) hq_pos]; nlinarith
    have hs_gt : -1 / conjExp p < -s := by rw [show -1 / conjExp p = -(1 / conjExp p) by ring]; linarith
    have hG_eq : ∀ u : ℝ, 0 ≤ u →
        (x * α ^ 2 - 1 / conjExp p * α ^ (2 * conjExp p)) - x * u ^ 2 + 1 / conjExp p * u ^ (2 * conjExp p) =
        x * α ^ 2 * ((1 - (u / α) ^ 2) + (-s) * (1 - (u / α) ^ (2 * conjExp p))) := fun u hu => by
      dsimp [s]
      have hα_pow : α ^ (2 * conjExp p) = α ^ (2 * conjExp p - 2) * α ^ 2 := by
        conv_lhs => rw [show 2 * conjExp p = (2 * conjExp p - 2) + 2 by ring]
        rw [Real.rpow_add hα_pos,
            show α ^ (2 : ℝ) = α ^ 2 by norm_cast]
      rw [Real.div_rpow hu hα_pos.le, hα_pow]
      have hα2m2_ne : α ^ (2 * conjExp p - 2) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
      field_simp [hq_pos.ne', hx_pos.ne', hα_pos.ne', hα2m2_ne]
      ring
    obtain ⟨y, z, hy_c, hz_c, hy0, hz0, hy_pos, hanti, hODE, hy_bd, hy_peak, _, hq_int, hLp_eq⟩ :=
      phase_portrait_sol (eps := 1) (x := x) (a := α) hp hm hα_pos (by norm_num)
        (fun u hu => by
          rw [hG_eq u hu.1]
          exact mul_pos (by positivity) (rad_pos_V12 hq hs_gt (div_nonneg hu.1 hα_pos.le) ((div_lt_one hα_pos).mpr hu.2)).1)
        ⟨x * α * min 1 (1 + (-s) * conjExp p), by
          have : conjExp p * s < 1 := by
            have := mul_lt_mul_of_pos_left hs_lt hq_pos; field_simp [hq_pos.ne'] at this; linarith
          exact mul_pos (by positivity) (lt_min (by norm_num) (by linarith)), fun u hu => by
          rw [hG_eq u hu.1]
          rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · simp [div_self hα_pos.ne']
          · have hlb' := (rad_pos_V12 hq hs_gt (div_nonneg hu.1 hα_pos.le) ((div_lt_one hα_pos).mpr hlt)).2
            have heq_fac : x * α ^ 2 * (min 1 (1 + (-s) * conjExp p) * (1 - u / α)) = x * α * min 1 (1 + (-s) * conjExp p) * (α - u) := by
              field_simp [hα_pos.ne']
            calc x * α * min 1 (1 + (-s) * conjExp p) * (α - u)
                = x * α ^ 2 * (min 1 (1 + (-s) * conjExp p) * (1 - u / α)) := heq_fac.symm
              _ ≤ x * α ^ 2 * ((1 - (u / α) ^ 2) + (-s) * (1 - (u / α) ^ (2 * conjExp p))) :=
                  mul_le_mul_of_nonneg_left hlb' (by positivity)⟩
        (by
          have hcongr : ∫ u in (0 : ℝ)..α,
              (Real.sqrt ((x * α ^ 2 - 1 / conjExp p * α ^ (2 * conjExp p)) - x * u ^ 2 + 1 / conjExp p * u ^ (2 * conjExp p)))⁻¹ =
              (Real.sqrt x * α)⁻¹ * ∫ u in (0 : ℝ)..α,
                (Real.sqrt ((1 - (u / α) ^ 2) - s * (1 - (u / α) ^ (2 * conjExp p))))⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le hα_pos.le] at hu
            rw [hG_eq u hu.1, Real.sqrt_mul (by positivity),
                show Real.sqrt (x * α ^ 2) = Real.sqrt x * α by rw [Real.sqrt_mul hx_pos.le, Real.sqrt_sq hα_pos.le],
                mul_inv]; congr 2; ring
          rw [hcongr, hcov_per α (fun t => (1 - t ^ 2) - s * (1 - t ^ (2 * conjExp p))) hα_pos]
          change (Real.sqrt x * α)⁻¹ * (α * V2 p x α) = _
          rw [hα_spec.2]; field_simp [hα_pos.ne', (Real.sqrt_pos.mpr hx_pos).ne', hm_pos.ne'])
    have hsup := sSup_abs_eq_of_peak hm hy_bd hy_peak
    refine ⟨y, z, hy_c, hz_c, hy0, hz0, hanti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; refine ⟨(hODE t).1, ?_⟩
      simpa only [heps, one_mul, x, show ∀ u : ℝ, q₀ + u - eigenvalue = u - (eigenvalue - q₀) by intro; ring] using (hODE t).2
    · exact hmemLp_of_cont _ (continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith))))
    · refine isNthDirichletEigenvalue_of_antiperiodic hm
        ((continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith)))).intervalIntegrable 0 1)
        hy_c hz_c hy0 hz0 hy_pos hanti fun t => ⟨(hODE t).1, by simpa only [heps, one_mul, x, show ∀ u : ℝ, q₀ + u - eigenvalue = u - (eigenvalue - q₀) by intro; ring] using (hODE t).2⟩
    · have hsub : (fun t => q₀ + epsSign m x * |y t| ^ (2 * conjExp p - 2)) - (fun _ => q₀) =
          fun t => 1 * |y t| ^ (2 * conjExp p - 2) := by ext t; simp [heps]
      rw [hsub, hnorm_eq (fun t => 1 * |y t| ^ (2 * conjExp p - 2)) (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith))), hLp_eq]
      unfold errZ; rw [if_pos hgt, dif_pos hex]
      congr 1
      have hcongr : ∫ u in (0 : ℝ)..α, u ^ (2 * conjExp p) /
            Real.sqrt ((x * α ^ 2 - 1 / conjExp p * α ^ (2 * conjExp p)) - x * u ^ 2 + 1 / conjExp p * u ^ (2 * conjExp p)) =
          (Real.sqrt x * α)⁻¹ * ∫ u in (0 : ℝ)..α, u ^ (2 * conjExp p) /
            Real.sqrt ((1 - (u / α) ^ 2) - s * (1 - (u / α) ^ (2 * conjExp p))) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hα_pos.le] at hu
        rw [hG_eq u hu.1, Real.sqrt_mul (by positivity),
            show Real.sqrt (x * α ^ 2) = Real.sqrt x * α by rw [Real.sqrt_mul hx_pos.le, Real.sqrt_sq hα_pos.le]]
        rw [show (Real.sqrt x * α)⁻¹ * (u ^ (2 * conjExp p) / Real.sqrt ((1 - (u / α) ^ 2) - s * (1 - (u / α) ^ (2 * conjExp p)))) =
            u ^ (2 * conjExp p) / (Real.sqrt x * α * Real.sqrt ((1 - (u / α) ^ 2) - s * (1 - (u / α) ^ (2 * conjExp p)))) by ring]
        congr 3; ring
      rw [hcongr, hcov_err α (fun t => (1 - t ^ 2) - s * (1 - t ^ (2 * conjExp p))) hα_pos]
      unfold U2
      have hαp : α ^ (2 * conjExp p + 1) = α ^ (2 * conjExp p) * α := by rw [Real.rpow_add hα_pos, Real.rpow_one]
      have hxp : x ^ (p - 1 / 2) * x ^ (-p) = (Real.sqrt x)⁻¹ := by
        rw [← Real.rpow_add hx_pos, show p - 1 / 2 + -p = -(1 / 2) by ring, Real.rpow_neg hx_pos.le, Real.sqrt_eq_rpow]
      change 2 * (m : ℝ) * ((Real.sqrt x * α)⁻¹ * (α ^ (2 * conjExp p + 1) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt ((1 - t ^ 2) - s * (1 - t ^ (2 * conjExp p))))) =
        2 * (m : ℝ) * x ^ (p - 1 / 2) * (α ^ (2 * conjExp p) * x ^ (-p) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt ((1 - t ^ 2) - s * (1 - t ^ (2 * conjExp p))))
      rw [hαp, show 2 * (m : ℝ) * x ^ (p - 1 / 2) * (α ^ (2 * conjExp p) * x ^ (-p) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt ((1 - t ^ 2) - s * (1 - t ^ (2 * conjExp p)))) =
          2 * (m : ℝ) * α ^ (2 * conjExp p) * (x ^ (p - 1 / 2) * x ^ (-p)) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt ((1 - t ^ 2) - s * (1 - t ^ (2 * conjExp p))) by ring, hxp]
      field_simp [hα_pos.ne', (Real.sqrt_pos.mpr hx_pos).ne']
    · intro _; rw [hsup]; exact hα_spec.2
    · intro _ hlt; linarith
    · intro h0; linarith
    · intro hlt; linarith
  · by_cases heq : x = (m : ℝ) ^ 2 * Real.pi ^ 2
    · -- Regime 2: x = m² π², eps = 0, y = sin(mπt), z = mπ cos(mπt)!
      have heps : epsSign m x = 0 := by unfold epsSign; rw [if_neg hgt, if_pos heq]
      let y : ℝ → ℝ := fun t => Real.sin ((m : ℝ) * Real.pi * t)
      let z : ℝ → ℝ := fun t => (m : ℝ) * Real.pi * Real.cos ((m : ℝ) * Real.pi * t)
      have hmp_pos : 0 < (m : ℝ) * Real.pi := by positivity
      have hanti : ∀ t : ℝ, y (t + 1 / (m : ℝ)) = -y t ∧ z (t + 1 / (m : ℝ)) = -z t := fun t => by
        have harg : (m : ℝ) * Real.pi * (t + 1 / (m : ℝ)) = (m : ℝ) * Real.pi * t + Real.pi := by
          field_simp [hm_pos.ne']
        constructor <;> (dsimp only [y, z]; rw [harg]; simp [Real.sin_add_pi, Real.cos_add_pi])
      have hODE : ∀ t : ℝ, y t = ∫ s in (0 : ℝ)..t, z s ∧
          z t = z 0 + ∫ s in (0 : ℝ)..t, ((q₀ + epsSign m x * |y s| ^ (2 * conjExp p - 2)) - eigenvalue) * y s := fun t => by
        constructor
        · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := y) (f' := z) (a := 0) (b := t)
            (fun s _ => by
              have hd := ((hasDerivAt_id s).const_mul ((m : ℝ) * Real.pi)).sin
              have hv : Real.cos ((m : ℝ) * Real.pi * id s) * ((m : ℝ) * Real.pi * 1) = z s := by dsimp [z]; ring
              exact hd.congr_deriv hv)
            ((show Continuous z by fun_prop).intervalIntegrable 0 t)
          simpa [y] using this.symm
        · have hfn : (fun s => (q₀ + epsSign m x * |y s| ^ (2 * conjExp p - 2) - eigenvalue) * y s) =
              fun s => -(((m : ℝ) * Real.pi) ^ 2) * Real.sin ((m : ℝ) * Real.pi * s) := by
            ext s; simp only [heps, zero_mul, add_zero, y]
            have : q₀ - eigenvalue = -x := by dsimp [x]; ring
            rw [this, heq]; ring
          rw [hfn]
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := z)
            (f' := fun s => -(((m : ℝ) * Real.pi) ^ 2) * Real.sin ((m : ℝ) * Real.pi * s)) (a := 0) (b := t)
            (fun s _ => by
              have hd := (((hasDerivAt_id s).const_mul ((m : ℝ) * Real.pi)).cos).const_mul ((m : ℝ) * Real.pi)
              have hv : (m : ℝ) * Real.pi * (-Real.sin ((m : ℝ) * Real.pi * id s) * ((m : ℝ) * Real.pi * 1)) =
                  -(((m : ℝ) * Real.pi) ^ 2) * Real.sin ((m : ℝ) * Real.pi * s) := by dsimp only [id_eq]; ring
              exact hd.congr_deriv hv)
            ((show Continuous (fun s => -(((m : ℝ) * Real.pi) ^ 2) * Real.sin ((m : ℝ) * Real.pi * s)) by fun_prop).intervalIntegrable 0 t)
          linarith
      refine ⟨y, z, by fun_prop, by fun_prop, by simp [y], by simp [z, hmp_pos.ne'], hanti, hODE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := unitMeasure_isFinite; simpa [heps] using memLp_const q₀
      · have hqeq : (fun t => q₀ + epsSign m x * |y t| ^ (2 * conjExp p - 2)) = fun _ => q₀ := by ext t; simp [heps]
        rw [hqeq, show eigenvalue = q₀ + (m : ℝ) ^ 2 * Real.pi ^ 2 by dsimp [x] at heq; linarith]
        exact isNthDirichletEigenvalue_const hm
      · have hsub : (fun t => q₀ + epsSign m x * |y t| ^ (2 * conjExp p - 2)) - (fun _ => q₀) = 0 := by ext t; simp [heps]
        rw [hsub, eLpNorm_zero, ENNReal.toReal_zero]; unfold errZ; rw [if_neg hgt, if_pos heq]
      · intro h; exact absurd h hgt
      · intro _ h; linarith
      · intro h0; exfalso; have hpm : (0 : ℝ) < (m : ℝ) ^ 2 * Real.pi ^ 2 := by positivity
        linarith
      · intro h; exfalso; have hpm : (0 : ℝ) < (m : ℝ) ^ 2 * Real.pi ^ 2 := by positivity
        linarith
    · by_cases hpos : 0 < x
      · -- Regime 3: 0 < x < m² π², eps = -1, V1!
        have hlt_pi : x < (m : ℝ) ^ 2 * Real.pi ^ 2 := lt_of_le_of_ne (not_lt.mp hgt) heq
        have heps : epsSign m x = -1 := by unfold epsSign; rw [if_neg hgt, if_neg heq]
        have hex := (V1_existsUnique hp hm_pos hpos hlt_pi).exists
        let α := Classical.choose hex
        have hα_spec := Classical.choose_spec hex
        change α ∈ Set.Ioi 0 ∧ V1 p x α = Real.sqrt x / (2 * (m : ℝ)) at hα_spec
        have hα_pos : 0 < α := hα_spec.1
        let s := α ^ (2 * conjExp p - 2) / (conjExp p * x)
        have hs_pos : 0 < s := div_pos (Real.rpow_pos_of_pos hα_pos _) (by positivity)
        have hs_gt : -1 / conjExp p < s := lt_trans (div_neg_of_neg_of_pos (by norm_num) hq_pos) hs_pos
        have hG_eq : ∀ u : ℝ, 0 ≤ u →
            (x * α ^ 2 - (-1) / conjExp p * α ^ (2 * conjExp p)) - x * u ^ 2 + (-1) / conjExp p * u ^ (2 * conjExp p) =
            x * α ^ 2 * ((1 - (u / α) ^ 2) + s * (1 - (u / α) ^ (2 * conjExp p))) := fun u hu => by
          dsimp [s]
          have hα_pow : α ^ (2 * conjExp p) = α ^ (2 * conjExp p - 2) * α ^ 2 := by
            conv_lhs => rw [show 2 * conjExp p = (2 * conjExp p - 2) + 2 by ring]
            rw [Real.rpow_add hα_pos,
                show α ^ (2 : ℝ) = α ^ 2 by norm_cast]
          rw [Real.div_rpow hu hα_pos.le, hα_pow]
          have hα2m2_ne : α ^ (2 * conjExp p - 2) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
          field_simp [hq_pos.ne', hpos.ne', hα_pos.ne', hα2m2_ne]
          ring
        obtain ⟨y, z, hy_c, hz_c, hy0, hz0, hy_pos, hanti, hODE, hy_bd, hy_peak, _, _, hLp_eq⟩ :=
          phase_portrait_sol (eps := -1) (x := x) (a := α) hp hm hα_pos (by norm_num)
            (fun u hu => by
              rw [hG_eq u hu.1]
              exact mul_pos (by positivity) (rad_pos_V12 hq hs_gt (div_nonneg hu.1 hα_pos.le) ((div_lt_one hα_pos).mpr hu.2)).1)
            ⟨x * α * min 1 (1 + s * conjExp p), mul_pos (by positivity) (lt_min (by norm_num) (by positivity)), fun u hu => by
              rw [hG_eq u hu.1]
              rcases eq_or_lt_of_le hu.2 with rfl | hlt
              · simp [div_self hα_pos.ne']
              · have hlb := (rad_pos_V12 hq hs_gt (div_nonneg hu.1 hα_pos.le) ((div_lt_one hα_pos).mpr hlt)).2
                have heq_fac : x * α ^ 2 * (min 1 (1 + s * conjExp p) * (1 - u / α)) = x * α * min 1 (1 + s * conjExp p) * (α - u) := by
                  field_simp [hα_pos.ne']
                calc x * α * min 1 (1 + s * conjExp p) * (α - u)
                    = x * α ^ 2 * (min 1 (1 + s * conjExp p) * (1 - u / α)) := heq_fac.symm
                  _ ≤ x * α ^ 2 * ((1 - (u / α) ^ 2) + s * (1 - (u / α) ^ (2 * conjExp p))) :=
                      mul_le_mul_of_nonneg_left hlb (by positivity)⟩
            (by
              have hcongr : ∫ u in (0 : ℝ)..α,
                  (Real.sqrt ((x * α ^ 2 - (-1) / conjExp p * α ^ (2 * conjExp p)) - x * u ^ 2 + (-1) / conjExp p * u ^ (2 * conjExp p)))⁻¹ =
                  (Real.sqrt x * α)⁻¹ * ∫ u in (0 : ℝ)..α,
                    (Real.sqrt ((1 - (u / α) ^ 2) + s * (1 - (u / α) ^ (2 * conjExp p))))⁻¹ := by
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun u hu => ?_
                rw [Set.uIcc_of_le hα_pos.le] at hu
                rw [hG_eq u hu.1, Real.sqrt_mul (by positivity),
                    show Real.sqrt (x * α ^ 2) = Real.sqrt x * α by rw [Real.sqrt_mul hpos.le, Real.sqrt_sq hα_pos.le], mul_inv]
              rw [hcongr, hcov_per α (fun t => (1 - t ^ 2) + s * (1 - t ^ (2 * conjExp p))) hα_pos]
              change (Real.sqrt x * α)⁻¹ * (α * V1 p x α) = _
              rw [hα_spec.2]; field_simp [hα_pos.ne', (Real.sqrt_pos.mpr hpos).ne', hm_pos.ne'])
        have hsup := sSup_abs_eq_of_peak hm hy_bd hy_peak
        refine ⟨y, z, hy_c, hz_c, hy0, hz0, hanti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro t; exact ⟨(hODE t).1, by simpa only [heps, neg_one_mul, x, show ∀ u : ℝ, q₀ + u - eigenvalue = u - (eigenvalue - q₀) by intro; ring] using (hODE t).2⟩
        · exact hmemLp_of_cont _ (continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith))))
        · refine isNthDirichletEigenvalue_of_antiperiodic hm
            ((continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith)))).intervalIntegrable 0 1)
            hy_c hz_c hy0 hz0 hy_pos hanti fun t => ⟨(hODE t).1, by simpa only [heps, neg_one_mul, x, show ∀ u : ℝ, q₀ + u - eigenvalue = u - (eigenvalue - q₀) by intro; ring] using (hODE t).2⟩
        · have hsub : (fun t => q₀ + epsSign m x * |y t| ^ (2 * conjExp p - 2)) - (fun _ => q₀) =
              fun t => (-1) * |y t| ^ (2 * conjExp p - 2) := by ext t; simp [heps]
          rw [hsub, hnorm_eq (fun t => (-1) * |y t| ^ (2 * conjExp p - 2)) (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith))), hLp_eq]
          unfold errZ; rw [if_neg hgt, if_neg heq, if_pos hpos, dif_pos hex]
          congr 1
          have hcongr : ∫ u in (0 : ℝ)..α, u ^ (2 * conjExp p) /
                Real.sqrt ((x * α ^ 2 - (-1) / conjExp p * α ^ (2 * conjExp p)) - x * u ^ 2 + (-1) / conjExp p * u ^ (2 * conjExp p)) =
              (Real.sqrt x * α)⁻¹ * ∫ u in (0 : ℝ)..α, u ^ (2 * conjExp p) /
                Real.sqrt ((1 - (u / α) ^ 2) + s * (1 - (u / α) ^ (2 * conjExp p))) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le hα_pos.le] at hu
            rw [hG_eq u hu.1, Real.sqrt_mul (by positivity),
                show Real.sqrt (x * α ^ 2) = Real.sqrt x * α by rw [Real.sqrt_mul hpos.le, Real.sqrt_sq hα_pos.le]]
            ring
          rw [hcongr, hcov_err α (fun t => (1 - t ^ 2) + s * (1 - t ^ (2 * conjExp p))) hα_pos]; unfold U1
          have hαp : α ^ (2 * conjExp p + 1) = α ^ (2 * conjExp p) * α := by rw [Real.rpow_add hα_pos, Real.rpow_one]
          have hxp : x ^ (p - 1 / 2) * x ^ (-p) = (Real.sqrt x)⁻¹ := by
            rw [← Real.rpow_add hpos, show p - 1 / 2 + -p = -(1 / 2) by ring, Real.rpow_neg hpos.le, Real.sqrt_eq_rpow]
          change 2 * (m : ℝ) * ((Real.sqrt x * α)⁻¹ * (α ^ (2 * conjExp p + 1) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * conjExp p))))) =
            2 * (m : ℝ) * x ^ (p - 1 / 2) * (α ^ (2 * conjExp p) * x ^ (-p) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * conjExp p))))
          rw [hαp, show 2 * (m : ℝ) * x ^ (p - 1 / 2) * (α ^ (2 * conjExp p) * x ^ (-p) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * conjExp p)))) =
              2 * (m : ℝ) * α ^ (2 * conjExp p) * (x ^ (p - 1 / 2) * x ^ (-p)) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt ((1 - t ^ 2) + s * (1 - t ^ (2 * conjExp p))) by ring, hxp]
          field_simp [hα_pos.ne', (Real.sqrt_pos.mpr hpos).ne']
        · intro h; linarith
        · intro _ _; rw [hsup]; exact hα_spec.2
        · intro h0; linarith
        · intro hlt; linarith
      · by_cases hx0 : x = 0
        · -- Regime 4: x = 0, eps = -1, closed form α = (2 m √q I0 p)^(p - 1)!
          have heps : epsSign m x = -1 := by unfold epsSign; rw [if_neg hgt, if_neg heq]
          have hI0_pos : 0 < I0 p := by
            have hint : IntervalIntegrable (fun t : ℝ => (Real.sqrt (1 - t ^ (2 * conjExp p)))⁻¹) volume 0 1 := by
              refine intervalIntegrable_inv_sqrt_one_sub.mono_fun' ?_ ?_
              · have hc : ContinuousOn (fun t : ℝ => 1 - t ^ (2 * conjExp p)) (Set.Icc 0 1) :=
                  continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))
                exact (hc.aestronglyMeasurable measurableSet_Icc |>.aemeasurable.mono_set
                  (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self)).sqrt.inv.aestronglyMeasurable
              · filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ 1 by rw [ae_iff]; simp)] with t ht hne
                rw [Set.uIoc_of_le (by norm_num)] at ht
                have ht_lt : t < 1 := lt_of_le_of_ne ht.2 hne
                have hpow_le : t ^ (2 * conjExp p) ≤ t := by
                  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht.1 ht_lt.le (by linarith : (1 : ℝ) ≤ 2 * conjExp p)
                rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
                exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (hint.mono_set (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by norm_num)))
              (hint.mono_set (by rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (by norm_num) le_rfl))
            have hl : 0 < ∫ t in (0 : ℝ)..(1 / 2), (Real.sqrt (1 - t ^ (2 * conjExp p)))⁻¹ :=
              intervalIntegral.integral_pos (by norm_num)
                ((continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))).sqrt.inv₀ fun t ht =>
                  (Real.sqrt_pos.mpr (by
                    have := Real.rpow_lt_one ht.1 (by linarith [ht.2]) (by linarith : 0 < 2 * conjExp p)
                    dsimp only [Pi.sub_apply, id_eq]; linarith)).ne')
                (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
                ⟨0, ⟨le_rfl, by norm_num⟩, by rw [Real.zero_rpow (by linarith)]; norm_num⟩
            have hr : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, (Real.sqrt (1 - t ^ (2 * conjExp p)))⁻¹ :=
              intervalIntegral.integral_nonneg (by norm_num) fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
            unfold I0; linarith
          let α := (2 * (m : ℝ) * Real.sqrt (conjExp p) * I0 p) ^ (p - 1)
          have hα_pos : 0 < α := Real.rpow_pos_of_pos (by positivity) _
          have hG_eq : ∀ u : ℝ, 0 ≤ u →
              (0 * α ^ 2 - (-1) / conjExp p * α ^ (2 * conjExp p)) - 0 * u ^ 2 + (-1) / conjExp p * u ^ (2 * conjExp p) =
              α ^ (2 * conjExp p) / conjExp p * (1 - (u / α) ^ (2 * conjExp p)) := fun u hu => by
            rw [Real.div_rpow hu hα_pos.le]; field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hα_pos (2 * conjExp p)).ne']; ring
          have hα_qm1 : α ^ (conjExp p - 1) = 2 * (m : ℝ) * Real.sqrt (conjExp p) * I0 p := by
            dsimp [α]; rw [← Real.rpow_mul (by positivity)]
            have : (p - 1) * (conjExp p - 1) = 1 := by unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith]; ring
            rw [this, Real.rpow_one]
          have hα_qp1 : α ^ (conjExp p + 1) = (2 * (m : ℝ) * Real.sqrt (conjExp p) * I0 p) ^ (2 * p - 1) := by
            dsimp [α]; rw [← Real.rpow_mul (by positivity)]
            have : (p - 1) * (conjExp p + 1) = 2 * p - 1 := by unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith]; ring
            rw [this]
          obtain ⟨y, z, hy_c, hz_c, hy0, hz0, hy_pos, hanti, hODE, hy_bd, hy_peak, _, _, hLp_eq⟩ :=
            phase_portrait_sol (eps := -1) (x := 0) (a := α) hp hm hα_pos (by norm_num)
              (fun u hu => by
                rw [hG_eq u hu.1]
                have := Real.rpow_lt_one (div_nonneg hu.1 hα_pos.le) ((div_lt_one hα_pos).mpr hu.2) (by linarith : 0 < 2 * conjExp p)
                exact mul_pos (by positivity) (by linarith))
              ⟨α ^ (2 * conjExp p - 1) / conjExp p, by positivity, fun u hu => by
                rw [hG_eq u hu.1]
                have h1 : 1 - u / α ≤ 1 - (u / α) ^ (2 * conjExp p) := by
                  rcases eq_or_lt_of_le hu.1 with h0 | hpos'
                  · simp [← h0, Real.zero_rpow (by linarith : 2 * conjExp p ≠ 0)]
                  · have := Real.rpow_le_rpow_of_exponent_ge (div_pos hpos' hα_pos) ((div_le_one hα_pos).mpr hu.2)
                      (by linarith : (1 : ℝ) ≤ 2 * conjExp p)
                    rw [Real.rpow_one] at this; linarith
                have heq_fac : α ^ (2 * conjExp p) / conjExp p * (1 - u / α) = α ^ (2 * conjExp p - 1) / conjExp p * (α - u) := by
                  rw [show 2 * conjExp p = (2 * conjExp p - 1) + 1 by ring, Real.rpow_add hα_pos, Real.rpow_one]
                  field_simp [hα_pos.ne', hq_pos.ne']; ring
                calc α ^ (2 * conjExp p - 1) / conjExp p * (α - u)
                    = α ^ (2 * conjExp p) / conjExp p * (1 - u / α) := heq_fac.symm
                  _ ≤ α ^ (2 * conjExp p) / conjExp p * (1 - (u / α) ^ (2 * conjExp p)) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)⟩
              (by
                have hsq_eq : Real.sqrt (α ^ (2 * conjExp p) / conjExp p) = α ^ (conjExp p) / Real.sqrt (conjExp p) := by
                  rw [Real.sqrt_div (by positivity), show α ^ (2 * conjExp p) = (α ^ conjExp p) ^ 2 by
                    rw [← Real.rpow_natCast (α ^ conjExp p) 2, Nat.cast_ofNat, ← Real.rpow_mul hα_pos.le]; ring_nf,
                    Real.sqrt_sq (Real.rpow_nonneg hα_pos.le _)]
                have hcongr : ∫ u in (0 : ℝ)..α,
                    (Real.sqrt ((0 * α ^ 2 - (-1) / conjExp p * α ^ (2 * conjExp p)) - 0 * u ^ 2 + (-1) / conjExp p * u ^ (2 * conjExp p)))⁻¹ =
                    (Real.sqrt (conjExp p) / α ^ conjExp p) * ∫ u in (0 : ℝ)..α, (Real.sqrt (1 - (u / α) ^ (2 * conjExp p)))⁻¹ := by
                  rw [← intervalIntegral.integral_const_mul]
                  refine intervalIntegral.integral_congr fun u hu => ?_
                  rw [Set.uIcc_of_le hα_pos.le] at hu
                  rw [hG_eq u hu.1, Real.sqrt_mul (by positivity), hsq_eq, mul_inv, inv_div]
                rw [hcongr, hcov_per α (fun t => 1 - t ^ (2 * conjExp p)) hα_pos]
                change (Real.sqrt (conjExp p) / α ^ conjExp p) * (α * I0 p) = _
                have hdiv : α / α ^ conjExp p = (α ^ (conjExp p - 1))⁻¹ := by
                  rw [Real.rpow_sub hα_pos, Real.rpow_one, inv_div]
                rw [show (Real.sqrt (conjExp p) / α ^ conjExp p) * (α * I0 p) =
                    Real.sqrt (conjExp p) * I0 p * (α / α ^ conjExp p) by ring, hdiv, hα_qm1]
                field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hq_pos).ne', hI0_pos.ne'])
          have hsup := sSup_abs_eq_of_peak hm hy_bd hy_peak
          refine ⟨y, z, hy_c, hz_c, hy0, hz0, hanti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro t; refine ⟨(hODE t).1, ?_⟩
            have h := (hODE t).2
            have hq_eq : q₀ = eigenvalue := by dsimp [x] at hx0; linarith
            have hcongr : ∫ s in (0 : ℝ)..t, (q₀ + epsSign m x * |y s| ^ (2 * conjExp p - 2) - eigenvalue) * y s =
                ∫ s in (0 : ℝ)..t, ((-1) * |y s| ^ (2 * conjExp p - 2) - 0) * y s :=
              intervalIntegral.integral_congr fun s _ => by rw [heps, hq_eq]; ring
            rw [hcongr]; exact h
          · exact hmemLp_of_cont _ (continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith))))
          · refine isNthDirichletEigenvalue_of_antiperiodic hm
              ((continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith)))).intervalIntegrable 0 1)
              hy_c hz_c hy0 hz0 hy_pos hanti fun t => ⟨(hODE t).1, ?_⟩
            have h := (hODE t).2
            have hq_eq : q₀ = eigenvalue := by dsimp [x] at hx0; linarith
            have hcongr : ∫ s in (0 : ℝ)..t, (q₀ + epsSign m x * |y s| ^ (2 * conjExp p - 2) - eigenvalue) * y s =
                ∫ s in (0 : ℝ)..t, ((-1) * |y s| ^ (2 * conjExp p - 2) - 0) * y s :=
              intervalIntegral.integral_congr fun s _ => by rw [heps, hq_eq]; ring
            rw [hcongr]; exact h
          · have hsub : (fun t => q₀ + epsSign m x * |y t| ^ (2 * conjExp p - 2)) - (fun _ => q₀) =
                fun t => (-1) * |y t| ^ (2 * conjExp p - 2) := by ext t; simp [heps]
            rw [hsub, hnorm_eq (fun t => (-1) * |y t| ^ (2 * conjExp p - 2)) (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith))), hLp_eq]
            unfold errZ; rw [if_neg hgt, if_neg heq, if_neg hpos, if_pos hx0]
            congr 1
            have hsq_eq : Real.sqrt (α ^ (2 * conjExp p) / conjExp p) = α ^ (conjExp p) / Real.sqrt (conjExp p) := by
              rw [Real.sqrt_div (by positivity), show α ^ (2 * conjExp p) = (α ^ conjExp p) ^ 2 by
                rw [← Real.rpow_natCast (α ^ conjExp p) 2, Nat.cast_ofNat, ← Real.rpow_mul hα_pos.le]; ring_nf,
                Real.sqrt_sq (Real.rpow_nonneg hα_pos.le _)]
            have hcongr : ∫ u in (0 : ℝ)..α, u ^ (2 * conjExp p) /
                  Real.sqrt ((0 * α ^ 2 - (-1) / conjExp p * α ^ (2 * conjExp p)) - 0 * u ^ 2 + (-1) / conjExp p * u ^ (2 * conjExp p)) =
                (Real.sqrt (conjExp p) / α ^ conjExp p) * ∫ u in (0 : ℝ)..α, u ^ (2 * conjExp p) / Real.sqrt (1 - (u / α) ^ (2 * conjExp p)) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun u hu => ?_
              rw [Set.uIcc_of_le hα_pos.le] at hu
              rw [hG_eq u hu.1, Real.sqrt_mul (by positivity), hsq_eq]
              field_simp [(Real.sqrt_pos.mpr hq_pos).ne', (Real.rpow_pos_of_pos hα_pos _).ne']
            rw [hcongr, hcov_err α (fun t => 1 - t ^ (2 * conjExp p)) hα_pos]
            change 2 * (m : ℝ) * ((Real.sqrt (conjExp p) / α ^ conjExp p) * (α ^ (2 * conjExp p + 1) * I1 p)) = _
            have hdiv : α ^ (2 * conjExp p + 1) / α ^ conjExp p = α ^ (conjExp p + 1) := by
              rw [← Real.rpow_sub hα_pos]; congr 1; ring
            rw [show 2 * (m : ℝ) * ((Real.sqrt (conjExp p) / α ^ conjExp p) * (α ^ (2 * conjExp p + 1) * I1 p)) =
                2 * (m : ℝ) * Real.sqrt (conjExp p) * (α ^ (2 * conjExp p + 1) / α ^ conjExp p) * I1 p by ring,
                hdiv, hα_qp1, Real.mul_rpow (by positivity) hI0_pos.le]
            have hpow_tot : 2 * (m : ℝ) * Real.sqrt (conjExp p) * (2 * (m : ℝ) * Real.sqrt (conjExp p)) ^ (2 * p - 1) =
                (4 * (m : ℝ) ^ 2 * conjExp p) ^ p := by
              calc 2 * (m : ℝ) * Real.sqrt (conjExp p) * (2 * (m : ℝ) * Real.sqrt (conjExp p)) ^ (2 * p - 1)
                  = (2 * (m : ℝ) * Real.sqrt (conjExp p)) ^ (1 : ℝ) * (2 * (m : ℝ) * Real.sqrt (conjExp p)) ^ (2 * p - 1) := by rw [Real.rpow_one]
                _ = (2 * (m : ℝ) * Real.sqrt (conjExp p)) ^ (2 * p) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
                _ = ((2 * (m : ℝ) * Real.sqrt (conjExp p)) ^ 2) ^ p := by
                    rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (by positivity)]
                _ = (4 * (m : ℝ) ^ 2 * conjExp p) ^ p := by congr 1; rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]; ring
            calc 2 * (m : ℝ) * Real.sqrt (conjExp p) * ((2 * (m : ℝ) * Real.sqrt (conjExp p)) ^ (2 * p - 1) * I0 p ^ (2 * p - 1)) * I1 p
                = (2 * (m : ℝ) * Real.sqrt (conjExp p) * (2 * (m : ℝ) * Real.sqrt (conjExp p)) ^ (2 * p - 1)) * I0 p ^ (2 * p - 1) * I1 p := by ring
              _ = (4 * (m : ℝ) ^ 2 * conjExp p) ^ p * I0 p ^ (2 * p - 1) * I1 p := by rw [hpow_tot]
          · intro h; linarith
          · intro h _; linarith
          · intro _; exact hsup
          · intro h; linarith
        · -- Regime 5: x < 0, d = -x > 0, eps = -1, V3!
          have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx0
          have heps : epsSign m x = -1 := by unfold epsSign; rw [if_neg hgt, if_neg heq]
          set d := -x
          have hd_pos : 0 < d := by dsimp [d]; linarith
          have hex := (V3_existsUnique hp hm_pos hd_pos).exists
          let α := Classical.choose hex
          have hα_spec := Classical.choose_spec hex
          change α ∈ Set.Ioi ((conjExp p * d) ^ ((p - 1) / 2)) ∧ V3 p d α = Real.sqrt d / (2 * (m : ℝ)) at hα_spec
          have hα_pos : 0 < α := lt_trans (Real.rpow_pos_of_pos (by positivity) _) hα_spec.1
          let ν := α ^ (2 * conjExp p - 2) / (conjExp p * d)
          have hν_gt1 : 1 < ν := by
            dsimp [ν]; rw [one_lt_div (by positivity)]
            calc conjExp p * d = ((conjExp p * d) ^ ((p - 1) / 2)) ^ (2 * conjExp p - 2) := by
                  rw [← Real.rpow_mul (by positivity), two_conjExp_sub_two hp,
                      show ((p - 1) / 2) * (2 / (p - 1)) = 1 by field_simp [show p - 1 ≠ 0 by linarith], Real.rpow_one]
              _ < α ^ (2 * conjExp p - 2) := Real.rpow_lt_rpow (by positivity) hα_spec.1 (by rw [two_conjExp_sub_two hp]; positivity)
          have hG_eq : ∀ u : ℝ, 0 ≤ u →
              (x * α ^ 2 - (-1) / conjExp p * α ^ (2 * conjExp p)) - x * u ^ 2 + (-1) / conjExp p * u ^ (2 * conjExp p) =
              d * α ^ 2 * (ν * (1 - (u / α) ^ (2 * conjExp p)) - (1 - (u / α) ^ 2)) := fun u hu => by
            dsimp [ν, d]
            have hα_pow : α ^ (2 * conjExp p) = α ^ (2 * conjExp p - 2) * α ^ 2 := by
              conv_lhs => rw [show 2 * conjExp p = (2 * conjExp p - 2) + 2 by ring]
              rw [Real.rpow_add hα_pos,
                  show α ^ (2 : ℝ) = α ^ 2 by norm_cast]
            rw [Real.div_rpow hu hα_pos.le, hα_pow]
            have hα2m2_ne : α ^ (2 * conjExp p - 2) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
            field_simp [hq_pos.ne', hd_pos.ne', hα_pos.ne', hα2m2_ne]
            ring
          obtain ⟨y, z, hy_c, hz_c, hy0, hz0, hy_pos, hanti, hODE, hy_bd, hy_peak, _, _, hLp_eq⟩ :=
            phase_portrait_sol (eps := -1) (x := x) (a := α) hp hm hα_pos (by norm_num)
              (fun u hu => by
                rw [hG_eq u hu.1]
                exact mul_pos (by positivity) (rad_pos_V3 hq hν_gt1 (div_nonneg hu.1 hα_pos.le) ((div_lt_one hα_pos).mpr hu.2)).1)
              ⟨d * α * (ν - 1), mul_pos (by positivity) (by linarith), fun u hu => by
                rw [hG_eq u hu.1]
                rcases eq_or_lt_of_le hu.2 with rfl | hlt
                · simp [div_self hα_pos.ne']
                · have hlb := (rad_pos_V3 hq hν_gt1 (div_nonneg hu.1 hα_pos.le) ((div_lt_one hα_pos).mpr hlt)).2
                  have heq_fac : d * α ^ 2 * ((ν - 1) * (1 - u / α)) = d * α * (ν - 1) * (α - u) := by
                    field_simp [hα_pos.ne']
                  calc d * α * (ν - 1) * (α - u)
                      = d * α ^ 2 * ((ν - 1) * (1 - u / α)) := heq_fac.symm
                    _ ≤ d * α ^ 2 * (ν * (1 - (u / α) ^ (2 * conjExp p)) - (1 - (u / α) ^ 2)) :=
                        mul_le_mul_of_nonneg_left hlb (by positivity)⟩
              (by
                have hcongr : ∫ u in (0 : ℝ)..α,
                    (Real.sqrt ((x * α ^ 2 - (-1) / conjExp p * α ^ (2 * conjExp p)) - x * u ^ 2 + (-1) / conjExp p * u ^ (2 * conjExp p)))⁻¹ =
                    (Real.sqrt d * α)⁻¹ * ∫ u in (0 : ℝ)..α,
                      (Real.sqrt (ν * (1 - (u / α) ^ (2 * conjExp p)) - (1 - (u / α) ^ 2)))⁻¹ := by
                  rw [← intervalIntegral.integral_const_mul]
                  refine intervalIntegral.integral_congr fun u hu => ?_
                  rw [Set.uIcc_of_le hα_pos.le] at hu
                  rw [hG_eq u hu.1, Real.sqrt_mul (by positivity),
                      show Real.sqrt (d * α ^ 2) = Real.sqrt d * α by rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hα_pos.le], mul_inv]
                rw [hcongr, hcov_per α (fun t => ν * (1 - t ^ (2 * conjExp p)) - (1 - t ^ 2)) hα_pos]
                change (Real.sqrt d * α)⁻¹ * (α * V3 p d α) = _
                rw [hα_spec.2]; field_simp [hα_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne', hm_pos.ne'])
          have hsup := sSup_abs_eq_of_peak hm hy_bd hy_peak
          refine ⟨y, z, hy_c, hz_c, hy0, hz0, hanti, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro t; exact ⟨(hODE t).1, by simpa only [heps, neg_one_mul, x, show ∀ u : ℝ, q₀ + u - eigenvalue = u - (eigenvalue - q₀) by intro; ring] using (hODE t).2⟩
          · exact hmemLp_of_cont _ (continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith))))
          · refine isNthDirichletEigenvalue_of_antiperiodic hm
              ((continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith)))).intervalIntegrable 0 1)
              hy_c hz_c hy0 hz0 hy_pos hanti fun t => ⟨(hODE t).1, by simpa only [heps, neg_one_mul, x, show ∀ u : ℝ, q₀ + u - eigenvalue = u - (eigenvalue - q₀) by intro; ring] using (hODE t).2⟩
          · have hsub : (fun t => q₀ + epsSign m x * |y t| ^ (2 * conjExp p - 2)) - (fun _ => q₀) =
                fun t => (-1) * |y t| ^ (2 * conjExp p - 2) := by ext t; simp [heps]
            rw [hsub, hnorm_eq (fun t => (-1) * |y t| ^ (2 * conjExp p - 2)) (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith))), hLp_eq]
            unfold errZ; rw [if_neg hgt, if_neg heq, if_neg hpos, if_neg hx0]
            simp only [show -x = d from rfl]
            rw [dif_pos hex]
            congr 1
            have hcongr : ∫ u in (0 : ℝ)..α, u ^ (2 * conjExp p) /
                  Real.sqrt ((x * α ^ 2 - (-1) / conjExp p * α ^ (2 * conjExp p)) - x * u ^ 2 + (-1) / conjExp p * u ^ (2 * conjExp p)) =
                (Real.sqrt d * α)⁻¹ * ∫ u in (0 : ℝ)..α, u ^ (2 * conjExp p) /
                  Real.sqrt (ν * (1 - (u / α) ^ (2 * conjExp p)) - (1 - (u / α) ^ 2)) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun u hu => ?_
              rw [Set.uIcc_of_le hα_pos.le] at hu
              rw [hG_eq u hu.1, Real.sqrt_mul (by positivity),
                  show Real.sqrt (d * α ^ 2) = Real.sqrt d * α by rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hα_pos.le]]
              ring
            rw [hcongr, hcov_err α (fun t => ν * (1 - t ^ (2 * conjExp p)) - (1 - t ^ 2)) hα_pos]; unfold U3
            have hαp : α ^ (2 * conjExp p + 1) = α ^ (2 * conjExp p) * α := by rw [Real.rpow_add hα_pos, Real.rpow_one]
            have hdp : d ^ (p - 1 / 2) * d ^ (-p) = (Real.sqrt d)⁻¹ := by
              rw [← Real.rpow_add hd_pos, show p - 1 / 2 + -p = -(1 / 2) by ring, Real.rpow_neg hd_pos.le, Real.sqrt_eq_rpow]
            change 2 * (m : ℝ) * ((Real.sqrt d * α)⁻¹ * (α ^ (2 * conjExp p + 1) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt (ν * (1 - t ^ (2 * conjExp p)) - (1 - t ^ 2)))) =
              2 * (m : ℝ) * d ^ (p - 1 / 2) * (α ^ (2 * conjExp p) * d ^ (-p) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt (ν * (1 - t ^ (2 * conjExp p)) - (1 - t ^ 2)))
            rw [hαp, show 2 * (m : ℝ) * d ^ (p - 1 / 2) * (α ^ (2 * conjExp p) * d ^ (-p) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt (ν * (1 - t ^ (2 * conjExp p)) - (1 - t ^ 2))) =
                2 * (m : ℝ) * α ^ (2 * conjExp p) * (d ^ (p - 1 / 2) * d ^ (-p)) * ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt (ν * (1 - t ^ (2 * conjExp p)) - (1 - t ^ 2)) by ring, hdp]
            field_simp [hα_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']
          · intro h; linarith
          · intro h _; linarith
          · intro h0; linarith
          · intro _; rw [hsup]; exact hα_spec.2


-- ============================================================
-- Part E: Global optimality & a.e. uniqueness for m = 1 (Conjunct 3)
-- ============================================================

-- Picone identity: if u, φ solve u' = v, v' = f_u * u, φ' = z, z' = f_φ * φ on [0,1]
-- with u 0 = u 1 = 0, u > 0 on (0,1), v 0 ≠ 0, v 1 ≠ 0, φ 0 = φ 1 = 0,
-- then ∫₀¹ (z² + f_u * φ²) ≥ 0, with equality implying φ = c * u, z = c * v!
private lemma picone_rayleigh {f_u f_φ u v φ z : ℝ → ℝ}
    (hfu : IntervalIntegrable f_u volume 0 1) (hfφ : IntervalIntegrable f_φ volume 0 1)
    (hu_c : ContinuousOn u (Set.Icc 0 1)) (hv_c : ContinuousOn v (Set.Icc 0 1))
    (hφ_c : ContinuousOn φ (Set.Icc 0 1)) (hz_c : ContinuousOn z (Set.Icc 0 1))
    (hu_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < u t)
    (hu1 : u 1 = 0) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0)
    (hu_ODE : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = ∫ s in (0 : ℝ)..t, v s ∧ v t = v 0 + ∫ s in (0 : ℝ)..t, f_u s * u s)
    (hφ_ODE : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = ∫ s in (0 : ℝ)..t, z s ∧ z t = z 0 + ∫ s in (0 : ℝ)..t, f_φ s * φ s) :
    0 ≤ ∫ t in (0 : ℝ)..1, (z t ^ 2 + f_u t * φ t ^ 2) ∧
    (∫ t in (0 : ℝ)..1, (z t ^ 2 + f_u t * φ t ^ 2) = 0 →
      ∃ c : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = c * u t ∧ z t = c * v t) := by
  have hu0 : u 0 = 0 := by simpa using (hu_ODE 0 ⟨le_rfl, by norm_num⟩).1
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 := by
    have := (hz_c.intervalIntegrable_of_Icc (by norm_num)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
    exact ac_congr_uIcc this fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact (hφ_ODE t ht).1.symm
  have hu_ac : AbsolutelyContinuousOnInterval u 0 1 := by
    have := (hv_c.intervalIntegrable_of_Icc (by norm_num)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
    exact ac_congr_uIcc this fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact (hu_ODE t ht).1.symm
  have hv_ac : AbsolutelyContinuousOnInterval v 0 1 := by
    have := (hfu.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hu_c)).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
    exact ac_congr_uIcc ((ac_const (v 0) 0 1).add this) fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact (hu_ODE t ht).2.symm
  have hstep : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∫ t in δ..(1 - δ), (z t - v t / u t * φ t) ^ 2 =
      (∫ t in δ..(1 - δ), (z t ^ 2 + f_u t * φ t ^ 2)) -
        (v (1 - δ) / u (1 - δ) * φ (1 - δ) ^ 2 - v δ / u δ * φ δ ^ 2) := by
    intro δ hδ_pos hδ_lt
    have hsub : Set.uIcc δ (1 - δ) ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc hδ_pos.le (by linarith)
    have hsub_c : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hu_inv_ac : AbsolutelyContinuousOnInterval (fun t => (u t)⁻¹) δ (1 - δ) := by
      obtain ⟨tm, htm, htm_min⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc δ (1 - δ)) ⟨δ, le_rfl, by linarith⟩
        (hu_c.mono (Set.Icc_subset_Icc hδ_pos.le (by linarith)))
      have hm_pos : 0 < u tm := hu_pos tm (hsub_c htm)
      have hlip : ∀ a b : ℝ, u tm ≤ a → u tm ≤ b → |a⁻¹ - b⁻¹| ≤ (u tm)⁻¹ ^ 2 * |a - b| := fun a b ha hb => by
        have hap : 0 < a := lt_of_lt_of_le hm_pos ha
        have hbp : 0 < b := lt_of_lt_of_le hm_pos hb
        rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp [hap.ne', hbp.ne'], abs_div, abs_sub_comm,
            abs_of_pos (mul_pos hap hbp)]
        have : u tm ^ 2 ≤ a * b := by nlinarith
        rw [inv_pow, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) this
      have hF := hu_ac.mono hsub
      rw [absolutelyContinuousOnInterval_iff] at hF ⊢
      intro ε hε
      obtain ⟨η, hη, hFη⟩ := hF (ε * u tm ^ 2) (mul_pos hε (sq_pos_of_pos hm_pos))
      refine ⟨η, hη, fun E hE hlen => ?_⟩
      have h1 : ∑ i ∈ Finset.range E.1, dist (u (E.2 i).1)⁻¹ (u (E.2 i).2)⁻¹ ≤
          (u tm)⁻¹ ^ 2 * ∑ i ∈ Finset.range E.1, dist (u (E.2 i).1) (u (E.2 i).2) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
        have hmem := hE.1 i hi; rw [Set.uIcc_of_le (by linarith)] at hmem
        simpa [Real.dist_eq] using hlip _ _ (htm_min hmem.1) (htm_min hmem.2)
      calc _ ≤ (u tm)⁻¹ ^ 2 * ∑ i ∈ Finset.range E.1, dist (u (E.2 i).1) (u (E.2 i).2) := h1
        _ < (u tm)⁻¹ ^ 2 * (ε * u tm ^ 2) := mul_lt_mul_of_pos_left (hFη E hE hlen) (by positivity)
        _ = ε := by field_simp [hm_pos.ne']
    have hw_ac : AbsolutelyContinuousOnInterval (fun t => v t * (u t)⁻¹) δ (1 - δ) :=
      (hv_ac.mono hsub).fun_mul hu_inv_ac
    have hφ2_ac : AbsolutelyContinuousOnInterval (fun t => φ t ^ 2) δ (1 - δ) := by
      simpa [sq] using (hφ_ac.mono hsub).fun_mul (hφ_ac.mono hsub)
    have hIBP := hw_ac.integral_deriv_mul_eq_sub hφ2_ac
    have hcongr : ∫ t in δ..(1 - δ), (deriv (fun s => v s * (u s)⁻¹) t * φ t ^ 2 +
          v t * (u t)⁻¹ * deriv (fun s => φ s ^ 2) t) =
        ∫ t in δ..(1 - δ), ((f_u t * φ t ^ 2 - (v t / u t) ^ 2 * φ t ^ 2) + 2 * (v t / u t) * φ t * z t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(hv_c.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral,
        (hfu.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hu_c)).ae_hasDerivAt_integral,
        (hz_c.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral]
        with t hdu hdv hdφ ht_mem
      rw [Set.uIoc_of_le (by linarith)] at ht_mem
      have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
      have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩
      have hue : HasDerivAt u (v t) t := (hdu ht_u 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; exact (hu_ODE s ⟨hs.1.le, hs.2.le⟩).1)
      have hve : HasDerivAt v (f_u t * u t) t := by
        have := (hasDerivAt_const t (v 0)).add (hdv ht_u 0 Set.left_mem_uIcc)
        rw [zero_add] at this
        exact this.congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; exact (hu_ODE s ⟨hs.1.le, hs.2.le⟩).2)
      have hφe : HasDerivAt φ (z t) t := (hdφ ht_u 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; exact (hφ_ODE s ⟨hs.1.le, hs.2.le⟩).1)
      have hne_u : u t ≠ 0 := (hu_pos t ht_ioo).ne'
      have hwd : HasDerivAt (fun s => v s * (u s)⁻¹) ((f_u t * u t) * (u t)⁻¹ + v t * (-(u t ^ 2)⁻¹ * v t)) t := by
        have := hve.mul (hue.inv hne_u)
        exact this.congr_deriv (by simp only [Pi.inv_apply]; field_simp [hne_u])
      have hφ2d : HasDerivAt (fun s => φ s ^ 2) (2 * φ t * z t) t := by
        have := hφe.mul hφe
        refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
      rw [hwd.deriv, hφ2d.deriv]; field_simp [hne_u]; ring
    have hsq_eq : ∀ t, (z t - v t / u t * φ t) ^ 2 =
        (z t ^ 2 + f_u t * φ t ^ 2) - ((f_u t * φ t ^ 2 - (v t / u t) ^ 2 * φ t ^ 2) + 2 * (v t / u t) * φ t * z t) := fun t => by ring
    simp_rw [hsq_eq]
    have h1 : ContinuousOn (fun t => v t / u t * φ t) (Set.Icc δ (1 - δ)) :=
      ((hv_c.mono (Set.Icc_subset_Icc hδ_pos.le (by linarith))).div
        (hu_c.mono (Set.Icc_subset_Icc hδ_pos.le (by linarith))) fun t ht => (hu_pos t (hsub_c ht)).ne').mul
        (hφ_c.mono (Set.Icc_subset_Icc hδ_pos.le (by linarith)))
    have hi_A : IntervalIntegrable (fun t => z t ^ 2 + f_u t * φ t ^ 2) volume δ (1 - δ) :=
      (((hz_c.mono (Set.Icc_subset_Icc hδ_pos.le (by linarith))).pow 2).intervalIntegrable_of_Icc (by linarith)).add
        ((hfu.mono_set hsub).mul_continuousOn (by rw [Set.uIcc_of_le (by linarith)]; exact (hφ_c.mono (Set.Icc_subset_Icc hδ_pos.le (by linarith))).pow 2))
    have hi_B : IntervalIntegrable (fun t => (f_u t * φ t ^ 2 - (v t / u t) ^ 2 * φ t ^ 2) + 2 * (v t / u t) * φ t * z t) volume δ (1 - δ) := by
      have hi_fuφ : IntervalIntegrable (fun t => f_u t * φ t ^ 2) volume δ (1 - δ) :=
        (hfu.mono_set hsub).mul_continuousOn (by rw [Set.uIcc_of_le (by linarith)]; exact (hφ_c.mono (Set.Icc_subset_Icc hδ_pos.le (by linarith))).pow 2)
      have hi_sq : IntervalIntegrable (fun t => (v t / u t) ^ 2 * φ t ^ 2) volume δ (1 - δ) :=
        ((h1.pow 2).intervalIntegrable_of_Icc (by linarith)).congr fun t _ => by dsimp; ring
      have hi_cr : IntervalIntegrable (fun t => 2 * (v t / u t) * φ t * z t) volume δ (1 - δ) :=
        (((h1.const_mul 2).mul (hz_c.mono (Set.Icc_subset_Icc hδ_pos.le (by linarith)))).intervalIntegrable_of_Icc (by linarith)).congr fun t _ => by dsimp; ring
      exact (hi_fuφ.sub hi_sq).add hi_cr
    rw [intervalIntegral.integral_sub hi_A hi_B, ← hcongr, hIBP]; simp [div_eq_mul_inv]
  -- Boundary terms vanish along δ_n = 1 / (n + 4) using MVT (u δ_n / δ_n = v ξ_n → v 0)!
  let δs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  have hδs_pos : ∀ n, 0 < δs n := fun n => by dsimp [δs]; positivity
  have hδs_lt : ∀ n, δs n < 1 / 2 := fun n => by
    dsimp [δs]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδs_lim : Tendsto δs atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1δs_lim : Tendsto (fun n => 1 - δs n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hδs_lim
  have havg_lim : ∀ (F g : ℝ → ℝ) (a : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → ContinuousOn g (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, F t - F a = ∫ s in a..t, g s) →
      ∀ ts : ℕ → ℝ, (∀ n, ts n ∈ Set.Icc (0 : ℝ) 1) → (∀ n, ts n ≠ a) → Tendsto ts atTop (𝓝 a) →
      Tendsto (fun n => (F (ts n) - F a) / (ts n - a)) atTop (𝓝 (g a)) := by
    intro F g a ha hg hF ts hts hne hlim
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hg.continuousWithinAt ha) (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim η hη_pos
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hts_d := hN n hn
    have hEq : (F (ts n) - F a) / (ts n - a) - g a = (∫ s in a..(ts n), (g s - g a)) / (ts n - a) := by
      have hi1 : IntervalIntegrable g volume a (ts n) := (hg.mono (Set.uIcc_subset_Icc ha (hts n))).intervalIntegrable
      rw [hF (ts n) (hts n), intervalIntegral.integral_sub hi1 intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, sub_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hne n))]
    rw [hEq, abs_div]
    rcases lt_or_gt_of_ne (hne n) with hlt | hgt
    · rw [intervalIntegral.integral_symm (ts n) a, abs_neg, abs_of_neg (sub_neg.mpr hlt), neg_sub]
      have hbd : ∀ s ∈ Set.Icc (ts n) a, |g s - g a| ≤ ε / 2 := fun s hs => by
        have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (hts n).1 hs.1, le_trans hs.2 ha.2⟩
        have hds : dist s a < η := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
          rw [Real.dist_eq, abs_of_neg (by linarith)] at hts_d; linarith [hs.1]
        exact (by simpa [Real.dist_eq] using hη hsm hds : |g s - g a| < ε / 2).le
      calc |∫ s in (ts n)..a, (g s - g a)| / (a - ts n)
          ≤ (∫ s in (ts n)..a, |g s - g a|) / (a - ts n) :=
            div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hlt.le) (by linarith)
        _ ≤ (∫ _ in (ts n)..a, (ε / 2)) / (a - ts n) :=
            div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hlt.le
              ((hg.sub continuousOn_const).abs.mono (Set.Icc_subset_Icc (hts n).1 ha.2) |>.intervalIntegrable_of_Icc hlt.le)
              intervalIntegrable_const hbd) (by linarith)
        _ = ε / 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hlt.ne')]
        _ < ε := by linarith
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      have hbd : ∀ s ∈ Set.Icc a (ts n), |g s - g a| ≤ ε / 2 := fun s hs => by
        have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha.1 hs.1, le_trans hs.2 (hts n).2⟩
        have hds : dist s a < η := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          rw [Real.dist_eq, abs_of_pos (by linarith)] at hts_d; linarith [hs.2]
        exact (by simpa [Real.dist_eq] using hη hsm hds : |g s - g a| < ε / 2).le
      calc |∫ s in a..(ts n), (g s - g a)| / (ts n - a)
          ≤ (∫ s in a..(ts n), |g s - g a|) / (ts n - a) :=
            div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hgt.le) (by linarith)
        _ ≤ (∫ _ in a..(ts n), (ε / 2)) / (ts n - a) :=
            div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hgt.le
              ((hg.sub continuousOn_const).abs.mono (Set.Icc_subset_Icc ha.1 (hts n).2) |>.intervalIntegrable_of_Icc hgt.le)
              intervalIntegrable_const hbd) (by linarith)
        _ = ε / 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hgt.ne')]
        _ < ε := by linarith
  have hF_u_0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t - u 0 = ∫ s in (0 : ℝ)..t, v s := fun t ht => by
    rw [hu0, sub_zero]; exact (hu_ODE t ht).1
  have hF_u_1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t - u 1 = ∫ s in (1 : ℝ)..t, v s := fun t ht => by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hv_c.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1)
      ((hv_c.mono (Set.Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht.2)
    have h0 := (hu_ODE 1 ⟨by norm_num, le_rfl⟩).1; rw [hu1] at h0
    have hsym : ∫ s in (1 : ℝ)..t, v s = -∫ s in t..1, v s := intervalIntegral.integral_symm t 1
    rw [hu1, sub_zero, hsym, (hu_ODE t ht).1]; linarith [hadj, h0]
  have hF_φ_0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t - φ 0 = ∫ s in (0 : ℝ)..t, z s := fun t ht => by
    rw [hφ0, sub_zero]; exact (hφ_ODE t ht).1
  have hF_φ_1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t - φ 1 = ∫ s in (1 : ℝ)..t, z s := fun t ht => by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hz_c.mono (Set.Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1)
      ((hz_c.mono (Set.Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht.2)
    have h0 := (hφ_ODE 1 ⟨by norm_num, le_rfl⟩).1; rw [hφ1] at h0
    have hsym : ∫ s in (1 : ℝ)..t, z s = -∫ s in t..1, z s := intervalIntegral.integral_symm t 1
    rw [hφ1, sub_zero, hsym, (hφ_ODE t ht).1]; linarith [hadj, h0]
  have hbd_0 : Tendsto (fun n => v (δs n) / u (δs n) * φ (δs n) ^ 2) atTop (𝓝 0) := by
    have h1 := havg_lim u v 0 ⟨le_rfl, by norm_num⟩ hv_c hF_u_0 δs (fun n => ⟨(hδs_pos n).le, by linarith [hδs_lt n]⟩) (fun n => (hδs_pos n).ne') hδs_lim
    have h2 := havg_lim φ z 0 ⟨le_rfl, by norm_num⟩ hz_c hF_φ_0 δs (fun n => ⟨(hδs_pos n).le, by linarith [hδs_lt n]⟩) (fun n => (hδs_pos n).ne') hδs_lim
    have hv_l : Tendsto (fun n => v (δs n)) atTop (𝓝 (v 0)) :=
      (hv_c.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδs_lim (Filter.Eventually.of_forall fun n => ⟨(hδs_pos n).le, by linarith [hδs_lt n]⟩))
    have hprod := (hv_l.div (by simpa [hu0] using h1) hv0).mul (((by simpa [hφ0] using h2 : Tendsto (fun n => φ (δs n) / δs n) atTop (𝓝 (z 0))).pow 2).mul hδs_lim)
    simpa using hprod.congr fun n => by
      dsimp only [Pi.div_apply]; have hne : δs n ≠ 0 := (hδs_pos n).ne'; field_simp [hne]
  have hbd_1 : Tendsto (fun n => v (1 - δs n) / u (1 - δs n) * φ (1 - δs n) ^ 2) atTop (𝓝 0) := by
    have h1 := havg_lim u v 1 ⟨by norm_num, le_rfl⟩ hv_c hF_u_1 (fun n => 1 - δs n)
      (fun n => ⟨by linarith [hδs_lt n], by linarith [hδs_pos n]⟩) (fun n => by linarith [hδs_pos n]) h1δs_lim
    have h2 := havg_lim φ z 1 ⟨by norm_num, le_rfl⟩ hz_c hF_φ_1 (fun n => 1 - δs n)
      (fun n => ⟨by linarith [hδs_lt n], by linarith [hδs_pos n]⟩) (fun n => by linarith [hδs_pos n]) h1δs_lim
    have hv_l : Tendsto (fun n => v (1 - δs n)) atTop (𝓝 (v 1)) :=
      (hv_c.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1δs_lim (Filter.Eventually.of_forall fun n => ⟨by linarith [hδs_lt n], by linarith [hδs_pos n]⟩))
    have hprod := (hv_l.div (by simpa [hu1] using h1) hv1).mul (((by simpa [hφ1] using h2 : Tendsto (fun n => φ (1 - δs n) / (1 - δs n - 1)) atTop (𝓝 (z 1))).pow 2).mul hδs_lim.neg)
    simpa using hprod.congr fun n => by
      dsimp only [Pi.div_apply]
      have hne : δs n ≠ 0 := (hδs_pos n).ne'
      have hsub : 1 - δs n - 1 = -δs n := by ring
      rw [hsub]; field_simp [hne]
  have hInt_lim : Tendsto (fun n => ∫ t in δs n..(1 - δs n), (z t ^ 2 + f_u t * φ t ^ 2)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, (z t ^ 2 + f_u t * φ t ^ 2))) := by
    have hi : IntervalIntegrable (fun t => z t ^ 2 + f_u t * φ t ^ 2) volume 0 1 :=
      ((hz_c.pow 2).intervalIntegrable_of_Icc (by norm_num)).add
        (hfu.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hφ_c.pow 2))
    have hFc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, (z s ^ 2 + f_u s * φ s ^ 2)) (Set.Icc 0 1) := by
      have := (hi.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).continuousOn
      rwa [Set.uIcc_of_le (by norm_num)] at this
    have hEq : (fun n => ∫ t in δs n..(1 - δs n), (z t ^ 2 + f_u t * φ t ^ 2)) =
        fun n => (∫ s in (0 : ℝ)..(1 - δs n), (z s ^ 2 + f_u s * φ s ^ 2)) -
                 (∫ s in (0 : ℝ)..δs n, (z s ^ 2 + f_u s * φ s ^ 2)) := by
      ext n
      have hsub1 : Set.uIcc 0 (δs n) ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le (hδs_pos n).le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by linarith [hδs_lt n])
      have hsub2 : Set.uIcc (δs n) (1 - δs n) ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le (by linarith [hδs_lt n]), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (hδs_pos n).le (by linarith [hδs_pos n])
      linarith [intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hsub1) (hi.mono_set hsub2)]
    rw [hEq]
    have h1 := (hFc.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1δs_lim (Filter.Eventually.of_forall fun n => ⟨by linarith [hδs_lt n], by linarith [hδs_pos n]⟩))
    have h2 := (hFc.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδs_lim (Filter.Eventually.of_forall fun n => ⟨(hδs_pos n).le, by linarith [hδs_lt n]⟩))
    simpa using h1.sub h2
  have hRHS_lim : Tendsto (fun n => (∫ t in δs n..(1 - δs n), (z t ^ 2 + f_u t * φ t ^ 2)) -
      (v (1 - δs n) / u (1 - δs n) * φ (1 - δs n) ^ 2 - v (δs n) / u (δs n) * φ (δs n) ^ 2)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, (z t ^ 2 + f_u t * φ t ^ 2))) := by
    simpa using hInt_lim.sub (hbd_1.sub hbd_0)
  have hsq_lim : Tendsto (fun n => ∫ t in δs n..(1 - δs n), (z t - v t / u t * φ t) ^ 2) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, (z t ^ 2 + f_u t * φ t ^ 2))) :=
    hRHS_lim.congr fun n => (hstep (δs n) (hδs_pos n) (hδs_lt n)).symm
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (z t ^ 2 + f_u t * φ t ^ 2) :=
    ge_of_tendsto hsq_lim (Filter.Eventually.of_forall fun n =>
      intervalIntegral.integral_nonneg (by linarith [hδs_lt n]) fun _ _ => sq_nonneg _)
  refine ⟨hnn, fun hzero => ?_⟩
  -- Equality implies ∫_δ^{1-δ} (z - (v/u) φ)² = 0 for all δ ∈ (0, 1/2), hence z = (v/u) φ on (0,1)!
  have hmono_sq : ∀ n, ∫ t in δs n..(1 - δs n), (z t - v t / u t * φ t) ^ 2 = 0 := by
    intro n
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg (by linarith [hδs_lt n]) fun _ _ => sq_nonneg _)
    have hge : ∀ k, n ≤ k → ∫ t in δs n..(1 - δs n), (z t - v t / u t * φ t) ^ 2 ≤
        ∫ t in δs k..(1 - δs k), (z t - v t / u t * φ t) ^ 2 := fun k hk => by
      have hδ_le : δs k ≤ δs n := one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hk])
      have hc : ContinuousOn (fun t => (z t - v t / u t * φ t) ^ 2) (Set.Icc (δs k) (1 - δs k)) :=
        ((hz_c.mono (Set.Icc_subset_Icc (hδs_pos k).le (by linarith [hδs_pos k]))).sub
          (((hv_c.mono (Set.Icc_subset_Icc (hδs_pos k).le (by linarith [hδs_pos k]))).div
            (hu_c.mono (Set.Icc_subset_Icc (hδs_pos k).le (by linarith [hδs_pos k])))
            fun t ht => (hu_pos t ⟨by linarith [hδs_pos k, ht.1], by linarith [hδs_pos k, ht.2]⟩).ne').mul
            (hφ_c.mono (Set.Icc_subset_Icc (hδs_pos k).le (by linarith [hδs_pos k]))))).pow 2
      exact intervalIntegral.integral_mono_interval hδ_le (by linarith [hδs_lt n]) (by linarith)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable_of_Icc (by linarith [hδs_lt k]))
    rw [← hzero]; exact ge_of_tendsto hsq_lim (eventually_ge_atTop n |>.mono hge)
  have hrel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, z t = v t / u t * φ t := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / min t (1 - t))
    have hδ_lt_min : δs n < min t (1 - t) := by
      dsimp [δs]; rw [div_lt_iff₀ (by positivity)]
      have hmp : 0 < min t (1 - t) := lt_min ht.1 (by linarith [ht.2])
      have := (div_lt_iff₀ hmp).mp hn; linarith
    have ht_mem : t ∈ Set.Icc (δs n) (1 - δs n) :=
      ⟨by linarith [le_trans hδ_lt_min.le (min_le_left t (1 - t))],
       by linarith [le_trans hδ_lt_min.le (min_le_right t (1 - t))]⟩
    by_contra hne
    have hc : ContinuousOn (fun s => (z s - v s / u s * φ s) ^ 2) (Set.Icc (δs n) (1 - δs n)) :=
      ((hz_c.mono (Set.Icc_subset_Icc (hδs_pos n).le (by linarith [hδs_pos n]))).sub
        (((hv_c.mono (Set.Icc_subset_Icc (hδs_pos n).le (by linarith [hδs_pos n]))).div
          (hu_c.mono (Set.Icc_subset_Icc (hδs_pos n).le (by linarith [hδs_pos n])))
          fun s hs => (hu_pos s ⟨by linarith [hδs_pos n, hs.1], by linarith [hδs_pos n, hs.2]⟩).ne').mul
          (hφ_c.mono (Set.Icc_subset_Icc (hδs_pos n).le (by linarith [hδs_pos n]))))).pow 2
    have hpos := intervalIntegral.integral_pos (by linarith [hδs_lt n]) hc (fun _ _ => sq_nonneg _)
      ⟨t, ht_mem, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
    linarith [hmono_sq n]
  have hq_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t / u t = φ (1 / 2) / u (1 / 2) := by
    have hderiv0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => φ s / u s) 0 t := by
      intro t ht
      have hdu : HasDerivAt u (v t) t :=
        (intervalIntegral.integral_hasDerivAt_right
          ((hv_c.mono (Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
          ⟨Set.Ioo 0 1, Ioo_mem_nhds ht.1 ht.2, (hv_c.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
          (hv_c.continuousAt (Icc_mem_nhds ht.1 ht.2))).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact (hu_ODE s ⟨hs.1.le, hs.2.le⟩).1)
      have hdφ : HasDerivAt φ (z t) t :=
        (intervalIntegral.integral_hasDerivAt_right
          ((hz_c.mono (Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
          ⟨Set.Ioo 0 1, Ioo_mem_nhds ht.1 ht.2, (hz_c.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
          (hz_c.continuousAt (Icc_mem_nhds ht.1 ht.2))).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact (hφ_ODE s ⟨hs.1.le, hs.2.le⟩).1)
      have hne_u : u t ≠ 0 := (hu_pos t ht).ne'
      have hqd := hdφ.div hdu hne_u
      have hv0' : (z t * u t - φ t * v t) / u t ^ 2 = 0 := by
        rw [hrel t ht]; field_simp [hne_u]; ring
      rwa [hv0'] at hqd
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hderiv0 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hderiv0 s hs).deriv) ht ⟨by norm_num, by norm_num⟩
  let c := φ (1 / 2) / u (1 / 2)
  have hφ_eq_ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t = c * u t := fun t ht => by
    have := hq_const t ht; rw [div_eq_iff (hu_pos t ht).ne'] at this; exact this
  have hz_eq_ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, z t = c * v t := fun t ht => by
    rw [hrel t ht, hφ_eq_ioo t ht]; field_simp [(hu_pos t ht).ne']
  refine ⟨c, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · constructor
    · rw [hφ0, hu0, mul_zero]
    · have := tendsto_nhds_unique
        ((hz_c.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδs_lim (Filter.Eventually.of_forall fun n => ⟨(hδs_pos n).le, by linarith [hδs_lt n]⟩)))
        ((tendsto_const_nhds.mul ((hv_c.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδs_lim (Filter.Eventually.of_forall fun n => ⟨(hδs_pos n).le, by linarith [hδs_lt n]⟩)))).congr
          fun n => (hz_eq_ioo (δs n) ⟨hδs_pos n, by linarith [hδs_lt n]⟩).symm)
      exact this
  · rcases eq_or_lt_of_le ht.2 with rfl | h1
    · constructor
      · rw [hφ1, hu1, mul_zero]
      · exact tendsto_nhds_unique
          ((hz_c.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1δs_lim (Filter.Eventually.of_forall fun n => ⟨by linarith [hδs_lt n], by linarith [hδs_pos n]⟩)))
          ((tendsto_const_nhds.mul ((hv_c.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1δs_lim (Filter.Eventually.of_forall fun n => ⟨by linarith [hδs_lt n], by linarith [hδs_pos n]⟩)))).congr
            fun n => (hz_eq_ioo (1 - δs n) ⟨by linarith [hδs_lt n], by linarith [hδs_pos n]⟩).symm)
    · exact ⟨hφ_eq_ioo t ⟨h0, h1⟩, hz_eq_ioo t ⟨h0, h1⟩⟩


-- Poincaré inequality for w ∈ H₀¹(0,1): π² ∫₀¹ w² ≤ ∫₀¹ (w')²
private lemma poincare_sin_pi {g : ℝ → ℝ}
    (hg : MemLp g 2 unitMeasure)
    (hw1 : ∫ s in (0 : ℝ)..1, g s = 0) :
    Real.pi ^ 2 * ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, g s) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, g t ^ 2 := by
  have := unitMeasure_isFinite
  have hg_int : IntervalIntegrable g volume 0 1 := memLp_one_intervalIntegrable (by norm_num) hg
  have hg2_int : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (hg).integrable_sq
  let w : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hw_ac : AbsolutelyContinuousOnInterval w 0 1 :=
    hg_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have hw_c : ContinuousOn w (Set.Icc 0 1) := by
    have := hw_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this
  have hw0 : w 0 = 0 := intervalIntegral.integral_same
  -- Cauchy-Schwarz bound: w(δ)² ≤ δ ∫₀^δ g² and w(1-δ)² ≤ δ ∫_{1-δ}^1 g²
  have hcs_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∫ s in a..b, g s) ^ 2 ≤ (b - a) * ∫ s in a..b, g s ^ 2 := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hsub : Set.uIcc a b ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc ha hb
      set c := (∫ s in a..b, g s) / (b - a)
      have hnn : 0 ≤ ∫ s in a..b, (g s - c) ^ 2 := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
      have hfn : (fun s => (g s - c) ^ 2) = fun s => (g s ^ 2 - 2 * c * g s) + c ^ 2 := by ext s; ring
      rw [hfn, intervalIntegral.integral_add ((hg2_int.mono_set hsub).sub ((hg_int.mono_set hsub).const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub (hg2_int.mono_set hsub) ((hg_int.mono_set hsub).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
      have hcm : c * (b - a) = ∫ s in a..b, g s := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
      nlinarith
  -- Picone identity on [δ, 1-δ] against u(t) = sin(π t)
  have hstep : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      0 ≤ (∫ t in δ..(1 - δ), (g t ^ 2 - Real.pi ^ 2 * w t ^ 2)) -
        ((Real.pi * Real.cos (Real.pi * (1 - δ)) / Real.sin (Real.pi * (1 - δ))) * w (1 - δ) ^ 2 -
         (Real.pi * Real.cos (Real.pi * δ) / Real.sin (Real.pi * δ)) * w δ ^ 2) := by
    intro δ hδ_pos hδ_lt
    have hsub : Set.uIcc δ (1 - δ) ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc hδ_pos.le (by linarith)
    let φ : ℝ → ℝ := fun t => Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t)
    have hsin_pos : ∀ t ∈ Set.Icc δ (1 - δ), 0 < Real.sin (Real.pi * t) := fun t ht =>
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])
    have hφ_deriv : ∀ t ∈ Set.Icc δ (1 - δ), HasDerivAt φ (-(Real.pi ^ 2) - φ t ^ 2) t := fun t ht => by
      have hsne : Real.sin (Real.pi * t) ≠ 0 := (hsin_pos t ht).ne'
      have h1 : HasDerivAt (fun s => Real.pi * Real.cos (Real.pi * s)) (-(Real.pi ^ 2) * Real.sin (Real.pi * t)) t := by
        have := ((hasDerivAt_id t).const_mul Real.pi).cos.const_mul Real.pi
        exact this.congr_deriv (by dsimp only [id_eq]; ring)
      have h2 : HasDerivAt (fun s => Real.sin (Real.pi * s)) (Real.pi * Real.cos (Real.pi * t)) t := by
        have := ((hasDerivAt_id t).const_mul Real.pi).sin
        exact this.congr_deriv (by dsimp only [id_eq]; ring)
      have hq := h1.div h2 hsne
      have hv : (-(Real.pi ^ 2) * Real.sin (Real.pi * t) * Real.sin (Real.pi * t) -
          Real.pi * Real.cos (Real.pi * t) * (Real.pi * Real.cos (Real.pi * t))) /
          Real.sin (Real.pi * t) ^ 2 = -(Real.pi ^ 2) - φ t ^ 2 := by
        dsimp [φ]; field_simp [hsne]
      exact hq.congr_deriv hv
    have hφ_c : ContinuousOn φ (Set.Icc δ (1 - δ)) := fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    have hφ_ac : AbsolutelyContinuousOnInterval φ δ (1 - δ) := by
      have hder_c : ContinuousOn (fun t => -(Real.pi ^ 2) - φ t ^ 2) (Set.Icc δ (1 - δ)) :=
        continuousOn_const.sub (hφ_c.pow 2)
      obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image hder_c.abs
      have hlip : LipschitzOnWith (Real.toNNReal (max L 0)) φ (Set.uIcc δ (1 - δ)) := by
        rw [Set.uIcc_of_le (by linarith)]
        refine (convex_Icc δ (1 - δ)).lipschitzOnWith_of_nnnorm_deriv_le
          (fun t ht => (hφ_deriv t ht).differentiableAt) fun t ht => ?_
        rw [(hφ_deriv t ht).deriv]
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ (le_max_right L 0)]
        exact (hL ⟨t, ht, rfl⟩).trans (le_max_left L 0)
      exact hlip.absolutelyContinuousOnInterval
    have hw2_ac : AbsolutelyContinuousOnInterval (fun t => w t ^ 2) δ (1 - δ) := by
      simpa [sq] using (hw_ac.mono hsub).fun_mul (hw_ac.mono hsub)
    have hIBP := hφ_ac.integral_deriv_mul_eq_sub hw2_ac
    have hcongr : ∫ t in δ..(1 - δ), (deriv φ t * w t ^ 2 + φ t * deriv (fun s => w s ^ 2) t) =
        ∫ t in δ..(1 - δ), ((-(Real.pi ^ 2) - φ t ^ 2) * w t ^ 2 + 2 * φ t * w t * g t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hg_int.ae_hasDerivAt_integral] with t hdt ht_mem
      rw [Set.uIoc_of_le (by linarith)] at ht_mem
      have ht_icc : t ∈ Set.Icc δ (1 - δ) := ⟨ht_mem.1.le, ht_mem.2⟩
      have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := hsub (by rw [Set.uIcc_of_le (by linarith)]; exact ht_icc)
      have hwd : HasDerivAt w (g t) t := hdt ht_u 0 Set.left_mem_uIcc
      have hw2d : HasDerivAt (fun s => w s ^ 2) (2 * w t * g t) t := by
        have := hwd.mul hwd
        exact (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
      rw [(hφ_deriv t ht_icc).deriv, hw2d.deriv]; ring
    have hsq_nn : 0 ≤ ∫ t in δ..(1 - δ), (g t - φ t * w t) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hφw_c : ContinuousOn (fun t => φ t * w t) (Set.Icc δ (1 - δ)) :=
      hφ_c.mul (hw_c.mono (Set.Icc_subset_Icc hδ_pos.le (by linarith)))
    have hφw_int : IntervalIntegrable (fun t => φ t * w t) volume δ (1 - δ) :=
      hφw_c.intervalIntegrable_of_Icc (by linarith)
    have hφw2_int : IntervalIntegrable (fun t => φ t ^ 2 * w t ^ 2) volume δ (1 - δ) :=
      ((hφw_c.pow 2).intervalIntegrable_of_Icc (by linarith)).congr fun t _ => by dsimp; ring
    have hgφw_int : IntervalIntegrable (fun t => 2 * φ t * w t * g t) volume δ (1 - δ) :=
      ((hg_int.mono_set hsub).mul_continuousOn (by rw [Set.uIcc_of_le (by linarith)]; exact hφw_c.const_mul 2)).congr fun t _ => by ring
    have hw2_int : IntervalIntegrable (fun t => Real.pi ^ 2 * w t ^ 2) volume δ (1 - δ) :=
      (((hw_c.mono (Set.Icc_subset_Icc hδ_pos.le (by linarith))).pow 2).const_mul _).intervalIntegrable_of_Icc (by linarith)
    have hB_int : IntervalIntegrable (fun t => (-(Real.pi ^ 2) - φ t ^ 2) * w t ^ 2 + 2 * φ t * w t * g t) volume δ (1 - δ) := by
      have h1 : (fun t => (-(Real.pi ^ 2) - φ t ^ 2) * w t ^ 2 + 2 * φ t * w t * g t) =
          fun t => (-(Real.pi ^ 2 * w t ^ 2) - φ t ^ 2 * w t ^ 2) + 2 * φ t * w t * g t := by ext t; ring
      rw [h1]; exact (hw2_int.neg.sub hφw2_int).add hgφw_int
    have hfn : (fun t => (g t - φ t * w t) ^ 2) =
        fun t => (g t ^ 2 - Real.pi ^ 2 * w t ^ 2) - ((-(Real.pi ^ 2) - φ t ^ 2) * w t ^ 2 + 2 * φ t * w t * g t) := by
      ext t; ring
    rw [hfn, intervalIntegral.integral_sub ((hg2_int.mono_set hsub).sub hw2_int) hB_int, ← hcongr, hIBP] at hsq_nn
    exact hsq_nn
  -- Bound boundary terms: |π cos(π δ) / sin(π δ)| * w(δ)² ≤ (π / 2) * ∫₀^δ g² → 0!
  -- Using sin(x) ≥ (2 / π) * x on [0, π/2] (Jordan's inequality: Real.mul_le_sin)!
  let δs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  have hδs_pos : ∀ n, 0 < δs n := fun n => by dsimp [δs]; positivity
  have hδs_lt : ∀ n, δs n < 1 / 2 := fun n => by
    dsimp [δs]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδs_lim : Tendsto δs atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1δs_lim : Tendsto (fun n => 1 - δs n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hδs_lim
  have hG2_c : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, g s ^ 2) (Set.Icc 0 1) := by
    have := (hg2_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).continuousOn
    rwa [Set.uIcc_of_le (by norm_num)] at this
  have hbd_le : ∀ n,
      (Real.pi * Real.cos (Real.pi * (1 - δs n)) / Real.sin (Real.pi * (1 - δs n))) * w (1 - δs n) ^ 2 -
      (Real.pi * Real.cos (Real.pi * δs n) / Real.sin (Real.pi * δs n)) * w (δs n) ^ 2 ≥
      -(Real.pi / 2) * ((∫ s in (0 : ℝ)..(δs n), g s ^ 2) + ∫ s in (1 - δs n)..1, g s ^ 2) := fun n => by
    have hδ0 : 0 ≤ Real.pi * δs n := by nlinarith [Real.pi_pos, hδs_pos n]
    have hδ1 : Real.pi * δs n ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hδs_lt n]
    have hsin_lb : 2 * δs n ≤ Real.sin (Real.pi * δs n) := by
      have := Real.mul_le_sin hδ0 hδ1
      have : 2 / Real.pi * (Real.pi * δs n) = 2 * δs n := by field_simp [Real.pi_pos.ne']
      linarith
    have hcot_bd : 0 ≤ Real.pi * Real.cos (Real.pi * δs n) / Real.sin (Real.pi * δs n) ∧
        Real.pi * Real.cos (Real.pi * δs n) / Real.sin (Real.pi * δs n) ≤ Real.pi / (2 * δs n) := by
      have hcp : 0 ≤ Real.cos (Real.pi * δs n) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hδ1⟩
      have hsp : 0 < Real.sin (Real.pi * δs n) := lt_of_lt_of_le (by linarith [hδs_pos n]) hsin_lb
      refine ⟨by positivity, ?_⟩
      have hcle : Real.cos (Real.pi * δs n) ≤ 1 := Real.cos_le_one _
      calc Real.pi * Real.cos (Real.pi * δs n) / Real.sin (Real.pi * δs n)
          ≤ Real.pi * 1 / Real.sin (Real.pi * δs n) := div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hsp.le
        _ ≤ Real.pi / (2 * δs n) := by rw [mul_one]; exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith [hδs_pos n]) hsin_lb
    have hsym_sin : Real.sin (Real.pi * (1 - δs n)) = Real.sin (Real.pi * δs n) := by
      rw [show Real.pi * (1 - δs n) = Real.pi - Real.pi * δs n by ring, Real.sin_pi_sub]
    have hsym_cos : Real.cos (Real.pi * (1 - δs n)) = -Real.cos (Real.pi * δs n) := by
      rw [show Real.pi * (1 - δs n) = Real.pi - Real.pi * δs n by ring, Real.cos_pi_sub]
    have hw_l : w (δs n) ^ 2 ≤ δs n * ∫ s in (0 : ℝ)..(δs n), g s ^ 2 := by
      simpa [w] using hcs_sub 0 (δs n) le_rfl (hδs_pos n).le (by linarith [hδs_lt n])
    have hw_r : w (1 - δs n) ^ 2 ≤ δs n * ∫ s in (1 - δs n)..1, g s ^ 2 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_int.mono_set (by rw [Set.uIcc_of_le (by linarith [hδs_lt n] : (0 : ℝ) ≤ 1 - δs n), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by linarith [hδs_pos n])))
        (hg_int.mono_set (by rw [Set.uIcc_of_le (by linarith [hδs_pos n] : 1 - δs n ≤ 1), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (by linarith [hδs_lt n]) le_rfl))
      have hweq : w (1 - δs n) = -(∫ s in (1 - δs n)..1, g s) := by dsimp [w]; linarith
      rw [hweq, neg_sq]
      simpa [show 1 - (1 - δs n) = δs n by ring] using hcs_sub (1 - δs n) 1 (by linarith [hδs_lt n]) (by linarith [hδs_pos n]) le_rfl
    have hsimp_r : (Real.pi / (2 * δs n)) * (δs n * ∫ s in (1 - δs n)..1, g s ^ 2) =
        (Real.pi / 2) * ∫ s in (1 - δs n)..1, g s ^ 2 := by field_simp [(hδs_pos n).ne']
    have hsimp_l : (Real.pi / (2 * δs n)) * (δs n * ∫ s in (0 : ℝ)..(δs n), g s ^ 2) =
        (Real.pi / 2) * ∫ s in (0 : ℝ)..(δs n), g s ^ 2 := by field_simp [(hδs_pos n).ne']
    rw [hsym_sin, hsym_cos]
    have hneg_eq : Real.pi * -Real.cos (Real.pi * δs n) / Real.sin (Real.pi * δs n) =
        -(Real.pi * Real.cos (Real.pi * δs n) / Real.sin (Real.pi * δs n)) := by ring
    rw [hneg_eq]
    nlinarith [sq_nonneg (w (δs n)), sq_nonneg (w (1 - δs n))]
  have hbd_lim : Tendsto (fun n => -(Real.pi / 2) * ((∫ s in (0 : ℝ)..(δs n), g s ^ 2) + ∫ s in (1 - δs n)..1, g s ^ 2))
      atTop (𝓝 0) := by
    have hl : Tendsto (fun n => ∫ s in (0 : ℝ)..(δs n), g s ^ 2) atTop (𝓝 0) := by
      have := (hG2_c.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδs_lim (Filter.Eventually.of_forall fun n => ⟨(hδs_pos n).le, by linarith [hδs_lt n]⟩))
      simpa only [Function.comp_def, intervalIntegral.integral_same] using this
    have hr : Tendsto (fun n => ∫ s in (1 - δs n)..1, g s ^ 2) atTop (𝓝 0) := by
      have hEq : (fun n => ∫ s in (1 - δs n)..1, g s ^ 2) =
          fun n => (∫ s in (0 : ℝ)..1, g s ^ 2) - (∫ s in (0 : ℝ)..(1 - δs n), g s ^ 2) := by
        ext n
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hg2_int.mono_set (by rw [Set.uIcc_of_le (by linarith [hδs_lt n] : (0 : ℝ) ≤ 1 - δs n), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by linarith [hδs_pos n])))
          (hg2_int.mono_set (by rw [Set.uIcc_of_le (by linarith [hδs_pos n] : 1 - δs n ≤ 1), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (by linarith [hδs_lt n]) le_rfl))
        linarith
      rw [hEq]
      have := (hG2_c.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1δs_lim (Filter.Eventually.of_forall fun n => ⟨by linarith [hδs_lt n], by linarith [hδs_pos n]⟩))
      have hsub_lim := (tendsto_const_nhds (x := ∫ s in (0 : ℝ)..1, g s ^ 2)).sub this
      rwa [sub_self] at hsub_lim
    simpa using (hl.add hr).const_mul (-(Real.pi / 2))
  have hInt_lim : Tendsto (fun n => ∫ t in δs n..(1 - δs n), (g t ^ 2 - Real.pi ^ 2 * w t ^ 2)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, (g t ^ 2 - Real.pi ^ 2 * w t ^ 2))) := by
    have hi : IntervalIntegrable (fun t => g t ^ 2 - Real.pi ^ 2 * w t ^ 2) volume 0 1 :=
      hg2_int.sub (((hw_c.pow 2).const_mul _).intervalIntegrable_of_Icc (by norm_num))
    have hFc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, (g s ^ 2 - Real.pi ^ 2 * w s ^ 2)) (Set.Icc 0 1) := by
      have := (hi.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).continuousOn
      rwa [Set.uIcc_of_le (by norm_num)] at this
    have hEq : (fun n => ∫ t in δs n..(1 - δs n), (g t ^ 2 - Real.pi ^ 2 * w t ^ 2)) =
        fun n => (∫ s in (0 : ℝ)..(1 - δs n), (g s ^ 2 - Real.pi ^ 2 * w s ^ 2)) -
                 (∫ s in (0 : ℝ)..δs n, (g s ^ 2 - Real.pi ^ 2 * w s ^ 2)) := by
      ext n
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (by rw [Set.uIcc_of_le (hδs_pos n).le, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by linarith [hδs_lt n])))
        (hi.mono_set (by rw [Set.uIcc_of_le (by linarith [hδs_lt n] : δs n ≤ 1 - δs n), Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (hδs_pos n).le (by linarith [hδs_pos n])))]
    rw [hEq]
    have h1 := (hFc.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1δs_lim (Filter.Eventually.of_forall fun n => ⟨by linarith [hδs_lt n], by linarith [hδs_pos n]⟩))
    have h2 := (hFc.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδs_lim (Filter.Eventually.of_forall fun n => ⟨(hδs_pos n).le, by linarith [hδs_lt n]⟩))
    simpa using h1.sub h2
  have hge0 : 0 ≤ ∫ t in (0 : ℝ)..1, (g t ^ 2 - Real.pi ^ 2 * w t ^ 2) :=
    ge_of_tendsto (by simpa using hInt_lim.sub hbd_lim) (Filter.Eventually.of_forall fun n => by
      linarith [hstep (δs n) (hδs_pos n) (hδs_lt n), hbd_le n])
  rw [intervalIntegral.integral_sub (f := fun t => g t ^ 2) (g := fun t => Real.pi ^ 2 * w t ^ 2) hg2_int (((hw_c.pow 2).const_mul _).intervalIntegrable_of_Icc (by norm_num)),
      intervalIntegral.integral_const_mul] at hge0
  linarith

-- Weighted AM-GM equality case: if u ≥ 0, v ≥ 0, α, β > 0, α + β = 1, α u + β v = u^α * v^β, then u = v!
private lemma young_eq_iff {α β u v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (heq : u ^ α * v ^ β = α * u + β * v) : u = v := by
  rcases hu.eq_or_lt with rfl | hup
  · rw [Real.zero_rpow hα.ne', zero_mul, mul_zero, zero_add] at heq
    have : v = 0 := by nlinarith
    exact this.symm
  · rcases hv.eq_or_lt with rfl | hvp
    · rw [Real.zero_rpow hβ.ne', mul_zero, mul_zero, add_zero] at heq
      have : u = 0 := by nlinarith
      exact this
    · -- Strict concavity of log: log(α u + β v) = α log u + β log v ⇒ u = v!
      have hlog : Real.log (α * u + β * v) = α * Real.log u + β * Real.log v := by
        rw [← heq, Real.log_mul (Real.rpow_pos_of_pos hup α).ne' (Real.rpow_pos_of_pos hvp β).ne',
            Real.log_rpow hup, Real.log_rpow hvp]
      by_contra hne
      have hstrict := strictConcaveOn_log_Ioi.2 hup hvp hne hα hβ hsum
      simp only [smul_eq_mul] at hstrict
      linarith

-- Equality in Hölder for L^p pairing with strictly positive continuous y² on (0,1)!
private lemma holder_eq_ae_of_pos {p : ℝ} {δ y : ℝ → ℝ}
    (hp : 1 < p) (hδ : MemLp δ (ENNReal.ofReal p) unitMeasure)
    (hy_c : ContinuousOn y (Set.Icc 0 1)) (hy_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < y t)
    (hnorm : (eLpNorm δ (ENNReal.ofReal p) unitMeasure).toReal =
      (∫ t in (0 : ℝ)..1, y t ^ (2 * conjExp p)) ^ (1 / p))
    (hpair : ∫ t in (0 : ℝ)..1, δ t * y t ^ 2 = ∫ t in (0 : ℝ)..1, y t ^ (2 * conjExp p)) :
    δ =ᵐ[unitMeasure] fun t => y t ^ (2 * conjExp p - 2) := by
  have := unitMeasure_isFinite
  have hp_pos : 0 < p := by linarith
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq_pos : 0 < conjExp p := conjExp_pos hp
  let q := conjExp p
  let I := ∫ t in (0 : ℝ)..1, y t ^ (2 * q)
  have hI_pos : 0 < I := intervalIntegral.integral_pos (by norm_num)
    (hy_c.rpow_const fun _ _ => Or.inr (by linarith))
    (fun t ht => Real.rpow_nonneg (by
      rcases eq_or_lt_of_le ht.1.le with rfl | h0
      · have hseq_w : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact ge_of_tendsto ((hy_c.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_w
            (Filter.Eventually.of_forall fun n : ℕ => ⟨by positivity, by
              rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩)))
          (Filter.Eventually.of_forall fun n : ℕ => (hy_pos _ ⟨by positivity, by
            rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩).le)
      · rcases eq_or_lt_of_le ht.2 with rfl | h1
        · let seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
          have hseq_lim : Tendsto seq atTop (𝓝 1) := by
            have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
            simpa [seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
          exact ge_of_tendsto ((hy_c.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
              (Filter.Eventually.of_forall fun n : ℕ => ⟨by
                have hn : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
                dsimp only [seq]; linarith, by dsimp only [seq]; linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩)))
            (Filter.Eventually.of_forall fun n : ℕ => (hy_pos (seq n) ⟨by
              have hn : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
              dsimp only [seq]; linarith, by dsimp only [seq]; linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩).le)
        · exact (hy_pos t ⟨h0, h1⟩).le) _)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Real.rpow_pos_of_pos (hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩) _⟩
  let A := I ^ (1 / p)
  let B := I ^ (1 / q)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hI_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hI_pos _
  have hAB : A * B = I := by
    dsimp [A, B]; rw [← Real.rpow_add hI_pos]
    have : 1 / p + 1 / q = 1 := by dsimp [q]; unfold conjExp; field_simp [hp_pos.ne', show p - 1 ≠ 0 by linarith]; ring
    rw [this, Real.rpow_one]
  have hδp_int : IntegrableOn (fun t => |δ t| ^ p) (Set.Icc 0 1) volume := by
    have h1 := hδ.integrable_norm_rpow (by simp [hp_pos]) ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs, unitMeasure, OMA.S_arxiv_2603_19824_c2.unitInterval] at h1
    exact h1
  have hδp_eq : ∫ t in (0 : ℝ)..1, |δ t| ^ p = I := by
    have h1 := hnorm
    rw [eLpNorm_eq_lintegral_rpow_enorm (by simp [hp_pos]) ENNReal.ofReal_ne_top] at h1
    simp only [ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_rpow] at h1
    have hpow := congrArg (· ^ p) h1
    change ((∫⁻ t, ‖δ t‖ₑ ^ p ∂unitMeasure).toReal ^ (1 / p)) ^ p = (I ^ (1 / p)) ^ p at hpow
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hI_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    have hlin : ∫⁻ t, ‖δ t‖ₑ ^ p ∂unitMeasure = ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, |δ t| ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hδp_int.mono_set Set.Ioc_subset_Icc_self)
          (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      unfold unitMeasure; rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact lintegral_congr fun t => by
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [intervalIntegral.integral_of_le (by norm_num), ← ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _), ← hlin]
    exact hpow
  let u : ℝ → ℝ := fun t => (|δ t| / A) ^ p
  let v : ℝ → ℝ := fun t => (y t ^ 2 / B) ^ q
  let D : ℝ → ℝ := fun t => (1 / p) * u t + (1 / q) * v t - (δ t / A) * (y t ^ 2 / B)
  have hαβ : 1 / p + 1 / q = 1 := by dsimp [q]; unfold conjExp; field_simp [hp_pos.ne', show p - 1 ≠ 0 by linarith]; ring
  have hD_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ D t := fun t _ => by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / p) (by positivity : 0 ≤ 1 / q)
      (by show 0 ≤ (|δ t| / A) ^ p; positivity) (by show 0 ≤ (y t ^ 2 / B) ^ q; positivity) hαβ
    have hu_r : u t ^ (1 / p) = |δ t| / A := by
      change ((|δ t| / A) ^ p) ^ (1 / p) = |δ t| / A
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hv_r : v t ^ (1 / q) = y t ^ 2 / B := by
      change ((y t ^ 2 / B) ^ q) ^ (1 / q) = y t ^ 2 / B
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    rw [hu_r, hv_r] at hgm
    have hle : (δ t / A) * (y t ^ 2 / B) ≤ (|δ t| / A) * (y t ^ 2 / B) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) hA_pos.le) (by positivity)
    dsimp [D]; linarith
  have hy2q_int : IntegrableOn (fun t => y t ^ (2 * q)) (Set.Icc 0 1) volume :=
    (hy_c.rpow_const fun _ _ => Or.inr (by linarith)).integrableOn_Icc
  have hδy_int : IntegrableOn (fun t => δ t * y t ^ 2) (Set.Icc 0 1) volume := by
    have h1 := memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) hδ
    have h2 := h1.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c.pow 2)
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at h2
  have hu_int : IntegrableOn u (Set.Icc 0 1) volume := by
    have heq : u = fun t => |δ t| ^ p / A ^ p := by ext t; dsimp [u]; exact Real.div_rpow (abs_nonneg _) hA_pos.le p
    rw [heq]; exact hδp_int.div_const _
  have hv_int : IntegrableOn v (Set.Icc 0 1) volume := by
    have heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = (|y t| ^ 2) ^ q / B ^ q := fun t _ => by
      dsimp [v]; rw [sq_abs, Real.div_rpow (sq_nonneg _) hB_pos.le]
    have hvc : ContinuousOn v (Set.Icc 0 1) :=
      ((hy_c.pow 2).div_const B).rpow_const fun _ _ => Or.inr hq_pos.le
    exact hvc.integrableOn_Icc
  have hD_int : IntegrableOn D (Set.Icc 0 1) volume :=
    ((hu_int.const_mul (1 / p)).add (hv_int.const_mul (1 / q))).sub
      (IntegrableOn.congr_fun (hδy_int.div_const (A * B)) (fun t _ => by ring) measurableSet_Icc)
  have hD_zero : ∫ t in Set.Icc (0 : ℝ) 1, D t = 0 := by
    have hu_val : ∫ t in Set.Icc (0 : ℝ) 1, u t = 1 := by
      have heq : u = fun t => |δ t| ^ p / I := by
        ext t; dsimp [u, A]; rw [Real.div_rpow (abs_nonneg _) hA_pos.le,
          ← Real.rpow_mul hI_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rw [heq, integral_div, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num),
          hδp_eq, div_self hI_pos.ne']
    have hv_val : ∫ t in Set.Icc (0 : ℝ) 1, v t = 1 := by
      have heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = y t ^ (2 * q) / I := fun t ht => by
        dsimp [v, B]
        have hy_nn : 0 ≤ y t := by
          rcases eq_or_lt_of_le ht.1 with rfl | h0
          · have hseq_w : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            exact ge_of_tendsto ((hy_c.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_w
                (Filter.Eventually.of_forall fun n : ℕ => ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩)))
              (Filter.Eventually.of_forall fun n : ℕ => (hy_pos _ ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩).le)
          · rcases eq_or_lt_of_le ht.2 with rfl | h1
            · have hseq_w : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
                have hdiv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
                simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
              exact ge_of_tendsto ((hy_c.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_w
                  (Filter.Eventually.of_forall fun n : ℕ => ⟨by
                    have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
                    linarith, by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩)))
                (Filter.Eventually.of_forall fun n : ℕ => (hy_pos _ ⟨by
                  have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
                  linarith, by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩).le)
            · exact (hy_pos t ⟨h0, h1⟩).le
        rw [Real.div_rpow (sq_nonneg _) hB_pos.le, ← Real.rpow_natCast (y t) 2, Nat.cast_ofNat,
            ← Real.rpow_mul hy_nn, ← Real.rpow_mul hI_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      rw [setIntegral_congr_fun measurableSet_Icc heq, integral_div, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le (by norm_num), div_self hI_pos.ne']
    have hpair_val : ∫ t in Set.Icc (0 : ℝ) 1, δ t * y t ^ 2 / (A * B) = 1 := by
      have heq : (fun t => δ t * y t ^ 2 / (A * B)) = fun t => δ t * y t ^ 2 / I := by
        ext t; rw [← hAB]
      rw [heq, integral_div, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num),
          hpair, div_self hI_pos.ne']
    dsimp [D]
    have hsub_eq : (fun t => 1 / p * u t + 1 / q * v t - δ t / A * (y t ^ 2 / B)) =
        fun t => (1 / p * u t + 1 / q * v t) - (δ t * y t ^ 2) / (A * B) := by ext t; ring
    rw [hsub_eq, integral_sub (f := fun t => 1 / p * u t + 1 / q * v t) (g := fun t => δ t * y t ^ 2 / (A * B)) ((hu_int.const_mul _).add (hv_int.const_mul _)) (hδy_int.div_const (A * B)),
        integral_add (f := fun t => 1 / p * u t) (g := fun t => 1 / q * v t) (hu_int.const_mul _) (hv_int.const_mul _),
        integral_const_mul, integral_const_mul, hu_val, hv_val, hpair_val]
    linarith
  have hD_ae : D =ᵐ[unitMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hD_nn t ht) hD_int).mp hD_zero
  filter_upwards [hD_ae, ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (ae_ne_zero_one)] with t hDt ht hne
  have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 hne.1.symm, lt_of_le_of_ne ht.2 hne.2⟩
  have hyt_pos : 0 < y t := hy_pos t ht_ioo
  have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / p) (by positivity : 0 ≤ 1 / q)
    (by show 0 ≤ (|δ t| / A) ^ p; positivity) (by show 0 ≤ (y t ^ 2 / B) ^ q; positivity) hαβ
  have hu_r : u t ^ (1 / p) = |δ t| / A := by
    change ((|δ t| / A) ^ p) ^ (1 / p) = |δ t| / A
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hv_r : v t ^ (1 / q) = y t ^ 2 / B := by
    change ((y t ^ 2 / B) ^ q) ^ (1 / q) = y t ^ 2 / B
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  rw [hu_r, hv_r] at hgm
  have hle : (δ t / A) * (y t ^ 2 / B) ≤ (|δ t| / A) * (y t ^ 2 / B) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) hA_pos.le) (by positivity)
  have hD_eq0 : (1 / p) * u t + (1 / q) * v t - (δ t / A) * (y t ^ 2 / B) = 0 := hDt
  have hsign_eq : δ t / A = |δ t| / A := by
    have : (δ t / A) * (y t ^ 2 / B) = (|δ t| / A) * (y t ^ 2 / B) := by linarith
    exact mul_right_cancel₀ (div_pos (sq_pos_of_pos hyt_pos) hB_pos).ne' this
  have hδ_nn : 0 ≤ δ t := by
    have := congrArg (· * A) hsign_eq; simp [div_mul_cancel₀ _ hA_pos.ne'] at this
    exact this ▸ abs_nonneg _
  have huv_eq : u t = v t := young_eq_iff (by positivity) (by positivity) hαβ
    (by show 0 ≤ (|δ t| / A) ^ p; positivity) (by show 0 ≤ (y t ^ 2 / B) ^ q; positivity) (by rw [hu_r, hv_r]; linarith)
  dsimp [u, v] at huv_eq
  rw [abs_of_nonneg hδ_nn] at huv_eq
  have hpow_1p := congrArg (· ^ (1 / p)) huv_eq
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), Real.div_rpow (sq_nonneg _) hB_pos.le] at hpow_1p
  have hqp : q * (1 / p) = q - 1 := by dsimp [q]; unfold conjExp; field_simp [hp_pos.ne', show p - 1 ≠ 0 by linarith]; ring
  have hBqp : B ^ (q * (1 / p)) = A := by
    dsimp [A, B]; rw [← Real.rpow_mul hI_pos.le]
    congr 1; dsimp [q]; unfold conjExp; field_simp [hp_pos.ne', show p - 1 ≠ 0 by linarith]
  rw [hBqp] at hpow_1p
  have hres := congrArg (· * A) hpow_1p
  simp only [div_mul_cancel₀ _ hA_pos.ne'] at hres
  rw [hres, ← Real.rpow_natCast (y t) 2, Nat.cast_ofNat, ← Real.rpow_mul hyt_pos.le]
  congr 1; rw [hqp]; ring


-- Uniqueness of positive critical solution to w'' + (w^(2q-2) + x) w = 0, w(0)=w(1)=0, w ≥ 0, w ≢ 0
set_option maxHeartbeats 600000 in
private lemma lane_emden_unique {p x a_ref : ℝ} {w v : ℝ → ℝ}
    (hp : 1 < p) (hx_lt : x < Real.pi ^ 2)
    (ha_ref_pos : 0 < a_ref)
    (ha_ref_gt : x < 0 → (conjExp p * (-x)) ^ ((p - 1) / 2) < a_ref)
    (hperiod_ref : ∫ u in (0 : ℝ)..a_ref,
      (Real.sqrt ((x * a_ref ^ 2 + 1 / conjExp p * a_ref ^ (2 * conjExp p)) -
        x * u ^ 2 - 1 / conjExp p * u ^ (2 * conjExp p)))⁻¹ = 1 / 2)
    (hw_c : ContinuousOn w (Set.Icc 0 1)) (hv_c : ContinuousOn v (Set.Icc 0 1))
    (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hw_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_nontriv : ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < w t)
    (hODE : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      w t = ∫ s in (0 : ℝ)..t, v s ∧
      v t = v 0 + ∫ s in (0 : ℝ)..t, (-(w s ^ (2 * conjExp p - 2)) - x) * w s) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let q := conjExp p
      let G := fun u : ℝ => (x * a_ref ^ 2 + 1 / q * a_ref ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)
      w t ≤ a_ref ∧
      (t ≤ 1 / 2 → ∫ u in (0 : ℝ)..(w t), (Real.sqrt (G u))⁻¹ = t) ∧
      (1 / 2 ≤ t → ∫ u in (0 : ℝ)..(w t), (Real.sqrt (G u))⁻¹ = 1 - t) := by
  let q := conjExp p
  let G := fun u : ℝ => (x * a_ref ^ 2 + 1 / q * a_ref ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)
  have hq : 1 < q := conjExp_gt_one hp
  have hq_pos : 0 < q := conjExp_pos hp
  -- Step 1: nonvanishing (w, v) ≠ (0, 0) via linODE_nonvanishing
  let f : ℝ → ℝ := fun s => -(w s ^ (2 * q - 2)) - x
  have hf_c : ContinuousOn f (Set.Icc 0 1) :=
    ((hw_c.rpow_const fun _ _ => Or.inr (by linarith)).neg).sub continuousOn_const
  have hf_int : IntervalIntegrable f volume 0 1 := hf_c.intervalIntegrable_of_Icc (by norm_num)
  have hv0_ne : v 0 ≠ 0 := by
    intro hv0
    have h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t = 0 + ∫ s in (0 : ℝ)..t, v s ∧ v t = 0 + ∫ s in (0 : ℝ)..t, f s * w s :=
      fun t ht => by simpa only [zero_add, hv0, f] using hODE t ht
    have ⟨hweq, _⟩ := linODE_unique (a := 0) (b := 1) (x0 := 0) (by norm_num) ⟨le_rfl, by norm_num⟩ hf_int
      hw_c hv_c continuousOn_const continuousOn_const h0 (fun _ _ => by simp)
    obtain ⟨t0, ht0, hpos⟩ := hw_nontriv
    linarith [hweq ht0]
  have hnv : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < w t ^ 2 + v t ^ 2 := by
    let wn : ℝ → ℝ := fun t => w t / v 0
    let vn : ℝ → ℝ := fun t => v t / v 0
    have hODE_n : ∀ t ∈ Set.Icc (0 : ℝ) 1, wn t = ∫ s in (0 : ℝ)..t, vn s ∧ vn t = 1 + ∫ s in (0 : ℝ)..t, f s * wn s :=
      fun t ht => by
        constructor
        · dsimp [wn, vn]; rw [intervalIntegral.integral_div, ← (hODE t ht).1]
        · dsimp [wn, vn]
          have hfn : (fun s => f s * (w s / v 0)) = fun s => (f s * w s) / v 0 := by ext s; ring
          rw [hfn, intervalIntegral.integral_div, show 1 + (∫ s in (0 : ℝ)..t, f s * w s) / v 0 =
              (v 0 + ∫ s in (0 : ℝ)..t, f s * w s) / v 0 by field_simp [hv0_ne], show v 0 + ∫ s in (0 : ℝ)..t, f s * w s = v t from ((hODE t ht).2).symm]
    have h := linODE_nonvanishing hf_int (hw_c.div_const _) (hv_c.div_const _) hODE_n
    intro t ht
    have ht' := h t ht
    rw [div_pow, div_pow, ← add_div] at ht'
    exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hv0_ne)).mp ht'
  -- Step 2: w_deriv, v_deriv on (0, 1), and w > 0 on (0, 1)
  have hw_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w (v t) t := fun t ht =>
    (intervalIntegral.integral_hasDerivAt_right
      ((hv_c.mono (Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ⟨Set.Ioo 0 1, Ioo_mem_nhds ht.1 ht.2, (hv_c.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hv_c.continuousAt (Icc_mem_nhds ht.1 ht.2))).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact (hODE s ⟨hs.1.le, hs.2.le⟩).1)
  have hv_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (f t * w t) t := fun t ht => by
    have := (hasDerivAt_const t (v 0)).add
      (intervalIntegral.integral_hasDerivAt_right
        (((hf_c.mul hw_c).mono (Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
        ⟨Set.Ioo 0 1, Ioo_mem_nhds ht.1 ht.2, ((hf_c.mul hw_c).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        ((hf_c.mul hw_c).continuousAt (Icc_mem_nhds ht.1 ht.2)))
    rw [zero_add] at this
    exact this.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact (hODE s ⟨hs.1.le, hs.2.le⟩).2)
  have hw_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < w t := fun t ht => by
    rcases (hw_nn t ⟨ht.1.le, ht.2.le⟩).eq_or_lt with h0 | hpos
    · have hmin : IsLocalMin w t := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [← h0]; exact hw_nn s ⟨hs.1.le, hs.2.le⟩
      have hvt : v t = 0 := hmin.hasDerivAt_eq_zero (hw_deriv t ht)
      have := hnv t ⟨ht.1.le, ht.2.le⟩; rw [← h0, hvt] at this; norm_num at this
    · exact hpos
  have hv0_pos : 0 < v 0 := by
    by_contra hnp
    have hv0_neg : v 0 < 0 := lt_of_le_of_ne (not_lt.mp hnp) hv0_ne
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hv_c.continuousWithinAt ⟨le_rfl, by norm_num⟩) (-(v 0)) (by linarith)
    let δ := min (η / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hneg_v : ∀ s ∈ Set.Icc (0 : ℝ) δ, v s < 0 := fun s hs => by
      have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 (by linarith [min_le_right (η / 2) (1 / 2)])⟩
      have hds : dist s 0 < η := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [min_le_left (η / 2) (1 / 2), hs.2]
      have := hη hsm hds; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    have hint_neg : ∫ s in (0 : ℝ)..δ, v s < 0 := by
      have := intervalIntegral.integral_pos hδ_pos ((hv_c.mono (Set.Icc_subset_Icc le_rfl (by linarith [min_le_right (η / 2) (1 / 2)]))).neg)
        (fun s hs => by change 0 ≤ -v s; linarith [hneg_v s ⟨hs.1.le, hs.2⟩]) ⟨0, ⟨le_rfl, hδ_pos.le⟩, by change 0 < -v 0; linarith⟩
      rw [show ∫ x in (0 : ℝ)..δ, (-v) x = -(∫ x in (0 : ℝ)..δ, v x) from intervalIntegral.integral_neg] at this; linarith
    have hwd : w δ < 0 := by rw [(hODE δ ⟨hδ_pos.le, by linarith [min_le_right (η / 2) (1 / 2)]⟩).1]; exact hint_neg
    linarith [hw_nn δ ⟨hδ_pos.le, by linarith [min_le_right (η / 2) (1 / 2)]⟩]
  -- Step 3: Hamiltonian conservation!
  obtain ⟨tstar, htstar_mem, htstar_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, by norm_num⟩ hw_c
  let a := w tstar
  have ha_pos : 0 < a := by
    obtain ⟨t0, ht0, hpos⟩ := hw_nontriv; exact lt_of_lt_of_le hpos (htstar_max ht0)
  have htstar_ioo : tstar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne htstar_mem.1 fun h => by dsimp [a] at ha_pos; rw [← h, hw0] at ha_pos; linarith,
     lt_of_le_of_ne htstar_mem.2 fun h => by dsimp [a] at ha_pos; rw [h, hw1] at ha_pos; linarith⟩
  have hv_tstar : v tstar = 0 := by
    have hmax : IsLocalMax w tstar := by
      filter_upwards [Ioo_mem_nhds htstar_ioo.1 htstar_ioo.2] with s hs
      exact htstar_max ⟨hs.1.le, hs.2.le⟩
    exact hmax.hasDerivAt_eq_zero (hw_deriv tstar htstar_ioo)
  let H : ℝ → ℝ := fun t => v t ^ 2 + x * w t ^ 2 + 1 / q * w t ^ (2 * q)
  have hH_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t = x * a ^ 2 + 1 / q * a ^ (2 * q) := by
    have hH_c : ContinuousOn H (Set.Icc 0 1) :=
      ((hv_c.pow 2).add (continuousOn_const.mul (hw_c.pow 2))).add
        (continuousOn_const.mul (hw_c.rpow_const fun _ _ => Or.inr (by linarith)))
    have hH_d0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H 0 t := fun t ht => by
      have hwt_pos : 0 < w t := hw_pos t ht
      have h1 : HasDerivAt (fun s => v s ^ 2) (2 * v t * (f t * w t)) t := by
        have := (hv_deriv t ht).mul (hv_deriv t ht)
        exact (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => x * w s ^ 2) (2 * x * w t * v t) t := by
        have := ((hw_deriv t ht).mul (hw_deriv t ht)).const_mul x
        exact (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
      have h3 : HasDerivAt (fun s => 1 / q * w s ^ (2 * q)) (2 * w t ^ (2 * q - 1) * v t) t := by
        have := ((Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl hwt_pos.ne')).comp t (hw_deriv t ht)).const_mul (1 / q)
        exact this.congr_deriv (by field_simp [hq_pos.ne'])
      have htot := (h1.add h2).add h3
      have hpow : w t ^ (2 * q - 1) = w t ^ (2 * q - 2) * w t := by
        rw [show 2 * q - 1 = (2 * q - 2) + 1 by ring, Real.rpow_add hwt_pos, Real.rpow_one]
      have hz : 2 * v t * (f t * w t) + 2 * x * w t * v t + 2 * w t ^ (2 * q - 1) * v t = 0 := by
        dsimp [f]; rw [hpow]; ring
      rwa [hz] at htot
    have hioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, H t = H tstar := fun t ht =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs => (hH_d0 s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hH_d0 s hs).deriv) ht htstar_ioo
    have hHt : H tstar = x * a ^ 2 + 1 / q * a ^ (2 * q) := by simp [H, a, hv_tstar]
    intro t ht
    rw [← hHt]
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · have hseq_w : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_nhds_unique
        ((hH_c.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_w
            (Filter.Eventually.of_forall fun n : ℕ => ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩)))
        (tendsto_const_nhds.congr fun n : ℕ => (hioo _ ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩).symm)
    · rcases eq_or_lt_of_le ht.2 with rfl | h1
      · have hseq_w : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          have hdiv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
        exact tendsto_nhds_unique
          ((hH_c.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_w
              (Filter.Eventually.of_forall fun n : ℕ => ⟨by
                have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
                linarith, by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩)))
          (tendsto_const_nhds.congr fun n : ℕ => (hioo _ ⟨by
            have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith, by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩).symm)
      · exact hioo t ⟨h0, h1⟩
  let Ga : ℝ → ℝ := fun u => (x * a ^ 2 + 1 / q * a ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)
  have hv_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ^ 2 = Ga (w t) := fun t ht => by
    have := hH_const t ht; dsimp [H, Ga] at this ⊢; linarith
  have hGa_0 : 0 < Ga 0 := by
    have := hv_sq 0 ⟨le_rfl, by norm_num⟩; rw [hw0] at this; linarith [sq_pos_of_pos hv0_pos]
  have hGa_pos : ∀ u ∈ Set.Ico (0 : ℝ) a, 0 < Ga u := by
    intro u hu
    by_cases hx0 : 0 < x
    · let s := a ^ (2 * q - 2) / (q * x)
      have hs_pos : 0 < s := div_pos (Real.rpow_pos_of_pos ha_pos _) (by positivity)
      have hfac : Ga u = x * a ^ 2 * ((1 - (u / a) ^ 2) + s * (1 - (u / a) ^ (2 * q))) := by
        dsimp [Ga, s]
        have ha_p : a ^ (2 * q) = a ^ (2 * q - 2) * a ^ 2 := by
          conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
          rw [Real.rpow_add ha_pos, show a ^ (2 : ℝ) = a ^ 2 by norm_cast]
        rw [Real.div_rpow hu.1 ha_pos.le, ha_p]
        have hne_a2 : a ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
        field_simp [hq_pos.ne', hx0.ne', ha_pos.ne', hne_a2]; ring
      rw [hfac]
      exact mul_pos (by positivity) (rad_pos_V12 hq (lt_trans (div_neg_of_neg_of_pos (by norm_num) hq_pos) hs_pos)
        (div_nonneg hu.1 ha_pos.le) ((div_lt_one ha_pos).mpr hu.2)).1
    · by_cases hx_eq : x = 0
      · dsimp [Ga]; rw [hx_eq]; simp only [zero_mul, zero_add, sub_zero]
        have hlt : u ^ (2 * q) < a ^ (2 * q) := Real.rpow_lt_rpow hu.1 hu.2 (by linarith : 0 < 2 * q)
        rw [← mul_sub]; exact mul_pos (div_pos one_pos hq_pos) (sub_pos.mpr hlt)
      · have hd : 0 < -x := by linarith [lt_of_le_of_ne (not_lt.mp hx0) hx_eq]
        let ν := a ^ (2 * q - 2) / (q * (-x))
        have hν_gt1 : 1 < ν := by
          have h0 : Ga 0 = (-x) * a ^ 2 * (ν - 1) := by
            dsimp [Ga, ν]
            have ha_p : a ^ (2 * q) = a ^ (2 * q - 2) * a ^ 2 := by
              conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
              rw [Real.rpow_add ha_pos, show a ^ (2 : ℝ) = a ^ 2 by norm_cast]
            rw [zero_pow (by norm_num), Real.zero_rpow (by linarith), ha_p]
            have hne_a2 : a ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
            field_simp [hq_pos.ne', hd.ne', ha_pos.ne', hne_a2]; ring
          rw [h0] at hGa_0
          have := (mul_pos_iff_of_pos_left (mul_pos hd (sq_pos_of_pos ha_pos))).mp hGa_0
          linarith
        have hfac : Ga u = (-x) * a ^ 2 * (ν * (1 - (u / a) ^ (2 * q)) - (1 - (u / a) ^ 2)) := by
          dsimp [Ga, ν]
          have ha_p : a ^ (2 * q) = a ^ (2 * q - 2) * a ^ 2 := by
            conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
            rw [Real.rpow_add ha_pos, show a ^ (2 : ℝ) = a ^ 2 by norm_cast]
          rw [Real.div_rpow hu.1 ha_pos.le, ha_p]
          have hne_a2 : a ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
          field_simp [hq_pos.ne', hd.ne', ha_pos.ne', hne_a2]; ring
        rw [hfac]
        exact mul_pos (by positivity) (rad_pos_V3 hq hν_gt1 (div_nonneg hu.1 ha_pos.le) ((div_lt_one ha_pos).mpr hu.2)).1
  have hGa_lb : ∃ c > 0, ∀ u ∈ Set.Icc (0 : ℝ) a, c * (a - u) ≤ Ga u := by
    by_cases hx0 : 0 < x
    · let s := a ^ (2 * q - 2) / (q * x)
      have hs_pos : 0 < s := div_pos (Real.rpow_pos_of_pos ha_pos _) (by positivity)
      refine ⟨x * a * min 1 (1 + s * q), mul_pos (by positivity) (lt_min (by norm_num) (by positivity)), fun u hu => ?_⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · dsimp [Ga]; simp
      · have hlb := (rad_pos_V12 hq (lt_trans (div_neg_of_neg_of_pos (by norm_num) hq_pos) hs_pos)
          (div_nonneg hu.1 ha_pos.le) ((div_lt_one ha_pos).mpr hlt)).2
        have hfac : Ga u = x * a ^ 2 * ((1 - (u / a) ^ 2) + s * (1 - (u / a) ^ (2 * q))) := by
          dsimp [Ga, s]
          have ha_p : a ^ (2 * q) = a ^ (2 * q - 2) * a ^ 2 := by
            conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
            rw [Real.rpow_add ha_pos, show a ^ (2 : ℝ) = a ^ 2 by norm_cast]
          rw [Real.div_rpow hu.1 ha_pos.le, ha_p]
          have hne_a2 : a ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
          field_simp [hq_pos.ne', hx0.ne', ha_pos.ne', hne_a2]; ring
        rw [hfac, show x * a * min 1 (1 + s * q) * (a - u) = x * a ^ 2 * (min 1 (1 + s * q) * (1 - u / a)) by field_simp [ha_pos.ne']]
        exact mul_le_mul_of_nonneg_left hlb (by positivity)
    · by_cases hx_eq : x = 0
      · refine ⟨a ^ (2 * q - 1) / q, by positivity, fun u hu => ?_⟩
        dsimp [Ga]; rw [hx_eq]; simp only [zero_mul, zero_add, sub_zero]
        have h1 : 1 - u / a ≤ 1 - (u / a) ^ (2 * q) := by
          rcases eq_or_lt_of_le hu.1 with h0 | hp'
          · simp [← h0, Real.zero_rpow (by linarith : 2 * q ≠ 0)]
          · have := Real.rpow_le_rpow_of_exponent_ge (div_pos hp' ha_pos) ((div_le_one ha_pos).mpr hu.2) (by linarith : (1 : ℝ) ≤ 2 * q)
            rw [Real.rpow_one] at this; linarith
        have hfac : a ^ (2 * q) / q - 1 / q * u ^ (2 * q) = a ^ (2 * q) / q * (1 - (u / a) ^ (2 * q)) := by
          rw [Real.div_rpow hu.1 ha_pos.le]; field_simp [hq_pos.ne', (Real.rpow_pos_of_pos ha_pos (2 * q)).ne']
        rw [show 1 / q * a ^ (2 * q) - 1 / q * u ^ (2 * q) = a ^ (2 * q) / q * (1 - (u / a) ^ (2 * q)) by rw [← hfac]; ring,
            show a ^ (2 * q - 1) / q * (a - u) = a ^ (2 * q) / q * (1 - u / a) by
              rw [show 2 * q = (2 * q - 1) + 1 by ring, Real.rpow_add ha_pos, Real.rpow_one]; field_simp [ha_pos.ne', hq_pos.ne']; ring]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · have hd : 0 < -x := by linarith [lt_of_le_of_ne (not_lt.mp hx0) hx_eq]
        let ν := a ^ (2 * q - 2) / (q * (-x))
        have hν_gt1 : 1 < ν := by
          have h0 : Ga 0 = (-x) * a ^ 2 * (ν - 1) := by
            dsimp [Ga, ν]
            have ha_p : a ^ (2 * q) = a ^ (2 * q - 2) * a ^ 2 := by
              conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
              rw [Real.rpow_add ha_pos, show a ^ (2 : ℝ) = a ^ 2 by norm_cast]
            rw [zero_pow (by norm_num), Real.zero_rpow (by linarith), ha_p]
            have hne_a2 : a ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
            field_simp [hq_pos.ne', hd.ne', ha_pos.ne', hne_a2]; ring
          rw [h0] at hGa_0; linarith [(mul_pos_iff_of_pos_left (mul_pos hd (sq_pos_of_pos ha_pos))).mp hGa_0]
        refine ⟨(-x) * a * (ν - 1), mul_pos (by positivity) (by linarith), fun u hu => ?_⟩
        rcases eq_or_lt_of_le hu.2 with rfl | hlt
        · dsimp [Ga]; simp
        · have hlb := (rad_pos_V3 hq hν_gt1 (div_nonneg hu.1 ha_pos.le) ((div_lt_one ha_pos).mpr hlt)).2
          have hfac : Ga u = (-x) * a ^ 2 * (ν * (1 - (u / a) ^ (2 * q)) - (1 - (u / a) ^ 2)) := by
            dsimp [Ga, ν]
            have ha_p : a ^ (2 * q) = a ^ (2 * q - 2) * a ^ 2 := by
              conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
              rw [Real.rpow_add ha_pos, show a ^ (2 : ℝ) = a ^ 2 by norm_cast]
            rw [Real.div_rpow hu.1 ha_pos.le, ha_p]
            have hne_a2 : a ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
            field_simp [hq_pos.ne', hd.ne', ha_pos.ne', hne_a2]; ring
          rw [hfac, show (-x) * a * (ν - 1) * (a - u) = (-x) * a ^ 2 * ((ν - 1) * (1 - u / a)) by field_simp [ha_pos.ne']]
          exact mul_le_mul_of_nonneg_left hlb (by positivity)
  have hinv_int : IntervalIntegrable (fun u => (Real.sqrt (Ga u))⁻¹) volume 0 a := by
    obtain ⟨c, hc_pos, hG_c⟩ := hGa_lb
    have hdom : IntervalIntegrable (fun u => (Real.sqrt c)⁻¹ * (Real.sqrt (a - u))⁻¹) volume 0 a := by
      have h1 := intervalIntegrable_inv_sqrt_one_sub.comp_mul_left (c := a⁻¹)
      have ha0 : (0 : ℝ) / a⁻¹ = 0 := by simp
      have haa : (1 : ℝ) / a⁻¹ = a := by simp
      rw [ha0, haa] at h1
      have h2 := h1.const_mul ((Real.sqrt c)⁻¹ * (Real.sqrt a)⁻¹)
      refine h2.congr fun u _ => ?_
      by_cases hu : u ≤ a
      · rw [mul_assoc, ← mul_inv, ← Real.sqrt_mul ha_pos.le, show a * (1 - a⁻¹ * u) = a - u by field_simp [ha_pos.ne']]
      · have h1' : a - u < 0 := by linarith
        have h2' : 1 - a⁻¹ * u < 0 := by
          have := mul_lt_mul_of_pos_left (lt_of_not_ge hu) (inv_pos.mpr ha_pos)
          rw [inv_mul_cancel₀ ha_pos.ne'] at this; linarith
        simp [Real.sqrt_eq_zero_of_nonpos h1'.le, Real.sqrt_eq_zero_of_nonpos h2'.le]
    have hGa_c : ContinuousOn Ga (Set.Icc 0 a) :=
      ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).sub
        (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))))
    refine hdom.mono_fun' ?_ ?_
    · exact (((hGa_c.aestronglyMeasurable measurableSet_Icc).aemeasurable.mono_set
        (by rw [Set.uIoc_of_le ha_pos.le]; exact Set.Ioc_subset_Icc_self)).sqrt.inv).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc,
        ae_restrict_of_ae (show ∀ᵐ u : ℝ, u ≠ a by rw [ae_iff]; simp)] with u hu hne
      rw [Set.uIoc_of_le ha_pos.le] at hu
      have hlt : u < a := lt_of_le_of_ne hu.2 hne
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_inv, ← Real.sqrt_mul hc_pos.le]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc_pos (by linarith))) (Real.sqrt_le_sqrt (hG_c u ⟨hu.1.le, hu.2⟩))
  -- Step 4: v > 0 on [0, t1), v < 0 on (t1, 1] where t1 = first max!
  let S := {t ∈ Set.Icc (0 : ℝ) 1 | w t = a}
  have hS_ne : S.Nonempty := ⟨tstar, htstar_mem, rfl⟩
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hw_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) (fun _ h => h.1)
  obtain ⟨t1, ht1_S, ht1_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
  have ht1_ioo : t1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht1_S.1.1 fun h => by have := ht1_S.2; rw [← h, hw0] at this; linarith,
     lt_of_le_of_ne ht1_S.1.2 fun h => by have := ht1_S.2; rw [h, hw1] at this; linarith⟩
  have hv_pos_left : ∀ t ∈ Set.Ico (0 : ℝ) t1, 0 < v t := fun t ht => by
    have hlt_a : w t < a := lt_of_le_of_ne (htstar_max ⟨ht.1, le_trans ht.2.le ht1_S.1.2⟩) fun heq =>
      not_le_of_gt ht.2 (ht1_min ⟨⟨ht.1, le_trans ht.2.le ht1_S.1.2⟩, heq⟩)
    have hne : v t ≠ 0 := by
      intro hz; have := hv_sq t ⟨ht.1, le_trans ht.2.le ht1_S.1.2⟩
      rw [hz, zero_pow (by norm_num)] at this; linarith [hGa_pos (w t) ⟨hw_nn t ⟨ht.1, le_trans ht.2.le ht1_S.1.2⟩, hlt_a⟩]
    by_contra hnp
    have hmem : (0 : ℝ) ∈ v '' Set.Icc (0 : ℝ) t :=
      intermediate_value_Icc' ht.1 (hv_c.mono (Set.Icc_subset_Icc le_rfl (le_trans ht.2.le ht1_S.1.2)))
        ⟨(lt_of_le_of_ne (not_lt.mp hnp) hne).le, hv0_pos.le⟩
    obtain ⟨s, hs, hvs⟩ := hmem
    have hslt : w s < a := lt_of_le_of_ne (htstar_max ⟨hs.1, le_trans hs.2 (le_trans ht.2.le ht1_S.1.2)⟩) fun heq =>
      not_le_of_gt (lt_of_le_of_lt hs.2 ht.2) (ht1_min ⟨⟨hs.1, le_trans hs.2 (le_trans ht.2.le ht1_S.1.2)⟩, heq⟩)
    have := hv_sq s ⟨hs.1, le_trans hs.2 (le_trans ht.2.le ht1_S.1.2)⟩
    rw [hvs, zero_pow (by norm_num)] at this; linarith [hGa_pos (w s) ⟨hw_nn s ⟨hs.1, le_trans hs.2 (le_trans ht.2.le ht1_S.1.2)⟩, hslt⟩]
  have hv_t1 : v t1 = 0 := by
    have hmax : IsLocalMax w t1 := by
      filter_upwards [Ioo_mem_nhds ht1_ioo.1 ht1_ioo.2] with s hs
      rw [ht1_S.2]; exact htstar_max ⟨hs.1.le, hs.2.le⟩
    exact hmax.hasDerivAt_eq_zero (hw_deriv t1 ht1_ioo)
  have hvt1_neg : f t1 * w t1 < 0 := by
    rw [ht1_S.2]; dsimp [f]
    have hcoef : x + a ^ (2 * q - 2) > 0 := by
      by_cases hx0 : 0 ≤ x
      · linarith [Real.rpow_pos_of_pos ha_pos (2 * q - 2)]
      · push Not at hx0
        have h0 : Ga 0 = (-x) * a ^ 2 * (a ^ (2 * q - 2) / (q * (-x)) - 1) := by
          dsimp [Ga]
          have ha_p : a ^ (2 * q) = a ^ (2 * q - 2) * a ^ 2 := by
            conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
            rw [Real.rpow_add ha_pos, show a ^ (2 : ℝ) = a ^ 2 by norm_cast]
          rw [zero_pow (by norm_num), Real.zero_rpow (by linarith), ha_p]
          have hne_a2 : a ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
          have hx_ne : x ≠ 0 := by linarith
          have hnx : -x ≠ 0 := by linarith
          field_simp [hq_pos.ne', hx_ne, hnx, ha_pos.ne', hne_a2]; ring
        rw [h0] at hGa_0
        have hgt1 : 1 < a ^ (2 * q - 2) / (q * (-x)) := by
          linarith [(mul_pos_iff_of_pos_left (mul_pos (by linarith : 0 < -x) (sq_pos_of_pos ha_pos))).mp hGa_0]
        have hqxa : q * (-x) < a ^ (2 * q - 2) := (one_lt_div (mul_pos hq_pos (by linarith : 0 < -x))).mp hgt1
        nlinarith
    exact mul_neg_of_neg_of_pos (by rw [ht1_S.2, show -a ^ (2 * q - 2) - x = -(x + a ^ (2 * q - 2)) by ring]; exact neg_lt_zero.mpr hcoef) ha_pos
  have hv_neg_right : ∀ t ∈ Set.Ioc t1 1, v t < 0 := by
    -- Right after t1, v'(t1) < 0 so v < 0; if v ever hits 0 again on (t1, 1], let s0 be the first zero:
    -- then v < 0 on (t1, s0) ⇒ v'(s0) ≥ 0, yet w(s0) = a ⇒ v'(s0) < 0, contradiction!
    have hnear : ∃ δ > 0, t1 + δ < 1 ∧ ∀ t ∈ Set.Ioc t1 (t1 + δ), v t < 0 := by
      have hdv := hv_deriv t1 ht1_ioo
      have hc_fw : ContinuousOn (fun s => f s * w s) (Set.Icc 0 1) := hf_c.mul hw_c
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hc_fw.continuousWithinAt ht1_S.1) (-(f t1 * w t1) / 2) (by linarith)
      let δ := min (η / 2) ((1 - t1) / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith [ht1_ioo.2])
      refine ⟨δ, hδ_pos, by linarith [min_le_right (η / 2) ((1 - t1) / 2), ht1_ioo.2], fun t ht => ?_⟩
      have h1 : v t = ∫ s in t1..t, f s * w s := by
        have hsub1 := (hODE t1 ht1_S.1).2; rw [hv_t1] at hsub1
        have hsub2 := (hODE t ⟨by linarith [ht1_ioo.1, ht.1], by linarith [ht.2, min_le_right (η / 2) ((1 - t1) / 2)]⟩).2
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((hc_fw.mono (Set.Icc_subset_Icc le_rfl ht1_S.1.2)).intervalIntegrable_of_Icc (μ := volume) ht1_S.1.1)
          ((hc_fw.mono (Set.Icc_subset_Icc ht1_S.1.1 (by linarith [ht.2, min_le_right (η / 2) ((1 - t1) / 2)]))).intervalIntegrable_of_Icc (μ := volume) ht.1.le)
        linarith
      rw [h1]
      have hpos_neg : 0 < ∫ s in t1..t, -(f s * w s) :=
        intervalIntegral.integral_pos ht.1
          ((hc_fw.mono (Set.Icc_subset_Icc ht1_S.1.1 (by linarith [ht.2, min_le_right (η / 2) ((1 - t1) / 2)]))).neg)
          (fun s hs => by
            have hds : dist s t1 < η := by rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2, ht.2, min_le_left (η / 2) ((1 - t1) / 2)]
            have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht1_ioo.1, hs.1], by linarith [hs.2, ht.2, min_le_right (η / 2) ((1 - t1) / 2)]⟩
            linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hη hsm hds : |f s * w s - f t1 * w t1| < -(f t1 * w t1) / 2)).2])
          ⟨t1, ⟨le_rfl, ht.1.le⟩, by linarith⟩
      rw [intervalIntegral.integral_neg] at hpos_neg; linarith
    obtain ⟨δ, hδ_pos, hδ_lt, hneg_d⟩ := hnear
    by_contra hbad; push Not at hbad
    obtain ⟨tb, htb, hvtb⟩ := hbad
    let Z := {t ∈ Set.Icc (t1 + δ) 1 | 0 ≤ v t}
    have hZ_comp : IsCompact Z := isCompact_Icc.of_isClosed_subset
      ((hv_c.mono (Set.Icc_subset_Icc (by linarith [ht1_ioo.1]) le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      (fun _ h => h.1)
    have htb_ge : t1 + δ ≤ tb := by by_contra hlt; push Not at hlt; linarith [hneg_d tb ⟨htb.1, hlt.le⟩]
    obtain ⟨s0, hs0_Z, hs0_min⟩ := hZ_comp.exists_isMinOn ⟨tb, ⟨htb_ge, htb.2⟩, hvtb⟩ continuousOn_id
    have hvs0_neg : ∀ s ∈ Set.Ioc t1 s0, s < s0 → v s < 0 := fun s hs hslt => by
      by_cases h1 : s ≤ t1 + δ
      · exact hneg_d s ⟨hs.1, h1⟩
      · by_contra hnn; push Not at hnn
        exact not_le_of_gt hslt (hs0_min ⟨⟨by linarith, le_trans hslt.le hs0_Z.1.2⟩, hnn⟩)
    have hvs0_0 : v s0 = 0 := le_antisymm (by
      have hseq_l : Tendsto (fun n : ℕ => s0 - δ / ((n : ℝ) + 2)) atTop (𝓝 s0) := by
        have hdiv : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := s0)).sub hdiv
      have hmem : ∀ n : ℕ, s0 - δ / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 := fun n =>
        ⟨by have : δ / ((n : ℝ) + 2) < δ := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
            linarith [ht1_ioo.1, hs0_Z.1.1], by linarith [hs0_Z.1.2, show 0 < δ / ((n : ℝ) + 2) by positivity]⟩
      exact le_of_tendsto ((hv_c.continuousWithinAt ⟨by linarith [ht1_ioo.1, hs0_Z.1.1], hs0_Z.1.2⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_l (Filter.Eventually.of_forall hmem)))
        (Filter.Eventually.of_forall fun n => (hvs0_neg _ ⟨by
          have : δ / ((n : ℝ) + 2) < δ := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
          linarith [hs0_Z.1.1], by linarith [show 0 < δ / ((n : ℝ) + 2) by positivity]⟩
          (by linarith [show 0 < δ / ((n : ℝ) + 2) by positivity])).le)) hs0_Z.2
    have hws0_eq : w s0 = a := by
      have := hv_sq s0 ⟨by linarith [ht1_ioo.1, hs0_Z.1.1], hs0_Z.1.2⟩
      rw [hvs0_0, zero_pow (by norm_num)] at this
      exact le_antisymm (htstar_max ⟨by linarith [ht1_ioo.1, hs0_Z.1.1], hs0_Z.1.2⟩) (by
        by_contra hlt; push Not at hlt
        linarith [hGa_pos (w s0) ⟨hw_nn s0 ⟨by linarith [ht1_ioo.1, hs0_Z.1.1], hs0_Z.1.2⟩, hlt⟩])
    have hs0_ioo : s0 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [ht1_ioo.1, hs0_Z.1.1], lt_of_le_of_ne hs0_Z.1.2 fun h => by rw [h, hw1] at hws0_eq; linarith⟩
    have hmin_w : w s0 = a := hws0_eq
    have hfs0_neg : f s0 * w s0 < 0 := by
      dsimp only [f] at hvt1_neg ⊢; rwa [hws0_eq, ← ht1_S.2]
    have hdv_s0 := hv_deriv s0 hs0_ioo
    have hge0 : 0 ≤ f s0 * w s0 := by
      have hslope := hdv_s0.tendsto_slope_zero_left
      have hnn : ∀ᶠ h : ℝ in 𝓝[<] 0, 0 ≤ h⁻¹ • (v (s0 + h) - v s0) := by
        filter_upwards [Ioo_mem_nhdsLT (show -(s0 - t1) < 0 by linarith [hs0_Z.1.1])] with h hh
        rw [smul_eq_mul, hvs0_0, sub_zero]
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hh.2.le) (hvs0_neg (s0 + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩ (by linarith [hh.2])).le
      exact ge_of_tendsto hslope hnn
    linarith
  -- Step 5: Change of variables on [0, t1] and [t1, 1] gives Φ_a(w t) = t (t ≤ t1), 1 - t (t ≥ t1), and t1 = 1/2!
  let Φa : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, (Real.sqrt (Ga r))⁻¹
  have hΦa_c : ContinuousOn Φa (Set.Icc 0 a) := by
    have := (hinv_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).continuousOn
    rwa [Set.uIcc_of_le ha_pos.le] at this
  have hΦa_left : ∀ t ∈ Set.Icc (0 : ℝ) t1, Φa (w t) = t := by
    have hstep : ∀ s ∈ Set.Ioo (0 : ℝ) t1, Φa (w s) = s := by
      have hd : ∀ s ∈ Set.Ioo (0 : ℝ) t1, HasDerivAt (fun r => Φa (w r)) 1 s := fun s hs => by
        have hws_pos : 0 < w s := hw_pos s ⟨hs.1, lt_trans hs.2 ht1_ioo.2⟩
        have hws_lt : w s < a := lt_of_le_of_ne (htstar_max ⟨hs.1.le, (lt_trans hs.2 ht1_ioo.2).le⟩) fun heq =>
          not_le_of_gt hs.2 (ht1_min ⟨⟨hs.1.le, (lt_trans hs.2 ht1_ioo.2).le⟩, heq⟩)
        have hGa_c : ContinuousOn (fun r => (Real.sqrt (Ga r))⁻¹) (Set.Ioo 0 a) :=
          (((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).sub
            (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)))).sqrt).inv₀
            fun r hr => (Real.sqrt_pos.mpr (hGa_pos r ⟨hr.1.le, hr.2⟩)).ne'
        have hΦd : HasDerivAt Φa ((Real.sqrt (Ga (w s)))⁻¹) (w s) :=
          intervalIntegral.integral_hasDerivAt_right
            (hinv_int.mono_set (by rw [Set.uIcc_of_le hws_pos.le, Set.uIcc_of_le ha_pos.le]; exact Set.Icc_subset_Icc le_rfl hws_lt.le))
            ⟨Set.Ioo 0 a, Ioo_mem_nhds hws_pos hws_lt, hGa_c.aestronglyMeasurable measurableSet_Ioo⟩
            (hGa_c.continuousAt (Ioo_mem_nhds hws_pos hws_lt))
        have hc := hΦd.comp s (hw_deriv s ⟨hs.1, lt_trans hs.2 ht1_ioo.2⟩)
        have hvs : v s = Real.sqrt (Ga (w s)) := by
          rw [← hv_sq s ⟨hs.1.le, (lt_trans hs.2 ht1_ioo.2).le⟩, Real.sqrt_sq (hv_pos_left s ⟨hs.1.le, hs.2⟩).le]
        rw [hvs, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hGa_pos (w s) ⟨hws_pos.le, hws_lt⟩)).ne'] at hc
        exact hc
      have hdiff0 : ∀ s ∈ Set.Ioo (0 : ℝ) t1, HasDerivAt (fun r => Φa (w r) - r) 0 s := fun s hs =>
        ((hd s hs).sub (hasDerivAt_id s)).congr_deriv (sub_self 1)
      have hc0 : ContinuousOn (fun r => Φa (w r) - r) (Set.Icc 0 t1) :=
        (hΦa_c.comp (hw_c.mono (Set.Icc_subset_Icc le_rfl ht1_S.1.2))
          fun s hs => ⟨hw_nn s ⟨hs.1, le_trans hs.2 ht1_S.1.2⟩, htstar_max ⟨hs.1, le_trans hs.2 ht1_S.1.2⟩⟩).sub continuousOn_id
      intro s hs
      have ht_half : t1 / 2 ∈ Set.Ioo (0 : ℝ) t1 := ⟨half_pos ht1_ioo.1, half_lt_self ht1_ioo.1⟩
      have hval : Φa (w s) - s = Φa (w (t1 / 2)) - t1 / 2 :=
        isOpen_Ioo.is_const_of_deriv_eq_zero (s := Set.Ioo (0 : ℝ) t1) isPreconnected_Ioo
          (fun r hr => (hdiff0 r hr).differentiableAt.differentiableWithinAt)
          (fun r hr => (hdiff0 r hr).deriv) hs ht_half
      have hlim0 : Tendsto (fun n : ℕ => Φa (w (t1 / ((n : ℝ) + 2))) - t1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have ht0 : Tendsto (fun n : ℕ => t1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h := (hc0.continuousWithinAt ⟨le_rfl, ht1_ioo.1.le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
            (Filter.Eventually.of_forall fun n : ℕ => ⟨div_nonneg ht1_ioo.1.le (by positivity), div_le_self ht1_ioo.1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩))
        simpa only [Function.comp_def, Φa, hw0, intervalIntegral.integral_same, sub_zero] using h
      have hconst_n : ∀ n : ℕ, Φa (w (t1 / 2)) - t1 / 2 = Φa (w (t1 / ((n : ℝ) + 2))) - t1 / ((n : ℝ) + 2) := fun n => by
        have hmem_n : t1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) t1 :=
          ⟨div_pos ht1_ioo.1 (by positivity), div_lt_self ht1_ioo.1 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
        exact (isOpen_Ioo.is_const_of_deriv_eq_zero (s := Set.Ioo (0 : ℝ) t1) isPreconnected_Ioo
          (fun r hr => (hdiff0 r hr).differentiableAt.differentiableWithinAt)
          (fun r hr => (hdiff0 r hr).deriv) hmem_n ht_half).symm
      have hC0 : Φa (w (t1 / 2)) - t1 / 2 = 0 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr hconst_n) hlim0
      exact sub_eq_zero.mp (hval.trans hC0)
    intro t ht
    have hcomp_c : ContinuousOn (fun r => Φa (w r)) (Set.Icc 0 t1) :=
      hΦa_c.comp (hw_c.mono (Set.Icc_subset_Icc le_rfl ht1_S.1.2))
        fun s hs => ⟨hw_nn s ⟨hs.1, le_trans hs.2 ht1_S.1.2⟩, htstar_max ⟨hs.1, le_trans hs.2 ht1_S.1.2⟩⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · simp [Φa, hw0]
    · rcases eq_or_lt_of_le ht.2 with ht_eq | h1
      · rw [ht_eq]
        have hseq : Tendsto (fun n : ℕ => t1 - t1 / ((n : ℝ) + 2)) atTop (𝓝 t1) := by
          have hdiv : Tendsto (fun n : ℕ => t1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
          simpa using (tendsto_const_nhds (x := t1)).sub hdiv
        have hmem_ioo : ∀ n : ℕ, t1 - t1 / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) t1 := fun n =>
          ⟨sub_pos.mpr (div_lt_self ht1_ioo.1 (by linarith [Nat.cast_nonneg (α := ℝ) n])),
           sub_lt_self t1 (div_pos ht1_ioo.1 (by positivity))⟩
        exact tendsto_nhds_unique
          ((hcomp_c.continuousWithinAt ⟨ht1_ioo.1.le, le_rfl⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun n : ℕ => t1 - t1 / ((n : ℝ) + 2)) hseq
              (Filter.Eventually.of_forall fun n => ⟨(hmem_ioo n).1.le, (hmem_ioo n).2.le⟩)))
          (hseq.congr fun n => (hstep _ (hmem_ioo n)).symm)
      · exact hstep t ⟨h0, h1⟩
  have hΦa_right : ∀ t ∈ Set.Icc t1 1, Φa (w t) = 1 - t := by
    have hstep : ∀ s ∈ Set.Ioo t1 1, Φa (w s) = 1 - s := by
      have hd : ∀ s ∈ Set.Ioo t1 1, HasDerivAt (fun r => Φa (w r)) (-1) s := fun s hs => by
        have hws_pos : 0 < w s := hw_pos s ⟨lt_trans ht1_ioo.1 hs.1, hs.2⟩
        have hws_lt : w s < a := by
          by_contra hge; have heq : w s = a := le_antisymm (htstar_max ⟨by linarith [ht1_ioo.1, hs.1], hs.2.le⟩) (not_lt.mp hge)
          have := hv_sq s ⟨by linarith [ht1_ioo.1, hs.1], hs.2.le⟩; rw [heq] at this
          have hGa_a : Ga a = 0 := by dsimp [Ga]; ring
          rw [hGa_a] at this; linarith [hv_neg_right s ⟨hs.1, hs.2.le⟩, sq_pos_of_neg (hv_neg_right s ⟨hs.1, hs.2.le⟩)]
        have hGa_c : ContinuousOn (fun r => (Real.sqrt (Ga r))⁻¹) (Set.Ioo 0 a) :=
          (((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).sub
            (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)))).sqrt).inv₀
            fun r hr => (Real.sqrt_pos.mpr (hGa_pos r ⟨hr.1.le, hr.2⟩)).ne'
        have hΦd : HasDerivAt Φa ((Real.sqrt (Ga (w s)))⁻¹) (w s) :=
          intervalIntegral.integral_hasDerivAt_right
            (hinv_int.mono_set (by rw [Set.uIcc_of_le hws_pos.le, Set.uIcc_of_le ha_pos.le]; exact Set.Icc_subset_Icc le_rfl hws_lt.le))
            ⟨Set.Ioo 0 a, Ioo_mem_nhds hws_pos hws_lt, hGa_c.aestronglyMeasurable measurableSet_Ioo⟩
            (hGa_c.continuousAt (Ioo_mem_nhds hws_pos hws_lt))
        have hc := hΦd.comp s (hw_deriv s ⟨lt_trans ht1_ioo.1 hs.1, hs.2⟩)
        have hvs : v s = -Real.sqrt (Ga (w s)) := by
          have := hv_sq s ⟨by linarith [ht1_ioo.1, hs.1], hs.2.le⟩
          rw [← this, Real.sqrt_sq_eq_abs, abs_of_neg (hv_neg_right s ⟨hs.1, hs.2.le⟩), neg_neg]
        rw [hvs, mul_neg, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hGa_pos (w s) ⟨hws_pos.le, hws_lt⟩)).ne'] at hc
        exact hc
      have hdiff0 : ∀ s ∈ Set.Ioo t1 1, HasDerivAt (fun r => Φa (w r) + r) 0 s := fun s hs =>
        ((hd s hs).add (hasDerivAt_id s)).congr_deriv (by ring)
      have hc0 : ContinuousOn (fun r => Φa (w r) + r) (Set.Icc t1 1) :=
        (hΦa_c.comp (hw_c.mono (Set.Icc_subset_Icc ht1_S.1.1 le_rfl))
          fun s hs => ⟨hw_nn s ⟨le_trans ht1_S.1.1 hs.1, hs.2⟩, htstar_max ⟨le_trans ht1_S.1.1 hs.1, hs.2⟩⟩).add continuousOn_id
      have hlim1 : Tendsto (fun n : ℕ => Φa (w (1 - (1 - t1) / ((n : ℝ) + 2))) + (1 - (1 - t1) / ((n : ℝ) + 2))) atTop (𝓝 1) := by
        have ht1 : Tendsto (fun n : ℕ => 1 - (1 - t1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          have hdiv : Tendsto (fun n : ℕ => (1 - t1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
        have h := (hc0.continuousWithinAt ⟨ht1_ioo.2.le, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1
            (Filter.Eventually.of_forall fun n : ℕ => ⟨by
              have h1m : 0 < 1 - t1 := by linarith [ht1_ioo.2]
              have : (1 - t1) / ((n : ℝ) + 2) ≤ 1 - t1 := div_le_self h1m.le (by linarith [Nat.cast_nonneg (α := ℝ) n]); linarith,
              by have h1m : 0 < 1 - t1 := by linarith [ht1_ioo.2]
                 linarith [div_pos h1m (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩))
        simpa only [Function.comp_def, Φa, hw1, intervalIntegral.integral_same, zero_add] using h
      have ht_mid : (t1 + 1) / 2 ∈ Set.Ioo t1 1 := ⟨by linarith [ht1_ioo.2], by linarith [ht1_ioo.2]⟩
      have hconst1 : ∀ n : ℕ, Φa (w ((t1 + 1) / 2)) + (t1 + 1) / 2 = Φa (w (1 - (1 - t1) / ((n : ℝ) + 2))) + (1 - (1 - t1) / ((n : ℝ) + 2)) := fun n => by
        have h1m : 0 < 1 - t1 := by linarith [ht1_ioo.2]
        have hmem_n : 1 - (1 - t1) / ((n : ℝ) + 2) ∈ Set.Ioo t1 1 :=
          ⟨by linarith [div_lt_self h1m (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)],
           by linarith [div_pos h1m (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
        exact (isOpen_Ioo.is_const_of_deriv_eq_zero (s := Set.Ioo t1 1) isPreconnected_Ioo
          (fun r hr => (hdiff0 r hr).differentiableAt.differentiableWithinAt)
          (fun r hr => (hdiff0 r hr).deriv) hmem_n ht_mid).symm
      have hC1 : Φa (w ((t1 + 1) / 2)) + (t1 + 1) / 2 = 1 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr hconst1) hlim1
      intro s hs
      have hval : Φa (w s) + s = Φa (w ((t1 + 1) / 2)) + (t1 + 1) / 2 :=
        isOpen_Ioo.is_const_of_deriv_eq_zero (s := Set.Ioo t1 1) isPreconnected_Ioo
          (fun r hr => (hdiff0 r hr).differentiableAt.differentiableWithinAt)
          (fun r hr => (hdiff0 r hr).deriv) hs ht_mid
      linarith [hval, hC1]
    intro t ht
    have hcomp_c : ContinuousOn (fun r => Φa (w r)) (Set.Icc t1 1) :=
      hΦa_c.comp (hw_c.mono (Set.Icc_subset_Icc ht1_S.1.1 le_rfl))
        fun s hs => ⟨hw_nn s ⟨le_trans ht1_S.1.1 hs.1, hs.2⟩, htstar_max ⟨le_trans ht1_S.1.1 hs.1, hs.2⟩⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · simp [Φa, hw1]
    · rcases eq_or_lt_of_le ht.1 with rfl | h0
      · have hseq : Tendsto (fun n : ℕ => t1 + (1 - t1) / ((n : ℝ) + 2)) atTop (𝓝 t1) := by
          have hdiv : Tendsto (fun n : ℕ => (1 - t1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using (tendsto_const_nhds (x := t1)).add hdiv
        exact tendsto_nhds_unique
          ((hcomp_c.continuousWithinAt ⟨le_rfl, ht1_ioo.2.le⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq (Filter.Eventually.of_forall fun n : ℕ =>
              ⟨by linarith [show 0 < (1 - t1) / ((n : ℝ) + 2) by positivity],
               by have : (1 - t1) / ((n : ℝ) + 2) ≤ 1 - t1 := div_le_self (by linarith [ht1_ioo.2]) (by linarith [Nat.cast_nonneg (α := ℝ) n]); linarith⟩)))
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hseq).congr fun n : ℕ =>
            (hstep _ ⟨by have h1m : 0 < 1 - t1 := by linarith [ht1_ioo.2]
                         linarith [div_pos h1m (by positivity : (0 : ℝ) < (n : ℝ) + 2)],
              by have h1m : 0 < 1 - t1 := by linarith [ht1_ioo.2]
                 have : (1 - t1) / ((n : ℝ) + 2) < 1 - t1 := div_lt_self h1m (by linarith [Nat.cast_nonneg (α := ℝ) n]); linarith⟩).symm)
      · exact hstep t ⟨h0, h1⟩
  have hΦa_a : Φa a = 1 / 2 := by
    have h1 := hΦa_left t1 ⟨ht1_ioo.1.le, le_rfl⟩; rw [ht1_S.2] at h1
    have h2 := hΦa_right t1 ⟨le_rfl, ht1_ioo.2.le⟩; rw [ht1_S.2] at h2
    linarith
  have ht1_eq : t1 = 1 / 2 := by
    have h1 := hΦa_left t1 ⟨ht1_ioo.1.le, le_rfl⟩; rw [ht1_S.2, hΦa_a] at h1; exact h1.symm
  -- Step 6: Uniqueness a = a_ref from V1_existsUnique / V3_existsUnique / x = 0!
  have ha_eq : a = a_ref := by
    by_cases hx0 : 0 < x
    · have hcov : ∀ α : ℝ, 0 < α →
          ∫ u in (0 : ℝ)..α, (Real.sqrt ((x * α ^ 2 + 1 / q * α ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)))⁻¹ =
          V1 p x α / Real.sqrt x := fun α hα => by
        have hcongr : ∫ u in (0 : ℝ)..α, (Real.sqrt ((x * α ^ 2 + 1 / q * α ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)))⁻¹ =
            (Real.sqrt x * α)⁻¹ * ∫ u in (0 : ℝ)..α,
              (Real.sqrt ((1 - (u / α) ^ 2) + α ^ (2 * q - 2) / (q * x) * (1 - (u / α) ^ (2 * q))))⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le hα.le] at hu
          have hα_p : α ^ (2 * q) = α ^ (2 * q - 2) * α ^ 2 := by
            conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
            rw [Real.rpow_add hα, show α ^ (2 : ℝ) = α ^ 2 by norm_cast]
          have hfac : (x * α ^ 2 + 1 / q * α ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q) =
              x * α ^ 2 * ((1 - (u / α) ^ 2) + α ^ (2 * q - 2) / (q * x) * (1 - (u / α) ^ (2 * q))) := by
            rw [Real.div_rpow hu.1 hα.le, hα_p]
            have hne_a2 : α ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
            field_simp [hq_pos.ne', hx0.ne', hα.ne', hne_a2]; ring
          rw [hfac, Real.sqrt_mul (by positivity),
              show Real.sqrt (x * α ^ 2) = Real.sqrt x * α by rw [Real.sqrt_mul hx0.le, Real.sqrt_sq hα.le], mul_inv]
        rw [hcongr]
        have h2 := intervalIntegral.integral_comp_div
          (fun t => (Real.sqrt ((1 - t ^ 2) + α ^ (2 * q - 2) / (q * x) * (1 - t ^ (2 * q))))⁻¹) hα.ne' (a := 0) (b := α)
        simp only [zero_div, div_self hα.ne', smul_eq_mul] at h2
        rw [h2]; change (Real.sqrt x * α)⁻¹ * (α * V1 p x α) = _
        field_simp [hα.ne', (Real.sqrt_pos.mpr hx0).ne']
      have hV1_a : V1 p x a = Real.sqrt x / (2 * 1) := by
        have h : 1 / 2 = V1 p x a / Real.sqrt x := hΦa_a.symm.trans (hcov a ha_pos)
        field_simp [(Real.sqrt_pos.mpr hx0).ne'] at h ⊢; linarith
      have hV1_r : V1 p x a_ref = Real.sqrt x / (2 * 1) := by
        have h : 1 / 2 = V1 p x a_ref / Real.sqrt x := hperiod_ref.symm.trans (hcov a_ref ha_ref_pos)
        field_simp [(Real.sqrt_pos.mpr hx0).ne'] at h ⊢; linarith
      exact (V1_existsUnique (m := 1) hp (by norm_num) hx0 (by simpa using hx_lt)).unique ⟨ha_pos, hV1_a⟩ ⟨ha_ref_pos, hV1_r⟩
    · by_cases hx_eq : x = 0
      · have hcov : ∀ α : ℝ, 0 < α →
            ∫ u in (0 : ℝ)..α, (Real.sqrt ((0 * α ^ 2 + 1 / q * α ^ (2 * q)) - 0 * u ^ 2 - 1 / q * u ^ (2 * q)))⁻¹ =
            Real.sqrt q / α ^ (q - 1) * I0 p := fun α hα => by
          have hsq : Real.sqrt (α ^ (2 * q) / q) = α ^ q / Real.sqrt q := by
            rw [Real.sqrt_div (by positivity), show α ^ (2 * q) = (α ^ q) ^ 2 by
              rw [← Real.rpow_natCast (α ^ q) 2, Nat.cast_ofNat, ← Real.rpow_mul hα.le]; ring_nf,
              Real.sqrt_sq (Real.rpow_nonneg hα.le _)]
          have hcongr : ∫ u in (0 : ℝ)..α, (Real.sqrt ((0 * α ^ 2 + 1 / q * α ^ (2 * q)) - 0 * u ^ 2 - 1 / q * u ^ (2 * q)))⁻¹ =
              (Real.sqrt q / α ^ q) * ∫ u in (0 : ℝ)..α, (Real.sqrt (1 - (u / α) ^ (2 * q)))⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le hα.le] at hu
            have hfac : (0 * α ^ 2 + 1 / q * α ^ (2 * q)) - 0 * u ^ 2 - 1 / q * u ^ (2 * q) =
                α ^ (2 * q) / q * (1 - (u / α) ^ (2 * q)) := by
              rw [Real.div_rpow hu.1 hα.le]; field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hα (2 * q)).ne']; ring
            rw [hfac, Real.sqrt_mul (by positivity), hsq, mul_inv, inv_div]
          rw [hcongr]
          have h2 := intervalIntegral.integral_comp_div (fun t => (Real.sqrt (1 - t ^ (2 * q)))⁻¹) hα.ne' (a := 0) (b := α)
          simp only [zero_div, div_self hα.ne', smul_eq_mul] at h2
          rw [h2]; change (Real.sqrt q / α ^ q) * (α * I0 p) = _
          rw [show α ^ q = α ^ (q - 1) * α by rw [Real.rpow_sub hα, Real.rpow_one]; field_simp [hα.ne']]
          field_simp [hα.ne', (Real.rpow_pos_of_pos hα (q - 1)).ne']
        have h1 : Real.sqrt q / a ^ (q - 1) * I0 p = 1 / 2 := by rw [← hcov a ha_pos]; simpa [Φa, Ga, hx_eq, one_div] using hΦa_a
        have h2 : Real.sqrt q / a_ref ^ (q - 1) * I0 p = 1 / 2 := by rw [← hcov a_ref ha_ref_pos]; simpa [hx_eq, one_div] using hperiod_ref
        have hI0_ne : I0 p ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; norm_num at h1
        have heq_qm1 : a ^ (q - 1) = a_ref ^ (q - 1) := by
          have := h1.trans h2.symm
          have h3 := mul_right_cancel₀ hI0_ne this
          exact mul_left_cancel₀ (Real.sqrt_pos.mpr hq_pos).ne' (by simpa [div_eq_mul_inv] using h3)
        have hpow := congrArg (· ^ (p - 1)) heq_qm1
        have hinv : ∀ u : ℝ, 0 < u → (u ^ (q - 1)) ^ (p - 1) = u := fun u hu => by
          rw [← Real.rpow_mul hu.le]
          have : (q - 1) * (p - 1) = 1 := by dsimp [q]; unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith]; ring
          rw [this, Real.rpow_one]
        rwa [hinv a ha_pos, hinv a_ref ha_ref_pos] at hpow
      · have hd : 0 < -x := by linarith [lt_of_le_of_ne (not_lt.mp hx0) hx_eq]
        have hcov : ∀ α : ℝ, 0 < α →
            ∫ u in (0 : ℝ)..α, (Real.sqrt ((x * α ^ 2 + 1 / q * α ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)))⁻¹ =
            V3 p (-x) α / Real.sqrt (-x) := fun α hα => by
          have hcongr : ∫ u in (0 : ℝ)..α, (Real.sqrt ((x * α ^ 2 + 1 / q * α ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)))⁻¹ =
              (Real.sqrt (-x) * α)⁻¹ * ∫ u in (0 : ℝ)..α,
                (Real.sqrt (α ^ (2 * q - 2) / (q * (-x)) * (1 - (u / α) ^ (2 * q)) - (1 - (u / α) ^ 2)))⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le hα.le] at hu
            have hα_p : α ^ (2 * q) = α ^ (2 * q - 2) * α ^ 2 := by
              conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
              rw [Real.rpow_add hα, show α ^ (2 : ℝ) = α ^ 2 by norm_cast]
            have hfac : (x * α ^ 2 + 1 / q * α ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q) =
                (-x) * α ^ 2 * (α ^ (2 * q - 2) / (q * (-x)) * (1 - (u / α) ^ (2 * q)) - (1 - (u / α) ^ 2)) := by
              rw [Real.div_rpow hu.1 hα.le, hα_p]
              have hne_a2 : α ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
              field_simp [hq_pos.ne', hd.ne', hα.ne', hne_a2]; ring
            rw [hfac, Real.sqrt_mul (by positivity),
                show Real.sqrt ((-x) * α ^ 2) = Real.sqrt (-x) * α by rw [Real.sqrt_mul hd.le, Real.sqrt_sq hα.le], mul_inv]
          rw [hcongr]
          have h2 := intervalIntegral.integral_comp_div
            (fun t => (Real.sqrt (α ^ (2 * q - 2) / (q * (-x)) * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) hα.ne' (a := 0) (b := α)
          simp only [zero_div, div_self hα.ne', smul_eq_mul] at h2
          rw [h2]; change (Real.sqrt (-x) * α)⁻¹ * (α * V3 p (-x) α) = _
          field_simp [hα.ne', (Real.sqrt_pos.mpr hd).ne']
        have hgt_mem : ∀ α : ℝ, 0 < α →
            0 < (x * α ^ 2 + 1 / q * α ^ (2 * q)) → (q * (-x)) ^ ((p - 1) / 2) < α := fun α hα hpos0 => by
          have hα_p : α ^ (2 * q) = α ^ (2 * q - 2) * α ^ 2 := by
            conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
            rw [Real.rpow_add hα, show α ^ (2 : ℝ) = α ^ 2 by norm_cast]
          rw [hα_p] at hpos0
          have hgt_q : q * (-x) < α ^ (2 * q - 2) := by
            have h1 : 0 < α ^ 2 * (α ^ (2 * q - 2) / q + x) := by
              rw [show α ^ 2 * (α ^ (2 * q - 2) / q + x) = x * α ^ 2 + 1 / q * (α ^ (2 * q - 2) * α ^ 2) by ring]; exact hpos0
            have h2 := (mul_pos_iff_of_pos_left (sq_pos_of_pos hα)).mp h1
            have h3 := mul_lt_mul_of_pos_left (show -x < α ^ (2 * q - 2) / q by linarith) hq_pos
            rw [mul_div_cancel₀ _ hq_pos.ne'] at h3; linarith
          calc (q * (-x)) ^ ((p - 1) / 2) < (α ^ (2 * q - 2)) ^ ((p - 1) / 2) :=
                Real.rpow_lt_rpow (by positivity) hgt_q (by linarith)
            _ = α := by
                rw [← Real.rpow_mul hα.le, show 2 * q - 2 = 2 / (p - 1) from two_conjExp_sub_two hp,
                    show (2 / (p - 1)) * ((p - 1) / 2) = 1 by field_simp [show p - 1 ≠ 0 by linarith], Real.rpow_one]
        have hmem_a : (q * (-x)) ^ ((p - 1) / 2) < a := hgt_mem a ha_pos (by
          simpa [Ga, zero_pow (by norm_num : 2 ≠ 0), Real.zero_rpow (by linarith : 2 * q ≠ 0)] using hGa_0)
        have hmem_r : (q * (-x)) ^ ((p - 1) / 2) < a_ref := ha_ref_gt (by linarith)
        have hV3_a : V3 p (-x) a = Real.sqrt (-x) / (2 * 1) := by
          have h : 1 / 2 = V3 p (-x) a / Real.sqrt (-x) := hΦa_a.symm.trans (hcov a ha_pos)
          field_simp [(Real.sqrt_pos.mpr hd).ne'] at h ⊢; linarith
        have hV3_r : V3 p (-x) a_ref = Real.sqrt (-x) / (2 * 1) := by
          have h : 1 / 2 = V3 p (-x) a_ref / Real.sqrt (-x) := hperiod_ref.symm.trans (hcov a_ref ha_ref_pos)
          field_simp [(Real.sqrt_pos.mpr hd).ne'] at h ⊢; linarith
        exact (V3_existsUnique (m := 1) hp (by norm_num) hd).unique ⟨hmem_a, hV3_a⟩ ⟨hmem_r, hV3_r⟩
  subst ha_eq
  refine fun t ht => ⟨htstar_max ht, fun hle => ?_, fun hge => ?_⟩
  · simpa [Φa, Ga] using hΦa_left t ⟨ht.1, by linarith⟩
  · simpa [Φa, Ga] using hΦa_right t ⟨by linarith, ht.2⟩


-- Derivative of |a + ε b|^(2q) at ε = 0 for q > 1, and integral differentiation on [0,1]
private lemma hasDerivAt_integral_abs_rpow {q : ℝ} {w φ : ℝ → ℝ}
    (hq : 1 < q) (hw_c : ContinuousOn w (Set.Icc 0 1)) (hφ_c : ContinuousOn φ (Set.Icc 0 1)) :
    HasDerivAt (fun ε : ℝ => ∫ t in (0 : ℝ)..1, |w t + ε * φ t| ^ (2 * q))
      (2 * q * ∫ t in (0 : ℝ)..1, |w t| ^ (2 * q - 2) * w t * φ t) 0 := by
  have h2q : 1 < 2 * q := by linarith
  have hpt : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ => |a + ε * b| ^ (2 * q)) (2 * q * |a| ^ (2 * q - 2) * a * b) 0 := by
    intro a b
    have hfun_d : ∀ u : ℝ, HasDerivAt (fun s : ℝ => |s| ^ (2 * q)) (2 * q * |u| ^ (2 * q - 2) * u) u := fun u => by
      rcases lt_trichotomy u 0 with hneg | rfl | hpos
      · have heq : (fun s : ℝ => |s| ^ (2 * q)) =ᶠ[𝓝 u] fun s => (-s) ^ (2 * q) := by
          filter_upwards [Iio_mem_nhds hneg] with s hs; rw [abs_of_neg hs]
        have hd := (Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl (by linarith : -u ≠ 0))).comp u (hasDerivAt_id u).neg
        have hval : 2 * q * (-u) ^ (2 * q - 1) * (-1) = 2 * q * |u| ^ (2 * q - 2) * u := by
          rw [abs_of_neg hneg, show 2 * q - 1 = (2 * q - 2) + 1 by ring, Real.rpow_add (by linarith : 0 < -u), Real.rpow_one]
          ring
        exact (hd.congr_deriv hval).congr_of_eventuallyEq heq
      · rw [mul_zero, hasDerivAt_iff_tendsto_slope_zero]
        have hlim : Tendsto (fun t : ℝ => |t| ^ (2 * q - 1)) (𝓝[≠] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ => |t| ^ (2 * q - 1)) := continuous_abs.rpow_const fun _ => Or.inr (by linarith)
          have h0 : |((0 : ℝ))| ^ (2 * q - 1) = 0 := by simp [Real.zero_rpow (by linarith : 2 * q - 1 ≠ 0)]
          have h := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
          rwa [h0] at h
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr' (f₂ := fun t => ‖t⁻¹ • (|0 + t| ^ (2 * q) - |0| ^ (2 * q))‖) ?_)
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [smul_eq_mul, zero_add, abs_zero, Real.zero_rpow (by linarith : 2 * q ≠ 0), sub_zero,
          Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
        have hp : 0 < |t| := abs_pos.mpr ht
        have hpow : |t| ^ (2 * q) = |t| ^ (2 * q - 1) * |t| := by
          conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by ring]
          rw [Real.rpow_add hp, Real.rpow_one]
        rw [hpow]; field_simp [hp.ne']
      · have heq : (fun s : ℝ => |s| ^ (2 * q)) =ᶠ[𝓝 u] fun s => s ^ (2 * q) := by
          filter_upwards [Ioi_mem_nhds hpos] with s hs; rw [abs_of_pos hs]
        have hd := Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl hpos.ne')
        have hval : 2 * q * u ^ (2 * q - 1) = 2 * q * |u| ^ (2 * q - 2) * u := by
          rw [abs_of_pos hpos, show 2 * q - 1 = (2 * q - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]; ring
        exact (hd.congr_deriv hval).congr_of_eventuallyEq heq
    have hd := (hfun_d (a + 0 * b)).comp 0 ((hasDerivAt_const 0 a).add ((hasDerivAt_id 0).mul_const b))
    exact hd.congr_deriv (by ring)
  -- Use MVT bound for difference quotients on |ε| ≤ 1: |f_ε'(t)| ≤ 2 q (M_w + M_φ)^(2q - 1) * M_φ
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.bddAbove_image hw_c.abs
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.bddAbove_image hφ_c.abs
  let M := max Mw 0 + max Mφ 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let bound : ℝ := 2 * q * M ^ (2 * q - 1) * (max Mφ 0)
  have hslope_bd : ∀ ε : ℝ, |ε| ≤ 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(|w t + ε * φ t| ^ (2 * q) - |w t| ^ (2 * q))| ≤ bound * |ε| := by
    intro ε hε t ht
    have hwt : |w t| ≤ max Mw 0 := (hMw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have hφt : |φ t| ≤ max Mφ 0 := (hMφ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have hpt_d : ∀ s : ℝ, HasDerivAt (fun r : ℝ => |w t + r * φ t| ^ (2 * q))
        (2 * q * |w t + s * φ t| ^ (2 * q - 2) * (w t + s * φ t) * φ t) s := fun s => by
      rcases lt_trichotomy (w t + s * φ t) 0 with hneg | hz | hpos
      · have heq : (fun r : ℝ => |w t + r * φ t| ^ (2 * q)) =ᶠ[𝓝 s] fun r => (-(w t + r * φ t)) ^ (2 * q) := by
          filter_upwards [(continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually (Iio_mem_nhds hneg)] with r hr
          dsimp only [Pi.add_apply, Pi.mul_apply, id_eq] at hr; rw [abs_of_neg hr]
        have hd := (Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl (by linarith : -(w t + s * φ t) ≠ 0))).comp s
          (((hasDerivAt_const s (w t)).add ((hasDerivAt_id s).mul_const (φ t))).neg)
        have hval : 2 * q * (-(w t + s * φ t)) ^ (2 * q - 1) * -(0 + 1 * φ t) =
            2 * q * |w t + s * φ t| ^ (2 * q - 2) * (w t + s * φ t) * φ t := by
          rw [abs_of_neg hneg, show 2 * q - 1 = (2 * q - 2) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]; ring
        exact (hd.congr_deriv hval).congr_of_eventuallyEq heq
      · rw [hz, abs_zero, Real.zero_rpow (by linarith : 2 * q - 2 ≠ 0), mul_zero, zero_mul, hasDerivAt_iff_tendsto_slope_zero]
        have hlim : Tendsto (fun r : ℝ => |r * φ t| ^ (2 * q - 1) * |φ t|) (𝓝[≠] 0) (𝓝 0) := by
          have hc : Continuous (fun r : ℝ => |r * φ t| ^ (2 * q - 1) * |φ t|) :=
            ((continuous_id.mul continuous_const).abs.rpow_const fun _ => Or.inr (by linarith)).mul continuous_const
          have h0 : |(0 : ℝ) * φ t| ^ (2 * q - 1) * |φ t| = 0 := by simp [Real.zero_rpow (by linarith : 2 * q - 1 ≠ 0)]
          have h := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
          rwa [h0] at h
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp only [smul_eq_mul, add_mul, mul_comm s, ← add_assoc, hz, zero_add, abs_zero,
          Real.zero_rpow (by linarith : 2 * q ≠ 0), sub_zero, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        by_cases hφ0 : φ t = 0
        · simp [hφ0, Real.zero_rpow (by linarith : 2 * q ≠ 0)]
        · have hp : 0 < |r * φ t| := abs_pos.mpr (mul_ne_zero hr hφ0)
          have hrp : 0 < |r| := abs_pos.mpr hr
          have hpow : |r * φ t| ^ (2 * q) = |r * φ t| ^ (2 * q - 1) * |r * φ t| := by
            conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by ring]
            rw [Real.rpow_add hp, Real.rpow_one]
          rw [show w t + φ t * s = 0 by linarith, zero_add, abs_zero, Real.zero_rpow (by linarith : 2 * q ≠ 0), sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hpow, abs_mul]
          field_simp [hrp.ne']
      · have heq : (fun r : ℝ => |w t + r * φ t| ^ (2 * q)) =ᶠ[𝓝 s] fun r => (w t + r * φ t) ^ (2 * q) := by
          filter_upwards [(continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually (Ioi_mem_nhds hpos)] with r hr
          dsimp only [Pi.add_apply, Pi.mul_apply, id_eq] at hr; rw [abs_of_pos hr]
        have hd := (Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl hpos.ne')).comp s
          ((hasDerivAt_const s (w t)).add ((hasDerivAt_id s).mul_const (φ t)))
        have hval : 2 * q * (w t + s * φ t) ^ (2 * q - 1) * (0 + 1 * φ t) =
            2 * q * |w t + s * φ t| ^ (2 * q - 2) * (w t + s * φ t) * φ t := by
          rw [abs_of_pos hpos, show 2 * q - 1 = (2 * q - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]; ring
        exact (hd.congr_deriv hval).congr_of_eventuallyEq heq
    have hderiv_bd : ∀ s ∈ Set.uIcc 0 ε,
        ‖deriv (fun r : ℝ => |w t + r * φ t| ^ (2 * q)) s‖ ≤ bound := by
      intro s hs
      have hs_abs : |s| ≤ 1 := by
        rcases le_total 0 ε with h | h
        · rw [Set.uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1]; exact hs.2.trans (by rwa [abs_of_nonneg h] at hε)
        · rw [Set.uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2]; linarith [hs.1, (abs_le.mp hε).1]
      rw [(hpt_d s).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * q),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have harg_le : |w t + s * φ t| ≤ M := by
        calc |w t + s * φ t| ≤ |w t| + |s| * |φ t| := by simpa [abs_mul] using abs_add_le (w t) (s * φ t)
          _ ≤ max Mw 0 + 1 * max Mφ 0 := by gcongr
          _ ≤ M := by dsimp [M]; linarith
      have hpow_le : |w t + s * φ t| ^ (2 * q - 2) * |w t + s * φ t| ≤ M ^ (2 * q - 1) := by
        rcases eq_or_lt_of_le (abs_nonneg (w t + s * φ t)) with h0 | hp
        · rw [← h0, mul_zero]; positivity
        · rw [show 2 * q - 1 = (2 * q - 2) + 1 by ring, Real.rpow_add hM_pos, Real.rpow_one]
          exact mul_le_mul (Real.rpow_le_rpow hp.le harg_le (by linarith)) harg_le hp.le (Real.rpow_nonneg hM_pos.le _)
      calc 2 * q * |w t + s * φ t| ^ (2 * q - 2) * |w t + s * φ t| * |φ t|
          = 2 * q * (|w t + s * φ t| ^ (2 * q - 2) * |w t + s * φ t|) * |φ t| := by ring
        _ ≤ 2 * q * M ^ (2 * q - 1) * max Mφ 0 := by gcongr
    have hmvt := (convex_uIcc 0 ε).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun s _ => (hpt_d s).differentiableAt) hderiv_bd Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [Real.norm_eq_abs] using hmvt
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hRHS : (2 * q * ∫ t in (0 : ℝ)..1, |w t| ^ (2 * q - 2) * w t * φ t) =
      ∫ t in (0 : ℝ)..1, 2 * q * |w t| ^ (2 * q - 2) * w t * φ t := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
  rw [hRHS]
  have hEq : ∀ ε : ℝ, ε • ((∫ t in (0 : ℝ)..1, |w t + ε * φ t| ^ (2 * q)) -
        ∫ t in (0 : ℝ)..1, |w t| ^ (2 * q)) =
      ∫ t in (0 : ℝ)..1, ε • (|w t + ε * φ t| ^ (2 * q) - |w t| ^ (2 * q)) := fun ε => by
    rw [← intervalIntegral.integral_sub
          (f := fun t => |w t + ε * φ t| ^ (2 * q)) (g := fun t => |w t| ^ (2 * q))
          (((hw_c.add (continuousOn_const.mul hφ_c)).abs.rpow_const fun _ _ => Or.inr (by linarith)).intervalIntegrable_of_Icc (by norm_num))
          ((hw_c.abs.rpow_const fun _ _ => Or.inr (by linarith)).intervalIntegrable_of_Icc (by norm_num)),
        ← intervalIntegral.integral_smul]
  simp_rw [smul_eq_mul, zero_add, zero_mul, add_zero]
  have hfn_eq : (fun ε : ℝ => ε⁻¹ * ((∫ t in (0 : ℝ)..1, |w t + ε * φ t| ^ (2 * q)) -
        ∫ t in (0 : ℝ)..1, |w t| ^ (2 * q))) =
      fun ε => ∫ t in Set.Ioc (0 : ℝ) 1, ε⁻¹ * (|w t + ε * φ t| ^ (2 * q) - |w t| ^ (2 * q)) := by
    ext ε
    rw [← intervalIntegral.integral_sub
          (f := fun t => |w t + ε * φ t| ^ (2 * q)) (g := fun t => |w t| ^ (2 * q))
          (((hw_c.add (continuousOn_const.mul hφ_c)).abs.rpow_const fun _ _ => Or.inr (by linarith)).intervalIntegrable_of_Icc (by norm_num))
          ((hw_c.abs.rpow_const fun _ _ => Or.inr (by linarith)).intervalIntegrable_of_Icc (by norm_num)),
        ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num)]
  rw [hfn_eq, intervalIntegral.integral_of_le (by norm_num)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => bound) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · exact Filter.Eventually.of_forall fun ε =>
      ((((hw_c.add (continuousOn_const.mul hφ_c)).abs.rpow_const fun _ _ => Or.inr (by linarith)).sub
        (hw_c.abs.rpow_const fun _ _ => Or.inr (by linarith))).const_mul _ |>.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  · filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos), self_mem_nhdsWithin] with ε hε hne
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hε_le : |ε| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hε
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    have hpos : 0 < |ε| := abs_pos.mpr hne
    calc |ε|⁻¹ * abs (|w t + ε * φ t| ^ (2 * q) - |w t| ^ (2 * q))
        ≤ |ε|⁻¹ * (bound * |ε|) := mul_le_mul_of_nonneg_left (hslope_bd ε hε_le t ⟨ht.1.le, ht.2⟩) (inv_nonneg.mpr hpos.le)
      _ = bound := by field_simp [hpos.ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    simpa [smul_eq_mul, zero_add, mul_assoc] using hasDerivAt_iff_tendsto_slope_zero.mp (hpt (w t) (φ t))


-- Du Bois-Reymond + Lane-Emden uniqueness applied to any nonnegative minimizer of J!
private lemma lane_emden_minimizer_eq {p x a_ref μ : ℝ} {g w : ℝ → ℝ}
    (hp : 1 < p) (hx_lt : x < Real.pi ^ 2) (hμ_pos : 0 < μ)
    (ha_ref_pos : 0 < a_ref)
    (ha_ref_gt : x < 0 → (conjExp p * (-x)) ^ ((p - 1) / 2) < a_ref)
    (hperiod_ref : ∫ u in (0 : ℝ)..a_ref,
      (Real.sqrt ((x * a_ref ^ 2 + 1 / conjExp p * a_ref ^ (2 * conjExp p)) -
        x * u ^ 2 - 1 / conjExp p * u ^ (2 * conjExp p)))⁻¹ = 1 / 2)
    (hg : MemLp g 2 unitMeasure)
    (hw_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t = ∫ s in (0 : ℝ)..t, g s)
    (hw1 : w 1 = 0)
    (hw_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_norm : ∫ t in (0 : ℝ)..1, w t ^ (2 * conjExp p) = 1)
    (hw_energy : ∫ t in (0 : ℝ)..1, (g t ^ 2 - x * w t ^ 2) = μ)
    (hmin : ∀ h : ℝ → ℝ, MemLp h 2 unitMeasure → ∫ s in (0 : ℝ)..1, h s = 0 →
      0 < ∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * conjExp p) →
      μ ≤ (∫ t in (0 : ℝ)..1, (h t ^ 2 - x * (∫ s in (0 : ℝ)..t, h s) ^ 2)) /
        (∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * conjExp p)) ^ (1 / conjExp p)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let q := conjExp p
      let G := fun u : ℝ => (x * a_ref ^ 2 + 1 / q * a_ref ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)
      let wt := μ ^ (1 / (2 * q - 2)) * w t
      wt ≤ a_ref ∧
      (t ≤ 1 / 2 → ∫ u in (0 : ℝ)..wt, (Real.sqrt (G u))⁻¹ = t) ∧
      (1 / 2 ≤ t → ∫ u in (0 : ℝ)..wt, (Real.sqrt (G u))⁻¹ = 1 - t) := by
  have := unitMeasure_isFinite
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq_pos : 0 < conjExp p := conjExp_pos hp
  let q := conjExp p
  have hg_int : IntervalIntegrable g volume 0 1 := memLp_one_intervalIntegrable (by norm_num) hg
  have hg2_int : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (hg).integrable_sq
  have hw_c : ContinuousOn w (Set.Icc 0 1) := by
    have := (hg_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).continuousOn
    rw [Set.uIcc_of_le (by norm_num)] at this
    exact this.congr fun t ht => hw_eq t ht
  have hw0 : w 0 = 0 := by simpa using hw_eq 0 ⟨le_rfl, by norm_num⟩
  -- Step 1: Euler-Lagrange: for every h ∈ L² with ∫₀¹ h = 0, ∫ g h = ∫ (x w + μ w^(2q-1)) φ
  have hEL : ∀ h : ℝ → ℝ, MemLp h 2 unitMeasure → ∫ s in (0 : ℝ)..1, h s = 0 →
      ∫ t in (0 : ℝ)..1, g t * h t =
        ∫ t in (0 : ℝ)..1, (x * w t + μ * w t ^ (2 * q - 1)) * (∫ s in (0 : ℝ)..t, h s) := by
    intro h hh hh0
    have hh_int : IntervalIntegrable h volume 0 1 := memLp_one_intervalIntegrable (by norm_num) hh
    have hh2_int : IntervalIntegrable (fun t => h t ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact (hh).integrable_sq
    have hgh_int : IntervalIntegrable (fun t => g t * h t) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      have h1 : IntegrableOn (fun t => g t ^ 2 + h t ^ 2) (Set.Icc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp (hg2_int.add hh2_int)
      exact (h1.const_mul (1 / 2)).mono'
        ((hg.aestronglyMeasurable.mul hh.aestronglyMeasurable))
        (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_mul]; nlinarith [sq_abs (g t), sq_abs (h t), sq_nonneg (|g t| - |h t|)])
    let φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s
    have hφ_c : ContinuousOn φ (Set.Icc 0 1) := by
      have := (hh_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).continuousOn
      rwa [Set.uIcc_of_le (by norm_num)] at this
    let N : ℝ → ℝ := fun ε => ∫ t in (0 : ℝ)..1, |w t + ε * φ t| ^ (2 * q)
    let E : ℝ → ℝ := fun ε => ∫ t in (0 : ℝ)..1, ((g t + ε * h t) ^ 2 - x * (w t + ε * φ t) ^ 2)
    let F : ℝ → ℝ := fun ε => E ε - μ * (N ε) ^ (1 / q)
    have hN0 : N 0 = 1 := by
      dsimp [N]
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans hw_norm
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [zero_mul, add_zero, abs_of_nonneg (hw_nn t ht)]
    have hF0 : F 0 = 0 := by dsimp [F, E]; simp [hN0, hw_energy]
    have hNd : HasDerivAt N (2 * q * ∫ t in (0 : ℝ)..1, w t ^ (2 * q - 1) * φ t) 0 := by
      have hraw := hasDerivAt_integral_abs_rpow hq hw_c hφ_c
      have hc : ∫ t in (0 : ℝ)..1, |w t| ^ (2 * q - 2) * w t * φ t =
          ∫ t in (0 : ℝ)..1, w t ^ (2 * q - 1) * φ t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          have hnn := hw_nn t ht
          rw [abs_of_nonneg hnn]
          rcases hnn.eq_or_lt with h0 | hp
          · rw [← h0, Real.zero_rpow (by linarith : 2 * q - 1 ≠ 0), mul_zero, zero_mul]
          · rw [show 2 * q - 1 = (2 * q - 2) + 1 by ring, Real.rpow_add hp, Real.rpow_one]
      rwa [hc] at hraw
    have hEd : HasDerivAt E (2 * (∫ t in (0 : ℝ)..1, g t * h t) - 2 * x * ∫ t in (0 : ℝ)..1, w t * φ t) 0 := by
      have hE_eq : E = fun ε => (∫ t in (0 : ℝ)..1, (g t ^ 2 - x * w t ^ 2)) +
          ε * (2 * (∫ t in (0 : ℝ)..1, g t * h t) - 2 * x * ∫ t in (0 : ℝ)..1, w t * φ t) +
          ε ^ 2 * ∫ t in (0 : ℝ)..1, (h t ^ 2 - x * φ t ^ 2) := by
        ext ε; dsimp [E]
        have hfn : (fun t => (g t + ε * h t) ^ 2 - x * (w t + ε * φ t) ^ 2) =
            fun t => ((g t ^ 2 - x * w t ^ 2) + ε * (2 * (g t * h t) - 2 * x * (w t * φ t))) + ε ^ 2 * (h t ^ 2 - x * φ t ^ 2) := by
          ext t; ring
        have hw2 : IntervalIntegrable (fun t => x * w t ^ 2) volume 0 1 :=
          ((hw_c.pow 2).const_mul x).intervalIntegrable_of_Icc (by norm_num)
        have hφ2 : IntervalIntegrable (fun t => x * φ t ^ 2) volume 0 1 :=
          ((hφ_c.pow 2).const_mul x).intervalIntegrable_of_Icc (by norm_num)
        have hwφ : IntervalIntegrable (fun t => w t * φ t) volume 0 1 :=
          (hw_c.mul hφ_c).intervalIntegrable_of_Icc (by norm_num)
        rw [hfn, intervalIntegral.integral_add ((hg2_int.sub hw2).add (((hgh_int.const_mul 2).sub (hwφ.const_mul (2 * x))).const_mul ε))
              ((hh2_int.sub hφ2).const_mul (ε ^ 2)),
            intervalIntegral.integral_add (hg2_int.sub hw2) (((hgh_int.const_mul 2).sub (hwφ.const_mul (2 * x))).const_mul ε),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_sub (hgh_int.const_mul 2) (hwφ.const_mul (2 * x)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hE_eq]
      let c0 := ∫ t in (0 : ℝ)..1, (g t ^ 2 - x * w t ^ 2)
      let c1 := (2 * ∫ t in (0 : ℝ)..1, g t * h t) - 2 * x * ∫ t in (0 : ℝ)..1, w t * φ t
      let c2 := ∫ t in (0 : ℝ)..1, (h t ^ 2 - x * φ t ^ 2)
      have hd : HasDerivAt (fun ε : ℝ => c0 + ε * c1 + ε ^ 2 * c2) c1 0 := by
        have hraw := ((hasDerivAt_const (0 : ℝ) c0).add ((hasDerivAt_id (0 : ℝ)).mul_const c1)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2)
        refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by dsimp only [Pi.add_apply, id_eq])).congr_deriv ?_
        ring
      exact hd
    have hFd : HasDerivAt F ((2 * (∫ t in (0 : ℝ)..1, g t * h t) - 2 * x * ∫ t in (0 : ℝ)..1, w t * φ t) -
        2 * μ * ∫ t in (0 : ℝ)..1, w t ^ (2 * q - 1) * φ t) 0 := by
      have hNp : HasDerivAt (fun ε => (N ε) ^ (1 / q)) (1 / q * (N 0) ^ (1 / q - 1) * (2 * q * ∫ t in (0 : ℝ)..1, w t ^ (2 * q - 1) * φ t)) 0 :=
        (Real.hasDerivAt_rpow_const (p := 1 / q) (Or.inl (by rw [hN0]; norm_num))).comp 0 hNd
      have htot := hEd.sub (hNp.const_mul μ)
      rw [hN0, Real.one_rpow] at htot
      have hv : μ * (1 / q * 1 * (2 * q * ∫ t in (0 : ℝ)..1, w t ^ (2 * q - 1) * φ t)) =
          2 * μ * ∫ t in (0 : ℝ)..1, w t ^ (2 * q - 1) * φ t := by
        field_simp [hq_pos.ne']
        rw [mul_div_cancel_left₀ _ hq_pos.ne']
      rwa [hv] at htot
    have hlocmin : IsLocalMin F 0 := by
      have hN_cont : ContinuousAt N 0 := hNd.continuousAt
      filter_upwards [hN_cont.eventually (Ioi_mem_nhds (by rw [hN0]; norm_num : (0 : ℝ) < N 0))] with ε hε_pos
      have hgi : IntervalIntegrable (fun s => g s + ε * h s) volume 0 1 := hg_int.add (hh_int.const_mul ε)
      have hadd_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, (g s + ε * h s) = w t + ε * φ t := fun t ht => by
        have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl ht.2
        rw [intervalIntegral.integral_add (hg_int.mono_set hsub) ((hh_int.mono_set hsub).const_mul ε),
            intervalIntegral.integral_const_mul, ← hw_eq t ht]
      have hN_eq : ∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, (g s + ε * h s)| ^ (2 * q) = N ε :=
        intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hadd_eq t ht]
      have hE_eq : ∫ t in (0 : ℝ)..1, ((g t + ε * h t) ^ 2 - x * (∫ s in (0 : ℝ)..t, (g s + ε * h s)) ^ 2) = E ε :=
        intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hadd_eq t ht]
      have hle := hmin (fun s => g s + ε * h s) (hg.add (hh.const_mul ε))
        (by rw [intervalIntegral.integral_add hg_int (hh_int.const_mul ε), intervalIntegral.integral_const_mul, hh0, mul_zero, add_zero, ← hw_eq 1 ⟨by norm_num, le_rfl⟩, hw1])
        (by rwa [hN_eq])
      rw [hE_eq, hN_eq] at hle
      have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hε_pos _)).mp hle
      dsimp [F]; linarith
    have h0 := hlocmin.hasDerivAt_eq_zero hFd
    have hsplit : ∫ t in (0 : ℝ)..1, (x * w t + μ * w t ^ (2 * q - 1)) * φ t =
        x * (∫ t in (0 : ℝ)..1, w t * φ t) + μ * ∫ t in (0 : ℝ)..1, w t ^ (2 * q - 1) * φ t := by
      have hfn : (fun t => (x * w t + μ * w t ^ (2 * q - 1)) * φ t) =
          fun t => x * (w t * φ t) + μ * (w t ^ (2 * q - 1) * φ t) := by ext t; ring
      have hi_a : IntervalIntegrable (fun t => x * (w t * φ t)) volume 0 1 := ((hw_c.mul hφ_c).const_mul x).intervalIntegrable_of_Icc (by norm_num)
      have hi_b : IntervalIntegrable (fun t => μ * (w t ^ (2 * q - 1) * φ t)) volume 0 1 := (((hw_c.rpow_const fun _ _ => Or.inr (by linarith : (0 : ℝ) ≤ 2 * q - 1)).mul hφ_c).const_mul μ).intervalIntegrable_of_Icc (by norm_num)
      rw [hfn, intervalIntegral.integral_add hi_a hi_b, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  -- Step 2: Du Bois-Reymond with P(t) = ∫₀ᵗ (x w + μ w^(2q-1)), c = ∫₀¹ (g + P), h = g + P - c!
  let rhs : ℝ → ℝ := fun t => x * w t + μ * w t ^ (2 * q - 1)
  have hrhs_c : ContinuousOn rhs (Set.Icc 0 1) :=
    (continuousOn_const.mul hw_c).add (continuousOn_const.mul (hw_c.rpow_const fun _ _ => Or.inr (by linarith)))
  let P : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, rhs s
  have hP_ac : AbsolutelyContinuousOnInterval P 0 1 :=
    (hrhs_c.intervalIntegrable_of_Icc (by norm_num)).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have hP_c : ContinuousOn P (Set.Icc 0 1) := by have h1 := hP_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at h1
  have hP_lp : MemLp P 2 unitMeasure := by
    obtain ⟨MP, hMP⟩ := isCompact_Icc.bddAbove_image hP_c.abs
    exact (memLp_top_of_bound ((hP_c.aestronglyMeasurable measurableSet_Icc)) MP (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [Real.norm_eq_abs] using hMP ⟨t, ht, rfl⟩)).mono_exponent le_top
  have hP_int : IntervalIntegrable P volume 0 1 := hP_c.intervalIntegrable_of_Icc (by norm_num)
  let c : ℝ := ∫ t in (0 : ℝ)..1, (g t + P t)
  let h : ℝ → ℝ := fun t => g t + P t - c
  have hh_lp : MemLp h 2 unitMeasure := (hg.add hP_lp).sub (memLp_const c)
  have hh_int : IntervalIntegrable h volume 0 1 := (hg_int.add hP_int).sub intervalIntegrable_const
  have hh0 : ∫ t in (0 : ℝ)..1, h t = 0 := by
    dsimp [h, c]; rw [intervalIntegral.integral_sub (hg_int.add hP_int) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, sub_self]
  have hEL_h := hEL h hh_lp hh0
  let φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 :=
    hh_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have hIBP_P : ∫ t in (0 : ℝ)..1, rhs t * φ t = -(∫ t in (0 : ℝ)..1, P t * h t) := by
    have hIBP := hP_ac.integral_deriv_mul_eq_sub hφ_ac
    have h1 : ∫ t in (0 : ℝ)..1, deriv P t * φ t = ∫ t in (0 : ℝ)..1, rhs t * φ t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(hrhs_c.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral] with t hdt ht
      rw [(hdt (Set.uIoc_subset_uIcc ht) 0 Set.left_mem_uIcc).deriv]
    have h2 : ∫ t in (0 : ℝ)..1, P t * deriv φ t = ∫ t in (0 : ℝ)..1, P t * h t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hh_int.ae_hasDerivAt_integral] with t hdt ht
      rw [(hdt (Set.uIoc_subset_uIcc ht) 0 Set.left_mem_uIcc).deriv]
    have hi1 : IntervalIntegrable (fun t => deriv P t * φ t) volume 0 1 :=
      ((hrhs_c.intervalIntegrable_of_Icc (by norm_num)).mul_continuousOn hφ_ac.continuousOn).congr_ae (by
        filter_upwards [ae_restrict_of_ae (hrhs_c.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral, ae_restrict_mem measurableSet_uIoc] with t hdt ht
        change rhs t * φ t = deriv P t * φ t
        rw [(hdt (Set.uIoc_subset_uIcc ht) 0 Set.left_mem_uIcc).deriv])
    have hi2 : IntervalIntegrable (fun t => P t * deriv φ t) volume 0 1 :=
      (hh_int.continuousOn_mul hP_ac.continuousOn).congr_ae (by
        filter_upwards [ae_restrict_of_ae hh_int.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_uIoc] with t hdt ht
        change P t * h t = P t * deriv φ t
        rw [(hdt (Set.uIoc_subset_uIcc ht) 0 Set.left_mem_uIcc).deriv])
    rw [intervalIntegral.integral_add hi1 hi2, h1, h2] at hIBP
    have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
    have hφ1 : φ 1 = 0 := hh0
    rw [hφ0, hφ1, mul_zero, mul_zero, sub_self] at hIBP; linarith
  have hh2_int : IntegrableOn (fun t => h t ^ 2) (Set.Icc 0 1) volume := by
    exact (hh_lp).integrable_sq
  have hPh_int : IntervalIntegrable (fun t => P t * h t) volume 0 1 := hh_int.continuousOn_mul (by rw [Set.uIcc_of_le (by norm_num)]; exact hP_c)
  have hgh_int : IntervalIntegrable (fun t => g t * h t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    have h1 : IntegrableOn (fun t => g t ^ 2 + h t ^ 2) (Set.Icc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp (hg2_int.add (by rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]))
    exact (h1.const_mul (1 / 2)).mono' (hg.aestronglyMeasurable.mul hh_lp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_mul]; nlinarith [sq_abs (g t), sq_abs (h t), sq_nonneg (|g t| - |h t|)])
  have hh2_zero : ∫ t in Set.Icc (0 : ℝ) 1, h t ^ 2 = 0 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num)]
    have hfn : (fun t => h t ^ 2) = fun t => (g t * h t + P t * h t) - c * h t := by ext t; dsimp [h]; ring
    rw [hfn, intervalIntegral.integral_sub (hgh_int.add hPh_int) (hh_int.const_mul c),
        intervalIntegral.integral_add hgh_int hPh_int, intervalIntegral.integral_const_mul, hh0, mul_zero, sub_zero]
    linarith [hEL_h, hIBP_P]
  have hh_ae : h =ᵐ[unitMeasure] 0 := by
    have hsq_ae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hh2_int).mp hh2_zero
    filter_upwards [hsq_ae] with t ht; exact sq_eq_zero_iff.mp ht
  -- Step 3: Set v(t) = c - P(t), scale by μ^(1/(2q-2)), apply lane_emden_unique!
  let s : ℝ := μ ^ (1 / (2 * q - 2))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hμ_pos _
  have hs_pow : s ^ (2 * q - 2) = μ := by
    dsimp [s]; rw [← Real.rpow_mul hμ_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  let wt : ℝ → ℝ := fun t => s * w t
  let vt : ℝ → ℝ := fun t => s * (c - P t)
  have hwt_c : ContinuousOn wt (Set.Icc 0 1) := continuousOn_const.mul hw_c
  have hvt_c : ContinuousOn vt (Set.Icc 0 1) := continuousOn_const.mul (continuousOn_const.sub hP_c)
  have hg_ae : g =ᵐ[unitMeasure] fun t => c - P t := by
    filter_upwards [hh_ae] with t ht; dsimp [h] at ht; linarith
  have hODE_wt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      wt t = ∫ r in (0 : ℝ)..t, vt r ∧
      vt t = vt 0 + ∫ r in (0 : ℝ)..t, (-(wt r ^ (2 * q - 2)) - x) * wt r := fun t ht => by
    constructor
    · dsimp [wt, vt]; rw [intervalIntegral.integral_const_mul]; congr 1
      rw [hw_eq t ht, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl ht.2)) hg_ae)
    · dsimp [wt, vt, P, rhs]
      have hP0 : ∫ r in (0 : ℝ)..0, (x * w r + μ * w r ^ (2 * q - 1)) = 0 := intervalIntegral.integral_same
      rw [hP0, sub_zero]
      have hcongr : ∫ r in (0 : ℝ)..t, (-(s * w r) ^ (2 * q - 2) - x) * (s * w r) =
          -(s * ∫ r in (0 : ℝ)..t, (x * w r + μ * w r ^ (2 * q - 1))) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le ht.1] at hr
        have hnn := hw_nn r ⟨hr.1, le_trans hr.2 ht.2⟩
        rw [Real.mul_rpow hs_pos.le hnn, hs_pow]
        rcases hnn.eq_or_lt with h0 | hp
        · simp [← h0, Real.zero_rpow (by linarith : 2 * q - 1 ≠ 0)]
        · rw [show 2 * q - 1 = (2 * q - 2) + 1 by ring, Real.rpow_add hp, Real.rpow_one]; ring
      rw [hcongr]; ring
  have hwt_nontriv : ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < wt t := by
    by_contra hall; push Not at hall
    have h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t = 0 := fun t ht => le_antisymm (by
      have := hall t ht; dsimp [wt] at this; exact nonpos_of_mul_nonpos_right this hs_pos) (hw_nn t ht)
    have : ∫ t in (0 : ℝ)..1, w t ^ (2 * q) = 0 := by
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [h0 t ht, Real.zero_rpow (by linarith : 2 * q ≠ 0)]
    linarith [hw_norm]
  exact lane_emden_unique hp hx_lt ha_ref_pos ha_ref_gt hperiod_ref hwt_c hvt_c
    (by simp [wt, hw0]) (by simp [wt, hw1]) (fun t ht => mul_nonneg hs_pos.le (hw_nn t ht)) hwt_nontriv hODE_wt


-- Direct method existence of nonnegative minimizer of J at p = 2 for x < π²,
-- plus identification of μ = (∫₀¹ y^(2q))^(1/p) and uniqueness of nonnegative minimizers!
set_option maxHeartbeats 600000 in
private lemma lane_emden_variational {p x a_ref : ℝ} {y z : ℝ → ℝ}
    (hp : 1 < p) (hx_lt : x < Real.pi ^ 2)
    (ha_ref_pos : 0 < a_ref)
    (ha_ref_gt : x < 0 → (conjExp p * (-x)) ^ ((p - 1) / 2) < a_ref)
    (hperiod_ref : ∫ u in (0 : ℝ)..a_ref,
      (Real.sqrt ((x * a_ref ^ 2 + 1 / conjExp p * a_ref ^ (2 * conjExp p)) -
        x * u ^ 2 - 1 / conjExp p * u ^ (2 * conjExp p)))⁻¹ = 1 / 2)
    (hy_c : ContinuousOn y (Set.Icc 0 1)) (hz_c : ContinuousOn z (Set.Icc 0 1))
    (hy0 : y 0 = 0) (hy1 : y 1 = 0) (hy_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < y t)
    (hy_ODE : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      y t = ∫ s in (0 : ℝ)..t, z s ∧
      z t = z 0 + ∫ s in (0 : ℝ)..t, (-(y s ^ (2 * conjExp p - 2)) - x) * y s) :
    let q := conjExp p
    let μ := (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p)
    0 < μ ∧
    (∀ h : ℝ → ℝ, MemLp h 2 unitMeasure → ∫ s in (0 : ℝ)..1, h s = 0 →
      0 < ∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q) →
      μ ≤ (∫ t in (0 : ℝ)..1, (h t ^ 2 - x * (∫ s in (0 : ℝ)..t, h s) ^ 2)) /
        (∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q)) ^ (1 / q)) ∧
    (∀ h : ℝ → ℝ, MemLp h 2 unitMeasure → ∫ s in (0 : ℝ)..1, h s = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∫ s in (0 : ℝ)..t, h s) →
      0 < ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, h s) ^ (2 * q) →
      (∫ t in (0 : ℝ)..1, (h t ^ 2 - x * (∫ s in (0 : ℝ)..t, h s) ^ 2)) /
        (∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, h s) ^ (2 * q)) ^ (1 / q) = μ →
      ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, (∫ s in (0 : ℝ)..t, h s) = c * y t) := by
  have := unitMeasure_isFinite
  have hp_pos : 0 < p := by linarith
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq_pos : 0 < conjExp p := conjExp_pos hp
  let q := conjExp p
  let G : ℝ → ℝ := fun u => (x * a_ref ^ 2 + 1 / q * a_ref ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)
  let Φ : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, (Real.sqrt (G r))⁻¹
  -- Positivity of G on [0, a_ref) and strict monotonicity of Φ on [0, a_ref]
  have hG_pos : ∀ u ∈ Set.Ico (0 : ℝ) a_ref, 0 < G u := by
    intro u hu
    by_cases hx0 : 0 < x
    · let s := a_ref ^ (2 * q - 2) / (q * x)
      have hs_pos : 0 < s := div_pos (Real.rpow_pos_of_pos ha_ref_pos _) (by positivity)
      have hfac : G u = x * a_ref ^ 2 * ((1 - (u / a_ref) ^ 2) + s * (1 - (u / a_ref) ^ (2 * q))) := by
        dsimp [G, s]
        have ha_p : a_ref ^ (2 * q) = a_ref ^ (2 * q - 2) * a_ref ^ 2 := by
          conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
          rw [Real.rpow_add ha_ref_pos, show a_ref ^ (2 : ℝ) = a_ref ^ 2 by norm_cast]
        rw [Real.div_rpow hu.1 ha_ref_pos.le, ha_p]
        have hne_a2 : a_ref ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_ref_pos _).ne'
        field_simp [hq_pos.ne', hx0.ne', ha_ref_pos.ne', hne_a2]; ring
      rw [hfac]
      exact mul_pos (by positivity) (rad_pos_V12 hq (lt_trans (div_neg_of_neg_of_pos (by norm_num) hq_pos) hs_pos)
        (div_nonneg hu.1 ha_ref_pos.le) ((div_lt_one ha_ref_pos).mpr hu.2)).1
    · by_cases hx_eq : x = 0
      · dsimp [G]; rw [hx_eq]; simp only [zero_mul, zero_add, sub_zero]
        have hlt : u ^ (2 * q) < a_ref ^ (2 * q) := Real.rpow_lt_rpow hu.1 hu.2 (by linarith : 0 < 2 * q)
        rw [← mul_sub]; exact mul_pos (div_pos one_pos hq_pos) (sub_pos.mpr hlt)
      · have hd : 0 < -x := by linarith [lt_of_le_of_ne (not_lt.mp hx0) hx_eq]
        let ν := a_ref ^ (2 * q - 2) / (q * (-x))
        have hν_gt1 : 1 < ν := by
          dsimp [ν]; rw [one_lt_div (by positivity)]
          calc q * (-x) = ((q * (-x)) ^ ((p - 1) / 2)) ^ (2 * q - 2) := by
                rw [← Real.rpow_mul (by positivity), two_conjExp_sub_two hp,
                    show ((p - 1) / 2) * (2 / (p - 1)) = 1 by field_simp [show p - 1 ≠ 0 by linarith], Real.rpow_one]
            _ < a_ref ^ (2 * q - 2) :=
                Real.rpow_lt_rpow (by positivity) (ha_ref_gt (lt_of_le_of_ne (not_lt.mp hx0) hx_eq))
                  (by rw [two_conjExp_sub_two hp]; positivity)
        have hfac : G u = (-x) * a_ref ^ 2 * (ν * (1 - (u / a_ref) ^ (2 * q)) - (1 - (u / a_ref) ^ 2)) := by
          dsimp [G, ν]
          have ha_p : a_ref ^ (2 * q) = a_ref ^ (2 * q - 2) * a_ref ^ 2 := by
            conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
            rw [Real.rpow_add ha_ref_pos, show a_ref ^ (2 : ℝ) = a_ref ^ 2 by norm_cast]
          rw [Real.div_rpow hu.1 ha_ref_pos.le, ha_p]
          have hne_a2 : a_ref ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_ref_pos _).ne'
          field_simp [hq_pos.ne', hd.ne', ha_ref_pos.ne', hne_a2]; ring
        rw [hfac]
        exact mul_pos (by positivity) (rad_pos_V3 hq hν_gt1 (div_nonneg hu.1 ha_ref_pos.le) ((div_lt_one ha_ref_pos).mpr hu.2)).1
  have hG_inv_int : IntervalIntegrable (fun u => (Real.sqrt (G u))⁻¹) volume 0 a_ref := by
    have hG_lb : ∃ c > 0, ∀ u ∈ Set.Icc (0 : ℝ) a_ref, c * (a_ref - u) ≤ G u := by
      by_cases hx0 : 0 < x
      · let s := a_ref ^ (2 * q - 2) / (q * x)
        have hs_pos : 0 < s := div_pos (Real.rpow_pos_of_pos ha_ref_pos _) (by positivity)
        refine ⟨x * a_ref * min 1 (1 + s * q), mul_pos (by positivity) (lt_min (by norm_num) (by positivity)), fun u hu => ?_⟩
        rcases eq_or_lt_of_le hu.2 with rfl | hlt
        · dsimp [G]; simp
        · have hlb := (rad_pos_V12 hq (lt_trans (div_neg_of_neg_of_pos (by norm_num) hq_pos) hs_pos)
            (div_nonneg hu.1 ha_ref_pos.le) ((div_lt_one ha_ref_pos).mpr hlt)).2
          have hfac : G u = x * a_ref ^ 2 * ((1 - (u / a_ref) ^ 2) + s * (1 - (u / a_ref) ^ (2 * q))) := by
            dsimp [G, s]
            have ha_p : a_ref ^ (2 * q) = a_ref ^ (2 * q - 2) * a_ref ^ 2 := by
              conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
              rw [Real.rpow_add ha_ref_pos, show a_ref ^ (2 : ℝ) = a_ref ^ 2 by norm_cast]
            rw [Real.div_rpow hu.1 ha_ref_pos.le, ha_p]
            have hne_a2 : a_ref ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_ref_pos _).ne'
            field_simp [hq_pos.ne', hx0.ne', ha_ref_pos.ne', hne_a2]; ring
          rw [hfac, show x * a_ref * min 1 (1 + s * q) * (a_ref - u) = x * a_ref ^ 2 * (min 1 (1 + s * q) * (1 - u / a_ref)) by field_simp [ha_ref_pos.ne']]
          exact mul_le_mul_of_nonneg_left hlb (by positivity)
      · by_cases hx_eq : x = 0
        · refine ⟨a_ref ^ (2 * q - 1) / q, by positivity, fun u hu => ?_⟩
          dsimp [G]; rw [hx_eq]; simp only [zero_mul, zero_add, sub_zero]
          have h1 : 1 - u / a_ref ≤ 1 - (u / a_ref) ^ (2 * q) := by
            rcases eq_or_lt_of_le hu.1 with h0 | hp'
            · simp [← h0, Real.zero_rpow (by linarith : 2 * q ≠ 0)]
            · have := Real.rpow_le_rpow_of_exponent_ge (div_pos hp' ha_ref_pos) ((div_le_one ha_ref_pos).mpr hu.2) (by linarith : (1 : ℝ) ≤ 2 * q)
              rw [Real.rpow_one] at this; linarith
          have hfac : a_ref ^ (2 * q) / q - 1 / q * u ^ (2 * q) = a_ref ^ (2 * q) / q * (1 - (u / a_ref) ^ (2 * q)) := by
            rw [Real.div_rpow hu.1 ha_ref_pos.le]; field_simp [hq_pos.ne', (Real.rpow_pos_of_pos ha_ref_pos (2 * q)).ne']
          rw [show 1 / q * a_ref ^ (2 * q) - 1 / q * u ^ (2 * q) = a_ref ^ (2 * q) / q * (1 - (u / a_ref) ^ (2 * q)) by rw [← hfac]; ring,
              show a_ref ^ (2 * q - 1) / q * (a_ref - u) = a_ref ^ (2 * q) / q * (1 - u / a_ref) by
                rw [show 2 * q = (2 * q - 1) + 1 by ring, Real.rpow_add ha_ref_pos, Real.rpow_one]; field_simp [ha_ref_pos.ne', hq_pos.ne']; ring]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        · have hd : 0 < -x := by linarith [lt_of_le_of_ne (not_lt.mp hx0) hx_eq]
          let ν := a_ref ^ (2 * q - 2) / (q * (-x))
          have hν_gt1 : 1 < ν := by
            dsimp [ν]; rw [one_lt_div (by positivity)]
            calc q * (-x) = ((q * (-x)) ^ ((p - 1) / 2)) ^ (2 * q - 2) := by
                  rw [← Real.rpow_mul (by positivity), two_conjExp_sub_two hp,
                      show ((p - 1) / 2) * (2 / (p - 1)) = 1 by field_simp [show p - 1 ≠ 0 by linarith], Real.rpow_one]
              _ < a_ref ^ (2 * q - 2) :=
                  Real.rpow_lt_rpow (by positivity) (ha_ref_gt (lt_of_le_of_ne (not_lt.mp hx0) hx_eq))
                    (by rw [two_conjExp_sub_two hp]; positivity)
          refine ⟨(-x) * a_ref * (ν - 1), mul_pos (by positivity) (by linarith), fun u hu => ?_⟩
          rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · dsimp [G]; simp
          · have hlb := (rad_pos_V3 hq hν_gt1 (div_nonneg hu.1 ha_ref_pos.le) ((div_lt_one ha_ref_pos).mpr hlt)).2
            have hfac : G u = (-x) * a_ref ^ 2 * (ν * (1 - (u / a_ref) ^ (2 * q)) - (1 - (u / a_ref) ^ 2)) := by
              dsimp [G, ν]
              have ha_p : a_ref ^ (2 * q) = a_ref ^ (2 * q - 2) * a_ref ^ 2 := by
                conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
                rw [Real.rpow_add ha_ref_pos, show a_ref ^ (2 : ℝ) = a_ref ^ 2 by norm_cast]
              rw [Real.div_rpow hu.1 ha_ref_pos.le, ha_p]
              have hne_a2 : a_ref ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_ref_pos _).ne'
              field_simp [hq_pos.ne', hd.ne', ha_ref_pos.ne', hne_a2]; ring
            rw [hfac, show (-x) * a_ref * (ν - 1) * (a_ref - u) = (-x) * a_ref ^ 2 * ((ν - 1) * (1 - u / a_ref)) by field_simp [ha_ref_pos.ne']]
            exact mul_le_mul_of_nonneg_left hlb (by positivity)
    obtain ⟨c, hc_pos, hG_c⟩ := hG_lb
    have hdom : IntervalIntegrable (fun u => (Real.sqrt c)⁻¹ * (Real.sqrt (a_ref - u))⁻¹) volume 0 a_ref := by
      have h1 := intervalIntegrable_inv_sqrt_one_sub.comp_mul_left (c := a_ref⁻¹)
      have ha0 : (0 : ℝ) / a_ref⁻¹ = 0 := by simp
      have haa : (1 : ℝ) / a_ref⁻¹ = a_ref := by simp
      rw [ha0, haa] at h1
      refine (h1.const_mul ((Real.sqrt c)⁻¹ * (Real.sqrt a_ref)⁻¹)).congr fun u _ => ?_
      by_cases hu : u ≤ a_ref
      · rw [mul_assoc, ← mul_inv, ← Real.sqrt_mul ha_ref_pos.le, show a_ref * (1 - a_ref⁻¹ * u) = a_ref - u by field_simp [ha_ref_pos.ne']]
      · have h1' : a_ref - u < 0 := by linarith
        have h2' : 1 - a_ref⁻¹ * u < 0 := by
          have := mul_lt_mul_of_pos_left (lt_of_not_ge hu) (inv_pos.mpr ha_ref_pos)
          rw [inv_mul_cancel₀ ha_ref_pos.ne'] at this; linarith
        simp [Real.sqrt_eq_zero_of_nonpos h1'.le, Real.sqrt_eq_zero_of_nonpos h2'.le]
    have hGc : ContinuousOn G (Set.Icc 0 a_ref) :=
      ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).sub
        (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))))
    refine hdom.mono_fun'
      (((hGc.aestronglyMeasurable measurableSet_Icc).aemeasurable.mono_set
        (by rw [Set.uIoc_of_le ha_ref_pos.le]; exact Set.Ioc_subset_Icc_self)).sqrt.inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (show ∀ᵐ u : ℝ, u ≠ a_ref by rw [ae_iff]; simp)] with u hu hne
    rw [Set.uIoc_of_le ha_ref_pos.le] at hu
    have hlt : u < a_ref := lt_of_le_of_ne hu.2 hne
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_inv, ← Real.sqrt_mul hc_pos.le]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hc_pos (by linarith))) (Real.sqrt_le_sqrt (hG_c u ⟨hu.1.le, hu.2⟩))
  have hΦ_mono : StrictMonoOn Φ (Set.Icc 0 a_ref) := by
    intro u hu v hv huv
    have hsub1 : Set.uIcc 0 u ⊆ Set.uIcc 0 a_ref := by rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le ha_ref_pos.le]; exact Set.Icc_subset_Icc le_rfl hu.2
    have hsub2 : Set.uIcc u v ⊆ Set.uIcc 0 a_ref := by rw [Set.uIcc_of_le huv.le, Set.uIcc_of_le ha_ref_pos.le]; exact Set.Icc_subset_Icc hu.1 hv.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hG_inv_int.mono_set hsub1) (hG_inv_int.mono_set hsub2)
    have hmid : 0 < ∫ r in u..v, (Real.sqrt (G r))⁻¹ := by
      let m := (u + v) / 2
      have hsub_m : Set.uIcc u m ⊆ Set.uIcc u v := by rw [Set.uIcc_of_le (by dsimp [m]; linarith), Set.uIcc_of_le huv.le]; exact Set.Icc_subset_Icc le_rfl (by dsimp [m]; linarith)
      have hsub_r : Set.uIcc m v ⊆ Set.uIcc u v := by rw [Set.uIcc_of_le (by dsimp [m]; linarith), Set.uIcc_of_le huv.le]; exact Set.Icc_subset_Icc (by dsimp [m]; linarith) le_rfl
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals ((hG_inv_int.mono_set hsub2).mono_set hsub_m) ((hG_inv_int.mono_set hsub2).mono_set hsub_r)
      have hc : ContinuousOn (fun r => (Real.sqrt (G r))⁻¹) (Set.Icc u m) :=
        (((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).sub
          (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)))).sqrt).inv₀
          fun r hr => (Real.sqrt_pos.mpr (hG_pos r ⟨le_trans hu.1 hr.1, by dsimp [m] at hr; linarith [hr.2, hv.2]⟩)).ne'
      have hl : 0 < ∫ r in u..m, (Real.sqrt (G r))⁻¹ :=
        intervalIntegral.integral_pos (by dsimp [m]; linarith) hc (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
          ⟨u, ⟨le_rfl, by dsimp [m]; linarith⟩, inv_pos.mpr (Real.sqrt_pos.mpr (hG_pos u ⟨hu.1, lt_of_lt_of_le huv hv.2⟩))⟩
      have hr : 0 ≤ ∫ r in m..v, (Real.sqrt (G r))⁻¹ :=
        intervalIntegral.integral_nonneg (by dsimp [m]; linarith) fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
      linarith
    dsimp [Φ]; linarith
  -- Identify Φ(y t) for all t ∈ [0, 1] using lane_emden_unique!
  have hy_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ y t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · rw [hy0]
    · rcases eq_or_lt_of_le ht.2 with rfl | h1
      · rw [hy1]
      · exact (hy_pos t ⟨h0, h1⟩).le
  have hy_uniq := lane_emden_unique hp hx_lt ha_ref_pos ha_ref_gt hperiod_ref hy_c hz_c hy0 hy1 hy_nn
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩⟩ hy_ODE
  have hy_int_pos : 0 < ∫ t in (0 : ℝ)..1, y t ^ (2 * q) :=
    intervalIntegral.integral_pos (by norm_num) (hy_c.rpow_const fun _ _ => Or.inr (by linarith))
      (fun t ht => Real.rpow_nonneg (hy_nn t ⟨ht.1.le, ht.2⟩) _)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Real.rpow_pos_of_pos (hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩) _⟩
  -- Define functional J and coercivity constant θ > 0
  let θ : ℝ := if 0 < x then 1 - x / Real.pi ^ 2 else 1
  have hθ_pos : 0 < θ := by
    dsimp [θ]; split_ifs with h
    · have : x / Real.pi ^ 2 < 1 := (div_lt_one (sq_pos_of_pos Real.pi_pos)).mpr hx_lt; linarith
    · norm_num
  have hcoerc : ∀ h : ℝ → ℝ, MemLp h 2 unitMeasure → ∫ s in (0 : ℝ)..1, h s = 0 →
      θ * ∫ t in (0 : ℝ)..1, h t ^ 2 ≤
        ∫ t in (0 : ℝ)..1, (h t ^ 2 - x * (∫ s in (0 : ℝ)..t, h s) ^ 2) := by
    intro h hh hh0
    have hh_int : IntervalIntegrable h volume 0 1 := memLp_one_intervalIntegrable (by norm_num) hh
    have hh2_int : IntervalIntegrable (fun t => h t ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact (hh).integrable_sq
    have hwc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, h s) (Set.Icc 0 1) := by
      have := (hh_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).continuousOn
      rwa [Set.uIcc_of_le (by norm_num)] at this
    have hw2_int : IntervalIntegrable (fun t => (∫ s in (0 : ℝ)..t, h s) ^ 2) volume 0 1 :=
      (hwc.pow 2).intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral.integral_sub hh2_int (hw2_int.const_mul x), intervalIntegral.integral_const_mul]
    dsimp [θ]; split_ifs with hx0
    · have hpoinc := poincare_sin_pi hh hh0
      have hdiv : ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, h s) ^ 2 ≤ (∫ t in (0 : ℝ)..1, h t ^ 2) / Real.pi ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by linarith)
      have := mul_le_mul_of_nonneg_left hdiv hx0.le
      have heq : (1 - x / Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, h t ^ 2 =
          (∫ t in (0 : ℝ)..1, h t ^ 2) - x * ((∫ t in (0 : ℝ)..1, h t ^ 2) / Real.pi ^ 2) := by ring
      linarith
    · have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, h s) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
      nlinarith
  have hsobolev : ∀ h : ℝ → ℝ, MemLp h 2 unitMeasure →
      (∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q)) ^ (1 / q) ≤
        ∫ t in (0 : ℝ)..1, h t ^ 2 := by
    intro h hh
    have hh_int : IntervalIntegrable h volume 0 1 := memLp_one_intervalIntegrable (by norm_num) hh
    have hh2_int : IntervalIntegrable (fun t => h t ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact (hh).integrable_sq
    have hwc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, h s) (Set.Icc 0 1) := by
      have := (hh_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc).continuousOn
      rwa [Set.uIcc_of_le (by norm_num)] at this
    set I := ∫ t in (0 : ℝ)..1, h t ^ 2
    have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hpt_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q) ≤ I ^ q := fun t ht => by
      have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl ht.2
      have hcs : (∫ s in (0 : ℝ)..t, h s) ^ 2 ≤ I := by
        have h1 : (∫ s in (0 : ℝ)..t, h s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, h s ^ 2 := by
          rcases eq_or_lt_of_le ht.1 with rfl | hpos
          · simp
          · set c := (∫ s in (0 : ℝ)..t, h s) / t
            have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (h s - c) ^ 2 := intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
            have hfn : (fun s => (h s - c) ^ 2) = fun s => (h s ^ 2 - 2 * c * h s) + c ^ 2 := by ext s; ring
            rw [hfn, intervalIntegral.integral_add ((hh2_int.mono_set hsub).sub ((hh_int.mono_set hsub).const_mul _)) intervalIntegrable_const,
                intervalIntegral.integral_sub (hh2_int.mono_set hsub) ((hh_int.mono_set hsub).const_mul _),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnn
            have hct : c * t = ∫ s in (0 : ℝ)..t, h s := div_mul_cancel₀ _ hpos.ne'
            nlinarith
        have h2 : ∫ s in (0 : ℝ)..t, h s ^ 2 ≤ I :=
          intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Filter.Eventually.of_forall fun _ => sq_nonneg _) hh2_int
        calc (∫ s in (0 : ℝ)..t, h s) ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, h s ^ 2 := h1
          _ ≤ 1 * I := mul_le_mul ht.2 h2 (intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _) zero_le_one
          _ = I := one_mul I
      calc |∫ s in (0 : ℝ)..t, h s| ^ (2 * q)
          = (|∫ s in (0 : ℝ)..t, h s| ^ 2) ^ q := by
              rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _)]
        _ = ((∫ s in (0 : ℝ)..t, h s) ^ 2) ^ q := by rw [sq_abs]
        _ ≤ I ^ q := Real.rpow_le_rpow (sq_nonneg _) hcs hq_pos.le
    have hle : ∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q) ≤ I ^ q := by
      have := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        ((hwc.abs.rpow_const fun _ _ => Or.inr (by linarith)).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
        (intervalIntegrable_const (μ := volume)) hpt_bd
      simpa using this
    calc (∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q)) ^ (1 / q)
        ≤ (I ^ q) ^ (1 / q) := Real.rpow_le_rpow (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hle (by positivity)
      _ = I := by rw [← Real.rpow_mul hI_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  -- Define infimum m0 over admissible functions
  let Adm : Set (ℝ → ℝ) := {h | MemLp h 2 unitMeasure ∧ ∫ s in (0 : ℝ)..1, h s = 0 ∧
    0 < ∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q)}
  let J : (ℝ → ℝ) → ℝ := fun h =>
    (∫ t in (0 : ℝ)..1, (h t ^ 2 - x * (∫ s in (0 : ℝ)..t, h s) ^ 2)) /
      (∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q)) ^ (1 / q)
  have hJ_ge : ∀ h ∈ Adm, θ ≤ J h := fun h hh => by
    have h1 := hcoerc h hh.1 hh.2.1
    have h2 := hsobolev h hh.1
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hh.2.2 _)]
    calc θ * (∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q)) ^ (1 / q)
        ≤ θ * ∫ t in (0 : ℝ)..1, h t ^ 2 := mul_le_mul_of_nonneg_left h2 hθ_pos.le
      _ ≤ _ := h1
  have hAdm_ne : (J '' Adm).Nonempty := by
    let h0 : ℝ → ℝ := fun t => Real.pi * Real.cos (Real.pi * t)
    have hh0_int : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, h0 s = Real.sin (Real.pi * t) := fun t => by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.sin (Real.pi * s)) (f' := h0) (a := 0) (b := t)
        (fun s _ => by have := ((hasDerivAt_id s).const_mul Real.pi).sin; exact this.congr_deriv (by dsimp [h0, id_eq]; ring))
        ((show Continuous h0 by fun_prop).intervalIntegrable 0 t)
      simpa using this
    have hh0_mem : h0 ∈ Adm := by
      refine ⟨?_, by rw [hh0_int 1, mul_one, Real.sin_pi], ?_⟩
      · obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image ((show Continuous h0 by fun_prop).abs.continuousOn (s := Set.Icc (0 : ℝ) 1))
        exact (memLp_top_of_bound (show Continuous h0 by fun_prop).aestronglyMeasurable M (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simpa [Real.norm_eq_abs] using hM ⟨t, ht, rfl⟩)).mono_exponent le_top
      · have hfn : (fun t => |∫ s in (0 : ℝ)..t, h0 s| ^ (2 * q)) = fun t => |Real.sin (Real.pi * t)| ^ (2 * q) := by
          ext t; rw [hh0_int t]
        rw [hfn]
        exact intervalIntegral.integral_pos (by norm_num)
          ((show Continuous (fun t => |Real.sin (Real.pi * t)|) by fun_prop).rpow_const fun _ => Or.inr (by linarith)).continuousOn
          (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
          ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Real.rpow_pos_of_pos (by rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num) _⟩
    exact ⟨J h0, h0, hh0_mem, rfl⟩
  let m0 := sInf (J '' Adm)
  have hBdd : BddBelow (J '' Adm) := ⟨θ, fun _ ⟨h, hh, heq⟩ => heq ▸ hJ_ge h hh⟩
  have hm0_pos : 0 < m0 := lt_of_lt_of_le hθ_pos (le_csInf hAdm_ne fun _ ⟨h, hh, heq⟩ => heq ▸ hJ_ge h hh)
  have hm0_le : ∀ h ∈ Adm, m0 ≤ J h := fun h hh => csInf_le hBdd ⟨h, hh, rfl⟩
  -- Extract normalized minimizing sequence h_n ∈ Adm with ∫ |w_n|^(2q) = 1 and E(h_n) < m0 + 1/(n+1)
  have hseq_ex : ∀ n : ℕ, ∃ h : ℝ → ℝ, MemLp h 2 unitMeasure ∧ ∫ s in (0 : ℝ)..1, h s = 0 ∧
      ∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q) = 1 ∧
      ∫ t in (0 : ℝ)..1, (h t ^ 2 - x * (∫ s in (0 : ℝ)..t, h s) ^ 2) < m0 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : m0 < m0 + 1 / ((n : ℝ) + 1) := by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨h, hh, rfl⟩, hJlt⟩ := exists_lt_of_csInf_lt hAdm_ne hlt
    let N := ∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, h s| ^ (2 * q)
    let c := N ^ (-(1 / (2 * q)))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hh.2.2 _
    refine ⟨fun t => c * h t, hh.1.const_mul c, by rw [intervalIntegral.integral_const_mul, hh.2.1, mul_zero], ?_, ?_⟩
    · have hfn : (fun t => |∫ s in (0 : ℝ)..t, c * h s| ^ (2 * q)) = fun t => c ^ (2 * q) * |∫ s in (0 : ℝ)..t, h s| ^ (2 * q) := by
        ext t; rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)]
      rw [hfn, intervalIntegral.integral_const_mul]
      change c ^ (2 * q) * N = 1
      dsimp [c]; rw [← Real.rpow_mul hh.2.2.le, show -(1 / (2 * q)) * (2 * q) = -1 by field_simp [(by linarith : 2 * q ≠ 0)]; rw [div_self hq_pos.ne'],
        Real.rpow_neg_one, inv_mul_cancel₀ hh.2.2.ne']
    · have hfn : (fun t => (c * h t) ^ 2 - x * (∫ s in (0 : ℝ)..t, c * h s) ^ 2) =
          fun t => c ^ 2 * (h t ^ 2 - x * (∫ s in (0 : ℝ)..t, h s) ^ 2) := by
        ext t; rw [intervalIntegral.integral_const_mul]; ring
      rw [hfn, intervalIntegral.integral_const_mul]
      have hc2 : c ^ 2 = (N ^ (1 / q))⁻¹ := by
        dsimp [c]; rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hh.2.2.le,
          ← Real.rpow_neg hh.2.2.le]; congr 1; field_simp [hq_pos.ne']
      rw [hc2, inv_mul_eq_div]; exact hJlt
  choose hseq hh_lp hh_0 hh_norm hh_E using hseq_ex
  -- Uniform L² bound: eLpNorm (hseq n) 2 unitMeasure ≤ √((m0 + 1)/θ)
  let B := Real.sqrt ((m0 + 1) / θ)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB_bd : ∀ n, eLpNorm (hseq n) 2 unitMeasure ≤ ENNReal.ofReal B := fun n => by
    have hE_le : ∫ t in (0 : ℝ)..1, hseq n t ^ 2 ≤ (m0 + 1) / θ := by
      have h1 := hcoerc (hseq n) (hh_lp n) (hh_0 n)
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (le_div_iff₀' hθ_pos).mpr (by linarith [hh_E n])
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hint : IntegrableOn (fun t => hseq n t ^ 2) (Set.Icc 0 1) volume := by
      exact ((hh_lp n)).integrable_sq
    have hlin : ∫⁻ t, ‖hseq n t‖ₑ ^ (2 : ℝ) ∂unitMeasure = ENNReal.ofReal (∫ t in (0 : ℝ)..1, hseq n t ^ 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
          ofReal_integral_eq_lintegral_ofReal (hint.mono_set Set.Ioc_subset_Icc_self) (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      unfold unitMeasure; rw [show OMA.S_arxiv_2603_19824_c2.unitInterval = Set.Icc (0 : ℝ) 1 from rfl, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact lintegral_congr fun t => by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hlin, ENNReal.ofReal_rpow_of_nonneg (intervalIntegral.integral_nonneg (a := (0 : ℝ)) (b := 1) (by norm_num) fun _ _ => sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    exact ENNReal.ofReal_le_ofReal (by rw [← one_div, ← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hE_le)
  obtain ⟨g_lim, φ, hφ_mono, hg_lp, hg_lsc, hR_unif⟩ := weakStar_compact_Lp (by norm_num : (1 : ℝ≥0∞) < 2) hB_nn hh_lp hB_bd
  let w_lim : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g_lim s
  have hg_int : IntervalIntegrable g_lim volume 0 1 := memLp_one_intervalIntegrable (by norm_num) hg_lp
  have hw_ac : AbsolutelyContinuousOnInterval w_lim 0 1 := hg_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have hw_c : ContinuousOn w_lim (Set.Icc 0 1) := by have := hw_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this
  have hR_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k => ∫ s in (0 : ℝ)..t, hseq (φ k) s) atTop (𝓝 (w_lim t)) := fun t ht =>
    hR_unif.tendsto_at ht
  have hw1 : w_lim 1 = 0 := tendsto_nhds_unique (hR_pt 1 ⟨by norm_num, le_rfl⟩) (by simp [hh_0])
  have hw_norm : ∫ t in (0 : ℝ)..1, |w_lim t| ^ (2 * q) = 1 := by
    have hlim : Tendsto (fun k => ∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, hseq (φ k) s| ^ (2 * q)) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, |w_lim t| ^ (2 * q))) := by
      have hwc_k : ∀ k, ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, hseq (φ k) s) (Set.Icc 0 1) := fun k => by
        have := (memLp_one_intervalIntegrable (by norm_num) (hh_lp (φ k))).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc |>.continuousOn
        rwa [Set.uIcc_of_le (by norm_num)] at this
      have hbd_unif : ∀ k t, t ∈ Set.Icc (0 : ℝ) 1 → |∫ s in (0 : ℝ)..t, hseq (φ k) s| ≤ B := fun k t ht => by
        have := holder_setIntegral_Icc (by norm_num : (1 : ℝ) < 2) (by simpa using hh_lp (φ k)) (by simpa using hB_bd (φ k)) hB_nn le_rfl ht.1 ht.2
        have h1 : |∫ s in (0 : ℝ)..t, hseq (φ k) s| ≤ ∫ s in (0 : ℝ)..t, |hseq (φ k) s| := intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht.1
        have ht_le : (t - 0) ^ (1 / conjExp 2) ≤ 1 := by rw [sub_zero]; exact Real.rpow_le_one ht.1 ht.2 (by positivity [conjExp_pos (by norm_num : (1 : ℝ) < 2)])
        linarith [mul_le_mul_of_nonneg_left ht_le hB_nn]
      refine intervalIntegral_tendsto_dom_forall (bound := fun _ => B ^ (2 * q))
        (fun k => ((hwc_k k).abs.rpow_const fun _ _ => Or.inr (by linarith)).aestronglyMeasurable measurableSet_Icc |>.mono_set (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self))
        intervalIntegrable_const
        (fun k t ht => by
          rw [Set.uIoc_of_le (by norm_num)] at ht
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hbd_unif k t ⟨ht.1.le, ht.2⟩) (by linarith))
        (fun t ht => by
          rw [Set.uIoc_of_le (by norm_num)] at ht
          exact ((hR_pt t ⟨ht.1.le, ht.2⟩).abs).rpow_const (Or.inr (by linarith)))
    exact tendsto_nhds_unique hlim (by simp [hh_norm])
  have hw2_lim : Tendsto (fun k => ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, hseq (φ k) s) ^ 2) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, w_lim t ^ 2)) := by
    have hwc_k : ∀ k, ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, hseq (φ k) s) (Set.Icc 0 1) := fun k => by
      have := (memLp_one_intervalIntegrable (by norm_num) (hh_lp (φ k))).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc |>.continuousOn
      rwa [Set.uIcc_of_le (by norm_num)] at this
    have hbd_unif : ∀ k t, t ∈ Set.Icc (0 : ℝ) 1 → |∫ s in (0 : ℝ)..t, hseq (φ k) s| ≤ B := fun k t ht => by
      have := holder_setIntegral_Icc (by norm_num : (1 : ℝ) < 2) (by simpa using hh_lp (φ k)) (by simpa using hB_bd (φ k)) hB_nn le_rfl ht.1 ht.2
      have h1 : |∫ s in (0 : ℝ)..t, hseq (φ k) s| ≤ ∫ s in (0 : ℝ)..t, |hseq (φ k) s| := intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht.1
      have ht_le : (t - 0) ^ (1 / conjExp 2) ≤ 1 := by rw [sub_zero]; exact Real.rpow_le_one ht.1 ht.2 (by positivity [conjExp_pos (by norm_num : (1 : ℝ) < 2)])
      linarith [mul_le_mul_of_nonneg_left ht_le hB_nn]
    refine intervalIntegral_tendsto_dom_forall (bound := fun _ => B ^ 2)
      (fun k => ((hwc_k k).pow 2).aestronglyMeasurable measurableSet_Icc |>.mono_set (by rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self))
      intervalIntegrable_const
      (fun k t ht => by
        rw [Set.uIoc_of_le (by norm_num)] at ht
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd_unif k t ⟨ht.1.le, ht.2⟩) 2)
      (fun t ht => by
        rw [Set.uIoc_of_le (by norm_num)] at ht
        exact (hR_pt t ⟨ht.1.le, ht.2⟩).pow 2)
  have hg2_lsc : ∫ t in (0 : ℝ)..1, g_lim t ^ 2 ≤ m0 + x * ∫ t in (0 : ℝ)..1, w_lim t ^ 2 := by
    have hlim_rhs : Tendsto (fun k => m0 + 1 / ((φ k : ℝ) + 1) + x * ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, hseq (φ k) s) ^ 2)
        atTop (𝓝 (m0 + x * ∫ t in (0 : ℝ)..1, w_lim t ^ 2)) := by
      have h0 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds.add h0).add (hw2_lim.const_mul x)
    have hRHS_nn : 0 ≤ m0 + x * ∫ t in (0 : ℝ)..1, w_lim t ^ 2 := by
      refine ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall fun k => ?_)
      have hhk2 : IntervalIntegrable (fun t => hseq (φ k) t ^ 2) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
        exact (hh_lp (φ k)).integrable_sq
      have hwkc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, hseq (φ k) s) (Set.Icc 0 1) := by
        have := (memLp_one_intervalIntegrable (by norm_num) (hh_lp (φ k))).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc |>.continuousOn
        rwa [Set.uIcc_of_le (by norm_num)] at this
      have hE := hh_E (φ k)
      rw [intervalIntegral.integral_sub (f := fun t => hseq (φ k) t ^ 2) (g := fun t => x * (∫ s in (0 : ℝ)..t, hseq (φ k) s) ^ 2) hhk2 (((hwkc.pow 2).const_mul x).intervalIntegrable_of_Icc (by norm_num)),
          intervalIntegral.integral_const_mul] at hE
      linarith [intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (0 : ℝ) ≤ 1) fun t _ => sq_nonneg (hseq (φ k) t)]
    by_contra hbad; push Not at hbad
    let L := ∫ t in (0 : ℝ)..1, g_lim t ^ 2
    let ε := (L - (m0 + x * ∫ t in (0 : ℝ)..1, w_lim t ^ 2)) / 2
    have hε_pos : 0 < ε := by dsimp [ε, L]; linarith
    let C := Real.sqrt ((m0 + x * ∫ t in (0 : ℝ)..1, w_lim t ^ 2) + ε)
    have hC_ev : ∀ᶠ k in atTop, eLpNorm (hseq (φ k)) 2 unitMeasure ≤ ENNReal.ofReal C := by
      filter_upwards [hlim_rhs.eventually (Iio_mem_nhds (lt_add_of_pos_right (m0 + x * ∫ t in (0 : ℝ)..1, w_lim t ^ 2) hε_pos))] with k hk
      have hhk2 : IntervalIntegrable (fun t => hseq (φ k) t ^ 2) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
        exact (hh_lp (φ k)).integrable_sq
      have hwkc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, hseq (φ k) s) (Set.Icc 0 1) := by
        have := (memLp_one_intervalIntegrable (by norm_num) (hh_lp (φ k))).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc |>.continuousOn
        rwa [Set.uIcc_of_le (by norm_num)] at this
      have hE := hh_E (φ k)
      rw [intervalIntegral.integral_sub (f := fun t => hseq (φ k) t ^ 2) (g := fun t => x * (∫ s in (0 : ℝ)..t, hseq (φ k) s) ^ 2) hhk2 (((hwkc.pow 2).const_mul x).intervalIntegrable_of_Icc (by norm_num)),
          intervalIntegral.integral_const_mul] at hE
      have hk_lt : m0 + 1 / ((φ k : ℝ) + 1) + x * ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, hseq (φ k) s) ^ 2 < (m0 + x * ∫ t in (0 : ℝ)..1, w_lim t ^ 2) + ε := hk
      have hsq_le : ∫ t in (0 : ℝ)..1, hseq (φ k) t ^ 2 ≤ (m0 + x * ∫ t in (0 : ℝ)..1, w_lim t ^ 2) + ε := by
        have hpt : (0 : ℝ) < 1 / ((φ k : ℝ) + 1) := by positivity
        linarith
      have hint_k : IntegrableOn (fun t => hseq (φ k) t ^ 2) (Set.Icc 0 1) volume := by
        exact (hh_lp (φ k)).integrable_sq
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, one_div]
      have hlin : ∫⁻ t, ‖hseq (φ k) t‖ₑ ^ (2 : ℝ) ∂unitMeasure = ENNReal.ofReal (∫ t in (0 : ℝ)..1, hseq (φ k) t ^ 2) := by
        rw [intervalIntegral.integral_of_le (by norm_num),
            ofReal_integral_eq_lintegral_ofReal (hint_k.mono_set Set.Ioc_subset_Icc_self) (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        unfold unitMeasure; rw [show OMA.S_arxiv_2603_19824_c2.unitInterval = Set.Icc (0 : ℝ) 1 from rfl, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        exact lintegral_congr fun t => by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs,
            ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hlin, ENNReal.ofReal_rpow_of_nonneg (intervalIntegral.integral_nonneg (a := (0 : ℝ)) (b := 1) (by norm_num) fun _ _ => sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      exact ENNReal.ofReal_le_ofReal (by rw [← one_div, ← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hsq_le)
    have hlsc := hg_lsc C (Real.sqrt_nonneg _) hC_ev
    have hint_g : IntegrableOn (fun t => g_lim t ^ 2) (Set.Icc 0 1) volume := by
      exact (hg_lp).integrable_sq
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hlsc
    simp only [ENNReal.toReal_ofNat, one_div] at hlsc
    have hlin_g : ∫⁻ t, ‖g_lim t‖ₑ ^ (2 : ℝ) ∂unitMeasure = ENNReal.ofReal L := by
      dsimp [L]
      rw [intervalIntegral.integral_of_le (by norm_num),
          ofReal_integral_eq_lintegral_ofReal (hint_g.mono_set Set.Ioc_subset_Icc_self) (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      unfold unitMeasure; rw [show OMA.S_arxiv_2603_19824_c2.unitInterval = Set.Icc (0 : ℝ) 1 from rfl, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact lintegral_congr fun t => by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hlin_g, ENNReal.ofReal_rpow_of_nonneg (intervalIntegral.integral_nonneg (a := (0 : ℝ)) (b := 1) (by norm_num) fun _ _ => sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hlsc
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlsc
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _) _),
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← one_div, ← Real.sqrt_eq_rpow] at hto
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hto
    rw [Real.mul_self_sqrt (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _),
        Real.mul_self_sqrt (add_nonneg hRHS_nn hε_pos.le)] at hsq
    dsimp [ε, L] at hsq; linarith
  -- Replace w_lim by w_abs = |w_lim| (still AC, same norm & potential energy, |deriv w_abs| ≤ |g_lim| a.e.)!
  let w_abs : ℝ → ℝ := fun t => |w_lim t|
  let g_abs : ℝ → ℝ := deriv w_abs
  have hw_abs_ac : AbsolutelyContinuousOnInterval w_abs 0 1 := by
    rw [absolutelyContinuousOnInterval_iff] at hw_ac ⊢
    intro ε hε; obtain ⟨η, hη, hH⟩ := hw_ac ε hε
    refine ⟨η, hη, fun E hE hlen => lt_of_le_of_lt ?_ (hH E hE hlen)⟩
    exact Finset.sum_le_sum fun i _ => by simpa [w_abs, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (w_lim (E.2 i).1) (w_lim (E.2 i).2)
  have hw_abs_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, w_abs t = ∫ s in (0 : ℝ)..t, g_abs s := fun t ht => by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl ht.2
    rw [(hw_abs_ac.mono hsub).integral_deriv_eq_sub, show w_abs 0 = 0 by simp [w_abs, w_lim], sub_zero]
  have hg_abs_ae : ∀ᵐ s ∂unitMeasure, g_abs s = if 0 < w_lim s then g_lim s else if w_lim s < 0 then -g_lim s else 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hg_int.ae_hasDerivAt_integral,
      ae_restrict_of_ae hw_abs_ac.ae_differentiableAt,
      ae_restrict_of_ae (ae_ne_zero_one)]
      with s hs hdw hda hne
    have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 hne.1.symm, lt_of_le_of_ne hs.2 hne.2⟩
    have hds : HasDerivAt w_lim (g_lim s) s := hdw (by rwa [Set.uIcc_of_le (by norm_num)]) 0 Set.left_mem_uIcc
    rcases lt_trichotomy (w_lim s) 0 with hneg | hz | hpos
    · rw [if_neg (not_lt.mpr hneg.le), if_pos hneg]
      have heq : w_abs =ᶠ[𝓝 s] fun r => -w_lim r := by
        filter_upwards [(hw_c.continuousAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2)).eventually (Iio_mem_nhds hneg)] with r hr
        exact abs_of_neg hr
      exact (hds.neg.congr_of_eventuallyEq heq).deriv
    · rw [if_neg (by linarith), if_neg (by linarith)]
      have hmin : IsLocalMin w_abs s := Filter.Eventually.of_forall fun r => by dsimp [w_abs]; rw [hz, abs_zero]; exact abs_nonneg _
      exact hmin.hasDerivAt_eq_zero (hda (by rwa [Set.uIcc_of_le (by norm_num)])).hasDerivAt
    · rw [if_pos hpos]
      have heq : w_abs =ᶠ[𝓝 s] w_lim := by
        filter_upwards [(hw_c.continuousAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2)).eventually (Ioi_mem_nhds hpos)] with r hr
        exact abs_of_pos hr
      exact (hds.congr_of_eventuallyEq heq).deriv
  have hg_abs_lp : MemLp g_abs 2 unitMeasure := by
    refine hg_lp.mono ?_ ?_
    · have hwm_m := (hw_c.aestronglyMeasurable (μ := volume) measurableSet_Icc).aemeasurable
      have hgm_m := hg_lp.aestronglyMeasurable.aemeasurable
      let wm : ℝ → ℝ := hwm_m.mk w_lim
      let gm : ℝ → ℝ := hgm_m.mk g_lim
      have hm1 : Measurable (fun s : ℝ => if (0 : ℝ) < wm s then gm s else if wm s < 0 then -gm s else 0) :=
        Measurable.ite (measurableSet_lt measurable_const hwm_m.measurable_mk) hgm_m.measurable_mk
          (Measurable.ite (measurableSet_lt hwm_m.measurable_mk measurable_const) hgm_m.measurable_mk.neg measurable_const)
      refine hm1.aestronglyMeasurable.congr ?_
      filter_upwards [hg_abs_ae, hwm_m.ae_eq_mk, hgm_m.ae_eq_mk] with s hs hwm hgm
      change (if (0 : ℝ) < wm s then gm s else if wm s < 0 then -gm s else 0) = g_abs s
      rw [hs]; dsimp only [wm, gm]; rw [hwm, hgm]
    · filter_upwards [hg_abs_ae] with s hs
      rw [hs, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h1 : 0 < w_lim s
      · simp [h1]
      · by_cases h2 : w_lim s < 0
        · simp [h1, h2]
        · simp [h1, h2]
  have hg_abs_int : IntervalIntegrable g_abs volume 0 1 := memLp_one_intervalIntegrable (by norm_num) hg_abs_lp
  have hg_abs_2_le : ∫ t in (0 : ℝ)..1, g_abs t ^ 2 ≤ ∫ t in (0 : ℝ)..1, g_lim t ^ 2 := by
    have h1 : IntegrableOn (fun t => g_abs t ^ 2) (Set.Icc 0 1) volume := by
      exact (hg_abs_lp).integrable_sq
    have h2 : IntegrableOn (fun t => g_lim t ^ 2) (Set.Icc 0 1) volume := by
      exact (hg_lp).integrable_sq
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
        Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
    refine integral_mono_ae h1 h2 ?_
    filter_upwards [hg_abs_ae] with s hs; rw [hs]; split_ifs <;> simp [sq_nonneg]
  have hwa_norm : ∫ t in (0 : ℝ)..1, w_abs t ^ (2 * q) = 1 := by
    have hcongr : ∫ t in (0 : ℝ)..1, w_abs t ^ (2 * q) = ∫ t in (0 : ℝ)..1, |w_lim t| ^ (2 * q) := rfl
    exact hcongr.trans hw_norm
  have hwa_E_eq : ∫ t in (0 : ℝ)..1, (g_abs t ^ 2 - x * w_abs t ^ 2) = m0 := by
    have hga2 : IntervalIntegrable (fun t => g_abs t ^ 2) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      exact (hg_abs_lp).integrable_sq
    have hwa2 : IntervalIntegrable (fun t => x * w_abs t ^ 2) volume 0 1 :=
      ((hw_c.abs.pow 2).const_mul x).intervalIntegrable_of_Icc (by norm_num)
    have hle : ∫ t in (0 : ℝ)..1, (g_abs t ^ 2 - x * w_abs t ^ 2) ≤ m0 := by
      rw [intervalIntegral.integral_sub hga2 hwa2, intervalIntegral.integral_const_mul]
      have : ∫ t in (0 : ℝ)..1, w_abs t ^ 2 = ∫ t in (0 : ℝ)..1, w_lim t ^ 2 :=
        intervalIntegral.integral_congr fun t _ => sq_abs _
      rw [this]; linarith [hg_abs_2_le, hg2_lsc]
    have hge : m0 ≤ ∫ t in (0 : ℝ)..1, (g_abs t ^ 2 - x * w_abs t ^ 2) := by
      have h0 : ∫ s in (0 : ℝ)..1, g_abs s = 0 := by rw [← hw_abs_eq 1 ⟨by norm_num, le_rfl⟩]; simp [w_abs, hw1]
      have hN : ∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, g_abs s| ^ (2 * q) = 1 := by
        calc _ = ∫ t in (0 : ℝ)..1, w_abs t ^ (2 * q) :=
              intervalIntegral.integral_congr fun t ht => by
                rw [Set.uIcc_of_le (by norm_num)] at ht; rw [← hw_abs_eq t ht, abs_of_nonneg (abs_nonneg _)]
          _ = 1 := hwa_norm
      have hJ := hm0_le g_abs ⟨hg_abs_lp, h0, by rw [hN]; norm_num⟩
      dsimp [J] at hJ
      rw [hN, Real.one_rpow, div_one] at hJ
      exact hJ.trans_eq (intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (by norm_num)] at ht; rw [← hw_abs_eq t ht])
    exact le_antisymm hle hge
  -- Apply lane_emden_minimizer_eq to (g_abs, w_abs) to get m0^(1/(2q-2)) * w_abs = y!
  have hwt_eq := lane_emden_minimizer_eq hp hx_lt hm0_pos ha_ref_pos ha_ref_gt hperiod_ref hg_abs_lp hw_abs_eq
    (by simp [w_abs, hw1]) (fun _ _ => abs_nonneg _) hwa_norm hwa_E_eq (fun h hh hh0 hpos => hm0_le h ⟨hh, hh0, hpos⟩)
  have hm0_eq_y : m0 = (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, m0 ^ (1 / (2 * q - 2)) * w_abs t = y t := fun t ht => by
      have h1 := hwt_eq t ht
      have h2 := hy_uniq t ht
      have hΦ_eq : Φ (m0 ^ (1 / (2 * q - 2)) * w_abs t) = Φ (y t) := by
        rcases le_total t (1 / 2) with hl | hr
        · exact (h1.2.1 hl).trans (h2.2.1 hl).symm
        · exact (h1.2.2 hr).trans (h2.2.2 hr).symm
      exact hΦ_mono.injOn ⟨mul_nonneg (Real.rpow_nonneg hm0_pos.le _) (abs_nonneg _), h1.1⟩ ⟨hy_nn t ht, h2.1⟩ hΦ_eq
    have hpow_int : ∫ t in (0 : ℝ)..1, y t ^ (2 * q) = m0 ^ p := by
      have hfn : ∀ t ∈ Set.Icc (0 : ℝ) 1, y t ^ (2 * q) = m0 ^ p * w_abs t ^ (2 * q) := fun t ht => by
        rw [← hpt t ht, Real.mul_rpow (Real.rpow_nonneg hm0_pos.le _) (abs_nonneg _),
            ← Real.rpow_mul hm0_pos.le]
        congr 2; dsimp [q]; unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith, (by linarith : p ≠ 0)]; ring
      have hc : ∫ t in (0 : ℝ)..1, y t ^ (2 * q) = ∫ t in (0 : ℝ)..1, m0 ^ p * w_abs t ^ (2 * q) :=
        intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; exact hfn t ht
      rw [hc, intervalIntegral.integral_const_mul, hwa_norm, mul_one]
    rw [hpow_int, ← Real.rpow_mul hm0_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  refine ⟨by rw [← hm0_eq_y]; exact hm0_pos, fun h hh hh0 hpos => by rw [← hm0_eq_y]; exact hm0_le h ⟨hh, hh0, hpos⟩, ?_⟩
  -- Uniqueness of nonnegative minimizers!
  intro h hh hh0 hw_nn hw_pos hJeq
  rw [← hm0_eq_y] at hJeq
  let N := ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, h s) ^ (2 * q)
  let c := N ^ (-(1 / (2 * q)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hw_pos _
  let hs : ℝ → ℝ := fun t => c * h t
  let ws : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, hs s
  have hws_eq : ∀ t, ws t = c * ∫ s in (0 : ℝ)..t, h s := fun t => intervalIntegral.integral_const_mul c h
  have hws_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ws t := fun t ht => by rw [hws_eq]; exact mul_nonneg hc_pos.le (hw_nn t ht)
  have hws_1 : ws 1 = 0 := by rw [hws_eq, hh0, mul_zero]
  have hws_norm : ∫ t in (0 : ℝ)..1, ws t ^ (2 * q) = 1 := by
    have hcongr : ∫ t in (0 : ℝ)..1, ws t ^ (2 * q) = c ^ (2 * q) * N := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hws_eq, Real.mul_rpow hc_pos.le (hw_nn t ht)]
    have h2q_ne : 2 * q ≠ 0 := by linarith
    rw [hcongr]; dsimp [c]; rw [← Real.rpow_mul hw_pos.le, show -(1 / (2 * q)) * (2 * q) = -1 by rw [neg_mul, one_div_mul_cancel h2q_ne],
      Real.rpow_neg_one, inv_mul_cancel₀ hw_pos.ne']
  have hws_E : ∫ t in (0 : ℝ)..1, (hs t ^ 2 - x * ws t ^ 2) = m0 := by
    have hcongr : ∫ t in (0 : ℝ)..1, (hs t ^ 2 - x * ws t ^ 2) =
        c ^ 2 * ∫ t in (0 : ℝ)..1, (h t ^ 2 - x * (∫ s in (0 : ℝ)..t, h s) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      change (c * h t) ^ 2 - x * ws t ^ 2 = c ^ 2 * (h t ^ 2 - x * (∫ s in (0 : ℝ)..t, h s) ^ 2)
      rw [hws_eq]; ring
    rw [hcongr]
    have hc2 : c ^ 2 = (N ^ (1 / q))⁻¹ := by
      dsimp [c]; rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hw_pos.le,
        ← Real.rpow_neg hw_pos.le]; congr 1; field_simp [hq_pos.ne']
    rw [hc2, inv_mul_eq_div, hJeq]
  have hws_uniq := lane_emden_minimizer_eq hp hx_lt hm0_pos ha_ref_pos ha_ref_gt hperiod_ref (hh.const_mul c)
    (fun _ _ => rfl) hws_1 hws_nn hws_norm hws_E (fun f hf hf0 hfpos => hm0_le f ⟨hf, hf0, hfpos⟩)
  let scale := (m0 ^ (1 / (2 * q - 2)) * c)⁻¹
  refine ⟨scale, inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos hm0_pos _) hc_pos), fun t ht => ?_⟩
  have h1 := hws_uniq t ht
  have h2 := hy_uniq t ht
  have hΦ_eq : Φ (m0 ^ (1 / (2 * q - 2)) * ws t) = Φ (y t) := by
    rcases le_total t (1 / 2) with hl | hr
    · exact (h1.2.1 hl).trans (h2.2.1 hl).symm
    · exact (h1.2.2 hr).trans (h2.2.2 hr).symm
  have heq := hΦ_mono.injOn ⟨mul_nonneg (Real.rpow_nonneg hm0_pos.le _) (hws_nn t ht), h1.1⟩ ⟨hy_nn t ht, h2.1⟩ hΦ_eq
  rw [hws_eq] at heq
  dsimp only [scale, q]; rw [← heq]; field_simp [(Real.rpow_pos_of_pos hm0_pos _).ne', hc_pos.ne']

-- Conjunct 3: m = 1 global optimality & a.e. uniqueness across all 5 regimes!
set_option maxHeartbeats 600000 in
private lemma part3_m1_optimal :
    ∀ (p : ℝ) (q₀ eigenvalue : ℝ), 1 < p →
      ∃ y z : ℝ → ℝ,
        let eps := epsSign 1 (eigenvalue - q₀)
        let qhat : ℝ → ℝ := fun t => q₀ + eps * |y t| ^ (2 * conjExp p - 2)
        ContinuousOn y (Set.Icc (0 : ℝ) 1) ∧ ContinuousOn z (Set.Icc (0 : ℝ) 1) ∧
        y 0 = 0 ∧ y 1 = 0 ∧ (∀ t ∈ Set.Ioo 0 1, 0 < y t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          y t = (∫ s in 0..t, z s) ∧
          z t = z 0 + ∫ s in 0..t, (qhat s - eigenvalue) * y s) ∧
        MemLp qhat (ENNReal.ofReal p) unitMeasure ∧
        IsNthDirichletEigenvalue qhat 1 eigenvalue ∧
        (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal =
          errZ p 1 (eigenvalue - q₀) ∧
        (∀ r : ℝ → ℝ, MemLp r (ENNReal.ofReal p) unitMeasure →
          IsNthDirichletEigenvalue r 1 eigenvalue →
          eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure ≤
            eLpNorm (r - fun _ => q₀) (ENNReal.ofReal p) unitMeasure ∧
          (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure =
            eLpNorm (r - fun _ => q₀) (ENNReal.ofReal p) unitMeasure →
            r =ᵐ[unitMeasure] qhat)) := by
  intro p q₀ eigenvalue hp
  have := unitMeasure_isFinite
  have hp_pos : 0 < p := by linarith
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq_pos : 0 < conjExp p := conjExp_pos hp
  let q := conjExp p
  set x := eigenvalue - q₀
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp, by dsimp [q]; unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith, hp_pos.ne']; ring⟩
  have hholder_pair : ∀ (δ u : ℝ → ℝ), MemLp δ (ENNReal.ofReal p) unitMeasure → ContinuousOn u (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u t) →
      ∫ t in (0 : ℝ)..1, δ t * u t ^ 2 ≤
        (eLpNorm δ (ENNReal.ofReal p) unitMeasure).toReal * (∫ t in (0 : ℝ)..1, u t ^ (2 * q)) ^ (1 / q) := by
    intro δ u hδ hu hu_nn
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq unitMeasure hpq hδ.aestronglyMeasurable.aemeasurable.enorm
      (((hu.pow 2).aestronglyMeasurable measurableSet_Icc).aemeasurable.enorm)
    have hδ_int : IntegrableOn (fun t => δ t * u t ^ 2) (Set.Icc 0 1) volume := by
      have hi := (memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) hδ).mul_continuousOn
        (by rw [Set.uIcc_of_le (by norm_num)]; exact hu.pow 2)
      rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at hi
    have hu_int : IntegrableOn (fun t => u t ^ (2 * q)) (Set.Icc 0 1) volume :=
      (hu.rpow_const fun _ _ => Or.inr (by linarith)).integrableOn_Icc
    have hLHS : ENNReal.ofReal (∫ t in (0 : ℝ)..1, δ t * u t ^ 2) ≤ ∫⁻ t, ‖δ t‖ₑ * ‖u t ^ 2‖ₑ ∂unitMeasure := by
      rw [intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      calc ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, δ t * u t ^ 2)
          ≤ ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, |δ t * u t ^ 2|) :=
            ENNReal.ofReal_le_ofReal (integral_mono hδ_int hδ_int.norm fun _ => le_abs_self _)
        _ = ∫⁻ t, ‖δ t‖ₑ * ‖u t ^ 2‖ₑ ∂unitMeasure := by
            simp_rw [← Real.norm_eq_abs]
            rw [ofReal_integral_eq_lintegral_ofReal hδ_int.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
            unfold unitMeasure; refine lintegral_congr fun t => ?_
            show ENNReal.ofReal |δ t * u t ^ 2| = ‖δ t‖ₑ * ‖u t ^ 2‖ₑ
            rw [abs_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    have hA : (∫⁻ t, ‖δ t‖ₑ ^ p ∂unitMeasure) ^ (1 / p) = eLpNorm δ (ENNReal.ofReal p) unitMeasure := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by simp [hp_pos]) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
    have hu_int_nn : 0 ≤ ∫ t in (0 : ℝ)..1, u t ^ (2 * q) := by
      rw [intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact setIntegral_nonneg measurableSet_Icc fun t ht => Real.rpow_nonneg (hu_nn t ht) _
    have hB : (∫⁻ t, ‖u t ^ 2‖ₑ ^ q ∂unitMeasure) ^ (1 / q) = ENNReal.ofReal ((∫ t in (0 : ℝ)..1, u t ^ (2 * q)) ^ (1 / q)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hu_int_nn (by positivity),
          intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ofReal_integral_eq_lintegral_ofReal hu_int (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact Real.rpow_nonneg (hu_nn t ht) _)]
      congr 1; unfold unitMeasure
      refine lintegral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hq_pos.le,
            ← Real.rpow_natCast (u t) 2, Nat.cast_ofNat, ← Real.rpow_mul (hu_nn t ht)])
    have hRHS_ne_top : eLpNorm δ (ENNReal.ofReal p) unitMeasure * ENNReal.ofReal ((∫ t in (0 : ℝ)..1, u t ^ (2 * q)) ^ (1 / q)) ≠ ∞ :=
      ENNReal.mul_ne_top hδ.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top
    change ∫⁻ t, ‖δ t‖ₑ * ‖u t ^ 2‖ₑ ∂unitMeasure ≤ (∫⁻ t, ‖δ t‖ₑ ^ p ∂unitMeasure) ^ (1 / p) * (∫⁻ t, ‖u t ^ 2‖ₑ ^ q ∂unitMeasure) ^ (1 / q) at h1
    rw [hA, hB] at h1
    have htot := hLHS.trans h1
    have hto := ENNReal.toReal_mono hRHS_ne_top htot
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hu_int_nn _)] at hto
    rcases le_or_gt (∫ t in (0 : ℝ)..1, δ t * u t ^ 2) 0 with hneg | hpos
    · exact hneg.trans (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hu_int_nn _))
    · rwa [ENNReal.toReal_ofReal hpos.le] at hto
  -- Extract first Dirichlet eigenfunction (u, v) > 0 on (0, 1) with v 0 = 1, v 1 < 0 for any feasible r!
  have hfirst_ef : ∀ r : ℝ → ℝ, MemLp r (ENNReal.ofReal p) unitMeasure → IsNthDirichletEigenvalue r 1 eigenvalue →
      ∃ u v : ℝ → ℝ, ContinuousOn u (Set.Icc 0 1) ∧ ContinuousOn v (Set.Icc 0 1) ∧
        u 0 = 0 ∧ u 1 = 0 ∧ v 0 = 1 ∧ v 1 < 0 ∧ (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < u t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, u t = ∫ s in (0 : ℝ)..t, v s ∧ v t = 1 + ∫ s in (0 : ℝ)..t, (r s - eigenvalue) * u s) ∧
        MemLp v 2 unitMeasure ∧ ∫ s in (0 : ℝ)..1, v s = 0 := by
    intro r hr hnth
    have hr_int : IntervalIntegrable r volume 0 1 :=
      memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) hr
    have hθ1 : pruferTheta (fun t => r t - eigenvalue) 1 = Real.pi := by
      simpa using (isNthDirichletEigenvalue_iff_pruferTheta hr_int (m := 1) (by norm_num)).mp hnth
    let f : ℝ → ℝ := fun t => r t - eigenvalue
    have hf : IntervalIntegrable f volume 0 1 := hr_int.sub intervalIntegrable_const
    obtain ⟨u, v, hu_c, hv_c, hu1, hu_ODE⟩ := hnth.1
    have hu0 : u 0 = 0 := by simpa using (hu_ODE 0 ⟨le_rfl, by norm_num⟩).1
    have hv0 : v 0 = 1 := by simpa using (hu_ODE 0 ⟨le_rfl, by norm_num⟩).2
    have ⟨hθ_ac, hθ0, hrep, hθ_ODE⟩ := prufer_rep hf
    have hθ_c : ContinuousOn (pruferTheta f) (Set.Icc 0 1) := by
      have := hθ_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this
    have ⟨hueq, hveq⟩ := linSol_eq_of_isSol hf hu_c hv_c hu_ODE
    have hθ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < pruferTheta f t ∧ pruferTheta f t < Real.pi := fun t ht => by
      have hgt0 : 0 < pruferTheta f t := by
        simpa using pruferTheta_gt_of_eq_int_pi (k := 0) hf hθ_ac hθ_ODE ⟨le_rfl, by norm_num⟩ (by simpa using hθ0) t ⟨ht.1, ht.2.le⟩
      have hltpi : pruferTheta f t < Real.pi := by
        by_contra hge; push Not at hge
        have hgt_all : ∀ s ∈ Set.Ioc t 1, Real.pi < pruferTheta f s := by
          rcases hge.eq_or_lt with heq | hgt
          · exact fun s hs => by simpa using pruferTheta_gt_of_eq_int_pi (k := 1) hf hθ_ac hθ_ODE ⟨ht.1.le, ht.2.le⟩ (by simpa using heq.symm) s hs
          · have hmem : Real.pi ∈ pruferTheta f '' Set.Icc (0 : ℝ) t :=
              intermediate_value_Icc ht.1.le (hθ_c.mono (Set.Icc_subset_Icc le_rfl ht.2.le))
                ⟨by rw [hθ0]; exact Real.pi_pos.le, hgt.le⟩
            obtain ⟨t0, ht0, ht0_eq⟩ := hmem
            exact fun s hs => by
              simpa using pruferTheta_gt_of_eq_int_pi (k := 1) hf hθ_ac hθ_ODE ⟨ht0.1, le_trans ht0.2 ht.2.le⟩ (by simpa using ht0_eq) s ⟨lt_of_le_of_lt ht0.2 hs.1, hs.2⟩
        linarith [hgt_all 1 ⟨ht.2, le_rfl⟩, hθ1]
      exact ⟨hgt0, hltpi⟩
    have hu_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < u t := fun t ht => by
      rw [hueq ⟨ht.1.le, ht.2.le⟩, (hrep t ⟨ht.1.le, ht.2.le⟩).1]
      exact mul_pos (Real.sqrt_pos.mpr ((linSol_spec hf).2.2.2.1 t ⟨ht.1.le, ht.2.le⟩))
        (Real.sin_pos_of_pos_of_lt_pi (hθ_pos t ht).1 (hθ_pos t ht).2)
    have hv1_neg : v 1 < 0 := by
      rw [hveq ⟨by norm_num, le_rfl⟩, (hrep 1 ⟨by norm_num, le_rfl⟩).2, hθ1, Real.cos_pi, mul_neg_one]
      have hr_pos : 0 < pruferR f 1 := Real.sqrt_pos.mpr ((linSol_spec hf).2.2.2.1 1 ⟨by norm_num, le_rfl⟩)
      linarith
    have hv_lp : MemLp v 2 unitMeasure := by
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hv_c.abs
      exact (memLp_top_of_bound (hv_c.aestronglyMeasurable measurableSet_Icc) M (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simpa [Real.norm_eq_abs] using hM ⟨t, ht, rfl⟩)).mono_exponent le_top
    exact ⟨u, v, hu_c, hv_c, hu0, hu1, hv0, hv1_neg, hu_pos, hu_ODE, hv_lp, by rw [← (hu_ODE 1 ⟨by norm_num, le_rfl⟩).1, hu1]⟩
  -- Extract (y, z) from part4_antiperiodic with m = 1, flipping sign if z 0 < 0 so y > 0 on (0, 1)
  obtain ⟨y0, z0, hy0_c, hz0_c, hy0_0, hz0_ne, hanti0, hODE0, hy0_lp, hy0_nth, hy0_err, hV2_0, hV1_0, hI0_0, hV3_0⟩ :=
    part4_antiperiodic p 1 q₀ eigenvalue hp (by norm_num)
  have hpos_ex : ∃ y z : ℝ → ℝ, Continuous y ∧ Continuous z ∧ y 0 = 0 ∧ y 1 = 0 ∧ z 0 ≠ 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < y t) ∧
      (∀ t : ℝ, y t = (∫ s in 0..t, z s) ∧ z t = z 0 + ∫ s in 0..t, ((q₀ + epsSign 1 x * |y s| ^ (2 * q - 2)) - eigenvalue) * y s) ∧
      MemLp (fun t => q₀ + epsSign 1 x * |y t| ^ (2 * q - 2)) (ENNReal.ofReal p) unitMeasure ∧
      IsNthDirichletEigenvalue (fun t => q₀ + epsSign 1 x * |y t| ^ (2 * q - 2)) 1 eigenvalue ∧
      (eLpNorm ((fun t => q₀ + epsSign 1 x * |y t| ^ (2 * q - 2)) - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal = errZ p 1 x ∧
      (x > (1 : ℕ) ^ 2 * Real.pi ^ 2 → V2 p x (sSup ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1)) = Real.sqrt x / (2 * (1 : ℕ))) ∧
      (0 < x → x < (1 : ℕ) ^ 2 * Real.pi ^ 2 → V1 p x (sSup ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1)) = Real.sqrt x / (2 * (1 : ℕ))) ∧
      (x = 0 → sSup ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1) = (2 * (1 : ℕ) * Real.sqrt q * I0 p) ^ (p - 1)) ∧
      (x < 0 → V3 p (-x) (sSup ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1)) = Real.sqrt (-x) / (2 * (1 : ℕ))) := by
    have hy0_1 : y0 1 = 0 := by have := (hanti0 0).1; simp [hy0_0] at this; exact this
    have hf_int0 : IntervalIntegrable (fun t => (q₀ + epsSign 1 x * |y0 t| ^ (2 * q - 2)) - eigenvalue) volume 0 1 :=
      ((continuous_const.add (continuous_const.mul (hy0_c.abs.rpow_const fun _ => Or.inr (by linarith)))).sub continuous_const).intervalIntegrable 0 1
    have hθ1 : pruferTheta (fun t => (q₀ + epsSign 1 x * |y0 t| ^ (2 * q - 2)) - eigenvalue) 1 = Real.pi := by
      simpa using (isNthDirichletEigenvalue_iff_pruferTheta
        ((continuous_const.add (continuous_const.mul (hy0_c.abs.rpow_const fun _ => Or.inr (by linarith)))).intervalIntegrable 0 1)
        (m := 1) (by norm_num)).mp hy0_nth
    have ⟨hθ_ac, hθ0, hrep, hθ_ODE⟩ := prufer_rep hf_int0
    have hθ_c : ContinuousOn (pruferTheta (fun t => (q₀ + epsSign 1 x * |y0 t| ^ (2 * q - 2)) - eigenvalue)) (Set.Icc 0 1) := by have := hθ_ac.continuousOn; rwa [Set.uIcc_of_le (by norm_num)] at this
    have ⟨hyeq, _⟩ := linSol_eq_of_isSol hf_int0 (hy0_c.div_const (z0 0)).continuousOn (hz0_c.div_const (z0 0)).continuousOn
      (fun t _ => by
        constructor
        · rw [intervalIntegral.integral_div, ← (hODE0 t).1]
        · have hfn : (fun s => (q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2) - eigenvalue) * (y0 s / z0 0)) =
              fun s => ((q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2) - eigenvalue) * y0 s) / z0 0 := by ext s; ring
          have hode_t := (hODE0 t).2
          have hcongr_t : ∫ s in (0 : ℝ)..t, (q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2) - eigenvalue) * y0 s =
              ∫ s in (0 : ℝ)..t, (q₀ + epsSign 1 (eigenvalue - q₀) * |y0 s| ^ (2 * conjExp p - 2) - eigenvalue) * y0 s := rfl
          rw [hfn, intervalIntegral.integral_div, show 1 + (∫ s in (0 : ℝ)..t, (q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2) - eigenvalue) * y0 s) / z0 0 = (z0 0 + ∫ s in (0 : ℝ)..t, (q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2) - eigenvalue) * y0 s) / z0 0 by rw [add_div, div_self hz0_ne], hcongr_t, ← hode_t])
    have hyn_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < y0 t / z0 0 := fun t ht => by
      have hgt0 : 0 < pruferTheta (fun s => (q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2)) - eigenvalue) t := by
        simpa using pruferTheta_gt_of_eq_int_pi (k := 0) hf_int0 hθ_ac hθ_ODE ⟨le_rfl, by norm_num⟩ (by simpa using hθ0) t ⟨ht.1, ht.2.le⟩
      have hltpi : pruferTheta (fun s => (q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2)) - eigenvalue) t < Real.pi := by
        by_contra hge; push Not at hge
        rcases hge.eq_or_lt with heq | hgt
        · have h1 := pruferTheta_gt_of_eq_int_pi (k := 1) hf_int0 hθ_ac hθ_ODE ⟨ht.1.le, ht.2.le⟩ (by simpa using heq.symm) 1 ⟨ht.2, le_rfl⟩
          simp only [Int.cast_one, one_mul] at h1; linarith [h1, hθ1]
        · have hmem : Real.pi ∈ pruferTheta (fun s => (q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2)) - eigenvalue) '' Set.Icc (0 : ℝ) t :=
            intermediate_value_Icc ht.1.le (hθ_c.mono (Set.Icc_subset_Icc le_rfl ht.2.le))
              ⟨by rw [hθ0]; exact Real.pi_pos.le, hgt.le⟩
          obtain ⟨t0, ht0, ht0_eq⟩ := hmem
          have h1 := pruferTheta_gt_of_eq_int_pi (k := 1) hf_int0 hθ_ac hθ_ODE ⟨ht0.1, le_trans ht0.2 ht.2.le⟩ (by simpa using ht0_eq) 1 ⟨lt_of_le_of_lt ht0.2 ht.2, le_rfl⟩
          simp only [Int.cast_one, one_mul] at h1; linarith [h1, hθ1]
      have hyeqt : y0 t / z0 0 = linY (fun s => (q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2)) - eigenvalue) t := hyeq ⟨ht.1.le, ht.2.le⟩
      rw [hyeqt, (hrep t ⟨ht.1.le, ht.2.le⟩).1]
      exact mul_pos (Real.sqrt_pos.mpr ((linSol_spec hf_int0).2.2.2.1 t ⟨ht.1.le, ht.2.le⟩)) (Real.sin_pos_of_pos_of_lt_pi hgt0 hltpi)
    rcases lt_or_gt_of_ne hz0_ne with hneg | hpos
    · refine ⟨fun t => -y0 t, fun t => -z0 t, hy0_c.neg, hz0_c.neg, by simp [hy0_0], by simp [hy0_1], by linarith,
        fun t ht => by
          have := hyn_pos t ht
          have h1 : y0 t < 0 := by have hm := mul_neg_of_pos_of_neg this hneg; rwa [div_mul_cancel₀ _ hneg.ne] at hm
          linarith,
        fun t => by
          simp only [abs_neg]
          constructor
          · rw [intervalIntegral.integral_neg, ← (hODE0 t).1]
          · have hfn : (fun s => (q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2) - eigenvalue) * -y0 s) =
                fun s => -((q₀ + epsSign 1 x * |y0 s| ^ (2 * q - 2) - eigenvalue) * y0 s) := by ext s; ring
            rw [hfn, intervalIntegral.integral_neg]; linarith [(hODE0 t).2],
        by simpa only [abs_neg] using hy0_lp,
        by simpa only [abs_neg] using hy0_nth,
        by simpa only [abs_neg] using hy0_err,
        by simpa only [abs_neg] using hV2_0,
        by simpa only [abs_neg] using hV1_0,
        by simpa only [abs_neg] using hI0_0,
        by simpa only [abs_neg] using hV3_0⟩
    · exact ⟨y0, z0, hy0_c, hz0_c, hy0_0, hy0_1, hz0_ne, fun t ht => (div_pos_iff_of_pos_right hpos).mp (hyn_pos t ht),
        hODE0, hy0_lp, hy0_nth, hy0_err, hV2_0, hV1_0, hI0_0, hV3_0⟩
  obtain ⟨y, z, hy_c, hz_c, hy0, hy1, hz0, hy_pos, hODE, hy_lp, hy_nth, hy_err, hV2, hV1, hI0, hV3⟩ := hpos_ex
  refine ⟨y, z, hy_c.continuousOn, hz_c.continuousOn, hy0, hy1, hy_pos, fun t _ => hODE t, hy_lp, hy_nth, hy_err, ?_⟩
  intro r hr hnth
  let qhat : ℝ → ℝ := fun t => q₀ + epsSign 1 x * |y t| ^ (2 * q - 2)
  have hnorm_qhat : (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal =
      (∫ t in (0 : ℝ)..1, |epsSign 1 x| ^ p * y t ^ (2 * q)) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by simp [hp_pos]) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_rpow]
    congr 1
    have hcont : Continuous (fun t => |epsSign 1 x| ^ p * |y t| ^ (2 * q)) :=
      continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith))
    have hcongr_y : ∫ t in Set.Icc (0 : ℝ) 1, |epsSign 1 x| ^ p * |y t| ^ (2 * q) = ∫ t in Set.Icc (0 : ℝ) 1, |epsSign 1 x| ^ p * y t ^ (2 * q) :=
      setIntegral_congr_fun measurableSet_Icc fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | h0
        · simp [hy0]
        · rcases eq_or_lt_of_le ht.2 with rfl | h1
          · simp [hy1]
          · rw [abs_of_pos (hy_pos t ⟨h0, h1⟩)]
    rw [intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc, ← hcongr_y]
    have hlin_q : ∫⁻ t, ‖qhat t - q₀‖ₑ ^ p ∂unitMeasure = ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) 1, |epsSign 1 x| ^ p * |y t| ^ (2 * q)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc (Filter.Eventually.of_forall fun _ => by positivity)]
      unfold unitMeasure; refine lintegral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
        dsimp only [qhat]; rw [add_sub_cancel_left]
        rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le, Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _),
            show (2 * q - 2) * p = 2 * q by dsimp [q]; unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith]; ring])
    change (∫⁻ t, ‖qhat t - q₀‖ₑ ^ p ∂unitMeasure).toReal = _
    rw [hlin_q, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity)]
  have hle_iff_toReal : ∀ {a b : ℝ≥0∞}, a ≠ ∞ → b ≠ ∞ → (a ≤ b ↔ a.toReal ≤ b.toReal) := fun ha hb =>
    (ENNReal.toReal_le_toReal ha hb).symm
  have hqhat_ne_top : eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure ≠ ∞ := (hy_lp.sub (memLp_const q₀)).eLpNorm_lt_top.ne
  have hr_ne_top : eLpNorm (r - fun _ => q₀) (ENNReal.ofReal p) unitMeasure ≠ ∞ := (hr.sub (memLp_const q₀)).eLpNorm_lt_top.ne
  by_cases hgt : x > Real.pi ^ 2
  · -- Case 1: x > π², eps = 1, Picone test with w = y!
    have heps : epsSign 1 x = 1 := by unfold epsSign; rw [if_pos (by simpa using hgt)]
    obtain ⟨u, v, hu_c, hv_c, hu0, hu1, hv0, hv1, hu_pos, hu_ODE, _, _⟩ := hfirst_ef r hr hnth
    have hpic := picone_rayleigh
      ((memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) hr).sub intervalIntegrable_const)
      (((continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith)))).sub continuous_const).intervalIntegrable 0 1)
      hu_c hv_c hy_c.continuousOn hz_c.continuousOn hu_pos hu1 hy0 hy1 (by rw [hv0]; norm_num) hv1.ne
      (fun t ht => ⟨(hu_ODE t ht).1, by rw [hv0]; exact (hu_ODE t ht).2⟩) (fun t _ => hODE t)
    have hI_pos : 0 < ∫ t in (0 : ℝ)..1, y t ^ (2 * q) :=
      intervalIntegral.integral_pos (by norm_num) (hy_c.continuousOn.rpow_const fun _ _ => Or.inr (by linarith))
        (fun t ht => Real.rpow_nonneg (by
          rcases eq_or_lt_of_le ht.2 with rfl | h1
          · rw [hy1]
          · exact (hy_pos t ⟨ht.1, h1⟩).le) _)
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Real.rpow_pos_of_pos (hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩) _⟩
    have hy_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ y t := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · rw [hy0]
      · rcases eq_or_lt_of_le ht.2 with rfl | h1
        · rw [hy1]
        · exact (hy_pos t ⟨h0, h1⟩).le
    have hqhat_c : Continuous qhat := continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith : (0 : ℝ) ≤ 2 * conjExp p - 2)))
    have hIBP_y : ∫ t in (0 : ℝ)..1, (z t ^ 2 + (qhat t - eigenvalue) * y t ^ 2) = 0 := by
      have hqf_i : IntervalIntegrable (fun s => (qhat s - eigenvalue) * y s) volume 0 1 := ((hqhat_c.sub continuous_const).mul hy_c).intervalIntegrable 0 1
      have hy_ac : AbsolutelyContinuousOnInterval y 0 1 :=
        ac_congr_uIcc ((hz_c.intervalIntegrable 0 1).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc) fun t _ => (hODE t).1.symm
      have hz_ac : AbsolutelyContinuousOnInterval z 0 1 :=
        ac_congr_uIcc ((ac_const (z 0) 0 1).add (hqf_i.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc)) fun t _ => (hODE t).2.symm
      have hIBP := hz_ac.integral_deriv_mul_eq_sub hy_ac
      have h1 : ∫ t in (0 : ℝ)..1, deriv z t * y t = ∫ t in (0 : ℝ)..1, (qhat t - eigenvalue) * y t ^ 2 := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hqf_i.ae_hasDerivAt_integral] with t hdt ht
        have hdz : HasDerivAt z ((qhat t - eigenvalue) * y t) t := by
          have := (hasDerivAt_const t (z 0)).add (hdt (Set.uIoc_subset_uIcc ht) 0 Set.left_mem_uIcc)
          rw [zero_add] at this; exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hODE s).2)
        rw [hdz.deriv]; ring
      have h2 : ∫ t in (0 : ℝ)..1, z t * deriv y t = ∫ t in (0 : ℝ)..1, z t ^ 2 := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(hz_c.intervalIntegrable 0 1).ae_hasDerivAt_integral] with t hdt ht
        have hdy : HasDerivAt y (z t) t := (hdt (Set.uIoc_subset_uIcc ht) 0 Set.left_mem_uIcc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hODE s).1)
        rw [hdy.deriv]; ring
      have hi_dzy : IntervalIntegrable (fun t => deriv z t * y t) volume 0 1 :=
        ((((hqhat_c.sub (continuous_const (y := eigenvalue))).mul hy_c).mul hy_c).intervalIntegrable 0 1).congr_ae (by
          filter_upwards [ae_restrict_of_ae hqf_i.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_uIoc] with t hdt ht
          have hdz := ((hasDerivAt_const t (z 0)).add (hdt (Set.uIoc_subset_uIcc ht) 0 Set.left_mem_uIcc)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hODE s).2)
          rw [zero_add] at hdz; change _ = deriv z t * y t; rw [hdz.deriv]; rfl)
      have hi_zdy : IntervalIntegrable (fun t => z t * deriv y t) volume 0 1 :=
        ((hz_c.mul hz_c).intervalIntegrable 0 1).congr_ae (by
          filter_upwards [ae_restrict_of_ae (hz_c.intervalIntegrable 0 1).ae_hasDerivAt_integral, ae_restrict_mem measurableSet_uIoc] with t hdt ht
          change z t * z t = z t * deriv y t; rw [((hdt (Set.uIoc_subset_uIcc ht) 0 Set.left_mem_uIcc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hODE s).1)).deriv])
      rw [intervalIntegral.integral_add hi_dzy hi_zdy, h1, h2, hy0, hy1, mul_zero, mul_zero, sub_self] at hIBP
      rw [intervalIntegral.integral_add (f := fun t => z t ^ 2) (g := fun t => (qhat t - eigenvalue) * y t ^ 2) ((hz_c.pow 2).intervalIntegrable 0 1)
            (((hqhat_c.sub continuous_const).mul (hy_c.pow 2)).intervalIntegrable 0 1)]
      linarith
    have hdiff_eq : ∫ t in (0 : ℝ)..1, (z t ^ 2 + (r t - eigenvalue) * y t ^ 2) =
        (∫ t in (0 : ℝ)..1, (r t - q₀) * y t ^ 2) - ∫ t in (0 : ℝ)..1, y t ^ (2 * q) := by
      have hi1 : IntervalIntegrable (fun t => z t ^ 2 + (qhat t - eigenvalue) * y t ^ 2) volume 0 1 :=
        ((hz_c.pow 2).add (((continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith)))).sub continuous_const).mul (hy_c.pow 2))).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t => (r t - q₀) * y t ^ 2) volume 0 1 :=
        ((memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) (hr.sub (memLp_const q₀))).mul_continuousOn
          (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c.continuousOn.pow 2))
      have hi3 : IntervalIntegrable (fun t => y t ^ (2 * q)) volume 0 1 :=
        (hy_c.continuousOn.rpow_const fun _ _ => Or.inr (by linarith)).intervalIntegrable_of_Icc (by norm_num)
      have hcongr : ∫ t in (0 : ℝ)..1, (z t ^ 2 + (r t - eigenvalue) * y t ^ 2) =
          ∫ t in (0 : ℝ)..1, ((z t ^ 2 + (qhat t - eigenvalue) * y t ^ 2) + ((r t - q₀) * y t ^ 2 - y t ^ (2 * q))) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          have hnn := hy_nn t ht
          have hpow : |y t| ^ (2 * q - 2) * y t ^ 2 = y t ^ (2 * q) := by
            rw [abs_of_nonneg hnn]
            rcases hnn.eq_or_lt with h0 | hpos
            · simp [← h0, Real.zero_rpow (by linarith : 2 * q ≠ 0)]
            · rw [← Real.rpow_natCast (y t) 2, Nat.cast_ofNat, ← Real.rpow_add hpos]; congr 1; ring
          dsimp [qhat]; rw [heps, one_mul]; linarith [hpow]
      rw [hcongr, intervalIntegral.integral_add hi1 (hi2.sub hi3), hIBP_y, zero_add, intervalIntegral.integral_sub hi2 hi3]
    have hnorm_val : (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal =
        (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) := by
      simpa [heps] using hnorm_qhat
    have hhol := hholder_pair (r - fun _ => q₀) y (hr.sub (memLp_const q₀)) hy_c.continuousOn hy_nn
    have hprod_I : (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) * (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / q) =
        ∫ t in (0 : ℝ)..1, y t ^ (2 * q) := by
      rw [← Real.rpow_add hI_pos, show 1 / p + 1 / q = 1 by dsimp [q]; unfold conjExp; field_simp [hp_pos.ne', show p - 1 ≠ 0 by linarith]; ring, Real.rpow_one]
    have hle_R : (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal ≤
        (eLpNorm (r - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal := by
      rw [hnorm_val]
      have h1 : ∫ t in (0 : ℝ)..1, y t ^ (2 * q) ≤
          (eLpNorm (r - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal * (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / q) := by
        have hle1 : ∫ t in (0 : ℝ)..1, y t ^ (2 * q) ≤ ∫ t in (0 : ℝ)..1, (r t - q₀) * y t ^ 2 := by linarith [hpic.1, hdiff_eq]
        exact hle1.trans hhol
      conv_lhs at h1 => rw [← hprod_I]
      exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hI_pos _)
    refine ⟨(hle_iff_toReal hqhat_ne_top hr_ne_top).mpr hle_R, fun heq_norm => ?_⟩
    have hto_eq := congrArg ENNReal.toReal heq_norm
    have hpair_eq : ∫ t in (0 : ℝ)..1, (r t - q₀) * y t ^ 2 = ∫ t in (0 : ℝ)..1, y t ^ (2 * q) :=
      le_antisymm (by rw [← hprod_I, ← hnorm_val, hto_eq]; exact hhol) (by linarith [hpic.1, hdiff_eq])
    have hpic0 : ∫ t in (0 : ℝ)..1, (z t ^ 2 + (r t - eigenvalue) * y t ^ 2) = 0 := by linarith [hdiff_eq, hpair_eq]
    obtain ⟨c, hceq⟩ := hpic.2 hpic0
    have hconst_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, (r s - qhat s) * y s = 0 := fun t ht => by
      have h1 := (hODE t).2
      have h2 := (hu_ODE t ht).2
      have hcz0 : z 0 = c := by have := (hceq 0 ⟨le_rfl, by norm_num⟩).2; rw [hv0, mul_one] at this; exact this
      have hzt : z t = c * v t := (hceq t ht).2
      have hsub : ∫ s in (0 : ℝ)..t, (r s - eigenvalue) * y s = c * ∫ s in (0 : ℝ)..t, (r s - eigenvalue) * u s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht.1] at hs
        rw [(hceq s ⟨hs.1, le_trans hs.2 ht.2⟩).1]; ring
      have hi1 : IntervalIntegrable (fun s => (r s - eigenvalue) * y s) volume 0 t :=
        ((((memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) hr).sub intervalIntegrable_const).mul_continuousOn
          (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact hy_c.continuousOn)).mono_set (by
          rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Set.Icc_subset_Icc le_rfl ht.2))
      have hi2 : IntervalIntegrable (fun s => (qhat s - eigenvalue) * y s) volume 0 t :=
        (((continuous_const.add (continuous_const.mul (hy_c.abs.rpow_const fun _ => Or.inr (by linarith)))).sub continuous_const).mul hy_c).intervalIntegrable 0 t
      have hfn : (fun s => (r s - qhat s) * y s) = fun s => (r s - eigenvalue) * y s - (qhat s - eigenvalue) * y s := by ext s; ring
      rw [hfn, intervalIntegral.integral_sub hi1 hi2, hsub]
      have hmul := congrArg (c * ·) h2; rw [mul_add, mul_one] at hmul; linarith
    have hi_diff : IntervalIntegrable (fun s => (r s - qhat s) * y s) volume 0 1 :=
      ((memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) (hr.sub hy_lp)).mul_continuousOn
        (by rw [Set.uIcc_of_le (by norm_num)]; exact hy_c.continuousOn))
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hi_diff.ae_hasDerivAt_integral,
      ae_restrict_of_ae (ae_ne_zero_one)]
      with t ht hdt hne
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 hne.1.symm, lt_of_le_of_ne ht.2 hne.2⟩
    have hd0 : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, (r u - qhat u) * y u) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; exact hconst_int s ⟨hs.1.le, hs.2.le⟩)
    have heq0 : (r t - qhat t) * y t = 0 := (hd0.unique (hdt (by rwa [Set.uIcc_of_le (by norm_num)]) 0 Set.left_mem_uIcc)).symm
    linarith [(mul_eq_zero.mp heq0).resolve_right (hy_pos t ht_ioo).ne']
  · by_cases heq : x = Real.pi ^ 2
    · -- Case 2: x = π², qhat = q₀, err = 0!
      have heps : epsSign 1 x = 0 := by unfold epsSign; rw [if_neg (by simpa using hgt), if_pos (by simpa using heq)]
      have hqeq : qhat = fun _ => q₀ := by ext t; simp [qhat, heps]
      have hzero : eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure = 0 := by rw [hqeq, sub_self, eLpNorm_zero]
      refine ⟨by rw [hzero]; exact zero_le, fun heq_n => ?_⟩
      rw [hzero] at heq_n
      have hae := (eLpNorm_eq_zero_iff ((hr.sub (memLp_const q₀)).aestronglyMeasurable) (by simp [hp_pos])).mp heq_n.symm
      filter_upwards [hae] with t ht
      have hsub : r t - q₀ = 0 := ht
      show r t = q₀ + epsSign 1 x * |y t| ^ (2 * conjExp p - 2)
      rw [heps]; linarith
    · -- Case 3: x < π², eps = -1, direct method + lane_emden_variational + holder_eq_ae_of_pos!
      have hx_lt : x < Real.pi ^ 2 := lt_of_le_of_ne (not_lt.mp hgt) heq
      have heps : epsSign 1 x = -1 := by unfold epsSign; rw [if_neg (by simpa using hgt), if_neg (by simpa using heq)]
      have hy_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ y t := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | h0
        · rw [hy0]
        · rcases eq_or_lt_of_le ht.2 with rfl | h1
          · rw [hy1]
          · exact (hy_pos t ⟨h0, h1⟩).le
      -- Extract a_ref > 0 satisfying period = 1/2 from V1 / I0 / V3
      have hex_ref : ∃ a_ref : ℝ, 0 < a_ref ∧ (x < 0 → (q * (-x)) ^ ((p - 1) / 2) < a_ref) ∧
          ∫ u in (0 : ℝ)..a_ref, (Real.sqrt ((x * a_ref ^ 2 + 1 / q * a_ref ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)))⁻¹ = 1 / 2 := by
        let a_ref := sSup ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1)
        by_cases hpos : 0 < x
        · have hv1 := hV1 hpos (by simpa only [Nat.cast_one, one_pow, one_mul] using hx_lt)
          have ha_pos : 0 < a_ref := by
            have _hne : ((fun t => |y t|) '' Set.Icc (0 : ℝ) 1).Nonempty := ⟨|y (1 / 2)|, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
            have hmem : |y (1 / 2)| ≤ a_ref := le_csSup (isCompact_Icc.bddAbove_image hy_c.abs.continuousOn) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
            exact lt_of_lt_of_le (by rw [abs_of_pos (hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩)]; exact hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩) hmem
          refine ⟨a_ref, ha_pos, fun h => by linarith, ?_⟩
          have hcongr : ∫ u in (0 : ℝ)..a_ref, (Real.sqrt ((x * a_ref ^ 2 + 1 / q * a_ref ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)))⁻¹ =
              (Real.sqrt x * a_ref)⁻¹ * ∫ u in (0 : ℝ)..a_ref, (Real.sqrt ((1 - (u / a_ref) ^ 2) + a_ref ^ (2 * q - 2) / (q * x) * (1 - (u / a_ref) ^ (2 * q))))⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le ha_pos.le] at hu
            have ha_p : a_ref ^ (2 * q) = a_ref ^ (2 * q - 2) * a_ref ^ 2 := by
              conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
              rw [Real.rpow_add ha_pos, show a_ref ^ (2 : ℝ) = a_ref ^ 2 by norm_cast]
            have hfac : (x * a_ref ^ 2 + 1 / q * a_ref ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q) =
                x * a_ref ^ 2 * ((1 - (u / a_ref) ^ 2) + a_ref ^ (2 * q - 2) / (q * x) * (1 - (u / a_ref) ^ (2 * q))) := by
              rw [Real.div_rpow hu.1 ha_pos.le, ha_p]
              have hne_a2 : a_ref ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
              field_simp [hq_pos.ne', hpos.ne', ha_pos.ne', hne_a2]; ring
            rw [hfac, Real.sqrt_mul (by positivity), show Real.sqrt (x * a_ref ^ 2) = Real.sqrt x * a_ref by rw [Real.sqrt_mul hpos.le, Real.sqrt_sq ha_pos.le], mul_inv]
          rw [hcongr]
          have h2 := intervalIntegral.integral_comp_div
            (fun t => (Real.sqrt ((1 - t ^ 2) + a_ref ^ (2 * q - 2) / (q * x) * (1 - t ^ (2 * q))))⁻¹) ha_pos.ne' (a := 0) (b := a_ref)
          simp only [zero_div, div_self ha_pos.ne', smul_eq_mul] at h2
          rw [h2]; change (Real.sqrt x * a_ref)⁻¹ * (a_ref * V1 p x a_ref) = 1 / 2
          rw [hv1]; simp only [Nat.cast_one, mul_one]; field_simp [ha_pos.ne', (Real.sqrt_pos.mpr hpos).ne']
        · by_cases hx0 : x = 0
          · have hi0 := hI0 hx0
            have ha_pos : 0 < a_ref := by
              have hmem : |y (1 / 2)| ≤ a_ref := le_csSup (isCompact_Icc.bddAbove_image hy_c.abs.continuousOn) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
              exact lt_of_lt_of_le (by rw [abs_of_pos (hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩)]; exact hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩) hmem
            refine ⟨a_ref, ha_pos, fun h => by linarith, ?_⟩
            have hI0_pos : 0 < I0 p := by
              by_contra hnp; push Not at hnp
              have h0 : 0 ≤ I0 p := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
              have heq0 : I0 p = 0 := le_antisymm hnp h0
              rw [heq0, mul_zero, Real.zero_rpow (by linarith)] at hi0; linarith
            have ha_qm1 : a_ref ^ (q - 1) = 2 * Real.sqrt q * I0 p := by
              dsimp only [a_ref]; rw [hi0]; simp only [Nat.cast_one, mul_one]; rw [← Real.rpow_mul (by positivity)]
              have : (p - 1) * (q - 1) = 1 := by dsimp [q]; unfold conjExp; field_simp [show p - 1 ≠ 0 by linarith]; ring
              rw [this, Real.rpow_one]
            have hsq : Real.sqrt (a_ref ^ (2 * q) / q) = a_ref ^ q / Real.sqrt q := by
              rw [Real.sqrt_div (by positivity), show a_ref ^ (2 * q) = (a_ref ^ q) ^ 2 by
                rw [← Real.rpow_natCast (a_ref ^ q) 2, Nat.cast_ofNat, ← Real.rpow_mul ha_pos.le]; ring_nf,
                Real.sqrt_sq (Real.rpow_nonneg ha_pos.le _)]
            have hcongr : ∫ u in (0 : ℝ)..a_ref, (Real.sqrt ((x * a_ref ^ 2 + 1 / q * a_ref ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)))⁻¹ =
                (Real.sqrt q / a_ref ^ q) * ∫ u in (0 : ℝ)..a_ref, (Real.sqrt (1 - (u / a_ref) ^ (2 * q)))⁻¹ := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun u hu => ?_
              rw [Set.uIcc_of_le ha_pos.le] at hu; rw [hx0]
              have hfac : (0 * a_ref ^ 2 + 1 / q * a_ref ^ (2 * q)) - 0 * u ^ 2 - 1 / q * u ^ (2 * q) =
                  a_ref ^ (2 * q) / q * (1 - (u / a_ref) ^ (2 * q)) := by
                rw [Real.div_rpow hu.1 ha_pos.le]; field_simp [hq_pos.ne', (Real.rpow_pos_of_pos ha_pos (2 * q)).ne']; ring
              rw [hfac, Real.sqrt_mul (by positivity), hsq, mul_inv, inv_div]
            rw [hcongr]
            have h2 := intervalIntegral.integral_comp_div (fun t => (Real.sqrt (1 - t ^ (2 * q)))⁻¹) ha_pos.ne' (a := 0) (b := a_ref)
            simp only [zero_div, div_self ha_pos.ne', smul_eq_mul] at h2
            rw [h2]; change (Real.sqrt q / a_ref ^ q) * (a_ref * I0 p) = 1 / 2
            have hdiv : a_ref / a_ref ^ q = (a_ref ^ (q - 1))⁻¹ := by rw [Real.rpow_sub ha_pos, Real.rpow_one, inv_div]
            rw [show (Real.sqrt q / a_ref ^ q) * (a_ref * I0 p) = Real.sqrt q * I0 p * (a_ref / a_ref ^ q) by ring, hdiv, ha_qm1]
            field_simp [(Real.sqrt_pos.mpr hq_pos).ne', hI0_pos.ne']; rw [div_self (Real.sqrt_pos.mpr hq_pos).ne']
          · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx0
            have hd_pos : 0 < -x := by linarith
            have hex3 := (V3_existsUnique (m := 1) hp (by norm_num) hd_pos).exists
            let α := Classical.choose hex3
            have hα_spec := Classical.choose_spec hex3
            change α ∈ Set.Ioi ((q * (-x)) ^ ((p - 1) / 2)) ∧ V3 p (-x) α = Real.sqrt (-x) / (2 * 1) at hα_spec
            have hα_pos : 0 < α := lt_trans (Real.rpow_pos_of_pos (by positivity) _) hα_spec.1
            refine ⟨α, hα_pos, fun _ => hα_spec.1, ?_⟩
            have hcongr : ∫ u in (0 : ℝ)..α, (Real.sqrt ((x * α ^ 2 + 1 / q * α ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q)))⁻¹ =
                (Real.sqrt (-x) * α)⁻¹ * ∫ u in (0 : ℝ)..α, (Real.sqrt (α ^ (2 * q - 2) / (q * (-x)) * (1 - (u / α) ^ (2 * q)) - (1 - (u / α) ^ 2)))⁻¹ := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun u hu => ?_
              rw [Set.uIcc_of_le hα_pos.le] at hu
              have ha_p : α ^ (2 * q) = α ^ (2 * q - 2) * α ^ 2 := by
                conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 by ring]
                rw [Real.rpow_add hα_pos, show α ^ (2 : ℝ) = α ^ 2 by norm_cast]
              have hfac : (x * α ^ 2 + 1 / q * α ^ (2 * q)) - x * u ^ 2 - 1 / q * u ^ (2 * q) =
                  (-x) * α ^ 2 * (α ^ (2 * q - 2) / (q * (-x)) * (1 - (u / α) ^ (2 * q)) - (1 - (u / α) ^ 2)) := by
                rw [Real.div_rpow hu.1 hα_pos.le, ha_p]
                have hne_a2 : α ^ (2 * q - 2) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
                field_simp [hq_pos.ne', hd_pos.ne', hα_pos.ne', hne_a2]; ring
              rw [hfac, Real.sqrt_mul (by positivity), show Real.sqrt ((-x) * α ^ 2) = Real.sqrt (-x) * α by rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hα_pos.le], mul_inv]
            rw [hcongr]
            have h2 := intervalIntegral.integral_comp_div
              (fun t => (Real.sqrt (α ^ (2 * q - 2) / (q * (-x)) * (1 - t ^ (2 * q)) - (1 - t ^ 2)))⁻¹) hα_pos.ne' (a := 0) (b := α)
            simp only [zero_div, div_self hα_pos.ne', smul_eq_mul] at h2
            rw [h2]; change (Real.sqrt (-x) * α)⁻¹ * (α * V3 p (-x) α) = 1 / 2
            rw [hα_spec.2]; simp only [Nat.cast_one, mul_one]; field_simp [hα_pos.ne', (Real.sqrt_pos.mpr hd_pos).ne']
      obtain ⟨a_ref, ha_ref_pos, ha_ref_gt, hperiod_ref⟩ := hex_ref
      have hvar := lane_emden_variational hp hx_lt ha_ref_pos ha_ref_gt hperiod_ref hy_c.continuousOn hz_c.continuousOn hy0 hy1 hy_pos
        (fun t ht => ⟨(hODE t).1, by
          have h := (hODE t).2
          have hc : ∫ s in (0 : ℝ)..t, (-(y s ^ (2 * q - 2)) - x) * y s = ∫ s in (0 : ℝ)..t, (q₀ + epsSign 1 x * |y s| ^ (2 * q - 2) - eigenvalue) * y s :=
            intervalIntegral.integral_congr fun s hs => by
              rw [Set.uIcc_of_le ht.1] at hs
              rw [heps, abs_of_nonneg (hy_nn s ⟨hs.1, le_trans hs.2 ht.2⟩)]
              dsimp [x]; ring
          rw [hc]; exact h⟩)
      have hI_pos : 0 < ∫ t in (0 : ℝ)..1, y t ^ (2 * q) :=
        intervalIntegral.integral_pos (by norm_num) (hy_c.continuousOn.rpow_const fun _ _ => Or.inr (by linarith))
          (fun t ht => Real.rpow_nonneg (hy_nn t ⟨ht.1.le, ht.2⟩) _)
          ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Real.rpow_pos_of_pos (hy_pos (1 / 2) ⟨by norm_num, by norm_num⟩) _⟩
      have hnorm_val : (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal =
          (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) := by
        simpa [heps] using hnorm_qhat
      obtain ⟨u, v, hu_c, hv_c, hu0, hu1, hv0, hv1, hu_pos, hu_ODE, hv_lp, hv0_int⟩ := hfirst_ef r hr hnth
      have hu_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u t := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | h0
        · rw [hu0]
        · rcases eq_or_lt_of_le ht.2 with rfl | h1
          · rw [hu1]
          · exact (hu_pos t ⟨h0, h1⟩).le
      have hIu_pos : 0 < ∫ t in (0 : ℝ)..1, u t ^ (2 * q) :=
        intervalIntegral.integral_pos (by norm_num) (hu_c.rpow_const fun _ _ => Or.inr (by linarith))
          (fun t ht => Real.rpow_nonneg (hu_nn t ⟨ht.1.le, ht.2⟩) _)
          ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Real.rpow_pos_of_pos (hu_pos (1 / 2) ⟨by norm_num, by norm_num⟩) _⟩
      have hIBP_u : ∫ t in (0 : ℝ)..1, (v t ^ 2 - x * u t ^ 2) = ∫ t in (0 : ℝ)..1, (q₀ - r t) * u t ^ 2 := by
        have hu_ac : AbsolutelyContinuousOnInterval u 0 1 :=
          ac_congr_uIcc ((hv_c.intervalIntegrable_of_Icc (by norm_num)).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc) fun t ht => by
            rw [Set.uIcc_of_le (by norm_num)] at ht; exact (hu_ODE t ht).1.symm
        have hrf_int : IntervalIntegrable (fun s => (r s - eigenvalue) * u s) volume 0 1 :=
          (((memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) hr).sub intervalIntegrable_const).mul_continuousOn
            (by rw [Set.uIcc_of_le (by norm_num)]; exact hu_c))
        have hv_ac : AbsolutelyContinuousOnInterval v 0 1 :=
          ac_congr_uIcc ((ac_const 1 0 1).add (hrf_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc)) fun t ht => by
            rw [Set.uIcc_of_le (by norm_num)] at ht; exact (hu_ODE t ht).2.symm
        have hIBP := hv_ac.integral_deriv_mul_eq_sub hu_ac
        have h1 : ∫ t in (0 : ℝ)..1, deriv v t * u t = ∫ t in (0 : ℝ)..1, (r t - eigenvalue) * u t ^ 2 := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hrf_int.ae_hasDerivAt_integral,
            ae_ne_zero_one] with t hdt hne ht
          rw [Set.uIoc_of_le (by norm_num)] at ht
          have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 hne.2⟩
          have hdv : HasDerivAt v ((r t - eigenvalue) * u t) t := by
            have := (hasDerivAt_const t (1 : ℝ)).add (hdt (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩) 0 Set.left_mem_uIcc)
            rw [zero_add] at this; exact this.congr_of_eventuallyEq (by
              filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
              exact (hu_ODE s ⟨hs.1.le, hs.2.le⟩).2)
          rw [hdv.deriv]; ring
        have h2 : ∫ t in (0 : ℝ)..1, v t * deriv u t = ∫ t in (0 : ℝ)..1, v t ^ 2 := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [(hv_c.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral,
            ae_ne_zero_one] with t hdt hne ht
          rw [Set.uIoc_of_le (by norm_num)] at ht
          have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 hne.2⟩
          have hdu : HasDerivAt u (v t) t := (hdt (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩) 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
            filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs
            exact (hu_ODE s ⟨hs.1.le, hs.2.le⟩).1)
          rw [hdu.deriv]; ring
        have hi_dvu : IntervalIntegrable (fun t => deriv v t * u t) volume 0 1 :=
          (hrf_int.mul_continuousOn (by rw [Set.uIcc_of_le (by norm_num)]; exact hu_c)).congr_ae (by
            filter_upwards [ae_restrict_of_ae hrf_int.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_uIoc,
              ae_restrict_of_ae (ae_ne_zero_one)] with t hdt ht hne
            rw [Set.uIoc_of_le (by norm_num)] at ht
            have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 hne.2⟩
            have hdv := ((hasDerivAt_const t (1 : ℝ)).add (hdt (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩) 0 Set.left_mem_uIcc)).congr_of_eventuallyEq (by
              filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; exact (hu_ODE s ⟨hs.1.le, hs.2.le⟩).2)
            rw [zero_add] at hdv; rw [hdv.deriv])
        have hi_vdu : IntervalIntegrable (fun t => v t * deriv u t) volume 0 1 :=
          ((hv_c.mul hv_c).intervalIntegrable_of_Icc (by norm_num)).congr_ae (by
            filter_upwards [ae_restrict_of_ae (hv_c.intervalIntegrable_of_Icc (by norm_num)).ae_hasDerivAt_integral, ae_restrict_mem measurableSet_uIoc,
              ae_restrict_of_ae (ae_ne_zero_one)] with t hdt ht hne
            rw [Set.uIoc_of_le (by norm_num)] at ht
            have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 hne.2⟩
            have hdu := (hdt (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩) 0 Set.left_mem_uIcc).congr_of_eventuallyEq (by
              filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; exact (hu_ODE s ⟨hs.1.le, hs.2.le⟩).1)
            change v t * v t = v t * deriv u t
            rw [hdu.deriv])
        rw [intervalIntegral.integral_add hi_dvu hi_vdu, h1, h2, hu0, hu1, mul_zero, mul_zero, sub_self] at hIBP
        have hfn : (fun t => (r t - eigenvalue) * u t ^ 2) = fun t => -(x * u t ^ 2) - (q₀ - r t) * u t ^ 2 := by ext t; dsimp [x]; ring
        rw [intervalIntegral.integral_sub (f := fun t => v t ^ 2) (g := fun t => x * u t ^ 2) ((hv_c.pow 2).intervalIntegrable_of_Icc (by norm_num))
              (((hu_c.pow 2).const_mul x).intervalIntegrable_of_Icc (by norm_num))]
        rw [hfn, intervalIntegral.integral_sub (f := fun t => -(x * u t ^ 2)) (g := fun t => (q₀ - r t) * u t ^ 2) (((hu_c.pow 2).const_mul x).intervalIntegrable_of_Icc (by norm_num) |>.neg)
              (((memLp_one_intervalIntegrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le) ((memLp_const q₀).sub hr)).mul_continuousOn
                (by rw [Set.uIcc_of_le (by norm_num)]; exact hu_c.pow 2))),
            intervalIntegral.integral_neg] at hIBP
        linarith
      have hhol := hholder_pair ((fun _ => q₀) - r) u ((memLp_const q₀).sub hr) hu_c hu_nn
      have hnorm_sym : (eLpNorm ((fun _ => q₀) - r) (ENNReal.ofReal p) unitMeasure).toReal =
          (eLpNorm (r - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal := by
        rw [show (fun _ => q₀) - r = -(r - fun _ => q₀) by ext t; simp, eLpNorm_neg]
      rw [hnorm_sym] at hhol
      have hJ_u_le : (∫ t in (0 : ℝ)..1, (v t ^ 2 - x * u t ^ 2)) / (∫ t in (0 : ℝ)..1, u t ^ (2 * q)) ^ (1 / q) ≤
          (eLpNorm (r - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hIu_pos _), hIBP_u]; exact hhol
      have hμ_le_J : (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) ≤
          (∫ t in (0 : ℝ)..1, (v t ^ 2 - x * u t ^ 2)) / (∫ t in (0 : ℝ)..1, u t ^ (2 * q)) ^ (1 / q) := by
        have h := hvar.2.1 v hv_lp hv0_int (by
          calc 0 < ∫ t in (0 : ℝ)..1, u t ^ (2 * q) := hIu_pos
            _ = ∫ t in (0 : ℝ)..1, |∫ s in (0 : ℝ)..t, v s| ^ (2 * q) :=
                intervalIntegral.integral_congr fun t ht => by
                  rw [Set.uIcc_of_le (by norm_num)] at ht; rw [← (hu_ODE t ht).1, abs_of_nonneg (hu_nn t ht)])
        exact h.trans_eq (by
          congr 1
          · exact intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; rw [← (hu_ODE t ht).1]
          · congr 1; exact intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le (by norm_num)] at ht; rw [← (hu_ODE t ht).1, abs_of_nonneg (hu_nn t ht)])
      have hle_R : (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal ≤
          (eLpNorm (r - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal := by
        rw [hnorm_val]; exact hμ_le_J.trans hJ_u_le
      refine ⟨(hle_iff_toReal hqhat_ne_top hr_ne_top).mpr hle_R, fun heq_norm => ?_⟩
      have hto_eq := congrArg ENNReal.toReal heq_norm
      have hJeq : (∫ t in (0 : ℝ)..1, (v t ^ 2 - x * (∫ s in (0 : ℝ)..t, v s) ^ 2)) /
          (∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, v s) ^ (2 * q)) ^ (1 / q) =
          (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) := by
        have hcongr1 : ∫ t in (0 : ℝ)..1, (v t ^ 2 - x * (∫ s in (0 : ℝ)..t, v s) ^ 2) = ∫ t in (0 : ℝ)..1, (v t ^ 2 - x * u t ^ 2) :=
          intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; rw [← (hu_ODE t ht).1]
        have hcongr2 : ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, v s) ^ (2 * q) = ∫ t in (0 : ℝ)..1, u t ^ (2 * q) :=
          intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; rw [← (hu_ODE t ht).1]
        rw [hcongr1, hcongr2]
        exact le_antisymm (hJ_u_le.trans_eq (by rw [← hto_eq, hnorm_val])) hμ_le_J
      obtain ⟨c, hc_pos, hcu⟩ := hvar.2.2 v hv_lp hv0_int
        (fun t ht => by rw [← (hu_ODE t ht).1]; exact hu_nn t ht)
        (by
          have hc : ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, v s) ^ (2 * q) = ∫ t in (0 : ℝ)..1, u t ^ (2 * q) :=
            intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; rw [← (hu_ODE t ht).1]
          rwa [hc])
        hJeq
      have hu_cy : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = c * y t := fun t ht => by rw [(hu_ODE t ht).1, hcu t ht]
      have hpair_eq : ∫ t in (0 : ℝ)..1, (q₀ - r t) * y t ^ 2 = ∫ t in (0 : ℝ)..1, y t ^ (2 * q) := by
        have h1 : ∫ t in (0 : ℝ)..1, (q₀ - r t) * u t ^ 2 =
            (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) * (∫ t in (0 : ℝ)..1, u t ^ (2 * q)) ^ (1 / q) := by
          have hcongr1 : ∫ t in (0 : ℝ)..1, (v t ^ 2 - x * (∫ s in (0 : ℝ)..t, v s) ^ 2) = ∫ t in (0 : ℝ)..1, (v t ^ 2 - x * u t ^ 2) :=
            intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; rw [← (hu_ODE t ht).1]
          have hcongr2 : ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, v s) ^ (2 * q) = ∫ t in (0 : ℝ)..1, u t ^ (2 * q) :=
            intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le (by norm_num)] at ht; rw [← (hu_ODE t ht).1]
          have hJeq' : (∫ t in (0 : ℝ)..1, (q₀ - r t) * u t ^ 2) / (∫ t in (0 : ℝ)..1, u t ^ (2 * q)) ^ (1 / q) = (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) := by
            rw [hcongr1, hcongr2, hIBP_u] at hJeq; exact hJeq
          have := (div_eq_iff (Real.rpow_pos_of_pos hIu_pos _).ne').mp hJeq'
          exact this
        have hl : ∫ t in (0 : ℝ)..1, (q₀ - r t) * u t ^ 2 = c ^ 2 * ∫ t in (0 : ℝ)..1, (q₀ - r t) * y t ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hu_cy t ht]; ring
        have hr_pow : (∫ t in (0 : ℝ)..1, u t ^ (2 * q)) ^ (1 / q) = c ^ 2 * (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / q) := by
          have hfn : ∫ t in (0 : ℝ)..1, u t ^ (2 * q) = c ^ (2 * q) * ∫ t in (0 : ℝ)..1, y t ^ (2 * q) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hu_cy t ht, Real.mul_rpow hc_pos.le (hy_nn t ht)]
          rw [hfn, Real.mul_rpow (by positivity) hI_pos.le, ← Real.rpow_mul hc_pos.le,
              show 2 * q * (1 / q) = ((2 : ℕ) : ℝ) by field_simp [hq_pos.ne']; rw [mul_div_cancel_right₀ _ hq_pos.ne']; norm_num, Real.rpow_natCast]
        have hprod_I : (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) * (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / q) =
            ∫ t in (0 : ℝ)..1, y t ^ (2 * q) := by
          rw [← Real.rpow_add hI_pos, show 1 / p + 1 / q = 1 by dsimp [q]; unfold conjExp; field_simp [hp_pos.ne', show p - 1 ≠ 0 by linarith]; ring, Real.rpow_one]
        rw [hl, hr_pow, show (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) * (c ^ 2 * (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / q)) =
            c ^ 2 * ((∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / p) * (∫ t in (0 : ℝ)..1, y t ^ (2 * q)) ^ (1 / q)) by ring, hprod_I] at h1
        exact mul_left_cancel₀ (sq_pos_of_pos hc_pos).ne' h1
      have hδ_ae := holder_eq_ae_of_pos hp ((memLp_const q₀).sub hr) hy_c.continuousOn hy_pos
        (by rw [hnorm_sym, ← hto_eq, hnorm_val]) hpair_eq
      filter_upwards [hδ_ae, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (ae_ne_zero_one)]
        with t hδt ht hne
      have hpos_t : 0 < y t := hy_pos t ⟨lt_of_le_of_ne ht.1 hne.1.symm, lt_of_le_of_ne ht.2 hne.2⟩
      change r t = q₀ + epsSign 1 x * |y t| ^ (2 * q - 2)
      rw [heps, neg_one_mul, abs_of_pos hpos_t]
      have : q₀ - r t = y t ^ (2 * q - 2) := hδt
      linarith

end LP5_2603

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_19824_c2.main :=
  ⟨LP5_2603.part1_parent_thm21,
   fun p m x hp hm =>
     ⟨fun hgt => LP5_2603.V2_existsUnique hp (Nat.cast_pos.mpr hm) hgt,
      fun hpos hlt => LP5_2603.V1_existsUnique hp (Nat.cast_pos.mpr hm) hpos hlt,
      fun hneg => LP5_2603.V3_existsUnique hp (Nat.cast_pos.mpr hm) (by linarith)⟩,
   LP5_2603.part3_m1_optimal,
   LP5_2603.part4_antiperiodic,
   LP5_2603.part5_dilation⟩
