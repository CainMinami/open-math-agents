import OMAStatements.S_mo_407674_c2

open MeasureTheory Metric Set Filter OMA.S_mo_407674_c2
open scoped ENNReal Topology ContDiff

variable {d : ℕ}

private def Growth (s : Set (Space d)) : Prop :=
  ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ x : Space d, ∀ r : ℝ, 0 < r →
    μH[(d : ℝ)] (ball x r ∩ s) ≤ A * ENNReal.ofReal (r ^ d)

private theorem surfaceGrowth {Ω : Set (Space d)} (hc : IsCompact (frontier Ω))
    (hs : SmoothBoundary Ω) : Growth (frontier Ω) := by
  apply hc.induction_on (p := Growth)
  · exact ⟨0, by simp, by simp⟩
  · rintro s t hst ⟨A, ha, h⟩
    exact ⟨A, ha, fun x r hr => (measure_mono (inter_subset_inter_right _ hst)).trans
      (h x r hr)⟩
  · rintro s t ⟨A, ha, h⟩ ⟨B, hb, g⟩
    refine ⟨A + B, ENNReal.add_ne_top.mpr ⟨ha, hb⟩, fun x r hr => ?_⟩
    rw [inter_union_distrib_left, add_mul]
    exact (measure_union_le _ _).trans (add_le_add (h x r hr) (g x r hr))
  · intro z hz
    obtain ⟨p, f, U, V, hu, hzu, hv, hf, hp, he⟩ := hs z hz
    have hinv : ∀ y ∈ frontier Ω ∩ U, p y ∈ V ∧ f (p y) = y := by
      rw [he]
      rintro _ ⟨u, h, rfl⟩
      rw [hp u h]
      exact ⟨h, rfl⟩
    have hd := hv.contDiffOn_iff.mp hf (hinv z ⟨hz, hzu⟩).1
    obtain ⟨K, T, ht, hk⟩ := (show ContDiffAt ℝ 1 f (p z) from hd.of_le (by simp)).exists_lipschitzOnWith
    refine ⟨(frontier Ω ∩ U) ∩ p ⁻¹' T, inter_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hzu)))
      (mem_nhdsWithin_of_mem_nhds (p.continuous.continuousAt ht)), ?_⟩
    let L : ℝ := ‖p‖ + 1
    have hl : 0 < L := by unfold L; positivity
    let B := volume (ball (0 : Fin d → ℝ) 1)
    have hb : B ≠ ⊤ := measure_ball_lt_top.ne
    refine ⟨(K : ℝ≥0∞) ^ d * ENNReal.ofReal (L ^ d) * B, by finiteness, ?_⟩
    intro x r hr
    have hsub : ball x r ∩ ((frontier Ω ∩ U) ∩ p ⁻¹' T) ⊆
        f '' (T ∩ ball (p x) (L * r)) := by
      rintro y ⟨hy, hyu, hyt⟩
      refine ⟨p y, ⟨hyt, mem_ball.mpr ?_⟩, (hinv y hyu).2⟩
      apply (p.lipschitz.dist_le_mul y x).trans_lt
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (show ‖p‖ ≤ L by unfold L; linarith) dist_nonneg)
        (mul_lt_mul_of_pos_left (mem_ball.mp hy) hl)
    refine (measure_mono hsub).trans (((hk.mono inter_subset_left).hausdorffMeasure_image_le
      (show 0 ≤ (d : ℝ) by positivity)).trans ?_)
    have hm : (μH[(d : ℝ)] : Measure (Fin d → ℝ)) = volume := by
      simpa using (hausdorffMeasure_pi_real (ι := Fin d))
    rw [hm, ENNReal.rpow_natCast]
    apply le_trans (mul_le_mul_right (measure_mono inter_subset_right) _)
    rw [Measure.addHaar_ball_of_pos volume (p x) (mul_pos hl hr),
      Module.finrank_pi, Fintype.card_fin, mul_pow, ENNReal.ofReal_mul (by positivity)]
    unfold B
    exact le_of_eq (by ac_rfl)

private theorem dyadic {s : Set (Space d)} (hs : MeasurableSet s)
    {A : ℝ≥0∞} (ha : A ≠ ⊤) (x : Space d)
    (hg : ∀ r : ℝ, 0 < r → μH[(d : ℝ)] (ball x r ∩ s) ≤ A * ENNReal.ofReal (r ^ d))
    {t : ℝ} (ht : 0 < t) (hmin : ∀ z ∈ s, t ≤ dist x z)
    (hi : IntegrableOn (fun z => (1 : ℝ) / dist x z ^ d) s μH[(d : ℝ)]) (n : ℕ) :
    (∫ z in ball x (2 ^ n * t) ∩ s, (1 : ℝ) / dist x z ^ d ∂μH[(d : ℝ)]) ≤
      n * (A.toReal * 2 ^ d) := by
  induction n with
  | zero =>
    have he : ball x t ∩ s = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro z ⟨hz, hzs⟩
      exact (hmin z hzs).not_gt (mem_ball'.mp hz)
    simp [he]
  | succ n ih =>
    let r := 2 ^ n * t
    have hr : 0 < r := by unfold r; positivity
    let u := ball x r ∩ s
    let v := ball x (2 * r) ∩ s
    have huv : u ⊆ v := inter_subset_inter_left s (ball_subset_ball (by linarith))
    have hm : MeasurableSet (v \ u) :=
      (measurableSet_ball.inter hs).diff (measurableSet_ball.inter hs)
    have hsub : v \ u ⊆ s := fun _ h => h.1.2
    have hvol : μH[(d : ℝ)] (v \ u) ≤ A * ENNReal.ofReal ((2 * r) ^ d) :=
      (measure_mono sdiff_subset).trans (hg _ (by positivity))
    have hfin : A * ENNReal.ofReal ((2 * r) ^ d) ≠ ⊤ := by finiteness
    have hb : (∫ z in v \ u, (1 : ℝ) / dist x z ^ d ∂μH[(d : ℝ)]) ≤
        A.toReal * 2 ^ d := by
      refine (setIntegral_mono_on (hi.mono_set hsub)
        (integrableOn_const (C := 1 / r ^ d) (ne_top_of_le_ne_top hfin hvol)) hm ?_).trans ?_
      · intro z hz
        have hl : r ≤ dist x z := le_of_not_gt fun h =>
          hz.2 ⟨mem_ball'.mpr h, hz.1.2⟩
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le hl d)
      · have hreal := ENNReal.toReal_mono hfin hvol
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
        rw [setIntegral_const, smul_eq_mul, Measure.real]
        refine (mul_le_mul_of_nonneg_right hreal (by positivity : 0 ≤ 1 / r ^ d)).trans ?_
        rw [mul_pow]
        exact le_of_eq (by field_simp)
    rw [show (2 : ℝ) ^ (n + 1) * t = 2 * r by unfold r; ring,
      ← (show u ∪ (v \ u) = ball x (2 * r) ∩ s from union_sdiff_cancel huv), setIntegral_union disjoint_sdiff_right hm
        (hi.mono_set inter_subset_right) (hi.mono_set hsub), Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih hb

private theorem countScales {t R : ℝ} (ht : 0 < t) (h : t ≤ R) :
    ∃ n : ℕ, R < 2 ^ n * t ∧
      (n : ℝ) ≤ (1 + 1 / Real.log 2) * (1 + Real.log (R / t)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx := Real.log_nonneg ((one_le_div ht).mpr h)
  let a := Real.log (R / t) / Real.log 2
  refine ⟨⌊a⌋₊ + 1, ?_, ?_⟩
  · apply (div_lt_iff₀ ht).mp
    apply (Real.log_lt_log_iff (div_pos (ht.trans_le h) ht) (by positivity)).mp
    rw [Real.log_pow, Nat.cast_succ]
    exact (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one a)
  · rw [Nat.cast_succ]
    have hf := Nat.floor_le (show 0 ≤ a by unfold a; positivity)
    refine (add_le_add hf (le_refl (1 : ℝ))).trans ?_
    unfold a
    field_simp
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_407674_c2.main := by
  intro d Ω ho hconn hbd hs
  have hc : IsCompact (frontier Ω) :=
    hbd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hn : (frontier Ω).Nonempty := by
    refine nonempty_frontier_iff.mpr ⟨hconn.nonempty, fun he => ?_⟩
    exact NormedSpace.unbounded_univ ℝ (Space d) (he ▸ hbd)
  obtain ⟨A, ha, hg⟩ := surfaceGrowth hc hs
  let R := diam (closure Ω) + 1
  have hr : 0 < R := by unfold R; exact add_pos_of_nonneg_of_pos diam_nonneg one_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := A.toReal * 2 ^ d
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨(B + 1) * (1 + 1 / Real.log 2), R, by positivity, hr, ?_⟩
  intro x hx
  let t := infDist x (frontier Ω)
  have ht : 0 < t := (isClosed_frontier.notMem_iff_infDist_pos hn).mp (by
    rw [ho.frontier_eq]
    exact fun h => h.2 hx)
  have hmin : ∀ z ∈ frontier Ω, t ≤ dist x z := fun _ hz => infDist_le_dist_of_mem hz
  have hmax : ∀ z ∈ frontier Ω, dist x z < R := by
    intro z hz
    exact (dist_le_diam_of_mem hbd.closure (subset_closure hx)
      (frontier_subset_closure hz)).trans_lt (lt_add_one _)
  obtain ⟨y, hy⟩ := hn
  have htr := (hmin y hy).trans (hmax y hy).le
  have hfin : μH[(d : ℝ)] (frontier Ω) ≠ ⊤ := by
    have he : ball x R ∩ frontier Ω = frontier Ω :=
      inter_eq_self_of_subset_right fun z hz => mem_ball'.mpr (hmax z hz)
    have h := hg x R hr
    rw [he] at h
    exact ne_top_of_le_ne_top (by finiteness) h
  have hi : IntegrableOn (fun z => (1 : ℝ) / dist x z ^ d) (frontier Ω) μH[(d : ℝ)] := by
    apply Integrable.mono' (integrableOn_const (C := (1 : ℝ) / t ^ d) hfin)
    · exact (by fun_prop : Measurable (fun z => (1 : ℝ) / dist x z ^ d)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ht.le (hmin z hz) d)
  refine ⟨ht, htr, hi, ?_⟩
  obtain ⟨n, hnR, hnlog⟩ := countScales ht htr
  have he : ball x (2 ^ n * t) ∩ frontier Ω = frontier Ω :=
    inter_eq_self_of_subset_right fun z hz => mem_ball'.mpr ((hmax z hz).trans hnR)
  have h := dyadic isClosed_frontier.measurableSet ha x (hg x) ht hmin hi n
  rw [he] at h
  refine h.trans ?_
  change (n : ℝ) * B ≤ (B + 1) * (1 + 1 / Real.log 2) * (1 + Real.log (R / t))
  rw [mul_assoc, mul_comm (B + 1)]
  exact mul_le_mul hnlog (le_add_of_nonneg_right zero_le_one) hb
    ((Nat.cast_nonneg n).trans hnlog)
