import OMAStatements.S_mo_474411_c2

open MeasureTheory Set Filter Topology OMA.S_mo_474411_c2

private lemma inside {t s : ℝ} (ht : t ∈ D) (hs : s ∈ Ioc 0 t) : s ∈ D :=
  ⟨hs.1, hs.2.trans ht.2⟩

private lemma rowInt {g : ℝ → ℝ} {t C : ℝ} (hc : ContinuousOn g (Ioc 0 t))
    (hb : ∀ s ∈ Ioc 0 t, |g s| ≤ C) : IntegrableOn g (Ioc 0 t) := by
  have h : IntegrableOn (fun _ : ℝ => C) (Ioc 0 t) := integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply Integrable.mono' h (hc.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (Real.norm_eq_abs _).le.trans (hb s hs)

private lemma flat {k : ℝ → ℝ → ℝ} (hm : Overlap k) {z : ℝ → ℝ} (hz : BC z)
    (hi : ∀ n : ℕ, ∀ t ∈ D, (P k)^[n] z t = z t) :
    ∀ t ∈ D, z t = z 1 := by
  obtain ⟨r, hr, hr1, hov⟩ := hm
  obtain ⟨M, hM⟩ := hz.2
  have bound (i : ℕ) : ∀ t ∈ D, ∀ u ∈ D, |z t - z u| ≤ r ^ i * (M + M) := by
    induction i with
    | zero =>
      intro t ht u hu
      rw [pow_zero, one_mul]
      exact (abs_sub _ _).trans (add_le_add (hM t ht) (hM u hu))
    | succ i ih =>
      intro t ht u hu
      obtain ⟨n, m, h⟩ := hov t ht u hu
      specialize h z hz _ ih
      rwa [hi n t ht, hi m u hu, ← mul_assoc, ← pow_succ'] at h
  intro t ht
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const (M + M)
  rw [zero_mul] at hlim
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hlim
    (Eventually.of_forall fun i => bound i t ht 1 ⟨zero_lt_one, le_rfl⟩)))

theorem OMA.solution : type_of% @OMA.S_mo_474411_c2.main := by
  intro k f hk hf hb hn hs hreg hw hm
  obtain ⟨w, bw, q, hq, hq1, hw⟩ := hw
  obtain ⟨M, hM⟩ := bw.2
  have kc (t : ℝ) (ht : t ∈ D) : ContinuousOn (k t) (Ioc 0 t) := by
    exact hk.comp (f := fun s => (t, s)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ h => ⟨h.1, h.2, ht.2⟩)
  have ki (t : ℝ) (ht : t ∈ D) : IntegrableOn (k t) (Ioc 0 t) := by
    obtain ⟨C, hC⟩ := hb t ht
    exact rowInt (kc t ht) hC
  have prod (t : ℝ) (ht : t ∈ D) (g : ℝ → ℝ) (hg : BC g) :
      IntegrableOn (fun s => -k t s * g s) (Ioc 0 t) := by
    obtain ⟨C, hC⟩ := hb t ht
    obtain ⟨B, hB⟩ := hg.2
    apply rowInt (C := C * B) ((kc t ht).neg.mul (hg.1.mono (fun _ h => inside ht h)))
    intro s h
    change |-k t s * g s| ≤ C * B
    rw [abs_mul, abs_neg]
    exact mul_le_mul (hC s h) (hB s (inside ht h)) (abs_nonneg _) ((abs_nonneg _).trans (hC s h))
  let a : ℕ → ℝ → ℝ := fun n => (P k)^[n] f
  have step (n : ℕ) : a (n+1) = P k (a n) := Function.iterate_succ_apply' _ _ _
  have major (n : ℕ) (ha : BC (a n)) (he : ∀ s ∈ D, |a n s| ≤ q^n * w s)
      (t : ℝ) (ht : t ∈ D) :
      (∫ s in Ioc 0 t, ‖-k t s * a n s‖) ≤ q^(n+1) * w t := by
    calc
      _ ≤ ∫ s in Ioc 0 t, q^n * (-k t s * w s) := by
        apply integral_mono_ae (prod t ht _ ha).norm ((prod t ht _ bw).const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
        have hpos := neg_nonneg.mpr (hs t ht s h)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, mul_left_comm (q^n)]
        exact mul_le_mul_of_nonneg_left (he s (inside ht h)) hpos
      _ = q^n * P k w t := integral_const_mul _ _
      _ ≤ _ := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hw t ht).2 (pow_nonneg hq _)
  have small (n : ℕ) (t : ℝ) (ht : t ∈ D) : q^n * w t ≤ q^n * M :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM t ht)) (pow_nonneg hq _)
  have est (n : ℕ) : BC (a n) ∧ ∀ t ∈ D, |a n t| ≤ q^n * w t := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      exact ⟨⟨hf, M, fun t ht => (hw t ht).1.trans ((le_abs_self _).trans (hM t ht))⟩,
        fun t ht => (hw t ht).1⟩
    | succ n ih =>
      have e : ∀ t ∈ D, |a (n+1) t| ≤ q^(n+1) * w t := by
        intro t ht
        rw [step, ← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans (major n ih.1 ih.2 t ht)
      exact ⟨⟨by rw [step]; exact hreg _ ih.1, q^(n+1) * M,
        fun t ht => (e t ht).trans (small _ t ht)⟩, e⟩
  have ub (n : ℕ) (t : ℝ) (ht : t ∈ D) : ‖a n t‖ ≤ q^n * M :=
    (Real.norm_eq_abs _).le.trans (((est n).2 t ht).trans (small n t ht))
  have geom := (summable_geometric_of_lt_one hq hq1).mul_right M
  have sn (t : ℝ) (ht : t ∈ D) : Summable (fun n => ‖a n t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ub n t ht) geom
  let x := fun t => ∑' n, a n t
  have bx : BC x := by
    refine ⟨continuousOn_tsum (fun n => (est n).1.1) geom ub, ∑' n : ℕ, q^n * M, ?_⟩
    intro t ht
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (sn t ht)).trans ((sn t ht).tsum_le_tsum (fun n => ub n t ht) geom)
  have eqx (t : ℝ) (ht : t ∈ D) : x t - P k x t = f t := by
    have hsum : Summable (fun n => ∫ s in Ioc 0 t, ‖-k t s * a n s‖) := by
      apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
        _ (geom.mul_left q)
      intro n
      simp only [← mul_assoc, ← pow_succ']
      exact (major n (est n).1 (est n).2 t ht).trans (small _ t ht)
    have he := (hasSum_integral_of_summable_integral_norm
      (F := fun n s => -k t s * a n s) (fun n => prod t ht _ (est n).1) hsum).tsum_eq
    have ex : P k x t = ∑' n, a (n+1) t := by
      simp only [step, P, x, ← tsum_mul_left] at he ⊢
      exact he.symm
    rw [ex, sub_eq_iff_eq_add', add_comm]
    exact (sn t ht).of_norm.tsum_eq_zero_add
  have reform (g : ℝ → ℝ) : Solves k f g ↔ BC g ∧ ∀ t ∈ D, g t - P k g t = f t := by
    simp only [Solves, P, neg_mul, integral_neg, sub_neg_eq_add]
  refine ⟨x, (reform x).mpr ⟨bx, eqx⟩, ?_⟩
  intro y
  rw [reform]
  constructor
  · rintro ⟨byc, eqy⟩
    let z := fun t => y t - x t
    have bz : BC z := by
      obtain ⟨A, hA⟩ := byc.2
      obtain ⟨B, hB⟩ := bx.2
      exact ⟨byc.1.sub bx.1, A+B, fun t ht =>
        (abs_sub _ _).trans (add_le_add (hA t ht) (hB t ht))⟩
    have fix (t : ℝ) (ht : t ∈ D) : P k z t = z t := by
      have sub : P k z t = P k y t - P k x t := by
        simp only [P, z, mul_sub]
        exact integral_sub (prod t ht y byc) (prod t ht x bx)
      rw [sub]
      unfold z
      linarith only [eqy t ht, eqx t ht]
    have hi (n : ℕ) : ∀ t ∈ D, (P k)^[n] z t = z t := by
      induction n with
      | zero => exact fun _ _ => rfl
      | succ n ih =>
        intro t ht
        rw [Function.iterate_succ_apply']
        apply Eq.trans _ (fix t ht)
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s h
        simp only [ih s (inside ht h)]
    refine ⟨z 1, fun t ht => ?_⟩
    have ez := flat hm bz hi t ht
    change y t - x t = z 1 at ez
    linarith only [ez]
  · rintro ⟨c, hc⟩
    constructor
    · obtain ⟨B, hB⟩ := bx.2
      refine ⟨(bx.1.add continuousOn_const).congr hc, B + |c|, ?_⟩
      intro t ht
      rw [hc t ht]
      exact (abs_add_le _ _).trans (add_le_add_left (hB t ht) _)
    · intro t ht
      have shift : P k y t = P k x t + c := by
        calc
          _ = ∫ s in Ioc 0 t, (-k t s * x s + -k t s * c) := by
            apply setIntegral_congr_fun measurableSet_Ioc
            intro s h
            simp only [hc s (inside ht h), mul_add]
          _ = _ := by
            have hcint : IntegrableOn (fun s => -k t s * c) (Ioc 0 t) :=
              (ki t ht).neg.mul_const c
            rw [integral_add (prod t ht x bx) hcint,
              integral_mul_const, integral_neg, hn t ht, neg_neg, one_mul]
            rfl
      rw [shift, hc t ht, add_sub_add_right_eq_sub]
      exact eqx t ht
