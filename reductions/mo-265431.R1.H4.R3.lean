import OMAReductions.R_mo_265431_R1
import Mathlib

-- Reduction mo-265431.R1.H4.R3
-- Credit: @kumagi
-- The two-step test is motivated by @brownjasonlee's note 3138159.
-- Stream and convexity lemmas below from @qtyan0721.

namespace OMA.R_mo_265431_R1_H4_R3

open OMA.S_mo_265431 MeasureTheory Filter Topology
open scoped ENNReal

/-- Split off a fresh angle for finite-volume events. -/
def H1 : Prop :=
  ∀ S : Set ℂ, MeasurableSet S → 0 < volume S → volume S < ∞ →
    ∀ (n : ℕ) (b : ℝ≥0∞), angleStream {ω | volume (region S ω (n+1)) < b} =
      ∫⁻ t, angleStream {ω | volume (region
        (S ∩ rotateAbout (centroid S) t '' S) ω n) < b} ∂angleLaw

/-- A local inequality in at most two angles. After seeing the first angle,
we may use the immediate cost or the mean cost after one further cut.
The latter uses distances to both transported centers, retaining cancellation. -/
def H2 : Prop :=
  ∃ c η : ℝ, 0 < c ∧ 2 * (c * Real.pi) < 1 ∧ 0 < η ∧ η ≤ 1 / 2 ∧
    ∀ S : Set ℂ, IsCompact S → Convex ℝ S →
      Metric.closedBall (centroid S) (1 - η) ⊆ S →
      S ⊆ Metric.closedBall (centroid S) (1 + η) →
      (∫⁻ t,
        let x := centroid S
        let J := S ∩ rotateAbout x t '' S
        let y := centroid J
        min (ENNReal.ofReal (dist y x + c * (volume J).toReal))
          (∫⁻ u,
            let K := J ∩ rotateAbout y u '' J
            let z := centroid K
            ENNReal.ofReal (max (dist z x) (dist z (rotateAbout y u x)) +
              c * (volume K).toReal) ∂angleLaw) ∂angleLaw) ≤
        ENNReal.ofReal (c * (volume S).toReal)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/reductions/mo-265431.R1.H4.R2.lean#L61 (via LTS Wiki)
lemma inv_rot (c : ℂ) (t : ℝ) (z : ℂ) :
    rotateAbout c (-t) (rotateAbout c t z) = z := by
  simp [rotateAbout, Complex.exp_neg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/reductions/mo-265431.R1.H4.R2.lean#L65 (via LTS Wiki)
private lemma rot_inv (c : ℂ) (t : ℝ) (z : ℂ) :
    rotateAbout c t (rotateAbout c (-t) z) = z := by
  simpa using inv_rot c (-t) z

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/reductions/mo-265431.R1.H4.R2.lean#L69 (via LTS Wiki)
private lemma graph_meas {S : Set ℂ} (hS : MeasurableSet S) (n : ℕ) :
    MeasurableSet {p : (ℕ → ℝ) × ℂ | p.2 ∈ region S p.1 n} := by
  induction n with
  | zero => exact measurable_snd hS
  | succ n ih =>
    let B := {p : (ℕ → ℝ) × ℂ | p.2 ∈ region S p.1 n}
    have hv : Measurable (fun ω => volume (region S ω n)) :=
      measurable_measure_prodMk_left ih
    have hi : Measurable (fun ω => ∫ z in region S ω n, z ∂volume) := by
      have hm : Measurable (B.indicator (fun p => p.2)) := measurable_snd.indicator ih
      have hh := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      have heq : (fun ω => ∫ z, B.indicator (fun p => p.2) (ω,z) ∂volume) =
          (fun ω => ∫ z in region S ω n, z ∂volume) := by
        funext ω
        have hsec : MeasurableSet (region S ω n) :=
          ih.preimage (measurable_const.prodMk measurable_id)
        exact integral_indicator (f := fun z : ℂ => z) hsec
      rwa [heq] at hh
    have hc : Measurable (fun ω => centroid (region S ω n)) :=
      hv.ennreal_toReal.inv.smul hi
    let b := fun p : (ℕ → ℝ) × ℂ =>
      (p.1, rotateAbout (centroid (region S p.1 n)) (-(p.1 n)) p.2)
    have hb : Measurable b := by
      have hm : Measurable (Prod.fst : (ℕ → ℝ) × ℂ → (ℕ → ℝ)) := measurable_fst
      have hc' := hc.comp hm
      have ha := ((measurable_pi_apply n (X := fun _ : ℕ => ℝ)).comp
        hm).neg
      exact measurable_fst.prodMk (hc'.add ((Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp ha).mul_const Complex.I)).mul
          (measurable_snd.sub hc')))
    let G := {ω | 0 < volume (region S ω n) ∧ volume (region S ω n) < ∞}
    have hG : MeasurableSet G :=
      (measurableSet_lt measurable_const hv).inter (measurableSet_lt hv measurable_const)
    have hid : {p : (ℕ → ℝ) × ℂ | p.2 ∈ region S p.1 (n+1)} =
        Prod.fst ⁻¹' G ∩ (B ∩ b ⁻¹' B) := by
      ext ⟨ω,z⟩
      simp only [Set.mem_ofPred_eq, region, Set.mem_inter_iff, Set.mem_preimage, G, B, b]
      split_ifs with h
      · rw [Set.mem_inter_iff, Set.image_eq_preimage_of_inverse
          (inv_rot _ _) (rot_inv _ _), Set.mem_preimage, and_iff_right h]
      · simp [h]
    rw [hid]
    exact (measurable_fst hG).inter (ih.inter (hb ih))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/reductions/mo-265431.R1.H4.R2.lean#L113 (via LTS Wiki)
private lemma stream_split
    (c : ℝ × (ℕ → ℝ) → (ℕ → ℝ))
    (hc : Measurable c) (hz : ∀ p, c p 0 = p.1) (hs : ∀ p n, c p (n+1) = p.2 n) :
    (angleLaw.prod angleStream).map c = angleStream := by
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => angleLaw) ?_
  intro s t ht
  let v := (s.erase 0).image Nat.pred
  let X := if 0 ∈ s then t 0 else Set.univ
  let Y := (v : Set ℕ).pi (fun n => t (n+1))
  have hv (n : ℕ) : n ∈ v ↔ n+1 ∈ s := by
    simp only [v, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨k, ⟨hk, hk'⟩, rfl⟩
      rwa [show k.pred+1 = k from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk)]
    · exact fun h => ⟨n+1, ⟨by omega, h⟩, rfl⟩
  have he : c ⁻¹' (s : Set ℕ).pi t = X ×ˢ Y := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Y, hv]
    constructor
    · intro h
      constructor
      · by_cases h0 : 0 ∈ s
        · simpa [X, h0, hz] using h 0 h0
        · simp [X, h0]
      · intro n hn
        simpa only [hs] using h (n+1) hn
    · rintro ⟨hx, hy⟩ (_ | n) hn
      · simpa [X, hn, hz] using hx
      · rw [hs]; exact hy n hn
  have : IsProbabilityMeasure angleStream := by unfold angleStream; infer_instance
  rw [Measure.map_apply hc (MeasurableSet.pi s.countable_toSet fun i _ => ht i), he,
    Measure.prod_prod]
  have hY : angleStream Y = ∏ j ∈ s.erase 0, angleLaw (t j) := by
    have e : angleStream Y = ∏ j ∈ v, angleLaw (t (j+1)) :=
      Measure.infinitePi_pi _ (fun n _ => ht (n+1))
    rw [e]
    refine Finset.prod_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr ⟨by omega, (hv j).mp hj⟩
    · intro i _ j _ h; omega
    · intro j hj
      obtain ⟨hn, hj'⟩ := Finset.mem_erase.mp hj
      exact ⟨j.pred, (hv _).mpr (by rwa [show j.pred+1 = j from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)]),
        Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)⟩
    · intro _ _; rfl
  rw [hY]
  by_cases h0 : 0 ∈ s
  · rw [show X = t 0 from if_pos h0, Finset.mul_prod_erase s (fun j => angleLaw (t j)) h0]
  · simp [X, h0]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/reductions/mo-265431.R1.H4.R2.lean#L163 (via LTS Wiki)
private lemma risk_step {S : Set ℂ} (hS : MeasurableSet S)
    (hpos : 0 < volume S) (hfin : volume S < ∞) (n : ℕ) (b : ℝ≥0∞) :
    angleStream {ω | volume (region S ω (n+1)) < b} =
      ∫⁻ t, angleStream {ω | volume (region
        (S ∩ rotateAbout (centroid S) t '' S) ω n) < b} ∂angleLaw := by
  let c : ℝ × (ℕ → ℝ) → (ℕ → ℝ) := fun p i => Nat.casesOn i p.1 p.2
  have hc : Measurable c := by
    refine measurable_pi_lambda _ ?_
    rintro (_ | i)
    · exact measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
  have hvol : Measurable (fun ω => volume (region S ω (n+1))) :=
    measurable_measure_prodMk_left (ν := volume) (graph_meas hS (n+1))
  have he : MeasurableSet {ω | volume (region S ω (n+1)) < b} :=
    measurableSet_lt hvol measurable_const
  have : IsProbabilityMeasure angleStream := by unfold angleStream; infer_instance
  conv_lhs => rw [← stream_split c hc (fun _ => rfl) (fun _ _ => rfl),
    Measure.map_apply hc he, Measure.prod_apply (he.preimage hc)]
  refine lintegral_congr fun t => congrArg angleStream ?_
  ext ω
  have heq : region S (c (t,ω)) (n+1) =
      region (S ∩ rotateAbout (centroid S) t '' S) ω n := by
    clear hvol he
    induction n with
    | zero => simp [region, c, hpos, hfin]
    | succ n ih =>
      rw [region, ih]
      rfl
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, heq]

theorem split_holds : H1 := fun _ h p q => risk_step h p q

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/reductions/mo-265431.R1.H4.R2.lean#L218 (via LTS Wiki)
private lemma convex_step {S : Set ℂ} (hS : Convex ℝ S) (t : ℝ) :
    Convex ℝ (S ∩ rotateAbout (centroid S) t '' S) := by
  apply hS.inter
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hS hx hy ha hb hab, ?_⟩
  simp only [rotateAbout, Complex.real_smul]
  have h : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  let w := Complex.exp ((t : ℂ) * Complex.I)
  calc
    _ = a * (centroid S + w * (x - centroid S)) +
        b * (centroid S + w * (y - centroid S)) +
        (1 - ((a : ℂ) + (b : ℂ))) * (centroid S - w * centroid S) := by dsimp [w]; ring
    _ = _ := by rw [h, sub_self, zero_mul, add_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914b25ff6c19f1eda37b22945f10191e4c634574/reductions/mo-265431.R1.H4.R2.lean#L280 (via LTS Wiki)
private lemma survive {S : Set ℂ} (hK : IsCompact S) (b : ℝ≥0∞) (hb : 0 < b)
    (h : ∀ n, angleStream {ω | volume (region S ω n) < b} ≤ ENNReal.ofReal (1/2)) :
    1 - ENNReal.ofReal (1/2) ≤ angleStream {ω | 0 < volume (⋂ n, region S ω n)} := by
  have : IsProbabilityMeasure angleStream := by unfold angleStream; infer_instance
  have ha : ∀ ω, Antitone (region S ω) := by
    intro ω
    apply antitone_nat_of_succ_le
    intro n
    rw [region]
    split_ifs
    · exact Set.inter_subset_left
    · exact Set.empty_subset _
  have hm : ∀ n, MeasurableSet {ω | volume (region S ω n) < b} := by
    intro n
    have hv : Measurable (fun ω => volume (region S ω n)) :=
      measurable_measure_prodMk_left (ν := volume) (graph_meas hK.measurableSet n)
    exact measurableSet_lt hv measurable_const
  let E := fun n => {ω | volume (region S ω n) < b}ᶜ
  have hd : Antitone E := by
    intro m n hmn ω hw
    exact fun hlt => hw ((measure_mono (ha ω hmn)).trans_lt hlt)
  have ht := tendsto_measure_iInter_atTop (μ := angleStream) (s := E)
    (fun n => (hm n).compl.nullMeasurableSet) hd ⟨0, measure_ne_top _ _⟩
  refine le_trans (b := angleStream (⋂ n, E n)) (ge_of_tendsto' ht ?_) (measure_mono ?_)
  · intro n
    change _ ≤ angleStream {ω | volume (region S ω n) < b}ᶜ
    rw [prob_compl_eq_one_sub (hm n)]
    exact tsub_le_tsub_left (h n) _
  · intro ω hω
    have hs : ∀ n, MeasurableSet (region S ω n) := fun n =>
      (graph_meas hK.measurableSet n).preimage (measurable_const.prodMk measurable_id)
    refine hb.trans_le (ge_of_tendsto' (tendsto_measure_iInter_atTop (μ := volume)
      (fun n => (hs n).nullMeasurableSet) (ha ω) ⟨0, hK.measure_lt_top.ne⟩) ?_)
    intro n
    exact le_of_not_gt (Set.mem_iInter.mp hω n)


private lemma move_dist (x y z : ℂ) (u : ℝ) :
    dist (rotateAbout y (-u) z) x = dist z (rotateAbout y u x) := by
  have h : ∀ a b : ℂ, dist (rotateAbout y u a) (rotateAbout y u b) = dist a b := by
    intro a b
    simp only [dist_eq_norm, rotateAbout, add_sub_add_left_eq_sub, ← mul_sub,
      sub_sub_sub_cancel_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← h (rotateAbout y (-u) z) x, rot_inv]

/-- Transport an annulus through a cut whose pivot need not be its center. -/
private lemma move_band {S : Set ℂ} {x : ℂ} {r : ℝ}
    (hl : Metric.closedBall x (1-r) ⊆ S)
    (hu : S ⊆ Metric.closedBall x (1+r)) (y : ℂ) (u : ℝ) (z : ℂ)
    {d : ℝ} (ha : dist z x ≤ d) (hb : dist z (rotateAbout y u x) ≤ d) :
    Metric.closedBall z (1-(r+d)) ⊆ S ∩ rotateAbout y u '' S ∧
    S ∩ rotateAbout y u '' S ⊆ Metric.closedBall z (1+(r+d)) := by
  constructor
  · intro w hw
    rw [Metric.mem_closedBall] at hw
    refine ⟨hl (Metric.mem_closedBall.mpr ?_), rotateAbout y (-u) w,
      hl (Metric.mem_closedBall.mpr ?_), rot_inv _ _ _⟩
    · linarith [dist_triangle w z x]
    · rw [move_dist]
      linarith [dist_triangle w z (rotateAbout y u x)]
  · intro w hw
    have ht := Metric.mem_closedBall.mp (hu hw.1)
    rw [Metric.mem_closedBall]
    linarith [dist_triangle w x z, dist_comm x z]

private lemma keep_band {S : Set ℂ} {x : ℂ} {r : ℝ}
    (hl : Metric.closedBall x (1-r) ⊆ S)
    (hu : S ⊆ Metric.closedBall x (1+r)) (u : ℝ) :
    Metric.closedBall x (1-r) ⊆ S ∩ rotateAbout x u '' S ∧
    S ∩ rotateAbout x u '' S ⊆ Metric.closedBall x (1+r) := by
  simpa using move_band hl hu x u x (d := 0) (by simp) (by simp [rotateAbout])

private lemma volume_ball (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall x r)).toReal = r^2 * Real.pi := by
  rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
  rfl

/-- Area credit plus annulus error has a uniform positive slope in the error. -/
private lemma floor_cost {S : Set ℂ} {c r : ℝ} (hc : 0 < c) (hK : IsCompact S)
    (hl : Metric.closedBall (centroid S) (1-r) ⊆ S) :
    c * Real.pi + (1 - 2 * (c * Real.pi)) * r ≤ r + c * (volume S).toReal := by
  have hp := Real.pi_pos
  rcases le_total r 1 with hr | hr
  · have hv := ENNReal.toReal_mono (hK.measure_lt_top (μ := volume)).ne (measure_mono hl)
    rw [volume_ball _ (by linarith)] at hv
    nlinarith [mul_le_mul_of_nonneg_left hv hc.le,
      mul_nonneg (mul_pos hc hp).le (sq_nonneg r)]
  · nlinarith [mul_le_mul_of_nonneg_left hr (mul_pos hc hp).le,
      mul_nonneg hc.le (ENNReal.toReal_nonneg (a := volume S))]

private lemma average_cost (a b r : ℝ≥0∞) (hb : b ≠ ∞) (f g : ℝ → ℝ≥0∞)
    (h : ∀ t, a + b * f t ≤ r + g t) :
    a + b * (∫⁻ t, f t ∂angleLaw) ≤ r + (∫⁻ t, g t ∂angleLaw) := by
  have hh := lintegral_mono (μ := angleLaw) h
  rwa [lintegral_add_left measurable_const, lintegral_add_left measurable_const,
    lintegral_const_mul' b f hb, lintegral_const, lintegral_const, measure_univ,
    mul_one, mul_one] at hh

private lemma cost_add {S : Set ℂ} {c r d : ℝ}
    (hc : 0 < c) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ENNReal.ofReal (r + d + c * (volume S).toReal) =
    ENNReal.ofReal r + ENNReal.ofReal (d + c * (volume S).toReal) := by
  rw [add_assoc, ENNReal.ofReal_add hr (by positivity)]

/- Stop once the radius error reaches η. Otherwise, bound finite-horizon
failure by both continuation choices, taking their minimum before averaging. -/
set_option maxHeartbeats 1200000 in
private lemma horizon (hs : H1) {c η : ℝ} (hc : 0 < c)
    (hc' : 2 * (c * Real.pi) < 1) (hη : 0 < η) (he : η ≤ 1 / 2)
    (hstep : ∀ S : Set ℂ, IsCompact S → Convex ℝ S →
      Metric.closedBall (centroid S) (1 - η) ⊆ S →
      S ⊆ Metric.closedBall (centroid S) (1 + η) →
      (∫⁻ t,
        let x := centroid S
        let J := S ∩ rotateAbout x t '' S
        let y := centroid J
        min (ENNReal.ofReal (dist y x + c * (volume J).toReal))
          (∫⁻ u,
            let K := J ∩ rotateAbout y u '' J
            let z := centroid K
            ENNReal.ofReal (max (dist z x) (dist z (rotateAbout y u x)) +
              c * (volume K).toReal) ∂angleLaw) ∂angleLaw) ≤
        ENNReal.ofReal (c * (volume S).toReal))
    (n : ℕ) (S : Set ℂ) (r : ℝ) (hK : IsCompact S) (hC : Convex ℝ S) (hr : 0 ≤ r)
    (hl : Metric.closedBall (centroid S) (1-r) ⊆ S)
    (hu : S ⊆ Metric.closedBall (centroid S) (1+r)) :
    ENNReal.ofReal (c * Real.pi) +
        ENNReal.ofReal ((1 - 2 * (c * Real.pi)) * η) *
          angleStream {ω | volume (region S ω n) < volume (Metric.closedBall (0 : ℂ) (1/2))} ≤
      ENNReal.ofReal (r + c * (volume S).toReal) := by
  have : IsProbabilityMeasure angleStream := by unfold angleStream; infer_instance
  let b := volume (Metric.closedBall (0 : ℂ) (1/2))
  have hb : 0 < b := Metric.measure_closedBall_pos volume _ (by norm_num)
  have ha := mul_pos hc Real.pi_pos
  have hd := sub_pos.mpr hc'
  induction n using Nat.strong_induction_on generalizing S r with
  | h n ih =>
    have hf := floor_cost hc hK hl
    by_cases he' : η ≤ r
    · apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left prob_le_one zero_le))
      rw [mul_one, ← ENNReal.ofReal_add ha.le (mul_pos hd hη).le]
      exact ENNReal.ofReal_le_ofReal ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_left he' hd.le)).trans hf)
    have hb' : ∀ T : Set ℂ, Metric.closedBall (centroid S) (1-r) ⊆ T → b ≤ volume T := by
      intro T ht
      unfold b
      rw [Complex.volume_closedBall, ← Complex.volume_closedBall (centroid S)]
      exact measure_mono ((Metric.closedBall_subset_closedBall (by linarith)).trans ht)
    have hp := hb.trans_le (hb' S hl)
    by_cases hn : n ≤ 1
    · have hem : {ω | volume (region S ω n) < b} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro ω
        change ¬ volume (region S ω n) < b
        apply not_lt.mpr
        interval_cases n
        · exact hb' S hl
        · rw [region, region, if_pos ⟨hp, hK.measure_lt_top⟩]
          exact hb' _ (keep_band hl hu _).1
      unfold b at hem
      rw [hem, measure_empty, mul_zero, add_zero]
      exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right (mul_nonneg hd.le hr)).trans hf)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hv := hstep S hK hC
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hl)
      (hu.trans (Metric.closedBall_subset_closedBall (by linarith)))
    rw [hs S hK.measurableSet hp hK.measure_lt_top (m + 1)]
    refine le_trans ?_ ((add_le_add (le_refl (ENNReal.ofReal r)) hv).trans_eq
      (ENNReal.ofReal_add hr (by positivity)).symm)
    refine average_cost _ _ _ ENNReal.ofReal_ne_top _ _ fun t => ?_
    let x := centroid S
    let J := S ∩ rotateAbout x t '' S
    let y := centroid J
    have hj : IsCompact J := hK.inter (hK.image (by unfold rotateAbout; fun_prop))
    have hjc : Convex ℝ J := convex_step hC _
    obtain ⟨jl, ju⟩ := keep_band hl hu t
    rw [add_min]
    apply le_min
    · obtain ⟨hl', hu'⟩ := move_band hl hu x t y (d := dist y x) le_rfl
        (by simp [x, rotateAbout])
      exact (ih (m+1) (by omega) J (r + dist y x) hj hjc (by positivity)
        hl' hu').trans_eq (cost_add hc hr dist_nonneg)
    · change _ + _ * angleStream {ω | volume (region J ω (m+1)) < b} ≤ _
      rw [hs J hj.measurableSet (hb.trans_le (hb' J jl)) hj.measure_lt_top m]
      refine average_cost _ _ _ ENNReal.ofReal_ne_top _ _ fun u => ?_
      let K := J ∩ rotateAbout y u '' J
      let z := centroid K
      let d := max (dist z x) (dist z (rotateAbout y u x))
      have hk : IsCompact K := hj.inter (hj.image (by unfold rotateAbout; fun_prop))
      have hd' : 0 ≤ d := dist_nonneg.trans (le_max_left _ _)
      obtain ⟨kl, ku⟩ := move_band jl ju y u z (d := d) (le_max_left _ _) (le_max_right _ _)
      exact (ih m (by omega) K (r+d) hk (convex_step hjc _) (add_nonneg hr hd')
        kl ku).trans_eq (cost_add hc hr hd')

theorem main : H1 → H2 → OMA.R_mo_265431_R1.H4 := by
  rintro hs ⟨c, η, hc, hc', hη, he, hstep⟩
  let B := (1 - 2 * (c * Real.pi)) * η
  have hB : 0 < B := mul_pos (sub_pos.mpr hc') hη
  let ε := B / 8
  have hε : 0 < ε := by unfold ε; positivity
  have ha := mul_pos hc Real.pi_pos
  have hε' : ε ≤ 1 := by unfold ε B; nlinarith [mul_pos ha hη]
  refine ⟨ε, 1 - ENNReal.ofReal (1/2), hε,
    tsub_pos_iff_lt.mpr (ENNReal.ofReal_lt_one.mpr (by norm_num)), ?_⟩
  intro S hK hC hi ho hz
  have hl : Metric.closedBall (centroid S) (1-ε) ⊆ S := by
    rw [hz]
    exact (Metric.closedBall_subset_closedBall (by linarith)).trans hi
  have hu : S ⊆ Metric.closedBall (centroid S) (1+ε) := by rwa [hz]
  have hv := ENNReal.toReal_mono
    ((isCompact_closedBall (0 : ℂ) (1+ε)).measure_lt_top (μ := volume)).ne (measure_mono ho)
  rw [volume_ball _ (by positivity)] at hv
  have hcost : ε + c * (volume S).toReal ≤ c * Real.pi + B * (1/2) := by
    have hsq : (1+ε)^2 ≤ 1 + 3*ε := by nlinarith
    have hB' : B = 8 * ε := by unfold ε; ring
    rw [hB']
    nlinarith [mul_le_mul_of_nonneg_left hv hc.le,
      mul_le_mul_of_nonneg_left hsq ha.le, mul_lt_mul_of_pos_right hc' hε]
  apply survive hK _ (Metric.measure_closedBall_pos volume (0 : ℂ)
    (by norm_num : (0 : ℝ) < 1/2))
  intro n
  have h := (horizon hs hc hc' hη he hstep n S ε hK hC hε.le hl hu).trans
    (ENNReal.ofReal_le_ofReal hcost)
  rw [ENNReal.ofReal_add ha.le (by positivity), ENNReal.ofReal_mul hB.le] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hB).ne'
    ENNReal.ofReal_ne_top).mp ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h)

theorem from_local_drift : H2 → OMA.R_mo_265431_R1.H4 := main split_holds

end OMA.R_mo_265431_R1_H4_R3
