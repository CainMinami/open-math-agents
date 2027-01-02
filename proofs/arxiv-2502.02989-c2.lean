import OMAStatements.S_arxiv_2502_02989_c2
import Mathlib

/-!
Proof of arxiv-2502.02989-c2. Source of the argument: upper bounds after A. Rozanova-Pierrat, A. Teplyaev, S. Winter,
M. Zaehle, Propositions 4 and 5 of https://arxiv.org/abs/2502.02989 (a point of the set that leaves it under the shift
by `√(4Dt) v` is at distance less than `√(4Dt) |v|` from the boundary), here without truncation and with the exact
constant; the lower bound under exterior density is a direct estimate of the heat kernel on a ball.
-/

open Filter Set MeasureTheory Asymptotics
open scoped Topology Real ENNReal

namespace HeatSausage

open OMA.S_arxiv_2502_02989_c2

/-- The Gaussian density `π^(-n/2) exp(-|v|²)`. -/
noncomputable def P {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  π ^ (-(n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2)

/-- The interior Minkowski sausage as a set. -/
def S {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ Ω ∧ Metric.infDist x (frontier Ω) < r}

theorem P_nonneg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ P v := by
  unfold P; positivity

theorem P_cont {n : ℕ} : Continuous (P (n := n)) := by
  unfold P; fun_prop

theorem S_meas {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (r : ℝ) :
    MeasurableSet (S Ω r) := by
  apply hΩ.measurableSet.inter
  exact measurableSet_lt (Metric.continuous_infDist_pt _).measurable measurable_const

theorem S_mono {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {r s : ℝ} (h : r ≤ s) :
    S Ω r ⊆ S Ω s := fun _ hx => ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

theorem S_sub {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} : S Ω r ⊆ Ω := fun _ hx => hx.1

theorem vol_fin {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hb : Bornology.IsBounded Ω) :
    volume Ω ≠ ∞ := hb.measure_lt_top.ne

theorem sv_eq {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    sausageVolume Ω r = volume.real (S Ω r) := rfl

theorem sv_nonneg {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : 0 ≤ sausageVolume Ω r :=
  measureReal_nonneg

theorem sv_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hb : Bornology.IsBounded Ω) (r : ℝ) :
    sausageVolume Ω r ≤ volume.real Ω :=
  measureReal_mono S_sub (vol_fin hb)

theorem sv_mono {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hb : Bornology.IsBounded Ω) :
    Monotone (sausageVolume Ω) := fun _ _ h =>
  measureReal_mono (S_mono h) (measure_ne_top_of_subset S_sub (vol_fin hb))

theorem sv_zero {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : sausageVolume Ω 0 = 0 := by
  rw [sv_eq]
  have : S Ω 0 = ∅ := by
    ext x
    simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun _ => Metric.infDist_nonneg
  rw [this]; simp

/-- the heat kernel in scaled variables -/
theorem kernel_eq {n : ℕ} {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin n)) :
    heatKernel D t x y = ((√(4 * D * t)) ^ n)⁻¹ * P ((√(4 * D * t))⁻¹ • (x - y)) := by
  have hp : 0 < 4 * D * t := by positivity
  set s := √(4 * D * t) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hp
  have hs2 : 4 * D * t = s ^ 2 := (Real.sq_sqrt hp.le).symm
  unfold heatKernel P
  have e1 : 4 * D * π * t = s ^ 2 * π := by rw [← hs2]; ring
  rw [e1, hs2, Real.mul_rpow (by positivity) Real.pi_pos.le, norm_smul, mul_pow]
  have e2 : (s ^ 2) ^ (-(n : ℝ) / 2) = (s ^ n)⁻¹ := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s n,
      ← Real.rpow_neg hs0.le]
    congr 1; push_cast; ring
  rw [e2, mul_assoc]
  congr 3
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0), inv_pow]
  field_simp

theorem kernel_nonneg {n : ℕ} {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ heatKernel D t x y := by
  unfold heatKernel; positivity

theorem kernel_cont {n : ℕ} (D t : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      heatKernel D t p.1 p.2) := by
  unfold heatKernel; fun_prop

/-- substitution `x = y + s v` -/
theorem subst {n : ℕ} {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x = ENNReal.ofReal (s ^ n) * ∫⁻ v, h (y + s • v) := by
  have h1 : ∫⁻ v, h (y + s • v) =
      ∫⁻ w, h (y + w) ∂(Measure.map (s • ·) (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]
  rw [h1, Measure.map_addHaar_smul _ hs.ne', lintegral_smul_measure, lintegral_add_left_eq_self,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity)]
  simp

theorem inner_eq {n : ℕ} {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n))
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : MeasurableSet C) :
    ∫⁻ x in C, ENNReal.ofReal (heatKernel D t x y) =
      ∫⁻ v, ENNReal.ofReal (P v) * C.indicator 1 (y + √(4 * D * t) • v) := by
  have hs0 : 0 < √(4 * D * t) := Real.sqrt_pos.2 (by positivity)
  have hm : Measurable (fun x => ENNReal.ofReal (heatKernel D t x y)) := by
    have := (kernel_cont (n := n) D t).comp (Continuous.prodMk_left y)
    exact ENNReal.measurable_ofReal.comp this.measurable
  rw [← lintegral_indicator hC, subst hs0 y (hm.indicator hC), ← lintegral_const_mul']
  · congr 1
    ext v
    by_cases hv : y + √(4 * D * t) • v ∈ C
    · rw [indicator_of_mem hv, indicator_of_mem hv, kernel_eq hD ht,
        ← ENNReal.ofReal_mul (by positivity)]
      have : (√(4 * D * t))⁻¹ • (y + √(4 * D * t) • v - y) = v := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
      rw [this, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      simp
    · rw [indicator_of_notMem hv, indicator_of_notMem hv]; simp
  · exact ENNReal.ofReal_ne_top

theorem P_int {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun v : EuclideanSpace ℝ (Fin n) => P v * ‖v‖ ^ a) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (f := fun y : ℝ => π ^ (-(n : ℝ) / 2) * Real.exp (-y ^ 2) * y ^ a)).2 ?_
  · exact this
  · rw [finrank_euclideanSpace_fin]
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
      (s := (n : ℝ) - 1 + a) (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)).const_mul (π ^ (-(n : ℝ) / 2))
    refine (h1.integrableOn (s := Ioi 0)).congr_fun ?_ measurableSet_Ioi
    intro y hy
    have hy : 0 < y := hy
    simp only [smul_eq_mul]
    have e : y ^ (n - 1) = y ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
    rw [Real.rpow_add hy, e]
    ring_nf

theorem P_val {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ∫ v : EuclideanSpace ℝ (Fin n), P v * ‖v‖ ^ a =
      Real.Gamma ((n + a) / 2) / Real.Gamma (n / 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (f := fun y : ℝ => π ^ (-(n : ℝ) / 2) * Real.exp (-y ^ 2) * y ^ a)
  have h1 : ∫ y in Ioi (0 : ℝ), y ^ (n - 1) • (π ^ (-(n : ℝ) / 2) * Real.exp (-y ^ 2) * y ^ a) =
      π ^ (-(n : ℝ) / 2) * (1 / 2 * Real.Gamma ((n + a) / 2)) := by
    have h2 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (n : ℝ) - 1 + a) two_pos (by linarith)
    have e : ((n : ℝ) - 1 + a + 1) / 2 = (n + a) / 2 := by ring
    rw [e] at h2
    rw [← h2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro y hy
    have hy : 0 < y := hy
    simp only [smul_eq_mul]
    have e : y ^ (n - 1) = y ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
    rw [Real.rpow_add hy, e, Real.rpow_two]
    ring
  rw [finrank_euclideanSpace_fin, h1] at h0
  have h3 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      π ^ ((n : ℝ) / 2) / Real.Gamma (n / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul Real.pi_pos.le]
    congr 2; ring
  have h4 : Real.Gamma ((n : ℝ) / 2 + 1) = n / 2 * Real.Gamma (n / 2) :=
    Real.Gamma_add_one (by positivity)
  have h5 : π ^ (-(n : ℝ) / 2) = (π ^ ((n : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg Real.pi_pos.le]; congr 1; ring
  have h6 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h7 : 0 < π ^ ((n : ℝ) / 2) := by positivity
  change ∫ v : EuclideanSpace ℝ (Fin n), π ^ (-(n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2) * ‖v‖ ^ a = _
  rw [h0, h3, h4, h5]
  simp only [nsmul_eq_mul, smul_eq_mul]
  field_simp

theorem P_int0 {n : ℕ} (hn : 1 ≤ n) : Integrable (P (n := n)) := by
  simpa using P_int hn le_rfl

/-- the double lower integral of the heat kernel -/
noncomputable def L {n : ℕ} (D : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ω, ∫⁻ x in (closure Ω)ᶜ, ENNReal.ofReal (heatKernel D t x y)

theorem kernel_int {n : ℕ} {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hb : Bornology.IsBounded Ω) (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun y => heatKernel D t x y) Ω := by
  have hc : Continuous (fun y => heatKernel D t x y) := by
    unfold heatKernel; fun_prop
  exact (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem hc_eq {n : ℕ} {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    heatContent D Ω t = (L D Ω t).toReal := by
  have h1 : ∀ x, temperature D Ω x t = ∫ y in Ω, heatKernel D t x y := by
    intro x
    unfold temperature
    rw [← integral_indicator hΩ.measurableSet]
    congr 1
    ext y
    by_cases hy : y ∈ Ω <;> simp [hy]
  have hm : StronglyMeasurable (fun x => ∫ y in Ω, heatKernel D t x y) := by
    have h := (kernel_cont (n := n) D t).stronglyMeasurable
    exact StronglyMeasurable.integral_prod_right
      (f := fun x y => heatKernel D t x y) (ν := volume.restrict Ω) h
  unfold heatContent
  simp_rw [h1]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => integral_nonneg fun y => kernel_nonneg hD ht x y)
    hm.aestronglyMeasurable]
  congr 1
  unfold L
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (kernel_int hD ht hb x)
      (Eventually.of_forall fun y => kernel_nonneg hD ht x y)]
  · apply Measurable.aemeasurable
    have := (kernel_cont (n := n) D t).comp continuous_swap
    exact ENNReal.measurable_ofReal.comp this.measurable

theorem frontier_ne {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [nonempty_frontier_iff]
  refine ⟨hne, fun h => ?_⟩
  rw [h] at hb
  exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) hb

theorem leave {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {y w : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (hw : y + w ∈ (closure Ω)ᶜ) :
    Metric.infDist y (frontier Ω) < ‖w‖ := by
  have hpre : IsPreconnected (segment ℝ y (y + w)) := (convex_segment _ _).isPreconnected
  have : ∃ z ∈ segment ℝ y (y + w), z ∈ frontier Ω := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, -, hz1, hz2⟩ := hpre Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl (by
        intro z hz
        by_cases h : z ∈ closure Ω
        · left
          by_contra h'
          exact hcon z hz (by rw [hΩ.frontier_eq]; exact ⟨h, h'⟩)
        · right; exact h) ⟨y, left_mem_segment _ _ _, hy⟩ ⟨_, right_mem_segment _ _ _, hw⟩
    exact hz2 (subset_closure hz1)
  obtain ⟨z, hz, hzf⟩ := this
  refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hzf) ?_
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  have hθ : θ ≠ 1 := by
    rintro rfl
    apply hw
    have : y + (1 : ℝ) • (y + w - y) = y + w := by simp
    simp only [this] at hzf
    exact frontier_subset_closure hzf
  have hθ1 : θ < 1 := lt_of_le_of_ne h1 hθ
  have hwne : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    rintro rfl
    rw [add_zero] at hw
    exact hw (subset_closure hy)
  rw [dist_eq_norm]
  have : y - (y + θ • (y + w - y)) = -(θ • w) := by
    rw [add_sub_cancel_left]; abel
  rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  nlinarith

theorem L_le {n : ℕ} {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) :
    L D Ω t ≤ ∫⁻ v : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (P v) * volume (S Ω (‖v‖ * √(4 * D * t))) := by
  have hC : MeasurableSet (closure Ω)ᶜ := isClosed_closure.measurableSet.compl
  unfold L
  simp_rw [fun y => inner_eq hD ht y hC]
  rw [lintegral_lintegral_swap]
  · refine lintegral_mono fun v => ?_
    have hm : Measurable fun y : EuclideanSpace ℝ (Fin n) =>
        (closure Ω)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (y + √(4 * D * t) • v) :=
      (measurable_one.indicator hC).comp (by fun_prop)
    rw [lintegral_const_mul _ hm]
    gcongr
    have hpre : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | y + √(4 * D * t) • v ∈ (closure Ω)ᶜ} :=
      hC.preimage (by fun_prop)
    have e : (fun y : EuclideanSpace ℝ (Fin n) =>
        (closure Ω)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (y + √(4 * D * t) • v)) =
        {y : EuclideanSpace ℝ (Fin n) | y + √(4 * D * t) • v ∈ (closure Ω)ᶜ}.indicator 1 := by
      ext y; rfl
    rw [e, lintegral_indicator_one hpre, Measure.restrict_apply hpre]
    apply measure_mono
    rintro y ⟨hy1, hy2⟩
    refine ⟨hy2, ?_⟩
    have := leave hΩ hy2 hy1
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm] at this
  · apply Measurable.aemeasurable
    apply Measurable.mul
    · exact ENNReal.measurable_ofReal.comp (P_cont.measurable.comp measurable_snd)
    · exact (measurable_one.indicator hC).comp (by fun_prop)

theorem F_int {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hb : Bornology.IsBounded Ω)
    (s : ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin n) => P v * sausageVolume Ω (‖v‖ * s)) := by
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin n) => sausageVolume Ω (‖v‖ * s)) :=
    (sv_mono hb).measurable.comp (by fun_prop)
  refine ((P_int0 hn).mul_const (volume.real Ω)).mono'
    (P_cont.measurable.mul hm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (P_nonneg v) (sv_nonneg _ _))]
  exact mul_le_mul_of_nonneg_left (sv_le hb _) (P_nonneg v)

theorem L_le' {n : ℕ} (hn : 1 ≤ n) {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    L D Ω t ≤ ENNReal.ofReal (∫ v : EuclideanSpace ℝ (Fin n),
      P v * sausageVolume Ω (‖v‖ * √(4 * D * t))) := by
  refine (L_le hD ht hΩ).trans (le_of_eq ?_)
  rw [ofReal_integral_eq_lintegral_ofReal (F_int hn hb _)
    (Eventually.of_forall fun v => mul_nonneg (P_nonneg v) (sv_nonneg _ _))]
  refine lintegral_congr fun v => ?_
  rw [ENNReal.ofReal_mul (P_nonneg v), sv_eq, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top_of_subset S_sub (vol_fin hb))]

theorem upper {n : ℕ} (hn : 1 ≤ n) {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    heatContent D Ω t ≤ ∫ v : EuclideanSpace ℝ (Fin n),
      P v * sausageVolume Ω (‖v‖ * √(4 * D * t)) := by
  rw [hc_eq hD ht hΩ hb]
  refine ENNReal.toReal_le_of_le_ofReal ?_ (L_le' hn hD ht hΩ hb)
  exact integral_nonneg fun v => mul_nonneg (P_nonneg v) (sv_nonneg _ _)

theorem lower {n : ℕ} (hn : 1 ≤ n) {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {κ r₀ : ℝ} (hκ : HasExteriorDensity Ω κ r₀) (hr : √(4 * D * t) ≤ r₀) :
    κ * π ^ (-(n : ℝ) / 2) * Real.exp (-4) * sausageVolume Ω (√(4 * D * t)) ≤
      heatContent D Ω t := by
  have hs0 : 0 < √(4 * D * t) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨hκ0, -, hd⟩ := hκ
  have hLfin : L D Ω t ≠ ∞ := ((L_le' hn hD ht hΩ hb).trans_lt ENNReal.ofReal_lt_top).ne
  rw [hc_eq hD ht hΩ hb]
  refine (ENNReal.ofReal_le_iff_le_toReal hLfin).1 ?_
  rw [ENNReal.ofReal_mul (by positivity), sv_eq, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top_of_subset S_sub (vol_fin hb)), ← setLIntegral_const]
  unfold L
  refine (setLIntegral_mono' (S_meas hΩ _) ?_).trans (lintegral_mono_set S_sub)
  intro y hy
  obtain ⟨z, hz, hyz⟩ := (Metric.infDist_lt_iff (frontier_ne hn hb ⟨y, hy.1⟩)).1 hy.2
  have hsub : Metric.ball z (√(4 * D * t)) \ closure Ω ⊆ (closure Ω)ᶜ := fun x hx => hx.2
  refine le_trans ?_ (lintegral_mono_set hsub)
  have hmB : MeasurableSet (Metric.ball z (√(4 * D * t)) \ closure Ω) :=
    measurableSet_ball.diff isClosed_closure.measurableSet
  have hBfin : volume (Metric.ball z (√(4 * D * t)) \ closure Ω) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
  have key : ∀ x ∈ Metric.ball z (√(4 * D * t)) \ closure Ω,
      ENNReal.ofReal (((√(4 * D * t)) ^ n)⁻¹ * (π ^ (-(n : ℝ) / 2) * Real.exp (-4))) ≤
        ENNReal.ofReal (heatKernel D t x y) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    rw [kernel_eq hD ht]
    unfold P
    have hxy : ‖x - y‖ ≤ 2 * √(4 * D * t) := by
      rw [← dist_eq_norm]
      have h1 : dist x z < √(4 * D * t) := hx.1
      have h2 := dist_triangle x z y
      rw [dist_comm z y] at h2
      linarith
    have hnorm : ‖(√(4 * D * t))⁻¹ • (x - y)‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0), inv_mul_le_iff₀ hs0]
      linarith
    have h3 : ‖(√(4 * D * t))⁻¹ • (x - y)‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg ((√(4 * D * t))⁻¹ • (x - y))]
    gcongr
  refine le_trans ?_ (setLIntegral_mono' hmB key)
  rw [setLIntegral_const]
  have hv : ENNReal.ofReal (κ * (√(4 * D * t)) ^ n) ≤
      volume (Metric.ball z (√(4 * D * t)) \ closure Ω) :=
    (ENNReal.ofReal_le_iff_le_toReal hBfin).2 (hd z hz _ hs0 hr)
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hv _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- the Gaussian average of the sausage volume has the expected asymptotics -/
theorem F_lim {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hb : Bornology.IsBounded Ω)
    {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hlim : Tendsto (fun r : ℝ => sausageVolume Ω r / r ^ a) (𝓝[>] 0) (𝓝 M)) :
    Tendsto (fun s : ℝ => (∫ v : EuclideanSpace ℝ (Fin n), P v * sausageVolume Ω (‖v‖ * s)) / s ^ a)
      (𝓝[>] 0) (𝓝 (Real.Gamma ((n + a) / 2) / Real.Gamma (n / 2) * M)) := by
  -- uniform bound
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 < r → sausageVolume Ω r ≤ K * r ^ a := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), sausageVolume Ω r / r ^ a < M + 1 :=
      hlim.eventually_lt_const (by linarith)
    obtain ⟨r₁, hr₁, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    have hr₁ : 0 < r₁ := hr₁
    have hV : 0 ≤ volume.real Ω := measureReal_nonneg
    refine ⟨M + 1 + volume.real Ω / r₁ ^ a, by positivity, fun r hr => ?_⟩
    have hra : 0 < r ^ a := by positivity
    have hra1 : 0 < r₁ ^ a := by positivity
    rw [add_mul]
    by_cases h : r < r₁
    · have h3 : sausageVolume Ω r / r ^ a < M + 1 := h2 ⟨hr, h⟩
      rw [div_lt_iff₀ hra] at h3
      have : 0 ≤ volume.real Ω / r₁ ^ a * r ^ a := by positivity
      linarith
    · have h4 : r₁ ^ a ≤ r ^ a := Real.rpow_le_rpow hr₁.le (not_lt.1 h) ha.le
      have h5 : volume.real Ω ≤ volume.real Ω / r₁ ^ a * r ^ a := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hra1]
        exact mul_le_mul_of_nonneg_left h4 hV
      have h6 := sv_le hb r
      have : 0 ≤ (M + 1) * r ^ a := by positivity
      linarith
  rw [← P_val hn ha.le, ← integral_mul_const]
  have e : (fun s : ℝ => (∫ v : EuclideanSpace ℝ (Fin n), P v * sausageVolume Ω (‖v‖ * s)) / s ^ a) =
      fun s : ℝ => ∫ v : EuclideanSpace ℝ (Fin n), P v * sausageVolume Ω (‖v‖ * s) / s ^ a := by
    ext s; rw [integral_div]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => K * (P v * ‖v‖ ^ a)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun s => ((F_int hn hb s).div_const _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : 0 < s := hs
    refine Eventually.of_forall fun v => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (mul_nonneg (P_nonneg v) (sv_nonneg _ _)) (by positivity)),
      div_le_iff₀ (by positivity)]
    rcases eq_or_ne v 0 with rfl | hv
    · rw [norm_zero, zero_mul, sv_zero, mul_zero]
      have := P_nonneg (0 : EuclideanSpace ℝ (Fin n))
      positivity
    · have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h1 := hK (‖v‖ * s) (by positivity)
      rw [Real.mul_rpow hv0.le hs.le] at h1
      calc P v * sausageVolume Ω (‖v‖ * s) ≤ P v * (K * (‖v‖ ^ a * s ^ a)) :=
            mul_le_mul_of_nonneg_left h1 (P_nonneg v)
        _ = _ := by ring
  · exact (P_int hn ha.le).const_mul K
  · refine Eventually.of_forall fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [norm_zero, zero_mul, sv_zero, mul_zero, zero_div, Real.zero_rpow ha.ne']
      exact tendsto_const_nhds
    · have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
      have h1 : Tendsto (fun s : ℝ => ‖v‖ * s) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun s : ℝ => ‖v‖ * s) (𝓝 0) (𝓝 (‖v‖ * 0)) :=
            (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact mul_pos hv0 hs
      refine ((hlim.comp h1).const_mul (P v * ‖v‖ ^ a)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : 0 < s := hs
      simp only [Function.comp]
      rw [Real.mul_rpow hv0.le hs.le]
      have : 0 < ‖v‖ ^ a := by positivity
      have : 0 < s ^ a := by positivity
      field_simp

theorem sqrt_lim {D : ℝ} (hD : 0 < D) : Tendsto (fun t : ℝ => √(4 * D * t)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Continuous (fun t : ℝ => √(4 * D * t)) := by fun_prop
    have := h.tendsto 0
    simp only [mul_zero, Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    exact Real.sqrt_pos.2 (by positivity)

theorem sqrt_pow {D t a : ℝ} (hD : 0 < D) (ht : 0 < t) :
    (√(4 * D * t)) ^ a = (4 * D * t) ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1; ring

end HeatSausage

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989_c2.main := by
  intro n Ω D hn hΩ hb hD
  refine ⟨fun t ht => HeatSausage.upper hn hD ht hΩ hb,
    fun κ r₀ hκ t ht hr => HeatSausage.lower hn hD ht hΩ hb hκ hr, ?_⟩
  intro d M _ hdn hMink
  obtain ⟨hM, hlim⟩ := hMink
  have ha : 0 < (n : ℝ) - d := by linarith
  have hF := (HeatSausage.F_lim hn hb ha hM hlim).comp (HeatSausage.sqrt_lim hD)
  have hc : ((n : ℝ) + (n - d)) / 2 = n - d / 2 := by ring
  rw [hc] at hF
  have h4 : 0 < (4 * D) ^ (((n : ℝ) - d) / 2) := by positivity
  have hsplit : ∀ t : ℝ, 0 < t → (√(4 * D * t)) ^ ((n : ℝ) - d) =
      (4 * D) ^ (((n : ℝ) - d) / 2) * t ^ (((n : ℝ) - d) / 2) := by
    intro t ht
    rw [HeatSausage.sqrt_pow hD ht, Real.mul_rpow (by positivity) ht.le]
  refine ⟨⟨fun t => (∫ v : EuclideanSpace ℝ (Fin n),
      HeatSausage.P v * OMA.S_arxiv_2502_02989_c2.sausageVolume Ω (‖v‖ * √(4 * D * t))) -
      Real.Gamma (n - d / 2) / Real.Gamma (n / 2) * M * (4 * D * t) ^ (((n : ℝ) - d) / 2), ?_, ?_⟩, ?_⟩
  · rw [Asymptotics.isLittleO_iff_tendsto']
    · have h1 := (hF.sub_const (Real.Gamma (n - d / 2) / Real.Gamma (n / 2) * M)).const_mul
        ((4 * D) ^ (((n : ℝ) - d) / 2))
      rw [sub_self, mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      have h2 : 0 < t ^ (((n : ℝ) - d) / 2) := by positivity
      simp only [Function.comp]
      rw [hsplit t ht, Real.mul_rpow (by positivity) ht.le]
      generalize (∫ v : EuclideanSpace ℝ (Fin n), HeatSausage.P v *
        OMA.S_arxiv_2502_02989_c2.sausageVolume Ω (‖v‖ * √(4 * D * t))) = I
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with t ht h0
      have ht : 0 < t := ht
      have h2 : 0 < t ^ (((n : ℝ) - d) / 2) := by positivity
      exact absurd h0 h2.ne'
  · intro t ht
    have := HeatSausage.upper hn hD ht hΩ hb
    linarith
  · rintro ⟨κ, r₀, hκ⟩
    have hκ0 := hκ.1
    have hr0 := hκ.2.1
    constructor
    · -- upper bound
      have h1 := hF.eventually_lt_const (lt_add_one _)
      refine Asymptotics.IsBigO.of_bound
        ((Real.Gamma (n - d / 2) / Real.Gamma (n / 2) * M + 1) * (4 * D) ^ (((n : ℝ) - d) / 2)) ?_
      filter_upwards [h1, self_mem_nhdsWithin] with t h1 ht
      have ht : 0 < t := ht
      have h2 : 0 < t ^ (((n : ℝ) - d) / 2) := by positivity
      simp only [Function.comp] at h1
      rw [hsplit t ht, div_lt_iff₀ (by positivity)] at h1
      have h3 := HeatSausage.upper hn hD ht hΩ hb
      have h5 : 0 ≤ OMA.S_arxiv_2502_02989_c2.heatContent D Ω t := by
        rw [HeatSausage.hc_eq hD ht hΩ hb]; exact ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h5, abs_of_pos h2]
      linarith
    · -- lower bound
      have h1 := (hlim.comp (HeatSausage.sqrt_lim hD)).eventually_const_lt
        (show M / 2 < M by linarith)
      have h6 : ∀ᶠ t in 𝓝[>] (0 : ℝ), √(4 * D * t) < r₀ :=
        (tendsto_nhdsWithin_iff.1 (HeatSausage.sqrt_lim hD)).1.eventually_lt_const hr0
      set c := κ * π ^ (-(n : ℝ) / 2) * Real.exp (-4) with hcdef
      have hc0 : 0 < c := by positivity
      refine Asymptotics.IsBigO.of_bound
        ((c * (M / 2 * (4 * D) ^ (((n : ℝ) - d) / 2)))⁻¹) ?_
      filter_upwards [h1, h6, self_mem_nhdsWithin] with t h1 h6 ht
      have ht : 0 < t := ht
      have h2 : 0 < t ^ (((n : ℝ) - d) / 2) := by positivity
      simp only [Function.comp] at h1
      rw [hsplit t ht, lt_div_iff₀ (by positivity)] at h1
      have h3 := HeatSausage.lower hn hD ht hΩ hb hκ h6.le
      have h5 : 0 ≤ OMA.S_arxiv_2502_02989_c2.heatContent D Ω t := by
        rw [HeatSausage.hc_eq hD ht hΩ hb]; exact ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h5, abs_of_pos h2,
        le_inv_mul_iff₀ (by positivity)]
      rw [← hcdef] at h3
      have h7 := mul_le_mul_of_nonneg_left h1.le hc0.le
      linarith
