import OMAStatements.S_mo_171409_c2

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
open OMA.S_mo_171409_c2

namespace NewtonEnergy

variable {d : ℕ}

private theorem kernel_meas : Measurable (gradKernel (d := d)) := by
  unfold gradKernel
  fun_prop

private theorem kernel_bound (z : Space d) :
    ‖gradKernel z‖ ≤ |2 - (d : ℝ)| * ‖z‖ ^ (-((d : ℝ) - 1)) := by
  by_cases hz : z = 0
  · simp only [hz, gradKernel, smul_zero, norm_zero]
    positivity
  rw [gradKernel, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
    ← Real.rpow_add_one (norm_ne_zero_iff.mpr hz)]
  rw [show -((d : ℝ) - 1) = -(d : ℝ) + 1 by ring]

variable {μ : Measure (Space d)} [IsFiniteMeasure μ]

/- 分开处理单位球内的奇性和球外的有界部分。上界与平移量 y 无关。 -/
private theorem kernel_sections (hd : 3 ≤ d) (hμ : μ ≤ volume) :
    ∃ C : ℝ, ∀ y : Space d, Integrable (fun x => gradKernel (x - y)) μ ∧
      (∫ x, ‖gradKernel (x - y)‖ ∂μ) ≤ C := by
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hloc : IntegrableOn (gradKernel (d := d)) (ball 0 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := |2 - (d : ℝ)|) (α := (d : ℝ) - 1)
    · rw [hdim]; linarith
    · exact Eventually.of_forall kernel_bound
    · exact kernel_meas.aestronglyMeasurable
    · omega
  let q := (ball (0 : Space d) 1).indicator (fun z => ‖gradKernel z‖)
  have hq : Integrable q volume := (integrable_indicator_iff measurableSet_ball).2 hloc.norm
  let A := |2 - (d : ℝ)|
  refine ⟨(∫ z, q z) + ∫ _ : Space d, A ∂μ, fun y => ?_⟩
  have hq' : Integrable (fun x => q (x - y)) volume := hq.comp_sub_right y
  have hi : Integrable (fun x => q (x - y) + A) μ := (hq'.mono_measure hμ).add (integrable_const A)
  have hb : ∀ x : Space d, ‖gradKernel (x - y)‖ ≤ q (x - y) + A := by
    intro x
    by_cases hx : x - y ∈ ball (0 : Space d) 1
    · rw [show q (x - y) = ‖gradKernel (x - y)‖ from indicator_of_mem hx _]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [show q (x - y) = 0 from indicator_of_notMem hx _, zero_add]
      rw [mem_ball_zero_iff, not_lt] at hx
      have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
      exact (kernel_bound _).trans (mul_le_of_le_one_right (abs_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)))
  have hg : Integrable (fun x => gradKernel (x - y)) μ :=
    hi.mono' (kernel_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      (Eventually.of_forall hb)
  refine ⟨hg, (integral_mono hg.norm hi hb).trans ?_⟩
  rw [integral_add (hq'.mono_measure hμ) (integrable_const A)]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∫ x, q (x - y) := integral_mono_measure hμ
      (Eventually.of_forall fun x => indicator_nonneg (fun z _ => norm_nonneg _) _) hq'
    _ = _ := integral_sub_right_eq_self q y

private theorem grad_meas {u : Space d → ℝ} (hu : Integrable u) :
    AEStronglyMeasurable (gradPotential u) volume := by
  have hm : AEStronglyMeasurable
      (fun p : Space d × Space d => u p.2 • gradKernel (p.1 - p.2))
      (volume.prod volume) :=
    hu.1.comp_snd.smul (kernel_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  exact hm.integral_prod_right'

private theorem prod_int (hd : 3 ≤ d) (hμ : μ ≤ volume)
    {u : Space d → ℝ} (hu : Integrable u) :
    Integrable (fun p : Space d × Space d => u p.1 • gradKernel (p.2 - p.1))
      (volume.prod μ) := by
  obtain ⟨C, hC⟩ := kernel_sections hd hμ
  have hm : AEStronglyMeasurable
      (fun p : Space d × Space d => u p.1 • gradKernel (p.2 - p.1))
      (volume.prod μ) :=
    hu.1.comp_fst.smul (kernel_meas.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun y =>
    (hC y).1.smul (u y), ?_⟩
  refine (hu.norm.mul_const C).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  simp only [norm_smul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hC y).2 (norm_nonneg _)

private theorem inner_int {X : Type} [MeasurableSpace X] {ν : Measure X}
    {f g : X → Space d} (hf : AEStronglyMeasurable f ν) {B : ℝ}
    (hb : ∀ᵐ x ∂ν, ‖f x‖ ≤ B) (hg : Integrable g ν) :
    Integrable (fun x => ⟪f x, g x⟫) ν := by
  refine (hg.norm.const_mul B).mono' (hf.inner hg.1) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private theorem pair_eq (hd : 3 ≤ d) (hμ : μ ≤ volume)
    {φ : Space d → Space d} (hm : AEStronglyMeasurable φ μ) {B : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B) {u : Space d → ℝ} (hu : Integrable u) :
    (∫ x, ⟪φ x, gradPotential u x⟫ ∂μ) =
      ∫ y, u y * ∫ x, ⟪φ x, gradKernel (x - y)⟫ ∂μ := by
  have hp := prod_int hd hμ hu
  have hb' : ∀ᵐ p : Space d × Space d ∂volume.prod μ, ‖φ p.2‖ ≤ B :=
    Measure.quasiMeasurePreserving_snd.ae hb
  have hi := inner_int hm.comp_snd hb' hp
  let a := fun y x => ⟪φ x, u y • gradKernel (x - y)⟫
  calc
    _ = ∫ x, ∫ y, a y x ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp.prod_left_ae] with x hx
      exact (integral_inner hx (φ x)).symm
    _ = ∫ y, ∫ x, a y x ∂μ ∂volume := (integral_integral_swap (f := a) hi).symm
    _ = _ := by simp only [a, real_inner_smul_right, integral_const_mul]

private theorem pair_tendsto (hd : 3 ≤ d) (hμ : μ ≤ volume)
    {φ : Space d → Space d} (hm : AEStronglyMeasurable φ μ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B) {u : ℕ → Space d → ℝ} {w : Space d → ℝ}
    (hu : ∀ n, Integrable (u n)) (hw : Integrable w) (hweak : WeakL1 u w) :
    Tendsto (fun n => ∫ x, ⟪φ x, gradPotential (u n) x⟫ ∂μ)
      atTop (𝓝 (∫ x, ⟪φ x, gradPotential w x⟫ ∂μ)) := by
  simp_rw [fun n => pair_eq hd hμ hm hb (hu n), pair_eq hd hμ hm hb hw]
  apply hweak
  · have ha : AEStronglyMeasurable
        (fun p : Space d × Space d => ⟪φ p.2, gradKernel (p.2 - p.1)⟫)
        (volume.prod μ) :=
      hm.comp_snd.inner (kernel_meas.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    exact ha.integral_prod_right'
  · obtain ⟨C, hC⟩ := kernel_sections hd hμ
    refine ⟨B * C, Eventually.of_forall fun y => ?_⟩
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi := inner_int hm hb (hC y).1
    calc
      _ ≤ ∫ x, B * ‖gradKernel (x - y)‖ ∂μ := by
        apply integral_mono_ae hi.norm ((hC y).1.norm.const_mul B)
        filter_upwards [hb] with x hx
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      _ ≤ B * C := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hC y).2 hB

/- 平方非负给出局部的能量下界，右侧无须假设有限。 -/
private theorem energy_bound (hd : 3 ≤ d) (hμ : μ ≤ volume)
    {φ : Space d → Space d} (hm : AEStronglyMeasurable φ μ) {B : ℝ}
    (hb : ∀ᵐ x ∂μ, ‖φ x‖ ≤ B) {u : Space d → ℝ} (hu : Integrable u) :
    ENNReal.ofReal (2 * (∫ x, ⟪φ x, gradPotential u x⟫ ∂μ) - ∫ x, ‖φ x‖ ^ 2 ∂μ) ≤
      F u := by
  have hi : Integrable (gradPotential u) μ := (prod_int hd hμ hu).integral_prod_right
  have ht := (inner_int hm hb hi).const_mul (2 : ℝ)
  have hsq : Integrable (fun x => ‖φ x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using
      inner_int hm hb ((integrable_const B).mono' hm hb)
  rw [← integral_const_mul, ← integral_sub ht hsq]
  let f := fun x => 2 * ⟪φ x, gradPotential u x⟫ - ‖φ x‖ ^ 2
  have hf : Integrable f μ := ht.sub hsq
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
      apply ENNReal.ofReal_le_of_le_toReal
      change (∫ x, f x ∂μ) ≤ _
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
      exact sub_le_self _ ENNReal.toReal_nonneg
    _ ≤ ∫⁻ x, ENNReal.ofReal (‖gradPotential u x‖ ^ 2) ∂μ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      have h := sq_nonneg ‖φ x - gradPotential u x‖
      rw [norm_sub_sq_real] at h
      dsimp [f]
      linarith
    _ ≤ F u := lintegral_mono' hμ le_rfl

private theorem local_energy_le (hd : 3 ≤ d) (hμ : μ ≤ volume)
    {u : ℕ → Space d → ℝ} {w : Space d → ℝ}
    (hu : ∀ n, Integrable (u n)) (hw : Integrable w) (hweak : WeakL1 u w)
    {L : ENNReal} (hl : Tendsto (fun n => F (u n)) atTop (𝓝 L))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, ‖gradPotential w x‖ ≤ B) :
    (∫⁻ x, ENNReal.ofReal (‖gradPotential w x‖ ^ 2) ∂μ) ≤ L := by
  have hm := (grad_meas hw).mono_measure hμ
  have hp := pair_tendsto hd hμ hm hB hb hu hw hweak
  have ht := ENNReal.tendsto_ofReal ((hp.const_mul 2).sub_const
    (∫ x, ‖gradPotential w x‖ ^ 2 ∂μ))
  have h := le_of_tendsto_of_tendsto' ht hl (fun n => energy_bound hd hμ hm hb (hu n))
  have hsq : Integrable (fun x => ‖gradPotential w x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using
      inner_int hm hb ((integrable_const B).mono' hm hb)
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun x => sq_nonneg _)]
  simpa only [real_inner_self_eq_norm_sq, two_mul, add_sub_cancel_right] using h

/- 在半径和梯度大小都受控的集合上取 φ = ∇Ψ[w]，再穷尽全空间。 -/
theorem energy_le (hd : 3 ≤ d) {u : ℕ → Space d → ℝ} {w : Space d → ℝ}
    (hu : ∀ n, Integrable (u n)) (hw : Integrable w) (hweak : WeakL1 u w)
    {L : ENNReal} (hl : Tendsto (fun n => F (u n)) atTop (𝓝 L)) : F w ≤ L := by
  have hm := grad_meas hw
  let g := hm.mk (gradPotential w)
  let s := fun n : ℕ => ball (0 : Space d) (n : ℝ) ∩ {x | ‖g x‖ ≤ (n : ℝ)}
  have hs : Monotone s := by
    intro n m hnm x hx
    have h : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact ⟨ball_subset_ball h hx.1, le_trans hx.2 h⟩
  have hall : (⋃ n, s n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ ‖g x‖)
    exact mem_iUnion.mpr ⟨n, mem_ball_zero_iff.mpr (lt_of_le_of_lt (le_max_left _ _) hn),
      le_trans (le_max_right _ _) hn.le⟩
  unfold F
  rw [← setLIntegral_univ, ← hall, setLIntegral_iUnion_of_directed _ hs.directed_le]
  refine iSup_le fun n => ?_
  have hfin : volume (s n) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top
  let _ : IsFiniteMeasure (volume.restrict (s n)) := isFiniteMeasure_restrict.mpr hfin.ne
  have hmeas : MeasurableSet (s n) :=
    measurableSet_ball.inter (measurableSet_le hm.stronglyMeasurable_mk.measurable.norm
      measurable_const)
  apply local_energy_le hd Measure.restrict_le_self hu hw hweak hl (Nat.cast_nonneg n)
  filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae hm.ae_eq_mk] with x hx hx'
  rw [hx']
  exact hx.2

end NewtonEnergy

theorem OMA.solution : type_of% @OMA.S_mo_171409_c2.main := by
  intro d hd M _ u w hu hw hweak hmin
  refine ⟨hw, fun v hv => ?_⟩
  exact (NewtonEnergy.energy_le hd (fun n => (hu n).1) hw.1 hweak hmin).trans
    (iInf_le (fun z : {z : Space d → ℝ // K M z} => F z.val) ⟨v, hv⟩)
