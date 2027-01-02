import OMAStatements.S_mo_219412_c2
import Mathlib

namespace NeuSq
open Set MeasureTheory OMA.S_mo_219412_c2
open scoped NNReal

noncomputable def U (x : ℝ) : ℝ := 2 / 3 * (x * √x) - 2 / 5 * (x ^ 2 * √x)
noncomputable def U1 (x : ℝ) : ℝ := √x * (1 - x)
noncomputable def U2 (x : ℝ) : ℝ := (1 - 3 * x) * (1 / (2 * √x))
noncomputable def A (x : ℝ) : ℝ := (1 - 3 * x) / (2 * x * (1 - x))

lemma contU : Continuous U := by unfold U; fun_prop
lemma contU1 : Continuous U1 := by unfold U1; fun_prop

lemma derU {x : ℝ} (hx : 0 < x) : HasDerivAt U (U1 x) x := by
  have hs := Real.hasDerivAt_sqrt hx.ne'
  have h := (((hasDerivAt_id x).mul hs).const_mul (2 / 3)).sub
    (((hasDerivAt_pow 2 x).mul hs).const_mul (2 / 5))
  refine h.congr_deriv ?_
  have h0 : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h1 : √x ^ 2 = x := Real.sq_sqrt hx.le
  simp only [U1, id]
  field_simp
  push_cast
  generalize √x = s at *
  subst h1
  ring

lemma derU1 {x : ℝ} (hx : 0 < x) : HasDerivAt U1 (U2 x) x := by
  have hs := Real.hasDerivAt_sqrt hx.ne'
  have h := hs.mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  refine h.congr_deriv ?_
  have h0 : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h1 : √x ^ 2 = x := Real.sq_sqrt hx.le
  simp only [U2, id, Pi.sub_apply]
  field_simp
  generalize √x = s at *
  subst h1
  ring

lemma A_mul {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : A x * U1 x = U2 x := by
  have h0 : √x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  have h1 : √x ^ 2 = x := Real.sq_sqrt hx.1.le
  have h2 : 1 - x ≠ 0 := by linarith [hx.2]
  have h3 : x ≠ 0 := hx.1.ne'
  unfold A U1 U2
  field_simp
  rw [h1]
  ring

lemma intU2 : IntegrableOn U2 (Ioo 0 1) := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable U2 volume 0 1 := by
    have h3 := (h.const_mul (1 / 2)).continuousOn_mul
      (g := fun x : ℝ => 1 - 3 * x) (by fun_prop)
    refine h3.congr ?_
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    simp only [U2, Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow]
    field_simp
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h2).mono_set
    Ioo_subset_Ioc_self

lemma sq_meas : (volume : Measure (ℝ × ℝ)).restrict square
    = (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [Measure.prod_restrict]; rfl

lemma dx_cont {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ 1 φ) : Continuous (dx φ) := by
  have : dx φ = fun p => fderiv ℝ φ p (1, 0) := by
    ext p
    have h1 := (h.differentiable one_ne_zero (p.1, p.2)).hasFDerivAt
    exact (h1.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  rw [this]
  exact (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma dy_cont {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ 1 φ) : Continuous (dy φ) := by
  have : dy φ = fun p => fderiv ℝ φ p (0, 1) := by
    ext p
    have h1 := (h.differentiable one_ne_zero (p.1, p.2)).hasFDerivAt
    exact (h1.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  rw [this]
  exact (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma int_cont {g : ℝ × ℝ → ℝ} (h : Continuous g) : IntegrableOn g square :=
  (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

lemma int_mul {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) {φ : ℝ × ℝ → ℝ} (h : Continuous φ) :
    IntegrableOn (fun p => g p.1 * φ p) square := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn h.continuousOn
  have h1 : Integrable (fun p : ℝ × ℝ => g p.1) (volume.restrict square) := by
    rw [sq_meas]; exact Integrable.comp_fst hg _
  refine h1.mul_bdd (c := C) h.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr (.of_forall fun p hp => ?_)
  exact hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

lemma parts_x {G g : ℝ → ℝ} (hG : Continuous G) (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (g x) x)
    (hg : IntegrableOn g (Ioo 0 1)) {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ 1 φ)
    (h0 : ∀ y, G 0 * φ (0, y) = 0) (h1 : ∀ y, G 1 * φ (1, y) = 0) :
    ∫ p in square, G p.1 * dx φ p + g p.1 * φ p = 0 := by
  have hi : IntegrableOn (fun p => G p.1 * dx φ p + g p.1 * φ p) square :=
    (int_cont ((hG.comp continuous_fst).mul (dx_cont h))).add (int_mul hg h.continuous)
  unfold IntegrableOn at hi
  rw [sq_meas] at hi ⊢
  rw [integral_prod_symm _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hi.prod_left_ae] with y hy
  have hy' : IntervalIntegrable (fun x => G x * dx φ (x, y) + g x * φ (x, y)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hy
  have hsl : ContDiff ℝ 1 (fun x : ℝ => φ (x, y)) := h.comp (contDiff_id.prodMk contDiff_const)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun x => G x * φ (x, y)) (hG.mul hsl.continuous).continuousOn
    (f' := fun x => G x * dx φ (x, y) + g x * φ (x, y)) (fun x hx => by
      have h2 := (hd x hx).mul (hsl.differentiable one_ne_zero x).hasDerivAt
      refine h2.congr_deriv ?_
      simp only [dx]; ring) hy'
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h0, h1] at this
  simpa using this

lemma parts_y {G : ℝ → ℝ} (hG : Continuous G) {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ 1 φ)
    (h0 : ∀ x, φ (x, 0) = 0) (h1 : ∀ x, φ (x, 1) = 0) :
    ∫ p in square, G p.1 * dy φ p = 0 := by
  have hi : IntegrableOn (fun p => G p.1 * dy φ p) square :=
    int_cont ((hG.comp continuous_fst).mul (dy_cont h))
  unfold IntegrableOn at hi
  rw [sq_meas] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  have hsl : ContDiff ℝ 1 (fun y : ℝ => φ (x, y)) := h.comp (contDiff_const.prodMk contDiff_id)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun y => φ (x, y)) (f' := fun y => dy φ (x, y))
    (fun y _ => (hsl.differentiable one_ne_zero y).hasDerivAt)
    (((dy_cont h).comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h0, h1] at this
  simp only [Pi.zero_apply]
  rw [integral_const_mul, this]; simp

lemma memLp_cont {g : ℝ × ℝ → ℝ} (h : Continuous g) : MemLp g 2 (volume.restrict square) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn h.continuousOn
  have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict square) := by
    rw [sq_meas]; infer_instance
  refine MemLp.of_bound h.aestronglyMeasurable C ?_
  refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr (.of_forall fun p hp => ?_)
  exact hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

lemma weak : WeakGradient (fun p => U p.1) (fun p => U1 p.1) (fun _ => 0) := by
  refine ⟨memLp_cont (contU.comp continuous_fst), memLp_cont (contU1.comp continuous_fst),
    memLp_cont continuous_const, fun φ h _ hs => ?_⟩
  have hz : ∀ p, p ∉ square → φ p = 0 := fun p hp => by
    by_contra hne
    exact hp (hs (subset_tsupport _ hne))
  refine ⟨parts_x contU (fun x hx => derU hx.1)
    ((contU1.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) h
    (fun y => by rw [hz _ (by simp [square]), mul_zero])
    (fun y => by rw [hz _ (by simp [square]), mul_zero]), ?_⟩
  simp only [zero_mul, add_zero]
  exact parts_y contU h (fun x => hz _ (by simp [square])) (fun x => hz _ (by simp [square]))

lemma sol : NeumannSolution A (fun _ => 0) (fun p => U p.1) (fun p => U p.1) := by
  have hm : MeasurableSet square := measurableSet_Ioo.prod measurableSet_Ioo
  refine ⟨_, _, weak, ?_, fun φ h => ?_⟩
  · refine (int_mul intU2 (φ := fun _ => 1) continuous_const).congr_fun (fun p hp => ?_) hm
    simp [A_mul hp.1]
  · refine Eq.trans ?_ (parts_x contU1 (fun x hx => derU1 hx.1) intU2 h (fun y => by simp [U1])
      (fun y => by simp [U1]))
    refine setIntegral_congr_fun hm fun p hp => ?_
    simp [A_mul hp.1]

lemma hol (α : ℝ≥0) (h1 : α ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun p : ℝ × ℝ => U p.1) square := by
  have hL : LipschitzOnWith 1 U (Ioo 0 1) := by
    refine (convex_Ioo 0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := U1) (fun x hx => (derU hx.1).hasDerivWithinAt) fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one, U1, abs_le]
    have := Real.sqrt_nonneg x
    have : √x ≤ 1 := Real.sqrt_le_one.mpr hx.2.le
    constructor <;> nlinarith [hx.1, hx.2]
  refine ⟨1, fun p hp q hq => ?_⟩
  have h2 : edist (U p.1) (U q.1) ≤ edist p.1 q.1 := by simpa using hL hp.1 hq.1
  have h3 : edist p.1 q.1 ≤ edist p q := by rw [Prod.edist_eq]; exact le_max_left _ _
  have h4 : edist p q ≤ 1 := by
    rw [edist_dist, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hq
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith
  rw [ENNReal.coe_one, one_mul]
  refine (h2.trans h3).trans ?_
  calc edist p q = edist p q ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
    _ ≤ edist p q ^ (α : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge h4 (by exact_mod_cast h1)

lemma not_reg (v : ℝ × ℝ → ℝ) (hv : v =ᵐ[volume.restrict square] fun p => U p.1) :
    ¬ ContDiffOn ℝ 2 v closedSquare := by
  intro hc
  have hsub : square ⊆ closedSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have heq : EqOn v (fun p => U p.1) square :=
    Measure.eqOn_open_of_ae_eq hv (isOpen_Ioo.prod isOpen_Ioo) (hc.continuousOn.mono hsub)
      (contU.comp continuous_fst).continuousOn
  have hg : ContDiffOn ℝ 2 (fun x : ℝ => v (x, 1 / 2)) (Icc 0 1) :=
    hc.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx => ⟨hx, by constructor <;> norm_num⟩)
  have hd : ContDiffOn ℝ 1 (derivWithin (fun x : ℝ => v (x, 1 / 2)) (Icc 0 1)) (Icc 0 1) :=
    hg.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  obtain ⟨K, hK⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  have hval : ∀ x ∈ Ioo (0 : ℝ) 1, derivWithin (fun x : ℝ => v (x, 1 / 2)) (Icc 0 1) x = U1 x := by
    intro x hx
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    refine HasDerivAt.deriv ((derU hx.1).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact heq (show (z, (1 / 2 : ℝ)) ∈ square from ⟨hz, by constructor <;> norm_num⟩)
  have hKn : (0 : ℝ) ≤ K := K.2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (2 * K + 3) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s * (2 * K + 3) = 1 := by rw [hs]; field_simp
  have hs2 : s ≤ 1 / 3 := by nlinarith
  have m1 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have m2 : (s / 2) ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have h := hK.dist_le_mul _ (Ioo_subset_Icc_self m1) _ (Ioo_subset_Icc_self m2)
  rw [hval _ m1, hval _ m2, Real.dist_eq, Real.dist_eq, U1, U1, Real.sqrt_sq hs0.le,
    Real.sqrt_sq (by positivity), abs_of_nonneg (by nlinarith : 0 ≤ s ^ 2 - (s / 2) ^ 2)] at h
  have h' := (le_abs_self _).trans h
  have h5 : s * (1 / 2 - 7 / 8 * s ^ 2) ≤ s * (3 / 4 * K * s) := by nlinarith
  have h6 := le_of_mul_le_mul_left h5 hs0
  nlinarith

end NeuSq

open NeuSq in
theorem OMA.solution : type_of% @OMA.S_mo_219412_c2.main := by
  refine ⟨A, fun _ => 0, fun p => U p.1, fun p => U p.1, fun n => ?_, fun n => contDiffOn_const,
    fun α _ h => hol α h, sol, not_reg⟩
  unfold A
  refine ContDiffOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
  have h1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  have h2 : x ≠ 0 := hx.1.ne'
  positivity
