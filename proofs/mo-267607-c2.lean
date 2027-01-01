import OMAStatements.S_mo_267607_c2
import Mathlib

namespace Quartic267607

open OMA.S_mo_267607_c2 MeasureTheory Laplacian

/-- The derivative in direction `v`. -/
noncomputable def D (v : Plane) (φ : Plane → ℝ) : Plane → ℝ := fun x => fderiv ℝ φ x v

lemma D_test {φ : Plane → ℝ} (h : IsTest φ) (v : Plane) : IsTest (D v φ) :=
  ⟨(h.1.fderiv_right (by simp)).clm_apply contDiff_const, h.2.fderiv_apply ℝ v⟩

lemma cont {φ : Plane → ℝ} (h : IsTest φ) : Continuous φ := h.1.continuous

lemma integ {φ : Plane → ℝ} (h : IsTest φ) {g : Plane → ℝ} (hg : Continuous g) :
    Integrable fun x => g x * φ x :=
  (hg.mul (cont h)).integrable_of_hasCompactSupport h.2.mul_left

/-- The standard basis. -/
noncomputable def b (i : Fin 2) : Plane := EuclideanSpace.basisFun (Fin 2) ℝ i

lemma D_D {φ : Plane → ℝ} (h : IsTest φ) (v x : Plane) : D v (D v φ) x = fderiv ℝ (fderiv ℝ φ) x v v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (h.1.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp) x
  have h2 := (h1.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ φ y v) x v = _
  rw [h2]
  simp

lemma lap_eq {φ : Plane → ℝ} (h : IsTest φ) (x : Plane) :
    (Δ φ) x = D (b 0) (D (b 0) φ) x + D (b 1) (D (b 1) φ) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, D_D h]
  rfl

lemma parts {φ ψ : Plane → ℝ} (h : IsTest φ) (h' : IsTest ψ) (v : Plane) :
    ∫ x, D v φ x * ψ x = -∫ x, D v ψ x * φ x := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ψ) (g := φ) (v := v)
    (integ h (cont (D_test h' v))) (integ (D_test h v) (cont h')) (integ h (cont h'))
    (fun x _ => h'.1.differentiable (by simp) x) (fun x _ => h.1.differentiable (by simp) x)
  change _ = -∫ x, fderiv ℝ ψ x v * φ x
  rw [← this]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

lemma energy {V φ ψ : Plane → ℝ} (hV : Continuous V) (h : IsTest φ) (h' : IsTest ψ) :
    ip (H V φ) ψ = (∫ x, D (b 0) φ x * D (b 0) ψ x) + (∫ x, D (b 1) φ x * D (b 1) ψ x) +
      ∫ x, V x * φ x * ψ x := by
  have e : ∀ x, H V φ x * ψ x = -(D (b 0) (D (b 0) φ) x * ψ x) + -(D (b 1) (D (b 1) φ) x * ψ x) +
      V x * φ x * ψ x := by
    intro x; rw [H, lap_eq h]; ring
  have i0 := integ h' (cont (D_test (D_test h (b 0)) (b 0)))
  have i1 := integ h' (cont (D_test (D_test h (b 1)) (b 1)))
  have i2 : Integrable fun x => V x * φ x * ψ x := integ h' (hV.mul (cont h))
  have j0 : Integrable fun x => -(D (b 0) (D (b 0) φ) x * ψ x) := i0.neg
  have j1 : Integrable fun x => -(D (b 1) (D (b 1) φ) x * ψ x) := i1.neg
  have j : Integrable fun x => -(D (b 0) (D (b 0) φ) x * ψ x) + -(D (b 1) (D (b 1) φ) x * ψ x) := j0.add j1
  unfold ip
  simp only [e]
  rw [integral_add j i2, integral_add j0 j1, integral_neg, integral_neg,
    parts (D_test h _) h', parts (D_test h _) h', neg_neg, neg_neg]
  congr 2 <;> exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

lemma symm {V φ ψ : Plane → ℝ} (hV : Continuous V) (h : IsTest φ) (h' : IsTest ψ) :
    ip (H V φ) ψ = ip φ (H V ψ) := by
  have : ip φ (H V ψ) = ip (H V ψ) φ := integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  rw [this, energy hV h h', energy hV h' h]
  congr 1
  · congr 1 <;> exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

lemma nonneg {V φ : Plane → ℝ} (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) (h : IsTest φ) : 0 ≤ ip (H V φ) φ := by
  rw [energy hV h h]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact integral_nonneg fun x => mul_self_nonneg _
  · exact integral_nonneg fun x => mul_self_nonneg _
  · exact integral_nonneg fun x => by
      have := mul_nonneg (h0 x) (mul_self_nonneg (φ x))
      simpa [mul_assoc] using this

/-- Spread `φ` out by the factor `t`. -/
noncomputable def dil (t : ℝ) (φ : Plane → ℝ) : Plane → ℝ := fun x => φ (t⁻¹ • x)

lemma dil_test {φ : Plane → ℝ} (h : IsTest φ) {t : ℝ} (ht : 0 < t) : IsTest (dil t φ) :=
  ⟨h.1.comp (contDiff_const_smul _), h.2.comp_homeomorph (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne'))⟩

lemma D_dil {φ : Plane → ℝ} (h : IsTest φ) (t : ℝ) (v x : Plane) : D v (dil t φ) x = t⁻¹ * D v φ (t⁻¹ • x) := by
  have h1 : HasFDerivAt (fun x : Plane => t⁻¹ • x) (t⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).const_smul t⁻¹
  have h2 : HasFDerivAt φ (fderiv ℝ φ (t⁻¹ • x)) (t⁻¹ • x) :=
    (h.1.differentiable (by simp) _).hasFDerivAt
  have h3 := (h2.comp x h1).fderiv
  change fderiv ℝ (φ ∘ fun x => t⁻¹ • x) x v = _
  rw [h3]
  simp [D]

lemma int_dil (g : Plane → ℝ) {t : ℝ} (ht : 0 < t) : ∫ x, g (t⁻¹ • x) = t ^ 2 * ∫ x, g x := by
  rw [Measure.integral_comp_inv_smul]
  simp [abs_of_pos ht]

lemma not_below {V : Plane → ℝ} (hV : Continuous V) (hom : ∀ (t : ℝ) (x : Plane), V (t • x) = t ^ 4 * V x)
    {p : Plane} (hp : V p < 0) : ¬ BoundedBelow V := by
  rintro ⟨m, hm⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hV continuous_const) p hp
  let f : ContDiffBump p := ⟨r / 2, r, by positivity, by linarith⟩
  have hf : IsTest f := ⟨f.contDiff, f.hasCompactSupport⟩
  set A : ℝ := ∫ x, V x * f x * f x with hA
  set G : ℝ := (∫ x, D (b 0) f x * D (b 0) f x) + ∫ x, D (b 1) f x * D (b 1) f x with hG
  set B : ℝ := ∫ x, f x * f x with hB
  have hneg : A < 0 := by
    have h1 : 0 < ∫ x, -(V x * f x * f x) := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p)
        ((hV.mul f.continuous).mul f.continuous).neg (f.hasCompactSupport.mul_left).neg ?_ ?_
      · intro x
        by_cases hx : x ∈ Metric.ball p r
        · have h2 : V x < 0 := hball hx
          have := mul_nonneg (neg_nonneg.2 h2.le) (mul_self_nonneg (f x))
          simp only [Pi.zero_apply]; linarith
        · have : f x = 0 := f.zero_of_le_dist (by simpa [dist_comm] using hx)
          simp [this]
      · have : f p = 1 := f.one_of_mem_closedBall (by simp; positivity)
        simp [this, hp.ne]
    rw [integral_neg] at h1
    linarith
  have hB0 : 0 ≤ B := integral_nonneg fun x => mul_self_nonneg _
  have hG0 : 0 ≤ G := add_nonneg (integral_nonneg fun x => mul_self_nonneg _) (integral_nonneg fun x => mul_self_nonneg _)
  have key : ∀ t : ℝ, 0 < t → m * (t ^ 2 * B) ≤ G + t ^ 6 * A := by
    intro t ht
    have h1 := hm _ (dil_test hf ht)
    rw [energy hV (dil_test hf ht) (dil_test hf ht)] at h1
    have e1 : ip (dil t f) (dil t f) = t ^ 2 * B := int_dil (fun x => f x * f x) ht
    have e2 : ∀ v, ∫ x, D v (dil t f) x * D v (dil t f) x = ∫ x, D v f x * D v f x := by
      intro v
      have : ∀ x, D v (dil t f) x * D v (dil t f) x = (t⁻¹) ^ 2 * (fun y => D v f y * D v f y) (t⁻¹ • x) := by
        intro x; rw [D_dil hf]; ring
      simp only [this]
      rw [integral_const_mul, int_dil (fun y => D v f y * D v f y) ht]
      field_simp
    have e3 : ∫ x, V x * dil t f x * dil t f x = t ^ 6 * A := by
      have : ∀ x, V x * dil t f x * dil t f x = t ^ 4 * (fun y => V y * f y * f y) (t⁻¹ • x) := by
        intro x
        have hx : V x = t ^ 4 * V (t⁻¹ • x) := by
          rw [← hom, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
        rw [dil, hx]; ring
      simp only [this]
      rw [integral_const_mul, int_dil (fun y => V y * f y * f y) ht]
      ring
    rw [e1, e2, e2, e3] at h1
    exact h1
  set K : ℝ := G + |m| * B with hK
  have hK0 : 0 ≤ K := add_nonneg hG0 (mul_nonneg (abs_nonneg _) hB0)
  set t : ℝ := 1 + (K + 1) / (-A) with ht
  have hA' : 0 < -A := by linarith
  have ht1 : 1 ≤ t := by
    have : 0 ≤ (K + 1) / (-A) := by positivity
    linarith
  have h1 := key t (by linarith)
  have h2 : -(|m| * B) * t ^ 2 ≤ m * (t ^ 2 * B) := by
    have : -|m| * (t ^ 2 * B) ≤ m * (t ^ 2 * B) :=
      mul_le_mul_of_nonneg_right (neg_abs_le m) (by positivity)
    linarith
  have h3 : (-A) * t = -A + (K + 1) := by
    rw [ht, mul_add, mul_one, mul_div_cancel₀ _ hA'.ne']
  have h4 : t ≤ t ^ 4 := le_self_pow₀ ht1 (by norm_num)
  have h5 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  have h6 : (-A) * t ^ 6 ≤ K * t ^ 2 := by
    have : G ≤ G * t ^ 2 := le_mul_of_one_le_right hG0 h5
    have e : K * t ^ 2 = G * t ^ 2 + |m| * B * t ^ 2 := by rw [hK]; ring
    linarith
  have h7 : (-A) * t ^ 4 ≤ K := by
    have e : (-A) * t ^ 6 = ((-A) * t ^ 4) * t ^ 2 := by ring
    rw [e] at h6
    exact le_of_mul_le_mul_right h6 (by positivity)
  have h8 : (-A) * t ≤ (-A) * t ^ 4 := mul_le_mul_of_nonneg_left h4 hA'.le
  linarith

lemma below_iff {V : Plane → ℝ} (hV : Continuous V) (hom : ∀ (t : ℝ) (x : Plane), V (t • x) = t ^ 4 * V x) :
    BoundedBelow V ↔ ∀ x, 0 ≤ V x := by
  constructor
  · intro h p
    by_contra hp
    exact not_below hV hom (not_le.1 hp) h
  · intro h
    exact ⟨0, fun φ hφ => by rw [zero_mul]; exact nonneg hV h hφ⟩

lemma quartic_cont (lam : ℝ) : Continuous (quartic lam) := by unfold quartic; fun_prop

lemma quartic_nonneg (lam : ℝ) : (∀ x, 0 ≤ quartic lam x) ↔ lam ≤ 2 := by
  constructor
  · intro h
    have := h (WithLp.toLp 2 ![1, 1])
    simp [quartic] at this
    linarith
  · intro h x
    have : quartic lam x = (x 0 ^ 2 - x 1 ^ 2) ^ 2 + (2 - lam) * (x 0 ^ 2 * x 1 ^ 2) := by
      unfold quartic; ring
    rw [this]
    have : 0 ≤ 2 - lam := by linarith
    positivity

end Quartic267607

open Quartic267607 OMA.S_mo_267607_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_267607_c2.main := by
  refine ⟨fun V hV hom => ⟨fun φ ψ h h' => symm hV h h', below_iff hV hom⟩, fun lam => ⟨?_, fun h φ hφ => ?_⟩⟩
  · rw [below_iff (quartic_cont lam) (fun t x => by simp [quartic]; ring), quartic_nonneg]
  · exact nonneg (quartic_cont lam) ((quartic_nonneg lam).2 h) hφ
