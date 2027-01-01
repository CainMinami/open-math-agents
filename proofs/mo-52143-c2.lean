import OMAStatements.S_mo_52143_c2

open MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace NNReal
open OMA.S_mo_52143_c2

namespace DiskSeries

noncomputable section

private lemma test_exists (d₁ d₂ : ℝ) (φ : Plane → ℝ) (h : IsTest φ) :
    ∃ z, Represents d₁ d₂ φ z := by
  have hu : MemLp φ 2 volume := h.1.continuous.memLp_of_hasCompactSupport h.2.1
  have hd (d : ℝ) (v : Plane) :
      MemLp (fun p => Real.sqrt d * fderiv ℝ φ p v) 2 volume := by
    have hc : Continuous (fun p => fderiv ℝ φ p v) :=
      (h.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport (h.2.1.fderiv_apply ℝ v)).const_mul _
  let hx := hd d₁ (1, 0)
  let hy := hd d₂ (0, 1)
  exact ⟨(WithLp.toLp 2 (hx.toLp _, hy.toLp _), hu.toLp _),
    hu.coeFn_toLp, hx.coeFn_toLp, hy.coeFn_toLp⟩

private def tests (d₁ d₂ : ℝ) : Submodule ℝ (Gradient × FieldL2) where
  carrier := {z | ∃ φ, IsTest φ ∧ Represents d₁ d₂ φ z}
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_, ?_, ?_⟩
    · exact Lp.coeFn_zero _ _ _
    · simp
      exact Lp.coeFn_zero ℝ 2 (volume : Measure Plane)
    · simp
      exact Lp.coeFn_zero ℝ 2 (volume : Measure Plane)
  add_mem' := by
    rintro z w ⟨φ, hφ, hu, hx, hy⟩ ⟨ψ, hψ, hv, hs, ht⟩
    refine ⟨φ + ψ, ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
      (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩, ?_, ?_, ?_⟩
    · exact (Lp.coeFn_add z.2 w.2).trans (hu.add hv)
    · refine (Lp.coeFn_add z.1.fst w.1.fst).trans ((hx.add hs).trans ?_)
      exact Filter.Eventually.of_forall fun p => by
        simp [fderiv_add (hφ.1.differentiable one_ne_zero p)
          (hψ.1.differentiable one_ne_zero p), mul_add]
    · refine (Lp.coeFn_add z.1.snd w.1.snd).trans ((hy.add ht).trans ?_)
      exact Filter.Eventually.of_forall fun p => by
        simp [fderiv_add (hφ.1.differentiable one_ne_zero p)
          (hψ.1.differentiable one_ne_zero p), mul_add]
  smul_mem' := by
    rintro c z ⟨φ, hφ, hu, hx, hy⟩
    refine ⟨c • φ, ⟨contDiff_const.smul hφ.1,
      HasCompactSupport.smul_left (f := fun _ => c) hφ.2.1,
      (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.2.2⟩, ?_, ?_, ?_⟩
    · exact (Lp.coeFn_smul c z.2).trans (hu.const_smul c)
    · refine (Lp.coeFn_smul c z.1.fst).trans ?_
      filter_upwards [hx] with p hp
      simp [hp, fderiv_const_smul (hφ.1.differentiable one_ne_zero p), mul_left_comm]
    · refine (Lp.coeFn_smul c z.1.snd).trans ?_
      filter_upwards [hy] with p hp
      simp [hp, fderiv_const_smul (hφ.1.differentiable one_ne_zero p), mul_left_comm]

private lemma norm_sq (u : FieldL2) (φ : Plane → ℝ) (he : u =ᵐ[volume] φ) :
    ‖u‖ ^ 2 = ∫ p, φ p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with p hp
  simp [hp, Real.norm_eq_abs]

private lemma pointwise (x y a b : ℝ) (h : a ≠ 0 → x ^ 2 + y ^ 2 < 1) :
    a ^ 2 ≤ 2 * (a * (x * b + a) + b * (x * a)) + 4 * (b ^ 2) := by
  by_cases ha : a = 0
  · subst a
    nlinarith [sq_nonneg b]
  have hx : x ^ 2 ≤ 1 := by nlinarith [h ha, sq_nonneg y]
  nlinarith only [sq_nonneg (a + 2*x*b), mul_le_mul_of_nonneg_right hx (sq_nonneg b)]

/- 对 φ 和 x₁φ 分部积分，用配方得到圆盘上的 Poincaré 估计。 -/
private lemma poincare (φ : Plane → ℝ) (h : IsTest φ) :
    (∫ p, φ p ^ 2) ≤ 4 * ∫ p, (fderiv ℝ φ p (1, 0)) ^ 2 := by
  let v : Plane := (1, 0)
  let ψ : Plane → ℝ := Prod.fst * φ
  have hψ : ContDiff ℝ 1 ψ := contDiff_fst.mul h.1
  have hc : HasCompactSupport ψ := h.2.1.mul_left
  have hder : Continuous (fun p => fderiv ℝ φ p v) :=
    (h.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hder' : Continuous (fun p => fderiv ℝ ψ p v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hA : Integrable (fun p => φ p * fderiv ℝ ψ p v) volume :=
    (h.1.continuous.mul hder').integrable_of_hasCompactSupport h.2.1.mul_right
  have hB : Integrable (fun p => fderiv ℝ φ p v * ψ p) volume :=
    (hder.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hC : Integrable (fun p => φ p * ψ p) volume :=
    (h.1.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hI := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ) (g := ψ) (v := v) hB hA hC
    (fun p _ => h.1.differentiable one_ne_zero p)
    (fun p _ => hψ.differentiable one_ne_zero p)
  have hD : Integrable (fun p => (fderiv ℝ φ p v) ^ 2) volume := by
    simp only [sq]
    exact (hder.mul hder).integrable_of_hasCompactSupport
      (h.2.1.fderiv_apply ℝ v).mul_right
  have hE : Integrable (fun p => φ p ^ 2) volume := by
    simp only [sq]
    exact (h.1.continuous.mul h.1.continuous).integrable_of_hasCompactSupport h.2.1.mul_right
  have hp (p : Plane) : fderiv ℝ ψ p v = p.1 * fderiv ℝ φ p v + φ p := by
    dsimp only [ψ]
    rw [fderiv_mul differentiableAt_fst (h.1.differentiable one_ne_zero p), fderiv_fst]
    simp [v]
  have hAB : Integrable (fun p => φ p * fderiv ℝ ψ p v + fderiv ℝ φ p v * ψ p) volume :=
    hA.add hB
  have hi := integral_mono hE ((hAB.const_mul 2).add (hD.const_mul 4))
    (by
      intro p
      simp only [Pi.add_apply, hp]
      exact pointwise p.1 p.2 (φ p) (fderiv ℝ φ p v)
        (fun hn => h.2.2 (subset_tsupport φ hn)))
  simp only [Pi.add_apply] at hi
  rw [integral_add (hAB.const_mul 2) (hD.const_mul 4),
    integral_const_mul, integral_const_mul, integral_add hA hB, hI, neg_add_cancel,
    mul_zero, zero_add] at hi
  exact hi

private lemma bound {d₁ d₂ : ℝ} (hd : 0 < d₁) (z : Gradient × FieldL2)
    (hz : z ∈ dirichlet d₁ d₂) :
    ‖z.2‖ ≤ (2 / Real.sqrt d₁) * ‖z.1‖ := by
  have hs := Real.sqrt_pos.2 hd
  have closed : IsClosed {y : Gradient × FieldL2 |
      ‖y.2‖ ≤ (2 / Real.sqrt d₁) * ‖y.1‖} :=
    isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm)
  refine closure_minimal (t := {y : Gradient × FieldL2 |
    ‖y.2‖ ≤ (2 / Real.sqrt d₁) * ‖y.1‖}) ?_ closed hz
  rintro y ⟨φ, hφ, hu, hx, _⟩
  change ‖y.2‖ ≤ (2 / Real.sqrt d₁) * ‖y.1‖
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (WithLp.norm_fst_le FieldL2 y.1) (by positivity : 0 ≤ 2 / Real.sqrt d₁))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, norm_sq _ _ hu, norm_sq _ _ hx]
  simp_rw [mul_pow (Real.sqrt d₁)]
  rw [integral_const_mul, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hs.ne']
  norm_num
  exact poincare φ hφ

/- 估计延伸到图的闭包，使第一投影成为到闭子空间的同构。 -/
private lemma graph {d₁ d₂ : ℝ} (hd : 0 < d₁) :
    ∃ (K : Submodule ℝ Gradient) (U : K →L[ℝ] FieldL2),
      IsClosed (K : Set Gradient) ∧
      ∀ z, z ∈ dirichlet d₁ d₂ ↔ ∃ g : K, z = (g.val, U g) := by
  let H := (tests d₁ d₂).topologicalClosure
  have : CompleteSpace H := (tests d₁ d₂).isClosed_topologicalClosure.completeSpace_coe
  let P := (ContinuousLinearMap.fst ℝ Gradient FieldL2).comp H.subtypeL
  let Q := (ContinuousLinearMap.snd ℝ Gradient FieldL2).comp H.subtypeL
  let C : ℝ≥0 := ⟨max 1 (2 / Real.sqrt d₁), by positivity⟩
  have ha : AntilipschitzWith C P := by
    apply P.antilipschitz_of_bound
    intro x
    change ‖x.val‖ ≤ max 1 (2 / Real.sqrt d₁) * ‖x.val.1‖
    rw [Prod.norm_def, max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
    exact max_le_max le_rfl (bound (d₂ := d₂) hd x.val x.property)
  have hc := ha.isClosed_range P.uniformContinuous
  let e : H ≃L[ℝ] P.range := ContinuousLinearMap.equivRange ha.injective hc
  let U : P.range →L[ℝ] FieldL2 := Q.comp e.symm.toContinuousLinearMap
  refine ⟨P.range, U, hc, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · let x : H := ⟨z, hz⟩
    refine ⟨e x, ?_⟩
    change z = (z.1, Q (e.symm (e x)))
    rw [e.symm_apply_apply]
    rfl
  · rintro ⟨g, rfl⟩
    have he : (e.symm g).val.1 = g.val := congrArg Subtype.val (e.apply_symm_apply g)
    rw [← he]
    exact (e.symm g).property

open scoped ENNReal in
private lemma countable_basis (K : Submodule ℝ Gradient) [CompleteSpace K] :
    ∃ ι : Type, Countable ι ∧ Nonempty (HilbertBasis ι ℝ K) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology FieldL2 := by infer_instance
  have : SecondCountableTopology Gradient := by infer_instance
  have : SecondCountableTopology K := by infer_instance
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ K
  refine ⟨s, ?_, ⟨b⟩⟩
  apply Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1/2))
    _ (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.inner_eq_zero hij]
  norm_num

private lemma inner_integral {a b : FieldL2} {φ ψ : Plane → ℝ}
    (ha : a =ᵐ[volume] φ) (hb : b =ᵐ[volume] ψ) :
    ⟪a, b⟫ = ∫ p, φ p * ψ p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hb] with p hp hq
  rw [Real.inner_apply, hp, hq]

private lemma smooth_partial {φ : Plane → ℝ} (h : ContDiff ℝ 2 φ) (e : Plane) :
    ContDiff ℝ 1 (fun p => fderiv ℝ φ p e) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma second_mem {φ : Plane → ℝ} (h : IsTest φ) (h₂ : ContDiff ℝ 2 φ)
    (d : ℝ) (e : Plane) :
    MemLp (fun p => d * secondPartial φ e p) 2 volume := by
  have hc : Continuous (secondPartial φ e) :=
    ((smooth_partial h₂ e).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (hc.memLp_of_hasCompactSupport
    ((h.2.1.fderiv_apply ℝ e).fderiv_apply ℝ e)).const_mul d

private lemma partial_ibp {φ ψ : Plane → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ)
    (h₂ : ContDiff ℝ 2 ψ) {d : ℝ} (hd : 0 < d) (e : Plane) {a b : FieldL2}
    (ha : a =ᵐ[volume] (fun p => Real.sqrt d * fderiv ℝ φ p e))
    (hb : b =ᵐ[volume] (fun p => Real.sqrt d * fderiv ℝ ψ p e)) :
    ⟪a, b⟫ = - ∫ p, φ p * (d * secondPartial ψ e p) := by
  let g : Plane → ℝ := fun p => fderiv ℝ ψ p e
  have hg : ContDiff ℝ 1 g := smooth_partial h₂ e
  have hA : Integrable (fun p => fderiv ℝ φ p e * g p) volume :=
    (((hφ.1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport (hψ.2.1.fderiv_apply ℝ e).mul_left
  have hB : Integrable (fun p => φ p * fderiv ℝ g p e) volume :=
    (hφ.1.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hφ.2.1.mul_right
  have hC : Integrable (fun p => φ p * g p) volume :=
    (hφ.1.continuous.mul hg.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_right
  have hI := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ) (g := g) (v := e) hA hB hC
    (fun p _ => hφ.1.differentiable one_ne_zero p)
    (fun p _ => hg.differentiable one_ne_zero p)
  have hprod (p : Plane) :
      Real.sqrt d * fderiv ℝ φ p e * (Real.sqrt d * fderiv ℝ ψ p e) =
      d * (fderiv ℝ φ p e * g p) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hd.le]
  rw [inner_integral ha hb]
  simp_rw [hprod, mul_left_comm (φ _) d, secondPartial]
  rw [integral_const_mul, integral_const_mul, hI, mul_neg, neg_neg]

/- 先在紧支测试函数上验证两个二阶项，再由内积的连续性延伸到整个闭包。 -/
private lemma distribution {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    {z : Gradient × FieldL2} {f : FieldL2} (hz : WeakSolution d₁ d₂ f z)
    (ψ : Plane → ℝ) (hψ : IsTest ψ) (hs : ContDiff ℝ 2 ψ) :
    (∫ p, z.2 p * scaledLaplacian d₁ d₂ ψ p) = ∫ p, f p * ψ p := by
  obtain ⟨v, hv⟩ := test_exists d₁ d₂ ψ hψ
  have hm₁ := second_mem hψ hs d₁ (1, 0)
  have hm₂ := second_mem hψ hs d₂ (0, 1)
  have hm : MemLp (scaledLaplacian d₁ d₂ ψ) 2 volume := hm₁.add hm₂
  let L := hm.toLp _
  have hc : IsClosed {y : Gradient × FieldL2 | ⟪y.1, v.1⟫ = -⟪y.2, L⟫} :=
    isClosed_eq (continuous_fst.inner continuous_const)
      (continuous_snd.inner continuous_const).neg
  have he : ⟪z.1, v.1⟫ = -⟪z.2, L⟫ := by
    refine closure_minimal (t := {y : Gradient × FieldL2 |
      ⟪y.1, v.1⟫ = -⟪y.2, L⟫}) ?_ hc hz.1
    rintro y ⟨φ, hφ, hu, hx, hy⟩
    have hu' : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
    have hi₁ : Integrable (fun p => φ p * (d₁ * secondPartial ψ (1, 0) p)) volume :=
      hu'.integrable_mul hm₁
    have hi₂ : Integrable (fun p => φ p * (d₂ * secondPartial ψ (0, 1) p)) volume :=
      hu'.integrable_mul hm₂
    change ⟪y.1.fst, v.1.fst⟫ + ⟪y.1.snd, v.1.snd⟫ = -⟪y.2, L⟫
    rw [partial_ibp hφ hψ hs h₁ _ hx hv.2.1, partial_ibp hφ hψ hs h₂ _ hy hv.2.2,
      inner_integral hu hm.coeFn_toLp]
    simp only [scaledLaplacian, mul_add]
    rw [integral_add hi₁ hi₂]
    ring
  have hw := hz.2 v (subset_closure ⟨ψ, hψ, hv⟩)
  have heq := neg_injective (he.symm.trans hw)
  rw [inner_integral (Filter.EventuallyEq.refl _ _) hm.coeFn_toLp,
    inner_integral (Filter.EventuallyEq.refl _ _) hv.1] at heq
  exact heq

private lemma series {d₁ d₂ : ℝ} (K : Submodule ℝ Gradient) [CompleteSpace K]
    (U : K →L[ℝ] FieldL2)
    (hg : ∀ z, z ∈ dirichlet d₁ d₂ ↔ ∃ g : K, z = (g.val, U g))
    {ι : Type} (b : HilbertBasis ι ℝ K) (f : FieldL2) :
    ∃ w : K,
      HasSum (fun i => (-⟪f, U (b i)⟫) • b i) w ∧
      HasSum (fun i => (-⟪f, U (b i)⟫) • U (b i)) (U w) ∧
      ∀ z, WeakSolution d₁ d₂ f z ↔ z = (w.val, U w) := by
  let F : K →L[ℝ] ℝ := -((toDual ℝ FieldL2 f).comp U)
  let w := (toDual ℝ K).symm F
  have hw (v : K) : ⟪w, v⟫ = -⟪f, U v⟫ :=
    toDual_symm_apply
  have hc (i : ι) : b.repr w i = -⟪f, U (b i)⟫ := by
    rw [b.repr_apply_apply, real_inner_comm, hw]
  have hsum := b.hasSum_repr w
  simp only [hc] at hsum
  refine ⟨w, hsum, ?_, fun z => ⟨?_, ?_⟩⟩
  · simpa only [map_smul] using U.hasSum hsum
  · rintro ⟨hz, htest⟩
    obtain ⟨g, rfl⟩ := (hg z).mp hz
    have he : g = w := by
      apply ext_inner_right ℝ
      intro v
      rw [hw]
      exact htest (v.val, U v) ((hg _).mpr ⟨v, rfl⟩)
    rw [he]
  · rintro rfl
    refine ⟨(hg _).mpr ⟨w, rfl⟩, fun v hv => ?_⟩
    obtain ⟨g, rfl⟩ := (hg v).mp hv
    exact hw g

end

end DiskSeries

open DiskSeries

theorem OMA.solution : type_of% @OMA.S_mo_52143_c2.main := by
  intro d₁ d₂ hd₁ hd₂
  obtain ⟨K, U, hK, hg⟩ := graph (d₂ := d₂) hd₁
  have : CompleteSpace K := hK.completeSpace_coe
  refine ⟨test_exists d₁ d₂, K, U, hg, countable_basis K, fun _ b f => ?_⟩
  obtain ⟨w, hw, hu, he⟩ := series K U hg b f
  exact ⟨w, hw, hu, he, distribution hd₁ hd₂ ((he _).mpr rfl)⟩
