import OMAStatements.S_mo_313235_c2

open OMA.S_mo_313235_c2 Metric Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Excision

variable {d k : ℕ}

open MeasureTheory Manifold
open scoped ENNReal NNReal

set_option maxHeartbeats 320000 in
/-- 在嵌入像附近找一对局部坐标，逆关系只需在像上成立。 -/
private theorem coordinates {n : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (E n) M]
    {e : M → E d} (he : IsSmoothEmbedding 𝓘(ℝ, E n) 𝓘(ℝ, E d) ∞ e) (p : M) :
    ∃ (φ : E d → E n) (ψ : E n → E d), ContDiffAt ℝ 1 φ (e p) ∧
      ContDiffAt ℝ 1 ψ (φ (e p)) ∧
      ∀ᶠ y in 𝓝 (e p), y ∈ Set.range e → ψ (φ y) = y := by
  let h := he.isImmersion.isImmersionAt p
  let φ : E d → E n := fun y => (h.equiv.symm (h.codChart y)).1
  let ψ := e ∘ h.domChart.symm
  have hφ : ContDiffAt ℝ ∞ φ (e p) := by
    have hc := contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source)
    exact (h.equiv.symm.contDiff.contDiffAt.comp _ hc).fst
  have hcoord (x : M) (hx : x ∈ h.domChart.source) : φ (e x) = h.domChart x := by
    have hmem : h.domChart x ∈ (h.domChart.extend 𝓘(ℝ, E n)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨h.domChart.map_source hx, h.domChart x, rfl⟩
    have hi := h.writtenInCharts hmem
    change h.codChart (e (h.domChart.symm (h.domChart x))) = h.equiv (h.domChart x, 0) at hi
    rw [h.domChart.left_inv hx] at hi
    unfold φ
    rw [hi, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨φ,ψ,hφ.of_le (by simp),?_,?_⟩
  · rw [hcoord p h.mem_domChart_source]
    have hc := contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
      (h.domChart.map_source h.mem_domChart_source)
    exact (contMDiffAt_iff_contDiffAt.mp
      ((he.isImmersion.contMDiff _).comp _ hc)).of_le (by simp)
  · have hi : ∀ᶠ x in 𝓝 p, ψ (φ (e x)) = e x := by
      filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with x hx
      rw [hcoord x hx]
      exact congrArg e (h.domChart.left_inv hx)
    rw [he.isEmbedding.isInducing.nhds_eq_comap p, eventually_comap] at hi
    filter_upwards [hi] with y hy
    rintro ⟨x,rfl⟩
    exact hy x rfl

/-- 小球内的面积上界，在二维给出临界的二次增长。 -/
private theorem growth {n : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (E n) M]
    {e : M → E d} (he : IsSmoothEmbedding 𝓘(ℝ, E n) 𝓘(ℝ, E d) ∞ e) (p : M)
    (hn : 2 ≤ n) :
    ∃ C > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ R →
      let m := μH[(n : ℝ)] (closedBall (e p) r ∩ Set.range e)
      m ≠ ⊤ ∧ m.toReal ≤ C * r^2 := by
  obtain ⟨φ,ψ,hφ,hψ,hinv⟩ := coordinates he p
  obtain ⟨K,s,hs,hK⟩ := hφ.exists_lipschitzOnWith
  obtain ⟨L,t,ht,hL⟩ := hψ.exists_lipschitzOnWith
  have hg : ∀ᶠ y in 𝓝 (e p), y ∈ s ∧ φ y ∈ t ∧ (y ∈ Set.range e → ψ (φ y) = y) :=
    (eventually_mem_set.mpr hs).and
      ((eventually_mem_set.mpr (hφ.continuousAt.preimage_mem_nhds ht)).and hinv)
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hg
  let μ : Measure (E n) := μH[(n : ℝ)]
  have hdim : Module.finrank ℝ (E n) = n := by simp [E]
  let _ : μ.IsAddHaarMeasure := by
    unfold μ
    simpa only [hdim] using
      (inferInstance : (μH[(Module.finrank ℝ (E n) : ℝ)] : Measure (E n)).IsAddHaarMeasure)
  let D := (L : ℝ)^n * (K : ℝ)^n * (μ (ball 0 1)).toReal
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D+1,by positivity,R,hR,fun r hr hr1 hrR => ?_⟩
  let B := closedBall (φ (e p)) (K*r)
  have hs0 := mem_of_mem_nhds hs
  have hcover : closedBall (e p) r ∩ Set.range e ⊆ ψ '' (B ∩ t) := by
    rintro y ⟨hy,hey⟩
    obtain ⟨hys,hyt,hyi⟩ := hsub (closedBall_subset_closedBall hrR hy)
    refine ⟨φ y,⟨?_,hyt⟩,hyi hey⟩
    exact (hK.dist_le_mul y hys (e p) hs0).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) K.coe_nonneg)
  have hm : μH[(n : ℝ)] (closedBall (e p) r ∩ Set.range e) ≤ (L : ℝ≥0∞)^n * μ B := by
    apply (measure_mono hcover).trans
    have hi := (hL.mono (Set.inter_subset_right (s := B))).hausdorffMeasure_image_le
      (by positivity : 0 ≤ (n : ℝ))
    rw [ENNReal.rpow_natCast] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) (by positivity))
  have hfin : (L : ℝ≥0∞)^n * μ B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne
      (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨ne_top_of_le_ne_top hfin hm,(ENNReal.toReal_mono hfin hm).trans ?_⟩
  unfold B
  rw [Measure.addHaar_closedBall μ _ (by positivity), hdim, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mul_pow]
  calc
    _ = D * r^n := by unfold D; ring
    _ ≤ (D+1) * r^2 :=
      mul_le_mul (by linarith) (pow_le_pow_of_le_one hr.le hr1 hn) (by positivity) (by positivity)

/-- 球内场的大小和 Lipschitz 常数都以 A/r 为界。 -/
private def Controlled (p : E d) (r A : ℝ) (u : V d) : Prop :=
  (∀ x ∈ closedBall p r, r * ‖u.val x‖ ≤ A) ∧
  ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r,
    r * dist (u.val x) (u.val y) ≤ A * dist x y

/-- 局部一阶估计，只对第一个场要求支撑限制。 -/
private def LocalEstimate (Q : Jacobi d) (p : E d) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ R →
    ∀ (u v : V d) (A B : ℝ), (∀ x, r ≤ dist x p → u.val x = 0) →
    Controlled p r A u → Controlled p r B v → |Q u v| ≤ C * A * B

private theorem jet_bound {p : E d} {r A : ℝ} {u : V d} (hr : 0 < r)
    (hu : Controlled p r A u) :
    0 ≤ A ∧ ∀ x ∈ closedBall p r, jetSize u x ≤ 2 * (A / r) := by
  have hA : 0 ≤ A := le_trans (by positivity)
    (hu.1 p (mem_closedBall_self hr.le))
  have hs : ContDiff ℝ ∞ u.val := u.property
  have hd : Continuous (fun x => jetSize u x) :=
    hs.continuous.norm.add (hs.continuous_fderiv (by simp)).norm
  refine ⟨hA,?_⟩
  rw [← closure_ball p hr.ne']
  change closure (ball p r) ⊆ {x | jetSize u x ≤ 2 * (A / r)}
  apply closure_minimal _ (isClosed_le hd continuous_const)
  intro x hx
  have hx' := ball_subset_closedBall hx
  have hb : ‖u.val x‖ ≤ A / r := (le_div_iff₀' hr).mpr (hu.1 x hx')
  have hf : ‖fderiv ℝ u.val x‖ ≤ A / r := by
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [← dist_eq_norm, ← dist_eq_norm, div_mul_eq_mul_div]
    exact (le_div_iff₀' hr).mpr (hu.2 y (ball_subset_closedBall hy) x hx')
  change ‖u.val x‖ + ‖fderiv ℝ u.val x‖ ≤ _
  linarith

private theorem jet_zero {p : E d} {r : ℝ} {u : V d}
    (hu : ∀ x, r ≤ dist x p → u.val x = 0) (x : E d) (hx : x ∉ closedBall p r) :
    jetSize u x = 0 := by
  have hz : u.val =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact hu y (le_of_not_ge (show ¬dist y p ≤ r from hy))
  unfold jetSize
  rw [hz.fderiv_eq (𝕜 := ℝ), hz.eq_of_nhds]
  simp

private theorem local_estimate {n : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (E n) M]
    {e : M → E d} (he : IsSmoothEmbedding 𝓘(ℝ, E n) 𝓘(ℝ, E d) ∞ e) (p : M)
    (hn : 2 ≤ n) {Q : Jacobi d} (h : FirstOrderBound n e Q) :
    LocalEstimate Q (e p) := by
  obtain ⟨C,hC,hQ⟩ := h
  obtain ⟨D,hD,R,hR,hg⟩ := growth he p hn
  refine ⟨4*C*D,by positivity,R,hR,fun r hr hr1 hrR u v A B hz hu hv => ?_⟩
  obtain ⟨hA,hu'⟩ := jet_bound hr hu
  obtain ⟨hB,hv'⟩ := jet_bound hr hv
  let μ : Measure (E d) := (μH[(n : ℝ)]).restrict (Set.range e)
  let s := closedBall (e p) r
  let f := fun x => jetSize u x * jetSize v x
  have hm : μ s ≠ ⊤ ∧ (μ s).toReal ≤ D*r^2 := by
    unfold μ s
    rw [Measure.restrict_apply measurableSet_closedBall]
    exact hg r hr hr1 hrR
  have hf : ∀ x ∉ s, f x = 0 := by
    intro x hx
    unfold f
    rw [jet_zero hz x hx, zero_mul]
  have hbound : ∀ x ∈ s, ‖f x‖ ≤ 2*(A/r) * (2*(B/r)) := by
    intro x hx
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold jetSize; positivity)]
    exact mul_le_mul (hu' x hx) (hv' x hx) (by unfold jetSize; positivity) (by positivity)
  apply (hQ u v).trans
  change C * (∫ x, f x ∂μ) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  have hh := norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hm.1) hbound
  calc
    _ ≤ C * (2*(A/r) * (2*(B/r)) * (D*r^2)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (hh.trans (mul_le_mul_of_nonneg_left hm.2 (by positivity)))) hC.le
    _ = _ := by field_simp; ring

private def gram (Q : Jacobi d) (F : Fin k → V d) (i j : Fin k) : ℝ :=
  Q (F i) (F j)

private def Negative (G : Fin k → Fin k → ℝ) : Prop :=
  ∀ a ∈ sphere (0 : Fin k → ℝ) 1, (∑ i, ∑ j, a i * a j * G i j) < 0

private theorem negative_iff {M : Type} {e : M → E d} {n : ℕ} {Q : Jacobi d}
    (h : Stationary n e Q) (F : Fin k → V d) :
    Negative (gram Q F) ↔ ∀ a ∈ sphere (0 : Fin k → ℝ) 1,
      deriv (deriv (area n e (∑ i, a i • F i))) 0 < 0 := by
  unfold Negative
  apply forall_congr'
  intro a
  rw [(h.2 _).2.deriv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, gram, Finset.mul_sum, mul_assoc]
  have heq : (∑ i, ∑ j, a i * (a j * Q (F i) (F j))) =
      ∑ i, ∑ j, a i * (a j * Q (F j) (F i)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [h.1 (F i) (F j)]
  rw [heq]

private theorem negative_open {G : Fin k → Fin k → ℝ} (hg : Negative G) :
    ∃ ε > (0 : ℝ), ∀ H : Fin k → Fin k → ℝ,
      (∀ i j, |H i j - G i j| < ε) → Negative H := by
  let f := fun z : (Fin k → Fin k → ℝ) × (Fin k → ℝ) =>
    ∑ i, ∑ j, z.2 i * z.2 j * z.1 i j
  have hf : Continuous f := by unfold f; fun_prop
  have hsub : ({G} : Set (Fin k → Fin k → ℝ)) ×ˢ sphere (0 : Fin k → ℝ) 1 ⊆
      {z | f z < 0} := by
    rintro ⟨g,a⟩ ⟨hg',ha⟩
    change g = G at hg'
    subst g
    exact hg a ha
  obtain ⟨s,t,hs,_,hG,ht,hst⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_lt hf continuous_const) hsub
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds (Set.singleton_subset_iff.mp hG))
  refine ⟨ε,hε,fun H hH a ha => hst (Set.mk_mem_prod (hεs ?_) (ht ha))⟩
  exact (dist_pi_lt_iff hε).mpr fun i =>
    (dist_pi_lt_iff hε).mpr fun j => by rw [Real.dist_eq]; exact hH i j

private theorem field_bounds (p : E d) (F : Fin k → V d) :
    ∃ L : ℝ, 0 < L ∧ ∀ i, Controlled p 1 L (F i) := by
  have h : ∀ i, ∃ L : ℝ, Controlled p 1 L (F i) := by
    intro i
    have hu : ContDiff ℝ ∞ (F i).val := (F i).property
    obtain ⟨A,hA⟩ := (isCompact_closedBall p 1).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    obtain ⟨B,hB⟩ := hu.contDiffOn.exists_lipschitzOnWith (by simp)
      (convex_closedBall p 1) (isCompact_closedBall p 1)
    refine ⟨max A B, fun x hx => ?_, fun x hx y hy => ?_⟩
    · rw [one_mul]
      exact (hA x hx).trans (le_max_left _ _)
    · rw [one_mul]
      exact (hB.dist_le_mul x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  choose L hL using h
  obtain ⟨C,hC⟩ := Finite.bddAbove_range L
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun i => ?_⟩
  have hi : L i ≤ max C 1 := (hC (Set.mem_range_self i)).trans (le_max_left _ _)
  exact ⟨fun x hx => ((hL i).1 x hx).trans hi, fun x hx y hy =>
    ((hL i).2 x hx y hy).trans (mul_le_mul_of_nonneg_right hi dist_nonneg)⟩

private theorem bumps (p : E d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → ∃ b : E d → ℝ,
      ContDiff ℝ ∞ b ∧ (∀ᶠ x in 𝓝 p, b x = 1) ∧
      (∀ x, r ≤ dist x p → b x = 0) ∧ (∀ x, ‖b x‖ ≤ 1) ∧
      ∀ x y, r * dist (b x) (b y) ≤ K * dist x y := by
  let f : ContDiffBump (0 : E d) := ⟨1/2,1,by norm_num,by norm_num⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport f.hasCompactSupport hf (by simp)
  refine ⟨K, K.coe_nonneg, fun r hr => ?_⟩
  let g : E d → E d := fun x => r⁻¹ • (x - p)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hgp : g p = 0 := by simp [g]
  refine ⟨fun x => f (g x), hf.comp hg, ?_, ?_, ?_, ?_⟩
  · have ht : Tendsto g (𝓝 p) (𝓝 0) := hgp ▸ hg.continuous.tendsto p
    exact ht.eventually f.eventuallyEq_one
  · intro x hx
    apply f.zero_of_le_dist
    change 1 ≤ dist (r⁻¹ • (x - p)) 0
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      ← dist_eq_norm, inv_mul_eq_div, le_div_iff₀ hr, one_mul]
    exact hx
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg f.nonneg]
    exact f.le_one
  · intro x y
    apply (mul_le_mul_of_nonneg_left (hK.dist_le_mul (g x) (g y)) hr.le).trans
    dsimp [g]
    rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact le_of_eq (by field_simp)

private theorem scaled {p : E d} {u : V d} {L r : ℝ} (hu : Controlled p 1 L u)
    (hr : 0 < r) (hr' : r ≤ 1) : Controlled p r (r*L) u := by
  have sub := closedBall_subset_closedBall (x := p) hr'
  simp only [Controlled, one_mul] at hu
  refine ⟨fun x hx => mul_le_mul_of_nonneg_left (hu.1 x (sub hx)) hr.le,
    fun x hx y hy => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.2 x (sub hx) y (sub hy)) hr.le

private def cut {b : E d → ℝ} (hb : ContDiff ℝ ∞ b) (u : V d) : V d :=
  ⟨fun x => b x • u.val x, hb.smul (show ContDiff ℝ ∞ u.val from u.property)⟩

private theorem cut_control {p : E d} {u : V d} {L r K : ℝ}
    (hu : Controlled p 1 L u) (hL : 0 < L) (hr : 0 < r) (hr' : r ≤ 1)
    (hK : 0 ≤ K) {b : E d → ℝ} (hb : ContDiff ℝ ∞ b)
    (h1 : ∀ x, ‖b x‖ ≤ 1) (hlip : ∀ x y, r * dist (b x) (b y) ≤ K * dist x y) :
    Controlled p r (L + K*L) (cut hb u) := by
  have sub : closedBall p r ⊆ closedBall p 1 := closedBall_subset_closedBall hr'
  simp only [Controlled, one_mul] at hu
  constructor
  · intro x hx
    change r * ‖b x • u.val x‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ 1 * (1 * L) := by gcongr; exact h1 x; exact hu.1 x (sub hx)
      _ ≤ _ := by simp [mul_nonneg hK hL.le]
  · intro x hx y hy
    change r * dist (b x • u.val x) (b y • u.val y) ≤ _
    apply (mul_le_mul_of_nonneg_left (dist_triangle _ (b x • u.val y) _) hr.le).trans
    rw [mul_add, add_mul]
    apply add_le_add
    · rw [dist_smul₀]
      calc
        _ ≤ 1 * (1 * (L * dist x y)) := by
          gcongr
          · exact h1 x
          · exact hu.2 x (sub hx) y (sub hy)
        _ = _ := by ring
    · rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, ← mul_assoc]
      calc
        _ ≤ K * dist x y * L :=
          mul_le_mul (hlip x y) (hu.1 y (sub hy)) (norm_nonneg _) (by positivity)
        _ = _ := by ring

/-- 一个尺度只给出一致界，但与任意预先固定的有限族的混合项可以任意小。 -/
private theorem one_scale {p : E d} {Q : Jacobi d} (h : LocalEstimate Q p)
    (F : Fin k → V d) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : Fin k → V d) (ε : ℝ), 0 < ε →
      ∃ W : Fin k → V d, (∀ᶠ x in 𝓝 p, ∀ i, (W i).val x = (F i).val x) ∧
        ∀ i j, |Q (W i) (W j)| ≤ D ∧ |Q (W i) (F j)| ≤ ε ∧ |Q (W i) (H j)| ≤ ε := by
  obtain ⟨C,hC,R,hR,hest⟩ := h
  obtain ⟨K,hK,hbump⟩ := bumps p
  obtain ⟨L,hL,hF⟩ := field_bounds p F
  let A := L + K*L
  have hA : 0 < A := by unfold A; positivity
  refine ⟨C*A*A, by positivity, fun H ε hε => ?_⟩
  obtain ⟨T,hT,hH⟩ := field_bounds p H
  let r := min (min 1 R) (ε / (C*A*(L+T)))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hrR : r ≤ R := le_trans (min_le_left _ _) (min_le_right _ _)
  have hsmall : C*A*(r*(L+T)) ≤ ε := by
    rw [show C*A*(r*(L+T)) = r*(C*A*(L+T)) by ring]
    exact (le_div_iff₀ (by positivity : 0 < C*A*(L+T))).mp (min_le_right _ _)
  obtain ⟨b,hb,hnear,hzero,h1,hlip⟩ := hbump r hr
  let W := fun i => cut hb (F i)
  have hw (i) : Controlled p r A (W i) :=
    cut_control (hF i) hL hr hr1 hK hb h1 hlip
  have hz (i) : ∀ x, r ≤ dist x p → (W i).val x = 0 := by
    intro x hx
    change b x • (F i).val x = 0
    rw [hzero x hx, zero_smul]
  refine ⟨W,?_,fun i j => ⟨hest r hr hr1 hrR _ _ _ _ (hz i) (hw i) (hw j),?_,?_⟩⟩
  · filter_upwards [hnear] with x hx
    intro i
    change b x • (F i).val x = _
    rw [hx, one_smul]
  · apply (hest r hr hr1 hrR _ _ _ _ (hz i) (hw i) (scaled (hF j) hr hr1)).trans
    exact le_trans (by gcongr; linarith) hsmall
  · apply (hest r hr hr1 hrR _ _ _ _ (hz i) (hw i) (scaled (hH j) hr hr1)).trans
    exact le_trans (by gcongr; linarith) hsmall

/-- 累加 N 个尺度。每次相对已有的和选择更小的尺度，故总能量至多线性增长。 -/
private theorem many_scales {p : E d} {Q : Jacobi d} (hs : ∀ u v, Q u v = Q v u)
    (h : LocalEstimate Q p) (F : Fin k → V d) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, ∃ S : Fin k → V d,
      (∀ᶠ x in 𝓝 p, ∀ i, (S i).val x = (N : ℝ) • (F i).val x) ∧
      ∀ i j, |Q (S i) (S j)| ≤ N * B ∧ |Q (S i) (F j)| ≤ N * ε := by
  obtain ⟨D,hD,hstep⟩ := one_scale h F
  refine ⟨D + 2*ε, by positivity, fun N => ?_⟩
  induction N with
  | zero =>
    refine ⟨fun _ => 0,?_,?_⟩
    · exact Eventually.of_forall fun x i => by simp
    · intro i j
      simp
  | succ N ih =>
    obtain ⟨S,heq,hS⟩ := ih
    obtain ⟨W,hnear,hW⟩ := hstep S ε hε
    refine ⟨fun i => S i + W i,?_,fun i j => ?_⟩
    · filter_upwards [heq,hnear] with x hx hy
      intro i
      change (S i).val x + (W i).val x = _
      rw [hx i, hy i, Nat.cast_succ, add_smul, one_smul]
    · simp only [map_add, LinearMap.add_apply, Nat.cast_succ]
      have hss := (hS i j).1
      have hsf := (hS i j).2
      have hww := (hW i j).1
      have hwf := (hW i j).2.1
      have hws := (hW i j).2.2
      have hsw := (hW j i).2.2
      rw [hs (W j) (S i)] at hsw
      constructor
      · apply (abs_add_le _ _).trans
        apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
        linarith
      · exact (abs_add_le _ _).trans (by linarith)

private theorem small_correction {p : E d} {Q : Jacobi d} (hs : ∀ u v, Q u v = Q v u)
    (h : LocalEstimate Q p) (F : Fin k → V d) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Fin k → V d, (∀ᶠ x in 𝓝 p, ∀ i, (U i).val x = (F i).val x) ∧
      ∀ i j, |Q (U i) (U j)| ≤ ε ∧ |Q (U i) (F j)| ≤ ε := by
  obtain ⟨B,hB,hN⟩ := many_scales hs h F ε hε
  obtain ⟨N,hn⟩ := exists_nat_gt (B / ε)
  have hn0 : 0 < (N : ℝ) := lt_trans (by positivity) hn
  have hb : B < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  obtain ⟨S,hnear,hS⟩ := hN N
  refine ⟨fun i => (N : ℝ)⁻¹ • S i,?_,fun i j => ?_⟩
  · filter_upwards [hnear] with x hx
    intro i
    change (N : ℝ)⁻¹ • (S i).val x = _
    rw [hx i, inv_smul_smul₀ hn0.ne']
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hn0)]
    constructor
    · rw [inv_mul_le_iff₀ hn0, inv_mul_le_iff₀ hn0]
      exact (hS i j).1.trans (mul_le_mul_of_nonneg_left hb.le hn0.le)
    · rw [inv_mul_le_iff₀ hn0]
      exact (hS i j).2

private theorem excise {p : E d} {Q : Jacobi d} (hs : ∀ u v, Q u v = Q v u)
    (h : LocalEstimate Q p) (F : Fin k → V d) (hF : Negative (gram Q F)) :
    ∃ G : Fin k → V d, Negative (gram Q G) ∧
      ∀ᶠ x in 𝓝 p, ∀ i, (G i).val x = 0 := by
  obtain ⟨ε,hε,hneg⟩ := negative_open hF
  obtain ⟨U,hu,hQ⟩ := small_correction hs h F (ε/4) (by positivity)
  refine ⟨fun i => F i - U i,hneg _ ?_,?_⟩
  · intro i j
    simp only [gram, map_sub, LinearMap.sub_apply]
    have h1 := abs_le.mp (hQ i j).1
    have h2 := abs_le.mp (hQ i j).2
    have h3 := abs_le.mp (hQ j i).2
    rw [hs (U j) (F i)] at h3
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · filter_upwards [hu] with x hx
    intro i
    change (F i).val x - (U i).val x = 0
    rw [hx i, sub_self]

end Excision

open Excision

theorem OMA.solution : type_of% @OMA.S_mo_313235_c2.main := by
  intro n d hn _ M _ _ _ _ e he _ Q hstat hfirst k hk
  obtain ⟨F,hneg,_⟩ := hk.1
  have hlocal (p : M) : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ HasNegativeSpace n e U k := by
    have hloc := local_estimate he p hn hfirst
    obtain ⟨G,hG,hnear⟩ := excise hstat.1 hloc F ((negative_iff hstat F).mpr hneg)
    have hz : ∀ᶠ y in 𝓝 p, ∀ i, (G i).val (e y) = 0 :=
      (he.isEmbedding.continuous.tendsto p).eventually hnear
    obtain ⟨U,hU,hopen,hp⟩ := _root_.mem_nhds_iff.mp hz
    refine ⟨U,hopen,hp,G,(negative_iff hstat G).mp hG,?_⟩
    intro i x hx
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hU hy i
  choose U hU hp hspace using hlocal
  have hcover : Set.univ ⊆ ⋃ p, U p := fun x _ => Set.mem_iUnion.mpr ⟨x,hp x⟩
  obtain ⟨ρ,hρ,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  refine ⟨ρ,hρ,fun p r _ hr => ⟨?_,?_⟩⟩
  · obtain ⟨q,hq⟩ := hball p (Set.mem_univ p)
    obtain ⟨G,hG,hzero⟩ := hspace q
    exact ⟨G,hG,fun i x hx => hzero i x (hq (closedBall_subset_ball hr hx))⟩
  · rintro l ⟨H,hH,_⟩
    exact hk.2 l ⟨H,hH,fun _ _ hx => False.elim hx⟩

end
