import OMAStatements.S_mo_244123_c2

/-!
# 连通四维平坦环面上的反例

单个环面的坐标、度量和体积计算改编自 @bufoproover 对 mo-244123 的证明。

取 $k=2\pi$，$R=1+k^2$，$\tau=1$。记 $a_i=1-\cos(kx_i)$，
$S=\sum_i a_i$，$Q=\sum_i a_i^2$，$D=t^2+S$。对 $0<t\le 1$ 取
$\phi=t/D$。直接求导后得到
$\frac{-\Delta\phi+R\phi+\phi^3}{\phi}
=1+\phi^2+k^2\frac{t^2(4+D)+2Q}{D^2}.$
右侧记为 rad，处处至少为 1。于是 $A=\phi^3\sqrt{\mathrm{rad}}$
光滑且满足方程。原点附近的小立方体保证 $\|A\|_2$ 有固定正下界，
而在远离原点的固定立方体上，$A/\phi^4\ge 1/t$。
-/

open Set Filter MeasureTheory Bundle Bornology
open scoped Manifold ContDiff BigOperators Matrix Topology ENNReal

namespace OMA.Counter244123c2
abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev T := UnitAddTorus (Fin 4)
noncomputable abbrev I := 𝓡 4
open OMA.S_mo_244123_c2

instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
instance : SecondCountableTopology (AddCircle (1 : ℝ)) :=
  (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).isInducing.secondCountableTopology

noncomputable def leftEnd (p : T) (i : Fin 4) : ℝ :=
  ((AddCircle.equivIoc (1 : ℝ) 0 (p i)) : ℝ) - 1 / 2

noncomputable def torusInv (y : E) : T := fun i => (WithLp.ofLp y i : AddCircle (1 : ℝ))

noncomputable def torusChart (p : T) : OpenPartialHomeomorph T E :=
  (OpenPartialHomeomorph.pi (fun i => (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (leftEnd p i)).symm)).trans
    (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.toOpenPartialHomeomorph

lemma torusInv_chart (p : T) (y : E) : (torusChart p).symm y = torusInv y := by
  funext i
  rfl

lemma torusChart_mem (p : T) : p ∈ (torusChart p).source := by
  simp [torusChart]
  intro i
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (leftEnd p i)
  let y : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 (p i)).val
  have hy : y ∈ e.source := by
    change y ∈ (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (leftEnd p i)).source
    simp only [AddCircle.openPartialHomeomorphCoe_source, mem_Ioo]
    change y - 1 / 2 < y ∧ y < y - 1 / 2 + 1
    constructor <;> linarith
  have h := e.map_source hy
  have hq : (y : AddCircle (1 : ℝ)) = p i := (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply (p i)
  simpa [e, hq] using h

lemma inv_add (x y : E) : torusInv (x + y) = torusInv x + torusInv y := by
  funext i
  exact QuotientAddGroup.mk_add (N := AddSubgroup.zmultiples (1 : ℝ)) _ _

lemma affine_near (p q : T) (y : E) (hy : (torusChart p).symm y ∈ (torusChart q).source) :
    (fun z => torusChart q ((torusChart p).symm z)) =ᶠ[𝓝 y]
      (fun z => z + (torusChart q ((torusChart p).symm y) - y)) := by
  let d := torusChart q ((torusChart p).symm y) - y
  have he : y + d = torusChart q ((torusChart p).symm y) := by dsimp [d]; abel
  have hd : torusInv (y + d) = torusInv y := by
    rw [he, ← torusInv_chart q, (torusChart q).left_inv hy, torusInv_chart]
  have hd0 : torusInv d = 0 := by
    rw [inv_add] at hd
    exact add_left_cancel (hd.trans (add_zero _).symm)
  have ht : y + d ∈ (torusChart q).target := he ▸ (torusChart q).map_source hy
  have hn : ∀ᶠ z in 𝓝 y, z + d ∈ (torusChart q).target :=
    (continuous_id.add continuous_const).continuousAt ((torusChart q).open_target.mem_nhds ht)
  filter_upwards [hn] with z hz
  change torusChart q ((torusChart p).symm z) = z + d
  have hs : (torusChart q).symm (z + d) = (torusChart p).symm z := by
    simp only [torusInv_chart, inv_add, hd0, add_zero]
  rw [← hs, (torusChart q).right_inv hz]

noncomputable abbrev chart := torusChart

noncomputable instance : ChartedSpace E T where
  atlas := range chart
  chartAt := chart
  mem_chart_source := torusChart_mem
  chart_mem_atlas p := ⟨p, rfl⟩

lemma chartTransition (p q : T) (y : E) (hy : (chart p).symm y ∈ (chart q).source) :
    ∃ d : E, ((chart q) ∘ (chart p).symm) =ᶠ[𝓝 y] (fun z => z + d) := by
  exact ⟨_, affine_near p q y hy⟩

instance : IsManifold I ∞ T := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ y hy
  change ContDiffWithinAt ℝ ∞ ((chart q) ∘ (chart p).symm) _ y
  obtain ⟨d, hd⟩ := chartTransition p q y hy.1.2
  exact ((contDiff_id.add (contDiff_const (c := d))).contDiffAt.congr_of_eventuallyEq hd).contDiffWithinAt

lemma flat (p q r : T) (hp : r ∈ (chartAt E p).source) (hq : r ∈ (chartAt E q).source) :
    fderiv ℝ ((chartAt E q) ∘ (chartAt E p).symm) (chartAt E p r) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨d, hd⟩ := chartTransition p q (chart p r) (by rw [(chart p).left_inv hp]; exact hq)
  change fderiv ℝ ((chart q) ∘ (chart p).symm) (chart p r) = _
  exact hd.fderiv_eq.trans ((hasFDerivAt_id _).add_const d).fderiv

lemma flatSymmL (p r : T) (hr : r ∈ (chartAt E p).source) :
    (trivializationAt E (TangentSpace I) p).symmL ℝ r = ContinuousLinearMap.id ℝ E := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hr, tangentBundleCore_coordChange]
  simp [OpenPartialHomeomorph.extend, fderivWithin_univ]
  change fderiv ℝ ((chartAt E r) ∘ (chartAt E p).symm) (chartAt E p r) = (ContinuousLinearMap.id ℝ E : E →L[ℝ] E)
  exact flat p r r hr (mem_chart_source E r)

noncomputable def metric : ContMDiffRiemannianMetric I ∞ E (fun x : T => TangentSpace I x) where
  inner _ := innerSL ℝ (E := E)
  symm _ _ _ := real_inner_comm (F := E) _ _
  pos _ _ hv := (real_inner_self_pos (F := E)).2 hv
  isVonNBounded _ := by
    change IsVonNBounded ℝ {v : E | inner ℝ v v < 1}
    apply (NormedSpace.isVonNBounded_ball ℝ E 1).subset
    intro v hv
    simp only [Metric.mem_ball, dist_zero_right]
    change inner ℝ v v < 1 at hv
    rw [real_inner_self_eq_norm_sq] at hv
    nlinarith [norm_nonneg v]
  contMDiff := by
    intro x
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    change ContMDiffAt I (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ _ x
    apply (contMDiffAt_const (c := B)).congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    simp only [ContinuousLinearMap.inCoordinates, flatSymmL x y hy]
    ext v w
    have hhy : y ∈ (trivializationAt (E →L[ℝ] ℝ) (fun b : T => TangentSpace I b →L[ℝ] ℝ) x).baseSet := by
      simpa [hom_trivializationAt, TangentBundle.trivializationAt_baseSet] using hy
    simp only [ContinuousLinearMap.comp_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hhy, hom_trivializationAt_apply]
    simp [ContinuousLinearMap.inCoordinates, flatSymmL x y hy, B, Trivial.continuousLinearMapAt_trivialization]
    rfl

lemma inv_deriv (p : T) (y : E) (hy : y ∈ (chartAt E p).target) :
    mfderiv I I (fun z => (chartAt E p).symm z) y = ContinuousLinearMap.id ℝ E := by
  have hp : (chartAt E p).symm y ∈ (chartAt E p).source := (chartAt E p).symm.map_source hy
  rw [← flatSymmL p _ hp, TangentBundle.symmL_trivializationAt hp]
  simp [extChartAt, OpenPartialHomeomorph.extend]
  have hright := (chartAt E p).right_inv hy
  let d (z : E) : E →L[ℝ] E := mfderiv I I (fun w => (chartAt E p).symm w) z
  exact congrArg d hright.symm

lemma gram (p : T) (y : E) (hy : y ∈ (chartAt E p).target) :
    metricMatrix metric p y = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    unfold metricMatrix
    dsimp only
    rw [inv_deriv p y hy]
    change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) = _
    rw [OrthonormalBasis.inner_eq_ite]
    simp [Matrix.one_apply]

lemma density (p : T) (y : E) (hy : y ∈ (chartAt E p).target) : metricDensity metric p y = 1 := by
  simp [metricDensity, gram p y hy]

lemma torus_map (p : T) : Measure.map (torusChart p).symm ((volume : Measure E).restrict (torusChart p).target) =
    (volume : Measure T).restrict (torusChart p).source := by
  let V : Measure (Fin 4 → ℝ) := volume
  let box : Set (Fin 4 → ℝ) := univ.pi (fun i => Ioc (leftEnd p i) (leftEnd p i + 1))
  let F : (Fin 4 → ℝ) → T := fun y i => (y i : AddCircle (1 : ℝ))
  have hp : MeasurePreserving F (V.restrict box) volume := by
    rw [show V.restrict box = Measure.pi (fun i : Fin 4 => (volume : Measure ℝ).restrict (Ioc (leftEnd p i) (leftEnd p i + 1))) by
      exact Measure.restrict_pi_pi _ _]
    exact measurePreserving_pi _ _ (fun i => AddCircle.measurePreserving_mk 1 (leftEnd p i))
  have hpre : box ∩ F ⁻¹' (torusChart p).source = univ.pi (fun i => Ioo (leftEnd p i) (leftEnd p i + 1)) := by
    ext y
    simp [box, torusChart, F]
    constructor
    · rintro ⟨h₁, h₂⟩ i
      obtain ⟨ha, hb⟩ := h₁ i
      refine ⟨ha, lt_of_le_of_ne hb ?_⟩
      intro he
      apply h₂ i
      rw [he]
      exact AddCircle.coe_add_period 1 _
    · intro h
      refine ⟨fun i => ⟨(h i).1, (h i).2.le⟩, fun i => ?_⟩
      have hh := (AddCircle.openPartialHomeomorphCoe 1 (leftEnd p i)).map_source
        (by simpa using h i)
      simpa using hh
  have heq : ((torusChart p).symm : E → T) = F ∘ WithLp.ofLp := funext (torusInv_chart p)
  rw [heq, ← Measure.map_map hp.measurable (PiLp.volume_preserving_ofLp (Fin 4)).measurable]
  rw [← hp.map_eq, Measure.restrict_map hp.measurable (torusChart p).open_source.measurableSet]
  rw [Measure.restrict_restrict ((torusChart p).open_source.measurableSet.preimage hp.measurable), inter_comm, hpre]
  congr 1
  let s : Set (Fin 4 → ℝ) := univ.pi (fun i => Ioo (leftEnd p i) (leftEnd p i + 1))
  have hs : (torusChart p).target = WithLp.ofLp ⁻¹' s := by
    ext y
    simp [s, torusChart]
    rfl
  have hm : MeasurableSet s := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  rw [hs, ← Measure.restrict_map (PiLp.volume_preserving_ofLp (Fin 4)).measurable hm,
    (PiLp.volume_preserving_ofLp (Fin 4)).map_eq]

lemma isVolume : IsRiemannianVolume (metric : ContMDiffRiemannianMetric I ∞ E (fun x : T => TangentSpace I x)) volume := by
  intro p
  dsimp only
  have hd : (fun y => ENNReal.ofReal (metricDensity metric p y)) =ᵐ[(volume : Measure E).restrict (chartAt E p).target] (1 : E → ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem (chartAt E p).open_target.measurableSet] with y hy
    simp [density p y hy]
  rw [withDensity_congr_ae hd, withDensity_one]
  let c := torusChart p
  change Measure.map c (volume.restrict c.source) = volume.restrict c.target
  have hh := torus_map p
  have hcm : AEMeasurable c (volume.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have hsm : AEMeasurable c.symm (volume.restrict c.target) :=
    c.symm.continuousOn.aemeasurable c.open_target.measurableSet
  change Measure.map c.symm (volume.restrict c.target) = volume.restrict c.source at hh
  rw [← hh, AEMeasurable.map_map_of_aemeasurable (by rw [hh]; exact hcm) hsm]
  have he : c ∘ c.symm =ᵐ[volume.restrict c.target] id := by
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with y hy
    exact c.right_inv hy
  rw [Measure.map_congr he, Measure.map_id]

noncomputable section

def k : ℝ := 2 * Real.pi

lemma cyc : Function.Periodic (fun x : ℝ => 1 - Real.cos (k * x)) 1 := by
  intro x
  dsimp only [k]
  rw [mul_add, mul_one, Real.cos_periodic (2 * Real.pi * x)]

def a (x : T) (i : Fin 4) : ℝ := cyc.lift (x i)

lemma a_nonneg (x : T) (i : Fin 4) : 0 ≤ a x i := by
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (x i)
  unfold a
  rw [← hz]
  exact sub_nonneg.mpr (Real.cos_le_one _)

def S (x : T) := ∑ i, a x i
def Q (x : T) := ∑ i, (a x i) ^ 2
def D (t : ℝ) (x : T) := t ^ 2 + S x
def φ (t : ℝ) (x : T) := t / D t x

/- 取 R = 1 + k² 后，最后一项的分子中只剩非负项。 -/
def rad (t : ℝ) (x : T) :=
  1 + φ t x ^ 2 + k ^ 2 * (t ^ 2 * (4 + D t x) + 2 * Q x) / D t x ^ 2
def A (t : ℝ) (x : T) := φ t x ^ 3 * Real.sqrt (rad t x)

lemma D_pos {t : ℝ} (ht : 0 < t) (x : T) : 0 < D t x :=
  add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun i _ => a_nonneg x i)

lemma φ_pos {t : ℝ} (ht : 0 < t) (x : T) : 0 < φ t x :=
  div_pos ht (D_pos ht x)

lemma rad_ge {t : ℝ} (ht : 0 < t) (x : T) : 1 ≤ rad t x := by
  have hd := D_pos ht x
  have hq : 0 ≤ Q x := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold rad
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

lemma A_ge {t : ℝ} (ht : 0 < t) (x : T) : φ t x ^ 3 ≤ A t x := by
  have h : 1 ≤ Real.sqrt (rad t x) := by simpa using Real.sqrt_le_sqrt (rad_ge ht x)
  exact le_mul_of_one_le_right (pow_nonneg (φ_pos ht x).le _) h

lemma a_inv (y : E) (i : Fin 4) : a (torusInv y) i = 1 - Real.cos (k * y i) := rfl

lemma smooth_lift {f : T → ℝ} {m : ℕ∞ω} (hf : ContDiff ℝ m (fun y => f (torusInv y))) :
    ContMDiff I 𝓘(ℝ, ℝ) m f := by
  intro x
  rw [contMDiffAt_iff_source]
  exact (hf.contMDiff _).contMDiffWithinAt

lemma smooth_a (i : Fin 4) : ContDiff ℝ ∞ (fun y => a (torusInv y) i) := by
  have hp : ContDiff ℝ ∞ (fun y : E => y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_const.sub (contDiff_const.mul hp).cos

lemma smooth_D (t : ℝ) : ContDiff ℝ ∞ (fun y => D t (torusInv y)) :=
  contDiff_const.add (ContDiff.sum (fun i _ => smooth_a i))

lemma smooth_φ {t : ℝ} (ht : 0 < t) : ContDiff ℝ ∞ (fun y => φ t (torusInv y)) :=
  contDiff_const.div (smooth_D t) (fun y => (D_pos ht (torusInv y)).ne')

lemma smooth_A {t : ℝ} (ht : 0 < t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (A t) := by
  have hq : ContDiff ℝ ∞ (fun y => Q (torusInv y)) :=
    ContDiff.sum (fun i _ => (smooth_a i).pow 2)
  have hd := smooth_D t
  have hp := smooth_φ ht
  have hr : ContDiff ℝ ∞ (fun y => rad t (torusInv y)) := by
    unfold rad
    exact (contDiff_const.add (hp.pow 2)).add
      ((contDiff_const.mul ((contDiff_const.mul (contDiff_const.add hd)).add
        (contDiff_const.mul hq))).div (hd.pow 2) (fun y => pow_ne_zero _ (D_pos ht _).ne'))
  exact smooth_lift ((hp.pow 3).mul (hr.sqrt fun y => (zero_lt_one.trans_le (rad_ge ht _)).ne'))

abbrev b := EuclideanSpace.basisFun (Fin 4) ℝ

lemma flat_lap (f : T → ℝ) (x : T) :
    laplaceBeltrami metric f x =
      ∑ i : Fin 4, fderiv ℝ (fun y => fderiv ℝ (fun z => f (torusInv z)) y (b i))
        (chartAt E x x) (b i) := by
  have hy := (chartAt E x).map_source (mem_chart_source E x)
  unfold laplaceBeltrami
  dsimp only
  rw [density _ _ hy, div_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply congrArg (fun L : E →L[ℝ] ℝ => L (b i))
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(chartAt E x).open_target.mem_nhds hy] with z hz
  simp [density _ _ hz, gram _ _ hz, Matrix.one_apply]
  rfl

/- 平坦坐标下的一阶和二阶偏导数。 -/
def P (i : Fin 4) : E →L[ℝ] ℝ := EuclideanSpace.proj i

lemma P_b (j i : Fin 4) : P j (b i) = if j = i then 1 else 0 := by
  change (b i) j = _
  rw [b, EuclideanSpace.basisFun_apply]
  exact PiLp.single_apply 2 ℝ i 1 j

def gradD (y : E) : E →L[ℝ] ℝ :=
  ∑ j : Fin 4, -(-Real.sin (k * y j) • (k • P j))

lemma gradD_b (y : E) (i : Fin 4) : gradD y (b i) = k * Real.sin (k * y i) := by
  simp only [gradD, sum_apply, neg_apply, smul_apply, smul_eq_mul, P_b]
  simp [mul_ite, mul_comm]

lemma deriv_D (t : ℝ) (y : E) :
    HasFDerivAt (fun z => D t (torusInv z)) (gradD y) y := by
  have hp (i : Fin 4) : HasFDerivAt (fun z : E => z i) (P i) y := (P i).hasFDerivAt
  exact HasFDerivAt.const_add (t ^ 2) (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((hp i).const_mul k).cos.const_sub 1))

lemma deriv_inv {t : ℝ} (ht : 0 < t) (y : E) :
    HasFDerivAt (fun z => (D t (torusInv z))⁻¹)
      (-(D t (torusInv y) ^ 2)⁻¹ • gradD y) y :=
  (hasDerivAt_inv (D_pos ht (torusInv y)).ne').comp_hasFDerivAt y (deriv_D t y)

def first (t : ℝ) (i : Fin 4) (y : E) :=
  (-t * k) * (Real.sin (k * y i) * ((D t (torusInv y))⁻¹) ^ 2)

lemma deriv_φ {t : ℝ} (ht : 0 < t) (i : Fin 4) (y : E) :
    fderiv ℝ (fun z => φ t (torusInv z)) y (b i) = first t i y := by
  simp only [φ, div_eq_mul_inv]
  rw [((deriv_inv ht y).const_mul t).fderiv]
  simp only [smul_apply, smul_eq_mul, gradD_b, first, inv_pow]
  ring

lemma deriv_first {t : ℝ} (ht : 0 < t) (i : Fin 4) (y : E) :
    fderiv ℝ (first t i) y (b i) =
      t * k ^ 2 * ((2 * (2 * a (torusInv y) i - a (torusInv y) i ^ 2)
        - (1 - a (torusInv y) i) * D t (torusInv y)) / D t (torusInv y) ^ 3) := by
  have hp : HasFDerivAt (fun z : E => z i) (P i) y := (P i).hasFDerivAt
  have hs := ((((hp.const_mul k).sin).mul ((deriv_inv ht y).pow 2)).const_mul (-t * k))
  have he := congrArg (fun L : E →L[ℝ] ℝ => L (b i)) hs.fderiv
  refine he.trans ?_
  simp only [smul_apply, add_apply, smul_eq_mul,
    P_b, if_true, gradD_b, nsmul_eq_mul, Nat.reduceSub, pow_one, a_inv]
  have hd := (D_pos ht (torusInv y)).ne'
  have hsin : Real.sin (k * y i) ^ 2 = 1 - Real.cos (k * y i) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (k * y i)]
  field_simp
  ring_nf
  rw [hsin]
  ring

lemma lap_φ {t : ℝ} (ht : 0 < t) (x : T) :
    laplaceBeltrami metric (φ t) x =
      t * k ^ 2 * ((2 * (2 * S x - Q x) - (4 - S x) * D t x) / D t x ^ 3) := by
  have hx : torusInv (chartAt E x x) = x := (chartAt E x).left_inv (mem_chart_source E x)
  rw [flat_lap]
  calc
    _ = ∑ i : Fin 4, t * k ^ 2 * ((2 * (2 * a x i - a x i ^ 2)
        - (1 - a x i) * D t x) / D t x ^ 3) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [deriv_φ ht]
      change fderiv ℝ (first t i) (chartAt E x x) (b i) = _
      rw [deriv_first ht, hx]
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]
      simp [S, Q]

lemma identity (t s q w : ℝ) (hd : t ^ 2 + s ≠ 0) :
    let d := t ^ 2 + s
    let p := t / d;
    -(t * w * ((2 * (2 * s - q) - (4 - s) * d) / d ^ 3)) + (1 + w) * p + p ^ 3 =
      p * (1 + p ^ 2 + w * (t ^ 2 * (4 + d) + 2 * q) / d ^ 2) := by
  dsimp only
  field_simp
  ring

lemma pde {t : ℝ} (ht : 0 < t) (x : T) :
    -laplaceBeltrami metric (φ t) x + (1 + k ^ 2) * φ t x +
      (1 : ℝ) ^ 2 * Real.rpow (φ t x) (4 - 1) = A t x ^ 2 / Real.rpow (φ t x) (4 + 1) := by
  have h3 : Real.rpow (φ t x) (4 - 1) = φ t x ^ (3 : ℕ) := by
    convert Real.rpow_natCast (φ t x) 3 using 1
    norm_num
  have h5 : Real.rpow (φ t x) (4 + 1) = φ t x ^ (5 : ℕ) := by
    convert Real.rpow_natCast (φ t x) 5 using 1
    norm_num
  rw [h3, h5, one_pow, one_mul, lap_φ ht]
  calc
    _ = φ t x * rad t x := identity t (S x) (Q x) (k ^ 2) (D_pos ht x).ne'
    _ = _ := by
      apply (eq_div_iff (pow_ne_zero _ (φ_pos ht x).ne')).mpr
      rw [A, mul_pow, Real.sq_sqrt (zero_le_one.trans (rad_ge ht x))]
      ring

/- 四维单位胞内边长为 r 的立方体上，逐点下界 c 给出 L² 下界 c r²。 -/
abbrev V := Fin 4 → ℝ
def wrap (y : V) : T := fun i => (y i : AddCircle (1 : ℝ))
def box (u v : ℝ) : Set V := univ.pi (fun _ => Ioc u v)

lemma cube_lower (f : T → ℝ) (hf : Measurable f) (u v c : ℝ)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) (hc : 0 ≤ c)
    (h : ∀ y : V, (∀ i, y i ∈ Ioc u v) → c ≤ f (wrap y)) :
    ENNReal.ofReal (c * (v - u) ^ 2) ≤ eLpNorm f 2 volume := by
  have hp : MeasurePreserving wrap (volume.restrict (box 0 1)) volume := by
    rw [show (volume : Measure V).restrict (box 0 1) =
        Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ).restrict (Ioc 0 (0 + 1))) by
      simp only [zero_add]
      exact Measure.restrict_pi_pi _ _]
    exact measurePreserving_pi _ _ (fun _ => AddCircle.measurePreserving_mk 1 0)
  have hsub : box u v ⊆ box 0 1 := by
    intro y hy i hi
    exact Ioc_subset_Ioc hu hv (hy i hi)
  let ν := (volume : Measure V).restrict (box u v)
  have hvol : ν univ = (ENNReal.ofReal (v - u)) ^ (4 : ℕ) := by
    dsimp only [ν, box]
    rw [Measure.restrict_apply_univ]
    change Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) _ = _
    simp [Measure.pi_pi, Real.volume_Ioc]
  have hvu := sub_pos.mpr huv
  have hn : ν ≠ 0 := by
    intro he
    rw [he] at hvol
    exact (ne_of_gt (by positivity : 0 < (ENNReal.ofReal (v - u)) ^ (4 : ℕ))) hvol.symm
  calc
    _ = eLpNorm (fun _ : V => c) 2 ν := by
      rw [eLpNorm_const _ (by norm_num) hn, hvol, Real.enorm_eq_ofReal_abs, abs_of_nonneg hc,
        ENNReal.ofReal_mul hc, ENNReal.ofReal_pow hvu.le, ← ENNReal.rpow_natCast_mul]
      norm_num
    _ ≤ eLpNorm (f ∘ wrap) 2 ν := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [ae_restrict_mem (show MeasurableSet (box u v) from
        MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))] with y hy
      simp only [Real.norm_eq_abs, abs_of_nonneg hc, Function.comp_apply]
      exact (h y (fun i => hy i (mem_univ i))).trans (le_abs_self _)
    _ ≤ eLpNorm (f ∘ wrap) 2 (volume.restrict (box 0 1)) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsub)
    _ = eLpNorm f 2 volume := by
      rw [← hp.map_eq]
      exact (eLpNorm_map_measure hf.aestronglyMeasurable hp.measurable.aemeasurable).symm

/- 在小立方体 (0,t]⁴ 上估计 φ，得到 A 的 L² 范数的一致正下界。 -/
def L : ℝ := 1 + 8 * Real.pi ^ 2
lemma L_pos : 0 < L := by unfold L; positivity

lemma a_small {t : ℝ} {y : V} (hy : ∀ i, y i ∈ Ioc 0 t) (i : Fin 4) :
    a (wrap y) i ≤ 2 * (Real.pi * t) ^ 2 := by
  change 1 - Real.cos (2 * Real.pi * y i) ≤ _
  rw [mul_assoc, Real.cos_two_mul]
  have hs := Real.abs_sin_le_abs (x := Real.pi * y i)
  rw [abs_of_pos (mul_pos Real.pi_pos (hy i).1)] at hs
  have hb := hs.trans (mul_le_mul_of_nonneg_left (hy i).2 Real.pi_pos.le)
  have hl := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hl
  linarith [Real.sin_sq_add_cos_sq (Real.pi * y i)]

lemma φ_small {t : ℝ} (ht : 0 < t) {y : V} (hy : ∀ i, y i ∈ Ioc 0 t) :
    1 / (L * t) ≤ φ t (wrap y) := by
  have hs : S (wrap y) ≤ ∑ _ : Fin 4, 2 * (Real.pi * t) ^ 2 :=
    Finset.sum_le_sum fun i _ => a_small hy i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  apply (div_le_div_iff₀ (mul_pos L_pos ht) (D_pos ht _)).mpr
  unfold D L
  linarith

lemma data_lower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ENNReal.ofReal ((1 / L) ^ 3) ≤ eLpNorm (A t) 2 volume := by
  have hl := L_pos
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (cube_lower (A t)
    (smooth_A ht).continuous.measurable 0 t ((1 / (L * t)) ^ 3)
    le_rfl ht1 ht (by positivity) ?_)
  · rw [sub_zero]
    field_simp
    exact ht1
  · intro y hy
    exact (pow_le_pow_left₀ (by positivity) (φ_small ht hy) 3).trans (A_ge ht _)

/- 在固定立方体 (1/4,1/2]⁴ 上，仅第一坐标就能保证 D ≥ 1。 -/
lemma D_large (t : ℝ) {y : V} (hy : ∀ i, y i ∈ Ioc (1 / 4) (1 / 2)) :
    1 ≤ D t (wrap y) := by
  have hpi := Real.pi_pos
  have h1 : Real.pi / 2 ≤ k * y 0 := by
    unfold k
    nlinarith [mul_pos hpi (sub_pos.mpr (hy 0).1)]
  have h2 : k * y 0 ≤ Real.pi := by
    unfold k
    nlinarith [mul_le_mul_of_nonneg_left (hy 0).2 hpi.le]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2 h1
  rw [Real.cos_pi_div_two] at hcos
  have ha : 1 ≤ a (wrap y) 0 := by
    change 1 ≤ 1 - Real.cos (k * y 0)
    linarith
  have hs : a (wrap y) 0 ≤ S (wrap y) :=
    Finset.single_le_sum (f := a (wrap y)) (fun i _ => a_nonneg _ i) (Finset.mem_univ 0)
  exact (ha.trans hs).trans (le_add_of_nonneg_left (sq_nonneg t))

lemma ratio_lower {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (1 / t * (1 / 2 - 1 / 4) ^ 2) ≤
      eLpNorm (fun x => A t x / φ t x ^ (4 : ℕ)) 2 volume := by
  have hm : Measurable (fun x => A t x / φ t x ^ (4 : ℕ)) :=
    (smooth_A ht).continuous.measurable.div
      ((smooth_lift (f := φ t) (smooth_φ ht)).continuous.measurable.pow_const 4)
  refine cube_lower _ hm _ _ _ (by norm_num) (by norm_num) (by norm_num) (by positivity) ?_
  intro y hy
  have hp := φ_pos ht (wrap y)
  calc
    1 / t ≤ D t (wrap y) / t := div_le_div_of_nonneg_right (D_large t hy) ht.le
    _ = 1 / φ t (wrap y) := by rw [φ, one_div, inv_div]
    _ = φ t (wrap y) ^ 3 / φ t (wrap y) ^ 4 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (A_ge ht _) (by positivity)

end
end OMA.Counter244123c2

open OMA.Counter244123c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244123_c2.main) := by
  intro h
  have hl := L_pos
  obtain ⟨C, hC, hb⟩ := h (n := 4) (M := T) metric (by norm_num) volume isVolume
    (fun _ => 1 + k ^ 2) (fun _ => 1) contMDiff_const contMDiff_const
    (fun _ => zero_lt_one) (Or.inl fun _ => by positivity) ((1 / L) ^ 3) (by positivity)
  rw [show 2 * ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) - 2) = 4 by norm_num] at hb
  let t := (16 * (C + 1))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hs : ContMDiff I 𝓘(ℝ, ℝ) 2 (φ t) :=
    smooth_lift ((smooth_φ ht).of_le (by norm_cast))
  have hu := hb (A t) (smooth_A ht) (data_lower ht ht1) (φ t) hs (φ_pos ht) (pde ht)
  have hpow (x : T) : Real.rpow (φ t x) 4 = φ t x ^ (4 : ℕ) := Real.rpow_natCast _ 4
  simp only [hpow] at hu
  have hc := (ENNReal.ofReal_le_ofReal_iff hC).mp ((ratio_lower ht).trans hu)
  rw [one_div, show t⁻¹ = 16 * (C + 1) by simp [t]] at hc
  linarith
