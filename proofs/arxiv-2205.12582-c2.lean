import OMAStatements.S_arxiv_2205_12582_c2
open Set MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace OMA.S_arxiv_2205_12582_c2

private abbrev E := Ambient 2
private def e : E := EuclideanSpace.single 0 1
private def c : E := EuclideanSpace.single (Fin.last 2) 1
private def L : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E e
private lemma ne1 : ‖e‖ = 1 := by simp [e]
private lemma Le : L e = 1 := by
  simp [L, InnerProductSpace.toDual_apply_apply, ne1]
private lemma Lc : L c = 0 := by
  simp [L, e, c, EuclideanSpace.inner_single_left, Fin.last]
private lemma he : height (n := 2) e = 0 := by
  simp [height, e, Fin.last]
private lemma hc : height (n := 2) c = 1 := by simp [height, c]
private lemma gradL (x : E) : gradient L x = e := by
  have h : HasGradientAt L e x := L.hasFDerivAt
  exact h.gradient

private def D := {x : E | 0 < height (n := 2) x ∧ L x = 0 ∧ 0 ≤ (1/2:ℝ)^2 - ‖x-c‖^2}
private abbrev P := L.toLinearMap.ker
private def z : P := ⟨c, Lc⟩
private lemma disk_image : D = (Subtype.val : P → E) '' closedBall z (1/2) := by
  ext x
  constructor
  · rintro ⟨_, hx, h⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    change ‖x-c‖ ≤ 1/2
    nlinarith
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall, dist_eq_norm] at hy
    change ‖(y : E)-c‖ ≤ 1/2 at hy
    refine ⟨?_, y.property, by nlinarith [norm_nonneg ((y : E)-c)]⟩
    have b := (PiLp.norm_apply_le ((y : E)-c) (Fin.last 2)).trans hy
    rw [PiLp.sub_apply, Real.norm_eq_abs] at b
    change 0 < (y : E) (Fin.last 2)
    have hcc : c (Fin.last 2) = 1 := hc
    linarith [(abs_le.mp b).1]

private lemma compactD : IsCompact D := by
  rw [disk_image]
  exact (isCompact_closedBall _ _).image continuous_subtype_val

private lemma contH : Continuous (height (n := 2)) := by
  unfold height
  fun_prop

private def disk : Surface 2 where
  neighborhood := {x | 0 < height (n := 2) x}
  open_neighborhood := isOpen_lt continuous_const contH
  positive_height := fun _ h => h
  level := L
  cut := fun x => (1/2:ℝ)^2 - ‖x-c‖^2
  smooth_level := L.contDiff.contDiffOn
  smooth_cut := (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffOn
  regular_level := by
    intro x _ _
    rw [gradL]
    exact norm_ne_zero_iff.mp (by rw [ne1]; norm_num)
  regular_boundary := by
    intro x _ hx hb
    refine ⟨x-c, by rw [L.hasFDerivAt.fderiv, map_sub, hx, Lc, sub_zero], ?_⟩
    have h := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).norm_sq).const_sub ((1/2:ℝ)^2)
    simp only [id_eq] at h
    rw [h.fderiv]
    have hsq : ⟪x, x-c⟫ - ⟪c, x-c⟫ = ‖x-c‖^2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    simp
    linarith
  compact_surface := compactD

private def w (x : E) := (height (n := 2) x)⁻¹ ^ 2

private lemma area_pos : 0 < ∫ x in D, w x ∂μHE[2] := by
  have surj : Function.Surjective L.toLinearMap := by
    intro t
    refine ⟨t • e, ?_⟩
    change L (t • e) = t
    simp [Le]
  have dim : Module.finrank ℝ P = 2 := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top_of_surjective _ surj] at h
    simp [E, Ambient] at h
    change 1 + Module.finrank ℝ P = 3 at h
    omega
  have m : 0 < μHE[2] D ∧ μHE[2] D < ⊤ := by
    have iso : Isometry (Subtype.val : P → E) := P.subtypeₗᵢ.isometry
    rw [disk_image, iso.euclideanHausdorffMeasure_image]
    have eq : (μHE[2] : Measure P) = μHE[Module.finrank ℝ P] := by rw [dim]
    rw [eq]
    exact ⟨measure_closedBall_pos _ _ (by norm_num), (isCompact_closedBall _ _).measure_lt_top⟩
  have hw : ContinuousOn w D :=
    (contH.continuousOn.inv₀ (fun x hx => hx.1.ne')).pow 2
  have hi : IntegrableOn w D μHE[2] :=
    hw.integrableOn_of_subset_isCompact compactD compactD.measurableSet (Subset.refl _) m.2.ne
  rw [integral_pos_iff_support_of_nonneg (f := w) (fun x => sq_nonneg _) hi]
  have sub : D ⊆ Function.support w := by
    intro x hx
    exact pow_ne_zero _ (inv_ne_zero hx.1.ne')
  exact lt_of_lt_of_le (by rw [Measure.restrict_apply_self]; exact m.1) (measure_mono sub)

private def pole (t : ℝ) := c - t • e
private lemma hpole (t : ℝ) : height (n := 2) (pole t) = 1 := by
  unfold pole height
  rw [PiLp.sub_apply, PiLp.smul_apply]
  change height (n := 2) c - t * height (n := 2) e = 1
  rw [hc, he, mul_zero, sub_zero]

private lemma n_disk : normal disk = fun _ => e := by
  funext x
  change ‖gradient L x‖⁻¹ • gradient L x = e
  rw [gradL, ne1, inv_one, one_smul]

private lemma m_disk (x : E) : mean disk x = 0 := by
  simp [mean, n_disk, he]

private lemma s_disk (t : ℝ) (x : E) (hx : x ∈ D) : support disk (pole t) x = t := by
  rw [support, n_disk, he, mul_zero, sub_zero, real_inner_comm]
  change L (x - (c - t • e)) = t
  rw [map_sub, map_sub, map_smul, hx.2.1, Lc, Le, smul_eq_mul]
  ring

private def B : ℝ :=
  ∫ x in boundary disk, (1:ℝ) * (height (n := 2) x)⁻¹ ^ (2 - 1 : ℕ) ∂μHE[2 - 1]

private lemma left (t : ℝ) : lhs disk (pole t) (fun _ => 1) =
    -t * (∫ x in D, w x ∂μHE[2]) + B := by
  unfold lhs
  rw [← integral_const_mul]
  refine congrArg (· + B) ?_
  apply setIntegral_congr_fun compactD.measurableSet
  intro x hx
  have g : gradient (fun _ : E => (1:ℝ)) x = 0 := gradient_const x 1
  simp [m_disk, tangentGradSize, g, s_disk t x hx, w]

end OMA.S_arxiv_2205_12582_c2

open OMA.S_arxiv_2205_12582_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_12582_c2.main) := by
  intro h
  obtain ⟨C, hC, H⟩ := h 2 le_rfl
  let A := ∫ x in D, w x ∂μHE[2]
  have ha : 0 < A := area_pos
  let t := B / A + 1
  have bad := H (pole t) (hpole t) disk (fun _ => 1) contDiffOn_const (fun _ _ => one_pos)
  rw [left] at bad
  have nonneg : 0 ≤ -t * A + B := le_trans (mul_nonneg hC.le
    (Real.rpow_nonneg (integral_nonneg (fun x => mul_nonneg
      (Real.rpow_nonneg zero_le_one _) (sq_nonneg _))) _)) bad
  have eq : t * A = B + A := by
    unfold t
    rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul]
  linarith
