import OMAStatements.S_mo_387001_c2
open OMA.S_mo_387001_c2 Manifold MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section
namespace LocalForms
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M]
  [IsManifold I ∞ M] {n : ℕ} {c : V}

def coeff (b : ContDiffBump c) (t : ℝ) (i : Fin 3) (u : V) : V →L[ℝ] ℝ :=
  ((if i = 0 then t else 1) * b u) • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)

open Classical in
def localForm (e : OpenPartialHomeomorph M V) (b : ContDiffBump c) (t : ℝ)
    (i : Fin 3) : Form M := fun x =>
  if x ∈ e.source then (coeff b t i (e x)).comp (mfderiv I I e x) else 0

omit [T2Space M] [IsManifold I ∞ M] in
lemma vanishes (e : OpenPartialHomeomorph M V) (b : ContDiffBump c) (t : ℝ)
    (i : Fin 3) {x : M} (hx : x ∉ e.symm '' tsupport b) :
    localForm e b t i x = 0 := by
  unfold localForm
  split
  next h =>
    have hz : b (e x) = 0 := by
      by_contra hn
      exact hx ⟨e x, subset_tsupport b hn, e.left_inv h⟩
    simp [coeff, hz]
    rfl
  next => rfl

omit [IsManifold I ∞ M] in
lemma smooth_local {e : OpenPartialHomeomorph M V} (he : e ∈ atlas V M)
    (b : ContDiffBump c) (hb : tsupport b ⊆ e.target) (t : ℝ) (i : Fin 3) :
    Smooth (localForm e b t i) := by
  intro x
  by_cases hx : x ∈ e.source
  · refine ⟨e, he, hx, coeff b t i, ?_, ?_⟩
    · exact (contDiffAt_const.mul b.contDiff.contDiffAt).smul contDiffAt_const
    · filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp only [localForm, if_pos hy]
  · have hc : IsClosed (e.symm '' tsupport b) :=
      (b.hasCompactSupport.image_of_continuousOn (e.continuousOn_symm.mono hb)).isClosed
    have hn : x ∉ e.symm '' tsupport b := by
      rintro ⟨u, hu, rfl⟩
      exact hx (e.map_target (hb hu))
    refine ⟨chartAt V x, chart_mem_atlas V x, mem_chart_source V x,
      fun _ => 0, contDiffAt_const, ?_⟩
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
    rw [vanishes e b t i hy]
    rfl

omit [T2Space M] in
lemma in_chart {e : OpenPartialHomeomorph M V} (he : e ∈ atlas V M)
    (b : ContDiffBump c) (t : ℝ) {u : V} (hu : u ∈ e.target) :
    wedge (localForm e b t) e u = t * (b u * b u * b u) := by
  have hd := (mdifferentiable_of_mem_atlas (I := I) he).comp_symm_deriv hu
  have h (j : Fin 3) : mfderiv I I e (e.symm u)
      (mfderiv I I e.symm u (Pi.single j 1)) = (Pi.single j 1 : V) :=
    DFunLike.congr_fun hd (Pi.single j 1)
  unfold wedge
  simp only [localForm, if_pos (e.map_target hu), e.right_inv hu]
  have entry (i j : Fin 3) :
      ((coeff b t i u).comp (mfderiv I I e (e.symm u)))
        (mfderiv I I e.symm u (Pi.single j 1)) = coeff b t i u (Pi.single j 1) :=
    congrArg (coeff b t i u) (h j)
  simp only [entry]
  simp [Matrix.det_fin_three, coeff]
  ring

omit [T2Space M] in
lemma realizes (D : Subdivision M n) (k : Fin n) (b : ContDiffBump c)
    (hb : tsupport b ⊆ D.piece k) (t : ℝ) :
    F D (localForm (D.chart k) b t) = t * ∫ u, b u * b u * b u := by
  have ht (i : Fin n) : D.piece i ⊆ (D.chart i).target :=
    subset_closure.trans (D.inside i)
  unfold F
  rw [Finset.sum_eq_single k]
  · rw [← integral_indicator (D.measurable k), ← integral_const_mul]
    congr 1
    funext u
    by_cases hu : u ∈ D.piece k
    · rw [indicator_of_mem hu, in_chart (D.valid k) b t (ht k hu)]
    · have hz : b u = 0 := by
        by_contra hn
        exact hu (hb (subset_tsupport b hn))
      simp [hu, hz]
  · intro j _ hj
    rw [← integral_indicator (D.measurable j)]
    have hz : (D.piece j).indicator
        (wedge (localForm (D.chart k) b t) (D.chart j)) = 0 := by
      funext u
      by_cases hu : u ∈ D.piece j
      · have hn : (D.chart j).symm u ∉ (D.chart k).symm '' tsupport b := by
          rintro ⟨v, hv, heq⟩
          apply hj
          apply (D.cover ((D.chart j).symm u)).unique
          · exact ⟨(D.chart j).map_target (ht j hu), by rwa [(D.chart j).right_inv (ht j hu)]⟩
          · rw [← heq]
            exact ⟨(D.chart k).map_target (ht k (hb hv)), by
              rw [(D.chart k).right_inv (ht k (hb hv))]
              exact hb hv⟩
        rw [indicator_of_mem hu]
        simp [wedge, vanishes (D.chart k) b t _ hn, Matrix.det_fin_three]
      · simp [hu]
    rw [hz]
    simp
  · simp

lemma onto (D : Subdivision M n) (r : ℝ) :
    ∃ a : {a : Fin 3 → Form M // ∀ i, Smooth (a i)}, F D a.val = r := by
  obtain ⟨k, c, hc⟩ := D.room
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let b : ContDiffBump c := ⟨s / 2, s, half_pos hs, half_lt_self hs⟩
  have hb : tsupport b ⊆ D.piece k := by rw [b.tsupport_eq]; exact hsub
  let g : V → ℝ := fun u => b u * b u * b u
  have hg : Continuous g := (b.continuous.mul b.continuous).mul b.continuous
  have hgc : HasCompactSupport g :=
    (b.hasCompactSupport.mul_right (f' := ⇑b)).mul_right (f' := ⇑b)
  have hp : 0 < ∫ u, g u := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := c) hg
      (hg.integrable_of_hasCompactSupport hgc)
    · exact fun u => mul_nonneg (mul_nonneg b.nonneg b.nonneg) b.nonneg
    · simp [g, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  let t := r / ∫ u, g u
  refine ⟨⟨localForm (D.chart k) b t, smooth_local (D.valid k) b
    (hb.trans (subset_closure.trans (D.inside k))) t⟩, ?_⟩
  exact (realizes D k b hb t).trans (div_mul_cancel₀ r hp.ne')

end LocalForms

private lemma sign_of_full_volume {f : V → ℝ} (hi : Integrable f)
    (h : (∫ x, f x) = ∫ x, |f x|) : ∀ᵐ x ∂volume, 0 ≤ f x := by
  have hz : (∫ y, |f y| - f y) = 0 := by rw [integral_sub hi.abs hi, h, sub_self]
  have he := (integral_eq_zero_iff_of_nonneg
    (f := fun y => |f y| - f y) (fun y => sub_nonneg.mpr (le_abs_self _))
    (hi.abs.sub hi)).mp hz
  filter_upwards [he] with y hy
  change |f y| - f y = 0 at hy
  exact abs_eq_self.mp (sub_eq_zero.mp hy)

theorem OMA.solution : type_of% @OMA.S_mo_387001_c2.main := by
  constructor
  · intro M _ _ _ _ _ _ n D
    exact LocalForms.onto D
  intro X Y Z hi
  let f := signedVolume X Y Z
  change Integrable f at hi
  constructor
  · change (|∫ x, f x| = ∫ x, |f x|) ↔
      (∀ᵐ x ∂volume, 0 ≤ f x) ∨ (∀ᵐ x ∂volume, f x ≤ 0)
    constructor
    · intro h
      rcases le_total 0 (∫ x, f x) with hp | hn
      · rw [abs_of_nonneg hp] at h
        exact Or.inl (sign_of_full_volume hi h)
      · rw [abs_of_nonpos hn] at h
        have hn' := sign_of_full_volume hi.neg (by simpa [integral_neg] using h)
        exact Or.inr (hn'.mono fun x hx => neg_nonneg.mp hx)
    · rintro (hp | hn)
      · rw [abs_of_nonneg (integral_nonneg_of_ae hp)]
        exact integral_congr_ae (hp.mono fun x hx => (abs_of_nonneg hx).symm)
      · rw [abs_of_nonpos (integral_nonpos_of_ae hn), ← integral_neg]
        exact integral_congr_ae (hn.mono fun x hx => (abs_of_nonpos hx).symm)
  · intro hX hY hZ hp
    have hc : Continuous f := by
      unfold f signedVolume
      apply Continuous.matrix_det
      apply continuous_pi
      intro i
      fin_cases i
      · exact hX
      · exact hY
      · exact hZ
    constructor
    · intro h
      by_contra! hn
      exact (not_lt.mpr (integral_nonpos (f := f) hn)) h
    · rintro ⟨x, hx⟩
      exact integral_pos_of_integrable_nonneg_nonzero hc hi hp hx.ne'

end
