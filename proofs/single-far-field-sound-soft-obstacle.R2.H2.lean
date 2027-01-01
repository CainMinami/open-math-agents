import OMAReductions.R_single_far_field_sound_soft_obstacle_R2

-- Step single-far-field-sound-soft-obstacle.R2.H2: unique continuation for (Δ + k²) u = 0 in ℝ³
-- Credit: @para1lel

open Filter Topology MeasureTheory Laplacian
open scoped ContDiff BigOperators
open OMA.S_single_far_field_sound_soft_obstacle

section HelmholtzUCP

/-! ### Part 1: Coordinates on `E3`, partial derivatives, and the Laplacian -/

private noncomputable def mk3 (x y z : ℝ) : E3 :=
  WithLp.toLp 2 ![x, y, z]

private noncomputable def e0 : E3 := EuclideanSpace.single (0 : Fin 3) 1
private noncomputable def e1 : E3 := EuclideanSpace.single (1 : Fin 3) 1
private noncomputable def e2 : E3 := EuclideanSpace.single (2 : Fin 3) 1

@[simp] private lemma mk3_apply_zero (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] private lemma mk3_apply_one (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] private lemma mk3_apply_two (x y z : ℝ) : mk3 x y z 2 = z := rfl

private lemma mk3_eta (p : E3) : mk3 (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

private lemma mk3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mk3 x₁ y₁ z₁ + mk3 x₂ y₂ z₂ = mk3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  fin_cases i <;> simp [mk3]

private lemma mk3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mk3 x₁ y₁ z₁ - mk3 x₂ y₂ z₂ = mk3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp [mk3]

private lemma mk3_eq_lin (x y z : ℝ) :
    mk3 x y z = x • e0 + y • e1 + z • e2 := by
  ext i
  fin_cases i <;> simp [mk3, e0, e1, e2]

private lemma norm_sq_eq (p : E3) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_mk3_sq (x y z : ℝ) :
    ‖mk3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  simpa using norm_sq_eq (mk3 x y z)

private lemma norm_mk3_eq_sqrt (x y z : ℝ) :
    ‖mk3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (mk3 x y z)), norm_mk3_sq]

private lemma abs_coord_le_norm (p : E3) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  have h1 : (p i) ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_eq]
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  have h2 : |p i| ^ 2 ≤ ‖p‖ ^ 2 := by simpa [sq_abs] using h1
  nlinarith [abs_nonneg (p i), norm_nonneg p]

private lemma norm_le_sqrt_three_mul_max (p : E3) (r : ℝ)
    (h0 : |p 0| ≤ r) (h1 : |p 1| ≤ r) (h2 : |p 2| ≤ r) :
    ‖p‖ ≤ Real.sqrt 3 * r := by
  have hr : 0 ≤ r := le_trans (abs_nonneg _) h0
  have hsq : ‖p‖ ^ 2 ≤ (Real.sqrt 3 * r) ^ 2 := by
    rw [norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    have s0 : (p 0) ^ 2 ≤ r ^ 2 := by rw [← sq_abs (p 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 : (p 1) ^ 2 ≤ r ^ 2 := by rw [← sq_abs (p 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 : (p 2) ^ 2 ≤ r ^ 2 := by rw [← sq_abs (p 2)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith
  nlinarith [norm_nonneg p, mul_nonneg (Real.sqrt_nonneg 3) hr]

private lemma continuous_mk3 : Continuous (fun t : ℝ × ℝ × ℝ => mk3 t.1 t.2.1 t.2.2) := by
  have h : (fun t : ℝ × ℝ × ℝ => mk3 t.1 t.2.1 t.2.2) =
      fun t => t.1 • e0 + t.2.1 • e1 + t.2.2 • e2 := by
    funext t; exact mk3_eq_lin t.1 t.2.1 t.2.2
  rw [h]
  fun_prop

private lemma hasDerivAt_mk3_0 (x y z : ℝ) :
    HasDerivAt (fun t : ℝ => mk3 t y z) e0 x := by
  have h : (fun t : ℝ => mk3 t y z) = fun t => t • e0 + (y • e1 + z • e2) := by
    ext t; rw [mk3_eq_lin, add_assoc]
  rw [h]
  simpa using ((hasDerivAt_id x).smul_const e0).add_const (y • e1 + z • e2)

private lemma hasDerivAt_mk3_1 (x y z : ℝ) :
    HasDerivAt (fun t : ℝ => mk3 x t z) e1 y := by
  have h : (fun t : ℝ => mk3 x t z) = fun t => t • e1 + (x • e0 + z • e2) := by
    ext t; rw [mk3_eq_lin]; abel
  rw [h]
  simpa using ((hasDerivAt_id y).smul_const e1).add_const (x • e0 + z • e2)

private lemma hasDerivAt_mk3_2 (x y z : ℝ) :
    HasDerivAt (fun t : ℝ => mk3 x y t) e2 z := by
  have h : (fun t : ℝ => mk3 x y t) = fun t => t • e2 + (x • e0 + y • e1) := by
    ext t; rw [mk3_eq_lin]; abel
  rw [h]
  simpa using ((hasDerivAt_id z).smul_const e2).add_const (x • e0 + y • e1)

private noncomputable def pd (i : Fin 3) (f : E3 → ℂ) (p : E3) : ℂ :=
  fderiv ℝ f p (EuclideanSpace.single i 1)

private lemma hasDerivAt_comp_mk3_0 {f : E3 → ℂ} {x y z : ℝ}
    (hf : DifferentiableAt ℝ f (mk3 x y z)) :
    HasDerivAt (fun t : ℝ => f (mk3 t y z)) (pd 0 f (mk3 x y z)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_mk3_0 x y z)

private lemma hasDerivAt_comp_mk3_1 {f : E3 → ℂ} {x y z : ℝ}
    (hf : DifferentiableAt ℝ f (mk3 x y z)) :
    HasDerivAt (fun t : ℝ => f (mk3 x t z)) (pd 1 f (mk3 x y z)) y :=
  hf.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mk3_1 x y z)

private lemma hasDerivAt_comp_mk3_2 {f : E3 → ℂ} {x y z : ℝ}
    (hf : DifferentiableAt ℝ f (mk3 x y z)) :
    HasDerivAt (fun t : ℝ => f (mk3 x y t)) (pd 2 f (mk3 x y z)) z :=
  hf.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_mk3_2 x y z)

private lemma laplacian_eq_sum_pd {f : E3 → ℂ} {p : E3} (hf : ContDiffAt ℝ 2 f p) :
    Δ f p = pd 0 (pd 0 f) p + pd 1 (pd 1 f) p + pd 2 (pd 2 f) p := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)) p
  rw [hlap, Fin.sum_univ_three]
  have hterm : ∀ i : Fin 3,
      iteratedFDeriv ℝ 2 f p ![EuclideanSpace.basisFun (Fin 3) ℝ i,
        EuclideanSpace.basisFun (Fin 3) ℝ i] = pd i (pd i f) p := by
    intro i
    rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
    unfold pd
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hclm := (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).hasFDerivAt.comp p hdf.hasFDerivAt
    change _ = (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)) ∘ fderiv ℝ f) p)
      (EuclideanSpace.single i 1)
    rw [hclm.fderiv]
    rfl
  rw [hterm 0, hterm 1, hterm 2]

private lemma contDiffAt_pd {f : E3 → ℂ} {p : E3} (hf : ContDiffAt ℝ 2 f p) (i : Fin 3) :
    ContDiffAt ℝ 1 (pd i f) p := by
  unfold pd
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp p
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))

private lemma pd_mul {f g : E3 → ℂ} {p : E3}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 3) :
    pd i (fun q => f q * g q) p = pd i f p * g p + f p * pd i g p := by
  unfold pd
  change (fderiv ℝ (f * g) p) (EuclideanSpace.single i 1) = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [smul_eq_mul, mul_comm, add_comm]

private lemma pd_sub {f g : E3 → ℂ} {p : E3}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 3) :
    pd i (fun q => f q - g q) p = pd i f p - pd i g p := by
  unfold pd
  change (fderiv ℝ (f - g) p) (EuclideanSpace.single i 1) = _
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  simp

private lemma pd_add {f g : E3 → ℂ} {p : E3}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 3) :
    pd i (fun q => f q + g q) p = pd i f p + pd i g p := by
  unfold pd
  change (fderiv ℝ (f + g) p) (EuclideanSpace.single i 1) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp

private lemma pd_comp_add_left {f : E3 → ℂ} {x p : E3}
    (hf : DifferentiableAt ℝ f (x + p)) (i : Fin 3) :
    pd i (fun q => f (x + q)) p = pd i f (x + p) := by
  unfold pd
  have h1 : HasFDerivAt (fun q : E3 => x + q) (ContinuousLinearMap.id ℝ E3) p :=
    (hasFDerivAt_id p).const_add x
  change (fderiv ℝ (f ∘ fun q => x + q) p) (EuclideanSpace.single i 1) = _
  rw [(hf.hasFDerivAt.comp p h1).fderiv]
  simp

private lemma laplacian_comp_add_left {f : E3 → ℂ} {x p : E3}
    (hf : ContDiffAt ℝ 2 f (x + p)) :
    Δ (fun q => f (x + q)) p = Δ f (x + p) := by
  have hcomp : ContDiffAt ℝ 2 (fun q => f (x + q)) p :=
    hf.comp p (contDiffAt_const.add contDiffAt_id)
  rw [laplacian_eq_sum_pd hcomp, laplacian_eq_sum_pd hf]
  have heq : ∀ i : Fin 3, pd i (pd i (fun q => f (x + q))) p = pd i (pd i f) (x + p) := by
    intro i
    have hpd_eq : pd i (fun q => f (x + q)) =ᶠ[𝓝 p] fun q => pd i f (x + q) := by
      have hopen : ∀ᶠ y in 𝓝 (x + p), ContDiffAt ℝ 2 f y := hf.eventually (by norm_num)
      have hcont : ContinuousAt (fun q : E3 => x + q) p := continuousAt_const.add continuousAt_id
      filter_upwards [hcont.preimage_mem_nhds hopen] with q hq
      change ContDiffAt ℝ 2 f (x + q) at hq
      exact pd_comp_add_left (hq.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) i
    have h1 : fderiv ℝ (pd i (fun q => f (x + q))) p = fderiv ℝ (fun q => pd i f (x + q)) p :=
      hpd_eq.fderiv_eq
    change (fderiv ℝ (pd i (fun q => f (x + q))) p) (EuclideanSpace.single i 1) = _
    rw [h1]
    exact pd_comp_add_left ((contDiffAt_pd hf i).differentiableAt (by norm_num)) i
  rw [heq 0, heq 1, heq 2]

/-! ### Part 2: 3D iterated box integrals and the 6-box divergence identity -/

private noncomputable def boxInt (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (F : E3 → ℂ) : ℂ :=
  ∫ x in a₀..b₀, ∫ y in a₁..b₁, ∫ z in a₂..b₂, F (mk3 x y z)

private def boxSet (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) : Set E3 :=
  {p : E3 | p 0 ∈ Set.uIcc a₀ b₀ ∧ p 1 ∈ Set.uIcc a₁ b₁ ∧ p 2 ∈ Set.uIcc a₂ b₂}

private lemma isCompact_boxSet (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) :
    IsCompact (boxSet a₀ b₀ a₁ b₁ a₂ b₂) := by
  have h : boxSet a₀ b₀ a₁ b₁ a₂ b₂ =
      (fun t : ℝ × ℝ × ℝ => mk3 t.1 t.2.1 t.2.2) ''
        (Set.uIcc a₀ b₀ ×ˢ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂)) := by
    ext p
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨(p 0, p 1, p 2), ⟨h0, h1, h2⟩, mk3_eta p⟩
    · rintro ⟨⟨x, y, z⟩, ⟨h0, h1, h2⟩, rfl⟩
      exact ⟨h0, h1, h2⟩
  rw [h]
  exact (isCompact_uIcc.prod (isCompact_uIcc.prod isCompact_uIcc)).image continuous_mk3

private lemma continuousOn_box_integrand {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : E3 → ℂ}
    (hF : ContinuousOn F (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    ContinuousOn (fun t : ℝ × ℝ × ℝ => F (mk3 t.1 t.2.1 t.2.2))
      (Set.uIcc a₀ b₀ ×ˢ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂)) := by
  refine hF.comp continuous_mk3.continuousOn ?_
  rintro ⟨x, y, z⟩ ⟨h0, h1, h2⟩
  exact ⟨h0, h1, h2⟩

private lemma continuousOn_inner1' {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : E3 → ℂ}
    (hF : ContinuousOn F (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ z in a₂..b₂, F (mk3 p.1 p.2 z))
      (Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) := by
  have hcont := continuousOn_box_integrand hF
  have hK : IsCompact (Set.uIcc a₀ b₀ ×ˢ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂)) :=
    isCompact_uIcc.prod (isCompact_uIcc.prod isCompact_uIcc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  intro p₀ hp₀
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hcz : ContinuousOn (fun z => F (mk3 p.1 p.2 z)) (Set.uIcc a₂ b₂) :=
      hcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (fun z hz => ⟨hp.1, hp.2, hz⟩)
    exact (hcz.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact Eventually.of_forall fun z hz => hC (p.1, p.2, z) ⟨hp.1, hp.2, Set.uIoc_subset_uIcc hz⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun z hz => by
      have hz' : z ∈ Set.uIcc a₂ b₂ := Set.uIoc_subset_uIcc hz
      have h1 := hcont (p₀.1, p₀.2, z) ⟨hp₀.1, hp₀.2, hz'⟩
      have hmap : Tendsto (fun p : ℝ × ℝ => (p.1, p.2, z))
          (𝓝[Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁] p₀)
          (𝓝[Set.uIcc a₀ b₀ ×ˢ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂)] (p₀.1, p₀.2, z)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto p₀).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact ⟨hp.1, hp.2, hz'⟩
      exact Filter.Tendsto.comp (g := fun t : ℝ × ℝ × ℝ => F (mk3 t.1 t.2.1 t.2.2)) h1 hmap

private lemma intervalIntegrable_inner1 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : E3 → ℂ}
    (hF : ContinuousOn F (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) {x : ℝ} (hx : x ∈ Set.uIcc a₀ b₀) :
    IntervalIntegrable (fun y => ∫ z in a₂..b₂, F (mk3 x y z)) volume a₁ b₁ := by
  have h1 := continuousOn_inner1' hF
  have h2 : ContinuousOn (fun y => ∫ z in a₂..b₂, F (mk3 x y z)) (Set.uIcc a₁ b₁) :=
    h1.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
  exact h2.intervalIntegrable

private lemma continuousOn_inner2 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : E3 → ℂ}
    (hF : ContinuousOn F (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    ContinuousOn (fun x : ℝ => ∫ y in a₁..b₁, ∫ z in a₂..b₂, F (mk3 x y z)) (Set.uIcc a₀ b₀) := by
  have h1 := continuousOn_inner1' hF
  have hK : IsCompact (Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) := isCompact_uIcc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h1
  intro x₀ hx₀
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hcy : ContinuousOn (fun y => ∫ z in a₂..b₂, F (mk3 x y z)) (Set.uIcc a₁ b₁) :=
      h1.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
    exact (hcy.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Eventually.of_forall fun y hy => hC (x, y) ⟨hx, Set.uIoc_subset_uIcc hy⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun y hy => by
      have hy' : y ∈ Set.uIcc a₁ b₁ := Set.uIoc_subset_uIcc hy
      have hc1 := h1 (x₀, y) ⟨hx₀, hy'⟩
      have hmap : Tendsto (fun x : ℝ => (x, y)) (𝓝[Set.uIcc a₀ b₀] x₀)
          (𝓝[Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁] (x₀, y)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_id.prodMk continuous_const).tendsto x₀).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact ⟨hx, hy'⟩
      exact Filter.Tendsto.comp hc1 hmap

private lemma intervalIntegrable_inner2 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : E3 → ℂ}
    (hF : ContinuousOn F (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    IntervalIntegrable (fun x => ∫ y in a₁..b₁, ∫ z in a₂..b₂, F (mk3 x y z)) volume a₀ b₀ :=
  (continuousOn_inner2 hF).intervalIntegrable

private lemma boxInt_add {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F G : E3 → ℂ}
    (hF : ContinuousOn F (boxSet a₀ b₀ a₁ b₁ a₂ b₂))
    (hG : ContinuousOn G (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun p => F p + G p) =
      boxInt a₀ b₀ a₁ b₁ a₂ b₂ F + boxInt a₀ b₀ a₁ b₁ a₂ b₂ G := by
  unfold boxInt
  have h1 : ∀ x ∈ Set.uIcc a₀ b₀,
      (∫ y in a₁..b₁, ∫ z in a₂..b₂, (F (mk3 x y z) + G (mk3 x y z))) =
      (∫ y in a₁..b₁, ∫ z in a₂..b₂, F (mk3 x y z)) +
      (∫ y in a₁..b₁, ∫ z in a₂..b₂, G (mk3 x y z)) := by
    intro x hx
    have h2 : ∀ y ∈ Set.uIcc a₁ b₁,
        (∫ z in a₂..b₂, (F (mk3 x y z) + G (mk3 x y z))) =
        (∫ z in a₂..b₂, F (mk3 x y z)) + (∫ z in a₂..b₂, G (mk3 x y z)) := by
      intro y hy
      have hFz : ContinuousOn (fun z => F (mk3 x y z)) (Set.uIcc a₂ b₂) :=
        hF.comp (continuous_mk3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
          (fun z hz => ⟨hx, hy, hz⟩)
      have hGz : ContinuousOn (fun z => G (mk3 x y z)) (Set.uIcc a₂ b₂) :=
        hG.comp (continuous_mk3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
          (fun z hz => ⟨hx, hy, hz⟩)
      exact intervalIntegral.integral_add hFz.intervalIntegrable hGz.intervalIntegrable
    rw [intervalIntegral.integral_congr h2]
    exact intervalIntegral.integral_add (intervalIntegrable_inner1 hF hx)
      (intervalIntegrable_inner1 hG hx)
  rw [intervalIntegral.integral_congr h1]
  exact intervalIntegral.integral_add (intervalIntegrable_inner2 hF) (intervalIntegrable_inner2 hG)

private lemma swap_yz {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : E3 → ℂ}
    (hF : ContinuousOn F (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) {x : ℝ} (hx : x ∈ Set.uIcc a₀ b₀) :
    (∫ y in a₁..b₁, ∫ z in a₂..b₂, F (mk3 x y z)) =
      ∫ z in a₂..b₂, ∫ y in a₁..b₁, F (mk3 x y z) := by
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
  have hcont : ContinuousOn (fun p : ℝ × ℝ => F (mk3 x p.1 p.2))
      (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) :=
    (continuousOn_box_integrand hF).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun p hp => ⟨hx, hp.1, hp.2⟩)
  exact (hcont.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

private lemma swap_xy_inner {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : E3 → ℂ}
    (hF : ContinuousOn F (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    (∫ x in a₀..b₀, ∫ y in a₁..b₁, ∫ z in a₂..b₂, F (mk3 x y z)) =
      ∫ y in a₁..b₁, ∫ x in a₀..b₀, ∫ z in a₂..b₂, F (mk3 x y z) := by
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
  exact ((continuousOn_inner1' hF).integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

private lemma boxInt_deriv0 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : E3 → ℂ}
    (hF_diff : ∀ p ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, DifferentiableAt ℝ F p)
    (hF_pd : ContinuousOn (pd 0 F) (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    boxInt a₀ b₀ a₁ b₁ a₂ b₂ (pd 0 F) =
      ∫ y in a₁..b₁, ∫ z in a₂..b₂, (F (mk3 b₀ y z) - F (mk3 a₀ y z)) := by
  unfold boxInt
  rw [swap_xy_inner hF_pd]
  refine intervalIntegral.integral_congr fun y hy => ?_
  have hswap : (∫ x in a₀..b₀, ∫ z in a₂..b₂, pd 0 F (mk3 x y z)) =
      ∫ z in a₂..b₂, ∫ x in a₀..b₀, pd 0 F (mk3 x y z) := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    have hcont : ContinuousOn (fun p : ℝ × ℝ => pd 0 F (mk3 p.1 y p.2))
        (Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₂ b₂) :=
      (continuousOn_box_integrand hF_pd).comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, hy, hp.2⟩)
    exact (hcont.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [hswap]
  refine intervalIntegral.integral_congr fun z hz => ?_
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact hasDerivAt_comp_mk3_0 (hF_diff (mk3 x y z) ⟨hx, hy, hz⟩)
  · have hcx : ContinuousOn (fun x => pd 0 F (mk3 x y z)) (Set.uIcc a₀ b₀) :=
      (continuousOn_box_integrand hF_pd).comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
        (fun x hx => ⟨hx, hy, hz⟩)
    exact hcx.intervalIntegrable

private lemma boxInt_deriv1 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : E3 → ℂ}
    (hF_diff : ∀ p ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, DifferentiableAt ℝ F p)
    (hF_pd : ContinuousOn (pd 1 F) (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    boxInt a₀ b₀ a₁ b₁ a₂ b₂ (pd 1 F) =
      ∫ x in a₀..b₀, ∫ z in a₂..b₂, (F (mk3 x b₁ z) - F (mk3 x a₁ z)) := by
  unfold boxInt
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [swap_yz hF_pd hx]
  refine intervalIntegral.integral_congr fun z hz => ?_
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y hy
    exact hasDerivAt_comp_mk3_1 (hF_diff (mk3 x y z) ⟨hx, hy, hz⟩)
  · have hcy : ContinuousOn (fun y => pd 1 F (mk3 x y z)) (Set.uIcc a₁ b₁) :=
      (continuousOn_box_integrand hF_pd).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        (fun y hy => ⟨hx, hy, hz⟩)
    exact hcy.intervalIntegrable

private lemma boxInt_deriv2 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F : E3 → ℂ}
    (hF_diff : ∀ p ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, DifferentiableAt ℝ F p)
    (hF_pd : ContinuousOn (pd 2 F) (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    boxInt a₀ b₀ a₁ b₁ a₂ b₂ (pd 2 F) =
      ∫ x in a₀..b₀, ∫ y in a₁..b₁, (F (mk3 x y b₂) - F (mk3 x y a₂)) := by
  unfold boxInt
  refine intervalIntegral.integral_congr fun x hx => ?_
  refine intervalIntegral.integral_congr fun y hy => ?_
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro z hz
    exact hasDerivAt_comp_mk3_2 (hF_diff (mk3 x y z) ⟨hx, hy, hz⟩)
  · have hcz : ContinuousOn (fun z => pd 2 F (mk3 x y z)) (Set.uIcc a₂ b₂) :=
      (continuousOn_box_integrand hF_pd).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (fun z hz => ⟨hx, hy, hz⟩)
    exact hcz.intervalIntegrable

private lemma boxInt_div {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {F0 F1 F2 : E3 → ℂ}
    (h0 : ∀ p ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, DifferentiableAt ℝ F0 p)
    (h1 : ∀ p ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, DifferentiableAt ℝ F1 p)
    (h2 : ∀ p ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, DifferentiableAt ℝ F2 p)
    (hc0 : ContinuousOn (pd 0 F0) (boxSet a₀ b₀ a₁ b₁ a₂ b₂))
    (hc1 : ContinuousOn (pd 1 F1) (boxSet a₀ b₀ a₁ b₁ a₂ b₂))
    (hc2 : ContinuousOn (pd 2 F2) (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p) =
      (∫ y in a₁..b₁, ∫ z in a₂..b₂, (F0 (mk3 b₀ y z) - F0 (mk3 a₀ y z))) +
      (∫ x in a₀..b₀, ∫ z in a₂..b₂, (F1 (mk3 x b₁ z) - F1 (mk3 x a₁ z))) +
      (∫ x in a₀..b₀, ∫ y in a₁..b₁, (F2 (mk3 x y b₂) - F2 (mk3 x y a₂))) := by
  rw [boxInt_add (F := fun p => pd 0 F0 p + pd 1 F1 p) (hc0.add hc1) hc2, boxInt_add hc0 hc1,
    boxInt_deriv0 h0 hc0, boxInt_deriv1 h1 hc1, boxInt_deriv2 h2 hc2]

private noncomputable def shellInt (ε M : ℝ) (H : E3 → ℂ) : ℂ :=
  boxInt (-M) (-ε) (-M) M (-M) M H +
  boxInt ε M (-M) M (-M) M H +
  boxInt (-ε) ε (-M) (-ε) (-M) M H +
  boxInt (-ε) ε ε M (-M) M H +
  boxInt (-ε) ε (-ε) ε (-M) (-ε) H +
  boxInt (-ε) ε (-ε) ε ε M H

private lemma integral_split_three {a b c d : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc a d)) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (∫ t in a..d, f t) = (∫ t in a..b, f t) + (∫ t in b..c, f t) + (∫ t in c..d, f t) := by
  have h1 : IntervalIntegrable f volume a b :=
    (hf.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl (le_trans hbc hcd))).intervalIntegrable
  have h2 : IntervalIntegrable f volume b c :=
    (hf.mono (by rw [Set.uIcc_of_le hbc]; exact Set.Icc_subset_Icc hab hcd)).intervalIntegrable
  have h3 : IntervalIntegrable f volume c d :=
    (hf.mono (by rw [Set.uIcc_of_le hcd]; exact Set.Icc_subset_Icc (le_trans hab hbc) le_rfl)).intervalIntegrable
  have h12 : IntervalIntegrable f volume a c := h1.trans h2
  rw [← intervalIntegral.integral_add_adjacent_intervals h12 h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma shellInt_eq_boxInt_of_zero_inner {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M)
    {H : E3 → ℂ} (hH : ContinuousOn H (boxSet (-M) M (-M) M (-M) M))
    (hzero : ∀ p ∈ boxSet (-ε) ε (-ε) ε (-ε) ε, H p = 0) :
    shellInt ε M H = boxInt (-M) M (-M) M (-M) M H := by
  have hMle : -M ≤ -ε := by linarith
  have hεle : -ε ≤ ε := by linarith
  have hεMle : ε ≤ M := hεM.le
  have hbox_sub : ∀ a₀ b₀ a₁ b₁ a₂ b₂,
      -M ≤ a₀ → a₀ ≤ b₀ → b₀ ≤ M → -M ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ M → -M ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ M →
      boxSet a₀ b₀ a₁ b₁ a₂ b₂ ⊆ boxSet (-M) M (-M) M (-M) M := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ ha₀ hab₀ hb₀ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ p ⟨h0, h1, h2⟩
    rw [Set.uIcc_of_le hab₀] at h0
    rw [Set.uIcc_of_le hab₁] at h1
    rw [Set.uIcc_of_le hab₂] at h2
    refine ⟨?_, ?_, ?_⟩ <;> rw [Set.uIcc_of_le (by linarith)]
    · exact ⟨le_trans ha₀ h0.1, le_trans h0.2 hb₀⟩
    · exact ⟨le_trans ha₁ h1.1, le_trans h1.2 hb₁⟩
    · exact ⟨le_trans ha₂ h2.1, le_trans h2.2 hb₂⟩
  have hinner_zero : boxInt (-ε) ε (-ε) ε (-ε) ε H = 0 := by
    unfold boxInt
    have h1 : ∀ x ∈ Set.uIcc (-ε) ε,
        (∫ y in (-ε)..ε, ∫ z in (-ε)..ε, H (mk3 x y z)) = 0 := by
      intro x hx
      have h2 : ∀ y ∈ Set.uIcc (-ε) ε, (∫ z in (-ε)..ε, H (mk3 x y z)) = 0 := by
        intro y hy
        rw [intervalIntegral.integral_congr (fun z hz => hzero (mk3 x y z) ⟨hx, hy, hz⟩)]
        simp
      rw [intervalIntegral.integral_congr h2]
      simp
    rw [intervalIntegral.integral_congr h1]
    simp
  have hz_split : boxInt (-ε) ε (-ε) ε (-M) M H =
      boxInt (-ε) ε (-ε) ε (-M) (-ε) H + boxInt (-ε) ε (-ε) ε ε M H := by
    have hz0 : boxInt (-ε) ε (-ε) ε (-M) M H =
        boxInt (-ε) ε (-ε) ε (-M) (-ε) H + boxInt (-ε) ε (-ε) ε (-ε) ε H +
        boxInt (-ε) ε (-ε) ε ε M H := by
      unfold boxInt
      have h_inner : ∀ x ∈ Set.uIcc (-ε) ε,
          (∫ y in (-ε)..ε, ∫ z in (-M)..M, H (mk3 x y z)) =
          (∫ y in (-ε)..ε, ∫ z in (-M)..(-ε), H (mk3 x y z)) +
          (∫ y in (-ε)..ε, ∫ z in (-ε)..ε, H (mk3 x y z)) +
          (∫ y in (-ε)..ε, ∫ z in ε..M, H (mk3 x y z)) := by
        intro x hx
        have h_z : ∀ y ∈ Set.uIcc (-ε) ε,
            (∫ z in (-M)..M, H (mk3 x y z)) =
            (∫ z in (-M)..(-ε), H (mk3 x y z)) + (∫ z in (-ε)..ε, H (mk3 x y z)) +
            (∫ z in ε..M, H (mk3 x y z)) := by
          intro y hy
          have hcz : ContinuousOn (fun z => H (mk3 x y z)) (Set.Icc (-M) M) := by
            refine hH.comp (continuous_mk3.comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn ?_
            intro z hz
            have hx' : x ∈ Set.uIcc (-M) M := by
              rw [Set.uIcc_of_le hεle] at hx; rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have hy' : y ∈ Set.uIcc (-M) M := by
              rw [Set.uIcc_of_le hεle] at hy; rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
            exact ⟨hx', hy', by rwa [Set.uIcc_of_le (by linarith)]⟩
          exact integral_split_three hcz hMle hεle hεMle
        rw [intervalIntegral.integral_congr h_z]
        have hi1 := intervalIntegrable_inner1 (hH.mono (hbox_sub (-ε) ε (-ε) ε (-M) (-ε)
          (by linarith) hεle (by linarith) (by linarith) hεle (by linarith) le_rfl hMle (by linarith))) hx
        have hi2 := intervalIntegrable_inner1 (hH.mono (hbox_sub (-ε) ε (-ε) ε (-ε) ε
          (by linarith) hεle (by linarith) (by linarith) hεle (by linarith) (by linarith) hεle (by linarith))) hx
        have hi3 := intervalIntegrable_inner1 (hH.mono (hbox_sub (-ε) ε (-ε) ε ε M
          (by linarith) hεle (by linarith) (by linarith) hεle (by linarith) (by linarith) hεMle le_rfl)) hx
        rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
      rw [intervalIntegral.integral_congr h_inner]
      have ho1 := intervalIntegrable_inner2 (hH.mono (hbox_sub (-ε) ε (-ε) ε (-M) (-ε)
        (by linarith) hεle (by linarith) (by linarith) hεle (by linarith) le_rfl hMle (by linarith)))
      have ho2 := intervalIntegrable_inner2 (hH.mono (hbox_sub (-ε) ε (-ε) ε (-ε) ε
        (by linarith) hεle (by linarith) (by linarith) hεle (by linarith) (by linarith) hεle (by linarith)))
      have ho3 := intervalIntegrable_inner2 (hH.mono (hbox_sub (-ε) ε (-ε) ε ε M
        (by linarith) hεle (by linarith) (by linarith) hεle (by linarith) (by linarith) hεMle le_rfl))
      rw [intervalIntegral.integral_add (ho1.add ho2) ho3, intervalIntegral.integral_add ho1 ho2]
    rw [hz0, hinner_zero, add_zero]
  have hy_split : boxInt (-ε) ε (-M) M (-M) M H =
      boxInt (-ε) ε (-M) (-ε) (-M) M H + boxInt (-ε) ε (-ε) ε (-M) M H +
      boxInt (-ε) ε ε M (-M) M H := by
    unfold boxInt
    have h_inner : ∀ x ∈ Set.uIcc (-ε) ε,
        (∫ y in (-M)..M, ∫ z in (-M)..M, H (mk3 x y z)) =
        (∫ y in (-M)..(-ε), ∫ z in (-M)..M, H (mk3 x y z)) +
        (∫ y in (-ε)..ε, ∫ z in (-M)..M, H (mk3 x y z)) +
        (∫ y in ε..M, ∫ z in (-M)..M, H (mk3 x y z)) := by
      intro x hx
      have hcy : ContinuousOn (fun y => ∫ z in (-M)..M, H (mk3 x y z)) (Set.Icc (-M) M) := by
        have h1 := continuousOn_inner1' hH
        refine h1.comp (continuous_const.prodMk continuous_id).continuousOn ?_
        intro y hy
        have hx' : x ∈ Set.uIcc (-M) M := by
          rw [Set.uIcc_of_le hεle] at hx; rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact ⟨hx', by rwa [Set.uIcc_of_le (by linarith)]⟩
      exact integral_split_three hcy hMle hεle hεMle
    rw [intervalIntegral.integral_congr h_inner]
    have ho1 := intervalIntegrable_inner2 (hH.mono (hbox_sub (-ε) ε (-M) (-ε) (-M) M
      (by linarith) hεle (by linarith) le_rfl hMle (by linarith) le_rfl (by linarith) le_rfl))
    have ho2 := intervalIntegrable_inner2 (hH.mono (hbox_sub (-ε) ε (-ε) ε (-M) M
      (by linarith) hεle (by linarith) (by linarith) hεle (by linarith) le_rfl (by linarith) le_rfl))
    have ho3 := intervalIntegrable_inner2 (hH.mono (hbox_sub (-ε) ε ε M (-M) M
      (by linarith) hεle (by linarith) (by linarith) hεMle le_rfl le_rfl (by linarith) le_rfl))
    rw [intervalIntegral.integral_add (ho1.add ho2) ho3, intervalIntegral.integral_add ho1 ho2]
  have hx_split : boxInt (-M) M (-M) M (-M) M H =
      boxInt (-M) (-ε) (-M) M (-M) M H + boxInt (-ε) ε (-M) M (-M) M H +
      boxInt ε M (-M) M (-M) M H := by
    unfold boxInt
    have hcx : ContinuousOn (fun x => ∫ y in (-M)..M, ∫ z in (-M)..M, H (mk3 x y z)) (Set.Icc (-M) M) := by
      simpa [Set.uIcc_of_le (show -M ≤ M by linarith)] using continuousOn_inner2 hH
    exact integral_split_three hcx hMle hεle hεMle
  unfold shellInt
  rw [hx_split, hy_split, hz_split]
  ring

private lemma shellInt_div_of_vanish_outer {ε M : ℝ} (hε : 0 < ε) (hεM : ε < M)
    {F0 F1 F2 : E3 → ℂ}
    (h0 : ∀ p : E3, p ≠ 0 → ContDiffAt ℝ 1 F0 p)
    (h1 : ∀ p : E3, p ≠ 0 → ContDiffAt ℝ 1 F1 p)
    (h2 : ∀ p : E3, p ≠ 0 → ContDiffAt ℝ 1 F2 p)
    (hout0 : ∀ y z : ℝ, F0 (mk3 (-M) y z) = 0 ∧ F0 (mk3 M y z) = 0)
    (hout1 : ∀ x z : ℝ, F1 (mk3 x (-M) z) = 0 ∧ F1 (mk3 x M z) = 0)
    (hout2 : ∀ x y : ℝ, F2 (mk3 x y (-M)) = 0 ∧ F2 (mk3 x y M) = 0) :
    shellInt ε M (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p) =
      -(∫ y in (-ε)..ε, ∫ z in (-ε)..ε, (F0 (mk3 ε y z) - F0 (mk3 (-ε) y z))) -
      (∫ x in (-ε)..ε, ∫ z in (-ε)..ε, (F1 (mk3 x ε z) - F1 (mk3 x (-ε) z))) -
      (∫ x in (-ε)..ε, ∫ y in (-ε)..ε, (F2 (mk3 x y ε) - F2 (mk3 x y (-ε)))) := by
  have hMle : -M ≤ -ε := by linarith
  have hεle : -ε ≤ ε := by linarith
  have hεMle : ε ≤ M := hεM.le
  have hne_box : ∀ a₀ b₀ a₁ b₁ a₂ b₂,
      (∀ p ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, p ≠ 0) →
      boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p) =
        (∫ y in a₁..b₁, ∫ z in a₂..b₂, (F0 (mk3 b₀ y z) - F0 (mk3 a₀ y z))) +
        (∫ x in a₀..b₀, ∫ z in a₂..b₂, (F1 (mk3 x b₁ z) - F1 (mk3 x a₁ z))) +
        (∫ x in a₀..b₀, ∫ y in a₁..b₁, (F2 (mk3 x y b₂) - F2 (mk3 x y a₂))) := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ hne
    have hpd_cont : ∀ {F : E3 → ℂ}, (∀ p, p ≠ 0 → ContDiffAt ℝ 1 F p) → ∀ i : Fin 3,
        ContinuousOn (pd i F) (boxSet a₀ b₀ a₁ b₁ a₂ b₂) := by
      intro F hF i p hp
      have hc : ContinuousAt (pd i F) p :=
        ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
          ((hF p (hne p hp)).continuousAt_fderiv (by norm_num)))
      exact hc.continuousWithinAt
    exact boxInt_div
      (fun p hp => (h0 p (hne p hp)).differentiableAt (by norm_num))
      (fun p hp => (h1 p (hne p hp)).differentiableAt (by norm_num))
      (fun p hp => (h2 p (hne p hp)).differentiableAt (by norm_num))
      (hpd_cont h0 0) (hpd_cont h1 1) (hpd_cont h2 2)
  have hB1 := hne_box (-M) (-ε) (-M) M (-M) M (fun p hp hp0 => by
    have := hp.1; rw [Set.uIcc_of_le hMle, hp0] at this; simp at this; linarith)
  have hB2 := hne_box ε M (-M) M (-M) M (fun p hp hp0 => by
    have := hp.1; rw [Set.uIcc_of_le hεMle, hp0] at this; simp at this; linarith)
  have hB3 := hne_box (-ε) ε (-M) (-ε) (-M) M (fun p hp hp0 => by
    have := hp.2.1; rw [Set.uIcc_of_le hMle, hp0] at this; simp at this; linarith)
  have hB4 := hne_box (-ε) ε ε M (-M) M (fun p hp hp0 => by
    have := hp.2.1; rw [Set.uIcc_of_le hεMle, hp0] at this; simp at this; linarith)
  have hB5 := hne_box (-ε) ε (-ε) ε (-M) (-ε) (fun p hp hp0 => by
    have := hp.2.2; rw [Set.uIcc_of_le hMle, hp0] at this; simp at this; linarith)
  have hB6 := hne_box (-ε) ε (-ε) ε ε M (fun p hp hp0 => by
    have := hp.2.2; rw [Set.uIcc_of_le hεMle, hp0] at this; simp at this; linarith)
  -- Helper: zero outer boundary terms
  have hz1 : ∀ a b, (∫ x in a..b, ∫ z in (-M)..M, (F1 (mk3 x M z) - F1 (mk3 x (-M) z))) = 0 := by
    intro a b; simp [hout1]
  have hz2 : ∀ a b c d, (∫ x in a..b, ∫ y in c..d, (F2 (mk3 x y M) - F2 (mk3 x y (-M)))) = 0 := by
    intro a b c d; simp [hout2]
  -- Simplify B1..B6 outer faces
  have hB1' : boxInt (-M) (-ε) (-M) M (-M) M (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p) =
      ∫ y in (-M)..M, ∫ z in (-M)..M, F0 (mk3 (-ε) y z) := by
    rw [hB1, hz1, hz2]; simp [hout0]
  have hB2' : boxInt ε M (-M) M (-M) M (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p) =
      ∫ y in (-M)..M, ∫ z in (-M)..M, -(F0 (mk3 ε y z)) := by
    rw [hB2, hz1, hz2]; simp [hout0]
  have hB3' : boxInt (-ε) ε (-M) (-ε) (-M) M (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p) =
      (∫ y in (-M)..(-ε), ∫ z in (-M)..M, (F0 (mk3 ε y z) - F0 (mk3 (-ε) y z))) +
      (∫ x in (-ε)..ε, ∫ z in (-M)..M, F1 (mk3 x (-ε) z)) := by
    rw [hB3, hz2]; simp [hout1]
  have hB4' : boxInt (-ε) ε ε M (-M) M (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p) =
      (∫ y in ε..M, ∫ z in (-M)..M, (F0 (mk3 ε y z) - F0 (mk3 (-ε) y z))) +
      (∫ x in (-ε)..ε, ∫ z in (-M)..M, -(F1 (mk3 x ε z))) := by
    rw [hB4, hz2]; simp [hout1]
  have hB5' : boxInt (-ε) ε (-ε) ε (-M) (-ε) (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p) =
      (∫ y in (-ε)..ε, ∫ z in (-M)..(-ε), (F0 (mk3 ε y z) - F0 (mk3 (-ε) y z))) +
      (∫ x in (-ε)..ε, ∫ z in (-M)..(-ε), (F1 (mk3 x ε z) - F1 (mk3 x (-ε) z))) +
      (∫ x in (-ε)..ε, ∫ y in (-ε)..ε, F2 (mk3 x y (-ε))) := by
    rw [hB5]; simp [hout2]
  have hB6' : boxInt (-ε) ε (-ε) ε ε M (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p) =
      (∫ y in (-ε)..ε, ∫ z in ε..M, (F0 (mk3 ε y z) - F0 (mk3 (-ε) y z))) +
      (∫ x in (-ε)..ε, ∫ z in ε..M, (F1 (mk3 x ε z) - F1 (mk3 x (-ε) z))) +
      (∫ x in (-ε)..ε, ∫ y in (-ε)..ε, -(F2 (mk3 x y ε))) := by
    rw [hB6]; simp [hout2]
  -- Continuity of the 2D face integrands (all lie in {p ≠ 0}!)
  have hcont_F0 : ∀ c : ℝ, c ≠ 0 → Continuous (fun p : ℝ × ℝ => F0 (mk3 c p.1 p.2)) := by
    intro c hc
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hne : mk3 c p.1 p.2 ≠ 0 := fun h => hc (by simpa using congrArg (fun q : E3 => q 0) h)
    exact ContinuousAt.comp (g := F0) (f := fun q : ℝ × ℝ => mk3 c q.1 q.2)
      (h0 _ hne).continuousAt
      (continuous_mk3.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hcont_F1 : ∀ c : ℝ, c ≠ 0 → Continuous (fun p : ℝ × ℝ => F1 (mk3 p.1 c p.2)) := by
    intro c hc
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hne : mk3 p.1 c p.2 ≠ 0 := fun h => hc (by simpa using congrArg (fun q : E3 => q 1) h)
    exact ContinuousAt.comp (g := F1) (f := fun q : ℝ × ℝ => mk3 q.1 c q.2)
      (h1 _ hne).continuousAt
      (continuous_mk3.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).continuousAt
  have hcont_F2 : ∀ c : ℝ, c ≠ 0 → Continuous (fun p : ℝ × ℝ => F2 (mk3 p.1 p.2 c)) := by
    intro c hc
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hne : mk3 p.1 p.2 c ≠ 0 := fun h => hc (by simpa using congrArg (fun q : E3 => q 2) h)
    exact ContinuousAt.comp (g := F2) (f := fun q : ℝ × ℝ => mk3 q.1 q.2 c)
      (h2 _ hne).continuousAt
      (continuous_mk3.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousAt
  have h2d_sub : ∀ {G H : ℝ × ℝ → ℂ}, Continuous G → Continuous H → ∀ a b c d : ℝ,
      (∫ u in a..b, ∫ v in c..d, H (u, v)) + (∫ u in a..b, ∫ v in c..d, -(G (u, v))) =
      -(∫ u in a..b, ∫ v in c..d, (G (u, v) - H (u, v))) := by
    intro G H hG hH a b c d
    have hiG : ∀ u, IntervalIntegrable (fun v => G (u, v)) volume c d := fun u =>
      (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d
    have hiH : ∀ u, IntervalIntegrable (fun v => H (u, v)) volume c d := fun u =>
      (hH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d
    have hoG : IntervalIntegrable (fun u => ∫ v in c..d, G (u, v)) volume a b := by
      have : Continuous (fun u => ∫ v in c..d, G (u, v)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun u v => G (u, v)) hG c d
      exact this.intervalIntegrable a b
    have hoH : IntervalIntegrable (fun u => ∫ v in c..d, H (u, v)) volume a b := by
      have : Continuous (fun u => ∫ v in c..d, H (u, v)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun u v => H (u, v)) hH c d
      exact this.intervalIntegrable a b
    have hstep1 : (∫ u in a..b, ∫ v in c..d, -(G (u, v))) =
        -(∫ u in a..b, ∫ v in c..d, G (u, v)) := by
      simp_rw [intervalIntegral.integral_neg]
    have hstep2 : (∫ u in a..b, ∫ v in c..d, (G (u, v) - H (u, v))) =
        (∫ u in a..b, ∫ v in c..d, G (u, v)) - (∫ u in a..b, ∫ v in c..d, H (u, v)) := by
      simp_rw [intervalIntegral.integral_sub (hiG _) (hiH _)]
      exact intervalIntegral.integral_sub hoG hoH
    rw [hstep1, hstep2]; ring
  have h2d_split_outer : ∀ {D : ℝ × ℝ → ℂ}, Continuous D →
      (∫ u in (-M)..M, ∫ v in (-M)..M, D (u, v)) =
      (∫ u in (-M)..(-ε), ∫ v in (-M)..M, D (u, v)) +
      (∫ u in (-ε)..ε, ∫ v in (-M)..M, D (u, v)) +
      (∫ u in ε..M, ∫ v in (-M)..M, D (u, v)) := by
    intro D hD
    have hc : Continuous (fun u => ∫ v in (-M)..M, D (u, v)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u v => D (u, v)) hD (-M) M
    exact integral_split_three hc.continuousOn hMle hεle hεMle
  have h2d_split_inner : ∀ {D : ℝ × ℝ → ℂ}, Continuous D →
      (∫ u in (-ε)..ε, ∫ v in (-M)..M, D (u, v)) =
      (∫ u in (-ε)..ε, ∫ v in (-M)..(-ε), D (u, v)) +
      (∫ u in (-ε)..ε, ∫ v in (-ε)..ε, D (u, v)) +
      (∫ u in (-ε)..ε, ∫ v in ε..M, D (u, v)) := by
    intro D hD
    have hi : ∀ u, (∫ v in (-M)..M, D (u, v)) =
        (∫ v in (-M)..(-ε), D (u, v)) + (∫ v in (-ε)..ε, D (u, v)) +
        (∫ v in ε..M, D (u, v)) := fun u =>
      integral_split_three (hD.comp (continuous_const.prodMk continuous_id)).continuousOn
        hMle hεle hεMle
    simp_rw [hi]
    have c1 : IntervalIntegrable (fun u => ∫ v in (-M)..(-ε), D (u, v)) volume (-ε) ε :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun u v => D (u, v)) hD (-M) (-ε)).intervalIntegrable (-ε) ε
    have c2 : IntervalIntegrable (fun u => ∫ v in (-ε)..ε, D (u, v)) volume (-ε) ε :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun u v => D (u, v)) hD (-ε) ε).intervalIntegrable (-ε) ε
    have c3 : IntervalIntegrable (fun u => ∫ v in ε..M, D (u, v)) volume (-ε) ε :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun u v => D (u, v)) hD ε M).intervalIntegrable (-ε) ε
    rw [intervalIntegral.integral_add (c1.add c2) c3, intervalIntegral.integral_add c1 c2]
  have hD0_cont : Continuous (fun p : ℝ × ℝ => F0 (mk3 ε p.1 p.2) - F0 (mk3 (-ε) p.1 p.2)) :=
    (hcont_F0 ε hε.ne').sub (hcont_F0 (-ε) (neg_ne_zero.mpr hε.ne'))
  have hD1_cont : Continuous (fun p : ℝ × ℝ => F1 (mk3 p.1 ε p.2) - F1 (mk3 p.1 (-ε) p.2)) :=
    (hcont_F1 ε hε.ne').sub (hcont_F1 (-ε) (neg_ne_zero.mpr hε.ne'))
  have h0_sum := h2d_sub (hcont_F0 ε hε.ne') (hcont_F0 (-ε) (neg_ne_zero.mpr hε.ne')) (-M) M (-M) M
  have h1_sum := h2d_sub (hcont_F1 ε hε.ne') (hcont_F1 (-ε) (neg_ne_zero.mpr hε.ne')) (-ε) ε (-M) M
  have h2_sum := h2d_sub (hcont_F2 ε hε.ne') (hcont_F2 (-ε) (neg_ne_zero.mpr hε.ne')) (-ε) ε (-ε) ε
  have h0_sp1 := h2d_split_outer hD0_cont
  have h0_sp2 := h2d_split_inner hD0_cont
  have h1_sp := h2d_split_inner hD1_cont
  unfold shellInt
  rw [hB1', hB2', hB3', hB4', hB5', hB6']
  linear_combination h0_sum - h0_sp1 - h0_sp2 + h1_sum - h1_sp + h2_sum

/-! ### Part 3: Helmholtz fundamental solution `cos(k ‖p‖) / (4 π ‖p‖)` and cube-face limit -/

private noncomputable def helmPhi (k : ℝ) (p : E3) : ℂ :=
  ((Real.cos (k * ‖p‖) / (4 * Real.pi * ‖p‖) : ℝ) : ℂ)

private noncomputable def helmPhiReal (k : ℝ) (p : E3) : ℝ :=
  Real.cos (k * ‖p‖) / (4 * Real.pi * ‖p‖)

private lemma helmPhi_eq_ofReal (k : ℝ) (p : E3) : helmPhi k p = (helmPhiReal k p : ℂ) := rfl

private lemma contDiffAt_norm_sq (p : E3) : ContDiffAt ℝ ∞ (fun q : E3 => ‖q‖ ^ 2) p := by
  have h : (fun q : E3 => ‖q‖ ^ 2) = fun q => (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 := by
    ext q; exact norm_sq_eq q
  rw [h]
  have h0 : ContDiff ℝ ∞ (fun q : E3 => q 0) := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun q : E3 => q 1) := (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ (fun q : E3 => q 2) := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  exact (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).contDiffAt

private lemma contDiffAt_norm_ne_zero {p : E3} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E3 => ‖q‖) p := by
  have h : (fun q : E3 => ‖q‖) = fun q => Real.sqrt (‖q‖ ^ 2) := by
    ext q; exact (Real.sqrt_sq (norm_nonneg q)).symm
  rw [h]
  have hne : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  exact (Real.contDiffAt_sqrt hne).comp p (contDiffAt_norm_sq p)

private lemma contDiffAt_helmPhi {k : ℝ} {p : E3} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (helmPhi k) p := by
  have hn := contDiffAt_norm_ne_zero hp
  have hden : 4 * Real.pi * ‖p‖ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (norm_ne_zero_iff.mpr hp)
  have hr : ContDiffAt ℝ ∞ (helmPhiReal k) p :=
    (Real.contDiff_cos.contDiffAt.comp p (contDiffAt_const.mul hn)).div
      (contDiffAt_const.mul hn) hden
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p hr

private lemma hasDerivAt_helmPhi_radial (k r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => Real.cos (k * t) / (4 * Real.pi * t))
      (-(Real.cos (k * r) + k * r * Real.sin (k * r)) / (4 * Real.pi * r ^ 2)) r := by
  have hmul : HasDerivAt (fun t : ℝ => k * t) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (k * t)) (-Real.sin (k * r) * k) r :=
    (Real.hasDerivAt_cos (k * r)).comp r hmul
  have h2 : HasDerivAt (fun t : ℝ => 4 * Real.pi * t) (4 * Real.pi) r := by
    simpa using (hasDerivAt_id r).const_mul (4 * Real.pi)
  have hden : 4 * Real.pi * r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hr.ne'
  refine (h1.div h2 hden).congr_deriv ?_
  field_simp [hr.ne', Real.pi_ne_zero]
  ring

private lemma pd_helmPhi {k : ℝ} {p : E3} (hp : p ≠ 0) (i : Fin 3) :
    pd i (helmPhi k) p =
      (((-(Real.cos (k * ‖p‖) + k * ‖p‖ * Real.sin (k * ‖p‖)) * p i /
        (4 * Real.pi * ‖p‖ ^ 3)) : ℝ) : ℂ) := by
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hline : HasDerivAt (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖) (p i / ‖p‖) 0 := by
    have hsq_eq : (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖ ^ 2) =
        fun t => ‖p‖ ^ 2 + 2 * p i * t + t ^ 2 := by
      ext t
      rw [norm_sq_eq, norm_sq_eq]
      fin_cases i <;> simp <;> ring
    have hsq_d : HasDerivAt (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖ ^ 2) (2 * p i) 0 := by
      rw [hsq_eq]
      have h1 : HasDerivAt (fun t : ℝ => ‖p‖ ^ 2 + 2 * p i * t + t ^ 2)
          (0 + 2 * p i * 1 + 2 * (0 : ℝ) ^ 1) (0 : ℝ) :=
        ((hasDerivAt_const (0 : ℝ) (‖p‖ ^ 2)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * p i))).add
          (by simpa using hasDerivAt_pow 2 (0 : ℝ))
      exact h1.congr_deriv (by ring)
    have hne : ‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2 ≠ 0 := by
      simpa using pow_ne_zero 2 hpos.ne'
    have hsqrt : HasDerivAt (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖)
        (1 / (2 * Real.sqrt (‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2)) * (2 * p i)) (0 : ℝ) := by
      have h0 := (Real.hasDerivAt_sqrt hne).comp (0 : ℝ) hsq_d
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h0
    refine hsqrt.congr_deriv ?_
    simp only [zero_smul, add_zero, Real.sqrt_sq hpos.le]
    field_simp [hpos.ne']
  have hcomp : HasDerivAt (fun t : ℝ => helmPhiReal k (p + t • EuclideanSpace.single i 1))
      ((-(Real.cos (k * ‖p‖) + k * ‖p‖ * Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 2)) *
        (p i / ‖p‖)) (0 : ℝ) := by
    have hrad := hasDerivAt_helmPhi_radial k ‖p‖ hpos
    have hrad' : HasDerivAt (fun t : ℝ => Real.cos (k * t) / (4 * Real.pi * t))
        (-(Real.cos (k * ‖p‖) + k * ‖p‖ * Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 2))
        ‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ := by
      simpa using hrad
    have hline' : HasDerivAt (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖) (p i / ‖p‖) (0 : ℝ) := hline
    simpa only [Function.comp_def, helmPhiReal] using hrad'.comp (0 : ℝ) hline'
  have hcompC : HasDerivAt (fun t : ℝ => helmPhi k (p + t • EuclideanSpace.single i 1))
      ((((-(Real.cos (k * ‖p‖) + k * ‖p‖ * Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 2)) *
        (p i / ‖p‖)) : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hpd_d : HasDerivAt (fun t : ℝ => helmPhi k (p + t • EuclideanSpace.single i 1))
      (pd i (helmPhi k) p) 0 := by
    have h1 : HasFDerivAt (helmPhi k) (fderiv ℝ (helmPhi k) p) (p + (0 : ℝ) • EuclideanSpace.single i 1) := by
      simpa using ((contDiffAt_helmPhi (k := k) hp).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add p
    exact h1.comp_hasDerivAt (0 : ℝ) h2
  rw [hpd_d.unique hcompC]
  congr 1
  field_simp [hpos.ne', Real.pi_ne_zero]

private lemma laplacian_helmPhi {k : ℝ} {p : E3} (hp : p ≠ 0) :
    Δ (helmPhi k) p + (k : ℂ) ^ 2 * helmPhi k p = 0 := by
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hcd2 : ContDiffAt ℝ 2 (helmPhi k) p :=
    (contDiffAt_helmPhi (k := k) hp).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [laplacian_eq_sum_pd hcd2]
  have h2nd : ∀ i : Fin 3,
      pd i (pd i (helmPhi k)) p =
        (((-(Real.cos (k * ‖p‖) + k * ‖p‖ * Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 3) +
          (3 * Real.cos (k * ‖p‖) + 3 * k * ‖p‖ * Real.sin (k * ‖p‖) -
            k ^ 2 * ‖p‖ ^ 2 * Real.cos (k * ‖p‖)) * (p i) ^ 2 / (4 * Real.pi * ‖p‖ ^ 5)) : ℝ) : ℂ) := by
    intro i
    let g : E3 → ℝ := fun q =>
      -(Real.cos (k * ‖q‖) + k * ‖q‖ * Real.sin (k * ‖q‖)) * q i / (4 * Real.pi * ‖q‖ ^ 3)
    have hpd_ev : pd i (helmPhi k) =ᶠ[𝓝 p] fun q => (g q : ℂ) := by
      have hne : ∀ᶠ q in 𝓝 p, q ≠ 0 := isOpen_ne.mem_nhds hp
      filter_upwards [hne] with q hq
      exact pd_helmPhi hq i
    have hpd_eq : pd i (pd i (helmPhi k)) p = pd i (fun q => (g q : ℂ)) p := by
      change (fderiv ℝ (pd i (helmPhi k)) p) (EuclideanSpace.single i 1) =
        (fderiv ℝ (fun q => (g q : ℂ)) p) (EuclideanSpace.single i 1)
      rw [hpd_ev.fderiv_eq]
    rw [hpd_eq]
    -- Compute directional derivative of g along e_i at 0
    have hline_n : HasDerivAt (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖) (p i / ‖p‖) (0 : ℝ) := by
      have hsq_eq : (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖ ^ 2) =
          fun t => ‖p‖ ^ 2 + 2 * p i * t + t ^ 2 := by
        ext t; rw [norm_sq_eq, norm_sq_eq]; fin_cases i <;> simp <;> ring
      have hsq_d : HasDerivAt (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖ ^ 2) (2 * p i) (0 : ℝ) := by
        rw [hsq_eq]
        have h1 : HasDerivAt (fun t : ℝ => ‖p‖ ^ 2 + 2 * p i * t + t ^ 2)
            (0 + 2 * p i * 1 + 2 * (0 : ℝ) ^ 1) (0 : ℝ) :=
          ((hasDerivAt_const (0 : ℝ) (‖p‖ ^ 2)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * p i))).add
            (by simpa using hasDerivAt_pow 2 (0 : ℝ))
        exact h1.congr_deriv (by ring)
      have hne : ‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2 ≠ 0 := by
        simpa using pow_ne_zero 2 hpos.ne'
      have hsqrt : HasDerivAt (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖)
          (1 / (2 * Real.sqrt (‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2)) * (2 * p i)) (0 : ℝ) := by
        have h0 := (Real.hasDerivAt_sqrt hne).comp (0 : ℝ) hsq_d
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h0
      refine hsqrt.congr_deriv ?_
      simp only [zero_smul, add_zero, Real.sqrt_sq hpos.le]
      field_simp [hpos.ne']
    have hline_q : HasDerivAt (fun t : ℝ => (p + t • (EuclideanSpace.single i (1 : ℝ) : E3)) i) (1 : ℝ) (0 : ℝ) := by
      have hfun : (fun t : ℝ => (p + t • (EuclideanSpace.single i (1 : ℝ) : E3)) i) = fun t => p i + t := by
        ext t; simp
      rw [hfun]
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p i)
    have hr_d : HasDerivAt
        (fun r : ℝ => -(Real.cos (k * r) + k * r * Real.sin (k * r)) / (4 * Real.pi * r ^ 3))
        ((3 * Real.cos (k * ‖p‖) + 3 * k * ‖p‖ * Real.sin (k * ‖p‖) -
          k ^ 2 * ‖p‖ ^ 2 * Real.cos (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 4)) ‖p‖ := by
      have hkr : HasDerivAt (fun r : ℝ => k * r) k ‖p‖ := by
        simpa using (hasDerivAt_id ‖p‖).const_mul k
      have hc : HasDerivAt (fun r : ℝ => Real.cos (k * r)) (-Real.sin (k * ‖p‖) * k) ‖p‖ :=
        (Real.hasDerivAt_cos (k * ‖p‖)).comp ‖p‖ hkr
      have hs : HasDerivAt (fun r : ℝ => Real.sin (k * r)) (Real.cos (k * ‖p‖) * k) ‖p‖ :=
        (Real.hasDerivAt_sin (k * ‖p‖)).comp ‖p‖ hkr
      have hnum : HasDerivAt (fun r : ℝ => -(Real.cos (k * r) + k * r * Real.sin (k * r)))
          (-(-Real.sin (k * ‖p‖) * k + (k * Real.sin (k * ‖p‖) + k * ‖p‖ * (Real.cos (k * ‖p‖) * k)))) ‖p‖ :=
        (hc.add (hkr.mul hs)).neg
      have hden_d : HasDerivAt (fun r : ℝ => 4 * Real.pi * r ^ 3) (4 * Real.pi * (3 * ‖p‖ ^ 2)) ‖p‖ := by
        have := (hasDerivAt_pow 3 ‖p‖).const_mul (4 * Real.pi)
        simpa using this
      have hden_ne : 4 * Real.pi * ‖p‖ ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 3 hpos.ne')
      refine (hnum.div hden_d hden_ne).congr_deriv ?_
      field_simp [hpos.ne', Real.pi_ne_zero]
      ring
    have hcomp_r : HasDerivAt
        (fun t : ℝ => -(Real.cos (k * ‖p + t • EuclideanSpace.single i 1‖) +
          k * ‖p + t • EuclideanSpace.single i 1‖ * Real.sin (k * ‖p + t • EuclideanSpace.single i 1‖)) /
          (4 * Real.pi * ‖p + t • EuclideanSpace.single i 1‖ ^ 3))
        (((3 * Real.cos (k * ‖p‖) + 3 * k * ‖p‖ * Real.sin (k * ‖p‖) -
          k ^ 2 * ‖p‖ ^ 2 * Real.cos (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 4)) * (p i / ‖p‖)) (0 : ℝ) := by
      have hr_d' : HasDerivAt
          (fun r : ℝ => -(Real.cos (k * r) + k * r * Real.sin (k * r)) / (4 * Real.pi * r ^ 3))
          ((3 * Real.cos (k * ‖p‖) + 3 * k * ‖p‖ * Real.sin (k * ‖p‖) -
            k ^ 2 * ‖p‖ ^ 2 * Real.cos (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 4))
          ‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ := by
        simpa using hr_d
      have h0 := hr_d'.comp (0 : ℝ) hline_n
      simpa only [Function.comp_def] using h0
    have hprod_d := hcomp_r.mul hline_q
    have hprod_d' : HasDerivAt (fun t : ℝ => g (p + t • (EuclideanSpace.single i (1 : ℝ) : E3))) _ (0 : ℝ) :=
      hprod_d.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        change g (p + t • (EuclideanSpace.single i (1 : ℝ) : E3)) = _
        simp [g, div_mul_eq_mul_div])
    have hprodC : HasDerivAt (fun t : ℝ => (g (p + t • EuclideanSpace.single i 1) : ℂ)) _ 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hprod_d'
    have hg_diff : DifferentiableAt ℝ (fun q => (g q : ℂ)) p := by
      have h1 : DifferentiableAt ℝ (pd i (helmPhi k)) p :=
        (contDiffAt_pd hcd2 i).differentiableAt (by norm_num)
      exact h1.congr_of_eventuallyEq hpd_ev.symm
    have hpd_d : HasDerivAt (fun t : ℝ => (g (p + t • EuclideanSpace.single i 1) : ℂ))
        (pd i (fun q => (g q : ℂ)) p) 0 := by
      have hg_fd : HasFDerivAt (fun q => (g q : ℂ)) (fderiv ℝ (fun q => (g q : ℂ)) p)
          (p + (0 : ℝ) • EuclideanSpace.single i 1) := by
        simpa using hg_diff.hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add p
      exact hg_fd.comp_hasDerivAt (0 : ℝ) h2
    rw [hpd_d.unique hprodC]
    simp only [Complex.ofRealCLM_apply]
    congr 1
    simp only [zero_smul, add_zero, mul_one]
    field_simp [hpos.ne', Real.pi_ne_zero]
    ring
  rw [h2nd 0, h2nd 1, h2nd 2, helmPhi]
  norm_cast
  have hnsq := norm_sq_eq p
  have hp2 : (p 2) ^ 2 = ‖p‖ ^ 2 - (p 0) ^ 2 - (p 1) ^ 2 := by linarith
  field_simp [hpos.ne', Real.pi_ne_zero]
  rw [hp2]
  ring

/-! ### Exact 2D cube-face integral `∫_{-1}^1 ∫_{-1}^1 (1 + u² + w²)^{-3/2} = 2π/3` -/

private lemma cubeFace_inner_integral (w : ℝ) :
    (∫ u in (-1 : ℝ)..1, 1 / (Real.sqrt (1 + u ^ 2 + w ^ 2)) ^ 3) =
      2 / ((1 + w ^ 2) * Real.sqrt (2 + w ^ 2)) := by
  let F : ℝ → ℝ := fun u => u / ((1 + w ^ 2) * Real.sqrt (1 + u ^ 2 + w ^ 2))
  have hpos : ∀ u : ℝ, 0 < 1 + u ^ 2 + w ^ 2 := fun u => by nlinarith [sq_nonneg u, sq_nonneg w]
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (1 / (Real.sqrt (1 + u ^ 2 + w ^ 2)) ^ 3) u := by
    intro u _
    have hsq_pos : 0 < 1 + u ^ 2 + w ^ 2 := hpos u
    have hrt_pos : 0 < Real.sqrt (1 + u ^ 2 + w ^ 2) := Real.sqrt_pos.mpr hsq_pos
    have h1w : 0 < 1 + w ^ 2 := by nlinarith [sq_nonneg w]
    have hinner : HasDerivAt (fun t : ℝ => 1 + t ^ 2 + w ^ 2) (2 * u) u := by
      have h1 := ((hasDerivAt_pow 2 u).const_add (1 : ℝ)).add_const (w ^ 2)
      exact h1.congr_deriv (by ring)
    have hsqrt_d : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 + w ^ 2))
        (u / Real.sqrt (1 + u ^ 2 + w ^ 2)) u := by
      have h := (Real.hasDerivAt_sqrt hsq_pos.ne').comp u hinner
      refine h.congr_deriv ?_
      field_simp [hrt_pos.ne']
    have hden_d : HasDerivAt (fun t : ℝ => (1 + w ^ 2) * Real.sqrt (1 + t ^ 2 + w ^ 2))
        ((1 + w ^ 2) * (u / Real.sqrt (1 + u ^ 2 + w ^ 2))) u :=
      hsqrt_d.const_mul (1 + w ^ 2)
    have hden_ne : (1 + w ^ 2) * Real.sqrt (1 + u ^ 2 + w ^ 2) ≠ 0 :=
      mul_ne_zero h1w.ne' hrt_pos.ne'
    have hF := (hasDerivAt_id u).div hden_d hden_ne
    refine hF.congr_deriv ?_
    simp only [id_eq]
    have hsq : Real.sqrt (1 + u ^ 2 + w ^ 2) ^ 2 = 1 + u ^ 2 + w ^ 2 := Real.sq_sqrt hsq_pos.le
    field_simp [h1w.ne', hrt_pos.ne']
    nlinarith [hsq]
  have hint : IntervalIntegrable (fun u => 1 / (Real.sqrt (1 + u ^ 2 + w ^ 2)) ^ 3) volume (-1) 1 := by
    have hc : Continuous (fun u : ℝ => 1 / (Real.sqrt (1 + u ^ 2 + w ^ 2)) ^ 3) := by
      refine continuous_const.div ?_ (fun u => pow_ne_zero 3 (Real.sqrt_pos.mpr (hpos u)).ne')
      exact (Real.continuous_sqrt.comp (by fun_prop)).pow 3
    exact hc.intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  have h1 : (1 : ℝ) + 1 ^ 2 + w ^ 2 = 2 + w ^ 2 := by ring
  have h2 : (1 : ℝ) + (-1 : ℝ) ^ 2 + w ^ 2 = 2 + w ^ 2 := by ring
  rw [h1, h2]
  ring

private lemma cubeFace_unit_integral :
    (∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, 1 / (Real.sqrt (1 + u ^ 2 + w ^ 2)) ^ 3) =
      2 * Real.pi / 3 := by
  have hswap : (∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, 1 / (Real.sqrt (1 + u ^ 2 + w ^ 2)) ^ 3) =
      ∫ w in (-1 : ℝ)..1, ∫ u in (-1 : ℝ)..1, 1 / (Real.sqrt (1 + u ^ 2 + w ^ 2)) ^ 3 := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    have hc : Continuous (fun p : ℝ × ℝ => 1 / (Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)) ^ 3) := by
      refine continuous_const.div ((Real.continuous_sqrt.comp (by fun_prop)).pow 3) ?_
      intro p
      exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])).ne'
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [hswap]
  simp_rw [cubeFace_inner_integral]
  let G : ℝ → ℝ := fun w => 2 * Real.arctan (w / Real.sqrt (2 + w ^ 2))
  have hderiv : ∀ w ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt G (2 / ((1 + w ^ 2) * Real.sqrt (2 + w ^ 2))) w := by
    intro w _
    have h2w : 0 < 2 + w ^ 2 := by nlinarith [sq_nonneg w]
    have hrt : 0 < Real.sqrt (2 + w ^ 2) := Real.sqrt_pos.mpr h2w
    have h1w : 0 < 1 + w ^ 2 := by nlinarith [sq_nonneg w]
    have hinner : HasDerivAt (fun t : ℝ => 2 + t ^ 2) (2 * w) w := by
      have h1 := (hasDerivAt_pow 2 w).const_add (2 : ℝ)
      exact h1.congr_deriv (by ring)
    have hsqrt_d : HasDerivAt (fun t : ℝ => Real.sqrt (2 + t ^ 2)) (w / Real.sqrt (2 + w ^ 2)) w := by
      have h := (Real.hasDerivAt_sqrt h2w.ne').comp w hinner
      refine h.congr_deriv ?_
      field_simp [hrt.ne']
    have hq_d : HasDerivAt (fun t : ℝ => t / Real.sqrt (2 + t ^ 2))
        (2 / (Real.sqrt (2 + w ^ 2)) ^ 3) w := by
      have h := (hasDerivAt_id w).div hsqrt_d hrt.ne'
      refine h.congr_deriv ?_
      simp only [id_eq]
      have hsq : Real.sqrt (2 + w ^ 2) ^ 2 = 2 + w ^ 2 := Real.sq_sqrt h2w.le
      field_simp [hrt.ne']
      nlinarith [hsq]
    have ha_d := ((Real.hasDerivAt_arctan _).comp w hq_d).const_mul 2
    refine ha_d.congr_deriv ?_
    have hsq : Real.sqrt (2 + w ^ 2) ^ 2 = 2 + w ^ 2 := Real.sq_sqrt h2w.le
    field_simp [hrt.ne', h1w.ne']
    nlinarith [hsq]
  have hint : IntervalIntegrable (fun w => 2 / ((1 + w ^ 2) * Real.sqrt (2 + w ^ 2))) volume (-1) 1 := by
    have hc : Continuous (fun w : ℝ => 2 / ((1 + w ^ 2) * Real.sqrt (2 + w ^ 2))) := by
      refine continuous_const.div ((by fun_prop : Continuous fun w : ℝ => 1 + w ^ 2).mul
        (Real.continuous_sqrt.comp (by fun_prop))) ?_
      intro w
      exact mul_ne_zero (by nlinarith [sq_nonneg w]) (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg w])).ne'
    exact hc.intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G]
  have h1 : (2 : ℝ) + (1 : ℝ) ^ 2 = 3 := by norm_num
  have h2 : (2 : ℝ) + (-1 : ℝ) ^ 2 = 3 := by norm_num
  rw [h1, h2, neg_div, Real.arctan_neg, one_div, Real.arctan_inv_sqrt_three]
  ring

private lemma cubeFace_scaled_integral {ε : ℝ} (hε : 0 < ε) :
    (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, ε / (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) =
      2 * Real.pi / 3 := by
  have h1 : ∀ s : ℝ,
      (∫ t in (-ε)..ε, ε / (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) =
      ε * (∫ w in (-1 : ℝ)..1, ε / (Real.sqrt (ε ^ 2 + s ^ 2 + (ε * w) ^ 2)) ^ 3) := by
    intro s
    have h := intervalIntegral.integral_comp_mul_left
      (fun t => ε / (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) hε.ne' (a := -1) (b := 1)
    simp only [mul_neg, mul_one, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  have h2 := intervalIntegral.integral_comp_mul_left
    (fun s => ∫ w in (-1 : ℝ)..1, ε / (Real.sqrt (ε ^ 2 + s ^ 2 + (ε * w) ^ 2)) ^ 3)
    hε.ne' (a := -1) (b := 1)
  simp only [mul_neg, mul_one, smul_eq_mul] at h2
  have h3 : (∫ s in (-ε)..ε, ∫ w in (-1 : ℝ)..1, ε / (Real.sqrt (ε ^ 2 + s ^ 2 + (ε * w) ^ 2)) ^ 3) =
      ε * (∫ u in (-1 : ℝ)..1, ∫ w in (-1 : ℝ)..1, ε / (Real.sqrt (ε ^ 2 + (ε * u) ^ 2 + (ε * w) ^ 2)) ^ 3) := by
    rw [h2, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  rw [h3, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  have h4 : ∀ u : ℝ,
      (ε * ε) * (∫ w in (-1 : ℝ)..1, ε / (Real.sqrt (ε ^ 2 + (ε * u) ^ 2 + (ε * w) ^ 2)) ^ 3) =
      ∫ w in (-1 : ℝ)..1, 1 / (Real.sqrt (1 + u ^ 2 + w ^ 2)) ^ 3 := by
    intro u
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ => ?_
    have hfac : ε ^ 2 + (ε * u) ^ 2 + (ε * w) ^ 2 = ε ^ 2 * (1 + u ^ 2 + w ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le, mul_pow]
    have hrt : Real.sqrt (1 + u ^ 2 + w ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u, sq_nonneg w])).ne'
    field_simp [hε.ne', hrt]
  simp_rw [h4]
  exact cubeFace_unit_integral

private lemma cos_add_mul_sin_sub_one_abs_le (θ : ℝ) (hθ : 0 ≤ θ) :
    |Real.cos θ + θ * Real.sin θ - 1| ≤ θ ^ 2 := by
  let f : ℝ → ℝ := fun t => Real.cos t + t * Real.sin t - 1
  have hf0 : f 0 = 0 := by simp [f]
  have hfd : ∀ t : ℝ, HasDerivAt f (t * Real.cos t) t := by
    intro t
    have h := ((Real.hasDerivAt_cos t).add ((hasDerivAt_id t).mul (Real.hasDerivAt_sin t))).sub_const (1 : ℝ)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) θ, ‖t * Real.cos t‖ ≤ θ := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
    calc
      t * |Real.cos t| ≤ t * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) ht.1
      _ = t := mul_one t
      _ ≤ θ := ht.2
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hfd t).hasDerivWithinAt) hbound (convex_Icc 0 θ)
    (Set.left_mem_Icc.mpr hθ) (Set.right_mem_Icc.mpr hθ)
  simp only [hf0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hθ] at hmvt
  simpa [sq] using hmvt

private lemma helmPhi_pd_approx {k : ℝ} (hk : 0 < k) {p : E3} (hp : p ≠ 0) (i : Fin 3) :
    ‖pd i (helmPhi k) p - (((-(p i) / (4 * Real.pi * ‖p‖ ^ 3) : ℝ) : ℂ))‖ ≤
      k ^ 2 / (4 * Real.pi) := by
  rw [pd_helmPhi hp i, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hdiff : -(Real.cos (k * ‖p‖) + k * ‖p‖ * Real.sin (k * ‖p‖)) * p i / (4 * Real.pi * ‖p‖ ^ 3) -
      -(p i) / (4 * Real.pi * ‖p‖ ^ 3) =
      -(Real.cos (k * ‖p‖) + k * ‖p‖ * Real.sin (k * ‖p‖) - 1) * p i / (4 * Real.pi * ‖p‖ ^ 3) := by
    ring
  rw [hdiff, abs_div, abs_mul, abs_neg, abs_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hpos 3))]
  have h1 := cos_add_mul_sin_sub_one_abs_le (k * ‖p‖) (mul_nonneg hk.le hpos.le)
  have h2 := abs_coord_le_norm p i
  have hnum : |Real.cos (k * ‖p‖) + k * ‖p‖ * Real.sin (k * ‖p‖) - 1| * |p i| ≤
      (k * ‖p‖) ^ 2 * ‖p‖ := mul_le_mul h1 h2 (abs_nonneg _) (sq_nonneg _)
  have hden : 0 < 4 * Real.pi * ‖p‖ ^ 3 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hpos 3)
  calc
    |Real.cos (k * ‖p‖) + k * ‖p‖ * Real.sin (k * ‖p‖) - 1| * |p i| / (4 * Real.pi * ‖p‖ ^ 3)
      ≤ (k * ‖p‖) ^ 2 * ‖p‖ / (4 * Real.pi * ‖p‖ ^ 3) := div_le_div_of_nonneg_right hnum hden.le
    _ = k ^ 2 / (4 * Real.pi) := by field_simp [hpos.ne', Real.pi_ne_zero]

/-! ### Part 4: Green's representation formula on the inner cube -/

private lemma norm_double_intervalIntegral_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℂ} {B : ℝ} (_hB : 0 ≤ B)
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, ‖f x y‖ ≤ B) :
    ‖∫ x in a..b, ∫ y in c..d, f x y‖ ≤ B * (b - a) * (d - c) := by
  have h1 : ∀ x ∈ Set.uIoc a b, ‖∫ y in c..d, f x y‖ ≤ B * (d - c) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have h2 : ∀ y ∈ Set.uIoc c d, ‖f x y‖ ≤ B := fun y hy => by
      rw [Set.uIoc_of_le hcd] at hy
      exact hf x ⟨hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const h2
    simpa [abs_of_nonneg (sub_nonneg.mpr hcd)] using this
  have := intervalIntegral.norm_integral_le_of_norm_le_const h1
  calc
    ‖∫ x in a..b, ∫ y in c..d, f x y‖ ≤ B * (d - c) * |b - a| := this
    _ = B * (b - a) * (d - c) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

private lemma green_representation_box {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    {v : E3 → ℂ} (hv : ContDiff ℝ 2 v)
    (hv_supp : ∀ p : E3, (∃ i : Fin 3, 5 * r ≤ |p i|) → v p = 0)
    (hhelm_inner : ∀ p : E3, (∀ i : Fin 3, |p i| < 2 * r) → Δ v p + (k : ℂ) ^ 2 * v p = 0)
    {x : E3} (hx : ∀ i : Fin 3, |x i| < r) :
    v x = -shellInt (2 * r) (5 * r)
      (fun y => helmPhi k (y - x) * (Δ v y + (k : ℂ) ^ 2 * v y)) := by
  let g : E3 → ℂ := fun y => Δ v y + (k : ℂ) ^ 2 * v y
  let M : ℝ := 6 * r
  have hM_pos : 0 < M := by linarith
  -- v and its partial derivatives vanish whenever some coordinate has |q i| >= 5 * r
  have hv_zero_out : ∀ q : E3, (∃ i : Fin 3, 5 * r ≤ |q i|) → v q = 0 := hv_supp
  have hpd_zero_out : ∀ q : E3, (∃ i : Fin 3, 5 * r < |q i|) → ∀ j : Fin 3, pd j v q = 0 := by
    intro q ⟨i, hi⟩ j
    have hev : v =ᶠ[𝓝 q] 0 := by
      have hopen : IsOpen {p : E3 | 5 * r < |p i|} :=
        isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj i).continuous)
      filter_upwards [hopen.mem_nhds hi] with p hp
      exact hv_supp p ⟨i, hp.le⟩
    unfold pd
    rw [hev.fderiv_eq]
    simp
  have hg_cont : Continuous g := by
    have hlap_eq : Δ v = fun q => pd 0 (pd 0 v) q + pd 1 (pd 1 v) q + pd 2 (pd 2 v) q := by
      ext q; exact laplacian_eq_sum_pd (hv.contDiffAt)
    have hpd2_cont : ∀ i : Fin 3, Continuous (pd i (pd i v)) := fun i =>
      continuous_iff_continuousAt.mpr fun q =>
        (contDiffAt_pd (hv.contDiffAt) i).continuousAt_fderiv (by norm_num) |> fun h =>
          (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.continuousAt.comp h
    have hlap_cont : Continuous (Δ v) := by
      rw [hlap_eq]
      exact ((hpd2_cont 0).add (hpd2_cont 1)).add (hpd2_cont 2)
    exact hlap_cont.add (continuous_const.mul hv.continuous)
  have hg_zero_inner : ∀ y : E3, (∀ i : Fin 3, |y i| < 2 * r) → g y = 0 := hhelm_inner
  have hg_zero_outer : ∀ y : E3, (∃ i : Fin 3, 5 * r < |y i|) → g y = 0 := by
    intro y ⟨i, hi⟩
    have hev : v =ᶠ[𝓝 y] 0 := by
      have hopen : IsOpen {p : E3 | 5 * r < |p i|} :=
        isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj i).continuous)
      filter_upwards [hopen.mem_nhds hi] with p hp
      exact hv_supp p ⟨i, hp.le⟩
    have hlap0 : Δ v y = 0 := by
      rw [laplacian_eq_sum_pd hv.contDiffAt]
      have hpd0 : ∀ j : Fin 3, pd j v =ᶠ[𝓝 y] 0 := fun j => by
        have hopen : IsOpen {p : E3 | 5 * r < |p i|} :=
          isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj i).continuous)
        filter_upwards [hopen.mem_nhds hi] with p hp
        exact hpd_zero_out p ⟨i, hp⟩ j
      have h2 : ∀ j : Fin 3, pd j (pd j v) y = 0 := fun j => by
        change (fderiv ℝ (pd j v) y) (EuclideanSpace.single j 1) = 0
        rw [(hpd0 j).fderiv_eq]; simp
      simp [h2]
    simp [g, hlap0, hv_supp y ⟨i, hi.le⟩]
  -- Define shifted vector field F_i(p) = v(x+p) * pd_i Φ(p) - Φ(p) * pd_i v(x+p)
  let F : Fin 3 → E3 → ℂ := fun i p =>
    v (x + p) * pd i (helmPhi k) p - helmPhi k p * pd i (fun q => v (x + q)) p
  have hF_cd : ∀ i : Fin 3, ∀ p : E3, p ≠ 0 → ContDiffAt ℝ 1 (F i) p := by
    intro i p hp
    have hvx : ContDiffAt ℝ 2 (fun q => v (x + q)) p :=
      hv.contDiffAt.comp p (contDiffAt_const.add contDiffAt_id)
    have hphi : ContDiffAt ℝ 2 (helmPhi k) p :=
      (contDiffAt_helmPhi (k := k) hp).of_le (WithTop.coe_le_coe.mpr le_top)
    exact ((hvx.of_le (by norm_num)).mul (contDiffAt_pd hphi i)).sub
      ((hphi.of_le (by norm_num)).mul (contDiffAt_pd hvx i))
  have hdiv_eq : ∀ p : E3, p ≠ 0 →
      pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p = -(helmPhi k p * g (x + p)) := by
    intro p hp
    have hvx : ContDiffAt ℝ 2 (fun q => v (x + q)) p :=
      hv.contDiffAt.comp p (contDiffAt_const.add contDiffAt_id)
    have hphi : ContDiffAt ℝ 2 (helmPhi k) p :=
      (contDiffAt_helmPhi (k := k) hp).of_le (WithTop.coe_le_coe.mpr le_top)
    have hterm : ∀ i : Fin 3,
        pd i (F i) p = v (x + p) * pd i (pd i (helmPhi k)) p -
          helmPhi k p * pd i (pd i (fun q => v (x + q))) p := by
      intro i
      have h1 := pd_sub (f := fun q => v (x + q) * pd i (helmPhi k) q)
        (g := fun q => helmPhi k q * pd i (fun q' => v (x + q')) q)
        ((hvx.differentiableAt (by norm_num)).mul ((contDiffAt_pd hphi i).differentiableAt (by norm_num)))
        ((hphi.differentiableAt (by norm_num)).mul ((contDiffAt_pd hvx i).differentiableAt (by norm_num))) i
      have h2 := pd_mul (hvx.differentiableAt (by norm_num))
        ((contDiffAt_pd hphi i).differentiableAt (by norm_num)) i
      have h3 := pd_mul (hphi.differentiableAt (by norm_num))
        ((contDiffAt_pd hvx i).differentiableAt (by norm_num)) i
      change pd i (fun q => v (x + q) * pd i (helmPhi k) q -
        helmPhi k q * pd i (fun q' => v (x + q')) q) p = _
      rw [h1, h2, h3]
      ring
    rw [hterm 0, hterm 1, hterm 2]
    have hlv : Δ (fun q => v (x + q)) p =
        pd 0 (pd 0 (fun q => v (x + q))) p + pd 1 (pd 1 (fun q => v (x + q))) p +
        pd 2 (pd 2 (fun q => v (x + q))) p := laplacian_eq_sum_pd hvx
    have hlp : Δ (helmPhi k) p =
        pd 0 (pd 0 (helmPhi k)) p + pd 1 (pd 1 (helmPhi k)) p +
        pd 2 (pd 2 (helmPhi k)) p := laplacian_eq_sum_pd hphi
    have hlp0 := laplacian_helmPhi (k := k) hp
    have hlvx := laplacian_comp_add_left (x := x) (p := p) hv.contDiffAt
    change _ = -(helmPhi k p * (Δ v (x + p) + (k : ℂ) ^ 2 * v (x + p)))
    linear_combination v (x + p) * hlp0 - v (x + p) * hlp + helmPhi k p * hlv - helmPhi k p * hlvx
  -- Vanishing of F on outer boundary ±M (since M = 6r and |x_i| < r implies |x_i ± M| > 5r)
  have hF_zero_out : ∀ p : E3, (∃ i : Fin 3, M ≤ |p i|) → ∀ j : Fin 3, F j p = 0 := by
    intro p ⟨i, hi⟩ j
    have hxp : 5 * r < |(x + p) i| := by
      have hxi : |x i| < r := hx i
      have htri : |p i| - |x i| ≤ |x i + p i| := by
        have := abs_sub_abs_le_abs_sub (p i) (-x i)
        simpa [sub_neg_eq_add, add_comm] using this
      change 5 * r < |x i + p i|
      linarith
    have hv0 : v (x + p) = 0 := hv_zero_out (x + p) ⟨i, hxp.le⟩
    have hpd0 : pd j (fun q => v (x + q)) p = 0 := by
      rw [pd_comp_add_left (hv.differentiable (by norm_num) (x + p)) j]
      exact hpd_zero_out (x + p) ⟨i, hxp⟩ j
    simp [F, hv0, hpd0]
  -- For any 0 < ε < r, shellInt ε M (-Φ(p) g(x+p)) equals the constant I := -shellInt (2r) (5r) (Φ(y-x) g(y))
  let I : ℂ := -shellInt (2 * r) (5 * r) (fun y => helmPhi k (y - x) * g y)
  have hLHS_const : ∀ ε : ℝ, 0 < ε → ε < r →
      shellInt ε M (fun p => pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p) = I := by
    intro ε hε hεr
    have hεM : ε < M := by linarith
    have hshell_congr :
        shellInt ε M (fun p => pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p) =
        shellInt ε M (fun p => -(helmPhi k p * g (x + p))) := by
      have hbox_congr : ∀ a₀ b₀ a₁ b₁ a₂ b₂,
          (∀ p ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, p ≠ 0) →
          boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun p => pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p) =
          boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun p => -(helmPhi k p * g (x + p))) := by
        intro a₀ b₀ a₁ b₁ a₂ b₂ hne
        unfold boxInt
        refine intervalIntegral.integral_congr fun a ha => ?_
        refine intervalIntegral.integral_congr fun b hb => ?_
        refine intervalIntegral.integral_congr fun c hc => ?_
        exact hdiv_eq (mk3 a b c) (hne (mk3 a b c) ⟨ha, hb, hc⟩)
      unfold shellInt
      rw [hbox_congr (-M) (-ε) (-M) M (-M) M (fun p hp hp0 => by
            have := hp.1; rw [Set.uIcc_of_le (by linarith), hp0] at this; simp at this; linarith),
          hbox_congr ε M (-M) M (-M) M (fun p hp hp0 => by
            have := hp.1; rw [Set.uIcc_of_le (by linarith), hp0] at this; simp at this; linarith),
          hbox_congr (-ε) ε (-M) (-ε) (-M) M (fun p hp hp0 => by
            have := hp.2.1; rw [Set.uIcc_of_le (by linarith), hp0] at this; simp at this; linarith),
          hbox_congr (-ε) ε ε M (-M) M (fun p hp hp0 => by
            have := hp.2.1; rw [Set.uIcc_of_le (by linarith), hp0] at this; simp at this; linarith),
          hbox_congr (-ε) ε (-ε) ε (-M) (-ε) (fun p hp hp0 => by
            have := hp.2.2; rw [Set.uIcc_of_le (by linarith), hp0] at this; simp at this; linarith),
          hbox_congr (-ε) ε (-ε) ε ε M (fun p hp hp0 => by
            have := hp.2.2; rw [Set.uIcc_of_le (by linarith), hp0] at this; simp at this; linarith)]
    rw [hshell_congr]
    -- The integrand H(p) := -(helmPhi k p * g (x + p)) is continuous on ALL of E3 because g(x + p) = 0 on |p i| < r!
    have hH_cont : Continuous (fun p : E3 => -(helmPhi k p * g (x + p))) := by
      refine continuous_iff_continuousAt.mpr fun p => ?_
      by_cases hp : p = 0
      · subst hp
        have hev : (fun q : E3 => -(helmPhi k q * g (x + q))) =ᶠ[𝓝 (0 : E3)] 0 := by
          have hopen : IsOpen {q : E3 | ∀ i : Fin 3, |q i| < r} := by
            have : {q : E3 | ∀ i : Fin 3, |q i| < r} =
                {q : E3 | |q 0| < r} ∩ ({q : E3 | |q 1| < r} ∩ {q : E3 | |q 2| < r}) := by
              ext q; constructor
              · intro hq; exact ⟨hq 0, hq 1, hq 2⟩
              · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
            rw [this]
            exact (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const).inter
              ((isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 1).continuous) continuous_const).inter
               (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 2).continuous) continuous_const))
          filter_upwards [hopen.mem_nhds (fun i => by simp [hr])] with q hq
          have hg0 : g (x + q) = 0 := hg_zero_inner (x + q) fun i => by
            change |x i + q i| < 2 * r
            have := abs_add_le (x i) (q i)
            linarith [hx i, hq i]
          simp [hg0]
        exact continuousAt_const.congr hev.symm
      · exact ((contDiffAt_helmPhi hp).continuousAt.mul
          (hg_cont.continuousAt.comp (continuousAt_const.add continuousAt_id))).neg
    have hH_zero_in : ∀ p ∈ boxSet (-ε) ε (-ε) ε (-ε) ε, -(helmPhi k p * g (x + p)) = 0 := by
      intro p hp
      have hg0 : g (x + p) = 0 := hg_zero_inner (x + p) fun i => by
        change |x i + p i| < 2 * r
        have hpi : |p i| ≤ ε := by
          fin_cases i
          · exact abs_le.mpr (by simpa [Set.uIcc_of_le (show -ε ≤ ε by linarith)] using hp.1)
          · exact abs_le.mpr (by simpa [Set.uIcc_of_le (show -ε ≤ ε by linarith)] using hp.2.1)
          · exact abs_le.mpr (by simpa [Set.uIcc_of_le (show -ε ≤ ε by linarith)] using hp.2.2)
        have := abs_add_le (x i) (p i)
        linarith [hx i]
      simp [hg0]
    rw [shellInt_eq_boxInt_of_zero_inner hε hεM hH_cont.continuousOn hH_zero_in]
    -- Now shift p ↦ y = x + p in boxInt (-M) M ... and shrink [-M+x_i, M+x_i] to [-5r, 5r] since g(y) = 0 outside [-5r, 5r]³!
    let H2 : E3 → ℂ := fun y => -(helmPhi k (y - x) * g y)
    have hH2_cont : Continuous H2 := by
      have : H2 = fun y => -(helmPhi k (y - x) * g (x + (y - x))) := by
        ext y; simp [H2, add_sub_cancel]
      rw [this]
      exact hH_cont.comp (continuous_id.sub continuous_const)
    have hH2_zero_out : ∀ y : E3, (∃ i : Fin 3, 5 * r < |y i|) → H2 y = 0 := by
      intro y hy; simp [H2, hg_zero_outer y hy]
    have hH2_zero_in : ∀ y ∈ boxSet (-(2 * r)) (2 * r) (-(2 * r)) (2 * r) (-(2 * r)) (2 * r), H2 y = 0 := by
      intro y hy
      by_cases hbd : ∀ i : Fin 3, |y i| < 2 * r
      · simp [H2, hg_zero_inner y hbd]
      · -- By continuity of H2, since H2 vanishes on the open cube (-2r, 2r)³, it vanishes on the closed cube [-2r, 2r]³!
        have hcl : y ∈ closure {z : E3 | ∀ i : Fin 3, |z i| < 2 * r} := by
          rw [Metric.mem_closure_iff]
          intro δ hδ
          let t : ℝ := max 0 (1 - δ / (4 * Real.sqrt 3 * r + 1))
          have ht0 : 0 ≤ t := le_max_left _ _
          have ht1 : t < 1 := max_lt zero_lt_one (by
            have hden : 0 < 4 * Real.sqrt 3 * r + 1 := by positivity
            linarith [div_pos hδ hden])
          refine ⟨t • y, ?_, ?_⟩
          · intro i
            have hyi : |y i| ≤ 2 * r := by
              fin_cases i
              · exact abs_le.mpr (by simpa [Set.uIcc_of_le (show -(2*r) ≤ 2*r by linarith)] using hy.1)
              · exact abs_le.mpr (by simpa [Set.uIcc_of_le (show -(2*r) ≤ 2*r by linarith)] using hy.2.1)
              · exact abs_le.mpr (by simpa [Set.uIcc_of_le (show -(2*r) ≤ 2*r by linarith)] using hy.2.2)
            change |t * y i| < 2 * r
            rw [abs_mul, abs_of_nonneg ht0]
            nlinarith [abs_nonneg (y i)]
          · rw [dist_eq_norm, show y - t • y = (1 - t) • y by rw [sub_smul, one_smul],
              norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            have hyn : ‖y‖ ≤ Real.sqrt 3 * (2 * r) := norm_le_sqrt_three_mul_max y (2 * r)
              (abs_le.mpr (by simpa [Set.uIcc_of_le (show -(2*r) ≤ 2*r by linarith)] using hy.1))
              (abs_le.mpr (by simpa [Set.uIcc_of_le (show -(2*r) ≤ 2*r by linarith)] using hy.2.1))
              (abs_le.mpr (by simpa [Set.uIcc_of_le (show -(2*r) ≤ 2*r by linarith)] using hy.2.2))
            have h1t : 1 - t ≤ δ / (4 * Real.sqrt 3 * r + 1) := by
              have : 1 - δ / (4 * Real.sqrt 3 * r + 1) ≤ t := le_max_right _ _
              linarith
            have hden : 0 < 4 * Real.sqrt 3 * r + 1 := by positivity
            calc
              (1 - t) * ‖y‖ ≤ (δ / (4 * Real.sqrt 3 * r + 1)) * (Real.sqrt 3 * (2 * r)) :=
                mul_le_mul h1t hyn (norm_nonneg y) (div_nonneg hδ.le hden.le)
              _ < (δ / (4 * Real.sqrt 3 * r + 1)) * (4 * Real.sqrt 3 * r + 1) := by
                apply mul_lt_mul_of_pos_left _ (div_pos hδ hden)
                nlinarith [Real.sqrt_nonneg 3]
              _ = δ := div_mul_cancel₀ δ hden.ne'
        have hmem : y ∈ {z : E3 | H2 z = 0} :=
          (isClosed_eq hH2_cont continuous_const).closure_subset_iff.mpr
            (fun z hz => by simp [H2, hg_zero_inner z hz]) hcl
        exact hmem
    have hshift_1d : ∀ (a b c d : ℝ) (f : ℝ → ℂ), Continuous f →
        a ≤ c → c ≤ d → d ≤ b →
        (∀ t, t < c → f t = 0) → (∀ t, d < t → f t = 0) →
        (∫ t in a..b, f t) = ∫ t in c..d, f t := by
      intro a b c d f hf hac hcd hdb hlt hgt
      rw [integral_split_three hf.continuousOn hac hcd hdb]
      have hL : (∫ t in a..c, f t) = 0 := by
        rw [intervalIntegral.integral_of_le hac]
        have h1 : Set.EqOn f 0 (Set.Ioo a c) := fun t ht => hlt t ht.2
        have h2 : (∫ t in Set.Ioc a c, f t) = ∫ t in Set.Ioo a c, f t :=
          MeasureTheory.integral_Ioc_eq_integral_Ioo
        rw [h2, MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h1]
        simp
      have hR : (∫ t in d..b, f t) = 0 := by
        rw [intervalIntegral.integral_of_le hdb]
        have h1 : Set.EqOn f 0 (Set.Ioo d b) := fun t ht => hgt t ht.1
        have h2 : (∫ t in Set.Ioc d b, f t) = ∫ t in Set.Ioo d b, f t :=
          MeasureTheory.integral_Ioc_eq_integral_Ioo
        rw [h2, MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h1]
        simp
      rw [hL, hR]; ring
    have hbox_eq : boxInt (-M) M (-M) M (-M) M (fun p => -(helmPhi k p * g (x + p))) =
        boxInt (-(5 * r)) (5 * r) (-(5 * r)) (5 * r) (-(5 * r)) (5 * r) H2 := by
      have h1 : boxInt (-M) M (-M) M (-M) M (fun p => -(helmPhi k p * g (x + p))) =
          boxInt (-M + x 0) (M + x 0) (-M + x 1) (M + x 1) (-M + x 2) (M + x 2) H2 := by
        unfold boxInt
        have hinner : ∀ a b : ℝ,
            (∫ c in (-M)..M, -(helmPhi k (mk3 a b c) * g (x + mk3 a b c))) =
            ∫ c in (-M + x 2)..(M + x 2), H2 (mk3 (a + x 0) (b + x 1) c) := by
          intro a b
          have := intervalIntegral.integral_comp_add_right
            (fun c => H2 (mk3 (a + x 0) (b + x 1) c)) (x 2) (a := -M) (b := M)
          rw [← this]
          refine intervalIntegral.integral_congr fun c _ => ?_
          simp only [H2]
          have heq1 : mk3 (a + x 0) (b + x 1) (c + x 2) = x + mk3 a b c := by
            ext i; fin_cases i <;> simp [mk3, add_comm]
          rw [heq1, add_sub_cancel_left]
        simp_rw [hinner]
        have hmid : ∀ a : ℝ,
            (∫ b in (-M)..M, ∫ c in (-M + x 2)..(M + x 2), H2 (mk3 (a + x 0) (b + x 1) c)) =
            ∫ b in (-M + x 1)..(M + x 1), ∫ c in (-M + x 2)..(M + x 2), H2 (mk3 (a + x 0) b c) := by
          intro a
          exact intervalIntegral.integral_comp_add_right
            (fun b => ∫ c in (-M + x 2)..(M + x 2), H2 (mk3 (a + x 0) b c)) (x 1)
        simp_rw [hmid]
        exact intervalIntegral.integral_comp_add_right
          (fun a => ∫ b in (-M + x 1)..(M + x 1), ∫ c in (-M + x 2)..(M + x 2), H2 (mk3 a b c)) (x 0)
      rw [h1]
      unfold boxInt
      have hx0 : -M + x 0 ≤ -(5 * r) ∧ 5 * r ≤ M + x 0 := by
        have := abs_lt.mp (hx 0); exact ⟨by linarith, by linarith⟩
      have hx1 : -M + x 1 ≤ -(5 * r) ∧ 5 * r ≤ M + x 1 := by
        have := abs_lt.mp (hx 1); exact ⟨by linarith, by linarith⟩
      have hx2 : -M + x 2 ≤ -(5 * r) ∧ 5 * r ≤ M + x 2 := by
        have := abs_lt.mp (hx 2); exact ⟨by linarith, by linarith⟩
      have hshrink_z : ∀ a b : ℝ,
          (∫ c in (-M + x 2)..(M + x 2), H2 (mk3 a b c)) = ∫ c in (-(5 * r))..(5 * r), H2 (mk3 a b c) := by
        intro a b
        exact hshift_1d _ _ _ _ _ (hH2_cont.comp (continuous_mk3.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
          hx2.1 (by linarith) hx2.2
          (fun c hc => hH2_zero_out (mk3 a b c) ⟨2, by simp [abs_of_neg (by linarith : c < 0)]; linarith⟩)
          (fun c hc => hH2_zero_out (mk3 a b c) ⟨2, by simp [abs_of_pos (by linarith : 0 < c)]; linarith⟩)
      simp_rw [hshrink_z]
      have hshrink_y : ∀ a : ℝ,
          (∫ b in (-M + x 1)..(M + x 1), ∫ c in (-(5 * r))..(5 * r), H2 (mk3 a b c)) =
          ∫ b in (-(5 * r))..(5 * r), ∫ c in (-(5 * r))..(5 * r), H2 (mk3 a b c) := by
        intro a
        have hc : Continuous (fun b => ∫ c in (-(5 * r))..(5 * r), H2 (mk3 a b c)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun b c => H2 (mk3 a b c))
            (hH2_cont.comp (continuous_mk3.comp (continuous_const.prodMk continuous_id))) _ _
        exact hshift_1d _ _ _ _ _ hc hx1.1 (by linarith) hx1.2
          (fun b hb => by
            have : ∀ c, H2 (mk3 a b c) = 0 := fun c =>
              hH2_zero_out (mk3 a b c) ⟨1, by simp [abs_of_neg (by linarith : b < 0)]; linarith⟩
            simp [this])
          (fun b hb => by
            have : ∀ c, H2 (mk3 a b c) = 0 := fun c =>
              hH2_zero_out (mk3 a b c) ⟨1, by simp [abs_of_pos (by linarith : 0 < b)]; linarith⟩
            simp [this])
      simp_rw [hshrink_y]
      have hc0 : Continuous (fun a => ∫ b in (-(5 * r))..(5 * r), ∫ c in (-(5 * r))..(5 * r), H2 (mk3 a b c)) := by
        have hc1 : Continuous (fun p : ℝ × ℝ => ∫ c in (-(5 * r))..(5 * r), H2 (mk3 p.1 p.2 c)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun (p : ℝ × ℝ) (c : ℝ) => H2 (mk3 p.1 p.2 c))
            (hH2_cont.comp (continuous_mk3.comp
              ((continuous_fst.comp continuous_fst).prodMk
                ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))) _ _
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun a b => ∫ c in (-(5 * r))..(5 * r), H2 (mk3 a b c)) hc1 _ _
      exact hshift_1d _ _ _ _ _ hc0 hx0.1 (by linarith) hx0.2
        (fun a ha => by
          have : ∀ b c, H2 (mk3 a b c) = 0 := fun b c =>
            hH2_zero_out (mk3 a b c) ⟨0, by simp [abs_of_neg (by linarith : a < 0)]; linarith⟩
          simp [this])
        (fun a ha => by
          have : ∀ b c, H2 (mk3 a b c) = 0 := fun b c =>
            hH2_zero_out (mk3 a b c) ⟨0, by simp [abs_of_pos (by linarith : 0 < a)]; linarith⟩
          simp [this])
    rw [hbox_eq, ← shellInt_eq_boxInt_of_zero_inner (by linarith : (0 : ℝ) < 2 * r)
      (by linarith : 2 * r < 5 * r) hH2_cont.continuousOn hH2_zero_in]
    -- Pull minus sign out of shellInt
    have hbox_neg : ∀ a₀ b₀ a₁ b₁ a₂ b₂,
        boxInt a₀ b₀ a₁ b₁ a₂ b₂ H2 = -boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun y => helmPhi k (y - x) * g y) := by
      intro a₀ b₀ a₁ b₁ a₂ b₂
      unfold boxInt
      simp_rw [H2, intervalIntegral.integral_neg]
    simp only [I, shellInt, hbox_neg]
    ring
  -- Now prove RHS(ε) → v x as ε → 0⁺, which forces I = v x!
  have hbound_pd : ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin 3, ∀ p : E3, ‖p‖ ≤ Real.sqrt 3 * r →
      ‖pd i (fun q => v (x + q)) p‖ ≤ B := by
    have hK : IsCompact (Metric.closedBall (0 : E3) (Real.sqrt 3 * r)) := isCompact_closedBall _ _
    have hc : ∀ i : Fin 3, Continuous (pd i (fun q => v (x + q))) := fun i =>
      continuous_iff_continuousAt.mpr fun p =>
        (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
          ((hv.contDiffAt.comp p (contDiffAt_const.add contDiffAt_id)).continuousAt_fderiv (by norm_num))
    obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn (hc 0).continuousOn
    obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn (hc 1).continuousOn
    obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn (hc 2).continuousOn
    refine ⟨max 0 (max B0 (max B1 B2)), le_max_left _ _, fun i p hp => ?_⟩
    have hmem : p ∈ Metric.closedBall (0 : E3) (Real.sqrt 3 * r) := by simpa [Metric.mem_closedBall] using hp
    fin_cases i
    · exact (hB0 p hmem).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB1 p hmem).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact (hB2 p hmem).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  obtain ⟨Bpd, hBpd0, hBpd⟩ := hbound_pd
  have hbound_v : ∃ Bv : ℝ, 0 ≤ Bv ∧ ∀ p : E3, ‖p‖ ≤ Real.sqrt 3 * r → ‖v (x + p)‖ ≤ Bv := by
    have hK : IsCompact (Metric.closedBall (0 : E3) (Real.sqrt 3 * r)) := isCompact_closedBall _ _
    obtain ⟨Bv, hBv⟩ := hK.exists_bound_of_continuousOn
      (hv.continuous.comp (continuous_const.add continuous_id)).continuousOn
    exact ⟨max 0 Bv, le_max_left _ _, fun p hp =>
      (hBv p (by simpa [Metric.mem_closedBall] using hp)).trans (le_max_right _ _)⟩
  obtain ⟨Bv, hBv0, hBv⟩ := hbound_v
  -- Show ‖I - v x‖ < η for every η > 0
  suffices hclose : ∀ η : ℝ, 0 < η → ‖I - v x‖ < η by
    have h0 : ‖I - v x‖ = 0 := le_antisymm (le_of_forall_pos_le_add fun η hη => by
      linarith [hclose η hη]) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  intro η hη
  -- Continuity of v at x gives δ > 0 with ‖p‖ ≤ √3 δ → ‖v(x+p) - v x‖ ≤ η / 4
  have hv_cont_x : ContinuousAt (fun p : E3 => v (x + p)) 0 :=
    (hv.continuous.comp (continuous_const.add continuous_id)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hv_cont_x (η / 4) (by linarith)
  -- Pick ε small enough
  let Ctot : ℝ := 24 * Bv * (k ^ 2 / (4 * Real.pi)) * r + 24 * Bpd / (4 * Real.pi) + 1
  have hCtot : 0 < Ctot := by positivity
  let ε : ℝ := min (r / 2) (min (δ / (2 * Real.sqrt 3)) (η / (4 * Ctot)))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_M : ε < M := by linarith
  have hε_δ : Real.sqrt 3 * ε < δ := by
    have h1 : ε ≤ δ / (2 * Real.sqrt 3) := (min_le_right _ _).trans (min_le_left _ _)
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : Real.sqrt 3 * ε ≤ δ / 2 := by
      calc
        Real.sqrt 3 * ε ≤ Real.sqrt 3 * (δ / (2 * Real.sqrt 3)) :=
          mul_le_mul_of_nonneg_left h1 hsq3.le
        _ = δ / 2 := by field_simp [hsq3.ne']
    linarith
  have hε_η : ε * Ctot ≤ η / 4 := by
    have h1 : ε ≤ η / (4 * Ctot) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      ε * Ctot ≤ (η / (4 * Ctot)) * Ctot := mul_le_mul_of_nonneg_right h1 hCtot.le
      _ = η / 4 := by field_simp [hCtot.ne']
  -- Apply shellInt_div_of_vanish_outer at ε
  have hI_eq : I =
      -(∫ y in (-ε)..ε, ∫ z in (-ε)..ε, (F 0 (mk3 ε y z) - F 0 (mk3 (-ε) y z))) -
      (∫ x' in (-ε)..ε, ∫ z in (-ε)..ε, (F 1 (mk3 x' ε z) - F 1 (mk3 x' (-ε) z))) -
      (∫ x' in (-ε)..ε, ∫ y in (-ε)..ε, (F 2 (mk3 x' y ε) - F 2 (mk3 x' y (-ε)))) := by
    rw [← hLHS_const ε hε_pos hε_lt_r]
    exact shellInt_div_of_vanish_outer hε_pos hε_le_M (hF_cd 0) (hF_cd 1) (hF_cd 2)
      (fun y z => ⟨hF_zero_out _ ⟨0, by simp [abs_of_neg (by linarith : -M < 0)]⟩ 0,
                   hF_zero_out _ ⟨0, by simp [abs_of_pos hM_pos]⟩ 0⟩)
      (fun a z => ⟨hF_zero_out _ ⟨1, by simp [abs_of_neg (by linarith : -M < 0)]⟩ 1,
                   hF_zero_out _ ⟨1, by simp [abs_of_pos hM_pos]⟩ 1⟩)
      (fun a y => ⟨hF_zero_out _ ⟨2, by simp [abs_of_neg (by linarith : -M < 0)]⟩ 2,
                   hF_zero_out _ ⟨2, by simp [abs_of_pos hM_pos]⟩ 2⟩)
  -- Helper to estimate a single face integral (sign σ ∈ {1, -1} on coordinate i)
  have hface_est : ∀ (i : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ (pt : ℝ → ℝ → E3),
        Continuous (fun p : ℝ × ℝ => pt p.1 p.2) →
        (∀ s t, pt s t i = σ * ε) →
        (∀ s t, ‖pt s t‖ = Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) →
        (∀ s ∈ Set.Icc (-ε) ε, ∀ t ∈ Set.Icc (-ε) ε, ‖pt s t‖ ≤ Real.sqrt 3 * ε) →
        ‖(-σ : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F i (pt s t)) - (v x / 6)‖ ≤
          (η / 4) * (1 / 6) + (Bv * (k ^ 2 / (4 * Real.pi)) + Bpd / (4 * Real.pi * ε)) * (4 * ε ^ 2) := by
    intro i σ hσ pt hpt_cont hpti hptn hptle
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hmain_int : (∫ s in (-ε)..ε, ∫ t in (-ε)..ε,
        ((ε / (4 * Real.pi * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) : ℝ) : ℂ) * v x) =
        v x / 6 := by
      have h1 : ∀ s : ℝ, (∫ t in (-ε)..ε,
          ((ε / (4 * Real.pi * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) : ℝ) : ℂ) * v x) =
          (((∫ t in (-ε)..ε, ε / (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) / (4 * Real.pi) : ℝ) : ℂ) * v x := by
        intro s
        rw [intervalIntegral.integral_mul_const]
        have h2 : (fun t : ℝ => ((ε / (4 * Real.pi * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) : ℝ) : ℂ)) =
            fun t => ((1 / (4 * Real.pi) : ℝ) : ℂ) * ((ε / (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3 : ℝ) : ℂ) := by
          ext t; push_cast; ring
        rw [h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
        push_cast; ring
      simp_rw [h1]
      rw [intervalIntegral.integral_mul_const]
      have h3 : (fun s : ℝ => (((∫ t in (-ε)..ε, ε / (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) / (4 * Real.pi) : ℝ) : ℂ)) =
          fun s => ((1 / (4 * Real.pi) : ℝ) : ℂ) * (((∫ t in (-ε)..ε, ε / (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) : ℝ) : ℂ) := by
        ext s; push_cast; ring
      rw [h3, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, cubeFace_scaled_integral hε_pos]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
      ring
    let kerR : ℝ → ℝ → ℝ := fun s t =>
      ε / (4 * Real.pi * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3)
    let ker : ℝ → ℝ → ℂ := fun s t => ((kerR s t : ℝ) : ℂ)
    have hpt_ne : ∀ s t, pt s t ≠ 0 := fun s t h0 => by
      have := hpti s t; rw [h0] at this; simp at this
      rcases hσ with rfl | rfl <;> simp [hε_pos.ne'] at this
    have hpt_ge : ∀ s t, ε ≤ ‖pt s t‖ := fun s t => by
      rw [hptn s t]
      calc
        ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε_pos.le).symm
        _ ≤ Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s, sq_nonneg t])
    have hF_cont : Continuous (fun p : ℝ × ℝ => F i (pt p.1 p.2)) :=
      continuous_iff_continuousAt.mpr fun p =>
        ContinuousAt.comp (g := F i) (f := fun q : ℝ × ℝ => pt q.1 q.2)
          (hF_cd i (pt p.1 p.2) (hpt_ne p.1 p.2)).continuousAt hpt_cont.continuousAt
    have hkerR_cont : Continuous (fun p : ℝ × ℝ => kerR p.1 p.2) := by
      refine continuous_const.div ?_ (fun p => by
        have hpos : 0 < ε ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
        positivity)
      exact continuous_const.mul
        ((Real.continuous_sqrt.comp ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))).pow 3)
    have hker_cont : Continuous (fun p : ℝ × ℝ => ker p.1 p.2) :=
      Complex.continuous_ofReal.comp hkerR_cont
    have hdiff_pt : ∀ s t,
        (-σ : ℂ) * F i (pt s t) - ker s t * v x =
        ker s t * (v (x + pt s t) - v x) +
        ((-σ : ℂ) * v (x + pt s t) *
          (pd i (helmPhi k) (pt s t) - (((-(pt s t i) / (4 * Real.pi * ‖pt s t‖ ^ 3) : ℝ) : ℂ))) +
        (σ : ℂ) * helmPhi k (pt s t) * pd i (fun q => v (x + q)) (pt s t)) := by
      intro s t
      have hker_eq : (-σ : ℂ) * (((-(pt s t i) / (4 * Real.pi * ‖pt s t‖ ^ 3) : ℝ) : ℂ)) = ker s t := by
        simp only [ker, kerR, hpti s t, hptn s t]
        push_cast
        have hσC : (σ : ℂ) * (σ : ℂ) = 1 := by exact_mod_cast hσ_sq
        calc
          -(σ : ℂ) * (-((σ : ℂ) * (ε : ℂ)) / (4 * (Real.pi : ℂ) * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2) : ℂ) ^ 3))
            = ((σ : ℂ) * (σ : ℂ)) * (ε : ℂ) / (4 * (Real.pi : ℂ) * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2) : ℂ) ^ 3) := by ring
          _ = (ε : ℂ) / (4 * (Real.pi : ℂ) * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2) : ℂ) ^ 3) := by rw [hσC, one_mul]
      simp only [F]
      linear_combination v (x + pt s t) * hker_eq
    have hpiece1 : ∀ s ∈ Set.Icc (-ε) ε, ∀ t ∈ Set.Icc (-ε) ε,
        ‖ker s t * (v (x + pt s t) - v x)‖ ≤ (η / 4) * kerR s t := by
      intro s hs t ht
      rw [norm_mul]
      have hker_nn : 0 ≤ kerR s t := by unfold kerR; positivity
      have hkn : ‖ker s t‖ = kerR s t := by
        simp [ker, Real.norm_eq_abs, abs_of_nonneg hker_nn]
      have hvn : ‖v (x + pt s t) - v x‖ ≤ η / 4 := by
        have hdist : dist (pt s t) 0 < δ := by
          rw [dist_zero_right]
          exact lt_of_le_of_lt (hptle s hs t ht) hε_δ
        have h := hδ hdist
        simpa [dist_eq_norm] using h.le
      rw [hkn, mul_comm]
      exact mul_le_mul_of_nonneg_right hvn hker_nn
    have hpiece23 : ∀ s ∈ Set.Icc (-ε) ε, ∀ t ∈ Set.Icc (-ε) ε,
        ‖(-σ : ℂ) * v (x + pt s t) *
          (pd i (helmPhi k) (pt s t) - (((-(pt s t i) / (4 * Real.pi * ‖pt s t‖ ^ 3) : ℝ) : ℂ))) +
        (σ : ℂ) * helmPhi k (pt s t) * pd i (fun q => v (x + q)) (pt s t)‖ ≤
        Bv * (k ^ 2 / (4 * Real.pi)) + Bpd / (4 * Real.pi * ε) := by
      intro s hs t ht
      have hnorm_le : ‖pt s t‖ ≤ Real.sqrt 3 * r :=
        le_trans (hptle s hs t ht) (mul_le_mul_of_nonneg_left hε_lt_r.le (Real.sqrt_nonneg 3))
      have h2 : ‖(-σ : ℂ) * v (x + pt s t) *
          (pd i (helmPhi k) (pt s t) - (((-(pt s t i) / (4 * Real.pi * ‖pt s t‖ ^ 3) : ℝ) : ℂ)))‖ ≤
          Bv * (k ^ 2 / (4 * Real.pi)) := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hσ_abs, one_mul]
        exact mul_le_mul (hBv _ hnorm_le) (helmPhi_pd_approx hk (hpt_ne s t) i) (norm_nonneg _) hBv0
      have h3 : ‖(σ : ℂ) * helmPhi k (pt s t) * pd i (fun q => v (x + q)) (pt s t)‖ ≤
          Bpd / (4 * Real.pi * ε) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ_abs, one_mul]
        have hphi_le : ‖helmPhi k (pt s t)‖ ≤ 1 / (4 * Real.pi * ε) := by
          simp only [helmPhi, Complex.norm_real, Real.norm_eq_abs, abs_div]
          have hp_pos : 0 < ‖pt s t‖ := lt_of_lt_of_le hε_pos (hpt_ge s t)
          rw [abs_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hp_pos)]
          calc
            |Real.cos (k * ‖pt s t‖)| / (4 * Real.pi * ‖pt s t‖)
              ≤ 1 / (4 * Real.pi * ‖pt s t‖) :=
                div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
            _ ≤ 1 / (4 * Real.pi * ε) :=
                one_div_le_one_div_of_le (by positivity)
                  (mul_le_mul_of_nonneg_left (hpt_ge s t) (by positivity))
        calc
          ‖helmPhi k (pt s t)‖ * ‖pd i (fun q => v (x + q)) (pt s t)‖
            ≤ (1 / (4 * Real.pi * ε)) * Bpd :=
              mul_le_mul hphi_le (hBpd i _ hnorm_le) (norm_nonneg _) (by positivity)
          _ = Bpd / (4 * Real.pi * ε) := by ring
      exact (norm_add_le _ _).trans (add_le_add h2 h3)
    have hsub_eq : (-σ : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F i (pt s t)) - v x / 6 =
        ∫ s in (-ε)..ε, ∫ t in (-ε)..ε, ((-σ : ℂ) * F i (pt s t) - ker s t * v x) := by
      have hG1 : Continuous (fun p : ℝ × ℝ => (-σ : ℂ) * F i (pt p.1 p.2)) :=
        continuous_const.mul hF_cont
      have hG2 : Continuous (fun p : ℝ × ℝ => ker p.1 p.2 * v x) :=
        hker_cont.mul continuous_const
      rw [← hmain_int, ← intervalIntegral.integral_const_mul]
      have hpull : ∀ s, (-σ : ℂ) * (∫ t in (-ε)..ε, F i (pt s t)) =
          ∫ t in (-ε)..ε, (-σ : ℂ) * F i (pt s t) := fun s =>
        (intervalIntegral.integral_const_mul _ _).symm
      simp_rw [hpull]
      have hi1 : ∀ s, IntervalIntegrable (fun t => (-σ : ℂ) * F i (pt s t)) volume (-ε) ε := fun s =>
        (hG1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-ε) ε
      have hi2 : ∀ s, IntervalIntegrable (fun t => ker s t * v x) volume (-ε) ε := fun s =>
        (hG2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-ε) ε
      have ho1 : IntervalIntegrable (fun s => ∫ t in (-ε)..ε, (-σ : ℂ) * F i (pt s t)) volume (-ε) ε :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG1 (-ε) ε).intervalIntegrable (-ε) ε
      have ho2 : IntervalIntegrable (fun s => ∫ t in (-ε)..ε, ker s t * v x) volume (-ε) ε :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG2 (-ε) ε).intervalIntegrable (-ε) ε
      rw [← intervalIntegral.integral_sub ho1 ho2]
      refine intervalIntegral.integral_congr fun s _ => ?_
      exact (intervalIntegral.integral_sub (hi1 s) (hi2 s)).symm
    rw [hsub_eq]
    let M23 : ℝ := Bv * (k ^ 2 / (4 * Real.pi)) + Bpd / (4 * Real.pi * ε)
    let maj : ℝ → ℝ → ℝ := fun s t => (η / 4) * kerR s t + M23
    have hmaj_cont : Continuous (fun p : ℝ × ℝ => maj p.1 p.2) :=
      (continuous_const.mul hkerR_cont).add continuous_const
    have hdiff_cont : Continuous (fun p : ℝ × ℝ => (-σ : ℂ) * F i (pt p.1 p.2) - ker p.1 p.2 * v x) :=
      (continuous_const.mul hF_cont).sub (hker_cont.mul continuous_const)
    have hinner_bound : ∀ s ∈ Set.Icc (-ε) ε,
        ‖∫ t in (-ε)..ε, ((-σ : ℂ) * F i (pt s t) - ker s t * v x)‖ ≤
          ∫ t in (-ε)..ε, maj s t := by
      intro s hs
      have hle : (-ε : ℝ) ≤ ε := by linarith
      refine intervalIntegral.norm_integral_le_of_norm_le hle ?_
        ((hmaj_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-ε) ε)
      exact Eventually.of_forall fun t ht => by
        have ht' : t ∈ Set.Icc (-ε) ε := Set.Ioc_subset_Icc_self ht
        rw [hdiff_pt s t]
        exact (norm_add_le _ _).trans (add_le_add (hpiece1 s hs t ht') (hpiece23 s hs t ht'))
    have houter_bound :
        ‖∫ s in (-ε)..ε, ∫ t in (-ε)..ε, ((-σ : ℂ) * F i (pt s t) - ker s t * v x)‖ ≤
          ∫ s in (-ε)..ε, ∫ t in (-ε)..ε, maj s t := by
      have hle : (-ε : ℝ) ≤ ε := by linarith
      refine intervalIntegral.norm_integral_le_of_norm_le hle ?_
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hmaj_cont (-ε) ε).intervalIntegrable (-ε) ε)
      exact Eventually.of_forall fun s hs => hinner_bound s (Set.Ioc_subset_Icc_self hs)
    have hmaj_eval : (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, maj s t) =
        (η / 4) * (1 / 6) + M23 * (4 * ε ^ 2) := by
      have hinner_eval : ∀ s, (∫ t in (-ε)..ε, maj s t) =
          (η / 4) * (∫ t in (-ε)..ε, kerR s t) + M23 * (2 * ε) := by
        intro s
        have hi_k : IntervalIntegrable (fun t => (η / 4) * kerR s t) volume (-ε) ε :=
          ((continuous_const.mul (hkerR_cont.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable (-ε) ε
        rw [intervalIntegral.integral_add hi_k intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul]; ring
      simp_rw [hinner_eval]
      have ho_k : IntervalIntegrable (fun s => (η / 4) * (∫ t in (-ε)..ε, kerR s t)) volume (-ε) ε :=
        (continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hkerR_cont (-ε) ε)).intervalIntegrable (-ε) ε
      rw [intervalIntegral.integral_add ho_k intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      have hkerR_int : (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, kerR s t) = 1 / 6 := by
        have h1 : ∀ s, (∫ t in (-ε)..ε, kerR s t) =
            (1 / (4 * Real.pi)) * (∫ t in (-ε)..ε, ε / (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) := by
          intro s
          have h2 : (fun t => kerR s t) = fun t => (1 / (4 * Real.pi)) * (ε / (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) := by
            ext t; simp only [kerR]; ring
          rw [h2, intervalIntegral.integral_const_mul]
        simp_rw [h1]
        rw [intervalIntegral.integral_const_mul, cubeFace_scaled_integral hε_pos]
        field_simp [Real.pi_ne_zero]
        ring
      rw [hkerR_int]
      simp only [smul_eq_mul]
      ring
    exact houter_bound.trans_eq hmaj_eval
  -- Now split each of the 3 face-difference integrals in hI_eq into +ε and -ε faces and sum the 6 bounds!
  have hface_split : ∀ (i : Fin 3) (ptP ptM : ℝ → ℝ → E3),
      Continuous (fun p : ℝ × ℝ => ptP p.1 p.2) →
      Continuous (fun p : ℝ × ℝ => ptM p.1 p.2) →
      (∀ s t, ptP s t ≠ 0) → (∀ s t, ptM s t ≠ 0) →
      -(∫ s in (-ε)..ε, ∫ t in (-ε)..ε, (F i (ptP s t) - F i (ptM s t))) =
      ((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F i (ptP s t))) +
      ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F i (ptM s t))) := by
    intro i ptP ptM hcP hcM hneP hneM
    have hFP : Continuous (fun p : ℝ × ℝ => F i (ptP p.1 p.2)) :=
      continuous_iff_continuousAt.mpr fun p =>
        ContinuousAt.comp (g := F i) (f := fun q : ℝ × ℝ => ptP q.1 q.2)
          (hF_cd i _ (hneP p.1 p.2)).continuousAt hcP.continuousAt
    have hFM : Continuous (fun p : ℝ × ℝ => F i (ptM p.1 p.2)) :=
      continuous_iff_continuousAt.mpr fun p =>
        ContinuousAt.comp (g := F i) (f := fun q : ℝ × ℝ => ptM q.1 q.2)
          (hF_cd i _ (hneM p.1 p.2)).continuousAt hcM.continuousAt
    have hiP : ∀ s, IntervalIntegrable (fun t => F i (ptP s t)) volume (-ε) ε := fun s =>
      (hFP.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-ε) ε
    have hiM : ∀ s, IntervalIntegrable (fun t => F i (ptM s t)) volume (-ε) ε := fun s =>
      (hFM.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-ε) ε
    have hoP : IntervalIntegrable (fun s => ∫ t in (-ε)..ε, F i (ptP s t)) volume (-ε) ε :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFP (-ε) ε).intervalIntegrable (-ε) ε
    have hoM : IntervalIntegrable (fun s => ∫ t in (-ε)..ε, F i (ptM s t)) volume (-ε) ε :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFM (-ε) ε).intervalIntegrable (-ε) ε
    have hsub : (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, (F i (ptP s t) - F i (ptM s t))) =
        (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F i (ptP s t)) -
        (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F i (ptM s t)) := by
      simp_rw [intervalIntegral.integral_sub (hiP _) (hiM _)]
      exact intervalIntegral.integral_sub hoP hoM
    rw [hsub]; push_cast; ring
  have hnorm_mk3 : ∀ a b c : ℝ, ‖mk3 a b c‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
    intro a b c
    have hsq : ‖mk3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
      simpa [mk3] using norm_sq_eq (mk3 a b c)
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hle_mk3 : ∀ a b c : ℝ, |a| ≤ ε → |b| ≤ ε → |c| ≤ ε → ‖mk3 a b c‖ ≤ Real.sqrt 3 * ε := by
    intro a b c ha hb hc
    rw [hnorm_mk3]
    calc
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
        ≤ Real.sqrt (ε ^ 2 + ε ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by
          have ha2 : a ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hε_pos])
          have hb2 : b ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hε_pos])
          have hc2 : c ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hε_pos])
          linarith)
      _ = Real.sqrt (3 * ε ^ 2) := by ring_nf
      _ = Real.sqrt 3 * ε := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hε_pos.le]
  have hmk3_ne0 : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ s t, mk3 (σ * ε) s t ≠ 0 := fun σ hσ s t h => by
    have := congrArg (fun q : E3 => q 0) h; simp at this; rcases hσ with rfl | rfl <;> simp [hε_pos.ne'] at this
  have hmk3_ne1 : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ s t, mk3 s (σ * ε) t ≠ 0 := fun σ hσ s t h => by
    have := congrArg (fun q : E3 => q 1) h; simp at this; rcases hσ with rfl | rfl <;> simp [hε_pos.ne'] at this
  have hmk3_ne2 : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ s t, mk3 s t (σ * ε) ≠ 0 := fun σ hσ s t h => by
    have := congrArg (fun q : E3 => q 2) h; simp at this; rcases hσ with rfl | rfl <;> simp [hε_pos.ne'] at this
  have hc0 : ∀ c : ℝ, Continuous (fun p : ℝ × ℝ => mk3 c p.1 p.2) := fun c =>
    continuous_mk3.comp (continuous_const.prodMk continuous_id)
  have hc1 : ∀ c : ℝ, Continuous (fun p : ℝ × ℝ => mk3 p.1 c p.2) := fun c =>
    continuous_mk3.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hc2 : ∀ c : ℝ, Continuous (fun p : ℝ × ℝ => mk3 p.1 p.2 c) := fun c =>
    continuous_mk3.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hI_split : I - v x =
      (((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 ε s t)) - v x / 6) +
       ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 (-ε) s t)) - v x / 6)) +
      (((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s ε t)) - v x / 6) +
       ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s (-ε) t)) - v x / 6)) +
      (((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t ε)) - v x / 6) +
       ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t (-ε))) - v x / 6)) := by
    have hs0 := hface_split 0 (fun s t => mk3 ε s t) (fun s t => mk3 (-ε) s t) (hc0 ε) (hc0 (-ε))
      (fun s t => by simpa using hmk3_ne0 1 (Or.inl rfl) s t)
      (fun s t => by simpa using hmk3_ne0 (-1) (Or.inr rfl) s t)
    have hs1 := hface_split 1 (fun s t => mk3 s ε t) (fun s t => mk3 s (-ε) t) (hc1 ε) (hc1 (-ε))
      (fun s t => by simpa using hmk3_ne1 1 (Or.inl rfl) s t)
      (fun s t => by simpa using hmk3_ne1 (-1) (Or.inr rfl) s t)
    have hs2 := hface_split 2 (fun s t => mk3 s t ε) (fun s t => mk3 s t (-ε)) (hc2 ε) (hc2 (-ε))
      (fun s t => by simpa using hmk3_ne2 1 (Or.inl rfl) s t)
      (fun s t => by simpa using hmk3_ne2 (-1) (Or.inr rfl) s t)
    rw [hI_eq]
    linear_combination hs0 + hs1 + hs2
  let Bface : ℝ := (η / 4) * (1 / 6) + (Bv * (k ^ 2 / (4 * Real.pi)) + Bpd / (4 * Real.pi * ε)) * (4 * ε ^ 2)
  have he0p : ‖(-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 ε s t)) - v x / 6‖ ≤ Bface :=
    hface_est 0 1 (Or.inl rfl) (fun s t => mk3 ε s t) (hc0 ε) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3])
      (fun s hs t ht => hle_mk3 ε s t (by simp [abs_of_pos hε_pos]) (abs_le.mpr hs) (abs_le.mpr ht))
  have he0m : ‖(-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 (-ε) s t)) - v x / 6‖ ≤ Bface :=
    hface_est 0 (-1) (Or.inr rfl) (fun s t => mk3 (-ε) s t) (hc0 (-ε)) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3]; ring_nf)
      (fun s hs t ht => hle_mk3 (-ε) s t (by simp [abs_of_pos hε_pos]) (abs_le.mpr hs) (abs_le.mpr ht))
  have he1p : ‖(-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s ε t)) - v x / 6‖ ≤ Bface :=
    hface_est 1 1 (Or.inl rfl) (fun s t => mk3 s ε t) (hc1 ε) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3]; ring_nf)
      (fun s hs t ht => hle_mk3 s ε t (abs_le.mpr hs) (by simp [abs_of_pos hε_pos]) (abs_le.mpr ht))
  have he1m : ‖(-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s (-ε) t)) - v x / 6‖ ≤ Bface :=
    hface_est 1 (-1) (Or.inr rfl) (fun s t => mk3 s (-ε) t) (hc1 (-ε)) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3]; ring_nf)
      (fun s hs t ht => hle_mk3 s (-ε) t (abs_le.mpr hs) (by simp [abs_of_pos hε_pos]) (abs_le.mpr ht))
  have he2p : ‖(-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t ε)) - v x / 6‖ ≤ Bface :=
    hface_est 2 1 (Or.inl rfl) (fun s t => mk3 s t ε) (hc2 ε) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3]; ring_nf)
      (fun s hs t ht => hle_mk3 s t ε (abs_le.mpr hs) (abs_le.mpr ht) (by simp [abs_of_pos hε_pos]))
  have he2m : ‖(-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t (-ε))) - v x / 6‖ ≤ Bface :=
    hface_est 2 (-1) (Or.inr rfl) (fun s t => mk3 s t (-ε)) (hc2 (-ε)) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3]; ring_nf)
      (fun s hs t ht => hle_mk3 s t (-ε) (abs_le.mpr hs) (abs_le.mpr ht) (by simp [abs_of_pos hε_pos]))
  have hnorm_tot : ‖I - v x‖ ≤ 6 * Bface := by
    rw [hI_split]
    calc
      ‖(((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 ε s t)) - v x / 6) +
         ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 (-ε) s t)) - v x / 6)) +
        (((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s ε t)) - v x / 6) +
         ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s (-ε) t)) - v x / 6)) +
        (((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t ε)) - v x / 6) +
         ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t (-ε))) - v x / 6))‖
        ≤ (Bface + Bface) + (Bface + Bface) + (Bface + Bface) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add he2p he2m)))
          refine (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add he0p he0m))
            ((norm_add_le _ _).trans (add_le_add he1p he1m)))
      _ = 6 * Bface := by ring
  have h6B_lt : 6 * Bface < η := by
    have hB_eq : 6 * Bface = η / 4 + ε * (24 * Bv * (k ^ 2 / (4 * Real.pi)) * ε + 24 * Bpd / (4 * Real.pi)) := by
      simp only [Bface]
      field_simp [hε_pos.ne', Real.pi_ne_zero]
      ring
    have hinner_le : 24 * Bv * (k ^ 2 / (4 * Real.pi)) * ε + 24 * Bpd / (4 * Real.pi) ≤ Ctot := by
      have hterm1 : 24 * Bv * (k ^ 2 / (4 * Real.pi)) * ε ≤ 24 * Bv * (k ^ 2 / (4 * Real.pi)) * r :=
        mul_le_mul_of_nonneg_left hε_lt_r.le (by positivity)
      simp only [Ctot]
      linarith
    have hmul_le : ε * (24 * Bv * (k ^ 2 / (4 * Real.pi)) * ε + 24 * Bpd / (4 * Real.pi)) ≤ η / 4 :=
      (mul_le_mul_of_nonneg_left hinner_le hε_pos.le).trans hε_η
    linarith
  exact lt_of_le_of_lt hnorm_tot h6B_lt

/-! ### Part 5: 1D Complex Analyticity Along Line Segments in `(-r, r)³` -/

private lemma differentiableOn_boxInt {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} {V : Set ℂ} (hV : IsOpen V)
    {K K' : ℂ → E3 → ℂ} {g : E3 → ℂ}
    (hg : ContinuousOn g (boxSet a₀ b₀ a₁ b₁ a₂ b₂))
    (hK_cont : ContinuousOn (fun p : ℂ × E3 => K p.1 p.2) (V ×ˢ boxSet a₀ b₀ a₁ b₁ a₂ b₂))
    (hK'_cont : ContinuousOn (fun p : ℂ × E3 => K' p.1 p.2) (V ×ˢ boxSet a₀ b₀ a₁ b₁ a₂ b₂))
    (hdiff : ∀ z ∈ V, ∀ y ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂,
      HasDerivAt (fun w => K w y) (K' z y) z) :
    DifferentiableOn ℂ (fun z => boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun y => K z y * g y)) V := by
  intro z₀ hz₀
  obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  let ρ' : ℝ := ρ / 2
  have hρ'_pos : 0 < ρ' := by positivity
  have hρ'_lt : ρ' < ρ := by show ρ / 2 < ρ; linarith
  have hcb_sub : Metric.closedBall z₀ ρ' ⊆ V :=
    (Metric.closedBall_subset_ball hρ'_lt).trans hball_sub
  let s : Set ℂ := Metric.ball z₀ ρ'
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_sub_cb : s ⊆ Metric.closedBall z₀ ρ' := Metric.ball_subset_closedBall
  have hs_sub_V : s ⊆ V := hs_sub_cb.trans hcb_sub
  have hK'g_cont : ContinuousOn (fun p : ℂ × E3 => K' p.1 p.2 * g p.2)
      (Metric.closedBall z₀ ρ' ×ˢ boxSet a₀ b₀ a₁ b₁ a₂ b₂) :=
    (hK'_cont.mono (Set.prod_mono hcb_sub Set.Subset.rfl)).mul
      (hg.comp continuous_snd.continuousOn (fun p hp => hp.2))
  have hcomp_prod : IsCompact (Metric.closedBall z₀ ρ' ×ˢ boxSet a₀ b₀ a₁ b₁ a₂ b₂) :=
    (isCompact_closedBall z₀ ρ').prod (isCompact_boxSet a₀ b₀ a₁ b₁ a₂ b₂)
  obtain ⟨C₀, hC₀⟩ := hcomp_prod.exists_bound_of_continuousOn hK'g_cont
  let C : ℝ := max 0 C₀
  have hC0 : 0 ≤ C := le_max_left _ _
  have hC_bound : ∀ w ∈ s, ∀ y ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, ‖K' w y * g y‖ ≤ C := fun w hw y hy =>
    (hC₀ (w, y) ⟨hs_sub_cb hw, hy⟩).trans (le_max_right _ _)
  have hKg_cont_y : ∀ w ∈ s, ContinuousOn (fun y => K w y * g y) (boxSet a₀ b₀ a₁ b₁ a₂ b₂) := fun w hw =>
    (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hs_sub_V hw, hy⟩)).mul hg
  have hK'g_cont_y : ∀ w ∈ s, ContinuousOn (fun y => K' w y * g y) (boxSet a₀ b₀ a₁ b₁ a₂ b₂) := fun w hw =>
    (hK'_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hs_sub_V hw, hy⟩)).mul hg
  -- Step 1: differentiate the innermost z-integral for every w ∈ s
  have hstep1 : ∀ x ∈ Set.uIcc a₀ b₀, ∀ y ∈ Set.uIcc a₁ b₁, ∀ w ∈ s,
      HasDerivAt (fun w' => ∫ z in a₂..b₂, K w' (mk3 x y z) * g (mk3 x y z))
        (∫ z in a₂..b₂, K' w (mk3 x y z) * g (mk3 x y z)) w := by
    intro x hx y hy w hw
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w' z => K w' (mk3 x y z) * g (mk3 x y z))
      (F' := fun w' z => K' w' (mk3 x y z) * g (mk3 x y z))
      (a := a₂) (b := b₂) (μ := volume) (bound := fun _ => C) (hs_open.mem_nhds hw)
      (by
        filter_upwards [hs_open.mem_nhds hw] with w' hw'
        have hc : ContinuousOn (fun z => K w' (mk3 x y z) * g (mk3 x y z)) (Set.uIcc a₂ b₂) :=
          (hKg_cont_y w' hw').comp
            (continuous_mk3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
            (fun z hz => ⟨hx, hy, hz⟩)
        exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (((hKg_cont_y w hw).comp
        (continuous_mk3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        (fun z hz => ⟨hx, hy, hz⟩)).intervalIntegrable)
      (by
        have hc : ContinuousOn (fun z => K' w (mk3 x y z) * g (mk3 x y z)) (Set.uIcc a₂ b₂) :=
          (hK'g_cont_y w hw).comp
            (continuous_mk3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
            (fun z hz => ⟨hx, hy, hz⟩)
        exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun z hz w' hw' =>
        hC_bound w' hw' (mk3 x y z) ⟨hx, hy, Set.uIoc_subset_uIcc hz⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun z hz w' hw' =>
        (hdiff w' (hs_sub_V hw') (mk3 x y z) ⟨hx, hy, Set.uIoc_subset_uIcc hz⟩).mul_const _)
    exact hres.2
  -- Step 2: differentiate the middle y-integral for every w ∈ s
  have hstep2 : ∀ x ∈ Set.uIcc a₀ b₀, ∀ w ∈ s,
      HasDerivAt (fun w' => ∫ y in a₁..b₁, ∫ z in a₂..b₂, K w' (mk3 x y z) * g (mk3 x y z))
        (∫ y in a₁..b₁, ∫ z in a₂..b₂, K' w (mk3 x y z) * g (mk3 x y z)) w := by
    intro x hx w hw
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w' y => ∫ z in a₂..b₂, K w' (mk3 x y z) * g (mk3 x y z))
      (F' := fun w' y => ∫ z in a₂..b₂, K' w' (mk3 x y z) * g (mk3 x y z))
      (a := a₁) (b := b₁) (μ := volume) (bound := fun _ => C * |b₂ - a₂|) (hs_open.mem_nhds hw)
      (by
        filter_upwards [hs_open.mem_nhds hw] with w' hw'
        have hc : ContinuousOn (fun y => ∫ z in a₂..b₂, K w' (mk3 x y z) * g (mk3 x y z)) (Set.uIcc a₁ b₁) :=
          (continuousOn_inner1' (hKg_cont_y w' hw')).comp
            (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
        exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (((continuousOn_inner1' (hKg_cont_y w hw)).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)).intervalIntegrable)
      (by
        have hc : ContinuousOn (fun y => ∫ z in a₂..b₂, K' w (mk3 x y z) * g (mk3 x y z)) (Set.uIcc a₁ b₁) :=
          (continuousOn_inner1' (hK'g_cont_y w hw)).comp
            (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
        exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun y hy w' hw' =>
        intervalIntegral.norm_integral_le_of_norm_le_const fun z hz =>
          hC_bound w' hw' (mk3 x y z) ⟨hx, Set.uIoc_subset_uIcc hy, Set.uIoc_subset_uIcc hz⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun y hy w' hw' =>
        hstep1 x hx y (Set.uIoc_subset_uIcc hy) w' hw')
    exact hres.2
  -- Step 3: differentiate the outer x-integral at z₀ ∈ s
  have hz₀_mem : z₀ ∈ s := Metric.mem_ball_self hρ'_pos
  have hstep3 : HasDerivAt (fun w' => boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun y => K w' y * g y))
      (boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun y => K' z₀ y * g y)) z₀ := by
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w' x => ∫ y in a₁..b₁, ∫ z in a₂..b₂, K w' (mk3 x y z) * g (mk3 x y z))
      (F' := fun w' x => ∫ y in a₁..b₁, ∫ z in a₂..b₂, K' w' (mk3 x y z) * g (mk3 x y z))
      (a := a₀) (b := b₀) (μ := volume) (bound := fun _ => (C * |b₂ - a₂|) * |b₁ - a₁|)
      (hs_open.mem_nhds hz₀_mem)
      (by
        filter_upwards [hs_open.mem_nhds hz₀_mem] with w' hw'
        exact ((continuousOn_inner2 (hKg_cont_y w' hw')).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc)
      ((continuousOn_inner2 (hKg_cont_y z₀ hz₀_mem)).intervalIntegrable)
      (((continuousOn_inner2 (hK'g_cont_y z₀ hz₀_mem)).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc)
      (Eventually.of_forall fun x hx w' hw' =>
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy =>
          intervalIntegral.norm_integral_le_of_norm_le_const fun z hz =>
            hC_bound w' hw' (mk3 x y z) ⟨Set.uIoc_subset_uIcc hx, Set.uIoc_subset_uIcc hy, Set.uIoc_subset_uIcc hz⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun x hx w' hw' =>
        hstep2 x (Set.uIoc_subset_uIcc hx) w' hw')
    exact hres.2
  exact hstep3.differentiableAt.differentiableWithinAt

private lemma helmholtz_vanish_cube {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    {v : E3 → ℂ} (hv : ContDiff ℝ 2 v)
    (hhelm : ∀ y : E3, (∀ i : Fin 3, |y i| < 2 * r) → Δ v y + (k : ℂ) ^ 2 * v y = 0)
    (hsupp : ∀ y : E3, (∃ i : Fin 3, 5 * r ≤ |y i|) → v y = 0)
    {w₀ : E3} (hw₀ : ∀ i : Fin 3, |w₀ i| < r)
    (hvan_nhds : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ y : E3, dist y w₀ < ρ₀ → v y = 0) :
    ∀ w₁ : E3, (∀ i : Fin 3, |w₁ i| < r) → v w₁ = 0 := by
  intro w₁ hw₁
  rcases hvan_nhds with ⟨ρ₀, hρ₀, hvan⟩
  let d : E3 := w₁ - w₀
  let g : E3 → ℂ := fun y => Δ v y + (k : ℂ) ^ 2 * v y
  have hg_cont : Continuous g := by
    have hlap : Continuous (Δ v) := by
      have hEq : Δ v = fun y => pd 0 (pd 0 v) y + pd 1 (pd 1 v) y + pd 2 (pd 2 v) y := by
        ext y; exact laplacian_eq_sum_pd hv.contDiffAt
      rw [hEq]
      have hpd2 : ∀ i : Fin 3, Continuous (pd i (pd i v)) := fun i =>
        continuous_iff_continuousAt.mpr fun y =>
          (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
            ((contDiffAt_pd hv.contDiffAt i).continuousAt_fderiv (by norm_num))
      exact ((hpd2 0).add (hpd2 1)).add (hpd2 2)
    exact hlap.add (continuous_const.mul hv.continuous)
  -- Choose open rectangle V = (-δ, 1 + δ) × (-η, η) around [0, 1]
  let m : ℝ := max (max |w₀ 0| (max |w₀ 1| |w₀ 2|)) (max |w₁ 0| (max |w₁ 1| |w₁ 2|))
  have hm_lt : m < r := by
    simp only [m, max_lt_iff]
    exact ⟨⟨hw₀ 0, hw₀ 1, hw₀ 2⟩, ⟨hw₁ 0, hw₁ 1, hw₁ 2⟩⟩
  have hw₀_le_m : ∀ i : Fin 3, |w₀ i| ≤ m := fun i => by
    fin_cases i <;> simp only [m]
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hw₁_le_m : ∀ i : Fin 3, |w₁ i| ≤ m := fun i => by
    fin_cases i <;> simp only [m]
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let δ : ℝ := min (1 / 2) ((r - m) / (2 * (‖d‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  let η : ℝ := r / (2 * (‖d‖ + 1))
  have hη_pos : 0 < η := div_pos hr (by positivity)
  let V : Set ℂ := {z : ℂ | z.re ∈ Set.Ioo (-δ) (1 + δ) ∧ z.im ∈ Set.Ioo (-η) η}
  have hV_open : IsOpen V :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hV_convex : Convex ℝ V := by
    refine Convex.inter ?_ ?_
    · exact (convex_Ioo (-δ) (1 + δ)).linear_preimage Complex.reCLM.toLinearMap
    · exact (convex_Ioo (-η) η).linear_preimage Complex.imCLM.toLinearMap
  have hV_preconn : IsPreconnected V := hV_convex.isPreconnected
  have h0_mem : (0 : ℂ) ∈ V := by simp only [V, Set.mem_ofPred_eq, Set.mem_Ioo, Complex.zero_re, Complex.zero_im]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h1_mem : (1 : ℂ) ∈ V := by simp only [V, Set.mem_ofPred_eq, Set.mem_Ioo, Complex.one_re, Complex.one_im]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- For any t ∈ (-δ, 1 + δ), the point w₀ + t • d stays strictly inside (-r, r)³
  have hseg_in : ∀ t : ℝ, t ∈ Set.Ioo (-δ) (1 + δ) → ∀ i : Fin 3, |(w₀ + t • d) i| < r := by
    intro t ht i
    have hdi : |d i| ≤ ‖d‖ := abs_coord_le_norm d i
    have hδd : δ * ‖d‖ < (r - m) / 2 := by
      have h1 : δ ≤ (r - m) / (2 * (‖d‖ + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < ‖d‖ + 1 := by positivity
      calc
        δ * ‖d‖ ≤ ((r - m) / (2 * (‖d‖ + 1))) * ‖d‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ < ((r - m) / (2 * (‖d‖ + 1))) * (‖d‖ + 1) := by
          apply mul_lt_mul_of_pos_left (by linarith) (div_pos (by linarith) (by positivity))
        _ = (r - m) / 2 := by field_simp [hpos.ne']
    by_cases ht0 : t < 0
    · have ht_abs : |t| < δ := by rw [abs_of_neg ht0]; linarith [ht.1]
      have hcoord : (w₀ + t • d) i = w₀ i + t * d i := by simp
      rw [hcoord]
      calc
        |w₀ i + t * d i| ≤ |w₀ i| + |t * d i| := abs_add_le _ _
        _ = |w₀ i| + |t| * |d i| := by rw [abs_mul]
        _ ≤ m + δ * ‖d‖ := add_le_add (hw₀_le_m i)
            (mul_le_mul ht_abs.le hdi (abs_nonneg _) hδ_pos.le)
        _ < m + (r - m) / 2 := by linarith
        _ < r := by linarith
    · push Not at ht0
      by_cases ht1 : t ≤ 1
      · have hcoord : (w₀ + t • d) i = (1 - t) * w₀ i + t * w₁ i := by simp [d]; ring
        rw [hcoord]
        calc
          |(1 - t) * w₀ i + t * w₁ i| ≤ |(1 - t) * w₀ i| + |t * w₁ i| := abs_add_le _ _
          _ = (1 - t) * |w₀ i| + t * |w₁ i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
          _ ≤ (1 - t) * m + t * m := add_le_add
              (mul_le_mul_of_nonneg_left (hw₀_le_m i) (by linarith))
              (mul_le_mul_of_nonneg_left (hw₁_le_m i) ht0)
          _ = m := by ring
          _ < r := hm_lt
      · push Not at ht1
        have ht_abs : |t - 1| < δ := by rw [abs_of_pos (by linarith)]; linarith [ht.2]
        have hcoord : (w₀ + t • d) i = w₁ i + (t - 1) * d i := by simp [d]; ring
        rw [hcoord]
        calc
          |w₁ i + (t - 1) * d i| ≤ |w₁ i| + |(t - 1) * d i| := abs_add_le _ _
          _ = |w₁ i| + |t - 1| * |d i| := by rw [abs_mul]
          _ ≤ m + δ * ‖d‖ := add_le_add (hw₁_le_m i)
              (mul_le_mul ht_abs.le hdi (abs_nonneg _) hδ_pos.le)
          _ < m + (r - m) / 2 := by linarith
          _ < r := by linarith
  -- Holomorphic squared distance S(z, y) and complex Helmholtz kernel Φℂ(z, y)
  let S : ℂ → E3 → ℂ := fun z y =>
    ∑ i : Fin 3, ((y i : ℂ) - ((w₀ i : ℂ) + z * (d i : ℂ))) ^ 2
  let S' : ℂ → E3 → ℂ := fun z y =>
    ∑ i : Fin 3, (-2 : ℂ) * ((y i : ℂ) - ((w₀ i : ℂ) + z * (d i : ℂ))) * (d i : ℂ)
  let csqrt : ℂ → ℂ := fun w => Complex.exp ((1 / 2 : ℂ) * Complex.log w)
  let Φℂ : ℂ → E3 → ℂ := fun z y =>
    Complex.cos ((k : ℂ) * csqrt (S z y)) / (4 * (Real.pi : ℂ) * csqrt (S z y))
  let Φℂ' : ℂ → E3 → ℂ := fun z y =>
    let R := csqrt (S z y)
    let R' := ((1 / 2 : ℂ) * (S z y)⁻¹ * S' z y) * R
    (-(Complex.sin ((k : ℂ) * R) * ((k : ℂ) * R')) * (4 * (Real.pi : ℂ) * R) -
      Complex.cos ((k : ℂ) * R) * (4 * (Real.pi : ℂ) * R')) / (4 * (Real.pi : ℂ) * R) ^ 2
  -- Key positivity: Re(S z y) > 0 whenever z ∈ V and ∃ i, 2r ≤ |y i|
  have hS_slit : ∀ z ∈ V, ∀ y : E3, (∃ i : Fin 3, 2 * r ≤ |y i|) → S z y ∈ Complex.slitPlane := by
    intro z hz y ⟨i₀, hi₀⟩
    left
    have hre : (S z y).re =
        ∑ i : Fin 3, ((y i - (w₀ i + z.re * d i)) ^ 2 - (z.im * d i) ^ 2) := by
      simp only [S, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ((y i : ℂ) - ((w₀ i : ℂ) + z * (d i : ℂ))) =
          ((y i - (w₀ i + z.re * d i) : ℝ) : ℂ) + ((- (z.im * d i) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hterm, sq]
      simp [Complex.mul_re]
      ring
    rw [hre, Finset.sum_sub_distrib]
    have hterm_ge : r ^ 2 ≤ ∑ i : Fin 3, (y i - (w₀ i + z.re * d i)) ^ 2 := by
      have hlt : |(w₀ + z.re • d) i₀| < r := hseg_in z.re hz.1 i₀
      have hdiff_ge : r ≤ |y i₀ - (w₀ i₀ + z.re * d i₀)| := by
        have h1 : |y i₀| - |w₀ i₀ + z.re * d i₀| ≤ |y i₀ - (w₀ i₀ + z.re * d i₀)| :=
          abs_sub_abs_le_abs_sub _ _
        have h2 : |w₀ i₀ + z.re * d i₀| < r := by simpa using hlt
        linarith
      have hsq : r ^ 2 ≤ (y i₀ - (w₀ i₀ + z.re * d i₀)) ^ 2 := by
        have := sq_le_sq.mpr (by rwa [abs_of_pos hr] : |r| ≤ |y i₀ - (w₀ i₀ + z.re * d i₀)|)
        simpa using this
      calc
        r ^ 2 ≤ (y i₀ - (w₀ i₀ + z.re * d i₀)) ^ 2 := hsq
        _ ≤ ∑ i : Fin 3, (y i - (w₀ i + z.re * d i)) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin 3 => (y i - (w₀ i + z.re * d i)) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    have him_le : ∑ i : Fin 3, (z.im * d i) ^ 2 ≤ r ^ 2 / 4 := by
      have hsum : ∑ i : Fin 3, (z.im * d i) ^ 2 = z.im ^ 2 * ‖d‖ ^ 2 := by
        have hnd := norm_sq_eq d
        rw [Fin.sum_univ_three, hnd]
        ring
      rw [hsum]
      have hzim : |z.im| < η := abs_lt.mpr hz.2
      have hprod : |z.im| * ‖d‖ ≤ r / 2 := by
        have hpos : (0 : ℝ) < ‖d‖ + 1 := by positivity
        calc
          |z.im| * ‖d‖ ≤ η * ‖d‖ := mul_le_mul_of_nonneg_right hzim.le (norm_nonneg _)
          _ ≤ η * (‖d‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
          _ = r / 2 := by simp only [η]; field_simp [hpos.ne']
      have hsq : (|z.im| * ‖d‖) ^ 2 ≤ (r / 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hprod 2
      have heq : (|z.im| * ‖d‖) ^ 2 = z.im ^ 2 * ‖d‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      linarith
    nlinarith [sq_pos_of_pos hr]
  -- Continuity and complex differentiability of Φℂ on V × box for any box outside (-2r, 2r)³
  have hS_cont : Continuous (fun p : ℂ × E3 => S p.1 p.2) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hc_y : Continuous (fun p : ℂ × E3 => (p.2 i : ℂ)) :=
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp continuous_snd)
    exact (hc_y.sub (continuous_const.add (continuous_fst.mul continuous_const))).pow 2
  have hS'_cont : Continuous (fun p : ℂ × E3 => S' p.1 p.2) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hc_y : Continuous (fun p : ℂ × E3 => (p.2 i : ℂ)) :=
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp continuous_snd)
    exact (continuous_const.mul (hc_y.sub (continuous_const.add (continuous_fst.mul continuous_const)))).mul
      continuous_const
  have hS_deriv : ∀ z : ℂ, ∀ y : E3, HasDerivAt (fun w => S w y) (S' z y) z := by
    intro z y
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : HasDerivAt (fun w : ℂ => (y i : ℂ) - ((w₀ i : ℂ) + w * (d i : ℂ))) (-(d i : ℂ)) z := by
      have h1 : HasDerivAt (fun w : ℂ => w * (d i : ℂ)) (1 * (d i : ℂ)) z :=
        (hasDerivAt_id z).mul_const (d i : ℂ)
      have h2 := h1.const_add (w₀ i : ℂ)
      simpa using h2.const_sub (y i : ℂ)
    exact (hlin.pow 2).congr_deriv (by ring)
  have hbox_diff : ∀ a₀ b₀ a₁ b₁ a₂ b₂,
      (∀ y ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, ∃ i : Fin 3, 2 * r ≤ |y i|) →
      DifferentiableOn ℂ (fun z => boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun y => Φℂ z y * g y)) V := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ hbox_out
    have hcsqrt_cont : ContinuousOn (fun p : ℂ × E3 => csqrt (S p.1 p.2))
        (V ×ˢ boxSet a₀ b₀ a₁ b₁ a₂ b₂) := by
      intro p hp
      have hslit := hS_slit p.1 hp.1 p.2 (hbox_out p.2 hp.2)
      have hlog : ContinuousAt Complex.log (S p.1 p.2) :=
        (Complex.hasStrictDerivAt_log hslit).hasDerivAt.continuousAt
      have hlog_comp : ContinuousAt (fun q : ℂ × E3 => Complex.log (S q.1 q.2)) p :=
        ContinuousAt.comp (g := Complex.log) (f := fun q : ℂ × E3 => S q.1 q.2)
          hlog hS_cont.continuousAt
      have hc : ContinuousAt (fun q : ℂ × E3 => Complex.exp ((1 / 2 : ℂ) * Complex.log (S q.1 q.2))) p :=
        ContinuousAt.comp (g := Complex.exp) (f := fun q : ℂ × E3 => (1 / 2 : ℂ) * Complex.log (S q.1 q.2))
          Complex.continuous_exp.continuousAt (continuousAt_const.mul hlog_comp)
      exact hc.continuousWithinAt
    have hdenom_ne : ∀ p ∈ V ×ˢ boxSet a₀ b₀ a₁ b₁ a₂ b₂, 4 * (Real.pi : ℂ) * csqrt (S p.1 p.2) ≠ 0 := by
      intro p _
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (Complex.exp_ne_zero _)
    have hΦ_cont : ContinuousOn (fun p : ℂ × E3 => Φℂ p.1 p.2) (V ×ˢ boxSet a₀ b₀ a₁ b₁ a₂ b₂) :=
      (Complex.continuous_cos.comp_continuousOn (continuousOn_const.mul hcsqrt_cont)).div
        (continuousOn_const.mul hcsqrt_cont) hdenom_ne
    have hS_ne : ∀ p ∈ V ×ˢ boxSet a₀ b₀ a₁ b₁ a₂ b₂, S p.1 p.2 ≠ 0 := fun p hp =>
      Complex.slitPlane_ne_zero (hS_slit p.1 hp.1 p.2 (hbox_out p.2 hp.2))
    have hR'_cont : ContinuousOn
        (fun p : ℂ × E3 => ((1 / 2 : ℂ) * (S p.1 p.2)⁻¹ * S' p.1 p.2) * csqrt (S p.1 p.2))
        (V ×ˢ boxSet a₀ b₀ a₁ b₁ a₂ b₂) :=
      ((continuousOn_const.mul (hS_cont.continuousOn.inv₀ hS_ne)).mul hS'_cont.continuousOn).mul hcsqrt_cont
    have hΦ'_cont : ContinuousOn (fun p : ℂ × E3 => Φℂ' p.1 p.2) (V ×ˢ boxSet a₀ b₀ a₁ b₁ a₂ b₂) := by
      refine (((Complex.continuous_sin.comp_continuousOn (continuousOn_const.mul hcsqrt_cont)).mul
        (continuousOn_const.mul hR'_cont)).neg.mul (continuousOn_const.mul hcsqrt_cont)).sub
        ((Complex.continuous_cos.comp_continuousOn (continuousOn_const.mul hcsqrt_cont)).mul
        (continuousOn_const.mul hR'_cont)) |>.div ((continuousOn_const.mul hcsqrt_cont).pow 2)
        (fun p hp => pow_ne_zero 2 (hdenom_ne p hp))
    refine differentiableOn_boxInt hV_open hg_cont.continuousOn hΦ_cont hΦ'_cont ?_
    intro z hz y hy
    have hslit := hS_slit z hz y (hbox_out y hy)
    have hR_deriv : HasDerivAt (fun w => csqrt (S w y))
        (((1 / 2 : ℂ) * (S z y)⁻¹ * S' z y) * csqrt (S z y)) z := by
      have hlog := (Complex.hasStrictDerivAt_log hslit).hasDerivAt.comp z (hS_deriv z y)
      have hmul := hlog.const_mul (1 / 2 : ℂ)
      exact hmul.cexp.congr_deriv (by simp only [csqrt, Function.comp_def]; ring)
    have hnum_deriv : HasDerivAt (fun w => Complex.cos ((k : ℂ) * csqrt (S w y)))
        (-(Complex.sin ((k : ℂ) * csqrt (S z y)) *
          ((k : ℂ) * (((1 / 2 : ℂ) * (S z y)⁻¹ * S' z y) * csqrt (S z y))))) z := by
      exact ((hR_deriv.const_mul (k : ℂ)).ccos).congr_deriv (by ring)
    have hden_deriv : HasDerivAt (fun w => 4 * (Real.pi : ℂ) * csqrt (S w y))
        (4 * (Real.pi : ℂ) * (((1 / 2 : ℂ) * (S z y)⁻¹ * S' z y) * csqrt (S z y))) z := by
      simpa [mul_assoc] using hR_deriv.const_mul (4 * (Real.pi : ℂ))
    exact hnum_deriv.div hden_deriv (hdenom_ne (z, y) ⟨hz, hy⟩)
  -- Define F(z) := -shellInt (2r) (5r) (fun y => Φℂ z y * g y)
  let F : ℂ → ℂ := fun z => -shellInt (2 * r) (5 * r) (fun y => Φℂ z y * g y)
  have hF_diff : DifferentiableOn ℂ F V := by
    have hMle : -(5 * r) ≤ -(2 * r) := by linarith
    have hεMle : 2 * r ≤ 5 * r := by linarith
    have hb1 := hbox_diff (-(5 * r)) (-(2 * r)) (-(5 * r)) (5 * r) (-(5 * r)) (5 * r) fun y hy =>
      ⟨0, by have h0 := hy.1; rw [Set.uIcc_of_le hMle] at h0; rw [abs_of_neg (by linarith [h0.2])]; linarith [h0.2]⟩
    have hb2 := hbox_diff (2 * r) (5 * r) (-(5 * r)) (5 * r) (-(5 * r)) (5 * r) fun y hy =>
      ⟨0, by have h0 := hy.1; rw [Set.uIcc_of_le hεMle] at h0; rw [abs_of_pos (by linarith [h0.1])]; exact h0.1⟩
    have hb3 := hbox_diff (-(2 * r)) (2 * r) (-(5 * r)) (-(2 * r)) (-(5 * r)) (5 * r) fun y hy =>
      ⟨1, by have h1 := hy.2.1; rw [Set.uIcc_of_le hMle] at h1; rw [abs_of_neg (by linarith [h1.2])]; linarith [h1.2]⟩
    have hb4 := hbox_diff (-(2 * r)) (2 * r) (2 * r) (5 * r) (-(5 * r)) (5 * r) fun y hy =>
      ⟨1, by have h1 := hy.2.1; rw [Set.uIcc_of_le hεMle] at h1; rw [abs_of_pos (by linarith [h1.1])]; exact h1.1⟩
    have hb5 := hbox_diff (-(2 * r)) (2 * r) (-(2 * r)) (2 * r) (-(5 * r)) (-(2 * r)) fun y hy =>
      ⟨2, by have h2 := hy.2.2; rw [Set.uIcc_of_le hMle] at h2; rw [abs_of_neg (by linarith [h2.2])]; linarith [h2.2]⟩
    have hb6 := hbox_diff (-(2 * r)) (2 * r) (-(2 * r)) (2 * r) (2 * r) (5 * r) fun y hy =>
      ⟨2, by have h2 := hy.2.2; rw [Set.uIcc_of_le hεMle] at h2; rw [abs_of_pos (by linarith [h2.1])]; exact h2.1⟩
    exact (((((hb1.add hb2).add hb3).add hb4).add hb5).add hb6).neg
  -- Agreement of F(t) with v(w₀ + t • d) for real t ∈ (-δ, 1 + δ)
  have hF_real : ∀ t : ℝ, t ∈ Set.Ioo (-δ) (1 + δ) → F (t : ℂ) = v (w₀ + t • d) := by
    intro t ht
    have hxin : ∀ i : Fin 3, |(w₀ + t • d) i| < r := hseg_in t ht
    rw [green_representation_box hk hr hv hsupp hhelm hxin]
    have hΦ_eq : ∀ y : E3, (∃ i : Fin 3, 2 * r ≤ |y i|) →
        Φℂ (t : ℂ) y = helmPhi k (y - (w₀ + t • d)) := by
      intro y ⟨i₀, hi₀⟩
      have hne : y - (w₀ + t • d) ≠ 0 := by
        intro h0
        have h1 : y i₀ = (w₀ + t • d) i₀ := sub_eq_zero.mp (by simpa using congrArg (fun q : E3 => q i₀) h0)
        have h2 := hxin i₀
        rw [← h1] at h2; linarith
      have hpos : 0 < ‖y - (w₀ + t • d)‖ := norm_pos_iff.mpr hne
      have hS_eq : S (t : ℂ) y = ((‖y - (w₀ + t • d)‖ ^ 2 : ℝ) : ℂ) := by
        simp only [S, norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        push_cast; ring
      have hcsqrt_eq : csqrt (S (t : ℂ) y) = ((‖y - (w₀ + t • d)‖ : ℝ) : ℂ) := by
        rw [hS_eq]
        simp only [csqrt]
        rw [← Complex.ofReal_log (sq_nonneg _)]
        have hhalf : (1 / 2 : ℂ) * (Real.log (‖y - (w₀ + t • d)‖ ^ 2) : ℂ) =
            (((1 / 2 : ℝ) * Real.log (‖y - (w₀ + t • d)‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hhalf, ← Complex.ofReal_exp]
        congr 1
        rw [Real.log_pow]
        have : (1 / 2 : ℝ) * (↑(2 : ℕ) * Real.log ‖y - (w₀ + t • d)‖) = Real.log ‖y - (w₀ + t • d)‖ := by
          push_cast; ring
        rw [this, Real.exp_log hpos]
      simp only [Φℂ, helmPhi, hcsqrt_eq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
      push_cast; ring
    have hbox_congr : ∀ a₀ b₀ a₁ b₁ a₂ b₂,
        (∀ y ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, ∃ i : Fin 3, 2 * r ≤ |y i|) →
        boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun y => Φℂ (t : ℂ) y * g y) =
        boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun y => helmPhi k (y - (w₀ + t • d)) * g y) := by
      intro a₀ b₀ a₁ b₁ a₂ b₂ hbox_out
      unfold boxInt
      refine intervalIntegral.integral_congr fun x hx => ?_
      refine intervalIntegral.integral_congr fun y hy => ?_
      refine intervalIntegral.integral_congr fun z hz => ?_
      dsimp only
      rw [hΦ_eq (mk3 x y z) (hbox_out (mk3 x y z) ⟨hx, hy, hz⟩)]
    have hMle : -(5 * r) ≤ -(2 * r) := by linarith
    have hεMle : 2 * r ≤ 5 * r := by linarith
    simp only [F, shellInt, g]
    congr 1
    rw [hbox_congr (-(5 * r)) (-(2 * r)) (-(5 * r)) (5 * r) (-(5 * r)) (5 * r) (fun y hy =>
          ⟨0, by have h0 := hy.1; rw [Set.uIcc_of_le hMle] at h0; rw [abs_of_neg (by linarith [h0.2])]; linarith [h0.2]⟩),
        hbox_congr (2 * r) (5 * r) (-(5 * r)) (5 * r) (-(5 * r)) (5 * r) (fun y hy =>
          ⟨0, by have h0 := hy.1; rw [Set.uIcc_of_le hεMle] at h0; rw [abs_of_pos (by linarith [h0.1])]; exact h0.1⟩),
        hbox_congr (-(2 * r)) (2 * r) (-(5 * r)) (-(2 * r)) (-(5 * r)) (5 * r) (fun y hy =>
          ⟨1, by have h1 := hy.2.1; rw [Set.uIcc_of_le hMle] at h1; rw [abs_of_neg (by linarith [h1.2])]; linarith [h1.2]⟩),
        hbox_congr (-(2 * r)) (2 * r) (2 * r) (5 * r) (-(5 * r)) (5 * r) (fun y hy =>
          ⟨1, by have h1 := hy.2.1; rw [Set.uIcc_of_le hεMle] at h1; rw [abs_of_pos (by linarith [h1.1])]; exact h1.1⟩),
        hbox_congr (-(2 * r)) (2 * r) (-(2 * r)) (2 * r) (-(5 * r)) (-(2 * r)) (fun y hy =>
          ⟨2, by have h2 := hy.2.2; rw [Set.uIcc_of_le hMle] at h2; rw [abs_of_neg (by linarith [h2.2])]; linarith [h2.2]⟩),
        hbox_congr (-(2 * r)) (2 * r) (-(2 * r)) (2 * r) (2 * r) (5 * r) (fun y hy =>
          ⟨2, by have h2 := hy.2.2; rw [Set.uIcc_of_le hεMle] at h2; rw [abs_of_pos (by linarith [h2.1])]; exact h2.1⟩)]
  -- Frequently zero in 𝓝[≠] 0 → identically zero on V → F 1 = 0 → v w₁ = 0
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    rcases hU with ⟨ε₀, hε₀, hsub⟩
    let t : ℝ := min (ε₀ / 2) (min (δ / 2) (ρ₀ / (2 * (‖d‖ + 1))))
    have ht_pos : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have ht_mem : (t : ℂ) ∈ U := hsub ⟨by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith),
      by simpa using ht_pos.ne'⟩
    refine ⟨(t : ℂ), ht_mem, ?_⟩
    have ht_Ioo : t ∈ Set.Ioo (-δ) (1 + δ) :=
      ⟨by linarith, lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)⟩
    rw [hF_real t ht_Ioo]
    apply hvan
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have h1 : t ≤ ρ₀ / (2 * (‖d‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : (0 : ℝ) < ‖d‖ + 1 := by positivity
    calc
      t * ‖d‖ ≤ (ρ₀ / (2 * (‖d‖ + 1))) * ‖d‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < (ρ₀ / (2 * (‖d‖ + 1))) * (‖d‖ + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hρ₀ (by positivity))
      _ = ρ₀ / 2 := by field_simp [hpos.ne']
      _ < ρ₀ := by linarith
  have hF_zero : Set.EqOn F 0 V :=
    (hF_diff.analyticOnNhd hV_open).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hV_preconn h0_mem hfreq
  have hF1 : F (1 : ℂ) = 0 := hF_zero h1_mem
  have h1_Ioo : (1 : ℝ) ∈ Set.Ioo (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
  have hv1 := hF_real 1 h1_Ioo
  simp only [Complex.ofReal_one, one_smul, d, add_sub_cancel] at hv1
  exact hv1.symm.trans hF1

/-! ### Part 6: Smooth `ContDiffBump` Cutoff and Connectedness Clopen Argument -/

end HelmholtzUCP

theorem OMA.solution : OMA.R_single_far_field_sound_soft_obstacle_R2.H2 := by
  intro k hk U Ω u hU_open hU_conn hΩ_open hΩ_ne hΩ_sub hu_cd hu_helm hu_zero
  -- Let W := interior {x ∈ U | u x = 0}
  let W : Set E3 := interior {x ∈ U | u x = 0}
  have hW_open : IsOpen W := isOpen_interior
  have hW_sub : W ⊆ U := fun x hx => (interior_subset hx).1
  have hΩ_sub_W : Ω ⊆ W :=
    interior_maximal (fun x hx => ⟨hΩ_sub hx, hu_zero x hx⟩) hΩ_open
  have hW_ne : W.Nonempty := hΩ_ne.mono hΩ_sub_W
  -- Key clopen step: U ∩ closure W ⊆ W
  have hW_rel_closed : U ∩ closure W ⊆ W := by
    intro x₀ ⟨hx₀_U, hx₀_cl⟩
    -- Pick r > 0 so closedBall x₀ (6 * r) ⊆ U
    obtain ⟨R₀, hR₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
    let r : ℝ := R₀ / 7
    have hr_pos : 0 < r := by positivity
    have hr_lt : 6 * r < R₀ := by show 6 * (R₀ / 7) < R₀; linarith
    have hcb_sub : Metric.closedBall x₀ (6 * r) ⊆ U :=
      (Metric.closedBall_subset_ball hr_lt).trans hball_sub
    -- Smooth cutoff bump function centered at 0 with rIn = 4r, rOut = 5r
    let b : ContDiffBump (0 : E3) := ⟨4 * r, 5 * r, by linarith, by linarith⟩
    classical
    let v : E3 → ℂ := fun p => if x₀ + p ∈ U then ((b p : ℝ) : ℂ) * u (x₀ + p) else 0
    have hv_cd : ContDiff ℝ 2 v := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hp : ‖p‖ < 6 * r
      · have hopen_ball : Metric.ball (0 : E3) (6 * r) ∈ 𝓝 p :=
          Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hp)
        have heq : v =ᶠ[𝓝 p] fun q => ((b q : ℝ) : ℂ) * u (x₀ + q) := by
          filter_upwards [hopen_ball] with q hq
          have hqin : x₀ + q ∈ U := hcb_sub (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
            exact le_of_lt (by simpa [Metric.mem_ball] using hq))
          simp [v, hqin]
        have hu_at : ContDiffAt ℝ 2 (fun q => u (x₀ + q)) p := by
          have hx₀p : x₀ + p ∈ U := hcb_sub (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
            exact hp.le)
          exact (hu_cd.contDiffAt (hU_open.mem_nhds hx₀p)).comp p (contDiffAt_const.add contDiffAt_id)
        have hb_at : ContDiffAt ℝ 2 (fun q => ((b q : ℝ) : ℂ)) p :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp p b.contDiffAt
        exact (hb_at.mul hu_at).congr_of_eventuallyEq heq
      · push Not at hp
        have hgt : 5 * r < ‖p‖ := by linarith
        have hopen_out : {q : E3 | 5 * r < ‖q‖} ∈ 𝓝 p :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
        have heq : v =ᶠ[𝓝 p] fun _ => (0 : ℂ) := by
          filter_upwards [hopen_out] with q hq
          have hb0 : b q = 0 := b.zero_of_le_dist (by
            rw [dist_zero_right]; exact le_of_lt hq)
          by_cases hqU : x₀ + q ∈ U <;> simp [v, hqU, hb0]
        exact contDiffAt_const.congr_of_eventuallyEq heq
    have hv_eq_u_inner : ∀ y : E3, (∀ i : Fin 3, |y i| < 2 * r) → v y = u (x₀ + y) := by
      intro y hy
      have hnorm : ‖y‖ < 4 * r := by
        have hsq : ‖y‖ ^ 2 < (4 * r) ^ 2 := by
          rw [norm_sq_eq]
          have h0 : (y 0) ^ 2 < (2 * r) ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos (by linarith : 0 < 2 * r)] using hy 0)
          have h1 : (y 1) ^ 2 < (2 * r) ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos (by linarith : 0 < 2 * r)] using hy 1)
          have h2 : (y 2) ^ 2 < (2 * r) ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos (by linarith : 0 < 2 * r)] using hy 2)
          nlinarith
        nlinarith [norm_nonneg y]
      have hyU : x₀ + y ∈ U := hcb_sub (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith)
      have hb1 : b y = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm.le)
      simp [v, hyU, hb1]
    have hv_helm : ∀ y : E3, (∀ i : Fin 3, |y i| < 2 * r) → Δ v y + (k : ℂ) ^ 2 * v y = 0 := by
      intro y hy
      have hopen_cube : {q : E3 | ∀ i : Fin 3, |q i| < 2 * r} ∈ 𝓝 y := by
        have h0 : IsOpen {q : E3 | |q 0| < 2 * r} :=
          isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 3)).continuous) continuous_const
        have h1 : IsOpen {q : E3 | |q 1| < 2 * r} :=
          isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 3)).continuous) continuous_const
        have h2 : IsOpen {q : E3 | |q 2| < 2 * r} :=
          isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (2 : Fin 3)).continuous) continuous_const
        have heq_set : {q : E3 | ∀ i : Fin 3, |q i| < 2 * r} =
            {q : E3 | |q 0| < 2 * r} ∩ ({q : E3 | |q 1| < 2 * r} ∩ {q : E3 | |q 2| < 2 * r}) := by
          ext q; constructor
          · intro hq; exact ⟨hq 0, hq 1, hq 2⟩
          · rintro ⟨hq0, hq1, hq2⟩ i; fin_cases i <;> assumption
        rw [heq_set]
        exact (h0.inter (h1.inter h2)).mem_nhds ⟨hy 0, hy 1, hy 2⟩
      have heq_v : v =ᶠ[𝓝 y] fun q => u (x₀ + q) := by
        filter_upwards [hopen_cube] with q hq
        exact hv_eq_u_inner q hq
      have hlap_eq : Δ v y = Δ (fun q => u (x₀ + q)) y := by
        have hcd1 : ContDiffAt ℝ 2 (fun q => u (x₀ + q)) y :=
          hv_cd.contDiffAt.congr_of_eventuallyEq heq_v.symm
        rw [laplacian_eq_sum_pd hv_cd.contDiffAt, laplacian_eq_sum_pd hcd1]
        have hpd_eq : ∀ i : Fin 3, pd i (pd i v) y = pd i (pd i (fun q => u (x₀ + q))) y := by
          intro i
          have h1 : pd i v =ᶠ[𝓝 y] pd i (fun q => u (x₀ + q)) := by
            filter_upwards [heq_v.eventuallyEq_nhds] with q hq
            unfold pd; rw [hq.fderiv_eq]
          change (fderiv ℝ (pd i v) y) (EuclideanSpace.single i 1) =
            (fderiv ℝ (pd i (fun q => u (x₀ + q))) y) (EuclideanSpace.single i 1)
          rw [h1.fderiv_eq]
        rw [hpd_eq 0, hpd_eq 1, hpd_eq 2]
      have hyU : x₀ + y ∈ U := hcb_sub (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        have hsq : ‖y‖ ^ 2 < (4 * r) ^ 2 := by
          rw [norm_sq_eq]
          have h0 : (y 0) ^ 2 < (2 * r) ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos (by linarith : 0 < 2 * r)] using hy 0)
          have h1 : (y 1) ^ 2 < (2 * r) ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos (by linarith : 0 < 2 * r)] using hy 1)
          have h2 : (y 2) ^ 2 < (2 * r) ^ 2 := sq_lt_sq.mpr (by simpa [abs_of_pos (by linarith : 0 < 2 * r)] using hy 2)
          nlinarith
        nlinarith [norm_nonneg y])
      rw [hlap_eq, laplacian_comp_add_left (hu_cd.contDiffAt (hU_open.mem_nhds hyU)), hv_eq_u_inner y hy]
      exact hu_helm (x₀ + y) hyU
    have hv_supp : ∀ y : E3, (∃ i : Fin 3, 5 * r ≤ |y i|) → v y = 0 := by
      intro y ⟨i, hi⟩
      have hb0 : b y = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right]
        exact hi.trans (abs_coord_le_norm y i))
      by_cases hyU : x₀ + y ∈ U <;> simp [v, hyU, hb0]
    -- Since x₀ ∈ closure W, pick x₁ ∈ W with ‖x₁ - x₀‖ < r
    obtain ⟨x₁, hx₁_W, hx₁_dist⟩ := Metric.mem_closure_iff.mp hx₀_cl r hr_pos
    have hx₁_ball : x₁ ∈ Metric.ball x₀ r := by rwa [Metric.mem_ball, dist_comm]
    let w₀ : E3 := x₁ - x₀
    have hw₀ : ∀ i : Fin 3, |w₀ i| < r := fun i =>
      lt_of_le_of_lt (abs_coord_le_norm w₀ i) (by simpa [Metric.mem_ball, dist_eq_norm, w₀] using hx₁_ball)
    -- Since W is open and x₁ ∈ W, u vanishes on a ball around x₁ = x₀ + w₀
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hW_open x₁ hx₁_W
    let ρ₀ : ℝ := min ρ₁ r
    have hρ₀_pos : 0 < ρ₀ := lt_min hρ₁_pos hr_pos
    have hvan_nhds : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : E3, dist y w₀ < ρ → v y = 0 := by
      refine ⟨ρ₀, hρ₀_pos, fun y hy => ?_⟩
      have hy_in : ∀ i : Fin 3, |y i| < 2 * r := fun i => by
        have h1 : |y i - w₀ i| < r :=
          lt_of_le_of_lt (abs_coord_le_norm (y - w₀) i)
            (lt_of_lt_of_le (by simpa [dist_eq_norm] using hy) (show ρ₀ ≤ r from min_le_right _ _))
        have h2 : |y i| ≤ |y i - w₀ i| + |w₀ i| := by
          have := abs_add_le (y i - w₀ i) (w₀ i); simpa using this
        linarith [hw₀ i]
      rw [hv_eq_u_inner y hy_in]
      have hx_mem : x₀ + y ∈ W := hρ₁_sub (by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x₀ + y - x₁ = y - w₀ := by simp only [w₀]; abel
        rw [hsub]
        exact lt_of_lt_of_le (by simpa [dist_eq_norm] using hy) (show ρ₀ ≤ ρ₁ from min_le_left _ _))
      exact (interior_subset hx_mem).2
    -- Apply helmholtz_vanish_cube to conclude v = 0 on (-r, r)³, hence u = 0 on ball x₀ r!
    have hv_zero_cube := helmholtz_vanish_cube hk hr_pos hv_cd hv_helm hv_supp hw₀ hvan_nhds
    have hball_r_sub : Metric.ball x₀ r ⊆ {x ∈ U | u x = 0} := by
      intro x hx
      have hdx : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hxU : x ∈ U := hcb_sub (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
      have hcoords : ∀ i : Fin 3, |(x - x₀) i| < r := fun i =>
        lt_of_le_of_lt (abs_coord_le_norm (x - x₀) i) hdx
      have hv0 : v (x - x₀) = 0 := hv_zero_cube (x - x₀) hcoords
      have hveq : v (x - x₀) = u x := by
        simpa [add_sub_cancel] using hv_eq_u_inner (x - x₀) (fun i => by linarith [hcoords i])
      exact ⟨hxU, hveq.symm.trans hv0⟩
    exact mem_interior.mpr ⟨Metric.ball x₀ r, hball_r_sub, Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
  -- Connectedness clopen argument: U ⊆ W
  have hU_sub_W : U ⊆ W := by
    have hU_cov : U ⊆ W ∪ (closure W)ᶜ := fun x hx => by
      by_cases hcl : x ∈ closure W
      · exact Or.inl (hW_rel_closed ⟨hx, hcl⟩)
      · exact Or.inr hcl
    have hdisj : U ∩ (W ∩ (closure W)ᶜ) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hxW, hxncl⟩
      exact hxncl (subset_closure hxW)
    have hW_inter_ne : (U ∩ W).Nonempty := by
      rcases hW_ne with ⟨x, hxW⟩
      exact ⟨x, hW_sub hxW, hxW⟩
    have hnot_compl : ¬ (U ∩ (closure W)ᶜ).Nonempty := by
      intro hcompl_ne
      obtain ⟨y, hy⟩ := hU_conn.isPreconnected W (closure W)ᶜ hW_open isClosed_closure.isOpen_compl
        hU_cov hW_inter_ne hcompl_ne
      rw [hdisj] at hy
      exact hy
    intro x hx
    rcases hU_cov hx with hxW | hxncl
    · exact hxW
    · exact absurd ⟨x, hx, hxncl⟩ hnot_compl
  intro x hx
  exact (interior_subset (hU_sub_W hx)).2
