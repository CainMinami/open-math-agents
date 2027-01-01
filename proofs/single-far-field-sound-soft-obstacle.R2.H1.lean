import OMAReductions.R_single_far_field_sound_soft_obstacle_R2

-- Step single-far-field-sound-soft-obstacle.R2.H1: Rellich's lemma + exterior unique continuation for (Δ + k²) v = 0 in ℝ³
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

private theorem helmholtz_ucp : OMA.R_single_far_field_sound_soft_obstacle_R2.H2 := by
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


section RellichH1

/-! ### Part 7 (H1): Spherical coordinates, spherical-shell divergence theorem, and flux L² bound -/

private noncomputable def sphereDir (θ φ : ℝ) : E3 :=
  mk3 (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) (Real.cos θ)

private noncomputable def eTheta (θ φ : ℝ) : E3 :=
  mk3 (Real.cos θ * Real.cos φ) (Real.cos θ * Real.sin φ) (-Real.sin θ)

private noncomputable def ePhi (φ : ℝ) : E3 :=
  mk3 (-Real.sin φ) (Real.cos φ) 0

private lemma norm_sphereDir (θ φ : ℝ) : ‖sphereDir θ φ‖ = 1 := by
  have hsq : ‖sphereDir θ φ‖ ^ 2 = 1 := by
    rw [sphereDir, norm_mk3_sq]
    have h1 := Real.sin_sq_add_cos_sq φ
    have h2 := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.sin θ)]
  nlinarith [norm_nonneg (sphereDir θ φ)]

private lemma norm_smul_sphereDir {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    ‖r • sphereDir θ φ‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, norm_sphereDir, mul_one]

private lemma continuous_sphereDir : Continuous (fun p : ℝ × ℝ => sphereDir p.1 p.2) := by
  unfold sphereDir
  exact continuous_mk3.comp
    (((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)).prodMk
        (Real.continuous_cos.comp continuous_fst)))

private lemma continuous_eTheta : Continuous (fun p : ℝ × ℝ => eTheta p.1 p.2) := by
  unfold eTheta
  exact continuous_mk3.comp
    (((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (((Real.continuous_cos.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)).prodMk
        ((Real.continuous_sin.comp continuous_fst).neg)))

private lemma continuous_ePhi : Continuous ePhi := by
  unfold ePhi
  exact continuous_mk3.comp
    ((Real.continuous_sin.neg).prodMk (Real.continuous_cos.prodMk continuous_const))

private noncomputable def sphMap (q : E3) : E3 :=
  q 0 • sphereDir (q 1) (q 2)

private lemma sphMap_apply_zero (q : E3) : sphMap q 0 = q 0 * Real.sin (q 1) * Real.cos (q 2) := by
  simp [sphMap, sphereDir, mul_assoc]

private lemma sphMap_apply_one (q : E3) : sphMap q 1 = q 0 * Real.sin (q 1) * Real.sin (q 2) := by
  simp [sphMap, sphereDir, mul_assoc]

private lemma sphMap_apply_two (q : E3) : sphMap q 2 = q 0 * Real.cos (q 1) := by
  simp [sphMap, sphereDir]

private lemma sphMap_mk3 (r θ φ : ℝ) : sphMap (mk3 r θ φ) = r • sphereDir θ φ := by
  simp [sphMap]

private lemma norm_sphMap {q : E3} (hr : 0 ≤ q 0) : ‖sphMap q‖ = q 0 :=
  norm_smul_sphereDir hr (q 1) (q 2)

private noncomputable def sphInt (r : ℝ) (f : E3 → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
    f (r • sphereDir θ φ) * ((Real.sin θ : ℝ) : ℂ)

private noncomputable def sphIntR (r : ℝ) (f : E3 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
    f (r • sphereDir θ φ) * Real.sin θ

private lemma sphIntR_const (r c : ℝ) : sphIntR r (fun _ => c) = 4 * Real.pi * c := by
  unfold sphIntR
  have h1 : ∀ θ : ℝ, (∫ _φ in (-Real.pi)..Real.pi, c * Real.sin θ) = (2 * Real.pi) * (c * Real.sin θ) := by
    intro θ
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin]
  simp only [Real.cos_zero, Real.cos_pi]
  ring

private lemma sphInt_ofReal (r : ℝ) (f : E3 → ℝ) :
    sphInt r (fun p => (f p : ℂ)) = (sphIntR r f : ℂ) := by
  unfold sphInt sphIntR
  have h1 : ∀ θ : ℝ, (∫ φ in (-Real.pi)..Real.pi, (f (r • sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) =
      ((∫ φ in (-Real.pi)..Real.pi, f (r • sphereDir θ φ) * Real.sin θ : ℝ) : ℂ) := by
    intro θ
    have heq : (fun φ => (f (r • sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) =
        fun φ => ((f (r • sphereDir θ φ) * Real.sin θ : ℝ) : ℂ) := by ext φ; push_cast; rfl
    rw [heq, intervalIntegral.integral_ofReal]
  simp_rw [h1]
  exact intervalIntegral.integral_ofReal

private noncomputable def radDeriv (v : E3 → ℂ) (p : E3) : ℂ :=
  fderiv ℝ v p (‖p‖⁻¹ • p)

private lemma radDeriv_eq_sum_pd {v : E3 → ℂ} {p : E3} (_hp : p ≠ 0) :
    radDeriv v p =
      ((p 0 / ‖p‖ : ℝ) : ℂ) * pd 0 v p +
      ((p 1 / ‖p‖ : ℝ) : ℂ) * pd 1 v p +
      ((p 2 / ‖p‖ : ℝ) : ℂ) * pd 2 v p := by
  unfold radDeriv pd
  have hvec : ‖p‖⁻¹ • p = (p 0 / ‖p‖) • e0 + (p 1 / ‖p‖) • e1 + (p 2 / ‖p‖) • e2 := by
    rw [← mk3_eta p]
    ext i
    fin_cases i <;> simp [mk3, e0, e1, e2, div_eq_inv_mul, mul_comm]
  rw [hvec, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [Complex.real_smul, e0, e1, e2]

private lemma radDeriv_smul_sphereDir {v : E3 → ℂ} {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    radDeriv v (r • sphereDir θ φ) =
      ((sphereDir θ φ 0 : ℝ) : ℂ) * pd 0 v (r • sphereDir θ φ) +
      ((sphereDir θ φ 1 : ℝ) : ℂ) * pd 1 v (r • sphereDir θ φ) +
      ((sphereDir θ φ 2 : ℝ) : ℂ) * pd 2 v (r • sphereDir θ φ) := by
  have hne : r • sphereDir θ φ ≠ 0 := by
    intro h0
    have := norm_smul_sphereDir hr.le θ φ
    rw [h0, norm_zero] at this
    linarith
  rw [radDeriv_eq_sum_pd hne, norm_smul_sphereDir hr.le]
  have h0 : (r • sphereDir θ φ) 0 / r = sphereDir θ φ 0 := by simp [mul_div_cancel_left₀ _ hr.ne']
  have h1 : (r • sphereDir θ φ) 1 / r = sphereDir θ φ 1 := by simp [mul_div_cancel_left₀ _ hr.ne']
  have h2 : (r • sphereDir θ φ) 2 / r = sphereDir θ φ 2 := by simp [mul_div_cancel_left₀ _ hr.ne']
  rw [h0, h1, h2]

private lemma hasDerivAt_sphMap_0 (r θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => sphMap (mk3 t θ φ)) (sphereDir θ φ) r := by
  have h : (fun t : ℝ => sphMap (mk3 t θ φ)) = fun t => t • sphereDir θ φ := by
    funext t; exact sphMap_mk3 t θ φ
  rw [h]
  simpa using (hasDerivAt_id r).smul_const (sphereDir θ φ)

private lemma hasDerivAt_sphMap_1 (r θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => sphMap (mk3 r t φ)) (r • eTheta θ φ) θ := by
  have h : (fun t : ℝ => sphMap (mk3 r t φ)) =
      fun t => (r * Real.sin t * Real.cos φ) • e0 + (r * Real.sin t * Real.sin φ) • e1 +
        (r * Real.cos t) • e2 := by
    funext t; rw [sphMap_mk3, sphereDir, mk3_eq_lin]; simp [smul_add, smul_smul, mul_assoc]
  rw [h]
  have h0 : HasDerivAt (fun t : ℝ => r * Real.sin t * Real.cos φ) (r * Real.cos θ * Real.cos φ) θ := by
    have := ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.cos φ)
    exact this.congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ => r * Real.sin t * Real.sin φ) (r * Real.cos θ * Real.sin φ) θ := by
    have := ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.sin φ)
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => r * Real.cos t) (-(r * Real.sin θ)) θ := by
    have := (Real.hasDerivAt_cos θ).const_mul r
    exact this.congr_deriv (by ring)
  have htot := ((h0.smul_const e0).add (h1.smul_const e1)).add (h2.smul_const e2)
  refine htot.congr_deriv ?_
  rw [eTheta, mk3_eq_lin]
  simp [smul_add, smul_smul, mul_assoc]

private lemma hasDerivAt_sphMap_2 (r θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => sphMap (mk3 r θ t)) ((r * Real.sin θ) • ePhi φ) φ := by
  have h : (fun t : ℝ => sphMap (mk3 r θ t)) =
      fun t => (r * Real.sin θ * Real.cos t) • e0 + (r * Real.sin θ * Real.sin t) • e1 +
        (r * Real.cos θ) • e2 := by
    funext t; rw [sphMap_mk3, sphereDir, mk3_eq_lin]; simp [smul_add, smul_smul, mul_assoc]
  rw [h]
  have h0 : HasDerivAt (fun t : ℝ => r * Real.sin θ * Real.cos t) (-(r * Real.sin θ * Real.sin φ)) φ := by
    have := (Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ)
    exact this.congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ => r * Real.sin θ * Real.sin t) (r * Real.sin θ * Real.cos φ) φ := by
    have := (Real.hasDerivAt_sin φ).const_mul (r * Real.sin θ)
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun _t : ℝ => r * Real.cos θ) (0 : ℝ) φ := hasDerivAt_const φ _
  have htot := ((h0.smul_const e0).add (h1.smul_const e1)).add (h2.smul_const e2)
  refine htot.congr_deriv ?_
  rw [ePhi, mk3_eq_lin]
  simp [smul_add, smul_smul, mul_assoc]

private lemma fderiv_apply_eq_sum_pd {f : E3 → ℂ} {p v : E3} :
    fderiv ℝ f p v =
      (v 0 : ℂ) * pd 0 f p + (v 1 : ℂ) * pd 1 f p + (v 2 : ℂ) * pd 2 f p := by
  have hv : v = v 0 • e0 + v 1 • e1 + v 2 • e2 := by rw [← mk3_eq_lin, mk3_eta]
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  simp only [Complex.real_smul, pd, e0, e1, e2]

private lemma contDiff_sphMap : ContDiff ℝ ∞ sphMap := by
  have h : sphMap = fun q : E3 =>
      (q 0 * Real.sin (q 1) * Real.cos (q 2)) • e0 +
      (q 0 * Real.sin (q 1) * Real.sin (q 2)) • e1 +
      (q 0 * Real.cos (q 1)) • e2 := by
    funext q; rw [sphMap, sphereDir, mk3_eq_lin]; simp [smul_add, smul_smul, mul_assoc]
  rw [h]
  have h0 : ContDiff ℝ ∞ (fun q : E3 => q 0) := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun q : E3 => q 1) := (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ (fun q : E3 => q 2) := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  exact ((((h0.mul (Real.contDiff_sin.comp h1)).mul (Real.contDiff_cos.comp h2)).smul contDiff_const).add
    (((h0.mul (Real.contDiff_sin.comp h1)).mul (Real.contDiff_sin.comp h2)).smul contDiff_const)).add
    ((h0.mul (Real.contDiff_cos.comp h1)).smul contDiff_const)

private lemma continuous_sphMap : Continuous sphMap := contDiff_sphMap.continuous

private lemma continuous_r_smul_sphereDir (r : ℝ) :
    Continuous (fun p : ℝ × ℝ => r • sphereDir p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => r • sphereDir p.1 p.2) = fun p => sphMap (mk3 r p.1 p.2) :=
    funext fun p => (sphMap_mk3 r p.1 p.2).symm
  rw [heq]
  exact continuous_sphMap.comp (continuous_mk3.comp (continuous_const.prodMk continuous_id))

private lemma pd_comp_sphMap_0 {f : E3 → ℂ} {q : E3} (hf : DifferentiableAt ℝ f (sphMap q)) :
    pd 0 (fun p => f (sphMap p)) q =
      ((sphereDir (q 1) (q 2) 0 : ℝ) : ℂ) * pd 0 f (sphMap q) +
      ((sphereDir (q 1) (q 2) 1 : ℝ) : ℂ) * pd 1 f (sphMap q) +
      ((sphereDir (q 1) (q 2) 2 : ℝ) : ℂ) * pd 2 f (sphMap q) := by
  have hd1 : HasDerivAt (fun t : ℝ => f (sphMap (mk3 t (q 1) (q 2))))
      (pd 0 (fun p => f (sphMap p)) q) (q 0) := by
    have hcomp : DifferentiableAt ℝ (fun p => f (sphMap p)) (mk3 (q 0) (q 1) (q 2)) := by
      rw [mk3_eta]
      exact hf.comp q (contDiff_sphMap.differentiable (by simp) q)
    simpa [mk3_eta] using hasDerivAt_comp_mk3_0 hcomp
  have hd2 : HasDerivAt (fun t : ℝ => f (sphMap (mk3 t (q 1) (q 2))))
      (fderiv ℝ f (sphMap q) (sphereDir (q 1) (q 2))) (q 0) := by
    have h1 : HasFDerivAt f (fderiv ℝ f (sphMap q)) (sphMap (mk3 (q 0) (q 1) (q 2))) := by
      simpa [mk3_eta] using hf.hasFDerivAt
    exact h1.comp_hasDerivAt (q 0) (hasDerivAt_sphMap_0 (q 0) (q 1) (q 2))
  rw [hd1.unique hd2, fderiv_apply_eq_sum_pd]

private lemma pd_comp_sphMap_1 {f : E3 → ℂ} {q : E3} (hf : DifferentiableAt ℝ f (sphMap q)) :
    pd 1 (fun p => f (sphMap p)) q =
      ((q 0 : ℝ) : ℂ) * (
        ((eTheta (q 1) (q 2) 0 : ℝ) : ℂ) * pd 0 f (sphMap q) +
        ((eTheta (q 1) (q 2) 1 : ℝ) : ℂ) * pd 1 f (sphMap q) +
        ((eTheta (q 1) (q 2) 2 : ℝ) : ℂ) * pd 2 f (sphMap q)) := by
  have hd1 : HasDerivAt (fun t : ℝ => f (sphMap (mk3 (q 0) t (q 2))))
      (pd 1 (fun p => f (sphMap p)) q) (q 1) := by
    have hcomp : DifferentiableAt ℝ (fun p => f (sphMap p)) (mk3 (q 0) (q 1) (q 2)) := by
      rw [mk3_eta]
      exact hf.comp q (contDiff_sphMap.differentiable (by simp) q)
    simpa [mk3_eta] using hasDerivAt_comp_mk3_1 hcomp
  have hd2 : HasDerivAt (fun t : ℝ => f (sphMap (mk3 (q 0) t (q 2))))
      (fderiv ℝ f (sphMap q) (q 0 • eTheta (q 1) (q 2))) (q 1) := by
    have h1 : HasFDerivAt f (fderiv ℝ f (sphMap q)) (sphMap (mk3 (q 0) (q 1) (q 2))) := by
      simpa [mk3_eta] using hf.hasFDerivAt
    exact h1.comp_hasDerivAt (q 1) (hasDerivAt_sphMap_1 (q 0) (q 1) (q 2))
  rw [hd1.unique hd2, map_smul, Complex.real_smul, fderiv_apply_eq_sum_pd]

private lemma pd_comp_sphMap_2 {f : E3 → ℂ} {q : E3} (hf : DifferentiableAt ℝ f (sphMap q)) :
    pd 2 (fun p => f (sphMap p)) q =
      ((q 0 * Real.sin (q 1) : ℝ) : ℂ) * (
        ((ePhi (q 2) 0 : ℝ) : ℂ) * pd 0 f (sphMap q) +
        ((ePhi (q 2) 1 : ℝ) : ℂ) * pd 1 f (sphMap q) +
        ((ePhi (q 2) 2 : ℝ) : ℂ) * pd 2 f (sphMap q)) := by
  have hd1 : HasDerivAt (fun t : ℝ => f (sphMap (mk3 (q 0) (q 1) t)))
      (pd 2 (fun p => f (sphMap p)) q) (q 2) := by
    have hcomp : DifferentiableAt ℝ (fun p => f (sphMap p)) (mk3 (q 0) (q 1) (q 2)) := by
      rw [mk3_eta]
      exact hf.comp q (contDiff_sphMap.differentiable (by simp) q)
    simpa [mk3_eta] using hasDerivAt_comp_mk3_2 hcomp
  have hd2 : HasDerivAt (fun t : ℝ => f (sphMap (mk3 (q 0) (q 1) t)))
      (fderiv ℝ f (sphMap q) ((q 0 * Real.sin (q 1)) • ePhi (q 2))) (q 2) := by
    have h1 : HasFDerivAt f (fderiv ℝ f (sphMap q)) (sphMap (mk3 (q 0) (q 1) (q 2))) := by
      simpa [mk3_eta] using hf.hasFDerivAt
    exact h1.comp_hasDerivAt (q 2) (hasDerivAt_sphMap_2 (q 0) (q 1) (q 2))
  rw [hd1.unique hd2, map_smul, Complex.real_smul, fderiv_apply_eq_sum_pd]

private lemma sphShell_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {F0 F1 F2 : E3 → ℂ}
    (h0 : ∀ p : E3, a ≤ ‖p‖ → ‖p‖ ≤ b → ContDiffAt ℝ 1 F0 p)
    (h1 : ∀ p : E3, a ≤ ‖p‖ → ‖p‖ ≤ b → ContDiffAt ℝ 1 F1 p)
    (h2 : ∀ p : E3, a ≤ ‖p‖ → ‖p‖ ≤ b → ContDiffAt ℝ 1 F2 p) :
    (∫ r in a..b, (r : ℂ) ^ 2 * sphInt r (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p)) =
      (b : ℂ) ^ 2 * sphInt b (fun p =>
        ((p 0 / b : ℝ) : ℂ) * F0 p + ((p 1 / b : ℝ) : ℂ) * F1 p + ((p 2 / b : ℝ) : ℂ) * F2 p) -
      (a : ℂ) ^ 2 * sphInt a (fun p =>
        ((p 0 / a : ℝ) : ℂ) * F0 p + ((p 1 / a : ℝ) : ℂ) * F1 p + ((p 2 / a : ℝ) : ℂ) * F2 p) := by
  let B := boxSet a b 0 Real.pi (-Real.pi) Real.pi
  let c0 : E3 → ℂ := fun q => ((q 0 ^ 2 * Real.sin (q 1) : ℝ) : ℂ)
  let c1 : E3 → ℂ := fun q => ((q 0 * Real.sin (q 1) : ℝ) : ℂ)
  let c2 : E3 → ℂ := fun q => ((q 0 : ℝ) : ℂ)
  let G0 : E3 → ℂ := fun q =>
    ((q 0 ^ 2 * Real.sin (q 1) * (Real.sin (q 1) * Real.cos (q 2)) : ℝ) : ℂ) * F0 (sphMap q) +
    ((q 0 ^ 2 * Real.sin (q 1) * (Real.sin (q 1) * Real.sin (q 2)) : ℝ) : ℂ) * F1 (sphMap q) +
    ((q 0 ^ 2 * Real.sin (q 1) * Real.cos (q 1) : ℝ) : ℂ) * F2 (sphMap q)
  let G1 : E3 → ℂ := fun q =>
    ((q 0 * Real.sin (q 1) * (Real.cos (q 1) * Real.cos (q 2)) : ℝ) : ℂ) * F0 (sphMap q) +
    ((q 0 * Real.sin (q 1) * (Real.cos (q 1) * Real.sin (q 2)) : ℝ) : ℂ) * F1 (sphMap q) +
    ((q 0 * Real.sin (q 1) * (-Real.sin (q 1)) : ℝ) : ℂ) * F2 (sphMap q)
  let G2 : E3 → ℂ := fun q =>
    ((q 0 * (-Real.sin (q 2)) : ℝ) : ℂ) * F0 (sphMap q) +
    ((q 0 * Real.cos (q 2) : ℝ) : ℂ) * F1 (sphMap q)
  have hmem_shell : ∀ q ∈ B, a ≤ ‖sphMap q‖ ∧ ‖sphMap q‖ ≤ b := by
    intro q hq
    have hq0 : q 0 ∈ Set.Icc a b := by simpa [B, boxSet, Set.uIcc_of_le hab] using hq.1
    rw [norm_sphMap (le_trans ha.le hq0.1)]
    exact hq0
  have hF_cd : ∀ q ∈ B,
      ContDiffAt ℝ 1 (fun p => F0 (sphMap p)) q ∧
      ContDiffAt ℝ 1 (fun p => F1 (sphMap p)) q ∧
      ContDiffAt ℝ 1 (fun p => F2 (sphMap p)) q := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := hmem_shell q hq
    have hs : ContDiffAt ℝ 1 sphMap q := contDiff_sphMap.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    exact ⟨(h0 _ hlo hhi).comp q hs, (h1 _ hlo hhi).comp q hs, (h2 _ hlo hhi).comp q hs⟩
  -- Smoothness of real scalar coefficient functions on E3
  have hcd_q0 : ContDiff ℝ 1 (fun q : E3 => (q 0 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hcd_s1 : ContDiff ℝ 1 (fun q : E3 => (Real.sin (q 1) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hcd_c1 : ContDiff ℝ 1 (fun q : E3 => (Real.cos (q 1) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hcd_s2 : ContDiff ℝ 1 (fun q : E3 => (Real.sin (q 2) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hcd_c2 : ContDiff ℝ 1 (fun q : E3 => (Real.cos (q 2) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hG0_cd : ∀ q ∈ B, ContDiffAt ℝ 1 G0 q := by
    intro q hq
    obtain ⟨hf0, hf1, hf2⟩ := hF_cd q hq
    have heq : G0 = fun q =>
        ((q 0 : ℂ) ^ 2 * (Real.sin (q 1) : ℂ) * ((Real.sin (q 1) : ℂ) * (Real.cos (q 2) : ℂ))) * F0 (sphMap q) +
        ((q 0 : ℂ) ^ 2 * (Real.sin (q 1) : ℂ) * ((Real.sin (q 1) : ℂ) * (Real.sin (q 2) : ℂ))) * F1 (sphMap q) +
        ((q 0 : ℂ) ^ 2 * (Real.sin (q 1) : ℂ) * (Real.cos (q 1) : ℂ)) * F2 (sphMap q) := by
      funext p; simp only [G0]; push_cast; rfl
    rw [heq]
    exact (((((hcd_q0.pow 2).mul hcd_s1).mul (hcd_s1.mul hcd_c2)).contDiffAt.mul hf0).add
      ((((hcd_q0.pow 2).mul hcd_s1).mul (hcd_s1.mul hcd_s2)).contDiffAt.mul hf1)).add
      ((((hcd_q0.pow 2).mul hcd_s1).mul hcd_c1).contDiffAt.mul hf2)
  have hG1_cd : ∀ q ∈ B, ContDiffAt ℝ 1 G1 q := by
    intro q hq
    obtain ⟨hf0, hf1, hf2⟩ := hF_cd q hq
    have heq : G1 = fun q =>
        ((q 0 : ℂ) * (Real.sin (q 1) : ℂ) * ((Real.cos (q 1) : ℂ) * (Real.cos (q 2) : ℂ))) * F0 (sphMap q) +
        ((q 0 : ℂ) * (Real.sin (q 1) : ℂ) * ((Real.cos (q 1) : ℂ) * (Real.sin (q 2) : ℂ))) * F1 (sphMap q) +
        ((q 0 : ℂ) * (Real.sin (q 1) : ℂ) * (-(Real.sin (q 1) : ℂ))) * F2 (sphMap q) := by
      funext p; simp only [G1]; push_cast; rfl
    rw [heq]
    exact ((((hcd_q0.mul hcd_s1).mul (hcd_c1.mul hcd_c2)).contDiffAt.mul hf0).add
      (((hcd_q0.mul hcd_s1).mul (hcd_c1.mul hcd_s2)).contDiffAt.mul hf1)).add
      (((hcd_q0.mul hcd_s1).mul hcd_s1.neg).contDiffAt.mul hf2)
  have hG2_cd : ∀ q ∈ B, ContDiffAt ℝ 1 G2 q := by
    intro q hq
    obtain ⟨hf0, hf1, _⟩ := hF_cd q hq
    have heq : G2 = fun q =>
        ((q 0 : ℂ) * (-(Real.sin (q 2) : ℂ))) * F0 (sphMap q) +
        ((q 0 : ℂ) * (Real.cos (q 2) : ℂ)) * F1 (sphMap q) := by
      funext p; simp only [G2]; push_cast; rfl
    rw [heq]
    exact ((hcd_q0.mul hcd_s2.neg).contDiffAt.mul hf0).add
      ((hcd_q0.mul hcd_c2).contDiffAt.mul hf1)
  have hpd_cont : ∀ {G : E3 → ℂ}, (∀ q ∈ B, ContDiffAt ℝ 1 G q) → ∀ i : Fin 3, ContinuousOn (pd i G) B := by
    intro G hG i q hq
    exact ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
      ((hG q hq).continuousAt_fderiv (by norm_num))).continuousWithinAt
  -- Apply 3D box divergence theorem to (G0, G1, G2) on B = [a, b] × [0, π] × [-π, π]
  have hdiv_box := boxInt_div
    (fun q hq => (hG0_cd q hq).differentiableAt (by norm_num))
    (fun q hq => (hG1_cd q hq).differentiableAt (by norm_num))
    (fun q hq => (hG2_cd q hq).differentiableAt (by norm_num))
    (hpd_cont hG0_cd 0) (hpd_cont hG1_cd 1) (hpd_cont hG2_cd 2)
  -- Boundary terms for G1 (at θ = 0, π) and G2 (at φ = -π, π) vanish identically!
  have hz1 : (∫ r in a..b, ∫ φ in (-Real.pi)..Real.pi, (G1 (mk3 r Real.pi φ) - G1 (mk3 r 0 φ))) = 0 := by
    have hpt : ∀ r φ, G1 (mk3 r Real.pi φ) - G1 (mk3 r 0 φ) = 0 := fun r φ => by
      simp [G1]
    simp [hpt]
  have hz2 : (∫ r in a..b, ∫ θ in (0 : ℝ)..Real.pi, (G2 (mk3 r θ Real.pi) - G2 (mk3 r θ (-Real.pi)))) = 0 := by
    have hpt : ∀ r θ, G2 (mk3 r θ Real.pi) - G2 (mk3 r θ (-Real.pi)) = 0 := fun r θ => by
      have hsp : sphMap (mk3 r θ Real.pi) = sphMap (mk3 r θ (-Real.pi)) := by
        simp [sphMap, sphereDir, Real.sin_pi, Real.sin_neg, Real.cos_pi, Real.cos_neg]
      simp [G2, hsp]
    simp [hpt]
  -- Compute pointwise divergence pd 0 G0 + pd 1 G1 + pd 2 G2 = r² sin θ * div F(sphMap q)
  have hdiv_pt : ∀ q ∈ B,
      pd 0 G0 q + pd 1 G1 q + pd 2 G2 q =
        ((q 0 ^ 2 * Real.sin (q 1) : ℝ) : ℂ) *
          (pd 0 F0 (sphMap q) + pd 1 F1 (sphMap q) + pd 2 F2 (sphMap q)) := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := hmem_shell q hq
    have hdF0 : DifferentiableAt ℝ F0 (sphMap q) := (h0 _ hlo hhi).differentiableAt (by norm_num)
    have hdF1 : DifferentiableAt ℝ F1 (sphMap q) := (h1 _ hlo hhi).differentiableAt (by norm_num)
    have hdF2 : DifferentiableAt ℝ F2 (sphMap q) := (h2 _ hlo hhi).differentiableAt (by norm_num)
    -- Compute pd 0 G0 q, pd 1 G1 q, pd 2 G2 q via 1D HasDerivAt along each coordinate!
    have hpd_of_deriv : ∀ {G : E3 → ℂ} {d : ℂ} (i : Fin 3),
        DifferentiableAt ℝ G q →
        (i = 0 → HasDerivAt (fun t => G (mk3 t (q 1) (q 2))) d (q 0)) →
        (i = 1 → HasDerivAt (fun t => G (mk3 (q 0) t (q 2))) d (q 1)) →
        (i = 2 → HasDerivAt (fun t => G (mk3 (q 0) (q 1) t)) d (q 2)) →
        pd i G q = d := by
      intro G d i hGd h0d h1d h2d
      fin_cases i
      · have hGd' : DifferentiableAt ℝ G (mk3 (q 0) (q 1) (q 2)) := by rwa [mk3_eta]
        have hL : HasDerivAt (fun t => G (mk3 t (q 1) (q 2))) (pd 0 G q) (q 0) := by
          simpa [mk3_eta] using hasDerivAt_comp_mk3_0 hGd'
        exact hL.unique (h0d rfl)
      · have hGd' : DifferentiableAt ℝ G (mk3 (q 0) (q 1) (q 2)) := by rwa [mk3_eta]
        have hL : HasDerivAt (fun t => G (mk3 (q 0) t (q 2))) (pd 1 G q) (q 1) := by
          simpa [mk3_eta] using hasDerivAt_comp_mk3_1 hGd'
        exact hL.unique (h1d rfl)
      · have hGd' : DifferentiableAt ℝ G (mk3 (q 0) (q 1) (q 2)) := by rwa [mk3_eta]
        have hL : HasDerivAt (fun t => G (mk3 (q 0) (q 1) t)) (pd 2 G q) (q 2) := by
          simpa [mk3_eta] using hasDerivAt_comp_mk3_2 hGd'
        exact hL.unique (h2d rfl)
    have hFs_0 : ∀ {F : E3 → ℂ}, DifferentiableAt ℝ F (sphMap q) →
        HasDerivAt (fun t => F (sphMap (mk3 t (q 1) (q 2))))
          (pd 0 (fun p => F (sphMap p)) q) (q 0) := fun {F} hFd => by
      have h1 : DifferentiableAt ℝ (fun p => F (sphMap p)) (mk3 (q 0) (q 1) (q 2)) := by
        rw [mk3_eta]; exact hFd.comp q (contDiff_sphMap.differentiable (by simp) q)
      simpa [mk3_eta] using hasDerivAt_comp_mk3_0 h1
    have hFs_1 : ∀ {F : E3 → ℂ}, DifferentiableAt ℝ F (sphMap q) →
        HasDerivAt (fun t => F (sphMap (mk3 (q 0) t (q 2))))
          (pd 1 (fun p => F (sphMap p)) q) (q 1) := fun {F} hFd => by
      have h1 : DifferentiableAt ℝ (fun p => F (sphMap p)) (mk3 (q 0) (q 1) (q 2)) := by
        rw [mk3_eta]; exact hFd.comp q (contDiff_sphMap.differentiable (by simp) q)
      simpa [mk3_eta] using hasDerivAt_comp_mk3_1 h1
    have hFs_2 : ∀ {F : E3 → ℂ}, DifferentiableAt ℝ F (sphMap q) →
        HasDerivAt (fun t => F (sphMap (mk3 (q 0) (q 1) t)))
          (pd 2 (fun p => F (sphMap p)) q) (q 2) := fun {F} hFd => by
      have h1 : DifferentiableAt ℝ (fun p => F (sphMap p)) (mk3 (q 0) (q 1) (q 2)) := by
        rw [mk3_eta]; exact hFd.comp q (contDiff_sphMap.differentiable (by simp) q)
      simpa [mk3_eta] using hasDerivAt_comp_mk3_2 h1
    let r := q 0; let θ := q 1; let φ := q 2
    let s1 := Real.sin θ; let c1 := Real.cos θ; let s2 := Real.sin φ; let c2 := Real.cos φ
    have hpdG0 : pd 0 G0 q =
        ((2 * r * s1 * (s1 * c2) : ℝ) : ℂ) * F0 (sphMap q) +
        ((r ^ 2 * s1 * (s1 * c2) : ℝ) : ℂ) * pd 0 (fun p => F0 (sphMap p)) q +
        (((2 * r * s1 * (s1 * s2) : ℝ) : ℂ) * F1 (sphMap q) +
        ((r ^ 2 * s1 * (s1 * s2) : ℝ) : ℂ) * pd 0 (fun p => F1 (sphMap p)) q) +
        (((2 * r * s1 * c1 : ℝ) : ℂ) * F2 (sphMap q) +
        ((r ^ 2 * s1 * c1 : ℝ) : ℂ) * pd 0 (fun p => F2 (sphMap p)) q) := by
      refine hpd_of_deriv 0 ((hG0_cd q hq).differentiableAt (by norm_num)) (fun _ => ?_) (by simp) (by simp)
      have ha : ∀ A : ℝ, HasDerivAt (fun t : ℝ => ((t ^ 2 * A : ℝ) : ℂ)) (((2 * r * A : ℝ) : ℂ)) r := by
        intro A
        have hR : HasDerivAt (fun t : ℝ => t ^ 2 * A) (2 * r * A) r :=
          ((hasDerivAt_pow 2 r).mul_const A).congr_deriv (by ring)
        exact hR.ofReal_comp
      have hterm0 := (ha (s1 * (s1 * c2))).mul (hFs_0 hdF0)
      have hterm1 := (ha (s1 * (s1 * s2))).mul (hFs_0 hdF1)
      have hterm2 := (ha (s1 * c1)).mul (hFs_0 hdF2)
      have hsum := (hterm0.add hterm1).add hterm2
      have hfun : (fun t : ℝ => G0 (mk3 t θ φ)) =
          fun t => ((t ^ 2 * (s1 * (s1 * c2)) : ℝ) : ℂ) * F0 (sphMap (mk3 t θ φ)) +
            ((t ^ 2 * (s1 * (s1 * s2)) : ℝ) : ℂ) * F1 (sphMap (mk3 t θ φ)) +
            ((t ^ 2 * (s1 * c1) : ℝ) : ℂ) * F2 (sphMap (mk3 t θ φ)) := by
        funext t; simp only [G0, mk3_apply_zero, mk3_apply_one, mk3_apply_two, s1, c1, s2, c2, mul_assoc]
      rw [hfun]
      exact hsum.congr_deriv (by simp only [r, mk3_eta]; push_cast; ring)
    have hpdG1 : pd 1 G1 q =
        ((r * (c1 ^ 2 - s1 ^ 2) * c2 : ℝ) : ℂ) * F0 (sphMap q) +
        ((r * s1 * (c1 * c2) : ℝ) : ℂ) * pd 1 (fun p => F0 (sphMap p)) q +
        (((r * (c1 ^ 2 - s1 ^ 2) * s2 : ℝ) : ℂ) * F1 (sphMap q) +
        ((r * s1 * (c1 * s2) : ℝ) : ℂ) * pd 1 (fun p => F1 (sphMap p)) q) +
        (((-2 * r * s1 * c1 : ℝ) : ℂ) * F2 (sphMap q) +
        ((r * s1 * (-s1) : ℝ) : ℂ) * pd 1 (fun p => F2 (sphMap p)) q) := by
      refine hpd_of_deriv 1 ((hG1_cd q hq).differentiableAt (by norm_num)) (by simp) (fun _ => ?_) (by simp)
      have ha0 : HasDerivAt (fun t : ℝ => ((r * Real.sin t * (Real.cos t * c2) : ℝ) : ℂ))
          (((r * (c1 ^ 2 - s1 ^ 2) * c2 : ℝ) : ℂ)) θ := by
        have hR : HasDerivAt (fun t : ℝ => r * Real.sin t * (Real.cos t * c2)) (r * (c1 ^ 2 - s1 ^ 2) * c2) θ :=
          (((Real.hasDerivAt_sin θ).const_mul r).mul ((Real.hasDerivAt_cos θ).mul_const c2)).congr_deriv (by
            simp only [s1, c1]; ring)
        exact hR.ofReal_comp
      have ha1 : HasDerivAt (fun t : ℝ => ((r * Real.sin t * (Real.cos t * s2) : ℝ) : ℂ))
          (((r * (c1 ^ 2 - s1 ^ 2) * s2 : ℝ) : ℂ)) θ := by
        have hR : HasDerivAt (fun t : ℝ => r * Real.sin t * (Real.cos t * s2)) (r * (c1 ^ 2 - s1 ^ 2) * s2) θ :=
          (((Real.hasDerivAt_sin θ).const_mul r).mul ((Real.hasDerivAt_cos θ).mul_const s2)).congr_deriv (by
            simp only [s1, c1]; ring)
        exact hR.ofReal_comp
      have ha2 : HasDerivAt (fun t : ℝ => ((r * Real.sin t * (-Real.sin t) : ℝ) : ℂ))
          (((-2 * r * s1 * c1 : ℝ) : ℂ)) θ := by
        have hR : HasDerivAt (fun t : ℝ => r * Real.sin t * (-Real.sin t)) (-2 * r * s1 * c1) θ :=
          (((Real.hasDerivAt_sin θ).const_mul r).mul (Real.hasDerivAt_sin θ).neg).congr_deriv (by
            simp only [Pi.neg_apply, s1, c1]; ring)
        exact hR.ofReal_comp
      have hsum := ((ha0.mul (hFs_1 hdF0)).add (ha1.mul (hFs_1 hdF1))).add (ha2.mul (hFs_1 hdF2))
      have hfun : (fun t : ℝ => G1 (mk3 r t φ)) =
          fun t => ((r * Real.sin t * (Real.cos t * c2) : ℝ) : ℂ) * F0 (sphMap (mk3 r t φ)) +
            ((r * Real.sin t * (Real.cos t * s2) : ℝ) : ℂ) * F1 (sphMap (mk3 r t φ)) +
            ((r * Real.sin t * (-Real.sin t) : ℝ) : ℂ) * F2 (sphMap (mk3 r t φ)) := by
        funext t; simp only [G1, mk3_apply_zero, mk3_apply_one, mk3_apply_two, s2, c2]
      rw [hfun]
      exact hsum.congr_deriv (by simp only [r, θ, φ, s1, c1, s2, c2, mk3_eta])
    have hpdG2 : pd 2 G2 q =
        ((-(r * c2) : ℝ) : ℂ) * F0 (sphMap q) +
        ((r * (-s2) : ℝ) : ℂ) * pd 2 (fun p => F0 (sphMap p)) q +
        ((-(r * s2) : ℝ) : ℂ) * F1 (sphMap q) +
        ((r * c2 : ℝ) : ℂ) * pd 2 (fun p => F1 (sphMap p)) q := by
      refine hpd_of_deriv 2 ((hG2_cd q hq).differentiableAt (by norm_num)) (by simp) (by simp) (fun _ => ?_)
      have ha0 : HasDerivAt (fun t : ℝ => ((r * (-Real.sin t) : ℝ) : ℂ)) (((-(r * c2) : ℝ) : ℂ)) φ := by
        have hR : HasDerivAt (fun t : ℝ => r * (-Real.sin t)) (-(r * c2)) φ :=
          ((Real.hasDerivAt_sin φ).neg.const_mul r).congr_deriv (by simp only [c2]; ring)
        exact hR.ofReal_comp
      have ha1 : HasDerivAt (fun t : ℝ => ((r * Real.cos t : ℝ) : ℂ)) (((-(r * s2) : ℝ) : ℂ)) φ := by
        have hR : HasDerivAt (fun t : ℝ => r * Real.cos t) (-(r * s2)) φ :=
          ((Real.hasDerivAt_cos φ).const_mul r).congr_deriv (by simp only [s2]; ring)
        exact hR.ofReal_comp
      have hsum := (ha0.mul (hFs_2 hdF0)).add (ha1.mul (hFs_2 hdF1))
      have hfun : (fun t : ℝ => G2 (mk3 r θ t)) =
          fun t => ((r * (-Real.sin t) : ℝ) : ℂ) * F0 (sphMap (mk3 r θ t)) +
            ((r * Real.cos t : ℝ) : ℂ) * F1 (sphMap (mk3 r θ t)) := by
        funext t; simp only [G2, mk3_apply_zero, mk3_apply_two]
      rw [hfun]
      exact hsum.congr_deriv (by simp only [r, φ, s2, c2, mk3_eta]; push_cast; ring)
    rw [hpdG0, hpdG1, hpdG2,
        pd_comp_sphMap_0 hdF0, pd_comp_sphMap_0 hdF1, pd_comp_sphMap_0 hdF2,
        pd_comp_sphMap_1 hdF0, pd_comp_sphMap_1 hdF1, pd_comp_sphMap_1 hdF2,
        pd_comp_sphMap_2 hdF0, pd_comp_sphMap_2 hdF1]
    simp only [sphereDir, eTheta, ePhi, mk3_apply_zero, mk3_apply_one, mk3_apply_two]
    change _ = ((r ^ 2 * s1 : ℝ) : ℂ) * (pd 0 F0 (sphMap q) + pd 1 F1 (sphMap q) + pd 2 F2 (sphMap q))
    dsimp only [s1, c1, s2, c2, r, θ, φ]
    push_cast
    have htrig1 : Complex.sin (q 1 : ℂ) ^ 2 + Complex.cos (q 1 : ℂ) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
    have htrig2 : Complex.sin (q 2 : ℂ) ^ 2 + Complex.cos (q 2 : ℂ) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
    linear_combination
      ((q 0 : ℂ) * Complex.cos (q 2 : ℂ) * F0 (sphMap q) + (q 0 : ℂ) * Complex.sin (q 2 : ℂ) * F1 (sphMap q)) * htrig1 +
      ((q 0 : ℂ) ^ 2 * Complex.sin (q 1 : ℂ) * Complex.cos (q 2 : ℂ) ^ 2 * pd 0 F0 (sphMap q) +
       (q 0 : ℂ) ^ 2 * Complex.sin (q 1 : ℂ) * Complex.sin (q 2 : ℂ) ^ 2 * pd 1 F1 (sphMap q) +
       (q 0 : ℂ) ^ 2 * Complex.sin (q 1 : ℂ) * pd 2 F2 (sphMap q) +
       (q 0 : ℂ) ^ 2 * Complex.sin (q 1 : ℂ) * Complex.sin (q 2 : ℂ) * Complex.cos (q 2 : ℂ) *
         (pd 1 F0 (sphMap q) + pd 0 F1 (sphMap q))) * htrig1 +
      ((q 0 : ℂ) ^ 2 * Complex.sin (q 1 : ℂ) * (pd 0 F0 (sphMap q) + pd 1 F1 (sphMap q))) * htrig2
  -- Rewrite boxInt LHS and boundary RHS!
  have hLHS : boxInt a b 0 Real.pi (-Real.pi) Real.pi (fun q => pd 0 G0 q + pd 1 G1 q + pd 2 G2 q) =
      ∫ r in a..b, (r : ℂ) ^ 2 * sphInt r (fun p => pd 0 F0 p + pd 1 F1 p + pd 2 F2 p) := by
    unfold boxInt sphInt
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    dsimp only
    rw [hdiv_pt (mk3 r θ φ) ⟨hr, hθ, hφ⟩, sphMap_mk3]
    simp only [mk3_apply_zero, mk3_apply_one]
    push_cast; ring
  have hRHS_face : ∀ c : ℝ, 0 < c → a ≤ c → c ≤ b →
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, G0 (mk3 c θ φ)) =
      (c : ℂ) ^ 2 * sphInt c (fun p =>
        ((p 0 / c : ℝ) : ℂ) * F0 p + ((p 1 / c : ℝ) : ℂ) * F1 p + ((p 2 / c : ℝ) : ℂ) * F2 p) := by
    intro c hc _ _
    unfold sphInt
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [G0, sphMap_mk3, mk3_apply_zero, mk3_apply_one, mk3_apply_two, PiLp.smul_apply, smul_eq_mul,
      sphereDir, mul_div_cancel_left₀ _ hc.ne']
    push_cast; ring
  have hsub_G0 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, (G0 (mk3 b θ φ) - G0 (mk3 a θ φ))) =
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, G0 (mk3 b θ φ)) -
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, G0 (mk3 a θ φ)) := by
    have hGb : ContinuousOn (fun p : ℝ × ℝ => G0 (mk3 b p.1 p.2))
        (Set.uIcc 0 Real.pi ×ˢ Set.uIcc (-Real.pi) Real.pi) := by
      intro p hp
      have hmem : mk3 b p.1 p.2 ∈ B := ⟨Set.right_mem_uIcc, hp.1, hp.2⟩
      exact (ContinuousAt.comp (g := G0) (f := fun q : ℝ × ℝ => mk3 b q.1 q.2)
        (hG0_cd _ hmem).continuousAt
        (continuous_mk3.comp (continuous_const.prodMk continuous_id)).continuousAt).continuousWithinAt
    have hGa : ContinuousOn (fun p : ℝ × ℝ => G0 (mk3 a p.1 p.2))
        (Set.uIcc 0 Real.pi ×ˢ Set.uIcc (-Real.pi) Real.pi) := by
      intro p hp
      have hmem : mk3 a p.1 p.2 ∈ B := ⟨Set.left_mem_uIcc, hp.1, hp.2⟩
      exact (ContinuousAt.comp (g := G0) (f := fun q : ℝ × ℝ => mk3 a q.1 q.2)
        (hG0_cd _ hmem).continuousAt
        (continuous_mk3.comp (continuous_const.prodMk continuous_id)).continuousAt).continuousWithinAt
    have hi : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        (∫ φ in (-Real.pi)..Real.pi, (G0 (mk3 b θ φ) - G0 (mk3 a θ φ))) =
        (∫ φ in (-Real.pi)..Real.pi, G0 (mk3 b θ φ)) - (∫ φ in (-Real.pi)..Real.pi, G0 (mk3 a θ φ)) := by
      intro θ hθ
      have hb1 : IntervalIntegrable (fun φ => G0 (mk3 b θ φ)) volume (-Real.pi) Real.pi :=
        (hGb.comp (continuous_const.prodMk continuous_id).continuousOn (fun φ hφ => ⟨hθ, hφ⟩)).intervalIntegrable
      have ha1 : IntervalIntegrable (fun φ => G0 (mk3 a θ φ)) volume (-Real.pi) Real.pi :=
        (hGa.comp (continuous_const.prodMk continuous_id).continuousOn (fun φ hφ => ⟨hθ, hφ⟩)).intervalIntegrable
      exact intervalIntegral.integral_sub hb1 ha1
    rw [intervalIntegral.integral_congr hi]
    have hob : IntervalIntegrable (fun θ => ∫ φ in (-Real.pi)..Real.pi, G0 (mk3 b θ φ)) volume 0 Real.pi :=
      intervalIntegrable_inner1 (F := G0) (fun q hq => (hG0_cd q hq).continuousAt.continuousWithinAt) Set.right_mem_uIcc
    have hoa : IntervalIntegrable (fun θ => ∫ φ in (-Real.pi)..Real.pi, G0 (mk3 a θ φ)) volume 0 Real.pi :=
      intervalIntegrable_inner1 (F := G0) (fun q hq => (hG0_cd q hq).continuousAt.continuousWithinAt) Set.left_mem_uIcc
    exact intervalIntegral.integral_sub hob hoa
  rw [← hLHS, hdiv_box, hz1, hz2, add_zero, add_zero, hsub_G0,
      hRHS_face b (lt_of_lt_of_le ha hab) hab le_rfl,
      hRHS_face a ha le_rfl hab]

private lemma pd_conj {f : E3 → ℂ} {p : E3} (hf : DifferentiableAt ℝ f p) (i : Fin 3) :
    pd i (fun q => starRingEnd ℂ (f q)) p = starRingEnd ℂ (pd i f p) := by
  unfold pd
  have hc : HasFDerivAt (fun q => Complex.conjCLE (f q)) (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f p)) p :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p hf.hasFDerivAt
  change (fderiv ℝ (fun q => Complex.conjCLE (f q)) p) (EuclideanSpace.single i 1) = _
  rw [hc.fderiv]
  rfl

private lemma contDiffAt_conj {f : E3 → ℂ} {p : E3} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f p) :
    ContDiffAt ℝ n (fun q => starRingEnd ℂ (f q)) p :=
  (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hf)

private lemma laplacian_conj {f : E3 → ℂ} {p : E3} (hf : ContDiffAt ℝ 2 f p) :
    Δ (fun q => starRingEnd ℂ (f q)) p = starRingEnd ℂ (Δ f p) := by
  have hfc : ContDiffAt ℝ 2 (fun q => starRingEnd ℂ (f q)) p := contDiffAt_conj hf
  rw [laplacian_eq_sum_pd hfc, laplacian_eq_sum_pd hf, map_add, map_add]
  have h2 : ∀ i : Fin 3, pd i (pd i (fun q => starRingEnd ℂ (f q))) p =
      starRingEnd ℂ (pd i (pd i f) p) := by
    intro i
    have hev : pd i (fun q => starRingEnd ℂ (f q)) =ᶠ[𝓝 p] fun q => starRingEnd ℂ (pd i f q) := by
      filter_upwards [hf.eventually (by norm_num)] with q hq
      exact pd_conj (hq.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) i
    change (fderiv ℝ (pd i (fun q => starRingEnd ℂ (f q))) p) (EuclideanSpace.single i 1) = _
    rw [hev.fderiv_eq]
    exact pd_conj ((contDiffAt_pd hf i).differentiableAt (by norm_num)) i
  rw [h2 0, h2 1, h2 2]

private lemma sphIntR_lincomb_le {c1 c2 : ℝ} {A B : ℝ × ℝ → ℝ}
    (hcA : Continuous A) (hcB : Continuous B)
    (hpt : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      c1 * A (θ, φ) - c2 * B (θ, φ) ≤ Real.sin θ) :
    c1 * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, A (θ, φ)) -
      c2 * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, B (θ, φ)) ≤ 4 * Real.pi := by
  have hcAB : Continuous (fun p : ℝ × ℝ => c1 * A p - c2 * B p) :=
    (hcA.const_mul c1).sub (hcB.const_mul c2)
  have hsplit : ∀ θ, (∫ φ in (-Real.pi)..Real.pi, (c1 * A (θ, φ) - c2 * B (θ, φ))) =
      c1 * (∫ φ in (-Real.pi)..Real.pi, A (θ, φ)) -
      c2 * (∫ φ in (-Real.pi)..Real.pi, B (θ, φ)) := by
    intro θ
    have hiA : IntervalIntegrable (fun φ => c1 * A (θ, φ)) volume (-Real.pi) Real.pi :=
      ((hcA.const_mul c1).comp (f := fun φ : ℝ => (θ, φ))
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hiB : IntervalIntegrable (fun φ => c2 * B (θ, φ)) volume (-Real.pi) Real.pi :=
      ((hcB.const_mul c2).comp (f := fun φ : ℝ => (θ, φ))
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hiA hiB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h1 : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      (∫ φ in (-Real.pi)..Real.pi, (c1 * A (θ, φ) - c2 * B (θ, φ))) ≤
      ∫ _φ in (-Real.pi)..Real.pi, (1 : ℝ) * Real.sin θ := by
    intro θ hθ
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((hcAB.comp (f := fun φ : ℝ => (θ, φ)) (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      intervalIntegrable_const (fun φ hφ => by simpa [one_mul] using hpt θ hθ φ hφ)
  have hoA : IntervalIntegrable (fun θ => c1 * ∫ φ in (-Real.pi)..Real.pi, A (θ, φ)) volume 0 Real.pi :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun θ φ => A (θ, φ)) hcA (-Real.pi) Real.pi).const_mul c1).intervalIntegrable _ _
  have hoB : IntervalIntegrable (fun θ => c2 * ∫ φ in (-Real.pi)..Real.pi, B (θ, φ)) volume 0 Real.pi :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun θ φ => B (θ, φ)) hcB (-Real.pi) Real.pi).const_mul c2).intervalIntegrable _ _
  have h2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, (c1 * A (θ, φ) - c2 * B (θ, φ))) ≤
      ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (-Real.pi)..Real.pi, (1 : ℝ) * Real.sin θ := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le ?_ ?_ h1
    · have heq : (fun θ => ∫ φ in (-Real.pi)..Real.pi, (c1 * A (θ, φ) - c2 * B (θ, φ))) =
          fun θ => c1 * (∫ φ in (-Real.pi)..Real.pi, A (θ, φ)) - c2 * (∫ φ in (-Real.pi)..Real.pi, B (θ, φ)) :=
        funext hsplit
      rw [heq]; exact hoA.sub hoB
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun θ _φ => (1 : ℝ) * Real.sin θ)
        (continuous_const.mul (Real.continuous_sin.comp continuous_fst)) (-Real.pi) Real.pi).intervalIntegrable _ _
  have hLHS : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, (c1 * A (θ, φ) - c2 * B (θ, φ))) =
      c1 * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, A (θ, φ)) -
      c2 * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, B (θ, φ)) := by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub hoA hoB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hRHS : (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (-Real.pi)..Real.pi, (1 : ℝ) * Real.sin θ) = 4 * Real.pi := by
    simpa [sphIntR] using sphIntR_const 1 1
  linarith

private lemma radiating_l2_sphere_bound {k R : ℝ} (hk : 0 < k)
    {v : E3 → ℂ}
    (hv_cd : ∀ x : E3, R < ‖x‖ → ContDiffAt ℝ 2 v x)
    (hv_helm : ∀ x : E3, R < ‖x‖ → Δ v x + (k : ℂ) ^ 2 * v x = 0)
    (hv_rad : IsRadiating k v) :
    ∃ R₀ C : ℝ, max R 1 < R₀ ∧ 0 ≤ C ∧
      ∀ r : ℝ, R₀ ≤ r → r ^ 2 * sphIntR r (fun p => ‖v p‖ ^ 2) ≤ C := by
  obtain ⟨R_rad, hR_rad⟩ := hv_rad 1 one_pos
  let R₀ : ℝ := max (max R 1) R_rad + 1
  have hR₀_gt : max R 1 < R₀ := by dsimp only [R₀]; linarith [le_max_left (max R 1) R_rad]
  have hR₀_R : R < R₀ := lt_of_le_of_lt (le_max_left R 1) hR₀_gt
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hR₀_gt.le)
  have hR₀_rad : R_rad < R₀ := by dsimp only [R₀]; linarith [le_max_right (max R 1) R_rad]
  -- Define flux(r) := r² * ∫_{S²} Im(conj(v) * ∂_r v) dS, constant for r ≥ R₀!
  let flux : ℝ → ℝ := fun r => r ^ 2 * sphIntR r (fun p => (starRingEnd ℂ (v p) * radDeriv v p).im)
  have hflux_const : ∀ r : ℝ, R₀ ≤ r → flux r = flux R₀ := by
    intro r hr
    let F : Fin 3 → E3 → ℂ := fun i p =>
      starRingEnd ℂ (v p) * pd i v p - v p * pd i (fun q => starRingEnd ℂ (v q)) p
    have hF_cd : ∀ i : Fin 3, ∀ p : E3, R₀ ≤ ‖p‖ → ‖p‖ ≤ r → ContDiffAt ℝ 1 (F i) p := by
      intro i p hlo _
      have hv2 := hv_cd p (lt_of_lt_of_le hR₀_R hlo)
      have hvc2 := contDiffAt_conj hv2
      exact ((hvc2.of_le (by norm_num)).mul (contDiffAt_pd hv2 i)).sub
        ((hv2.of_le (by norm_num)).mul (contDiffAt_pd hvc2 i))
    have hdiv_zero : ∀ p : E3, R₀ ≤ ‖p‖ → pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p = 0 := by
      intro p hlo
      have hv2 := hv_cd p (lt_of_lt_of_le hR₀_R hlo)
      have hvc2 := contDiffAt_conj hv2
      have hterm : ∀ i : Fin 3, pd i (F i) p =
          starRingEnd ℂ (v p) * pd i (pd i v) p - v p * pd i (pd i (fun q => starRingEnd ℂ (v q))) p := by
        intro i
        have h1 := pd_sub (f := fun q => starRingEnd ℂ (v q) * pd i v q)
          (g := fun q => v q * pd i (fun q' => starRingEnd ℂ (v q')) q)
          ((hvc2.differentiableAt (by norm_num)).mul ((contDiffAt_pd hv2 i).differentiableAt (by norm_num)))
          ((hv2.differentiableAt (by norm_num)).mul ((contDiffAt_pd hvc2 i).differentiableAt (by norm_num))) i
        have h2 := pd_mul (hvc2.differentiableAt (by norm_num))
          ((contDiffAt_pd hv2 i).differentiableAt (by norm_num)) i
        have h3 := pd_mul (hv2.differentiableAt (by norm_num))
          ((contDiffAt_pd hvc2 i).differentiableAt (by norm_num)) i
        change pd i (fun q => starRingEnd ℂ (v q) * pd i v q -
          v q * pd i (fun q' => starRingEnd ℂ (v q')) q) p = _
        rw [h1, h2, h3]; ring
      rw [hterm 0, hterm 1, hterm 2]
      have hlv := laplacian_eq_sum_pd hv2
      have hlvc := laplacian_eq_sum_pd hvc2
      have hhelm := hv_helm p (lt_of_lt_of_le hR₀_R hlo)
      have hhelmc : Δ (fun q => starRingEnd ℂ (v q)) p + (k : ℂ) ^ 2 * starRingEnd ℂ (v p) = 0 := by
        rw [laplacian_conj hv2]
        have := congrArg (starRingEnd ℂ) hhelm
        simpa using this
      linear_combination starRingEnd ℂ (v p) * hhelm - starRingEnd ℂ (v p) * hlv -
        v p * hhelmc + v p * hlvc
    have hsh := sphShell_div hR₀_pos hr (hF_cd 0) (hF_cd 1) (hF_cd 2)
    have hLHS0 : (∫ s in R₀..r, (s : ℂ) ^ 2 * sphInt s (fun p => pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p)) = 0 := by
      have h0 : ∀ s ∈ Set.uIcc R₀ r,
          (s : ℂ) ^ 2 * sphInt s (fun p => pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p) = 0 := by
        intro s hs
        rw [Set.uIcc_of_le hr] at hs
        have hsp : ∀ θ φ, pd 0 (F 0) (s • sphereDir θ φ) + pd 1 (F 1) (s • sphereDir θ φ) +
            pd 2 (F 2) (s • sphereDir θ φ) = 0 := fun θ φ =>
          hdiv_zero _ (by rw [norm_smul_sphereDir (le_trans hR₀_pos.le hs.1)]; exact hs.1)
        simp [sphInt, hsp]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    rw [hLHS0] at hsh
    have hbdry : ∀ c : ℝ, R₀ ≤ c →
        (c : ℂ) ^ 2 * sphInt c (fun p =>
          ((p 0 / c : ℝ) : ℂ) * F 0 p + ((p 1 / c : ℝ) : ℂ) * F 1 p + ((p 2 / c : ℝ) : ℂ) * F 2 p) =
        2 * Complex.I * (flux c : ℂ) := by
      intro c hc
      have hc_pos : 0 < c := lt_of_lt_of_le hR₀_pos hc
      have hpt : ∀ θ φ,
          (((c • sphereDir θ φ) 0 / c : ℝ) : ℂ) * F 0 (c • sphereDir θ φ) +
          (((c • sphereDir θ φ) 1 / c : ℝ) : ℂ) * F 1 (c • sphereDir θ φ) +
          (((c • sphereDir θ φ) 2 / c : ℝ) : ℂ) * F 2 (c • sphereDir θ φ) =
          2 * Complex.I * ((starRingEnd ℂ (v (c • sphereDir θ φ)) * radDeriv v (c • sphereDir θ φ)).im : ℂ) := by
        intro θ φ
        have hne : c • sphereDir θ φ ≠ 0 := by
          intro h0; have := norm_smul_sphereDir hc_pos.le θ φ; rw [h0, norm_zero] at this; linarith
        have hvd : DifferentiableAt ℝ v (c • sphereDir θ φ) :=
          (hv_cd _ (by rw [norm_smul_sphereDir hc_pos.le]; exact lt_of_lt_of_le hR₀_R hc)).differentiableAt (by norm_num)
        have hrad := radDeriv_smul_sphereDir (v := v) hc_pos θ φ
        have h0c : (c • sphereDir θ φ) 0 / c = sphereDir θ φ 0 := by simp [mul_div_cancel_left₀ _ hc_pos.ne']
        have h1c : (c • sphereDir θ φ) 1 / c = sphereDir θ φ 1 := by simp [mul_div_cancel_left₀ _ hc_pos.ne']
        have h2c : (c • sphereDir θ φ) 2 / c = sphereDir θ φ 2 := by simp [mul_div_cancel_left₀ _ hc_pos.ne']
        simp only [F, h0c, h1c, h2c, pd_conj hvd]
        have hcomb :
            ((sphereDir θ φ 0 : ℝ) : ℂ) * (starRingEnd ℂ (v (c • sphereDir θ φ)) * pd 0 v (c • sphereDir θ φ) -
              v (c • sphereDir θ φ) * starRingEnd ℂ (pd 0 v (c • sphereDir θ φ))) +
            ((sphereDir θ φ 1 : ℝ) : ℂ) * (starRingEnd ℂ (v (c • sphereDir θ φ)) * pd 1 v (c • sphereDir θ φ) -
              v (c • sphereDir θ φ) * starRingEnd ℂ (pd 1 v (c • sphereDir θ φ))) +
            ((sphereDir θ φ 2 : ℝ) : ℂ) * (starRingEnd ℂ (v (c • sphereDir θ φ)) * pd 2 v (c • sphereDir θ φ) -
              v (c • sphereDir θ φ) * starRingEnd ℂ (pd 2 v (c • sphereDir θ φ))) =
            starRingEnd ℂ (v (c • sphereDir θ φ)) * radDeriv v (c • sphereDir θ φ) -
            starRingEnd ℂ (starRingEnd ℂ (v (c • sphereDir θ φ)) * radDeriv v (c • sphereDir θ φ)) := by
          rw [hrad, map_mul, starRingEnd_self_apply]
          simp only [map_add, map_mul, Complex.conj_ofReal]
          ring
        rw [hcomb, Complex.sub_conj]
        push_cast; ring
      unfold sphInt flux
      have hcongr : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
          ((((c • sphereDir θ φ) 0 / c : ℝ) : ℂ) * F 0 (c • sphereDir θ φ) +
           (((c • sphereDir θ φ) 1 / c : ℝ) : ℂ) * F 1 (c • sphereDir θ φ) +
           (((c • sphereDir θ φ) 2 / c : ℝ) : ℂ) * F 2 (c • sphereDir θ φ)) * (Real.sin θ : ℂ)) =
          2 * Complex.I * ((sphIntR c (fun p => (starRingEnd ℂ (v p) * radDeriv v p).im) : ℝ) : ℂ) := by
        simp_rw [hpt, mul_assoc, intervalIntegral.integral_const_mul]
        rw [← sphInt_ofReal]
        rfl
      rw [hcongr]
      push_cast; ring
    rw [hbdry r hr, hbdry R₀ le_rfl] at hsh
    have hdiff : (2 * Complex.I : ℂ) * ((flux r - flux R₀ : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination -hsh
    have hzero : ((flux r - flux R₀ : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hzero)
  -- Now relate r² ∫ |∂_r v - i k v|² to flux and deduce r² ∫ |v|² ≤ (4π + 2k flux(R₀)) / k²!
  let C : ℝ := max 0 ((4 * Real.pi + 2 * k * flux R₀) / k ^ 2)
  refine ⟨R₀, C, hR₀_gt, le_max_left _ _, fun r hr => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
  have hr_rad : R_rad < r := lt_of_lt_of_le hR₀_rad hr
  have hcont_v : Continuous (fun p : ℝ × ℝ => v (r • sphereDir p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      ContinuousAt.comp (g := v) (f := fun q : ℝ × ℝ => r • sphereDir q.1 q.2)
        ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; exact lt_of_lt_of_le hR₀_R hr)).continuousAt)
        (continuous_r_smul_sphereDir r).continuousAt
  have hcont_rad : Continuous (fun p : ℝ × ℝ => radDeriv v (r • sphereDir p.1 p.2)) := by
    have hpd_c : ∀ i : Fin 3, Continuous (fun p : ℝ × ℝ => pd i v (r • sphereDir p.1 p.2)) := fun i =>
      continuous_iff_continuousAt.mpr fun p =>
        ContinuousAt.comp (g := pd i v) (f := fun q : ℝ × ℝ => r • sphereDir q.1 q.2)
          ((contDiffAt_pd (hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; exact lt_of_lt_of_le hR₀_R hr)) i).continuousAt)
          (continuous_r_smul_sphereDir r).continuousAt
    have heq : (fun p : ℝ × ℝ => radDeriv v (r • sphereDir p.1 p.2)) = fun p =>
        ((sphereDir p.1 p.2 0 : ℝ) : ℂ) * pd 0 v (r • sphereDir p.1 p.2) +
        ((sphereDir p.1 p.2 1 : ℝ) : ℂ) * pd 1 v (r • sphereDir p.1 p.2) +
        ((sphereDir p.1 p.2 2 : ℝ) : ℂ) * pd 2 v (r • sphereDir p.1 p.2) := by
      funext p; exact radDeriv_smul_sphereDir hr_pos p.1 p.2
    rw [heq]
    exact (((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_sphereDir)).mul (hpd_c 0)).add
      ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_sphereDir)).mul (hpd_c 1))).add
      ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_sphereDir)).mul (hpd_c 2))
  -- Pointwise identity: k² ‖v‖² - 2 k Im(conj v * ∂_r v) ≤ ‖∂_r v - i k v‖²
  have hpt_le : ∀ θ φ,
      k ^ 2 * ‖v (r • sphereDir θ φ)‖ ^ 2 -
        2 * k * (starRingEnd ℂ (v (r • sphereDir θ φ)) * radDeriv v (r • sphereDir θ φ)).im ≤
      ‖radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)‖ ^ 2 := by
    intro θ φ
    let z := v (r • sphereDir θ φ)
    let w := radDeriv v (r • sphereDir θ φ)
    have hnorm_id : ‖w - Complex.I * (k : ℂ) * z‖ ^ 2 =
        ‖w‖ ^ 2 + k ^ 2 * ‖z‖ ^ 2 - 2 * k * (starRingEnd ℂ z * w).im := by
      have h1 : ‖w - Complex.I * (k : ℂ) * z‖ ^ 2 =
          ((w - Complex.I * (k : ℂ) * z).re) ^ 2 + ((w - Complex.I * (k : ℂ) * z).im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, h2, h3]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    nlinarith [sq_nonneg ‖w‖]
  have hpt_rad : ∀ θ φ,
      r ^ 2 * ‖radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)‖ ^ 2 ≤ 1 := by
    intro θ φ
    have h1 := hR_rad (r • sphereDir θ φ) (by rw [norm_smul_sphereDir hr_pos.le]; exact hr_rad)
    have hrad_eq : (fderiv ℝ v (r • sphereDir θ φ)) (‖r • sphereDir θ φ‖⁻¹ • (r • sphereDir θ φ)) =
        radDeriv v (r • sphereDir θ φ) := rfl
    rw [hrad_eq, norm_smul_sphereDir hr_pos.le] at h1
    have h2 : (r * ‖radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)‖) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr_pos.le (norm_nonneg _)) h1.le 2
    simpa [mul_pow] using h2
  have hpt_comb : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      (k ^ 2 * (r ^ 2 * ‖v (r • sphereDir θ φ)‖ ^ 2) -
        2 * k * (r ^ 2 * (starRingEnd ℂ (v (r • sphereDir θ φ)) * radDeriv v (r • sphereDir θ φ)).im)) * Real.sin θ ≤
      1 * Real.sin θ := by
    intro θ hθ φ _
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    refine mul_le_mul_of_nonneg_right ?_ hsin
    have := mul_le_mul_of_nonneg_left (hpt_le θ φ) (sq_nonneg r)
    linarith [hpt_rad θ φ]
  -- Integrate hpt_comb over θ ∈ [0, π], φ ∈ [-π, π]
  have hcA : Continuous (fun p : ℝ × ℝ => ‖v (r • sphereDir p.1 p.2)‖ ^ 2 * Real.sin p.1) :=
    ((continuous_norm.comp hcont_v).pow 2).mul (Real.continuous_sin.comp continuous_fst)
  have hcB : Continuous (fun p : ℝ × ℝ =>
      (starRingEnd ℂ (v (r • sphereDir p.1 p.2)) * radDeriv v (r • sphereDir p.1 p.2)).im * Real.sin p.1) :=
    (Complex.continuous_im.comp ((Complex.continuous_conj.comp hcont_v).mul hcont_rad)).mul
      (Real.continuous_sin.comp continuous_fst)
  have hint_le : k ^ 2 * (r ^ 2 * sphIntR r (fun p => ‖v p‖ ^ 2)) - 2 * k * flux r ≤ 4 * Real.pi := by
    have hle := sphIntR_lincomb_le (c1 := k ^ 2 * r ^ 2) (c2 := 2 * k * r ^ 2) hcA hcB
      (fun θ hθ φ hφ => by
        have h := hpt_comb θ hθ φ hφ
        linarith)
    have heq : k ^ 2 * (r ^ 2 * sphIntR r (fun p => ‖v p‖ ^ 2)) - 2 * k * flux r =
        (k ^ 2 * r ^ 2) * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
          ‖v (r • sphereDir θ φ)‖ ^ 2 * Real.sin θ) -
        (2 * k * r ^ 2) * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
          (starRingEnd ℂ (v (r • sphereDir θ φ)) * radDeriv v (r • sphereDir θ φ)).im * Real.sin θ) := by
      simp only [flux, sphIntR]; ring
    linarith
  rw [hflux_const r hr] at hint_le
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hdiv : r ^ 2 * sphIntR r (fun p => ‖v p‖ ^ 2) ≤ (4 * Real.pi + 2 * k * flux R₀) / k ^ 2 := by
    rw [le_div_iff₀ hk2]; linarith
  exact hdiv.trans (le_max_right _ _)

/-! ### Part 8 (H1): 3D spherical change of variables on an open shell -/

private def boxIoo (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) : Set E3 :=
  {q : E3 | q 0 ∈ Set.Ioo a₀ b₀ ∧ q 1 ∈ Set.Ioo a₁ b₁ ∧ q 2 ∈ Set.Ioo a₂ b₂}

private lemma isOpen_boxIoo (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) : IsOpen (boxIoo a₀ b₀ a₁ b₁ a₂ b₂) :=
  ((isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous).inter
    ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 3)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous)))

private lemma boxInt_eq_setIntegral_boxIoo {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) {H : E3 → ℂ}
    (hH : ContinuousOn H (boxSet a₀ b₀ a₁ b₁ a₂ b₂)) :
    boxInt a₀ b₀ a₁ b₁ a₂ b₂ H = ∫ q in boxIoo a₀ b₀ a₁ b₁ a₂ b₂, H q ∂volume := by
  -- Step 1: E3 ≃ᵐ (Fin 3 → ℝ) via PiLp.volume_preserving_ofLp
  let e1 : E3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have mp1 : MeasurePreserving e1 volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let S_pi : Set (Fin 3 → ℝ) := Set.pi Set.univ ![Set.Ioo a₀ b₀, Set.Ioo a₁ b₁, Set.Ioo a₂ b₂]
  have hpre1 : e1 ⁻¹' S_pi = boxIoo a₀ b₀ a₁ b₁ a₂ b₂ := by
    ext q; simp only [Set.mem_preimage, S_pi, Set.mem_univ_pi, boxIoo, Set.mem_ofPred_eq, e1]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨ha, hb, hc⟩ i; fin_cases i <;> assumption
  have hstep1 : (∫ q in boxIoo a₀ b₀ a₁ b₁ a₂ b₂, H q ∂volume) =
      ∫ f in S_pi, H (WithLp.toLp 2 f) ∂volume := by
    rw [← hpre1, ← mp1.setIntegral_preimage_emb e1.measurableEmbedding (fun f => H (WithLp.toLp 2 f)) S_pi]
    rfl
  -- Step 2: (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) via volume_preserving_piFinSuccAbove
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have mp2 : MeasurePreserving e2 volume volume := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let S_2 : Set (Fin 2 → ℝ) := Set.pi Set.univ ![Set.Ioo a₁ b₁, Set.Ioo a₂ b₂]
  have hpre2 : e2 ⁻¹' (Set.Ioo a₀ b₀ ×ˢ S_2) = S_pi := by
    ext f; simp only [Set.mem_preimage, Set.mem_prod, S_pi, S_2, Set.mem_univ_pi, e2,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨hf0, hft⟩ i; fin_cases i
      · exact hf0
      · exact hft 0
      · exact hft 1
    · intro hf; exact ⟨hf 0, fun i => by fin_cases i <;> [exact hf 1; exact hf 2]⟩
  -- Step 3: (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ via volume_preserving_piFinTwo
  let e3 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have mp3 : MeasurePreserving e3 volume volume := volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
  have hpre3 : e3 ⁻¹' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) = S_2 := by
    ext g; simp only [Set.mem_preimage, Set.mem_prod, S_2, Set.mem_univ_pi, e3,
      MeasurableEquiv.piFinTwo_apply]
    constructor
    · rintro ⟨g0, g1⟩ i; fin_cases i <;> assumption
    · intro hg; exact ⟨hg 0, hg 1⟩
  let e23 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) := e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)
  have mp23 : MeasurePreserving e23 volume volume := mp2.trans ((MeasurePreserving.id volume).prod mp3)
  have hpre23 : e23 ⁻¹' (Set.Ioo a₀ b₀ ×ˢ (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂)) = S_pi := by
    rw [← hpre2, ← hpre3]; ext f; rfl
  have hstep2 : (∫ f in S_pi, H (WithLp.toLp 2 f) ∂volume) =
      ∫ t in Set.Ioo a₀ b₀ ×ˢ (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂), H (mk3 t.1 t.2.1 t.2.2) ∂volume := by
    rw [← hpre23, ← mp23.setIntegral_preimage_emb e23.measurableEmbedding
      (fun t : ℝ × ℝ × ℝ => H (mk3 t.1 t.2.1 t.2.2)) _]
    refine MeasureTheory.setIntegral_congr_fun (by
      rw [hpre23]; exact MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo) ?_
    intro f _
    congr 1
    ext i; fin_cases i <;> rfl
  -- Step 4: Fubini on ℝ × (ℝ × ℝ) + Ioo = Ioc = intervalIntegral
  have hint_prod : IntegrableOn (fun t : ℝ × ℝ × ℝ => H (mk3 t.1 t.2.1 t.2.2))
      (Set.Ioo a₀ b₀ ×ˢ (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂)) volume := by
    have hK : IsCompact (Set.uIcc a₀ b₀ ×ˢ (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂)) :=
      isCompact_uIcc.prod (isCompact_uIcc.prod isCompact_uIcc)
    refine ((continuousOn_box_integrand hH).integrableOn_compact hK).mono_set ?_
    refine Set.prod_mono ?_ (Set.prod_mono ?_ ?_)
    · rw [Set.uIcc_of_le h0]; exact Set.Ioo_subset_Icc_self
    · rw [Set.uIcc_of_le h1]; exact Set.Ioo_subset_Icc_self
    · rw [Set.uIcc_of_le h2]; exact Set.Ioo_subset_Icc_self
  rw [hstep1, hstep2]
  have hfub1 : (∫ t in Set.Ioo a₀ b₀ ×ˢ (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂), H (mk3 t.1 t.2.1 t.2.2) ∂volume) =
      ∫ x in Set.Ioo a₀ b₀, ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, H (mk3 x p.1 p.2) ∂volume :=
    MeasureTheory.setIntegral_prod (f := fun t : ℝ × ℝ × ℝ => H (mk3 t.1 t.2.1 t.2.2)) hint_prod
  rw [hfub1]
  have hinner : ∀ x ∈ Set.Ioo a₀ b₀,
      (∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, H (mk3 x p.1 p.2) ∂volume) =
      ∫ y in a₁..b₁, ∫ z in a₂..b₂, H (mk3 x y z) := by
    intro x hx
    have hx' : x ∈ Set.uIcc a₀ b₀ := by rw [Set.uIcc_of_le h0]; exact Set.Ioo_subset_Icc_self hx
    have hint2 : IntegrableOn (fun p : ℝ × ℝ => H (mk3 x p.1 p.2)) (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) volume := by
      have hc2 : ContinuousOn (fun p : ℝ × ℝ => H (mk3 x p.1 p.2)) (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) :=
        (continuousOn_box_integrand hH).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun p hp => ⟨hx', hp.1, hp.2⟩)
      exact (hc2.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono (by rw [Set.uIcc_of_le h1]; exact Set.Ioo_subset_Icc_self)
          (by rw [Set.uIcc_of_le h2]; exact Set.Ioo_subset_Icc_self))
    have hfub2 : (∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, H (mk3 x p.1 p.2) ∂volume) =
        ∫ y in Set.Ioo a₁ b₁, ∫ z in Set.Ioo a₂ b₂, H (mk3 x y z) ∂volume :=
      MeasureTheory.setIntegral_prod (f := fun p : ℝ × ℝ => H (mk3 x p.1 p.2)) hint2
    rw [hfub2]
    have h2' : ∀ y, (∫ z in Set.Ioo a₂ b₂, H (mk3 x y z) ∂volume) = ∫ z in a₂..b₂, H (mk3 x y z) := fun y => by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le h2]
    simp_rw [h2']
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le h1]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0]
  rfl

private lemma det_fderiv_sphMap (q : E3) :
    (fderiv ℝ sphMap q).det = q 0 ^ 2 * Real.sin (q 1) := by
  have hd : DifferentiableAt ℝ sphMap q := contDiff_sphMap.differentiable (by simp) q
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdet : (fderiv ℝ sphMap q).det =
      Matrix.det (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ sphMap q).toLinearMap) := by
    rw [ContinuousLinearMap.det, LinearMap.det_toMatrix b.toBasis]
  rw [hdet, Matrix.det_fin_three]
  -- Evaluate fderiv ℝ sphMap q on e0, e1, e2 via HasDerivAt along each coordinate!
  have hv0 : fderiv ℝ sphMap q e0 = sphereDir (q 1) (q 2) := by
    have h1 : HasDerivAt (fun t => sphMap (mk3 t (q 1) (q 2))) (fderiv ℝ sphMap q e0) (q 0) := by
      have hf : HasFDerivAt sphMap (fderiv ℝ sphMap q) (mk3 (q 0) (q 1) (q 2)) := by
        simpa [mk3_eta] using hd.hasFDerivAt
      exact hf.comp_hasDerivAt (q 0) (hasDerivAt_mk3_0 (q 0) (q 1) (q 2))
    exact h1.unique (hasDerivAt_sphMap_0 (q 0) (q 1) (q 2))
  have hv1 : fderiv ℝ sphMap q e1 = q 0 • eTheta (q 1) (q 2) := by
    have h1 : HasDerivAt (fun t => sphMap (mk3 (q 0) t (q 2))) (fderiv ℝ sphMap q e1) (q 1) := by
      have hf : HasFDerivAt sphMap (fderiv ℝ sphMap q) (mk3 (q 0) (q 1) (q 2)) := by
        simpa [mk3_eta] using hd.hasFDerivAt
      exact hf.comp_hasDerivAt (q 1) (hasDerivAt_mk3_1 (q 0) (q 1) (q 2))
    exact h1.unique (hasDerivAt_sphMap_1 (q 0) (q 1) (q 2))
  have hv2 : fderiv ℝ sphMap q e2 = (q 0 * Real.sin (q 1)) • ePhi (q 2) := by
    have h1 : HasDerivAt (fun t => sphMap (mk3 (q 0) (q 1) t)) (fderiv ℝ sphMap q e2) (q 2) := by
      have hf : HasFDerivAt sphMap (fderiv ℝ sphMap q) (mk3 (q 0) (q 1) (q 2)) := by
        simpa [mk3_eta] using hd.hasFDerivAt
      exact hf.comp_hasDerivAt (q 2) (hasDerivAt_mk3_2 (q 0) (q 1) (q 2))
    exact h1.unique (hasDerivAt_sphMap_2 (q 0) (q 1) (q 2))
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ sphMap q).toLinearMap i j =
      (fderiv ℝ sphMap q (EuclideanSpace.single j 1)) i := by
    intro i j
    simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  simp only [hentry]
  change (fderiv ℝ sphMap q e0 0) * (fderiv ℝ sphMap q e1 1) * (fderiv ℝ sphMap q e2 2) -
         (fderiv ℝ sphMap q e0 0) * (fderiv ℝ sphMap q e2 1) * (fderiv ℝ sphMap q e1 2) -
         (fderiv ℝ sphMap q e1 0) * (fderiv ℝ sphMap q e0 1) * (fderiv ℝ sphMap q e2 2) +
         (fderiv ℝ sphMap q e1 0) * (fderiv ℝ sphMap q e2 1) * (fderiv ℝ sphMap q e0 2) +
         (fderiv ℝ sphMap q e2 0) * (fderiv ℝ sphMap q e0 1) * (fderiv ℝ sphMap q e1 2) -
         (fderiv ℝ sphMap q e2 0) * (fderiv ℝ sphMap q e1 1) * (fderiv ℝ sphMap q e0 2) = _
  rw [hv0, hv1, hv2]
  simp only [sphereDir, eTheta, ePhi, PiLp.smul_apply, smul_eq_mul, mk3_apply_zero, mk3_apply_one, mk3_apply_two]
  have h1 := Real.sin_sq_add_cos_sq (q 1)
  have h2 := Real.sin_sq_add_cos_sq (q 2)
  linear_combination (q 0 ^ 2 * Real.sin (q 1) * (Real.sin (q 2) ^ 2 + Real.cos (q 2) ^ 2)) * h1 +
    (q 0 ^ 2 * Real.sin (q 1)) * h2

private lemma injOn_sphMap {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) :
    Set.InjOn sphMap (boxIoo M₁ M₂ 0 Real.pi (-Real.pi) Real.pi) := by
  intro q₁ hq₁ q₂ hq₂ heq
  have hr1 : 0 < q₁ 0 := lt_trans hM₁ hq₁.1.1
  have hr2 : 0 < q₂ 0 := lt_trans hM₁ hq₂.1.1
  have hreq : q₁ 0 = q₂ 0 := by
    have := congrArg (fun x : E3 => ‖x‖) heq
    rwa [norm_sphMap hr1.le, norm_sphMap hr2.le] at this
  have hcos1 : Real.cos (q₁ 1) = Real.cos (q₂ 1) := by
    have := congrArg (fun x : E3 => x 2) heq
    simp only [sphMap_apply_two, hreq] at this
    exact mul_left_cancel₀ hr2.ne' this
  have hθeq : q₁ 1 = q₂ 1 :=
    Real.injOn_cos (Set.Ioo_subset_Icc_self hq₁.2.1) (Set.Ioo_subset_Icc_self hq₂.2.1) hcos1
  have hsin_pos : 0 < Real.sin (q₂ 1) := Real.sin_pos_of_pos_of_lt_pi hq₂.2.1.1 hq₂.2.1.2
  have hcos2 : Real.cos (q₁ 2) = Real.cos (q₂ 2) := by
    have := congrArg (fun x : E3 => x 0) heq
    simp only [sphMap_apply_zero, hreq, hθeq] at this
    exact mul_left_cancel₀ (mul_ne_zero hr2.ne' hsin_pos.ne') this
  have hsin2 : Real.sin (q₁ 2) = Real.sin (q₂ 2) := by
    have := congrArg (fun x : E3 => x 1) heq
    simp only [sphMap_apply_one, hreq, hθeq] at this
    exact mul_left_cancel₀ (mul_ne_zero hr2.ne' hsin_pos.ne') this
  have hφeq : q₁ 2 = q₂ 2 := by
    have hexp : Complex.exp ((q₁ 2 : ℂ) * Complex.I) = Complex.exp ((q₂ 2 : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos2, hsin2]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hm_real : q₁ 2 - q₂ 2 = (m : ℝ) * (2 * Real.pi) := by
      have h1 : ((q₁ 2 - q₂ 2 : ℝ) : ℂ) * Complex.I = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination hm
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
    have hlt1 : q₁ 2 - q₂ 2 < 2 * Real.pi := by linarith [hq₁.2.2.2, hq₂.2.2.1]
    have hlt2 : -(2 * Real.pi) < q₁ 2 - q₂ 2 := by linarith [hq₁.2.2.1, hq₂.2.2.2]
    have hm0 : m = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hpi2 : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
      have : 2 * Real.pi ≤ |(m : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos hpi2]
        nlinarith
      rw [← hm_real] at this
      have : |q₁ 2 - q₂ 2| < 2 * Real.pi := abs_lt.mpr ⟨hlt2, hlt1⟩
      linarith
    rw [hm0] at hm_real
    simp at hm_real
    linarith
  ext i
  fin_cases i <;> assumption

private lemma boxInt_eq_sphShell_integral {M : ℝ} (hM : 0 < M) {H : E3 → ℂ}
    (hH_cont : Continuous H)
    (hH_supp : ∀ y : E3, ¬ (M < ‖y‖ ∧ ‖y‖ < M + 1) → H y = 0) :
    boxInt (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) H =
      ∫ r in M..(M + 1), ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        H (r • sphereDir θ φ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ) := by
  let S_dom : Set E3 := boxIoo M (M + 1) 0 Real.pi (-Real.pi) Real.pi
  let S_shell : Set E3 := {y : E3 | M < ‖y‖ ∧ ‖y‖ < M + 1}
  let S_box : Set E3 := boxIoo (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) (-(M + 1)) (M + 1)
  have hS_dom_meas : MeasurableSet S_dom := (isOpen_boxIoo _ _ _ _ _ _).measurableSet
  -- 1. boxInt = setIntegral on S_box = setIntegral on S_shell (since H vanishes outside S_shell ⊆ S_box!)
  rw [boxInt_eq_setIntegral_boxIoo (by linarith) (by linarith) (by linarith) hH_cont.continuousOn]
  have hshell_sub_box : S_shell ⊆ S_box := by
    intro y hy
    have hlt : ∀ i : Fin 3, |y i| < M + 1 := fun i => lt_of_le_of_lt (abs_coord_le_norm y i) hy.2
    exact ⟨abs_lt.mp (hlt 0), abs_lt.mp (hlt 1), abs_lt.mp (hlt 2)⟩
  have him_sub_shell : sphMap '' S_dom ⊆ S_shell := by
    rintro _ ⟨q, hq, rfl⟩
    show M < ‖sphMap q‖ ∧ ‖sphMap q‖ < M + 1
    rw [norm_sphMap (lt_trans hM hq.1.1).le]
    exact hq.1
  -- 2. Every y ∈ S_shell with y 1 ≠ 0 lies in sphMap '' S_dom!
  have hdiff_sub : S_shell \ (sphMap '' S_dom) ⊆ {y : E3 | y 1 = 0} := by
    intro y ⟨hy_sh, hy_not⟩
    by_contra hy1
    apply hy_not
    let r := ‖y‖
    have hr_pos : 0 < r := lt_trans hM hy_sh.1
    have hρ_sq : 0 < y 0 ^ 2 + y 1 ^ 2 := by nlinarith [sq_pos_of_ne_zero hy1, sq_nonneg (y 0)]
    let ρ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ_sq
    have hy2_lt : |y 2 / r| < 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
      have hsq : (y 2) ^ 2 < r ^ 2 := by
        have := norm_sq_eq y
        nlinarith [sq_nonneg (y 0), sq_pos_of_ne_zero hy1]
      have hsq' : |y 2| ^ 2 < r ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg (y 2), hr_pos]
    let θ := Real.arccos (y 2 / r)
    have hθ_mem : θ ∈ Set.Ioo 0 Real.pi := by
      have hlt := abs_lt.mp hy2_lt
      exact ⟨Real.arccos_pos.mpr hlt.2, Real.arccos_lt_pi.mpr hlt.1⟩
    have hcosθ : Real.cos θ = y 2 / r := Real.cos_arccos (abs_lt.mp hy2_lt).1.le (abs_lt.mp hy2_lt).2.le
    have hsinθ : Real.sin θ = ρ / r := by
      rw [Real.sin_arccos]
      have h1 : 1 - (y 2 / r) ^ 2 = (y 0 ^ 2 + y 1 ^ 2) / r ^ 2 := by
        have := norm_sq_eq y
        field_simp [hr_pos.ne']
        linarith
      rw [h1, Real.sqrt_div hρ_sq.le, Real.sqrt_sq hr_pos.le]
    have hy0_lt : |y 0 / ρ| < 1 := by
      rw [abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos]
      have hsq : (y 0) ^ 2 < ρ ^ 2 := by rw [Real.sq_sqrt hρ_sq.le]; linarith [sq_pos_of_ne_zero hy1]
      have hsq' : |y 0| ^ 2 < ρ ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg (y 0), hρ_pos]
    let α := Real.arccos (y 0 / ρ)
    have hα_mem : α ∈ Set.Ioo 0 Real.pi := by
      have hlt := abs_lt.mp hy0_lt
      exact ⟨Real.arccos_pos.mpr hlt.2, Real.arccos_lt_pi.mpr hlt.1⟩
    let φ := if 0 < y 1 then α else -α
    have hφ_mem : φ ∈ Set.Ioo (-Real.pi) Real.pi := by
      by_cases h : 0 < y 1
      · simp only [φ, h, ↓reduceIte]; exact ⟨by linarith [hα_mem.1, Real.pi_pos], hα_mem.2⟩
      · simp only [φ, h, ↓reduceIte]; exact ⟨by linarith [hα_mem.2], by linarith [hα_mem.1, Real.pi_pos]⟩
    have hcosφ : Real.cos φ = y 0 / ρ := by
      by_cases h : 0 < y 1
      · simp only [φ, h, ↓reduceIte, α, Real.cos_arccos (abs_lt.mp hy0_lt).1.le (abs_lt.mp hy0_lt).2.le]
      · simp only [φ, h, ↓reduceIte, Real.cos_neg, α, Real.cos_arccos (abs_lt.mp hy0_lt).1.le (abs_lt.mp hy0_lt).2.le]
    have hsinα : Real.sin α = |y 1| / ρ := by
      rw [Real.sin_arccos]
      have h1 : 1 - (y 0 / ρ) ^ 2 = (y 1) ^ 2 / ρ ^ 2 := by
        have hρ2 : ρ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt hρ_sq.le
        field_simp [hρ_pos.ne']
        linarith
      rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hρ_pos.le]
    have hsinφ : Real.sin φ = y 1 / ρ := by
      by_cases h : 0 < y 1
      · simp only [φ, h, ↓reduceIte, hsinα, abs_of_pos h]
      · have hneg : y 1 < 0 := lt_of_le_of_ne (le_of_not_gt h) hy1
        simp only [φ, h, ↓reduceIte, Real.sin_neg, hsinα, abs_of_neg hneg, neg_div, neg_neg]
    refine ⟨mk3 r θ φ, ⟨hy_sh, hθ_mem, hφ_mem⟩, ?_⟩
    ext i; fin_cases i
    · change sphMap (mk3 r θ φ) 0 = y 0
      simp only [sphMap_apply_zero, mk3_apply_zero, mk3_apply_one, mk3_apply_two, hsinθ, hcosφ]
      rw [mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hρ_pos.ne']
    · change sphMap (mk3 r θ φ) 1 = y 1
      simp only [sphMap_apply_one, mk3_apply_zero, mk3_apply_one, mk3_apply_two, hsinθ, hsinφ]
      rw [mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hρ_pos.ne']
    · change sphMap (mk3 r θ φ) 2 = y 2
      simp only [sphMap_apply_two, mk3_apply_zero, mk3_apply_one, hcosθ]
      rw [mul_div_cancel₀ _ hr_pos.ne']
  -- 3. {y : E3 | y 1 = 0} has Lebesgue measure 0 via addHaar_submodule!
  have hplane_zero : volume ({y : E3 | y 1 = 0} : Set E3) = 0 := by
    let P : Submodule ℝ E3 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).toLinearMap
    have hP_ne : P ≠ ⊤ := by
      intro htop
      have hmem : e1 ∈ P := by rw [htop]; trivial
      have h1 : e1 1 = 0 := hmem
      have h2 : e1 1 = 1 := by simp [e1]
      linarith
    have hset : ({y : E3 | y 1 = 0} : Set E3) = (P : Set E3) := rfl
    rw [hset]
    exact MeasureTheory.Measure.addHaar_submodule volume P hP_ne
  -- 4. Reduce setIntegral on S_box to setIntegral on sphMap '' S_dom!
  have hbox_to_im : (∫ y in S_box, H y ∂volume) = ∫ y in sphMap '' S_dom, H y ∂volume := by
    have h1 : (∫ y in S_box, H y ∂volume) = ∫ y in S_shell, H y ∂volume :=
      MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (isOpen_boxIoo _ _ _ _ _ _).measurableSet.nullMeasurableSet hshell_sub_box
        (Eventually.of_forall fun y hy => hH_supp y hy.2)
    have h2 : (∫ y in S_shell, H y ∂volume) = ∫ y in sphMap '' S_dom, H y ∂volume := by
      have hae : (sphMap '' S_dom : Set E3) =ᵐ[volume] S_shell := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr him_sub_shell).subset (by simp), ?_⟩
        exact measure_mono_null hdiff_sub hplane_zero
      exact (MeasureTheory.setIntegral_congr_set hae).symm
    exact h1.trans h2
  rw [hbox_to_im]
  -- 5. Apply MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul!
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hS_dom_meas
    (fun q _ => (contDiff_sphMap.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt)
    (injOn_sphMap hM) H
  rw [hjac]
  have hcongr : (∫ q in S_dom, |(fderiv ℝ sphMap q).det| • H (sphMap q) ∂volume) =
      ∫ q in S_dom, H (sphMap q) * ((q 0 ^ 2 * Real.sin (q 1) : ℝ) : ℂ) ∂volume := by
    refine MeasureTheory.setIntegral_congr_fun hS_dom_meas fun q hq => ?_
    rw [det_fderiv_sphMap q]
    have hpos : 0 < q 0 ^ 2 * Real.sin (q 1) :=
      mul_pos (sq_pos_of_pos (lt_trans hM hq.1.1)) (Real.sin_pos_of_pos_of_lt_pi hq.2.1.1 hq.2.1.2)
    rw [abs_of_pos hpos, Complex.real_smul, mul_comm]
  rw [hcongr]
  have hcont_pull : ContinuousOn (fun q : E3 => H (sphMap q) * ((q 0 ^ 2 * Real.sin (q 1) : ℝ) : ℂ))
      (boxSet M (M + 1) 0 Real.pi (-Real.pi) Real.pi) := by
    have hc1 : Continuous (fun q : E3 => H (sphMap q)) := hH_cont.comp continuous_sphMap
    have hc2 : Continuous (fun q : E3 => ((q 0 ^ 2 * Real.sin (q 1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((((EuclideanSpace.proj (0 : Fin 3)).continuous).pow 2).mul
          (Real.continuous_sin.comp (EuclideanSpace.proj (1 : Fin 3)).continuous))
    exact (hc1.mul hc2).continuousOn
  rw [← boxInt_eq_setIntegral_boxIoo (by linarith) Real.pi_pos.le (by linarith [Real.pi_pos]) hcont_pull]
  unfold boxInt
  refine intervalIntegral.integral_congr fun r _ => ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [sphMap_mk3, mk3_apply_zero, mk3_apply_one]

/-! ### Part 9 (H1): Radiating fundamental solution `Φ_+`, general Green formula, and exterior volume potential -/

private noncomputable def helmPsiReal (k : ℝ) (p : E3) : ℝ :=
  Real.sin (k * ‖p‖) / (4 * Real.pi * ‖p‖)

private noncomputable def helmPsi (k : ℝ) (p : E3) : ℂ :=
  (helmPsiReal k p : ℂ)

private noncomputable def helmPhiRad (k : ℝ) (p : E3) : ℂ :=
  helmPhi k p + Complex.I * helmPsi k p

private lemma helmPhiRad_eq_exp (k : ℝ) (p : E3) :
    helmPhiRad k p = Complex.exp (Complex.I * (k : ℂ) * (‖p‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖p‖ : ℂ)) := by
  unfold helmPhiRad helmPhi helmPsi helmPsiReal
  have hexp : Complex.exp (Complex.I * (k : ℂ) * (‖p‖ : ℂ)) =
      (Real.cos (k * ‖p‖) : ℂ) + Complex.I * (Real.sin (k * ‖p‖) : ℂ) := by
    have h1 : Complex.I * (k : ℂ) * (‖p‖ : ℂ) = ((k * ‖p‖ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [hexp]
  push_cast
  ring

private lemma norm_helmPhiRad {k : ℝ} {p : E3} (hp : p ≠ 0) :
    ‖helmPhiRad k p‖ = 1 / (4 * Real.pi * ‖p‖) := by
  rw [helmPhiRad_eq_exp, norm_div]
  have h1 : ‖Complex.exp (Complex.I * (k : ℂ) * (‖p‖ : ℂ))‖ = 1 := by
    have heq : Complex.I * (k : ℂ) * (‖p‖ : ℂ) = ((k * ‖p‖ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖(4 : ℂ) * (Real.pi : ℂ) * (‖p‖ : ℂ)‖ = 4 * Real.pi * ‖p‖ := by
    have hpos : 0 < 4 * Real.pi * ‖p‖ := mul_pos (mul_pos (by norm_num) Real.pi_pos) (norm_pos_iff.mpr hp)
    rw [show (4 : ℂ) * (Real.pi : ℂ) * (‖p‖ : ℂ) = ((4 * Real.pi * ‖p‖ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [h1, h2]

private lemma contDiffAt_helmPsi {k : ℝ} {p : E3} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (helmPsi k) p := by
  have hn := contDiffAt_norm_ne_zero hp
  have hden : 4 * Real.pi * ‖p‖ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (norm_ne_zero_iff.mpr hp)
  have hr : ContDiffAt ℝ ∞ (helmPsiReal k) p :=
    (Real.contDiff_sin.contDiffAt.comp p (contDiffAt_const.mul hn)).div (contDiffAt_const.mul hn) hden
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p hr

private lemma contDiffAt_helmPhiRad {k : ℝ} {p : E3} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (helmPhiRad k) p :=
  (contDiffAt_helmPhi hp).add (contDiffAt_const.mul (contDiffAt_helmPsi hp))

private lemma hasDerivAt_helmPsi_radial (k r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => Real.sin (k * t) / (4 * Real.pi * t))
      ((k * r * Real.cos (k * r) - Real.sin (k * r)) / (4 * Real.pi * r ^ 2)) r := by
  have hmul : HasDerivAt (fun t : ℝ => k * t) k r := by simpa using (hasDerivAt_id r).const_mul k
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (k * t)) (Real.cos (k * r) * k) r :=
    (Real.hasDerivAt_sin (k * r)).comp r hmul
  have h2 : HasDerivAt (fun t : ℝ => 4 * Real.pi * t) (4 * Real.pi) r := by
    simpa using (hasDerivAt_id r).const_mul (4 * Real.pi)
  have hden : 4 * Real.pi * r ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hr.ne'
  refine (h1.div h2 hden).congr_deriv ?_
  field_simp [hr.ne', Real.pi_ne_zero]

private lemma pd_helmPsi {k : ℝ} {p : E3} (hp : p ≠ 0) (i : Fin 3) :
    pd i (helmPsi k) p =
      ((((k * ‖p‖ * Real.cos (k * ‖p‖) - Real.sin (k * ‖p‖)) * p i /
        (4 * Real.pi * ‖p‖ ^ 3)) : ℝ) : ℂ) := by
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hline : HasDerivAt (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖) (p i / ‖p‖) (0 : ℝ) := by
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
    have hne : ‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hpos.ne'
    have hsqrt : HasDerivAt (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖)
        (1 / (2 * Real.sqrt (‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2)) * (2 * p i)) (0 : ℝ) := by
      have h0 := (Real.hasDerivAt_sqrt hne).comp (0 : ℝ) hsq_d
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h0
    refine hsqrt.congr_deriv ?_
    simp only [zero_smul, add_zero, Real.sqrt_sq hpos.le]
    field_simp [hpos.ne']
  have hcomp : HasDerivAt (fun t : ℝ => helmPsiReal k (p + t • EuclideanSpace.single i 1))
      (((k * ‖p‖ * Real.cos (k * ‖p‖) - Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 2)) * (p i / ‖p‖)) (0 : ℝ) := by
    have hrad : HasDerivAt (fun t : ℝ => Real.sin (k * t) / (4 * Real.pi * t))
        ((k * ‖p‖ * Real.cos (k * ‖p‖) - Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 2))
        ‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ := by
      simpa using hasDerivAt_helmPsi_radial k ‖p‖ hpos
    simpa only [Function.comp_def, helmPsiReal] using hrad.comp (0 : ℝ) hline
  have hcompC : HasDerivAt (fun t : ℝ => helmPsi k (p + t • EuclideanSpace.single i 1))
      (((((k * ‖p‖ * Real.cos (k * ‖p‖) - Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 2)) * (p i / ‖p‖)) : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hpd_d : HasDerivAt (fun t : ℝ => helmPsi k (p + t • EuclideanSpace.single i 1))
      (pd i (helmPsi k) p) 0 := by
    have h1 : HasFDerivAt (helmPsi k) (fderiv ℝ (helmPsi k) p) (p + (0 : ℝ) • EuclideanSpace.single i 1) := by
      simpa using ((contDiffAt_helmPsi (k := k) hp).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add p
    exact h1.comp_hasDerivAt (0 : ℝ) h2
  rw [hpd_d.unique hcompC]
  congr 1
  field_simp [hpos.ne', Real.pi_ne_zero]

private lemma pd_helmPhiRad {k : ℝ} {p : E3} (hp : p ≠ 0) (i : Fin 3) :
    pd i (helmPhiRad k) p =
      (Complex.I * (k : ℂ) * (‖p‖ : ℂ) - 1) * (p i : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (‖p‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖p‖ : ℂ) ^ 3) := by
  have h1 : pd i (helmPhiRad k) p = pd i (helmPhi k) p + Complex.I * pd i (helmPsi k) p := by
    have hadd := pd_add (f := helmPhi k) (g := fun q => Complex.I * helmPsi k q)
      ((contDiffAt_helmPhi (k := k) hp).differentiableAt (by norm_num))
      ((differentiableAt_const (c := Complex.I)).mul ((contDiffAt_helmPsi (k := k) hp).differentiableAt (by norm_num))) i
    have hmul := pd_mul (differentiableAt_const (c := Complex.I))
      ((contDiffAt_helmPsi (k := k) hp).differentiableAt (by norm_num)) i
    have hc0 : pd i (fun _ => Complex.I) p = 0 := by unfold pd; simp
    change pd i (fun q => helmPhi k q + Complex.I * helmPsi k q) p = _
    rw [hadd, hmul, hc0]; ring
  rw [h1, pd_helmPhi hp i, pd_helmPsi hp i]
  have hexp : Complex.exp (Complex.I * (k : ℂ) * (‖p‖ : ℂ)) =
      (Real.cos (k * ‖p‖) : ℂ) + Complex.I * (Real.sin (k * ‖p‖) : ℂ) := by
    have h2 : Complex.I * (k : ℂ) * (‖p‖ : ℂ) = ((k * ‖p‖ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]
  rw [hexp]
  have hpos : (‖p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpos, hpi]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma laplacian_helmPsi {k : ℝ} {p : E3} (hp : p ≠ 0) :
    Δ (helmPsi k) p + (k : ℂ) ^ 2 * helmPsi k p = 0 := by
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hcd2 : ContDiffAt ℝ 2 (helmPsi k) p :=
    (contDiffAt_helmPsi (k := k) hp).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [laplacian_eq_sum_pd hcd2]
  have h2nd : ∀ i : Fin 3,
      pd i (pd i (helmPsi k)) p =
        ((((k * ‖p‖ * Real.cos (k * ‖p‖) - Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 3) +
          (3 * Real.sin (k * ‖p‖) - 3 * k * ‖p‖ * Real.cos (k * ‖p‖) -
            k ^ 2 * ‖p‖ ^ 2 * Real.sin (k * ‖p‖)) * (p i) ^ 2 / (4 * Real.pi * ‖p‖ ^ 5)) : ℝ) : ℂ) := by
    intro i
    let g : E3 → ℝ := fun q =>
      (k * ‖q‖ * Real.cos (k * ‖q‖) - Real.sin (k * ‖q‖)) * q i / (4 * Real.pi * ‖q‖ ^ 3)
    have hpd_ev : pd i (helmPsi k) =ᶠ[𝓝 p] fun q => (g q : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hp] with q hq
      exact pd_helmPsi hq i
    have hpd_eq : pd i (pd i (helmPsi k)) p = pd i (fun q => (g q : ℂ)) p := by
      change (fderiv ℝ (pd i (helmPsi k)) p) (EuclideanSpace.single i 1) =
        (fderiv ℝ (fun q => (g q : ℂ)) p) (EuclideanSpace.single i 1)
      rw [hpd_ev.fderiv_eq]
    rw [hpd_eq]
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
      have hne : ‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hpos.ne'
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
      rw [hfun]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (p i)
    have hr_d : HasDerivAt
        (fun r : ℝ => (k * r * Real.cos (k * r) - Real.sin (k * r)) / (4 * Real.pi * r ^ 3))
        ((3 * Real.sin (k * ‖p‖) - 3 * k * ‖p‖ * Real.cos (k * ‖p‖) -
          k ^ 2 * ‖p‖ ^ 2 * Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 4)) ‖p‖ := by
      have hkr : HasDerivAt (fun r : ℝ => k * r) k ‖p‖ := by simpa using (hasDerivAt_id ‖p‖).const_mul k
      have hc : HasDerivAt (fun r : ℝ => Real.cos (k * r)) (-Real.sin (k * ‖p‖) * k) ‖p‖ :=
        (Real.hasDerivAt_cos (k * ‖p‖)).comp ‖p‖ hkr
      have hs : HasDerivAt (fun r : ℝ => Real.sin (k * r)) (Real.cos (k * ‖p‖) * k) ‖p‖ :=
        (Real.hasDerivAt_sin (k * ‖p‖)).comp ‖p‖ hkr
      have hnum : HasDerivAt (fun r : ℝ => k * r * Real.cos (k * r) - Real.sin (k * r))
          ((k * Real.cos (k * ‖p‖) + k * ‖p‖ * (-Real.sin (k * ‖p‖) * k)) - Real.cos (k * ‖p‖) * k) ‖p‖ :=
        (hkr.mul hc).sub hs
      have hden_d : HasDerivAt (fun r : ℝ => 4 * Real.pi * r ^ 3) (4 * Real.pi * (3 * ‖p‖ ^ 2)) ‖p‖ := by
        simpa using (hasDerivAt_pow 3 ‖p‖).const_mul (4 * Real.pi)
      have hden_ne : 4 * Real.pi * ‖p‖ ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 3 hpos.ne')
      refine (hnum.div hden_d hden_ne).congr_deriv ?_
      field_simp [hpos.ne', Real.pi_ne_zero]
      ring
    have hcomp_r : HasDerivAt
        (fun t : ℝ => (k * ‖p + t • EuclideanSpace.single i 1‖ * Real.cos (k * ‖p + t • EuclideanSpace.single i 1‖) -
          Real.sin (k * ‖p + t • EuclideanSpace.single i 1‖)) / (4 * Real.pi * ‖p + t • EuclideanSpace.single i 1‖ ^ 3))
        (((3 * Real.sin (k * ‖p‖) - 3 * k * ‖p‖ * Real.cos (k * ‖p‖) -
          k ^ 2 * ‖p‖ ^ 2 * Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 4)) * (p i / ‖p‖)) (0 : ℝ) := by
      have hr_d' : HasDerivAt
          (fun r : ℝ => (k * r * Real.cos (k * r) - Real.sin (k * r)) / (4 * Real.pi * r ^ 3))
          ((3 * Real.sin (k * ‖p‖) - 3 * k * ‖p‖ * Real.cos (k * ‖p‖) -
            k ^ 2 * ‖p‖ ^ 2 * Real.sin (k * ‖p‖)) / (4 * Real.pi * ‖p‖ ^ 4))
          ‖p + (0 : ℝ) • EuclideanSpace.single i 1‖ := by simpa using hr_d
      simpa only [Function.comp_def] using hr_d'.comp (0 : ℝ) hline_n
    have hprod_d' : HasDerivAt (fun t : ℝ => g (p + t • (EuclideanSpace.single i (1 : ℝ) : E3))) _ (0 : ℝ) :=
      (hcomp_r.mul hline_q).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        change g (p + t • (EuclideanSpace.single i (1 : ℝ) : E3)) = _
        simp [g, div_mul_eq_mul_div])
    have hprodC : HasDerivAt (fun t : ℝ => (g (p + t • EuclideanSpace.single i 1) : ℂ)) _ 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hprod_d'
    have hg_diff : DifferentiableAt ℝ (fun q => (g q : ℂ)) p :=
      ((contDiffAt_pd hcd2 i).differentiableAt (by norm_num)).congr_of_eventuallyEq hpd_ev.symm
    have hpd_d : HasDerivAt (fun t : ℝ => (g (p + t • EuclideanSpace.single i 1) : ℂ))
        (pd i (fun q => (g q : ℂ)) p) 0 := by
      have hg_fd : HasFDerivAt (fun q => (g q : ℂ)) (fderiv ℝ (fun q => (g q : ℂ)) p)
          (p + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hg_diff.hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add p
      exact hg_fd.comp_hasDerivAt (0 : ℝ) h2
    rw [hpd_d.unique hprodC]
    simp only [Complex.ofRealCLM_apply]
    congr 1
    simp only [zero_smul, add_zero, mul_one]
    field_simp [hpos.ne', Real.pi_ne_zero]
    ring
  rw [h2nd 0, h2nd 1, h2nd 2, helmPsi, helmPsiReal]
  norm_cast
  have hnsq := norm_sq_eq p
  have hp2 : (p 2) ^ 2 = ‖p‖ ^ 2 - (p 0) ^ 2 - (p 1) ^ 2 := by linarith
  field_simp [hpos.ne', Real.pi_ne_zero]
  rw [hp2]
  ring

private lemma laplacian_helmPhiRad {k : ℝ} {p : E3} (hp : p ≠ 0) :
    Δ (helmPhiRad k) p + (k : ℂ) ^ 2 * helmPhiRad k p = 0 := by
  have h1 : ContDiffAt ℝ 2 (helmPhi k) p := (contDiffAt_helmPhi (k := k) hp).of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 : ContDiffAt ℝ 2 (helmPsi k) p := (contDiffAt_helmPsi (k := k) hp).of_le (WithTop.coe_le_coe.mpr le_top)
  have h3 : ContDiffAt ℝ 2 (helmPhiRad k) p := (contDiffAt_helmPhiRad (k := k) hp).of_le (WithTop.coe_le_coe.mpr le_top)
  have hlap_split : Δ (helmPhiRad k) p = Δ (helmPhi k) p + Complex.I * Δ (helmPsi k) p := by
    rw [laplacian_eq_sum_pd h3, laplacian_eq_sum_pd h1, laplacian_eq_sum_pd h2]
    have hpd2 : ∀ i : Fin 3, pd i (pd i (helmPhiRad k)) p =
        pd i (pd i (helmPhi k)) p + Complex.I * pd i (pd i (helmPsi k)) p := by
      intro i
      have hev : pd i (helmPhiRad k) =ᶠ[𝓝 p] fun q => pd i (helmPhi k) q + Complex.I * pd i (helmPsi k) q := by
        filter_upwards [isOpen_ne.mem_nhds hp] with q hq
        have ha := pd_add (f := helmPhi k) (g := fun y => Complex.I * helmPsi k y)
          ((contDiffAt_helmPhi (k := k) hq).differentiableAt (by norm_num))
          ((differentiableAt_const (c := Complex.I)).mul ((contDiffAt_helmPsi (k := k) hq).differentiableAt (by norm_num))) i
        have hm := pd_mul (differentiableAt_const (c := Complex.I))
          ((contDiffAt_helmPsi (k := k) hq).differentiableAt (by norm_num)) i
        have hc0 : pd i (fun _ => Complex.I) q = 0 := by unfold pd; simp
        change pd i (fun y => helmPhi k y + Complex.I * helmPsi k y) q = _
        rw [ha, hm, hc0]; ring
      change (fderiv ℝ (pd i (helmPhiRad k)) p) (EuclideanSpace.single i 1) = _
      rw [hev.fderiv_eq]
      have ha2 := pd_add (f := pd i (helmPhi k)) (g := fun q => Complex.I * pd i (helmPsi k) q)
        ((contDiffAt_pd h1 i).differentiableAt (by norm_num))
        ((differentiableAt_const (c := Complex.I)).mul ((contDiffAt_pd h2 i).differentiableAt (by norm_num))) i
      have hm2 := pd_mul (differentiableAt_const (c := Complex.I))
        ((contDiffAt_pd h2 i).differentiableAt (by norm_num)) i
      have hc0 : pd i (fun _ => Complex.I) p = 0 := by unfold pd; simp
      change pd i (fun q => pd i (helmPhi k) q + Complex.I * pd i (helmPsi k) q) p = _
      rw [ha2, hm2, hc0]; ring
    rw [hpd2 0, hpd2 1, hpd2 2]; ring
  rw [hlap_split, helmPhiRad]
  linear_combination laplacian_helmPhi (k := k) hp + Complex.I * laplacian_helmPsi (k := k) hp

private lemma mul_cos_sub_sin_abs_le (θ : ℝ) (hθ : 0 ≤ θ) :
    |θ * Real.cos θ - Real.sin θ| ≤ θ ^ 2 := by
  let f : ℝ → ℝ := fun t => t * Real.cos t - Real.sin t
  have hf0 : f 0 = 0 := by simp [f]
  have hfd : ∀ t : ℝ, HasDerivAt f (-t * Real.sin t) t := fun t => by
    have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) θ, ‖-t * Real.sin t‖ ≤ θ := fun t ht => by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ht.1]
    calc t * |Real.sin t| ≤ t * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) ht.1
      _ = t := mul_one t
      _ ≤ θ := ht.2
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hfd t).hasDerivWithinAt) hbound (convex_Icc 0 θ)
    (Set.left_mem_Icc.mpr hθ) (Set.right_mem_Icc.mpr hθ)
  simp only [hf0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hθ] at hmvt
  simpa [sq] using hmvt

private lemma helmPhiRad_pd_approx {k : ℝ} (hk : 0 < k) {p : E3} (hp : p ≠ 0) (i : Fin 3) :
    ‖pd i (helmPhiRad k) p - (((-(p i) / (4 * Real.pi * ‖p‖ ^ 3) : ℝ) : ℂ))‖ ≤
      k ^ 2 / (2 * Real.pi) := by
  have h1 : pd i (helmPhiRad k) p = pd i (helmPhi k) p + Complex.I * pd i (helmPsi k) p := by
    have ha := pd_add (f := helmPhi k) (g := fun q => Complex.I * helmPsi k q)
      ((contDiffAt_helmPhi (k := k) hp).differentiableAt (by norm_num))
      ((differentiableAt_const (c := Complex.I)).mul ((contDiffAt_helmPsi (k := k) hp).differentiableAt (by norm_num))) i
    have hm := pd_mul (differentiableAt_const (c := Complex.I))
      ((contDiffAt_helmPsi (k := k) hp).differentiableAt (by norm_num)) i
    have hc0 : pd i (fun _ => Complex.I) p = 0 := by unfold pd; simp
    change pd i (fun q => helmPhi k q + Complex.I * helmPsi k q) p = _
    rw [ha, hm, hc0]; ring
  rw [h1]
  have hsplit : pd i (helmPhi k) p + Complex.I * pd i (helmPsi k) p -
      (((-(p i) / (4 * Real.pi * ‖p‖ ^ 3) : ℝ) : ℂ)) =
      (pd i (helmPhi k) p - (((-(p i) / (4 * Real.pi * ‖p‖ ^ 3) : ℝ) : ℂ))) +
      Complex.I * pd i (helmPsi k) p := by ring
  rw [hsplit]
  have hb1 : ‖pd i (helmPhi k) p - (((-(p i) / (4 * Real.pi * ‖p‖ ^ 3) : ℝ) : ℂ))‖ ≤
      k ^ 2 / (4 * Real.pi) := helmPhi_pd_approx hk hp i
  have hb2 : ‖Complex.I * pd i (helmPsi k) p‖ ≤ k ^ 2 / (4 * Real.pi) := by
    rw [norm_mul, Complex.norm_I, one_mul, pd_helmPsi hp i, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
    have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hden : 0 < 4 * Real.pi * ‖p‖ ^ 3 := mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hpos 3)
    rw [abs_of_pos hden]
    have hnum := mul_le_mul (mul_cos_sub_sin_abs_le (k * ‖p‖) (mul_nonneg hk.le hpos.le))
      (abs_coord_le_norm p i) (abs_nonneg _) (sq_nonneg _)
    calc
      |k * ‖p‖ * Real.cos (k * ‖p‖) - Real.sin (k * ‖p‖)| * |p i| / (4 * Real.pi * ‖p‖ ^ 3)
        ≤ (k * ‖p‖) ^ 2 * ‖p‖ / (4 * Real.pi * ‖p‖ ^ 3) := div_le_div_of_nonneg_right hnum hden.le
      _ = k ^ 2 / (4 * Real.pi) := by field_simp [hpos.ne', Real.pi_ne_zero]
  have htri := (norm_add_le _ _).trans (add_le_add hb1 hb2)
  calc _ ≤ k ^ 2 / (4 * Real.pi) + k ^ 2 / (4 * Real.pi) := htri
    _ = k ^ 2 / (2 * Real.pi) := by ring

private lemma green_representation_box_rad {k L r_x : ℝ} (hk : 0 < k) (hL : 0 < L) (hrx : 0 < r_x)
    {w : E3 → ℂ} (hw : ContDiff ℝ 2 w)
    (hw_supp : ∀ y : E3, (∃ i : Fin 3, L ≤ |y i|) → w y = 0)
    {x : E3} (hxL : ∀ i : Fin 3, |x i| < L)
    (hhelm_x : ∀ y : E3, (∀ i : Fin 3, |y i - x i| < r_x) → Δ w y + (k : ℂ) ^ 2 * w y = 0) :
    w x = -boxInt (-L) L (-L) L (-L) L
      (fun y => helmPhiRad k (y - x) * (Δ w y + (k : ℂ) ^ 2 * w y)) := by
  let g : E3 → ℂ := fun y => Δ w y + (k : ℂ) ^ 2 * w y
  let M : ℝ := 2 * L + 1
  have hM_pos : 0 < M := by linarith
  have hpd_zero_out : ∀ q : E3, (∃ i : Fin 3, L < |q i|) → ∀ j : Fin 3, pd j w q = 0 := by
    intro q ⟨i, hi⟩ j
    have hev : w =ᶠ[𝓝 q] 0 := by
      have hopen : IsOpen {p : E3 | L < |p i|} :=
        isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj i).continuous)
      filter_upwards [hopen.mem_nhds hi] with p hp
      exact hw_supp p ⟨i, hp.le⟩
    unfold pd; rw [hev.fderiv_eq]; simp
  have hg_cont : Continuous g := by
    have hlap_eq : Δ w = fun q => pd 0 (pd 0 w) q + pd 1 (pd 1 w) q + pd 2 (pd 2 w) q := by
      ext q; exact laplacian_eq_sum_pd hw.contDiffAt
    have hpd2 : ∀ i : Fin 3, Continuous (pd i (pd i w)) := fun i =>
      continuous_iff_continuousAt.mpr fun q =>
        (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
          ((contDiffAt_pd hw.contDiffAt i).continuousAt_fderiv (by norm_num))
    rw [show g = fun y => Δ w y + (k : ℂ) ^ 2 * w y from rfl, hlap_eq]
    exact (((hpd2 0).add (hpd2 1)).add (hpd2 2)).add (continuous_const.mul hw.continuous)
  have hg_zero_out : ∀ y : E3, (∃ i : Fin 3, L < |y i|) → g y = 0 := by
    intro y ⟨i, hi⟩
    have hlap0 : Δ w y = 0 := by
      rw [laplacian_eq_sum_pd hw.contDiffAt]
      have hpd0 : ∀ j : Fin 3, pd j w =ᶠ[𝓝 y] 0 := fun j => by
        have hopen : IsOpen {p : E3 | L < |p i|} :=
          isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj i).continuous)
        filter_upwards [hopen.mem_nhds hi] with p hp
        exact hpd_zero_out p ⟨i, hp⟩ j
      have h2 : ∀ j : Fin 3, pd j (pd j w) y = 0 := fun j => by
        change (fderiv ℝ (pd j w) y) (EuclideanSpace.single j 1) = 0
        rw [(hpd0 j).fderiv_eq]; simp
      simp [h2]
    simp [g, hlap0, hw_supp y ⟨i, hi.le⟩]
  let F : Fin 3 → E3 → ℂ := fun i p =>
    w (x + p) * pd i (helmPhiRad k) p - helmPhiRad k p * pd i (fun q => w (x + q)) p
  have hF_cd : ∀ i : Fin 3, ∀ p : E3, p ≠ 0 → ContDiffAt ℝ 1 (F i) p := by
    intro i p hp
    have hwx : ContDiffAt ℝ 2 (fun q => w (x + q)) p := hw.contDiffAt.comp p (contDiffAt_const.add contDiffAt_id)
    have hphi : ContDiffAt ℝ 2 (helmPhiRad k) p := (contDiffAt_helmPhiRad (k := k) hp).of_le (WithTop.coe_le_coe.mpr le_top)
    exact ((hwx.of_le (by norm_num)).mul (contDiffAt_pd hphi i)).sub
      ((hphi.of_le (by norm_num)).mul (contDiffAt_pd hwx i))
  have hdiv_eq : ∀ p : E3, p ≠ 0 →
      pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p = -(helmPhiRad k p * g (x + p)) := by
    intro p hp
    have hwx : ContDiffAt ℝ 2 (fun q => w (x + q)) p := hw.contDiffAt.comp p (contDiffAt_const.add contDiffAt_id)
    have hphi : ContDiffAt ℝ 2 (helmPhiRad k) p := (contDiffAt_helmPhiRad (k := k) hp).of_le (WithTop.coe_le_coe.mpr le_top)
    have hterm : ∀ i : Fin 3,
        pd i (F i) p = w (x + p) * pd i (pd i (helmPhiRad k)) p -
          helmPhiRad k p * pd i (pd i (fun q => w (x + q))) p := by
      intro i
      have h1 := pd_sub (f := fun q => w (x + q) * pd i (helmPhiRad k) q)
        (g := fun q => helmPhiRad k q * pd i (fun q' => w (x + q')) q)
        ((hwx.differentiableAt (by norm_num)).mul ((contDiffAt_pd hphi i).differentiableAt (by norm_num)))
        ((hphi.differentiableAt (by norm_num)).mul ((contDiffAt_pd hwx i).differentiableAt (by norm_num))) i
      have h2 := pd_mul (hwx.differentiableAt (by norm_num)) ((contDiffAt_pd hphi i).differentiableAt (by norm_num)) i
      have h3 := pd_mul (hphi.differentiableAt (by norm_num)) ((contDiffAt_pd hwx i).differentiableAt (by norm_num)) i
      change pd i (fun q => w (x + q) * pd i (helmPhiRad k) q -
        helmPhiRad k q * pd i (fun q' => w (x + q')) q) p = _
      rw [h1, h2, h3]; ring
    rw [hterm 0, hterm 1, hterm 2]
    have hlv := laplacian_eq_sum_pd hwx
    have hlp := laplacian_eq_sum_pd hphi
    have hlp0 := laplacian_helmPhiRad (k := k) hp
    have hlvx := laplacian_comp_add_left (x := x) (p := p) hw.contDiffAt
    change _ = -(helmPhiRad k p * (Δ w (x + p) + (k : ℂ) ^ 2 * w (x + p)))
    linear_combination w (x + p) * hlp0 - w (x + p) * hlp + helmPhiRad k p * hlv - helmPhiRad k p * hlvx
  have hF_zero_out : ∀ p : E3, (∃ i : Fin 3, M ≤ |p i|) → ∀ j : Fin 3, F j p = 0 := by
    intro p ⟨i, hi⟩ j
    have hxp : L < |(x + p) i| := by
      have htri : |p i| - |x i| ≤ |x i + p i| := by
        have := abs_sub_abs_le_abs_sub (p i) (-x i); simpa [sub_neg_eq_add, add_comm] using this
      change L < |x i + p i|; linarith [hxL i]
    have hw0 : w (x + p) = 0 := hw_supp (x + p) ⟨i, hxp.le⟩
    have hpd0 : pd j (fun q => w (x + q)) p = 0 := by
      rw [pd_comp_add_left (hw.differentiable (by norm_num) (x + p)) j]
      exact hpd_zero_out (x + p) ⟨i, hxp⟩ j
    simp [F, hw0, hpd0]
  let I : ℂ := -boxInt (-L) L (-L) L (-L) L (fun y => helmPhiRad k (y - x) * g y)
  have hH_cont : Continuous (fun p : E3 => -(helmPhiRad k p * g (x + p))) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p = 0
    · subst hp
      have hev : (fun q : E3 => -(helmPhiRad k q * g (x + q))) =ᶠ[𝓝 (0 : E3)] 0 := by
        have hopen : IsOpen {q : E3 | ∀ i : Fin 3, |q i| < r_x} := by
          have : {q : E3 | ∀ i : Fin 3, |q i| < r_x} =
              {q : E3 | |q 0| < r_x} ∩ ({q : E3 | |q 1| < r_x} ∩ {q : E3 | |q 2| < r_x}) := by
            ext q; constructor
            · intro hq; exact ⟨hq 0, hq 1, hq 2⟩
            · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
          rw [this]
          exact (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const).inter
            ((isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 1).continuous) continuous_const).inter
             (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 2).continuous) continuous_const))
        filter_upwards [hopen.mem_nhds (fun i => by simp [hrx])] with q hq
        have hg0 : g (x + q) = 0 := hhelm_x (x + q) fun i => by
          have : (x + q) i - x i = q i := by simp
          rw [this]; exact hq i
        simp [hg0]
      exact continuousAt_const.congr hev.symm
    · exact (((contDiffAt_helmPhiRad (k := k) hp).continuousAt).mul
        (hg_cont.continuousAt.comp (continuousAt_const.add continuousAt_id))).neg
  have hLHS_const : ∀ ε : ℝ, 0 < ε → ε < min r_x L →
      shellInt ε M (fun p => pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p) = I := by
    intro ε hε hεlt
    have hεr : ε < r_x := lt_of_lt_of_le hεlt (min_le_left _ _)
    have hεM : ε < M := by linarith [lt_of_lt_of_le hεlt (min_le_right _ _)]
    have hshell_congr :
        shellInt ε M (fun p => pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p) =
        shellInt ε M (fun p => -(helmPhiRad k p * g (x + p))) := by
      have hbox_congr : ∀ a₀ b₀ a₁ b₁ a₂ b₂,
          (∀ p ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, p ≠ 0) →
          boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun p => pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p) =
          boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun p => -(helmPhiRad k p * g (x + p))) := by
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
    have hH_zero_in : ∀ p ∈ boxSet (-ε) ε (-ε) ε (-ε) ε, -(helmPhiRad k p * g (x + p)) = 0 := by
      intro p hp
      have hlt : ∀ i : Fin 3, |p i| < r_x := fun i => by
        have hle : |p i| ≤ ε := by
          fin_cases i
          · exact abs_le.mpr (by simpa [Set.uIcc_of_le (by linarith : -ε ≤ ε)] using hp.1)
          · exact abs_le.mpr (by simpa [Set.uIcc_of_le (by linarith : -ε ≤ ε)] using hp.2.1)
          · exact abs_le.mpr (by simpa [Set.uIcc_of_le (by linarith : -ε ≤ ε)] using hp.2.2)
        linarith
      have hg0 : g (x + p) = 0 := hhelm_x (x + p) fun i => by
        have : (x + p) i - x i = p i := by simp
        rw [this]; exact hlt i
      simp [hg0]
    rw [shellInt_eq_boxInt_of_zero_inner hε hεM hH_cont.continuousOn hH_zero_in]
    let H2 : E3 → ℂ := fun y => -(helmPhiRad k (y - x) * g y)
    have hH2_cont : Continuous H2 := by
      have : H2 = fun y => -(helmPhiRad k (y - x) * g (x + (y - x))) := by funext y; simp [H2, add_sub_cancel]
      rw [this]
      exact hH_cont.comp (continuous_id.sub continuous_const)
    have hH2_zero_out : ∀ y : E3, (∃ i : Fin 3, L < |y i|) → H2 y = 0 := fun y hy => by
      simp [H2, hg_zero_out y hy]
    have hshift_1d : ∀ (f : ℝ → ℂ) (a b c d : ℝ), Continuous f → a ≤ b → b ≤ c → c ≤ d →
        (∀ t, t < b → f t = 0) → (∀ t, c < t → f t = 0) →
        (∫ t in a..d, f t) = ∫ t in b..c, f t := by
      intro f a b c d hf hab hbc hcd hleft hright
      rw [integral_split_three hf.continuousOn hab hbc hcd]
      have h1 : (∫ t in a..b, f t) = 0 := by
        rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => hleft t ht.2
      have h3 : (∫ t in c..d, f t) = 0 := by
        rw [intervalIntegral.integral_of_le hcd, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => hright t ht.1
      rw [h1, h3, zero_add, add_zero]
    have hbox_eq : boxInt (-M) M (-M) M (-M) M (fun p => -(helmPhiRad k p * g (x + p))) =
        boxInt (-L) L (-L) L (-L) L H2 := by
      have h1 : boxInt (-M) M (-M) M (-M) M (fun p => -(helmPhiRad k p * g (x + p))) =
          ∫ a in (-M + x 0)..(M + x 0), ∫ b in (-M + x 1)..(M + x 1), ∫ c in (-M + x 2)..(M + x 2),
            H2 (mk3 a b c) := by
        unfold boxInt
        have hinner : ∀ a b : ℝ,
            (∫ c in (-M)..M, -(helmPhiRad k (mk3 a b c) * g (x + mk3 a b c))) =
            ∫ c in (-M + x 2)..(M + x 2), H2 (mk3 (a + x 0) (b + x 1) c) := by
          intro a b
          rw [← intervalIntegral.integral_comp_add_right (fun c => H2 (mk3 (a + x 0) (b + x 1) c)) (x 2)]
          refine intervalIntegral.integral_congr fun c _ => ?_
          simp only [H2]
          have heq1 : mk3 (a + x 0) (b + x 1) (c + x 2) = x + mk3 a b c := by
            ext i; fin_cases i <;> simp [mk3, add_comm]
          rw [heq1, add_sub_cancel_left]
        simp_rw [hinner]
        have hmid : ∀ a : ℝ,
            (∫ b in (-M)..M, ∫ c in (-M + x 2)..(M + x 2), H2 (mk3 (a + x 0) (b + x 1) c)) =
            ∫ b in (-M + x 1)..(M + x 1), ∫ c in (-M + x 2)..(M + x 2), H2 (mk3 (a + x 0) b c) := fun a =>
          intervalIntegral.integral_comp_add_right
            (fun b => ∫ c in (-M + x 2)..(M + x 2), H2 (mk3 (a + x 0) b c)) (x 1)
        simp_rw [hmid]
        exact intervalIntegral.integral_comp_add_right
          (fun a => ∫ b in (-M + x 1)..(M + x 1), ∫ c in (-M + x 2)..(M + x 2), H2 (mk3 a b c)) (x 0)
      rw [h1]
      unfold boxInt
      have hx0 : -M + x 0 ≤ -L ∧ L ≤ M + x 0 := by
        have := abs_lt.mp (hxL 0); exact ⟨by linarith, by linarith⟩
      have hx1 : -M + x 1 ≤ -L ∧ L ≤ M + x 1 := by
        have := abs_lt.mp (hxL 1); exact ⟨by linarith, by linarith⟩
      have hx2 : -M + x 2 ≤ -L ∧ L ≤ M + x 2 := by
        have := abs_lt.mp (hxL 2); exact ⟨by linarith, by linarith⟩
      have hshrink_z : ∀ a b : ℝ,
          (∫ c in (-M + x 2)..(M + x 2), H2 (mk3 a b c)) = ∫ c in (-L)..L, H2 (mk3 a b c) := fun a b =>
        hshift_1d _ _ _ _ _ (hH2_cont.comp (continuous_mk3.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
          hx2.1 (by linarith) hx2.2
          (fun c hc => hH2_zero_out (mk3 a b c) ⟨2, by simp [abs_of_neg (by linarith : c < 0)]; linarith⟩)
          (fun c hc => hH2_zero_out (mk3 a b c) ⟨2, by simp [abs_of_pos (by linarith : 0 < c)]; linarith⟩)
      simp_rw [hshrink_z]
      have hshrink_y : ∀ a : ℝ,
          (∫ b in (-M + x 1)..(M + x 1), ∫ c in (-L)..L, H2 (mk3 a b c)) =
          ∫ b in (-L)..L, ∫ c in (-L)..L, H2 (mk3 a b c) := by
        intro a
        have hc : Continuous (fun b => ∫ c in (-L)..L, H2 (mk3 a b c)) :=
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
      have hc0 : Continuous (fun a => ∫ b in (-L)..L, ∫ c in (-L)..L, H2 (mk3 a b c)) := by
        have hc1 : Continuous (fun p : ℝ × ℝ => ∫ c in (-L)..L, H2 (mk3 p.1 p.2 c)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun (p : ℝ × ℝ) (c : ℝ) => H2 (mk3 p.1 p.2 c))
            (hH2_cont.comp (continuous_mk3.comp
              ((continuous_fst.comp continuous_fst).prodMk
                ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))) _ _
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun a b => ∫ c in (-L)..L, H2 (mk3 a b c)) hc1 _ _
      exact hshift_1d _ _ _ _ _ hc0 hx0.1 (by linarith) hx0.2
        (fun a ha => by
          have : ∀ b c, H2 (mk3 a b c) = 0 := fun b c =>
            hH2_zero_out (mk3 a b c) ⟨0, by simp [abs_of_neg (by linarith : a < 0)]; linarith⟩
          simp [this])
        (fun a ha => by
          have : ∀ b c, H2 (mk3 a b c) = 0 := fun b c =>
            hH2_zero_out (mk3 a b c) ⟨0, by simp [abs_of_pos (by linarith : 0 < a)]; linarith⟩
          simp [this])
    rw [hbox_eq]
    unfold I boxInt
    simp_rw [H2, intervalIntegral.integral_neg]
  -- Now let ε → 0⁺ via shellInt_div_of_vanish_outer and cubeFace_scaled_integral!
  let r₀ : ℝ := min r_x L
  have hr₀_pos : 0 < r₀ := lt_min hrx hL
  have hbound_pd : ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin 3, ∀ p : E3, ‖p‖ ≤ Real.sqrt 3 * r₀ →
      ‖pd i (fun q => w (x + q)) p‖ ≤ B := by
    have hK : IsCompact (Metric.closedBall (0 : E3) (Real.sqrt 3 * r₀)) := isCompact_closedBall _ _
    have hc : ∀ i : Fin 3, Continuous (pd i (fun q => w (x + q))) := fun i =>
      continuous_iff_continuousAt.mpr fun p =>
        (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
          ((hw.contDiffAt.comp p (contDiffAt_const.add contDiffAt_id)).continuousAt_fderiv (by norm_num))
    obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn (hc 0).continuousOn
    obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn (hc 1).continuousOn
    obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn (hc 2).continuousOn
    refine ⟨max 0 (max B0 (max B1 B2)), le_max_left _ _, fun i p hp => ?_⟩
    have hmem : p ∈ Metric.closedBall (0 : E3) (Real.sqrt 3 * r₀) := by simpa [Metric.mem_closedBall] using hp
    fin_cases i
    · exact (hB0 p hmem).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB1 p hmem).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact (hB2 p hmem).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  obtain ⟨Bpd, hBpd0, hBpd⟩ := hbound_pd
  have hbound_w : ∃ Bw : ℝ, 0 ≤ Bw ∧ ∀ p : E3, ‖p‖ ≤ Real.sqrt 3 * r₀ → ‖w (x + p)‖ ≤ Bw := by
    have hK : IsCompact (Metric.closedBall (0 : E3) (Real.sqrt 3 * r₀)) := isCompact_closedBall _ _
    obtain ⟨Bw, hBw⟩ := hK.exists_bound_of_continuousOn
      (hw.continuous.comp (continuous_const.add continuous_id)).continuousOn
    exact ⟨max 0 Bw, le_max_left _ _, fun p hp =>
      (hBw p (by simpa [Metric.mem_closedBall] using hp)).trans (le_max_right _ _)⟩
  obtain ⟨Bw, hBw0, hBw⟩ := hbound_w
  suffices hclose : ∀ η : ℝ, 0 < η → ‖I - w x‖ < η by
    have h0 : ‖I - w x‖ = 0 := le_antisymm (le_of_forall_pos_le_add fun η hη => by
      linarith [hclose η hη]) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  intro η hη
  have hw_cont_x : ContinuousAt (fun p : E3 => w (x + p)) 0 :=
    (hw.continuous.comp (continuous_const.add continuous_id)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hw_cont_x (η / 4) (by linarith)
  let Ctot : ℝ := 24 * Bw * (k ^ 2 / (2 * Real.pi)) * r₀ + 24 * Bpd / (4 * Real.pi) + 1
  have hCtot : 0 < Ctot := by positivity
  let ε : ℝ := min (r₀ / 2) (min (δ / (2 * Real.sqrt 3)) (η / (4 * Ctot)))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hε_lt_r₀ : ε < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_M : ε < M := by linarith [lt_of_lt_of_le hε_lt_r₀ (min_le_right r_x L)]
  have hε_δ : Real.sqrt 3 * ε < δ := by
    have h1 : ε ≤ δ / (2 * Real.sqrt 3) := (min_le_right _ _).trans (min_le_left _ _)
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : Real.sqrt 3 * ε ≤ δ / 2 := by
      calc Real.sqrt 3 * ε ≤ Real.sqrt 3 * (δ / (2 * Real.sqrt 3)) := mul_le_mul_of_nonneg_left h1 hsq3.le
        _ = δ / 2 := by field_simp [hsq3.ne']
    linarith
  have hε_η : ε * Ctot ≤ η / 4 := by
    have h1 : ε ≤ η / (4 * Ctot) := (min_le_right _ _).trans (min_le_right _ _)
    calc ε * Ctot ≤ (η / (4 * Ctot)) * Ctot := mul_le_mul_of_nonneg_right h1 hCtot.le
      _ = η / 4 := by field_simp [hCtot.ne']
  have hI_eq : I =
      -(∫ y in (-ε)..ε, ∫ z in (-ε)..ε, (F 0 (mk3 ε y z) - F 0 (mk3 (-ε) y z))) -
      (∫ x' in (-ε)..ε, ∫ z in (-ε)..ε, (F 1 (mk3 x' ε z) - F 1 (mk3 x' (-ε) z))) -
      (∫ x' in (-ε)..ε, ∫ y in (-ε)..ε, (F 2 (mk3 x' y ε) - F 2 (mk3 x' y (-ε)))) := by
    rw [← hLHS_const ε hε_pos hε_lt_r₀]
    exact shellInt_div_of_vanish_outer hε_pos hε_le_M (hF_cd 0) (hF_cd 1) (hF_cd 2)
      (fun y z => ⟨hF_zero_out _ ⟨0, by simp [abs_of_neg (by linarith : -M < 0)]⟩ 0,
                   hF_zero_out _ ⟨0, by simp [abs_of_pos hM_pos]⟩ 0⟩)
      (fun a z => ⟨hF_zero_out _ ⟨1, by simp [abs_of_neg (by linarith : -M < 0)]⟩ 1,
                   hF_zero_out _ ⟨1, by simp [abs_of_pos hM_pos]⟩ 1⟩)
      (fun a y => ⟨hF_zero_out _ ⟨2, by simp [abs_of_neg (by linarith : -M < 0)]⟩ 2,
                   hF_zero_out _ ⟨2, by simp [abs_of_pos hM_pos]⟩ 2⟩)
  have hface_est : ∀ (i : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ (pt : ℝ → ℝ → E3),
        Continuous (fun p : ℝ × ℝ => pt p.1 p.2) →
        (∀ s t, pt s t i = σ * ε) →
        (∀ s t, ‖pt s t‖ = Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) →
        (∀ s ∈ Set.Icc (-ε) ε, ∀ t ∈ Set.Icc (-ε) ε, ‖pt s t‖ ≤ Real.sqrt 3 * ε) →
        ‖(-σ : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F i (pt s t)) - (w x / 6)‖ ≤
          (η / 4) * (1 / 6) + (Bw * (k ^ 2 / (2 * Real.pi)) + Bpd / (4 * Real.pi * ε)) * (4 * ε ^ 2) := by
    intro i σ hσ pt hpt_cont hpti hptn hptle
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hmain_int : (∫ s in (-ε)..ε, ∫ t in (-ε)..ε,
        ((ε / (4 * Real.pi * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) : ℝ) : ℂ) * w x) = w x / 6 := by
      have h1 : ∀ s : ℝ, (∫ t in (-ε)..ε,
          ((ε / (4 * Real.pi * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) : ℝ) : ℂ) * w x) =
          (((∫ t in (-ε)..ε, ε / (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3) / (4 * Real.pi) : ℝ) : ℂ) * w x := by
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
      push_cast; field_simp [hpi]; ring
    let kerR : ℝ → ℝ → ℝ := fun s t => ε / (4 * Real.pi * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2)) ^ 3)
    let ker : ℝ → ℝ → ℂ := fun s t => ((kerR s t : ℝ) : ℂ)
    have hpt_ne : ∀ s t, pt s t ≠ 0 := fun s t h0 => by
      have := hpti s t; rw [h0] at this; simp at this
      rcases hσ with rfl | rfl <;> simp [hε_pos.ne'] at this
    have hpt_ge : ∀ s t, ε ≤ ‖pt s t‖ := fun s t => by
      rw [hptn s t]
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε_pos.le).symm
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
    have hker_cont : Continuous (fun p : ℝ × ℝ => ker p.1 p.2) := Complex.continuous_ofReal.comp hkerR_cont
    have hdiff_pt : ∀ s t,
        (-σ : ℂ) * F i (pt s t) - ker s t * w x =
        ker s t * (w (x + pt s t) - w x) +
        ((-σ : ℂ) * w (x + pt s t) *
          (pd i (helmPhiRad k) (pt s t) - (((-(pt s t i) / (4 * Real.pi * ‖pt s t‖ ^ 3) : ℝ) : ℂ))) +
        (σ : ℂ) * helmPhiRad k (pt s t) * pd i (fun q => w (x + q)) (pt s t)) := by
      intro s t
      have hker_eq : (-σ : ℂ) * (((-(pt s t i) / (4 * Real.pi * ‖pt s t‖ ^ 3) : ℝ) : ℂ)) = ker s t := by
        simp only [ker, kerR, hpti s t, hptn s t]
        push_cast
        have hσC : (σ : ℂ) * (σ : ℂ) = 1 := by exact_mod_cast hσ_sq
        calc
          -(σ : ℂ) * (-((σ : ℂ) * (ε : ℂ)) / (4 * (Real.pi : ℂ) * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2) : ℂ) ^ 3))
            = ((σ : ℂ) * (σ : ℂ)) * (ε : ℂ) / (4 * (Real.pi : ℂ) * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2) : ℂ) ^ 3) := by ring
          _ = (ε : ℂ) / (4 * (Real.pi : ℂ) * (Real.sqrt (ε ^ 2 + s ^ 2 + t ^ 2) : ℂ) ^ 3) := by rw [hσC, one_mul]
      simp only [F]; linear_combination w (x + pt s t) * hker_eq
    have hpiece1 : ∀ s ∈ Set.Icc (-ε) ε, ∀ t ∈ Set.Icc (-ε) ε,
        ‖ker s t * (w (x + pt s t) - w x)‖ ≤ (η / 4) * kerR s t := by
      intro s hs t ht
      rw [norm_mul]
      have hker_nn : 0 ≤ kerR s t := by unfold kerR; positivity
      have hkn : ‖ker s t‖ = kerR s t := by simp [ker, Real.norm_eq_abs, abs_of_nonneg hker_nn]
      have hwn : ‖w (x + pt s t) - w x‖ ≤ η / 4 := by
        have hdist : dist (pt s t) 0 < δ := by rw [dist_zero_right]; exact lt_of_le_of_lt (hptle s hs t ht) hε_δ
        simpa [dist_eq_norm] using (hδ hdist).le
      rw [hkn, mul_comm]; exact mul_le_mul_of_nonneg_right hwn hker_nn
    have hpiece23 : ∀ s ∈ Set.Icc (-ε) ε, ∀ t ∈ Set.Icc (-ε) ε,
        ‖(-σ : ℂ) * w (x + pt s t) *
          (pd i (helmPhiRad k) (pt s t) - (((-(pt s t i) / (4 * Real.pi * ‖pt s t‖ ^ 3) : ℝ) : ℂ))) +
        (σ : ℂ) * helmPhiRad k (pt s t) * pd i (fun q => w (x + q)) (pt s t)‖ ≤
        Bw * (k ^ 2 / (2 * Real.pi)) + Bpd / (4 * Real.pi * ε) := by
      intro s hs t ht
      have hnorm_le : ‖pt s t‖ ≤ Real.sqrt 3 * r₀ :=
        le_trans (hptle s hs t ht) (mul_le_mul_of_nonneg_left hε_lt_r₀.le (Real.sqrt_nonneg 3))
      have h2 : ‖(-σ : ℂ) * w (x + pt s t) *
          (pd i (helmPhiRad k) (pt s t) - (((-(pt s t i) / (4 * Real.pi * ‖pt s t‖ ^ 3) : ℝ) : ℂ)))‖ ≤
          Bw * (k ^ 2 / (2 * Real.pi)) := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hσ_abs, one_mul]
        exact mul_le_mul (hBw _ hnorm_le) (helmPhiRad_pd_approx hk (hpt_ne s t) i) (norm_nonneg _) hBw0
      have h3 : ‖(σ : ℂ) * helmPhiRad k (pt s t) * pd i (fun q => w (x + q)) (pt s t)‖ ≤
          Bpd / (4 * Real.pi * ε) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ_abs, one_mul, norm_helmPhiRad (hpt_ne s t)]
        have hphi_le : 1 / (4 * Real.pi * ‖pt s t‖) ≤ 1 / (4 * Real.pi * ε) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (hpt_ge s t) (by positivity))
        calc
          1 / (4 * Real.pi * ‖pt s t‖) * ‖pd i (fun q => w (x + q)) (pt s t)‖
            ≤ (1 / (4 * Real.pi * ε)) * Bpd := mul_le_mul hphi_le (hBpd i _ hnorm_le) (norm_nonneg _) (by positivity)
          _ = Bpd / (4 * Real.pi * ε) := by ring
      exact (norm_add_le _ _).trans (add_le_add h2 h3)
    have hsub_eq : (-σ : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F i (pt s t)) - w x / 6 =
        ∫ s in (-ε)..ε, ∫ t in (-ε)..ε, ((-σ : ℂ) * F i (pt s t) - ker s t * w x) := by
      have hG1 : Continuous (fun p : ℝ × ℝ => (-σ : ℂ) * F i (pt p.1 p.2)) := continuous_const.mul hF_cont
      have hG2 : Continuous (fun p : ℝ × ℝ => ker p.1 p.2 * w x) := hker_cont.mul continuous_const
      rw [← hmain_int, ← intervalIntegral.integral_const_mul]
      have hpull : ∀ s, (-σ : ℂ) * (∫ t in (-ε)..ε, F i (pt s t)) =
          ∫ t in (-ε)..ε, (-σ : ℂ) * F i (pt s t) := fun s => (intervalIntegral.integral_const_mul _ _).symm
      simp_rw [hpull]
      have hi1 : ∀ s, IntervalIntegrable (fun t => (-σ : ℂ) * F i (pt s t)) volume (-ε) ε := fun s =>
        (hG1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-ε) ε
      have hi2 : ∀ s, IntervalIntegrable (fun t => ker s t * w x) volume (-ε) ε := fun s =>
        (hG2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-ε) ε
      have ho1 : IntervalIntegrable (fun s => ∫ t in (-ε)..ε, (-σ : ℂ) * F i (pt s t)) volume (-ε) ε :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t => (-σ : ℂ) * F i (pt s t)) hG1 (-ε) ε).intervalIntegrable (-ε) ε
      have ho2 : IntervalIntegrable (fun s => ∫ t in (-ε)..ε, ker s t * w x) volume (-ε) ε :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t => ker s t * w x) hG2 (-ε) ε).intervalIntegrable (-ε) ε
      rw [← intervalIntegral.integral_sub ho1 ho2]
      exact intervalIntegral.integral_congr fun s _ => (intervalIntegral.integral_sub (hi1 s) (hi2 s)).symm
    rw [hsub_eq]
    let M23 : ℝ := Bw * (k ^ 2 / (2 * Real.pi)) + Bpd / (4 * Real.pi * ε)
    let maj : ℝ → ℝ → ℝ := fun s t => (η / 4) * kerR s t + M23
    have hmaj_cont : Continuous (fun p : ℝ × ℝ => maj p.1 p.2) := (continuous_const.mul hkerR_cont).add continuous_const
    have hinner_bound : ∀ s ∈ Set.Icc (-ε) ε,
        ‖∫ t in (-ε)..ε, ((-σ : ℂ) * F i (pt s t) - ker s t * w x)‖ ≤ ∫ t in (-ε)..ε, maj s t := by
      intro s hs
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        ((hmaj_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-ε) ε)
      exact Eventually.of_forall fun t ht => by
        rw [hdiff_pt s t]
        exact (norm_add_le _ _).trans (add_le_add (hpiece1 s hs t (Set.Ioc_subset_Icc_self ht))
          (hpiece23 s hs t (Set.Ioc_subset_Icc_self ht)))
    have houter_bound :
        ‖∫ s in (-ε)..ε, ∫ t in (-ε)..ε, ((-σ : ℂ) * F i (pt s t) - ker s t * w x)‖ ≤
          ∫ s in (-ε)..ε, ∫ t in (-ε)..ε, maj s t := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Eventually.of_forall fun s hs => hinner_bound s (Set.Ioc_subset_Icc_self hs))
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t => maj s t) hmaj_cont (-ε) ε).intervalIntegrable (-ε) ε)
    have hmaj_eval : (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, maj s t) = (η / 4) * (1 / 6) + M23 * (4 * ε ^ 2) := by
      have hinner_eval : ∀ s, (∫ t in (-ε)..ε, maj s t) = (η / 4) * (∫ t in (-ε)..ε, kerR s t) + M23 * (2 * ε) := by
        intro s
        have hi_k : IntervalIntegrable (fun t => (η / 4) * kerR s t) volume (-ε) ε :=
          (continuous_const.mul (hkerR_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-ε) ε
        rw [intervalIntegral.integral_add hi_k intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul]; ring
      simp_rw [hinner_eval]
      have ho_k : IntervalIntegrable (fun s => (η / 4) * (∫ t in (-ε)..ε, kerR s t)) volume (-ε) ε :=
        (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s t => kerR s t) hkerR_cont (-ε) ε)).intervalIntegrable (-ε) ε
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
        field_simp [Real.pi_ne_zero]; ring
      rw [hkerR_int]; simp only [smul_eq_mul]; ring
    exact houter_bound.trans_eq hmaj_eval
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
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s t => F i (ptP s t)) hFP (-ε) ε).intervalIntegrable (-ε) ε
    have hoM : IntervalIntegrable (fun s => ∫ t in (-ε)..ε, F i (ptM s t)) volume (-ε) ε :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s t => F i (ptM s t)) hFM (-ε) ε).intervalIntegrable (-ε) ε
    have hsub : (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, (F i (ptP s t) - F i (ptM s t))) =
        (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F i (ptP s t)) - (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F i (ptM s t)) := by
      simp_rw [intervalIntegral.integral_sub (hiP _) (hiM _)]
      exact intervalIntegral.integral_sub hoP hoM
    rw [hsub]; push_cast; ring
  have hnorm_mk3 : ∀ a b c : ℝ, ‖mk3 a b c‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => norm_mk3_eq_sqrt a b c
  have hle_mk3 : ∀ a b c : ℝ, |a| ≤ ε → |b| ≤ ε → |c| ≤ ε → ‖mk3 a b c‖ ≤ Real.sqrt 3 * ε := fun a b c ha hb hc =>
    norm_le_sqrt_three_mul_max (mk3 a b c) ε ha hb hc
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
  have hI_split : I - w x =
      (((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 ε s t)) - w x / 6) +
       ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 (-ε) s t)) - w x / 6)) +
      (((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s ε t)) - w x / 6) +
       ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s (-ε) t)) - w x / 6)) +
      (((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t ε)) - w x / 6) +
       ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t (-ε))) - w x / 6)) := by
    have hs0 := hface_split 0 (fun s t => mk3 ε s t) (fun s t => mk3 (-ε) s t) (hc0 ε) (hc0 (-ε))
      (fun s t => by simpa using hmk3_ne0 1 (Or.inl rfl) s t) (fun s t => by simpa using hmk3_ne0 (-1) (Or.inr rfl) s t)
    have hs1 := hface_split 1 (fun s t => mk3 s ε t) (fun s t => mk3 s (-ε) t) (hc1 ε) (hc1 (-ε))
      (fun s t => by simpa using hmk3_ne1 1 (Or.inl rfl) s t) (fun s t => by simpa using hmk3_ne1 (-1) (Or.inr rfl) s t)
    have hs2 := hface_split 2 (fun s t => mk3 s t ε) (fun s t => mk3 s t (-ε)) (hc2 ε) (hc2 (-ε))
      (fun s t => by simpa using hmk3_ne2 1 (Or.inl rfl) s t) (fun s t => by simpa using hmk3_ne2 (-1) (Or.inr rfl) s t)
    rw [hI_eq]; linear_combination hs0 + hs1 + hs2
  let Bface : ℝ := (η / 4) * (1 / 6) + (Bw * (k ^ 2 / (2 * Real.pi)) + Bpd / (4 * Real.pi * ε)) * (4 * ε ^ 2)
  have he0p : ‖(-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 ε s t)) - w x / 6‖ ≤ Bface :=
    hface_est 0 1 (Or.inl rfl) (fun s t => mk3 ε s t) (hc0 ε) (fun _ _ => by simp) (fun s t => by rw [hnorm_mk3])
      (fun s hs t ht => hle_mk3 ε s t (by simp [abs_of_pos hε_pos]) (abs_le.mpr hs) (abs_le.mpr ht))
  have he0m : ‖(-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 (-ε) s t)) - w x / 6‖ ≤ Bface :=
    hface_est 0 (-1) (Or.inr rfl) (fun s t => mk3 (-ε) s t) (hc0 (-ε)) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3]; ring_nf)
      (fun s hs t ht => hle_mk3 (-ε) s t (by simp [abs_of_pos hε_pos]) (abs_le.mpr hs) (abs_le.mpr ht))
  have he1p : ‖(-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s ε t)) - w x / 6‖ ≤ Bface :=
    hface_est 1 1 (Or.inl rfl) (fun s t => mk3 s ε t) (hc1 ε) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3]; ring_nf)
      (fun s hs t ht => hle_mk3 s ε t (abs_le.mpr hs) (by simp [abs_of_pos hε_pos]) (abs_le.mpr ht))
  have he1m : ‖(-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s (-ε) t)) - w x / 6‖ ≤ Bface :=
    hface_est 1 (-1) (Or.inr rfl) (fun s t => mk3 s (-ε) t) (hc1 (-ε)) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3]; ring_nf)
      (fun s hs t ht => hle_mk3 s (-ε) t (abs_le.mpr hs) (by simp [abs_of_pos hε_pos]) (abs_le.mpr ht))
  have he2p : ‖(-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t ε)) - w x / 6‖ ≤ Bface :=
    hface_est 2 1 (Or.inl rfl) (fun s t => mk3 s t ε) (hc2 ε) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3]; ring_nf)
      (fun s hs t ht => hle_mk3 s t ε (abs_le.mpr hs) (abs_le.mpr ht) (by simp [abs_of_pos hε_pos]))
  have he2m : ‖(-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t (-ε))) - w x / 6‖ ≤ Bface :=
    hface_est 2 (-1) (Or.inr rfl) (fun s t => mk3 s t (-ε)) (hc2 (-ε)) (fun _ _ => by simp)
      (fun s t => by rw [hnorm_mk3]; ring_nf)
      (fun s hs t ht => hle_mk3 s t (-ε) (abs_le.mpr hs) (abs_le.mpr ht) (by simp [abs_of_pos hε_pos]))
  have hnorm_tot : ‖I - w x‖ ≤ 6 * Bface := by
    rw [hI_split]
    calc
      ‖(((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 ε s t)) - w x / 6) +
         ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 0 (mk3 (-ε) s t)) - w x / 6)) +
        (((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s ε t)) - w x / 6) +
         ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 1 (mk3 s (-ε) t)) - w x / 6)) +
        (((-(1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t ε)) - w x / 6) +
         ((-(-1 : ℝ) : ℂ) * (∫ s in (-ε)..ε, ∫ t in (-ε)..ε, F 2 (mk3 s t (-ε))) - w x / 6))‖
        ≤ (Bface + Bface) + (Bface + Bface) + (Bface + Bface) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add he2p he2m)))
          refine (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add he0p he0m))
            ((norm_add_le _ _).trans (add_le_add he1p he1m)))
      _ = 6 * Bface := by ring
  have h6B_lt : 6 * Bface < η := by
    have hB_eq : 6 * Bface = η / 4 + ε * (24 * Bw * (k ^ 2 / (2 * Real.pi)) * ε + 24 * Bpd / (4 * Real.pi)) := by
      simp only [Bface]; field_simp [hε_pos.ne', Real.pi_ne_zero]; ring
    have hinner_le : 24 * Bw * (k ^ 2 / (2 * Real.pi)) * ε + 24 * Bpd / (4 * Real.pi) ≤ Ctot := by
      have hterm1 : 24 * Bw * (k ^ 2 / (2 * Real.pi)) * ε ≤ 24 * Bw * (k ^ 2 / (2 * Real.pi)) * r₀ :=
        mul_le_mul_of_nonneg_left hε_lt_r₀.le (by positivity)
      simp only [Ctot]; linarith
    have hmul_le : ε * (24 * Bw * (k ^ 2 / (2 * Real.pi)) * ε + 24 * Bpd / (4 * Real.pi)) ≤ η / 4 :=
      (mul_le_mul_of_nonneg_left hinner_le hε_pos.le).trans hε_η
    linarith
  exact lt_of_le_of_lt hnorm_tot h6B_lt

/-! ### Explicit `C²` quintic cutoff `quintic` and exterior volume potential representation -/

private noncomputable def quintic (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else if t < 1 then 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5 else 0

private noncomputable def quintic' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4 else 0

private noncomputable def quintic'' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then -60 * t + 180 * t ^ 2 - 120 * t ^ 3 else 0

private lemma hasDerivAt_quintic (t : ℝ) : HasDerivAt quintic (quintic' t) t := by
  by_cases ht0 : t < 0
  · have hev : quintic =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      simp [quintic, (Set.mem_Iio.mp hs).le]
    have hq : quintic' t = 0 := by simp [quintic', ht0.le]
    rw [hq]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · push Not at ht0
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · -- Glue point t = 0: |quintic h - 1| ≤ 31 |h|³ for |h| < 1
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hq0 : quintic 0 = 1 := by simp [quintic]
      have hq'0 : quintic' 0 = 0 := by simp [quintic']
      rw [hq0, hq'0]
      refine squeeze_zero_norm' (a := fun h : ℝ => 31 * h ^ 2) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with h hh
        have hlt : |h| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hh
        by_cases hle : h ≤ 0
        · simp [quintic, hle]; positivity
        · push Not at hle
          have h1 : h < 1 := (abs_lt.mp hlt).2
          simp only [zero_add, quintic, not_le.mpr hle, ↓reduceIte, h1, Real.norm_eq_abs, smul_eq_mul]
          have halg : h⁻¹ * (1 - 10 * h ^ 3 + 15 * h ^ 4 - 6 * h ^ 5 - 1) = h ^ 2 * (-10 + 15 * h - 6 * h ^ 2) := by
            field_simp [hle.ne']; ring
          rw [halg, abs_mul, abs_of_nonneg (sq_nonneg h)]
          have hb : |-10 + 15 * h - 6 * h ^ 2| ≤ 31 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]
          nlinarith [sq_nonneg h]
      · have hcont : Continuous (fun h : ℝ => 31 * h ^ 2) := by fun_prop
        have : Tendsto (fun h : ℝ => 31 * h ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using hcont.tendsto (0 : ℝ)
        exact this.mono_left nhdsWithin_le_nhds
    · by_cases ht1 : t < 1
      · have hev : quintic =ᶠ[𝓝 t] fun s => 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 := by
          filter_upwards [Ioo_mem_nhds ht0' ht1] with s hs
          simp [quintic, not_le.mpr hs.1, hs.2]
        have hq : quintic' t = -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4 := by
          simp [quintic', not_le.mpr ht0', ht1]
        rw [hq]
        have hd : HasDerivAt (fun s : ℝ => 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5)
            (-30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4) t := by
          have h3 := (hasDerivAt_pow 3 t).const_mul (10 : ℝ)
          have h4 := (hasDerivAt_pow 4 t).const_mul (15 : ℝ)
          have h5 := (hasDerivAt_pow 5 t).const_mul (6 : ℝ)
          exact ((((hasDerivAt_const t (1 : ℝ)).sub h3).add h4).sub h5).congr_deriv (by ring)
        exact hd.congr_of_eventuallyEq hev
      · push Not at ht1
        rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · -- Glue point t = 1: quintic (1 + h) = (-h)³ (10 + 15 h + 6 h²) for -1 < h < 0
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have hq1 : quintic 1 = 0 := by simp [quintic]
          have hq'1 : quintic' 1 = 0 := by simp [quintic']
          rw [hq1, hq'1]
          refine squeeze_zero_norm' (a := fun h : ℝ => 31 * h ^ 2) ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with h hh
            have hlt : |h| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hh
            by_cases hge : 0 ≤ h
            · simp [quintic, show ¬ (1 + h ≤ 0) by linarith, show ¬ (1 + h < 1) by linarith]; positivity
            · push Not at hge
              have hpos : 0 < 1 + h := by linarith [(abs_lt.mp hlt).1]
              have hlt1 : 1 + h < 1 := by linarith
              simp only [quintic, not_le.mpr hpos, ↓reduceIte, hlt1, sub_zero, Real.norm_eq_abs, smul_eq_mul]
              have halg : h⁻¹ * (1 - 10 * (1 + h) ^ 3 + 15 * (1 + h) ^ 4 - 6 * (1 + h) ^ 5) =
                  h ^ 2 * (-10 - 15 * h - 6 * h ^ 2) := by
                field_simp [hge.ne]; ring
              rw [halg, abs_mul, abs_of_nonneg (sq_nonneg h)]
              have hb : |-10 - 15 * h - 6 * h ^ 2| ≤ 31 := by
                rw [abs_le]; constructor <;> nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
              nlinarith [sq_nonneg h]
          · have hcont : Continuous (fun h : ℝ => 31 * h ^ 2) := by fun_prop
            have : Tendsto (fun h : ℝ => 31 * h ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
              simpa using hcont.tendsto (0 : ℝ)
            exact this.mono_left nhdsWithin_le_nhds
        · have hev : quintic =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds ht1'] with s hs
            have hs' : 1 < s := Set.mem_Ioi.mp hs
            simp [quintic, show ¬ (s ≤ 0) by linarith, show ¬ (s < 1) by linarith]
          have hq : quintic' t = 0 := by
            simp [quintic', show ¬ (t ≤ 0) by linarith, show ¬ (t < 1) by linarith]
          rw [hq]
          exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_quintic' (t : ℝ) : HasDerivAt quintic' (quintic'' t) t := by
  by_cases ht0 : t < 0
  · have hev : quintic' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs; simp [quintic', (Set.mem_Iio.mp hs).le]
    have hq : quintic'' t = 0 := by simp [quintic'', ht0.le]
    rw [hq]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · push Not at ht0
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 : quintic' 0 = 0 := by simp [quintic']
      have h2 : quintic'' 0 = 0 := by simp [quintic'']
      rw [h1, h2]
      refine squeeze_zero_norm' (a := fun h : ℝ => 120 * |h|) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with h hh
        have hlt : |h| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hh
        by_cases hle : h ≤ 0
        · simp [quintic', hle]
        · push Not at hle
          have h1' : h < 1 := (abs_lt.mp hlt).2
          simp only [zero_add, quintic', not_le.mpr hle, ↓reduceIte, h1', sub_zero, Real.norm_eq_abs, smul_eq_mul]
          have halg : h⁻¹ * (-30 * h ^ 2 + 60 * h ^ 3 - 30 * h ^ 4) = h * (-30 + 60 * h - 30 * h ^ 2) := by
            field_simp [hle.ne']
          rw [halg, abs_mul]
          have hb : |-30 + 60 * h - 30 * h ^ 2| ≤ 120 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]
          nlinarith [abs_nonneg h]
      · have hcont : Continuous (fun h : ℝ => 120 * |h|) := by fun_prop
        have : Tendsto (fun h : ℝ => 120 * |h|) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using hcont.tendsto (0 : ℝ)
        exact this.mono_left nhdsWithin_le_nhds
    · by_cases ht1 : t < 1
      · have hev : quintic' =ᶠ[𝓝 t] fun s => -30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4 := by
          filter_upwards [Ioo_mem_nhds ht0' ht1] with s hs; simp [quintic', not_le.mpr hs.1, hs.2]
        have hq : quintic'' t = -60 * t + 180 * t ^ 2 - 120 * t ^ 3 := by
          simp [quintic'', not_le.mpr ht0', ht1]
        rw [hq]
        have hd : HasDerivAt (fun s : ℝ => -30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4)
            (-60 * t + 180 * t ^ 2 - 120 * t ^ 3) t := by
          have h2 := (hasDerivAt_pow 2 t).const_mul (-30 : ℝ)
          have h3 := (hasDerivAt_pow 3 t).const_mul (60 : ℝ)
          have h4 := (hasDerivAt_pow 4 t).const_mul (30 : ℝ)
          exact ((h2.add h3).sub h4).congr_deriv (by ring)
        exact hd.congr_of_eventuallyEq hev
      · push Not at ht1
        rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · rw [hasDerivAt_iff_tendsto_slope_zero]
          have h1 : quintic' 1 = 0 := by simp [quintic']
          have h2 : quintic'' 1 = 0 := by simp [quintic'']
          rw [h1, h2]
          refine squeeze_zero_norm' (a := fun h : ℝ => 120 * |h|) ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with h hh
            have hlt : |h| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hh
            by_cases hge : 0 ≤ h
            · simp [quintic', show ¬ (1 + h ≤ 0) by linarith, show ¬ (1 + h < 1) by linarith]
            · push Not at hge
              have hpos : 0 < 1 + h := by linarith [(abs_lt.mp hlt).1]
              have hlt1 : 1 + h < 1 := by linarith
              simp only [quintic', not_le.mpr hpos, ↓reduceIte, hlt1, sub_zero, Real.norm_eq_abs, smul_eq_mul]
              have halg : h⁻¹ * (-30 * (1 + h) ^ 2 + 60 * (1 + h) ^ 3 - 30 * (1 + h) ^ 4) =
                  h * (-30 - 60 * h - 30 * h ^ 2) := by
                field_simp [hge.ne]; ring
              rw [halg, abs_mul]
              have hb : |-30 - 60 * h - 30 * h ^ 2| ≤ 120 := by
                rw [abs_le]; constructor <;> nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
              nlinarith [abs_nonneg h]
          · have hcont : Continuous (fun h : ℝ => 120 * |h|) := by fun_prop
            have : Tendsto (fun h : ℝ => 120 * |h|) (𝓝 (0 : ℝ)) (𝓝 0) := by
              simpa using hcont.tendsto (0 : ℝ)
            exact this.mono_left nhdsWithin_le_nhds
        · have hev : quintic' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds ht1'] with s hs
            have hs' : 1 < s := Set.mem_Ioi.mp hs
            simp [quintic', show ¬ (s ≤ 0) by linarith, show ¬ (s < 1) by linarith]
          have hq : quintic'' t = 0 := by
            simp [quintic'', show ¬ (t ≤ 0) by linarith, show ¬ (t < 1) by linarith]
          rw [hq]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_quintic'' : Continuous quintic'' := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases ht0 : t < 0
  · exact (continuousAt_const (y := (0 : ℝ))).congr (by filter_upwards [Iio_mem_nhds ht0] with s hs; simp [quintic'', (Set.mem_Iio.mp hs).le])
  · push Not at ht0
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / 400), lt_min one_pos (by positivity), fun s hs => ?_⟩
      have hlt1 : |s| < 1 := lt_of_lt_of_le (by simpa [dist_zero_right] using hs) (min_le_left _ _)
      have hltε : |s| < ε / 400 := lt_of_lt_of_le (by simpa [dist_zero_right] using hs) (min_le_right _ _)
      have h0 : quintic'' 0 = 0 := by simp [quintic'']
      rw [h0, Real.dist_eq, sub_zero]
      by_cases hs0 : s ≤ 0
      · simp [quintic'', hs0, hε]
      · push Not at hs0
        have hs1 : s < 1 := (abs_lt.mp hlt1).2
        simp only [quintic'', not_le.mpr hs0, ↓reduceIte, hs1]
        have hfac : -60 * s + 180 * s ^ 2 - 120 * s ^ 3 = s * (-60 + 180 * s - 120 * s ^ 2) := by ring
        rw [hfac, abs_mul]
        have hb : |-60 + 180 * s - 120 * s ^ 2| ≤ 360 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
        nlinarith [abs_nonneg s]
    · by_cases ht1 : t < 1
      · have hev : quintic'' =ᶠ[𝓝 t] fun s => -60 * s + 180 * s ^ 2 - 120 * s ^ 3 := by
          filter_upwards [Ioo_mem_nhds ht0' ht1] with s hs; simp [quintic'', not_le.mpr hs.1, hs.2]
        exact ((by fun_prop : Continuous fun s : ℝ => -60 * s + 180 * s ^ 2 - 120 * s ^ 3).continuousAt).congr hev.symm
      · push Not at ht1
        rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · rw [Metric.continuousAt_iff]
          intro ε hε
          refine ⟨min 1 (ε / 400), lt_min one_pos (by positivity), fun s hs => ?_⟩
          have hlt1 : |s - 1| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hs) (min_le_left _ _)
          have hltε : |s - 1| < ε / 400 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hs) (min_le_right _ _)
          have h1 : quintic'' 1 = 0 := by simp [quintic'']
          rw [h1, Real.dist_eq, sub_zero]
          by_cases hs1 : 1 ≤ s
          · simp [quintic'', show ¬ (s ≤ 0) by linarith, show ¬ (s < 1) by linarith, hε]
          · push Not at hs1
            have hs0 : 0 < s := by linarith [(abs_lt.mp hlt1).1]
            simp only [quintic'', not_le.mpr hs0, ↓reduceIte, hs1]
            have hfac : -60 * s + 180 * s ^ 2 - 120 * s ^ 3 = (s - 1) * (-60 * s * (2 * s - 1)) := by ring
            rw [hfac, abs_mul]
            have hb : |-60 * s * (2 * s - 1)| ≤ 360 := by
              rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
            nlinarith [abs_nonneg (s - 1)]
        · exact (continuousAt_const (y := (0 : ℝ))).congr (by
            filter_upwards [Ioi_mem_nhds ht1'] with s hs
            have hs' : 1 < s := Set.mem_Ioi.mp hs
            simp [quintic'', show ¬ (s ≤ 0) by linarith, show ¬ (s < 1) by linarith])

private lemma contDiff_quintic : ContDiff ℝ 2 quintic := by
  have h1 : ContDiff ℝ 1 quintic' :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hasDerivAt_quintic' t).differentiableAt,
      by rw [show deriv quintic' = quintic'' by funext t; exact (hasDerivAt_quintic' t).deriv]; exact continuous_quintic''⟩
  exact (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun t => (hasDerivAt_quintic t).differentiableAt,
    by simp, by rw [show deriv quintic = quintic' by funext t; exact (hasDerivAt_quintic t).deriv]; exact h1⟩

private lemma abs_quintic'_le (t : ℝ) : |quintic' t| ≤ 30 := by
  unfold quintic'
  split_ifs with h1 h2
  · norm_num
  · have hpos : 0 < t := lt_of_not_ge h1
    have hfac : -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4 = -30 * (t * (1 - t)) ^ 2 := by ring
    rw [hfac, abs_le]
    have h01 : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hsq : (t * (1 - t)) ^ 2 ≤ 1 := by nlinarith
    constructor <;> nlinarith [sq_nonneg (t * (1 - t))]
  · norm_num

private lemma contDiff_radial_quintic {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ 2 (fun y : E3 => quintic (‖y‖ - M)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ < M / 2
  · have hopen : {p : E3 | ‖p‖ < M / 2} ∈ 𝓝 y := (isOpen_lt continuous_norm continuous_const).mem_nhds hy
    have heq : (fun p : E3 => quintic (‖p‖ - M)) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [hopen] with p hp
      have hp' : ‖p‖ < M / 2 := hp
      simp [quintic, show ‖p‖ - M ≤ 0 by linarith]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · push Not at hy
    have hne : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy; linarith
    have hn : ContDiffAt ℝ 2 (fun p : E3 => ‖p‖ - M) y :=
      ((contDiffAt_norm_ne_zero hne).of_le (WithTop.coe_le_coe.mpr le_top)).sub contDiffAt_const
    exact contDiff_quintic.contDiffAt.comp y hn

private lemma pd_radial_quintic {M : ℝ} (hM : 0 < M) {y : E3} (hy : y ≠ 0) (i : Fin 3) :
    pd i (fun p : E3 => (quintic (‖p‖ - M) : ℂ)) y =
      ((quintic' (‖y‖ - M) * (y i / ‖y‖) : ℝ) : ℂ) := by
  have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hline_n : HasDerivAt (fun t : ℝ => ‖y + t • EuclideanSpace.single i 1‖ - M) (y i / ‖y‖) (0 : ℝ) := by
    have hsq_eq : (fun t : ℝ => ‖y + t • EuclideanSpace.single i 1‖ ^ 2) =
        fun t => ‖y‖ ^ 2 + 2 * y i * t + t ^ 2 := by
      ext t; rw [norm_sq_eq, norm_sq_eq]; fin_cases i <;> simp <;> ring
    have hsq_d : HasDerivAt (fun t : ℝ => ‖y + t • EuclideanSpace.single i 1‖ ^ 2) (2 * y i) (0 : ℝ) := by
      rw [hsq_eq]
      exact (((hasDerivAt_const (0 : ℝ) (‖y‖ ^ 2)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * y i))).add
        (by simpa using hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by ring)
    have hne2 : ‖y + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hr_pos.ne'
    have hsqrt : HasDerivAt (fun t : ℝ => ‖y + t • EuclideanSpace.single i 1‖) (y i / ‖y‖) (0 : ℝ) := by
      have h0 := (Real.hasDerivAt_sqrt hne2).comp (0 : ℝ) hsq_d
      have h1 : HasDerivAt (fun t : ℝ => ‖y + t • EuclideanSpace.single i 1‖)
          (1 / (2 * Real.sqrt (‖y + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2)) * (2 * y i)) (0 : ℝ) := by
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h0
      refine h1.congr_deriv ?_
      simp only [zero_smul, add_zero, Real.sqrt_sq hr_pos.le]
      field_simp [hr_pos.ne']
    exact hsqrt.sub_const M
  have hq_d : HasDerivAt (fun t : ℝ => quintic (‖y + t • EuclideanSpace.single i 1‖ - M))
      (quintic' (‖y‖ - M) * (y i / ‖y‖)) (0 : ℝ) := by
    have h1 : HasDerivAt quintic (quintic' (‖y‖ - M)) (‖y + (0 : ℝ) • EuclideanSpace.single i 1‖ - M) := by
      simpa using hasDerivAt_quintic (‖y‖ - M)
    simpa only [Function.comp_def] using h1.comp (0 : ℝ) hline_n
  have hqC : HasDerivAt (fun t : ℝ => (quintic (‖y + t • EuclideanSpace.single i 1‖ - M) : ℂ))
      ((quintic' (‖y‖ - M) * (y i / ‖y‖) : ℝ) : ℂ) (0 : ℝ) := hq_d.ofReal_comp
  have hpd_d : HasDerivAt (fun t : ℝ => (quintic (‖y + t • EuclideanSpace.single i 1‖ - M) : ℂ))
      (pd i (fun p : E3 => (quintic (‖p‖ - M) : ℂ)) y) (0 : ℝ) := by
    have hcdC : ContDiff ℝ 2 (fun p : E3 => (quintic (‖p‖ - M) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_radial_quintic hM)
    have hfd0 : HasFDerivAt (fun p : E3 => (quintic (‖p‖ - M) : ℂ))
        (fderiv ℝ (fun p : E3 => (quintic (‖p‖ - M) : ℂ)) y) y :=
      (hcdC.differentiable (by norm_num) y).hasFDerivAt
    have hfd : HasFDerivAt (fun p : E3 => (quintic (‖p‖ - M) : ℂ))
        (fderiv ℝ (fun p : E3 => (quintic (‖p‖ - M) : ℂ)) y) (y + (0 : ℝ) • EuclideanSpace.single i 1) := by
      rw [zero_smul, add_zero]; exact hfd0
    have h2 : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add y
    exact hfd.comp_hasDerivAt (0 : ℝ) h2
  exact hpd_d.unique hqC

private lemma laplacian_radial_quintic {M : ℝ} (hM : 0 < M) {y : E3} (hy : y ≠ 0) :
    Δ (fun p : E3 => (quintic (‖p‖ - M) : ℂ)) y =
      ((quintic'' (‖y‖ - M) + 2 / ‖y‖ * quintic' (‖y‖ - M) : ℝ) : ℂ) := by
  have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hcdC : ContDiffAt ℝ 2 (fun p : E3 => (quintic (‖p‖ - M) : ℂ)) y :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_radial_quintic hM)).contDiffAt
  rw [laplacian_eq_sum_pd hcdC]
  have h2nd : ∀ i : Fin 3, pd i (pd i (fun p : E3 => (quintic (‖p‖ - M) : ℂ))) y =
      ((quintic'' (‖y‖ - M) * (y i / ‖y‖) ^ 2 + quintic' (‖y‖ - M) * (1 / ‖y‖ - (y i) ^ 2 / ‖y‖ ^ 3) : ℝ) : ℂ) := by
    intro i
    let G : E3 → ℝ := fun p => quintic' (‖p‖ - M) * (p i / ‖p‖)
    have hev : pd i (fun p : E3 => (quintic (‖p‖ - M) : ℂ)) =ᶠ[𝓝 y] fun p => (G p : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hy] with p hp
      exact pd_radial_quintic hM hp i
    have hpd_eq : pd i (pd i (fun p : E3 => (quintic (‖p‖ - M) : ℂ))) y = pd i (fun p => (G p : ℂ)) y := by
      change (fderiv ℝ (pd i (fun p : E3 => (quintic (‖p‖ - M) : ℂ))) y) (EuclideanSpace.single i 1) = _
      rw [hev.fderiv_eq]; rfl
    rw [hpd_eq]
    have hline_n : HasDerivAt (fun t : ℝ => ‖y + t • EuclideanSpace.single i 1‖) (y i / ‖y‖) (0 : ℝ) := by
      have hsq_eq : (fun t : ℝ => ‖y + t • EuclideanSpace.single i 1‖ ^ 2) =
          fun t => ‖y‖ ^ 2 + 2 * y i * t + t ^ 2 := by
        ext t; rw [norm_sq_eq, norm_sq_eq]; fin_cases i <;> simp <;> ring
      have hsq_d : HasDerivAt (fun t : ℝ => ‖y + t • EuclideanSpace.single i 1‖ ^ 2) (2 * y i) (0 : ℝ) := by
        rw [hsq_eq]
        exact (((hasDerivAt_const (0 : ℝ) (‖y‖ ^ 2)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * y i))).add
          (by simpa using hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by ring)
      have hne2 : ‖y + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hr_pos.ne'
      have hsqrt : HasDerivAt (fun t : ℝ => ‖y + t • EuclideanSpace.single i 1‖)
          (1 / (2 * Real.sqrt (‖y + (0 : ℝ) • EuclideanSpace.single i 1‖ ^ 2)) * (2 * y i)) (0 : ℝ) := by
        have h0 := (Real.hasDerivAt_sqrt hne2).comp (0 : ℝ) hsq_d
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h0
      refine hsqrt.congr_deriv ?_
      simp only [zero_smul, add_zero, Real.sqrt_sq hr_pos.le]
      field_simp [hr_pos.ne']
    have hline_q : HasDerivAt (fun t : ℝ => (y + t • (EuclideanSpace.single i (1 : ℝ) : E3)) i) (1 : ℝ) (0 : ℝ) := by
      have hfun : (fun t : ℝ => (y + t • (EuclideanSpace.single i (1 : ℝ) : E3)) i) = fun t => y i + t := by ext t; simp
      rw [hfun]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (y i)
    have hq'_d : HasDerivAt (fun t : ℝ => quintic' (‖y + t • EuclideanSpace.single i 1‖ - M))
        (quintic'' (‖y‖ - M) * (y i / ‖y‖)) (0 : ℝ) := by
      have h1 : HasDerivAt quintic' (quintic'' (‖y‖ - M)) (‖y + (0 : ℝ) • EuclideanSpace.single i 1‖ - M) := by
        simpa using hasDerivAt_quintic' (‖y‖ - M)
      simpa only [Function.comp_def] using h1.comp (0 : ℝ) (hline_n.sub_const M)
    have hdiv_d := hline_q.div hline_n (by simpa using hr_pos.ne')
    have hG_d : HasDerivAt (fun t : ℝ => G (y + t • (EuclideanSpace.single i (1 : ℝ) : E3))) _ (0 : ℝ) :=
      (hq'_d.mul hdiv_d).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [G])
    have hGC := hG_d.ofReal_comp
    have hG_diff : DifferentiableAt ℝ (fun p => (G p : ℂ)) y :=
      ((contDiffAt_pd hcdC i).differentiableAt (by norm_num)).congr_of_eventuallyEq hev.symm
    have hpd_d : HasDerivAt (fun t : ℝ => (G (y + t • EuclideanSpace.single i 1) : ℂ))
        (pd i (fun p => (G p : ℂ)) y) (0 : ℝ) := by
      have hfd : HasFDerivAt (fun p => (G p : ℂ)) (fderiv ℝ (fun p => (G p : ℂ)) y)
          (y + (0 : ℝ) • EuclideanSpace.single i 1) := by rw [zero_smul, add_zero]; exact hG_diff.hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add y
      exact hfd.comp_hasDerivAt (0 : ℝ) h2
    rw [hpd_d.unique hGC]
    congr 1
    simp only [Pi.div_apply, zero_smul, add_zero]
    field_simp [hr_pos.ne']
  rw [h2nd 0, h2nd 1, h2nd 2]
  norm_cast
  have hsq : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = ‖y‖ ^ 2 := (norm_sq_eq y).symm
  have hy2 : (y 2) ^ 2 = ‖y‖ ^ 2 - (y 0) ^ 2 - (y 1) ^ 2 := by linarith
  field_simp [hr_pos.ne']
  rw [hy2]; ring

private lemma laplacian_mul_two {f g : E3 → ℂ} {y : E3}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    Δ (fun p => f p * g p) y = Δ f y * g y +
      2 * (pd 0 f y * pd 0 g y + pd 1 f y * pd 1 g y + pd 2 f y * pd 2 g y) + f y * Δ g y := by
  have hfg : ContDiff ℝ 2 (fun p => f p * g p) := hf.mul hg
  rw [laplacian_eq_sum_pd hfg.contDiffAt, laplacian_eq_sum_pd hf.contDiffAt, laplacian_eq_sum_pd hg.contDiffAt]
  have h2 : ∀ i : Fin 3, pd i (pd i (fun p => f p * g p)) y =
      pd i (pd i f) y * g y + 2 * pd i f y * pd i g y + f y * pd i (pd i g) y := by
    intro i
    have h1 : pd i (fun p => f p * g p) =ᶠ[𝓝 y] fun p => pd i f p * g p + f p * pd i g p :=
      Eventually.of_forall fun p =>
        pd_mul (hf.differentiable (by norm_num) p) (hg.differentiable (by norm_num) p) i
    change (fderiv ℝ (pd i (fun p => f p * g p)) y) (EuclideanSpace.single i 1) = _
    rw [h1.fderiv_eq]
    have ha := pd_add
      (f := fun p => pd i f p * g p) (g := fun p => f p * pd i g p)
      (((contDiffAt_pd hf.contDiffAt i).differentiableAt (by norm_num)).mul (hg.differentiable (by norm_num) y))
      ((hf.differentiable (by norm_num) y).mul ((contDiffAt_pd hg.contDiffAt i).differentiableAt (by norm_num))) i
    have hm1 := pd_mul ((contDiffAt_pd hf.contDiffAt i).differentiableAt (by norm_num)) (hg.differentiable (by norm_num) y) i
    have hm2 := pd_mul (hf.differentiable (by norm_num) y) ((contDiffAt_pd hg.contDiffAt i).differentiableAt (by norm_num)) i
    change pd i (fun p => pd i f p * g p + f p * pd i g p) y = _
    rw [ha, hm1, hm2]; ring
  rw [h2 0, h2 1, h2 2]; ring

private lemma exterior_ibp_est {k M δ_rad r : ℝ} (hk : 0 < k) (hr_pos : 0 < r) (hδ_pos : 0 < δ_rad)
    {x : E3} (h2x : 2 * ‖x‖ ≤ r) {v : E3 → ℂ} (θ φ : ℝ)
    (hrad : r * ‖radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)‖ < δ_rad) :
    ‖(quintic' (r - M) : ℂ) * ((r : ℂ) ^ 2) *
      (helmPhiRad k (r • sphereDir θ φ - x) *
        (radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)) -
      (fderiv ℝ (helmPhiRad k) (r • sphereDir θ φ - x) (sphereDir θ φ) -
        Complex.I * (k : ℂ) * helmPhiRad k (r • sphereDir θ φ - x)) * v (r • sphereDir θ φ))‖ ≤
    (30 * δ_rad / (2 * Real.pi)) + (30 * (2 * k * ‖x‖ + 1) / Real.pi) * ‖v (r • sphereDir θ φ)‖ := by
  let dir := sphereDir θ φ
  let p := r • dir - x
  have hω_norm : ‖dir‖ = 1 := norm_sphereDir θ φ
  have hp_ge : r / 2 ≤ ‖p‖ := by
    have h1 : ‖r • dir‖ - ‖x‖ ≤ ‖r • dir - x‖ := norm_sub_norm_le _ _
    rw [norm_smul_sphereDir hr_pos.le] at h1
    linarith
  have hp_pos : 0 < ‖p‖ := lt_of_lt_of_le (by positivity) hp_ge
  have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
  have hq_le : ‖(quintic' (r - M) : ℂ) * (r : ℂ) ^ 2‖ ≤ 30 * r ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_right (abs_quintic'_le (r - M)) (sq_nonneg r)
  have hphi_le : ‖helmPhiRad k p‖ ≤ 1 / (2 * Real.pi * r) := by
    rw [norm_helmPhiRad hp_ne]
    have h1 : 2 * Real.pi * r ≤ 4 * Real.pi * ‖p‖ := by nlinarith [Real.pi_pos]
    exact one_div_le_one_div_of_le (by positivity) h1
  have hrad_le : ‖radDeriv v (r • dir) - Complex.I * (k : ℂ) * v (r • dir)‖ ≤ δ_rad / r := by
    rw [le_div_iff₀ hr_pos, mul_comm]; exact hrad.le
  have hterm1 : ‖helmPhiRad k p * (radDeriv v (r • dir) - Complex.I * (k : ℂ) * v (r • dir))‖ ≤
      δ_rad / (2 * Real.pi * r ^ 2) := by
    rw [norm_mul]
    calc ‖helmPhiRad k p‖ * ‖radDeriv v (r • dir) - Complex.I * (k : ℂ) * v (r • dir)‖
        ≤ (1 / (2 * Real.pi * r)) * (δ_rad / r) :=
          mul_le_mul hphi_le hrad_le (norm_nonneg _) (by positivity)
      _ = δ_rad / (2 * Real.pi * r ^ 2) := by ring
  have hdphi_eq : fderiv ℝ (helmPhiRad k) p dir - Complex.I * (k : ℂ) * helmPhiRad k p =
      (Complex.I * (k : ℂ) * (((inner ℝ p dir / ‖p‖ - 1 : ℝ) : ℂ)) -
        (((inner ℝ p dir / ‖p‖ ^ 2 : ℝ) : ℂ))) * helmPhiRad k p := by
    rw [fderiv_apply_eq_sum_pd, pd_helmPhiRad hp_ne 0, pd_helmPhiRad hp_ne 1, pd_helmPhiRad hp_ne 2,
        helmPhiRad_eq_exp]
    have hinner : (dir 0 : ℂ) * (p 0 : ℂ) + (dir 1 : ℂ) * (p 1 : ℂ) + (dir 2 : ℂ) * (p 2 : ℂ) =
        (inner ℝ p dir : ℂ) := by
      have hR : inner ℝ p dir = p 0 * dir 0 + p 1 * dir 1 + p 2 * dir 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [mul_comm]
      rw [hR]; push_cast; ring
    have hpC : (‖p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    rw [← hinner]
    field_simp [hpC, hpiC]
    ring
  have hcoeff_le : ‖fderiv ℝ (helmPhiRad k) p dir - Complex.I * (k : ℂ) * helmPhiRad k p‖ ≤
      (2 * k * ‖x‖ + 1) / (Real.pi * r ^ 2) := by
    rw [hdphi_eq, norm_mul]
    have hinner_diff : |inner ℝ p dir - ‖p‖| ≤ 2 * ‖x‖ := by
      have hip : inner ℝ p dir = r - inner ℝ x dir := by
        simp only [p, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hω_norm, conj_trivial]
        ring
      have h1 : |inner ℝ x dir| ≤ ‖x‖ := by
        have := abs_real_inner_le_norm x dir; rwa [hω_norm, mul_one] at this
      have h2 : |r - ‖p‖| ≤ ‖x‖ := by
        have hlo : r - ‖x‖ ≤ ‖p‖ := by
          have := norm_sub_norm_le (r • dir) x; rwa [norm_smul_sphereDir hr_pos.le] at this
        have hhi : ‖p‖ ≤ r + ‖x‖ := by
          have := norm_sub_le (r • dir) x; rwa [norm_smul_sphereDir hr_pos.le] at this
        rw [abs_le]; constructor <;> linarith
      rw [hip]
      have heq : r - inner ℝ x dir - ‖p‖ = (r - ‖p‖) + (-inner ℝ x dir) := by ring
      rw [heq]
      calc |(r - ‖p‖) + (-inner ℝ x dir)| ≤ |r - ‖p‖| + |-inner ℝ x dir| := abs_add_le _ _
        _ = |r - ‖p‖| + |inner ℝ x dir| := by rw [abs_neg]
        _ ≤ ‖x‖ + ‖x‖ := add_le_add h2 h1
        _ = 2 * ‖x‖ := by ring
    have hinner_le : |inner ℝ p dir| ≤ ‖p‖ := by
      have := abs_real_inner_le_norm p dir; rwa [hω_norm, mul_one] at this
    have ha : ‖Complex.I * (k : ℂ) * (((inner ℝ p dir / ‖p‖ - 1 : ℝ) : ℂ))‖ ≤ 2 * k * ‖x‖ / ‖p‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk]
      have hsub : inner ℝ p dir / ‖p‖ - 1 = (inner ℝ p dir - ‖p‖) / ‖p‖ := by field_simp [hp_pos.ne']
      rw [hsub, abs_div, abs_of_pos hp_pos]
      calc k * (|inner ℝ p dir - ‖p‖| / ‖p‖) ≤ k * (2 * ‖x‖ / ‖p‖) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hinner_diff hp_pos.le) hk.le
        _ = 2 * k * ‖x‖ / ‖p‖ := by ring
    have hb : ‖(((inner ℝ p dir / ‖p‖ ^ 2 : ℝ) : ℂ))‖ ≤ 1 / ‖p‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hp_pos)]
      calc |inner ℝ p dir| / ‖p‖ ^ 2 ≤ ‖p‖ / ‖p‖ ^ 2 := div_le_div_of_nonneg_right hinner_le (sq_nonneg _)
        _ = 1 / ‖p‖ := by field_simp [hp_pos.ne']
    have hsum : ‖Complex.I * (k : ℂ) * (((inner ℝ p dir / ‖p‖ - 1 : ℝ) : ℂ)) -
        (((inner ℝ p dir / ‖p‖ ^ 2 : ℝ) : ℂ))‖ ≤ (2 * k * ‖x‖ + 1) / ‖p‖ := by
      calc _ ≤ ‖Complex.I * (k : ℂ) * (((inner ℝ p dir / ‖p‖ - 1 : ℝ) : ℂ))‖ +
               ‖(((inner ℝ p dir / ‖p‖ ^ 2 : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ ≤ 2 * k * ‖x‖ / ‖p‖ + 1 / ‖p‖ := add_le_add ha hb
        _ = (2 * k * ‖x‖ + 1) / ‖p‖ := by ring
    rw [norm_helmPhiRad hp_ne]
    calc _ ≤ ((2 * k * ‖x‖ + 1) / ‖p‖) * (1 / (4 * Real.pi * ‖p‖)) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = (2 * k * ‖x‖ + 1) / (4 * Real.pi * ‖p‖ ^ 2) := by ring
      _ ≤ (2 * k * ‖x‖ + 1) / (Real.pi * r ^ 2) := by
        have hnum_nn : 0 ≤ 2 * k * ‖x‖ + 1 := by positivity
        have hden_pos : 0 < Real.pi * r ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hr_pos)
        have hsq : (r / 2) ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (by linarith) hp_ge 2
        have hden_le : Real.pi * r ^ 2 ≤ 4 * Real.pi * ‖p‖ ^ 2 := by nlinarith [Real.pi_pos]
        exact div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
  have hterm2 : ‖(fderiv ℝ (helmPhiRad k) p dir - Complex.I * (k : ℂ) * helmPhiRad k p) * v (r • dir)‖ ≤
      ((2 * k * ‖x‖ + 1) / (Real.pi * r ^ 2)) * ‖v (r • dir)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
  rw [norm_mul]
  have hcomb : ‖helmPhiRad k p * (radDeriv v (r • dir) - Complex.I * (k : ℂ) * v (r • dir)) -
      (fderiv ℝ (helmPhiRad k) p dir - Complex.I * (k : ℂ) * helmPhiRad k p) * v (r • dir)‖ ≤
      δ_rad / (2 * Real.pi * r ^ 2) + ((2 * k * ‖x‖ + 1) / (Real.pi * r ^ 2)) * ‖v (r • dir)‖ :=
    (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
  have hmul : ‖(quintic' (r - M) : ℂ) * (r : ℂ) ^ 2‖ *
      ‖helmPhiRad k p * (radDeriv v (r • dir) - Complex.I * (k : ℂ) * v (r • dir)) -
        (fderiv ℝ (helmPhiRad k) p dir - Complex.I * (k : ℂ) * helmPhiRad k p) * v (r • dir)‖ ≤
      (30 * r ^ 2) * (δ_rad / (2 * Real.pi * r ^ 2) + ((2 * k * ‖x‖ + 1) / (Real.pi * r ^ 2)) * ‖v (r • dir)‖) :=
    mul_le_mul hq_le hcomb (norm_nonneg _) (by positivity)
  have heq : (30 * r ^ 2) * (δ_rad / (2 * Real.pi * r ^ 2) + ((2 * k * ‖x‖ + 1) / (Real.pi * r ^ 2)) * ‖v (r • dir)‖) =
      (30 * δ_rad / (2 * Real.pi)) + (30 * (2 * k * ‖x‖ + 1) / Real.pi) * ‖v (r • dir)‖ := by
    field_simp [hr_pos.ne', Real.pi_ne_zero]
  exact hmul.trans_eq heq

private lemma exterior_shell_norm_bound {R R₀ C_L2 M A_rad B_rad : ℝ}
    {v h_sh : E3 → ℂ} {g_ibp : ℝ → ℝ → ℝ → ℂ}
    (hR₀_R : R < R₀) (hC_L2_nn : 0 ≤ C_L2) (hM_pos : 0 < M) (hR₀_M : R₀ ≤ M)
    (hB_nn : 0 ≤ B_rad)
    (hv_cd : ∀ x : E3, R < ‖x‖ → ContDiffAt ℝ 2 v x)
    (hL2 : ∀ r : ℝ, R₀ ≤ r → r ^ 2 * sphIntR r (fun p => ‖v p‖ ^ 2) ≤ C_L2)
    (h1d_ibp : ∀ θ φ : ℝ,
      (∫ r in M..(M + 1), h_sh (r • sphereDir θ φ) * ((r ^ 2 : ℝ) : ℂ)) =
        ∫ r in M..(M + 1), g_ibp r θ φ)
    (hibp_est : ∀ r ∈ Set.Icc M (M + 1), ∀ θ φ : ℝ,
      ‖g_ibp r θ φ‖ ≤ A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) :
    ‖∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
      (∫ r in M..(M + 1), h_sh (r • sphereDir θ φ) * ((r ^ 2 : ℝ) : ℂ)) * (Real.sin θ : ℂ)‖ ≤
    4 * Real.pi * A_rad + B_rad * (Real.sqrt (4 * Real.pi * C_L2) / M) := by
  have hL1_bound : ∀ r ∈ Set.Icc M (M + 1),
      sphIntR r (fun y => ‖v y‖) ≤ Real.sqrt (4 * Real.pi * C_L2) / M := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hM_pos hr.1
    have hL2_r : sphIntR r (fun y => ‖v y‖ ^ 2) ≤ C_L2 / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr_pos), mul_comm]
      exact hL2 r (by linarith [hr.1])
    have hcs : (sphIntR r (fun y => ‖v y‖)) ^ 2 ≤ (4 * Real.pi) * sphIntR r (fun y => ‖v y‖ ^ 2) := by
      have hc_v : Continuous (fun p : ℝ × ℝ => ‖v (r • sphereDir p.1 p.2)‖) :=
        continuous_norm.comp (continuous_iff_continuousAt.mpr fun p =>
          ContinuousAt.comp (g := v) (f := fun q : ℝ × ℝ => r • sphereDir q.1 q.2)
            ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; linarith [hr.1])).continuousAt)
            (continuous_r_smul_sphereDir r).continuousAt)
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (4 * Real.pi) - 2 * t * sphIntR r (fun y => ‖v y‖) +
          sphIntR r (fun y => ‖v y‖ ^ 2) := by
        intro t
        have hnn : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
            0 ≤ (t - ‖v (r • sphereDir θ φ)‖) ^ 2 * Real.sin θ := fun θ hθ _ _ =>
          mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
        have hint_nn : 0 ≤ sphIntR r (fun y => (t - ‖v y‖) ^ 2) := by
          unfold sphIntR
          refine intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ => ?_
          exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun φ hφ => hnn θ hθ φ hφ
        have hexpand : sphIntR r (fun y => (t - ‖v y‖) ^ 2) =
            t ^ 2 * (4 * Real.pi) - 2 * t * sphIntR r (fun y => ‖v y‖) + sphIntR r (fun y => ‖v y‖ ^ 2) := by
          have hc0 : Continuous (fun p : ℝ × ℝ => t ^ 2 * Real.sin p.1) :=
            continuous_const.mul (Real.continuous_sin.comp continuous_fst)
          have hc1 : Continuous (fun p : ℝ × ℝ => 2 * t * ‖v (r • sphereDir p.1 p.2)‖ * Real.sin p.1) :=
            ((continuous_const.mul hc_v).mul (Real.continuous_sin.comp continuous_fst))
          have hc2 : Continuous (fun p : ℝ × ℝ => ‖v (r • sphereDir p.1 p.2)‖ ^ 2 * Real.sin p.1) :=
            (hc_v.pow 2).mul (Real.continuous_sin.comp continuous_fst)
          have hinner : ∀ θ, (∫ φ in (-Real.pi)..Real.pi, (t - ‖v (r • sphereDir θ φ)‖) ^ 2 * Real.sin θ) =
              (∫ φ in (-Real.pi)..Real.pi, t ^ 2 * Real.sin θ) -
              (2 * t) * (∫ φ in (-Real.pi)..Real.pi, ‖v (r • sphereDir θ φ)‖ * Real.sin θ) +
              (∫ φ in (-Real.pi)..Real.pi, ‖v (r • sphereDir θ φ)‖ ^ 2 * Real.sin θ) := by
            intro θ
            have hpt : (fun φ => (t - ‖v (r • sphereDir θ φ)‖) ^ 2 * Real.sin θ) =
                fun φ => (t ^ 2 * Real.sin θ - 2 * t * ‖v (r • sphereDir θ φ)‖ * Real.sin θ) +
                  ‖v (r • sphereDir θ φ)‖ ^ 2 * Real.sin θ := by funext φ; ring
            have hi0 : IntervalIntegrable (fun _φ => t ^ 2 * Real.sin θ) volume (-Real.pi) Real.pi :=
              intervalIntegrable_const
            have hi1 : IntervalIntegrable (fun φ => 2 * t * ‖v (r • sphereDir θ φ)‖ * Real.sin θ)
                volume (-Real.pi) Real.pi :=
              (hc1.comp (f := fun φ : ℝ => (θ, φ)) (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
            have hi2 : IntervalIntegrable (fun φ => ‖v (r • sphereDir θ φ)‖ ^ 2 * Real.sin θ)
                volume (-Real.pi) Real.pi :=
              (hc2.comp (f := fun φ : ℝ => (θ, φ)) (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
            rw [hpt, intervalIntegral.integral_add (hi0.sub hi1) hi2, intervalIntegral.integral_sub hi0 hi1]
            have hpull : (∫ φ in (-Real.pi)..Real.pi, 2 * t * ‖v (r • sphereDir θ φ)‖ * Real.sin θ) =
                (2 * t) * (∫ φ in (-Real.pi)..Real.pi, ‖v (r • sphereDir θ φ)‖ * Real.sin θ) := by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun φ _ => by ring
            rw [hpull]
          unfold sphIntR
          simp_rw [hinner]
          have ho0 : IntervalIntegrable (fun θ => ∫ _φ in (-Real.pi)..Real.pi, t ^ 2 * Real.sin θ) volume 0 Real.pi :=
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
              (f := fun θ _φ => t ^ 2 * Real.sin θ) hc0 (-Real.pi) Real.pi).intervalIntegrable 0 Real.pi
          have ho1 : IntervalIntegrable (fun θ => (2 * t) * ∫ φ in (-Real.pi)..Real.pi,
              ‖v (r • sphereDir θ φ)‖ * Real.sin θ) volume 0 Real.pi :=
            (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (μ := volume) (f := fun θ φ => ‖v (r • sphereDir θ φ)‖ * Real.sin θ)
              (hc_v.mul (Real.continuous_sin.comp continuous_fst)) (-Real.pi) Real.pi)).intervalIntegrable 0 Real.pi
          have ho2 : IntervalIntegrable (fun θ => ∫ φ in (-Real.pi)..Real.pi,
              ‖v (r • sphereDir θ φ)‖ ^ 2 * Real.sin θ) volume 0 Real.pi :=
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
              (f := fun θ φ => ‖v (r • sphereDir θ φ)‖ ^ 2 * Real.sin θ) hc2 (-Real.pi) Real.pi).intervalIntegrable 0 Real.pi
          rw [intervalIntegral.integral_add (ho0.sub ho1) ho2, intervalIntegral.integral_sub ho0 ho1,
              intervalIntegral.integral_const_mul]
          have hcst := sphIntR_const r (t ^ 2)
          unfold sphIntR at hcst
          rw [hcst]; ring
        linarith
      have hdisc := hquad (sphIntR r (fun y => ‖v y‖) / (4 * Real.pi))
      have hpi4 : 0 < 4 * Real.pi := by positivity
      have halg : (sphIntR r (fun y => ‖v y‖) / (4 * Real.pi)) ^ 2 * (4 * Real.pi) -
          2 * (sphIntR r (fun y => ‖v y‖) / (4 * Real.pi)) * sphIntR r (fun y => ‖v y‖) +
          sphIntR r (fun y => ‖v y‖ ^ 2) =
          sphIntR r (fun y => ‖v y‖ ^ 2) - (sphIntR r (fun y => ‖v y‖)) ^ 2 / (4 * Real.pi) := by
        field_simp [hpi4.ne']; ring
      rw [halg] at hdisc
      have : (sphIntR r (fun y => ‖v y‖)) ^ 2 / (4 * Real.pi) ≤ sphIntR r (fun y => ‖v y‖ ^ 2) := by linarith
      rwa [div_le_iff₀ hpi4, mul_comm] at this
    have hsq_le : (sphIntR r (fun y => ‖v y‖)) ^ 2 ≤ (Real.sqrt (4 * Real.pi * C_L2) / M) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      calc (sphIntR r (fun y => ‖v y‖)) ^ 2 ≤ (4 * Real.pi) * (C_L2 / r ^ 2) :=
            hcs.trans (mul_le_mul_of_nonneg_left hL2_r (by positivity))
        _ = (4 * Real.pi * C_L2) / r ^ 2 := by ring
        _ ≤ (4 * Real.pi * C_L2) / M ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM_pos) (pow_le_pow_left₀ hM_pos.le hr.1 2)
    have hnn : 0 ≤ Real.sqrt (4 * Real.pi * C_L2) / M := by positivity
    nlinarith [hsq_le, hnn]
  have hmaj_contOn : ContinuousOn (fun q : E3 => (A_rad + B_rad * ‖v (sphMap q)‖) * Real.sin (q 1))
      (boxSet M (M + 1) 0 Real.pi (-Real.pi) Real.pi) := by
    have hv_c : ContinuousOn (fun q : E3 => v (sphMap q)) (boxSet M (M + 1) 0 Real.pi (-Real.pi) Real.pi) :=
      fun q hq => (ContinuousAt.comp (g := v) (f := sphMap)
        ((hv_cd (sphMap q) (by
          have hq0 : q 0 ∈ Set.Icc M (M + 1) := by simpa [boxSet, Set.uIcc_of_le (by linarith : M ≤ M + 1)] using hq.1
          rw [norm_sphMap (lt_of_lt_of_le hM_pos hq0.1).le]; linarith [hq0.1])).continuousAt)
        continuous_sphMap.continuousAt).continuousWithinAt
    exact (continuousOn_const.add (continuousOn_const.mul (continuous_norm.comp_continuousOn hv_c))).mul
      (Real.continuous_sin.comp (EuclideanSpace.proj (1 : Fin 3)).continuous).continuousOn
  have hbound_r : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖(∫ r in M..(M + 1), h_sh (r • sphereDir θ φ) * ((r ^ 2 : ℝ) : ℂ)) * (Real.sin θ : ℂ)‖ ≤
      ∫ r in M..(M + 1), (A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ := by
    intro θ hθ φ _hφ
    rw [h1d_ibp θ φ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2),
        intervalIntegral.integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun r hr => hibp_est r (Set.Ioc_subset_Icc_self hr) θ φ) ?_
    have hc_r : ContinuousOn (fun r : ℝ => A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) (Set.uIcc M (M + 1)) := by
      intro r hr; rw [Set.uIcc_of_le (by linarith)] at hr
      have hc_v : ContinuousAt (fun t : ℝ => v (t • sphereDir θ φ)) r :=
        (hv_cd _ (by rw [norm_smul_sphereDir (lt_of_lt_of_le hM_pos hr.1).le]; linarith [hr.1])).continuousAt.comp
          (continuous_id.smul continuous_const).continuousAt
      exact (continuousAt_const.add (continuousAt_const.mul (continuous_norm.continuousAt.comp hc_v))).continuousWithinAt
    exact hc_r.intervalIntegrable
  have hswap_maj :
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        ∫ r in M..(M + 1), (A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ) =
      ∫ r in M..(M + 1), (4 * Real.pi * A_rad + B_rad * sphIntR r (fun y => ‖v y‖)) := by
    have hC : ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
          ∫ r in M..(M + 1), (A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ : ℝ) : ℂ) =
        ((∫ r in M..(M + 1), (4 * Real.pi * A_rad + B_rad * sphIntR r (fun y => ‖v y‖)) : ℝ) : ℂ) := by
      simp_rw [← intervalIntegral.integral_ofReal]
      let Fc : E3 → ℂ := fun q => (((A_rad + B_rad * ‖v (sphMap q)‖) * Real.sin (q 1) : ℝ) : ℂ)
      have hFc : ContinuousOn Fc (boxSet M (M + 1) 0 Real.pi (-Real.pi) Real.pi) :=
        Complex.continuous_ofReal.comp_continuousOn hmaj_contOn
      have hs1 := swap_xy_inner hFc
      simp only [Fc, sphMap_mk3, mk3_apply_one] at hs1
      have hmid : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
            ∫ r in M..(M + 1), (((A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ : ℝ) : ℂ)) =
          ∫ θ in (0 : ℝ)..Real.pi, ∫ r in M..(M + 1), ∫ φ in (-Real.pi)..Real.pi,
            (((A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        symm
        exact swap_yz (a₀ := 0) (b₀ := Real.pi) (a₁ := M) (b₁ := M + 1) (a₂ := -Real.pi) (b₂ := Real.pi)
          (F := fun q => (((A_rad + B_rad * ‖v (q 1 • sphereDir (q 0) (q 2))‖) * Real.sin (q 0) : ℝ) : ℂ))
          (by
            have hmap : ContinuousOn (fun q : E3 => mk3 (q 1) (q 0) (q 2))
                (boxSet 0 Real.pi M (M + 1) (-Real.pi) Real.pi) :=
              (continuous_mk3.comp ((EuclideanSpace.proj (1 : Fin 3)).continuous.prodMk
                ((EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk
                  (EuclideanSpace.proj (2 : Fin 3)).continuous))).continuousOn
            have hcomp : ContinuousOn (fun q : E3 => Fc (mk3 (q 1) (q 0) (q 2)))
                (boxSet 0 Real.pi M (M + 1) (-Real.pi) Real.pi) :=
              hFc.comp hmap (fun q hq => ⟨hq.2.1, hq.1, hq.2.2⟩)
            have heq : (fun q : E3 => Fc (mk3 (q 1) (q 0) (q 2))) =
                fun q => (((A_rad + B_rad * ‖v (q 1 • sphereDir (q 0) (q 2))‖) * Real.sin (q 0) : ℝ) : ℂ) := by
              funext q; simp only [Fc, sphMap_mk3, mk3_apply_one]
            rwa [heq] at hcomp) hθ
      rw [hmid, ← hs1]
      refine intervalIntegral.integral_congr fun r hr => ?_
      simp_rw [intervalIntegral.integral_ofReal]
      congr 1
      have hrIcc : r ∈ Set.Icc M (M + 1) := by simpa [Set.uIcc_of_le (by linarith : M ≤ M + 1)] using hr
      have hr_pos : 0 < r := lt_of_lt_of_le hM_pos hrIcc.1
      have hcv : Continuous (fun p : ℝ × ℝ => ‖v (r • sphereDir p.1 p.2)‖ * Real.sin p.1) :=
        (continuous_norm.comp (continuous_iff_continuousAt.mpr fun p =>
          ContinuousAt.comp (g := v) (f := fun q : ℝ × ℝ => r • sphereDir q.1 q.2)
            ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; linarith [hrIcc.1])).continuousAt)
            (continuous_r_smul_sphereDir r).continuousAt)).mul
          (Real.continuous_sin.comp continuous_fst)
      have hsplit : ∀ θ, (∫ φ in (-Real.pi)..Real.pi, (A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ) =
          (∫ _φ in (-Real.pi)..Real.pi, A_rad * Real.sin θ) +
          B_rad * (∫ φ in (-Real.pi)..Real.pi, ‖v (r • sphereDir θ φ)‖ * Real.sin θ) := by
        intro θ
        have hpt : (fun φ => (A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ) =
            fun φ => A_rad * Real.sin θ + B_rad * (‖v (r • sphereDir θ φ)‖ * Real.sin θ) := by funext φ; ring
        have hi_v : IntervalIntegrable (fun φ => B_rad * (‖v (r • sphereDir θ φ)‖ * Real.sin θ))
            volume (-Real.pi) Real.pi :=
          ((hcv.const_mul B_rad).comp (f := fun φ : ℝ => (θ, φ))
            (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        rw [hpt, intervalIntegral.integral_add intervalIntegrable_const hi_v]
        congr 1
        exact intervalIntegral.integral_const_mul B_rad _
      simp_rw [hsplit]
      have hoA : IntervalIntegrable (fun θ => ∫ _φ in (-Real.pi)..Real.pi, A_rad * Real.sin θ) volume 0 Real.pi :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
          (f := fun θ _φ => A_rad * Real.sin θ)
          (continuous_const.mul (Real.continuous_sin.comp continuous_fst)) (-Real.pi) Real.pi).intervalIntegrable _ _
      have hoV : IntervalIntegrable (fun θ => B_rad * ∫ φ in (-Real.pi)..Real.pi,
          ‖v (r • sphereDir θ φ)‖ * Real.sin θ) volume 0 Real.pi :=
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
          (f := fun θ φ => ‖v (r • sphereDir θ φ)‖ * Real.sin θ) hcv (-Real.pi) Real.pi).const_mul B_rad).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hoA hoV, intervalIntegral.integral_const_mul]
      have hcst := sphIntR_const r A_rad
      unfold sphIntR at hcst ⊢
      rw [hcst]
    exact Complex.ofReal_injective hC
  have houter_le :
      ‖∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        (∫ r in M..(M + 1), h_sh (r • sphereDir θ φ) * ((r ^ 2 : ℝ) : ℂ)) * (Real.sin θ : ℂ)‖ ≤
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        ∫ r in M..(M + 1), (A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ := by
    have hFc : ContinuousOn (fun q : E3 => (((A_rad + B_rad * ‖v (sphMap q)‖) * Real.sin (q 1) : ℝ) : ℂ))
        (boxSet M (M + 1) 0 Real.pi (-Real.pi) Real.pi) :=
      Complex.continuous_ofReal.comp_continuousOn hmaj_contOn
    have hcont_re : ContinuousOn (fun q : E3 =>
        (((A_rad + B_rad * ‖v (q 2 • sphereDir (q 0) (q 1))‖) * Real.sin (q 0) : ℝ) : ℂ))
        (boxSet 0 Real.pi (-Real.pi) Real.pi M (M + 1)) := by
      have hmap : ContinuousOn (fun q : E3 => mk3 (q 2) (q 0) (q 1))
          (boxSet 0 Real.pi (-Real.pi) Real.pi M (M + 1)) :=
        (continuous_mk3.comp ((EuclideanSpace.proj (2 : Fin 3)).continuous.prodMk
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk (EuclideanSpace.proj (1 : Fin 3)).continuous))).continuousOn
      have hcomp : ContinuousOn (fun q : E3 =>
            (((A_rad + B_rad * ‖v (sphMap (mk3 (q 2) (q 0) (q 1)))‖) *
              Real.sin ((mk3 (q 2) (q 0) (q 1)) 1) : ℝ) : ℂ))
          (boxSet 0 Real.pi (-Real.pi) Real.pi M (M + 1)) :=
        hFc.comp hmap (fun q hq => ⟨hq.2.2, hq.1, hq.2.1⟩)
      have heq : (fun q : E3 => (((A_rad + B_rad * ‖v (sphMap (mk3 (q 2) (q 0) (q 1)))‖) *
            Real.sin ((mk3 (q 2) (q 0) (q 1)) 1) : ℝ) : ℂ)) =
          fun q : E3 => (((A_rad + B_rad * ‖v (q 2 • sphereDir (q 0) (q 1))‖) * Real.sin (q 0) : ℝ) : ℂ) := by
        funext q; simp only [sphMap_mk3, mk3_apply_one]
      rwa [heq] at hcomp
    have hint_θ : IntervalIntegrable (fun θ => ∫ φ in (-Real.pi)..Real.pi,
        ∫ r in M..(M + 1), (A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ) volume 0 Real.pi := by
      have hcC := continuousOn_inner2 hcont_re
      have hre := Complex.continuous_re.comp_continuousOn hcC
      have heq : (Complex.re ∘ fun x => ∫ y in (-Real.pi)..Real.pi, ∫ z in M..(M + 1),
          (((A_rad + B_rad * ‖v ((mk3 x y z) 2 • sphereDir ((mk3 x y z) 0) ((mk3 x y z) 1))‖) *
            Real.sin ((mk3 x y z) 0) : ℝ) : ℂ)) =
          fun θ => ∫ φ in (-Real.pi)..Real.pi, ∫ r in M..(M + 1), (A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ := by
        funext θ
        simp only [Function.comp_def, mk3_apply_zero, mk3_apply_one, mk3_apply_two,
          intervalIntegral.integral_ofReal, Complex.ofReal_re]
      rw [heq] at hre
      exact hre.intervalIntegrable
    refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le ?_ hint_θ
    refine Eventually.of_forall fun θ hθ => ?_
    have hθ' : θ ∈ Set.Icc (0 : ℝ) Real.pi := Set.Ioc_subset_Icc_self hθ
    have hint_φ : IntervalIntegrable (fun φ =>
        ∫ r in M..(M + 1), (A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ) volume (-Real.pi) Real.pi := by
      have hcC := (continuousOn_inner1' hcont_re).comp (f := fun φ : ℝ => (θ, φ))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun φ hφ => ⟨by rw [Set.uIcc_of_le Real.pi_pos.le]; exact hθ', hφ⟩)
      have hre := Complex.continuous_re.comp_continuousOn hcC
      have heq : (Complex.re ∘ (fun p : ℝ × ℝ => ∫ z in M..(M + 1),
            (((A_rad + B_rad * ‖v ((mk3 p.1 p.2 z) 2 • sphereDir ((mk3 p.1 p.2 z) 0) ((mk3 p.1 p.2 z) 1))‖) *
              Real.sin ((mk3 p.1 p.2 z) 0) : ℝ) : ℂ)) ∘ fun φ : ℝ => (θ, φ)) =
          fun φ => ∫ r in M..(M + 1), (A_rad + B_rad * ‖v (r • sphereDir θ φ)‖) * Real.sin θ := by
        funext φ
        simp only [Function.comp_def, mk3_apply_zero, mk3_apply_one, mk3_apply_two,
          intervalIntegral.integral_ofReal, Complex.ofReal_re]
      rw [heq] at hre
      exact hre.intervalIntegrable
    exact intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
      (Eventually.of_forall fun φ hφ => hbound_r θ hθ' φ (Set.Ioc_subset_Icc_self hφ)) hint_φ
  rw [hswap_maj] at houter_le
  have hr_le : (∫ r in M..(M + 1), (4 * Real.pi * A_rad + B_rad * sphIntR r (fun y => ‖v y‖))) ≤
      4 * Real.pi * A_rad + B_rad * (Real.sqrt (4 * Real.pi * C_L2) / M) := by
    have hint_lhs : IntervalIntegrable (fun r => 4 * Real.pi * A_rad + B_rad * sphIntR r (fun y => ‖v y‖))
        volume M (M + 1) := by
      have hvc : ContinuousOn (fun q : E3 => ((‖v (sphMap q)‖ * Real.sin (q 1) : ℝ) : ℂ))
          (boxSet M (M + 1) 0 Real.pi (-Real.pi) Real.pi) := by
        refine Complex.continuous_ofReal.comp_continuousOn ((continuous_norm.comp_continuousOn ?_).mul
          (Real.continuous_sin.comp (EuclideanSpace.proj (1 : Fin 3)).continuous).continuousOn)
        intro q hq
        have hq0 : q 0 ∈ Set.Icc M (M + 1) := by simpa [boxSet, Set.uIcc_of_le (by linarith : M ≤ M + 1)] using hq.1
        exact (ContinuousAt.comp (g := v) (f := sphMap)
          ((hv_cd (sphMap q) (by rw [norm_sphMap (lt_of_lt_of_le hM_pos hq0.1).le]; linarith [hq0.1])).continuousAt)
          continuous_sphMap.continuousAt).continuousWithinAt
      have hre2 := Complex.continuous_re.comp_continuousOn (continuousOn_inner2 hvc)
      have heq2 : (Complex.re ∘ fun x => ∫ y in (0 : ℝ)..Real.pi, ∫ z in (-Real.pi)..Real.pi,
          ((‖v (sphMap (mk3 x y z))‖ * Real.sin ((mk3 x y z) 1) : ℝ) : ℂ)) =
          fun r => sphIntR r (fun y => ‖v y‖) := by
        funext r
        simp only [Function.comp_def, sphMap_mk3, mk3_apply_one, intervalIntegral.integral_ofReal, Complex.ofReal_re]
        rfl
      rw [heq2] at hre2
      exact (continuousOn_const.add (continuousOn_const.mul hre2)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on (by linarith : M ≤ M + 1) hint_lhs intervalIntegrable_const
      fun r hr => add_le_add le_rfl (mul_le_mul_of_nonneg_left (hL1_bound r hr) hB_nn)
    simpa [intervalIntegral.integral_const] using hmono
  exact houter_le.trans hr_le

private lemma exterior_volume_potential {k R : ℝ} (hk : 0 < k)
    {v : E3 → ℂ}
    (hv_cd : ∀ x : E3, R < ‖x‖ → ContDiffAt ℝ 2 v x)
    (hv_helm : ∀ x : E3, R < ‖x‖ → Δ v x + (k : ℂ) ^ 2 * v x = 0)
    (hv_rad : IsRadiating k v) :
    ∃ R₁ : ℝ, max R 1 + 2 < R₁ ∧ ∃ g : E3 → ℂ, Continuous g ∧
      (∀ y : E3, R₁ ≤ ‖y‖ → g y = 0) ∧
      ∀ x : E3, R₁ + 1 < ‖x‖ →
        v x = -boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁ (fun y => helmPhiRad k (y - x) * g y) := by
  obtain ⟨R₀, C_L2, hR₀_gt, hC_L2_nn, hL2⟩ := radiating_l2_sphere_bound hk hv_cd hv_helm hv_rad
  have hR₀_R : R < R₀ := lt_of_le_of_lt (le_max_left R 1) hR₀_gt
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hR₀_gt.le)
  let R₁ : ℝ := R₀ + 2
  have hR₁_gt : max R 1 + 2 < R₁ := by dsimp only [R₁]; linarith
  have hR₁_pos : 0 < R₁ := by linarith
  -- Global C² cutoff w(y) := (1 - b(y)) * v(y) where b : ContDiffBump 0 has rIn = R₀, rOut = R₀ + 1
  let b : ContDiffBump (0 : E3) := ⟨R₀, R₀ + 1, hR₀_pos, by linarith⟩
  classical
  let w : E3 → ℂ := fun y => if R < ‖y‖ then ((1 - b y : ℝ) : ℂ) * v y else 0
  have hw_cd : ContDiff ℝ 2 w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : R₀ / 2 + R / 2 < ‖y‖
    · have hlt : R < ‖y‖ := by linarith
      have hopen : {p : E3 | R < ‖p‖} ∈ 𝓝 y := (isOpen_lt continuous_const continuous_norm).mem_nhds hlt
      have heq : w =ᶠ[𝓝 y] fun p => ((1 - b p : ℝ) : ℂ) * v p := by
        filter_upwards [hopen] with p hp; simp [w, hp]
      have hb_cd : ContDiffAt ℝ 2 (fun p : E3 => ((1 - b p : ℝ) : ℂ)) y :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_const.sub b.contDiffAt)
      exact (hb_cd.mul (hv_cd y hlt)).congr_of_eventuallyEq heq
    · push Not at hy
      have hlt : ‖y‖ < R₀ := by linarith
      have hopen : {p : E3 | ‖p‖ < R₀} ∈ 𝓝 y := (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
      have heq : w =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [hopen] with p hp
        have hb1 : b p = 1 := b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hp.le)
        by_cases hpR : R < ‖p‖ <;> simp [w, hpR, hb1]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hw_eq_v : ∀ y : E3, R₀ + 1 ≤ ‖y‖ → w y = v y := by
    intro y hy
    have hR : R < ‖y‖ := by linarith
    have hb0 : b y = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hy)
    simp [w, hR, hb0]
  let g : E3 → ℂ := fun y => Δ w y + (k : ℂ) ^ 2 * w y
  have hg_cont : Continuous g := by
    have hlap : Δ w = fun q => pd 0 (pd 0 w) q + pd 1 (pd 1 w) q + pd 2 (pd 2 w) q := by
      ext q; exact laplacian_eq_sum_pd hw_cd.contDiffAt
    have hpd2 : ∀ i : Fin 3, Continuous (pd i (pd i w)) := fun i =>
      continuous_iff_continuousAt.mpr fun q =>
        (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
          ((contDiffAt_pd hw_cd.contDiffAt i).continuousAt_fderiv (by norm_num))
    rw [show g = fun y => Δ w y + (k : ℂ) ^ 2 * w y from rfl, hlap]
    exact (((hpd2 0).add (hpd2 1)).add (hpd2 2)).add (continuous_const.mul hw_cd.continuous)
  have hg_zero_out : ∀ y : E3, R₀ + 1 < ‖y‖ → g y = 0 := by
    intro y hy
    have hopen : {p : E3 | R₀ + 1 < ‖p‖} ∈ 𝓝 y := (isOpen_lt continuous_const continuous_norm).mem_nhds hy
    have heq : w =ᶠ[𝓝 y] v := by filter_upwards [hopen] with p hp; exact hw_eq_v p hp.le
    have hlap_eq : Δ w y = Δ v y := by
      rw [laplacian_eq_sum_pd hw_cd.contDiffAt, laplacian_eq_sum_pd (hv_cd y (by linarith))]
      have h2 : ∀ i : Fin 3, pd i (pd i w) y = pd i (pd i v) y := by
        intro i
        have h1 : pd i w =ᶠ[𝓝 y] pd i v := by
          filter_upwards [heq.eventuallyEq_nhds] with q hq; unfold pd; rw [hq.fderiv_eq]
        change (fderiv ℝ (pd i w) y) (EuclideanSpace.single i 1) = (fderiv ℝ (pd i v) y) (EuclideanSpace.single i 1)
        rw [h1.fderiv_eq]
      rw [h2 0, h2 1, h2 2]
    simp only [g, hlap_eq, hw_eq_v y hy.le]
    exact hv_helm y (by linarith)
  refine ⟨R₁, hR₁_gt, g, hg_cont, fun y hy => hg_zero_out y (by linarith), ?_⟩
  -- For fixed x with ‖x‖ > R₁ + 1, prove v x = -boxInt (-R₁) R₁ ... (Φ_+(y - x) * g y)
  intro x hx
  let P_val : ℂ := -boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁ (fun y => helmPhiRad k (y - x) * g y)
  suffices hclose : ∀ ε : ℝ, 0 < ε → ‖v x - P_val‖ < ε by
    have h0 : ‖v x - P_val‖ = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε => by
      linarith [hclose ε hε]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  intro ε hε
  -- Pick δ_rad > 0 small enough from IsRadiating k v!
  let C_geom : ℝ := 30 * (2 * Real.sqrt (4 * Real.pi * C_L2) / (2 * Real.pi) + 4 * Real.pi) + 1
  have hC_geom : 0 < C_geom := by positivity
  let δ_rad : ℝ := min 1 (ε / (1000 * (k + 1) * (1 + Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi)))
  have hδ_rad_pos : 0 < δ_rad := lt_min one_pos (by positivity)
  obtain ⟨R_rad, hR_rad⟩ := hv_rad δ_rad hδ_rad_pos
  -- Pick M huge enough so ‖x‖ + R₁ + 4 < M, R_rad < M, and O(1/M) error < ε / 2
  let M : ℝ := max (max (2 * ‖x‖ + R₁ + 4) (R_rad + 2))
    ((1000 * (1 + k * (‖x‖ + 1) + ‖x‖ + 1) * (Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi + 1)) / ε + 4)
  have hM_x : 2 * ‖x‖ + R₁ + 4 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_rad : R_rad + 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM_pos : 0 < M := by linarith [norm_nonneg x]
  have hM_big : (1000 * (1 + k * (‖x‖ + 1) + ‖x‖ + 1) * (Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi + 1)) / ε + 4 ≤ M :=
    le_max_right _ _
  -- Define radial cutoff η_M(y) := quintic (‖y‖ - M) and w_M(y) := (η_M y : ℂ) * w y
  let ηM : E3 → ℝ := fun y => quintic (‖y‖ - M)
  have hηM_cd : ContDiff ℝ 2 ηM := contDiff_radial_quintic hM_pos
  let wM : E3 → ℂ := fun y => (ηM y : ℂ) * w y
  have hwM_cd : ContDiff ℝ 2 wM := (Complex.ofRealCLM.contDiff.comp hηM_cd).mul hw_cd
  have hwM_supp : ∀ y : E3, (∃ i : Fin 3, M + 1 ≤ |y i|) → wM y = 0 := by
    intro y ⟨i, hi⟩
    have hnorm : M + 1 ≤ ‖y‖ := hi.trans (abs_coord_le_norm y i)
    have hq0 : quintic (‖y‖ - M) = 0 := by
      simp [quintic, show ¬ (‖y‖ - M ≤ 0) by linarith, show ¬ (‖y‖ - M < 1) by linarith]
    simp [wM, ηM, hq0]
  have hx_in : ∀ i : Fin 3, |x i| < M + 1 := fun i => lt_of_le_of_lt (abs_coord_le_norm x i) (by linarith)
  have hwM_eq_w_in : ∀ y : E3, ‖y‖ < M → wM y = w y := fun y hy => by
    have hq1 : quintic (‖y‖ - M) = 1 := by simp [quintic, show ‖y‖ - M ≤ 0 by linarith]
    simp [wM, ηM, hq1]
  have hwM_x : wM x = v x := by
    rw [hwM_eq_w_in x (by linarith), hw_eq_v x (by linarith)]
  have hhelm_x : ∀ y : E3, (∀ i : Fin 3, |y i - x i| < 1 / 2) → Δ wM y + (k : ℂ) ^ 2 * wM y = 0 := by
    intro y hy
    have hdist : ‖y - x‖ < 1 := by
      have hle := norm_le_sqrt_three_mul_max (y - x) (1 / 2) (hy 0).le (hy 1).le (hy 2).le
      have hsq3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hy_gt : R₁ < ‖y‖ := by
      have := norm_sub_norm_le x y
      rw [norm_sub_rev] at this
      linarith
    have hy_lt : ‖y‖ < M := by
      have := norm_sub_le y x
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
      linarith
    have hopen : {p : E3 | ‖p‖ < M} ∈ 𝓝 y := (isOpen_lt continuous_norm continuous_const).mem_nhds hy_lt
    have heq : wM =ᶠ[𝓝 y] w := by filter_upwards [hopen] with p hp; exact hwM_eq_w_in p hp
    have hlap_eq : Δ wM y = Δ w y := by
      rw [laplacian_eq_sum_pd hwM_cd.contDiffAt, laplacian_eq_sum_pd hw_cd.contDiffAt]
      have h2 : ∀ i : Fin 3, pd i (pd i wM) y = pd i (pd i w) y := by
        intro i
        have h1 : pd i wM =ᶠ[𝓝 y] pd i w := by
          filter_upwards [heq.eventuallyEq_nhds] with q hq; unfold pd; rw [hq.fderiv_eq]
        change (fderiv ℝ (pd i wM) y) (EuclideanSpace.single i 1) = (fderiv ℝ (pd i w) y) (EuclideanSpace.single i 1)
        rw [h1.fderiv_eq]
      rw [h2 0, h2 1, h2 2]
    rw [hlap_eq, hwM_eq_w_in y hy_lt]
    exact hg_zero_out y (by linarith)
  -- Apply green_representation_box_rad to wM on [-(M+1), M+1]³!
  have hgreen := green_representation_box_rad hk (by linarith : 0 < M + 1) (by norm_num : (0 : ℝ) < 1 / 2)
    hwM_cd hwM_supp hx_in hhelm_x
  rw [hwM_x] at hgreen
  -- Split Δ wM + k² wM into inner piece g (supported in ‖y‖ ≤ R₁) + outer shell piece h_sh (supported in M < ‖y‖ < M + 1)!
  let h_sh : E3 → ℂ := fun y =>
    if M < ‖y‖ ∧ ‖y‖ < M + 1 then helmPhiRad k (y - x) * (Δ wM y + (k : ℂ) ^ 2 * wM y) else 0
  let h_in : E3 → ℂ := fun y =>
    if ‖y‖ < R₁ then helmPhiRad k (y - x) * g y else 0
  -- Continuity of both pieces and exact pointwise split!
  have hgwM_cont : Continuous (fun y : E3 => Δ wM y + (k : ℂ) ^ 2 * wM y) := by
    have hlap : Δ wM = fun q => pd 0 (pd 0 wM) q + pd 1 (pd 1 wM) q + pd 2 (pd 2 wM) q := by
      ext q; exact laplacian_eq_sum_pd hwM_cd.contDiffAt
    have hpd2 : ∀ i : Fin 3, Continuous (pd i (pd i wM)) := fun i =>
      continuous_iff_continuousAt.mpr fun q =>
        (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.continuousAt.comp
          ((contDiffAt_pd hwM_cd.contDiffAt i).continuousAt_fderiv (by norm_num))
    rw [hlap]
    exact (((hpd2 0).add (hpd2 1)).add (hpd2 2)).add (continuous_const.mul hwM_cd.continuous)
  have hgwM_eq_g_in : ∀ y : E3, ‖y‖ < M → Δ wM y + (k : ℂ) ^ 2 * wM y = g y := by
    intro y hy
    have hopen : {p : E3 | ‖p‖ < M} ∈ 𝓝 y := (isOpen_lt continuous_norm continuous_const).mem_nhds hy
    have heq : wM =ᶠ[𝓝 y] w := by filter_upwards [hopen] with p hp; exact hwM_eq_w_in p hp
    have hlap_eq : Δ wM y = Δ w y := by
      rw [laplacian_eq_sum_pd hwM_cd.contDiffAt, laplacian_eq_sum_pd hw_cd.contDiffAt]
      have h2 : ∀ i : Fin 3, pd i (pd i wM) y = pd i (pd i w) y := by
        intro i
        have h1 : pd i wM =ᶠ[𝓝 y] pd i w := by
          filter_upwards [heq.eventuallyEq_nhds] with q hq; unfold pd; rw [hq.fderiv_eq]
        change (fderiv ℝ (pd i wM) y) (EuclideanSpace.single i 1) = (fderiv ℝ (pd i w) y) (EuclideanSpace.single i 1)
        rw [h1.fderiv_eq]
      rw [h2 0, h2 1, h2 2]
    simp only [g, hlap_eq, hwM_eq_w_in y hy]
  have hgwM_zero_mid : ∀ y : E3, R₀ + 1 < ‖y‖ → ‖y‖ < M → Δ wM y + (k : ℂ) ^ 2 * wM y = 0 := by
    intro y hlo hhi; rw [hgwM_eq_g_in y hhi]; exact hg_zero_out y hlo
  have hgwM_zero_out : ∀ y : E3, M + 1 < ‖y‖ → Δ wM y + (k : ℂ) ^ 2 * wM y = 0 := by
    intro y hy
    have hopen : {p : E3 | M + 1 < ‖p‖} ∈ 𝓝 y := (isOpen_lt continuous_const continuous_norm).mem_nhds hy
    have heq : wM =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen] with p hp
      have hq0 : quintic (‖p‖ - M) = 0 := by
        simp [quintic, show ¬ (‖p‖ - M ≤ 0) by linarith, show ¬ (‖p‖ - M < 1) by linarith]
      simp [wM, ηM, hq0]
    have hlap0 : Δ wM y = 0 := by
      rw [laplacian_eq_sum_pd hwM_cd.contDiffAt]
      have h2 : ∀ i : Fin 3, pd i (pd i wM) y = 0 := by
        intro i
        have h1 : pd i wM =ᶠ[𝓝 y] 0 := by
          filter_upwards [heq.eventuallyEq_nhds] with q hq; unfold pd; rw [hq.fderiv_eq]; simp
        change (fderiv ℝ (pd i wM) y) (EuclideanSpace.single i 1) = 0
        rw [h1.fderiv_eq]; simp
      simp [h2]
    have hwM0 : wM y = 0 := by
      have hq0 : quintic (‖y‖ - M) = 0 := by
        simp [quintic, show ¬ (‖y‖ - M ≤ 0) by linarith, show ¬ (‖y‖ - M < 1) by linarith]
      simp [wM, ηM, hq0]
    simp [hlap0, hwM0]
  have hgwM_zero_bdryM : ∀ y : E3, ‖y‖ = M → Δ wM y + (k : ℂ) ^ 2 * wM y = 0 := by
    intro y hy
    have hlim : Tendsto (fun t : ℝ => Δ wM ((1 - t) • y) + (k : ℂ) ^ 2 * wM ((1 - t) • y))
        (𝓝[>] (0 : ℝ)) (𝓝 (Δ wM y + (k : ℂ) ^ 2 * wM y)) := by
      have hc : Continuous (fun t : ℝ => Δ wM ((1 - t) • y) + (k : ℂ) ^ 2 * wM ((1 - t) • y)) :=
        hgwM_cont.comp ((continuous_const.sub continuous_id).smul continuous_const)
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hev0 : (fun t : ℝ => Δ wM ((1 - t) • y) + (k : ℂ) ^ 2 * wM ((1 - t) • y)) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
      have hmem : Set.Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [hmem] with t ht
      have hnorm : ‖(1 - t) • y‖ = (1 - t) * M := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), hy]
      exact hgwM_zero_mid _ (by rw [hnorm]; nlinarith [ht.2]) (by rw [hnorm]; nlinarith [ht.1])
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)
  have hgwM_zero_bdryM1 : ∀ y : E3, ‖y‖ = M + 1 → Δ wM y + (k : ℂ) ^ 2 * wM y = 0 := by
    intro y hy
    have hlim : Tendsto (fun t : ℝ => Δ wM ((1 + t) • y) + (k : ℂ) ^ 2 * wM ((1 + t) • y))
        (𝓝[>] (0 : ℝ)) (𝓝 (Δ wM y + (k : ℂ) ^ 2 * wM y)) := by
      have hc : Continuous (fun t : ℝ => Δ wM ((1 + t) • y) + (k : ℂ) ^ 2 * wM ((1 + t) • y)) :=
        hgwM_cont.comp ((continuous_const.add continuous_id).smul continuous_const)
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hev0 : (fun t : ℝ => Δ wM ((1 + t) • y) + (k : ℂ) ^ 2 * wM ((1 + t) • y)) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hnorm : ‖(1 + t) • y‖ = (1 + t) * (M + 1) := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hy]
      exact hgwM_zero_out _ (by rw [hnorm]; nlinarith)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)
  have hh_in_cont : Continuous h_in := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : ‖y‖ < R₁
    · have hopen : {p : E3 | ‖p‖ < R₁} ∈ 𝓝 y := (isOpen_lt continuous_norm continuous_const).mem_nhds hy
      have heq : h_in =ᶠ[𝓝 y] fun p => helmPhiRad k (p - x) * g p := by
        filter_upwards [hopen] with p hp; simp [h_in, hp]
      have hne : y - x ≠ 0 := by
        intro h0; have : y = x := sub_eq_zero.mp h0; subst this; linarith
      exact ((ContinuousAt.comp (g := helmPhiRad k) (f := fun p : E3 => p - x)
        (contDiffAt_helmPhiRad (k := k) hne).continuousAt
        (continuousAt_id.sub continuousAt_const)).mul hg_cont.continuousAt).congr heq.symm
    · push Not at hy
      have hopen : {p : E3 | R₀ + 1 < ‖p‖} ∈ 𝓝 y :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (show R₀ + 1 < ‖y‖ by dsimp only [R₁] at hy; linarith)
      have heq : h_in =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen] with p hp
        by_cases h1 : ‖p‖ < R₁ <;> simp [h_in, h1, hg_zero_out p hp]
      exact continuousAt_const.congr heq.symm
  have hh_sh_cont : Continuous h_sh := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : (M + R₁) / 2 < ‖y‖
    · have hne : y - x ≠ 0 := by
        intro h0; have : y = x := sub_eq_zero.mp h0; rw [this] at hy; linarith [hM_x, norm_nonneg x]
      have hopen : {p : E3 | R₁ < ‖p‖} ∈ 𝓝 y :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (show R₁ < ‖y‖ by linarith [hM_x, norm_nonneg x])
      have heq : h_sh =ᶠ[𝓝 y] fun p => helmPhiRad k (p - x) * (Δ wM p + (k : ℂ) ^ 2 * wM p) := by
        filter_upwards [hopen] with p hp
        by_cases hm : M < ‖p‖ ∧ ‖p‖ < M + 1
        · simp [h_sh, hm]
        · simp only [h_sh, hm, ↓reduceIte]
          symm
          have hz : Δ wM p + (k : ℂ) ^ 2 * wM p = 0 := by
            rcases lt_trichotomy ‖p‖ M with hlt | heqM | hgt
            · exact hgwM_zero_mid p (by linarith) hlt
            · exact hgwM_zero_bdryM p heqM
            · rcases lt_trichotomy ‖p‖ (M + 1) with hlt1 | heqM1 | hgt1
              · exact absurd ⟨hgt, hlt1⟩ hm
              · exact hgwM_zero_bdryM1 p heqM1
              · exact hgwM_zero_out p hgt1
          simp [hz]
      exact ((ContinuousAt.comp (g := helmPhiRad k) (f := fun p : E3 => p - x)
        (contDiffAt_helmPhiRad (k := k) hne).continuousAt
        (continuousAt_id.sub continuousAt_const)).mul hgwM_cont.continuousAt).congr heq.symm
    · push Not at hy
      have hopen : {p : E3 | ‖p‖ < M} ∈ 𝓝 y :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖y‖ < M by linarith [hM_x, norm_nonneg x])
      have heq : h_sh =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen] with p hp; simp [h_sh, show ¬ (M < ‖p‖) by linarith]
      exact continuousAt_const.congr heq.symm
  have hsplit_pt : ∀ y : E3,
      helmPhiRad k (y - x) * (Δ wM y + (k : ℂ) ^ 2 * wM y) = h_in y + h_sh y := by
    intro y
    by_cases h1 : ‖y‖ < R₁
    · have h2 : ¬ (M < ‖y‖ ∧ ‖y‖ < M + 1) := fun h => by linarith [h.1]
      simp [h_in, h_sh, h1, h2, hgwM_eq_g_in y (by linarith)]
    · by_cases h2 : M < ‖y‖ ∧ ‖y‖ < M + 1
      · simp [h_in, h_sh, h1, h2]
      · simp only [h_in, h_sh, h1, h2, ↓reduceIte, add_zero]
        have hz : Δ wM y + (k : ℂ) ^ 2 * wM y = 0 := by
          rcases lt_trichotomy ‖y‖ M with hlt | heqM | hgt
          · exact hgwM_zero_mid y (by linarith) hlt
          · exact hgwM_zero_bdryM y heqM
          · rcases lt_trichotomy ‖y‖ (M + 1) with hlt1 | heqM1 | hgt1
            · exact absurd ⟨hgt, hlt1⟩ h2
            · exact hgwM_zero_bdryM1 y heqM1
            · exact hgwM_zero_out y hgt1
        simp [hz]
  -- Shrink h_in box from [-(M+1), M+1]³ to [-R₁, R₁]³, so v x - P_val = -boxInt (-(M+1)) (M+1) ... h_sh!
  have hdiff_eq_shell : v x - P_val =
      -boxInt (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) h_sh := by
    have h1 : boxInt (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) (-(M + 1)) (M + 1)
        (fun y => helmPhiRad k (y - x) * (Δ wM y + (k : ℂ) ^ 2 * wM y)) =
        boxInt (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) h_in +
        boxInt (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) h_sh := by
      have hcongr : (fun y => helmPhiRad k (y - x) * (Δ wM y + (k : ℂ) ^ 2 * wM y)) = fun y => h_in y + h_sh y :=
        funext hsplit_pt
      rw [hcongr]
      exact boxInt_add hh_in_cont.continuousOn hh_sh_cont.continuousOn
    have h2 : boxInt (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) h_in =
        boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁ (fun y => helmPhiRad k (y - x) * g y) := by
      have hshift_1d : ∀ (f : ℝ → ℂ) (a b c d : ℝ), Continuous f → a ≤ b → b ≤ c → c ≤ d →
          (∀ t, t < b → f t = 0) → (∀ t, c < t → f t = 0) → (∫ t in a..d, f t) = ∫ t in b..c, f t := by
        intro f a b c d hf hab hbc hcd hleft hright
        rw [integral_split_three hf.continuousOn hab hbc hcd]
        have hl : (∫ t in a..b, f t) = 0 := by
          rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
          exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => hleft t ht.2
        have hr : (∫ t in c..d, f t) = 0 := by
          rw [intervalIntegral.integral_of_le hcd, MeasureTheory.integral_Ioc_eq_integral_Ioo]
          exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => hright t ht.1
        rw [hl, hr, zero_add, add_zero]
      have hzero_hin : ∀ y : E3, (∃ i : Fin 3, R₁ ≤ |y i|) → h_in y = 0 := fun y ⟨i, hi⟩ => by
        have hnorm : R₁ ≤ ‖y‖ := hi.trans (abs_coord_le_norm y i)
        simp [h_in, not_lt.mpr hnorm]
      have hshrink : boxInt (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) (-(M + 1)) (M + 1) h_in =
          boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁ h_in := by
        unfold boxInt
        have hz : ∀ a b, (∫ c in (-(M + 1))..(M + 1), h_in (mk3 a b c)) = ∫ c in (-R₁)..R₁, h_in (mk3 a b c) :=
          fun a b => hshift_1d _ _ _ _ _
            (hh_in_cont.comp (continuous_mk3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
            (by linarith) (by linarith) (by linarith)
            (fun c hc => hzero_hin (mk3 a b c) ⟨2, by simp [abs_of_neg (by linarith : c < 0)]; linarith⟩)
            (fun c hc => hzero_hin (mk3 a b c) ⟨2, by simp [abs_of_pos (by linarith : 0 < c)]; linarith⟩)
        simp_rw [hz]
        have hy : ∀ a, (∫ b in (-(M + 1))..(M + 1), ∫ c in (-R₁)..R₁, h_in (mk3 a b c)) =
            ∫ b in (-R₁)..R₁, ∫ c in (-R₁)..R₁, h_in (mk3 a b c) := fun a =>
          hshift_1d _ _ _ _ _
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun b c => h_in (mk3 a b c))
              (hh_in_cont.comp (continuous_mk3.comp (continuous_const.prodMk continuous_id))) _ _)
            (by linarith) (by linarith) (by linarith)
            (fun b hb => by
              have : ∀ c, h_in (mk3 a b c) = 0 := fun c =>
                hzero_hin (mk3 a b c) ⟨1, by simp [abs_of_neg (by linarith : b < 0)]; linarith⟩
              simp [this])
            (fun b hb => by
              have : ∀ c, h_in (mk3 a b c) = 0 := fun c =>
                hzero_hin (mk3 a b c) ⟨1, by simp [abs_of_pos (by linarith : 0 < b)]; linarith⟩
              simp [this])
        simp_rw [hy]
        have hc0 : Continuous (fun a => ∫ b in (-R₁)..R₁, ∫ c in (-R₁)..R₁, h_in (mk3 a b c)) := by
          have hc1 : Continuous (fun p : ℝ × ℝ => ∫ c in (-R₁)..R₁, h_in (mk3 p.1 p.2 c)) :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun (p : ℝ × ℝ) (c : ℝ) => h_in (mk3 p.1 p.2 c))
              (hh_in_cont.comp (continuous_mk3.comp
                ((continuous_fst.comp continuous_fst).prodMk
                  ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))) _ _
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun a b => ∫ c in (-R₁)..R₁, h_in (mk3 a b c)) hc1 _ _
        exact hshift_1d _ _ _ _ _ hc0 (by linarith) (by linarith) (by linarith)
          (fun a ha => by
            have : ∀ b c, h_in (mk3 a b c) = 0 := fun b c =>
              hzero_hin (mk3 a b c) ⟨0, by simp [abs_of_neg (by linarith : a < 0)]; linarith⟩
            simp [this])
          (fun a ha => by
            have : ∀ b c, h_in (mk3 a b c) = 0 := fun b c =>
              hzero_hin (mk3 a b c) ⟨0, by simp [abs_of_pos (by linarith : 0 < a)]; linarith⟩
            simp [this])
      rw [hshrink]
      unfold boxInt
      refine intervalIntegral.integral_congr fun a _ => ?_
      refine intervalIntegral.integral_congr fun b _ => ?_
      refine intervalIntegral.integral_congr fun c _ => ?_
      by_cases hn : ‖mk3 a b c‖ < R₁
      · simp [h_in, hn]
      · push Not at hn
        simp [h_in, not_lt.mpr hn, hg_zero_out (mk3 a b c) (by linarith)]
    rw [hgreen, h1, h2]
    simp only [P_val]; ring
  rw [hdiff_eq_shell, norm_neg,
      boxInt_eq_sphShell_integral hM_pos hh_sh_cont (fun y hy => by simp [h_sh, hy])]
  -- Now evaluate the shell integral in spherical coordinates via 1D integration by parts in r ∈ [M, M+1]!
  -- For M < r < M + 1, Δ wM(r dir) + k² wM(r dir) = (quintic''(r-M) + (2/r) quintic'(r-M)) v(r dir) + 2 quintic'(r-M) ∂_r v(r dir)!
  have hsh_formula : ∀ r ∈ Set.Ioo M (M + 1), ∀ θ φ : ℝ,
      h_sh (r • sphereDir θ φ) * ((r ^ 2 : ℝ) : ℂ) =
        ((r ^ 2 * quintic'' (r - M) + 2 * r * quintic' (r - M) : ℝ) : ℂ) *
          helmPhiRad k (r • sphereDir θ φ - x) * v (r • sphereDir θ φ) +
        ((2 * r ^ 2 * quintic' (r - M) : ℝ) : ℂ) *
          helmPhiRad k (r • sphereDir θ φ - x) * radDeriv v (r • sphereDir θ φ) := by
    intro r hr θ φ
    let y := r • sphereDir θ φ
    have hr_pos : 0 < r := lt_trans hM_pos hr.1
    have hy_norm : ‖y‖ = r := norm_smul_sphereDir hr_pos.le θ φ
    have hy_ne : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy_norm; linarith
    have hy_in : M < ‖y‖ ∧ ‖y‖ < M + 1 := by rw [hy_norm]; exact hr
    change h_sh y * ((r ^ 2 : ℝ) : ℂ) = _
    simp only [h_sh, hy_in, and_self, ↓reduceIte]
    -- Compute pd i ηM and Δ ηM explicitly at y using our factored helpers!
    have hη_pd : ∀ i : Fin 3, pd i (fun p => (ηM p : ℂ)) y =
        ((quintic' (r - M) * (y i / r) : ℝ) : ℂ) := fun i => by
      simpa only [ηM, hy_norm] using pd_radial_quintic hM_pos hy_ne i
    have hη_lap : Δ (fun p => (ηM p : ℂ)) y =
        ((quintic'' (r - M) + 2 / r * quintic' (r - M) : ℝ) : ℂ) := by
      simpa only [ηM, hy_norm] using laplacian_radial_quintic hM_pos hy_ne
    have hlap_prod : Δ wM y = Δ (fun p => (ηM p : ℂ)) y * w y +
        2 * (pd 0 (fun p => (ηM p : ℂ)) y * pd 0 w y + pd 1 (fun p => (ηM p : ℂ)) y * pd 1 w y +
             pd 2 (fun p => (ηM p : ℂ)) y * pd 2 w y) + (ηM y : ℂ) * Δ w y :=
      laplacian_mul_two (Complex.ofRealCLM.contDiff.comp hηM_cd) hw_cd
    have hw_y : w y = v y := hw_eq_v y (by rw [hy_norm]; linarith)
    have hpd_wv : ∀ i : Fin 3, pd i w y = pd i v y := by
      intro i
      have hopen : {p : E3 | R₀ + 1 < ‖p‖} ∈ 𝓝 y :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (show R₀ + 1 < ‖y‖ by rw [hy_norm]; linarith)
      have heq : w =ᶠ[𝓝 y] v := by filter_upwards [hopen] with p hp; exact hw_eq_v p hp.le
      unfold pd; rw [heq.fderiv_eq]
    have hg_y : Δ w y + (k : ℂ) ^ 2 * w y = 0 := hg_zero_out y (by rw [hy_norm]; linarith)
    have hsum_pd : Δ wM y + (k : ℂ) ^ 2 * wM y =
        ((quintic'' (r - M) + 2 / r * quintic' (r - M) : ℝ) : ℂ) * v y +
        ((2 * quintic' (r - M) : ℝ) : ℂ) * radDeriv v y := by
      rw [hlap_prod, hη_lap, hη_pd 0, hη_pd 1, hη_pd 2, hpd_wv 0, hpd_wv 1, hpd_wv 2,
          radDeriv_eq_sum_pd hy_ne, hy_norm]
      have hwM_def : wM y = (ηM y : ℂ) * w y := rfl
      rw [hwM_def]
      push_cast
      linear_combination (ηM y : ℂ) * hg_y + ((quintic'' (r - M) : ℂ) + 2 / (r : ℂ) * (quintic' (r - M) : ℂ)) * hw_y
    rw [hsum_pd]
    push_cast
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hrC]
    ring
  -- Swap outer r-integral INSIDE the (θ, φ) sphere integral, integrate r² quintic''(r-M) by parts in r ∈ [M, M+1]!
  have hswap_r :
      (∫ r in M..(M + 1), ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        h_sh (r • sphereDir θ φ) * ((r ^ 2 * Real.sin θ : ℝ) : ℂ)) =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        (∫ r in M..(M + 1), h_sh (r • sphereDir θ φ) * ((r ^ 2 : ℝ) : ℂ)) * (Real.sin θ : ℂ) := by
    have hcont3 : Continuous (fun q : E3 => h_sh (sphMap q) * ((q 0 ^ 2 * Real.sin (q 1) : ℝ) : ℂ)) :=
      (hh_sh_cont.comp continuous_sphMap).mul (Complex.continuous_ofReal.comp
        (((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).mul
          (Real.continuous_sin.comp (EuclideanSpace.proj (1 : Fin 3)).continuous)))
    have h1 := swap_xy_inner (a₀ := M) (b₀ := M + 1) (a₁ := 0) (b₁ := Real.pi) (a₂ := -Real.pi) (b₂ := Real.pi)
      hcont3.continuousOn
    simp only [sphMap_mk3, mk3_apply_zero, mk3_apply_one] at h1
    rw [h1]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have h2 := swap_yz (a₀ := 0) (b₀ := Real.pi) (a₁ := M) (b₁ := M + 1) (a₂ := -Real.pi) (b₂ := Real.pi)
      (F := fun q => h_sh (q 1 • sphereDir (q 0) (q 2)) * ((q 1 ^ 2 * Real.sin (q 0) : ℝ) : ℂ))
      (by
        have hc : Continuous (fun q : E3 => h_sh (q 1 • sphereDir (q 0) (q 2)) * ((q 1 ^ 2 * Real.sin (q 0) : ℝ) : ℂ)) :=
          (hh_sh_cont.comp ((EuclideanSpace.proj (1 : Fin 3)).continuous.smul
            (continuous_sphereDir.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk
              (EuclideanSpace.proj (2 : Fin 3)).continuous)))).mul
            (Complex.continuous_ofReal.comp (((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2).mul
              (Real.continuous_sin.comp (EuclideanSpace.proj (0 : Fin 3)).continuous)))
        exact hc.continuousOn) hθ
    simp only [mk3_apply_zero, mk3_apply_one, mk3_apply_two] at h2
    rw [h2]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun r _ => ?_
    push_cast; ring
  rw [hswap_r]
  -- For each fixed (θ, φ), compute the 1D r-integral by integration by parts!
  have h1d_ibp : ∀ θ φ : ℝ,
      (∫ r in M..(M + 1), h_sh (r • sphereDir θ φ) * ((r ^ 2 : ℝ) : ℂ)) =
      ∫ r in M..(M + 1), (quintic' (r - M) : ℂ) * ((r : ℂ) ^ 2) *
        (helmPhiRad k (r • sphereDir θ φ - x) * (radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)) -
        (fderiv ℝ (helmPhiRad k) (r • sphereDir θ φ - x) (sphereDir θ φ) - Complex.I * (k : ℂ) * helmPhiRad k (r • sphereDir θ φ - x)) *
          v (r • sphereDir θ φ)) := by
    intro θ φ
    let dir := sphereDir θ φ
    have hω : ‖dir‖ = 1 := norm_sphereDir θ φ
    -- Define antiderivative U(r) := quintic'(r - M) * r² * Φ_+(r dir - x) * v(r dir), vanishing at r = M and r = M + 1!
    let U : ℝ → ℂ := fun r => (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * helmPhiRad k (r • dir - x) * v (r • dir)
    have hU_deriv : ∀ r ∈ Set.uIcc M (M + 1),
        HasDerivAt U
          (((r ^ 2 * quintic'' (r - M) + 2 * r * quintic' (r - M) : ℝ) : ℂ) * helmPhiRad k (r • dir - x) * v (r • dir) +
          (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * fderiv ℝ (helmPhiRad k) (r • dir - x) dir * v (r • dir) +
          (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * helmPhiRad k (r • dir - x) * radDeriv v (r • dir)) r := by
      intro r hr
      rw [Set.uIcc_of_le (by linarith)] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le hM_pos hr.1
      have hne_rx : r • dir - x ≠ 0 := by
        intro h0
        have h1 : r • dir = x := sub_eq_zero.mp h0
        have h2 : ‖r • dir‖ = r := norm_smul_sphereDir hr_pos.le θ φ
        rw [h1] at h2; linarith [hr.1]
      have hd_q : HasDerivAt (fun t : ℝ => (quintic' (t - M) : ℂ)) ((quintic'' (r - M) : ℝ) : ℂ) r :=
        ((hasDerivAt_quintic' (r - M)).comp_sub_const r M).ofReal_comp
      have hd_r2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (r : ℂ)) r :=
        (((hasDerivAt_id r).ofReal_comp).pow 2).congr_deriv (by simp)
      have hd_phi : HasDerivAt (fun t : ℝ => helmPhiRad k (t • dir - x))
          (fderiv ℝ (helmPhiRad k) (r • dir - x) dir) r := by
        have hf := ((contDiffAt_helmPhiRad (k := k) hne_rx).differentiableAt (by norm_num)).hasFDerivAt
        have hg : HasDerivAt (fun t : ℝ => t • dir - x) dir r := by
          simpa using ((hasDerivAt_id r).smul_const dir).sub_const x
        exact hf.comp_hasDerivAt r hg
      have hd_v : HasDerivAt (fun t : ℝ => v (t • dir)) (radDeriv v (r • dir)) r := by
        have hnorm : R < ‖r • dir‖ := by rw [norm_smul_sphereDir hr_pos.le θ φ]; linarith [hr.1]
        have hf := (hv_cd (r • dir) hnorm).differentiableAt (by norm_num) |>.hasFDerivAt
        have hg : HasDerivAt (fun t : ℝ => t • dir) dir r := by simpa using (hasDerivAt_id r).smul_const dir
        have hrad_eq : radDeriv v (r • dir) = fderiv ℝ v (r • dir) dir := by
          unfold radDeriv
          rw [norm_smul_sphereDir hr_pos.le θ φ, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        rw [hrad_eq]
        exact hf.comp_hasDerivAt r hg
      exact (((hd_q.mul hd_r2).mul hd_phi).mul hd_v).congr_deriv (by simp only [Pi.mul_apply]; push_cast; ring)
    have hc_int : ContinuousOn (fun r : ℝ =>
        (((r ^ 2 * quintic'' (r - M) + 2 * r * quintic' (r - M) : ℝ) : ℂ) * helmPhiRad k (r • dir - x) * v (r • dir) +
        (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * fderiv ℝ (helmPhiRad k) (r • dir - x) dir * v (r • dir) +
        (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * helmPhiRad k (r • dir - x) * radDeriv v (r • dir))) (Set.uIcc M (M + 1)) := by
      intro r hr
      rw [Set.uIcc_of_le (by linarith)] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le hM_pos hr.1
      have hne_rx : r • dir - x ≠ 0 := by
        intro h0; have h1 : r • dir = x := sub_eq_zero.mp h0
        have h2 : ‖r • dir‖ = r := norm_smul_sphereDir hr_pos.le θ φ; rw [h1] at h2; linarith [hr.1]
      have hnorm : R < ‖r • dir‖ := by rw [norm_smul_sphereDir hr_pos.le θ φ]; linarith [hr.1]
      have hc1 : ContinuousAt (fun t : ℝ => ((t ^ 2 * quintic'' (t - M) + 2 * t * quintic' (t - M) : ℝ) : ℂ)) r :=
        (Complex.continuous_ofReal.comp
          (((continuous_id.pow 2).mul (continuous_quintic''.comp (continuous_id.sub continuous_const))).add
            ((continuous_const.mul continuous_id).mul
              ((contDiff_quintic.continuous_deriv (by norm_num) |>.congr fun s => (hasDerivAt_quintic s).deriv).comp
                (continuous_id.sub continuous_const))))).continuousAt
      have hc2 : ContinuousAt (fun t : ℝ => (quintic' (t - M) : ℂ)) r :=
        (Complex.continuous_ofReal.comp
          (((contDiff_quintic.continuous_deriv (by norm_num) |>.congr fun s => (hasDerivAt_quintic s).deriv).comp
            (continuous_id.sub continuous_const)))).continuousAt
      have hc_phi : ContinuousAt (fun t : ℝ => helmPhiRad k (t • dir - x)) r :=
        ContinuousAt.comp (g := helmPhiRad k) (f := fun t : ℝ => t • dir - x)
          (contDiffAt_helmPhiRad (k := k) hne_rx).continuousAt
          ((continuous_id.smul continuous_const).sub continuous_const).continuousAt
      have hc_dphi : ContinuousAt (fun t : ℝ => fderiv ℝ (helmPhiRad k) (t • dir - x) dir) r :=
        ContinuousAt.comp (g := fun p : E3 => fderiv ℝ (helmPhiRad k) p dir) (f := fun t : ℝ => t • dir - x)
          (((ContinuousLinearMap.apply ℝ ℂ dir).continuous.continuousAt).comp
            ((contDiffAt_helmPhiRad (k := k) hne_rx).continuousAt_fderiv (by simp)))
          ((continuous_id.smul continuous_const).sub continuous_const).continuousAt
      have hc_v : ContinuousAt (fun t : ℝ => v (t • dir)) r :=
        ContinuousAt.comp (g := v) (f := fun t : ℝ => t • dir)
          (hv_cd (r • dir) hnorm).continuousAt (continuous_id.smul continuous_const).continuousAt
      have hc_rad : ContinuousAt (fun t : ℝ => radDeriv v (t • dir)) r := by
        have hev : (fun t : ℝ => radDeriv v (t • dir)) =ᶠ[𝓝 r] fun t => fderiv ℝ v (t • dir) dir := by
          filter_upwards [Ioi_mem_nhds hr_pos] with t (ht : 0 < t)
          unfold radDeriv; rw [norm_smul_sphereDir ht.le θ φ, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
        exact (ContinuousAt.comp (g := fun p : E3 => fderiv ℝ v p dir) (f := fun t : ℝ => t • dir)
          (((ContinuousLinearMap.apply ℝ ℂ dir).continuous.continuousAt).comp
            ((hv_cd (r • dir) hnorm).continuousAt_fderiv (by norm_num)))
          (continuous_id.smul continuous_const).continuousAt).congr hev.symm
      exact ((((hc1.mul hc_phi).mul hc_v).add
        (((hc2.mul (Complex.continuous_ofReal.continuousAt.pow 2)).mul hc_dphi).mul hc_v)).add
        (((hc2.mul (Complex.continuous_ofReal.continuousAt.pow 2)).mul hc_phi).mul hc_rad)).continuousWithinAt
    have hU_int : (∫ r in M..(M + 1),
        (((r ^ 2 * quintic'' (r - M) + 2 * r * quintic' (r - M) : ℝ) : ℂ) * helmPhiRad k (r • dir - x) * v (r • dir) +
        (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * fderiv ℝ (helmPhiRad k) (r • dir - x) dir * v (r • dir) +
        (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * helmPhiRad k (r • dir - x) * radDeriv v (r • dir))) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hU_deriv hc_int.intervalIntegrable]
      simp [U, quintic']
    -- Now rewrite LHS as ∫_{M}^{M+1} (h_sh * r² - U'(r)) dr using Ioo
    have hsh_no_sin : ∀ r ∈ Set.Ioo M (M + 1),
        h_sh (r • dir) * ((r ^ 2 : ℝ) : ℂ) -
        (((r ^ 2 * quintic'' (r - M) + 2 * r * quintic' (r - M) : ℝ) : ℂ) * helmPhiRad k (r • dir - x) * v (r • dir) +
        (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * fderiv ℝ (helmPhiRad k) (r • dir - x) dir * v (r • dir) +
        (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * helmPhiRad k (r • dir - x) * radDeriv v (r • dir)) =
        (quintic' (r - M) : ℂ) * ((r : ℂ) ^ 2) *
          (helmPhiRad k (r • dir - x) * (radDeriv v (r • dir) - Complex.I * (k : ℂ) * v (r • dir)) -
          (fderiv ℝ (helmPhiRad k) (r • dir - x) dir - Complex.I * (k : ℂ) * helmPhiRad k (r • dir - x)) * v (r • dir)) := by
      intro r hr
      rw [hsh_formula r hr θ φ]
      push_cast; ring
    have hsub_int : (∫ r in M..(M + 1), h_sh (r • dir) * ((r ^ 2 : ℝ) : ℂ)) =
        ∫ r in M..(M + 1), (h_sh (r • dir) * ((r ^ 2 : ℝ) : ℂ) -
          (((r ^ 2 * quintic'' (r - M) + 2 * r * quintic' (r - M) : ℝ) : ℂ) * helmPhiRad k (r • dir - x) * v (r • dir) +
          (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * fderiv ℝ (helmPhiRad k) (r • dir - x) dir * v (r • dir) +
          (quintic' (r - M) : ℂ) * (r : ℂ) ^ 2 * helmPhiRad k (r • dir - x) * radDeriv v (r • dir))) := by
      have hi1 : IntervalIntegrable (fun r : ℝ => h_sh (r • dir) * ((r ^ 2 : ℝ) : ℂ)) volume M (M + 1) :=
        ((hh_sh_cont.comp (continuous_id.smul continuous_const)).mul
          (Complex.continuous_ofReal.comp (continuous_id.pow 2))).intervalIntegrable M (M + 1)
      rw [intervalIntegral.integral_sub hi1 hc_int.intervalIntegrable, hU_int, sub_zero]
    rw [hsub_int, intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hsh_no_sin
  -- Pointwise norm estimate on the IBP integrand for r ∈ [M, M+1]!
  have hibp_est : ∀ r ∈ Set.Icc M (M + 1), ∀ θ φ : ℝ,
      ‖(quintic' (r - M) : ℂ) * ((r : ℂ) ^ 2) *
        (helmPhiRad k (r • sphereDir θ φ - x) *
          (radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)) -
        (fderiv ℝ (helmPhiRad k) (r • sphereDir θ φ - x) (sphereDir θ φ) -
          Complex.I * (k : ℂ) * helmPhiRad k (r • sphereDir θ φ - x)) * v (r • sphereDir θ φ))‖ ≤
      (30 * δ_rad / (2 * Real.pi)) + (30 * (2 * k * ‖x‖ + 1) / Real.pi) * ‖v (r • sphereDir θ φ)‖ := by
    intro r hr θ φ
    have hr_pos : 0 < r := lt_of_lt_of_le hM_pos hr.1
    have h1 := hR_rad (r • sphereDir θ φ) (by rw [norm_smul_sphereDir hr_pos.le]; linarith [hr.1])
    have hrad_eq : (fderiv ℝ v (r • sphereDir θ φ)) (‖r • sphereDir θ φ‖⁻¹ • (r • sphereDir θ φ)) =
        radDeriv v (r • sphereDir θ φ) := rfl
    rw [hrad_eq, norm_smul_sphereDir hr_pos.le] at h1
    exact exterior_ibp_est hk hr_pos hδ_rad_pos (by linarith [hr.1]) θ φ h1
  -- Integrate the bound over (θ, φ) ∈ [0, π] × [-π, π] and r ∈ [M, M+1], using Cauchy-Schwarz on sphIntR r ‖v‖!
  let A_rad : ℝ := 30 * δ_rad / (2 * Real.pi)
  let B_rad : ℝ := 30 * (2 * k * ‖x‖ + 1) / Real.pi
  have hnorm_shell :
      ‖∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        (∫ r in M..(M + 1), h_sh (r • sphereDir θ φ) * ((r ^ 2 : ℝ) : ℂ)) * (Real.sin θ : ℂ)‖ ≤
      4 * Real.pi * A_rad + B_rad * (Real.sqrt (4 * Real.pi * C_L2) / M) :=
    exterior_shell_norm_bound hR₀_R hC_L2_nn hM_pos (by dsimp only [R₁] at hM_x; linarith [norm_nonneg x])
      (by unfold B_rad; positivity) hv_cd hL2 h1d_ibp hibp_est
  -- Finally verify 4π A_rad + B_rad * √(4π C_L2) / M < ε!
  have h1_lt : 4 * Real.pi * A_rad < ε / 2 := by
    have hA_eq : 4 * Real.pi * A_rad = 60 * δ_rad := by unfold A_rad; field_simp [Real.pi_ne_zero]; ring
    rw [hA_eq]
    have hle : δ_rad ≤ ε / (1000 * (k + 1) * (1 + Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi)) := min_le_right _ _
    have hden : 1 ≤ (k + 1) * (1 + Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi) := by
      nlinarith [Real.sqrt_nonneg (4 * Real.pi * C_L2), Real.pi_pos]
    have hden_pos : 0 < 1000 * (k + 1) * (1 + Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi) := by positivity
    calc 60 * δ_rad ≤ 60 * (ε / (1000 * (k + 1) * (1 + Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi))) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
      _ ≤ 60 * (ε / 1000) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_left hε.le (by norm_num) (by nlinarith)
      _ < ε / 2 := by linarith
  have h2_lt : B_rad * (Real.sqrt (4 * Real.pi * C_L2) / M) < ε / 2 := by
    have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hB_le : B_rad ≤ 60 * (1 + k * (‖x‖ + 1) + ‖x‖ + 1) := by
      unfold B_rad
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three, hk.le, norm_nonneg x, mul_nonneg hk.le (norm_nonneg x)]
    have hnum_pos : 0 < 1000 * (1 + k * (‖x‖ + 1) + ‖x‖ + 1) * (Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi + 1) := by
      positivity
    have hM_gt : (1000 * (1 + k * (‖x‖ + 1) + ‖x‖ + 1) * (Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi + 1)) / ε < M := by
      linarith
    have hprod_lt : B_rad * Real.sqrt (4 * Real.pi * C_L2) < (ε / 2) * M := by
      have h1 : B_rad * Real.sqrt (4 * Real.pi * C_L2) ≤
          60 * (1 + k * (‖x‖ + 1) + ‖x‖ + 1) * (Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi + 1) := by
        have hsqrt_le : Real.sqrt (4 * Real.pi * C_L2) ≤ Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi + 1 := by
          linarith [Real.pi_pos]
        exact mul_le_mul hB_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      have h2 : 1000 * (1 + k * (‖x‖ + 1) + ‖x‖ + 1) * (Real.sqrt (4 * Real.pi * C_L2) + 4 * Real.pi + 1) < ε * M := by
        have := (div_lt_iff₀ hε).mp hM_gt
        linarith
      linarith
    rw [← mul_div_assoc, div_lt_iff₀ hM_pos]
    exact hprod_lt
  linarith



-- ============================================================================
-- Part 10 (H1): Uniform O(1/r²) decay from exterior volume potential + zero far-field
-- ============================================================================

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hderiv : ∀ t ∈ Set.uIcc b a,
      HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
      exact (hid.const_mul Complex.I).congr_deriv (by ring)
    exact (Complex.hasDerivAt_exp _).comp t h1 |>.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ))) volume b a :=
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable b a
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [← hftc]
  have hbound : ∀ t ∈ Set.uIoc b a, ‖Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ 1 := fun t _ => by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  simpa [one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma norm_boxInt_le {a₀ b₀ a₁ b₁ a₂ b₂ C : ℝ}
    (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (_hC : 0 ≤ C)
    {F : E3 → ℂ} (hF : ∀ p ∈ boxSet a₀ b₀ a₁ b₁ a₂ b₂, ‖F p‖ ≤ C) :
    ‖boxInt a₀ b₀ a₁ b₁ a₂ b₂ F‖ ≤ C * (b₀ - a₀) * (b₁ - a₁) * (b₂ - a₂) := by
  unfold boxInt
  have h_inner2 : ∀ x ∈ Set.uIoc a₀ b₀, ∀ y ∈ Set.uIoc a₁ b₁,
      ‖∫ z in a₂..b₂, F (mk3 x y z)‖ ≤ C * (b₂ - a₂) := by
    intro x hx y hy
    have hbd : ∀ z ∈ Set.uIoc a₂ b₂, ‖F (mk3 x y z)‖ ≤ C := fun z hz =>
      hF (mk3 x y z) ⟨by simpa [mk3_apply_zero] using Set.uIoc_subset_uIcc hx,
                      by simpa [mk3_apply_one] using Set.uIoc_subset_uIcc hy,
                      by simpa [mk3_apply_two] using Set.uIoc_subset_uIcc hz⟩
    simpa [abs_of_nonneg (sub_nonneg.mpr h2)] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have h_inner1 : ∀ x ∈ Set.uIoc a₀ b₀,
      ‖∫ y in a₁..b₁, ∫ z in a₂..b₂, F (mk3 x y z)‖ ≤ C * (b₂ - a₂) * (b₁ - a₁) := by
    intro x hx
    simpa [abs_of_nonneg (sub_nonneg.mpr h1)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (h_inner2 x hx)
  have h_outer : ‖∫ x in a₀..b₀, ∫ y in a₁..b₁, ∫ z in a₂..b₂, F (mk3 x y z)‖ ≤
      C * (b₂ - a₂) * (b₁ - a₁) * (b₀ - a₀) := by
    simpa [abs_of_nonneg (sub_nonneg.mpr h0)] using
      intervalIntegral.norm_integral_le_of_norm_le_const h_inner1
  linarith [h_outer]

private lemma boxInt_const_mul {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (c : ℂ) (F : E3 → ℂ) :
    boxInt a₀ b₀ a₁ b₁ a₂ b₂ (fun p => c * F p) = c * boxInt a₀ b₀ a₁ b₁ a₂ b₂ F := by
  unfold boxInt
  simp_rw [intervalIntegral.integral_const_mul]

private lemma uniform_decay_of_zero_farField {k R : ℝ} (hk : 0 < k)
    {v : E3 → ℂ}
    (hv_cd : ∀ x : E3, R < ‖x‖ → ContDiffAt ℝ 2 v x)
    (hv_helm : ∀ x : E3, R < ‖x‖ → Δ v x + (k : ℂ) ^ 2 * v x = 0)
    (hv_rad : IsRadiating k v)
    (hv_ff : ∀ w : E3, ‖w‖ = 1 → HasFarField k v w 0) :
    ∃ R₂ C₁ : ℝ, max R 1 + 2 < R₂ ∧ 0 < C₁ ∧
      ∀ r : ℝ, R₂ ≤ r → ∀ dir : E3, ‖dir‖ = 1 → ‖v (r • dir)‖ ≤ C₁ / r ^ 2 := by
  obtain ⟨R₁, hR₁_gt, g, hg_cont, hg_zero, hv_rep⟩ :=
    exterior_volume_potential hk hv_cd hv_helm hv_rad
  have hR₁_pos : 0 < R₁ := by linarith [le_max_right R 1]
  -- Compact bound M_g for ‖g‖ on [-R₁, R₁]³
  have hbox_comp : IsCompact (boxSet (-R₁) R₁ (-R₁) R₁ (-R₁) R₁) := isCompact_boxSet _ _ _ _ _ _
  have hbox_ne : (boxSet (-R₁) R₁ (-R₁) R₁ (-R₁) R₁).Nonempty := by
    refine ⟨0, ?_, ?_, ?_⟩ <;> simp [hR₁_pos.le]
  obtain ⟨y_max, _, hy_max⟩ :=
    hbox_comp.exists_isMaxOn hbox_ne (continuous_norm.comp hg_cont).continuousOn
  let M_g : ℝ := ‖g y_max‖ + 1
  have hM_g_pos : 0 < M_g := by positivity
  have hg_le : ∀ y ∈ boxSet (-R₁) R₁ (-R₁) R₁ (-R₁) R₁, ‖g y‖ ≤ M_g := fun y hy => by
    have h1 : ‖g y‖ ≤ ‖g y_max‖ := hy_max hy
    dsimp only [M_g]; linarith
  -- Define R₂ := 3 * R₁ + 2 and explicit far-field integral A_g dir
  let R₂ : ℝ := 3 * R₁ + 2
  have hR₂_gt : max R 1 + 2 < R₂ := by dsimp only [R₂]; linarith
  have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; linarith
  let A_g : E3 → ℂ := fun dir =>
    -((1 / (4 * Real.pi) : ℝ) : ℂ) *
      boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁
        (fun y => Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) * g y)
  let K_ker : ℝ := (3 / 2) * (k * R₁ ^ 2 + R₁) / (4 * Real.pi)
  have hK_ker_pos : 0 < K_ker := by dsimp only [K_ker]; positivity
  let C₁ : ℝ := K_ker * M_g * (2 * R₁) ^ 3 + 1
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  -- Core uniform kernel estimate for r ≥ R₂, ‖dir‖ = 1, y ∈ [-R₁, R₁]³
  have h_asymp : ∀ r : ℝ, R₂ ≤ r → ∀ dir : E3, ‖dir‖ = 1 →
      ‖v (r • dir) - (Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) / (r : ℂ)) * A_g dir‖ ≤ C₁ / r ^ 2 := by
    intro r hr dir hω
    have hr_pos : 0 < r := lt_of_lt_of_le hR₂_pos hr
    have hnorm_rw : ‖r • dir‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hω, mul_one]
    have hv_eq : v (r • dir) =
        -boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁ (fun y => helmPhiRad k (y - r • dir) * g y) :=
      hv_rep (r • dir) (by rw [hnorm_rw]; dsimp only [R₂] at hr; linarith)
    let c_fac : ℂ := Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ))
    have hA_rewrite : (Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) / (r : ℂ)) * A_g dir =
        -boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁
          (fun y => c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) * g y) := by
      dsimp only [A_g, c_fac]
      rw [show (Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) / (r : ℂ)) *
          (-((1 / (4 * Real.pi) : ℝ) : ℂ) *
            boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁
              (fun y => Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) * g y)) =
          -(Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ)) *
            boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁
              (fun y => Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) * g y)) by
            push_cast; ring]
      rw [← boxInt_const_mul]
      congr 1; unfold boxInt
      refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
        intervalIntegral.integral_congr fun z _ => by ring
    have hcont1 : ContinuousOn (fun y => helmPhiRad k (y - r • dir) * g y)
        (boxSet (-R₁) R₁ (-R₁) R₁ (-R₁) R₁) := by
      intro y hy
      have hy_le : ‖y‖ < r := by
        have hbox_le : ∀ i : Fin 3, |y i| ≤ R₁ := by
          intro i; fin_cases i
          · exact abs_le.mpr (by simpa [boxSet, Set.uIcc_of_le (by linarith : -R₁ ≤ R₁)] using hy.1)
          · exact abs_le.mpr (by simpa [boxSet, Set.uIcc_of_le (by linarith : -R₁ ≤ R₁)] using hy.2.1)
          · exact abs_le.mpr (by simpa [boxSet, Set.uIcc_of_le (by linarith : -R₁ ≤ R₁)] using hy.2.2)
        have hsq : ‖y‖ ^ 2 ≤ 3 * R₁ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          have h0 := abs_le.mp (hbox_le 0)
          have h1 := abs_le.mp (hbox_le 1)
          have h2 := abs_le.mp (hbox_le 2)
          nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
        nlinarith [norm_nonneg y, hR₁_pos, hr]
      have hne : y - r • dir ≠ 0 := by
        intro h0; have : y = r • dir := sub_eq_zero.mp h0; rw [this, hnorm_rw] at hy_le; linarith
      exact ((ContinuousAt.comp (g := helmPhiRad k) (f := fun p : E3 => p - r • dir)
        (contDiffAt_helmPhiRad (k := k) hne).continuousAt
        (continuousAt_id.sub continuousAt_const)).mul hg_cont.continuousAt).continuousWithinAt
    have hcont2 : ContinuousOn
        (fun y => c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) * g y)
        (boxSet (-R₁) R₁ (-R₁) R₁ (-R₁) R₁) :=
      ((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.inner continuous_id)))).neg))).mul hg_cont).continuousOn
    have hdiff_eq : v (r • dir) - (Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) / (r : ℂ)) * A_g dir =
        -boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁
          (fun y => (helmPhiRad k (y - r • dir) -
            c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ)))) * g y) := by
      rw [hv_eq, hA_rewrite]
      have hcont2_neg : ContinuousOn
          (fun y => -(c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) * g y))
          (boxSet (-R₁) R₁ (-R₁) R₁ (-R₁) R₁) := hcont2.neg
      have hsub := boxInt_add hcont1 hcont2_neg
      have hneg : boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁
          (fun y => -(c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) * g y)) =
          -boxInt (-R₁) R₁ (-R₁) R₁ (-R₁) R₁
            (fun y => c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) * g y) := by
        have h1 := boxInt_const_mul (a₀ := -R₁) (b₀ := R₁) (a₁ := -R₁) (b₁ := R₁) (a₂ := -R₁) (b₂ := R₁)
          (-1 : ℂ) (fun y => c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) * g y)
        simpa using h1
      rw [hneg] at hsub
      have hpt : (fun y => (helmPhiRad k (y - r • dir) -
            c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ)))) * g y) =
          fun y => helmPhiRad k (y - r • dir) * g y +
            -(c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) * g y) := by
        funext y; ring
      rw [hpt, hsub]; ring
    rw [hdiff_eq, norm_neg]
    have hpt_bd : ∀ y ∈ boxSet (-R₁) R₁ (-R₁) R₁ (-R₁) R₁,
        ‖(helmPhiRad k (y - r • dir) -
          c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ)))) * g y‖ ≤
          (K_ker / r ^ 2) * M_g := by
      intro y hy
      by_cases hyR : R₁ ≤ ‖y‖
      · rw [hg_zero y hyR, mul_zero, norm_zero]; positivity
      · push Not at hyR
        let d : ℝ := ‖y - r • dir‖
        let s : ℝ := r - inner ℝ dir y
        have hinner_abs : |inner ℝ dir y| ≤ R₁ := by
          have hcs := abs_real_inner_le_norm dir y
          rw [hω, one_mul] at hcs; linarith
        have hd_lo : (2 / 3) * r ≤ d := by
          have hrev := norm_sub_norm_le (r • dir) y
          rw [hnorm_rw, norm_sub_rev] at hrev
          dsimp only [d, R₂] at hr ⊢; linarith
        have hd_pos : 0 < d := by linarith
        have hs_lo : (2 / 3) * r ≤ s := by
          have := (abs_le.mp hinner_abs).2
          dsimp only [s, R₂] at hr ⊢; linarith
        have hds_lo : r ≤ d + s := by linarith
        have hd2_eq : d ^ 2 = r ^ 2 - 2 * r * inner ℝ dir y + ‖y‖ ^ 2 := by
          dsimp only [d]
          rw [norm_sub_sq_real, hnorm_rw, real_inner_smul_right, real_inner_comm]
          ring
        have hdiff_sq : |d ^ 2 - s ^ 2| ≤ R₁ ^ 2 := by
          have heq : d ^ 2 - s ^ 2 = ‖y‖ ^ 2 - (inner ℝ dir y) ^ 2 := by
            rw [hd2_eq]; dsimp only [s]; ring
          rw [heq, abs_le]
          have hcs := abs_real_inner_le_norm dir y
          rw [hω, one_mul] at hcs
          have hsq_in : (inner ℝ dir y) ^ 2 ≤ ‖y‖ ^ 2 := by
            rw [← sq_abs (inner ℝ dir y)]
            exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
          constructor <;> nlinarith [sq_nonneg (inner ℝ dir y), norm_nonneg y]
        have hds_est : |d - s| ≤ R₁ ^ 2 / r := by
          have hfac : |d - s| * (d + s) = |d ^ 2 - s ^ 2| := by
            rw [show d ^ 2 - s ^ 2 = (d - s) * (d + s) by ring, abs_mul,
              abs_of_pos (by linarith : 0 < d + s)]
          rw [le_div_iff₀ hr_pos]
          calc |d - s| * r ≤ |d - s| * (d + s) := mul_le_mul_of_nonneg_left hds_lo (abs_nonneg _)
            _ = |d ^ 2 - s ^ 2| := hfac
            _ ≤ R₁ ^ 2 := hdiff_sq
        have hdr_abs : |r - d| ≤ R₁ := by
          have h1 := abs_norm_sub_norm_le (r • dir) (r • dir - y)
          rw [sub_sub_cancel, hnorm_rw, norm_sub_rev (r • dir) y] at h1
          exact h1.trans hyR.le
        have hinv_est : |1 / d - 1 / r| ≤ (3 / 2) * R₁ / r ^ 2 := by
          rw [one_div, one_div, inv_sub_inv hd_pos.ne' hr_pos.ne', abs_div,
            abs_of_pos (mul_pos hd_pos hr_pos)]
          have hden : (2 / 3) * r ^ 2 ≤ d * r := by nlinarith
          calc |r - d| / (d * r) ≤ R₁ / (d * r) := div_le_div_of_nonneg_right hdr_abs (by positivity)
            _ ≤ R₁ / ((2 / 3) * r ^ 2) := div_le_div_of_nonneg_left hR₁_pos.le (by positivity) hden
            _ = (3 / 2) * R₁ / r ^ 2 := by ring
        have hker_eq : helmPhiRad k (y - r • dir) -
            c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) =
            ((1 / (4 * Real.pi) : ℝ) : ℂ) *
              ((Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) - Complex.exp (Complex.I * ((k * s : ℝ) : ℂ))) / (d : ℂ) +
               Complex.exp (Complex.I * ((k * s : ℝ) : ℂ)) * (((1 / d - 1 / r : ℝ) : ℂ))) := by
          rw [helmPhiRad_eq_exp]
          dsimp only [c_fac, d, s]
          have hexp_mul : Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ))) =
              Complex.exp (Complex.I * ((k * (r - inner ℝ dir y) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have hd_ne : (‖y - r • dir‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hk_mul : Complex.I * (k : ℂ) * (‖y - r • dir‖ : ℂ) =
              Complex.I * ((k * ‖y - r • dir‖ : ℝ) : ℂ) := by push_cast; ring
          rw [hk_mul, div_mul_eq_mul_div, hexp_mul]
          push_cast
          field_simp [hd_ne, hr_ne, hpi_ne]
          ring
        have hker_bd : ‖helmPhiRad k (y - r • dir) -
            c_fac * Complex.exp (-(Complex.I * ((k * inner ℝ dir y : ℝ) : ℂ)))‖ ≤ K_ker / r ^ 2 := by
          rw [hker_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hterm1 : ‖(Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((k * s : ℝ) : ℂ))) / (d : ℂ)‖ ≤
              (3 / 2) * k * R₁ ^ 2 / r ^ 2 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
            have hnum : ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
                Complex.exp (Complex.I * ((k * s : ℝ) : ℂ))‖ ≤ k * R₁ ^ 2 / r := by
              calc _ ≤ |k * d - k * s| := norm_exp_I_mul_sub_le (k * d) (k * s)
                _ = k * |d - s| := by rw [← mul_sub, abs_mul, abs_of_pos hk]
                _ ≤ k * (R₁ ^ 2 / r) := mul_le_mul_of_nonneg_left hds_est hk.le
                _ = k * R₁ ^ 2 / r := by ring
            calc _ ≤ (k * R₁ ^ 2 / r) / d := div_le_div_of_nonneg_right hnum hd_pos.le
              _ ≤ (k * R₁ ^ 2 / r) / ((2 / 3) * r) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hd_lo
              _ = (3 / 2) * k * R₁ ^ 2 / r ^ 2 := by field_simp [hr_pos.ne']
          have hterm2 : ‖Complex.exp (Complex.I * ((k * s : ℝ) : ℂ)) * (((1 / d - 1 / r : ℝ) : ℂ))‖ ≤
              (3 / 2) * R₁ / r ^ 2 := by
            rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs]
            exact hinv_est
          have htri := norm_add_le
            ((Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) - Complex.exp (Complex.I * ((k * s : ℝ) : ℂ))) / (d : ℂ))
            (Complex.exp (Complex.I * ((k * s : ℝ) : ℂ)) * (((1 / d - 1 / r : ℝ) : ℂ)))
          calc (1 / (4 * Real.pi)) * ‖_‖ ≤
              (1 / (4 * Real.pi)) * ((3 / 2) * k * R₁ ^ 2 / r ^ 2 + (3 / 2) * R₁ / r ^ 2) :=
              mul_le_mul_of_nonneg_left (htri.trans (add_le_add hterm1 hterm2)) (by positivity)
            _ = K_ker / r ^ 2 := by dsimp only [K_ker]; ring
        rw [norm_mul]
        exact mul_le_mul hker_bd (hg_le y hy) (norm_nonneg _) (by positivity)
    have hbox_bd := norm_boxInt_le (by linarith : -R₁ ≤ R₁) (by linarith) (by linarith)
      (by positivity : 0 ≤ (K_ker / r ^ 2) * M_g) hpt_bd
    have hvol : (K_ker / r ^ 2) * M_g * (R₁ - -R₁) * (R₁ - -R₁) * (R₁ - -R₁) ≤ C₁ / r ^ 2 := by
      dsimp only [C₁]
      have h1 : (K_ker / r ^ 2) * M_g * (R₁ - -R₁) * (R₁ - -R₁) * (R₁ - -R₁) =
          (K_ker * M_g * (2 * R₁) ^ 3) / r ^ 2 := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)
    exact hbox_bd.trans hvol
  -- Show A_g dir = 0 for every ‖dir‖ = 1 using HasFarField k v dir 0!
  have hAg_zero : ∀ dir : E3, ‖dir‖ = 1 → A_g dir = 0 := by
    intro dir hω
    have hlim1 : Tendsto (fun r : ℝ =>
        (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) * v (r • dir))
        atTop (𝓝 (A_g dir)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max R₂ (C₁ / ε + 1), fun r hr => ?_⟩
      have hrR₂ : R₂ ≤ r := (le_max_left _ _).trans hr
      have hr_pos : 0 < r := lt_of_lt_of_le hR₂_pos hrR₂
      have hr_gt : C₁ / ε < r := by linarith [(le_max_right R₂ (C₁ / ε + 1)).trans hr]
      rw [dist_eq_norm]
      have hfac : (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) * v (r • dir) - A_g dir =
          ((r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ)))) *
            (v (r • dir) - (Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) / (r : ℂ)) * A_g dir) := by
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        have hexp_inv : Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
            Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) = 1 := by
          rw [← Complex.exp_add, show -(Complex.I * (k : ℂ) * (r : ℂ)) + Complex.I * ((k * r : ℝ) : ℂ) = 0 by
            push_cast; ring, Complex.exp_zero]
        calc _ = (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) * v (r • dir) -
              ((r : ℂ) / (r : ℂ)) * (Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
                Complex.exp (Complex.I * ((k * r : ℝ) : ℂ))) * A_g dir := by
              rw [div_self hr_ne, hexp_inv]; ring
          _ = _ := by ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hexp_n : ‖Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ)))‖ = 1 := by
        rw [show -(Complex.I * (k : ℂ) * (r : ℂ)) = (((-(k * r)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hexp_n, mul_one]
      calc r * ‖v (r • dir) - (Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) / (r : ℂ)) * A_g dir‖ ≤
          r * (C₁ / r ^ 2) := mul_le_mul_of_nonneg_left (h_asymp r hrR₂ dir hω) hr_pos.le
        _ = C₁ / r := by field_simp [hr_pos.ne']
        _ < ε := (div_lt_iff₀ hr_pos).mpr (((div_lt_iff₀ hε).mp hr_gt).trans_eq (mul_comm r ε))
    have hlim2 : Tendsto (fun r : ℝ =>
        (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) * v (r • dir))
        atTop (𝓝 0) := by
      have hff := hv_ff dir hω
      unfold HasFarField at hff
      have h0 : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hlim := hff.trans_tendsto h0
      simpa using hlim
    exact tendsto_nhds_unique hlim1 hlim2
  refine ⟨R₂, C₁, hR₂_gt, hC₁_pos, fun r hr dir hω => ?_⟩
  have h1 := h_asymp r hr dir hω
  rw [hAg_zero dir hω, mul_zero, sub_zero] at h1
  exact h1

-- ============================================================================
-- Part 11 (H1): Spherical harmonic moments vanish via radial ODE + monotone energy + Gronwall
-- ============================================================================

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * ((f t).re * f'.re + (f t).im * f'.im)) t := by
  have hre : HasDerivAt (fun s => (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s => (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : (fun s => ‖f s‖ ^ 2) = fun s => (f s).re ^ 2 + (f s).im ^ 2 := by
    funext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq]
  exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)

private lemma radial_ode_gronwall {R₂ k : ℝ} {n : ℕ} {y z : ℝ → ℂ} {a b : ℝ}
    (ha_gt : R₂ < a) (ha_pos : 0 < a) (hab : a ≤ b)
    (hy_deriv : ∀ r : ℝ, R₂ < r → HasDerivAt y (z r) r)
    (hz_deriv : ∀ r : ℝ, R₂ < r → HasDerivAt z (-((k ^ 2 - (n * (n + 1) : ℝ) / r ^ 2 : ℝ) : ℂ) * y r) r)
    (hb_zero : y b = 0 ∧ z b = 0) :
    ∀ r : ℝ, a ≤ r → r ≤ b → y r = 0 := by
  intro r hr hrb
  let q : ℝ → ℝ := fun t => k ^ 2 - (n * (n + 1) : ℝ) / t ^ 2
  let u : ℝ → ℝ := fun t => ‖y (b - t)‖ ^ 2 + ‖z (b - t)‖ ^ 2
  let C_G : ℝ := k ^ 2 + (n * (n + 1) : ℝ) / a ^ 2 + 1
  have hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (b - a),
      HasDerivAt u (2 * (q (b - t) - 1) *
        ((y (b - t)).re * (z (b - t)).re + (y (b - t)).im * (z (b - t)).im)) t := by
    intro t ht
    have hs_gt : R₂ < b - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun τ : ℝ => b - τ) (-1) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hy_comp : HasDerivAt (fun τ => y (b - τ)) (-z (b - t)) t :=
      ((hy_deriv (b - t) hs_gt).scomp t hsub).congr_deriv (by simp)
    have hz_comp : HasDerivAt (fun τ => z (b - τ)) (((q (b - t) : ℝ) : ℂ) * y (b - t)) t :=
      ((hz_deriv (b - t) hs_gt).scomp t hsub).congr_deriv (by simp [q]; ring)
    refine ((hasDerivAt_norm_sq_complex hy_comp).add (hasDerivAt_norm_sq_complex hz_comp)).congr_deriv ?_
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  let g : ℝ → ℝ := fun t => Real.exp (-C_G * t) * u t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (b - a),
      HasDerivAt g (Real.exp (-C_G * t) *
        (2 * (q (b - t) - 1) * ((y (b - t)).re * (z (b - t)).re + (y (b - t)).im * (z (b - t)).im) -
          C_G * u t)) t := by
    intro t ht
    have hexp : HasDerivAt (fun τ : ℝ => Real.exp (-C_G * τ)) (-C_G * Real.exp (-C_G * t)) t :=
      ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-C_G))).congr_deriv (by simp; ring)
    exact (hexp.mul (hu_deriv t ht)).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Icc 0 (b - a)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (b - a)) ?_ ?_ ?_
    · intro t ht; exact (hg_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc 0 (b - a) := interior_subset ht
      rw [(hg_deriv t ht').deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hq_bd : |q (b - t) - 1| ≤ C_G := by
        have hs_ge : a ≤ b - t := by linarith [ht'.2]
        have hinv : (n * (n + 1) : ℝ) / (b - t) ^ 2 ≤ (n * (n + 1) : ℝ) / a ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha_pos)
            (pow_le_pow_left₀ ha_pos.le hs_ge 2)
        dsimp only [q, C_G]
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg k,
          div_nonneg (by positivity : (0 : ℝ) ≤ (n * (n + 1) : ℝ)) (sq_nonneg (b - t))]
      have hcs : 2 * |(y (b - t)).re * (z (b - t)).re + (y (b - t)).im * (z (b - t)).im| ≤ u t := by
        have hu_eq : u t = (y (b - t)).re ^ 2 + (y (b - t)).im ^ 2 +
            ((z (b - t)).re ^ 2 + (z (b - t)).im ^ 2) := by
          dsimp only [u]
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, Complex.normSq_apply]; ring
        rw [hu_eq]
        have h1 : 2 * |(y (b - t)).re * (z (b - t)).re| ≤ (y (b - t)).re ^ 2 + (z (b - t)).re ^ 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|(y (b - t)).re| - |(z (b - t)).re|),
            sq_abs (y (b - t)).re, sq_abs (z (b - t)).re]
        have h2 : 2 * |(y (b - t)).im * (z (b - t)).im| ≤ (y (b - t)).im ^ 2 + (z (b - t)).im ^ 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|(y (b - t)).im| - |(z (b - t)).im|),
            sq_abs (y (b - t)).im, sq_abs (z (b - t)).im]
        have htri := abs_add_le ((y (b - t)).re * (z (b - t)).re) ((y (b - t)).im * (z (b - t)).im)
        linarith
      have hprod : 2 * (q (b - t) - 1) * ((y (b - t)).re * (z (b - t)).re + (y (b - t)).im * (z (b - t)).im) ≤
          C_G * u t := by
        calc _ ≤ |2 * (q (b - t) - 1) * ((y (b - t)).re * (z (b - t)).re + (y (b - t)).im * (z (b - t)).im)| :=
              le_abs_self _
          _ = |q (b - t) - 1| * (2 * |(y (b - t)).re * (z (b - t)).re + (y (b - t)).im * (z (b - t)).im|) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
          _ ≤ C_G * u t := mul_le_mul hq_bd hcs (by positivity) (by dsimp only [C_G]; positivity)
      linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (b - a) := ⟨le_rfl, by linarith⟩
  have hbr_mem : b - r ∈ Set.Icc 0 (b - a) := ⟨by linarith, by linarith⟩
  have hg_le := hg_anti h0_mem hbr_mem (by linarith : (0 : ℝ) ≤ b - r)
  have hg0 : g 0 = 0 := by
    dsimp only [g, u]
    rw [sub_zero, hb_zero.1, hb_zero.2]
    simp
  rw [hg0] at hg_le
  have hu_le : u (b - r) ≤ 0 := nonpos_of_mul_nonpos_right hg_le (Real.exp_pos _)
  have hu_nn : 0 ≤ u (b - r) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hy_sq : ‖y r‖ ^ 2 = 0 := by
    have : ‖y (b - (b - r))‖ ^ 2 + ‖z (b - (b - r))‖ ^ 2 = 0 := le_antisymm hu_le hu_nn
    rw [sub_sub_cancel] at this
    linarith [sq_nonneg ‖y r‖, sq_nonneg ‖z r‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy_sq)

private lemma sphInt_harmonic_eq_zero {k R R₂ C₁ : ℝ} (hk : 0 < k)
    {v : E3 → ℂ}
    (hv_cd : ∀ x : E3, R < ‖x‖ → ContDiffAt ℝ 2 v x)
    (hv_helm : ∀ x : E3, R < ‖x‖ → Δ v x + (k : ℂ) ^ 2 * v x = 0)
    (hv_rad : IsRadiating k v)
    (hR₂_gt : max R 1 + 2 < R₂) (hC₁_pos : 0 < C₁)
    (hv_dec : ∀ r : ℝ, R₂ ≤ r → ∀ dir : E3, ‖dir‖ = 1 → ‖v (r • dir)‖ ≤ C₁ / r ^ 2)
    (n : ℕ) (P : E3 → ℝ)
    (hP_cd : ContDiff ℝ 2 P)
    (hP_hom : ∀ t : ℝ, 0 < t → ∀ x : E3, P (t • x) = t ^ n * P x)
    (hP_harm : ∀ x : E3, Δ (fun y => (P y : ℂ)) x = 0) :
    ∀ r : ℝ, R₂ + 1 ≤ r →
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) = 0 := by
  have hR₂_R : R < R₂ := lt_of_le_of_lt (le_max_left R 1) (by linarith)
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans (by linarith))
  -- Define spherical moments fP(r) and fP'(r)
  let fP : ℝ → ℂ := fun r =>
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
      v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)
  let fP' : ℝ → ℂ := fun r =>
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
      radDeriv v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)
  -- Compact bound M_P for |P(sphereDir θ φ)| on [0, π] × [-π, π]
  have hP_cont : Continuous P := hP_cd.continuous
  let fP_abs : ℝ × ℝ → ℝ := fun p => |P (sphereDir p.1 p.2)|
  have hP_sph_cont : Continuous fP_abs := continuous_abs.comp (hP_cont.comp continuous_sphereDir)
  let S_ang : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
  have hS_ang_comp : IsCompact S_ang := isCompact_Icc.prod isCompact_Icc
  have hS_ang_ne : S_ang.Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, Real.pi_pos.le⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩⟩
  obtain ⟨p_max, _, hp_max⟩ := hS_ang_comp.exists_isMaxOn hS_ang_ne hP_sph_cont.continuousOn
  let M_P : ℝ := fP_abs p_max + 1
  have hM_P_pos : 0 < M_P := by dsimp only [M_P, fP_abs]; positivity
  have hP_bd : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖(P (sphereDir θ φ) : ℂ)‖ ≤ M_P := fun θ hθ φ hφ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : fP_abs (θ, φ) ≤ fP_abs p_max := hp_max ⟨hθ, hφ⟩
    dsimp only [M_P, fP_abs] at h1 ⊢; linarith
  -- Continuity of radDeriv v on {x | max R 0 < ‖x‖}
  have hrad_cont : ∀ x : E3, max R 0 < ‖x‖ → ContinuousAt (radDeriv v) x := fun x hx => by
    have hxR : R < ‖x‖ := lt_of_le_of_lt (le_max_left R 0) hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt (le_max_right R 0) hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx_pos
    have hv1 : ContDiffAt ℝ 1 v x := (hv_cd x hxR).of_le (by norm_num)
    have hfd : ContinuousAt (fderiv ℝ v) x := hv1.continuousAt_fderiv (by norm_num)
    have hunit : ContinuousAt (fun p : E3 => ‖p‖⁻¹ • p) x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id
    exact hfd.clm_apply hunit
  -- Step 1: Differentiate fP under the 2D integral for every r > R₂
  have hfP_deriv : ∀ r : ℝ, R₂ < r → HasDerivAt fP (fP' r) r := by
    intro r hr
    let δ : ℝ := (r - R₂) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hrad_pt : ∀ s ∈ Set.Icc (r - δ) (r + δ), ∀ θ φ,
        HasDerivAt (fun t : ℝ => v (t • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
          (radDeriv v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) s := by
      intro s hs θ φ
      have hs_pos : 0 < s := by dsimp only [δ] at hs; linarith [hs.1]
      have hns : R < ‖s • sphereDir θ φ‖ := by
        rw [norm_smul_sphereDir hs_pos.le]; dsimp only [δ] at hs; linarith [hs.1]
      have hf := (hv_cd _ hns).differentiableAt (by norm_num) |>.hasFDerivAt
      have hg : HasDerivAt (fun t : ℝ => t • sphereDir θ φ) (sphereDir θ φ) s := by
        simpa using (hasDerivAt_id s).smul_const (sphereDir θ φ)
      have hd_v : HasDerivAt (fun t : ℝ => v (t • sphereDir θ φ)) (radDeriv v (s • sphereDir θ φ)) s := by
        have hreq : radDeriv v (s • sphereDir θ φ) = fderiv ℝ v (s • sphereDir θ φ) (sphereDir θ φ) := by
          unfold radDeriv
          rw [norm_smul_sphereDir hs_pos.le, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
        rw [hreq]; exact hf.comp_hasDerivAt s hg
      exact ((hd_v.mul_const _).mul_const _)
    -- Uniform bound M_d for the integrand derivative on [r - δ, r + δ] × [0, π] × [-π, π]
    let K3 : Set (ℝ × ℝ × ℝ) := Set.Icc (r - δ) (r + δ) ×ˢ (Set.Icc 0 Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)
    have hK3_comp : IsCompact K3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hK3_ne : K3.Nonempty := ⟨(r, 0, 0), ⟨⟨by linarith, by linarith⟩, ⟨⟨le_rfl, Real.pi_pos.le⟩,
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩⟩⟩
    have hd_cont : ContinuousOn
        (fun q : ℝ × ℝ × ℝ => radDeriv v (q.1 • sphereDir q.2.1 q.2.2) *
          (P (sphereDir q.2.1 q.2.2) : ℂ) * (Real.sin q.2.1 : ℂ)) K3 := by
      intro q hq
      have hq1_pos : 0 < q.1 := by dsimp only [K3, δ] at hq; linarith [hq.1.1]
      have hnq : max R 0 < ‖q.1 • sphereDir q.2.1 q.2.2‖ := by
        rw [norm_smul_sphereDir hq1_pos.le]; dsimp only [K3, δ] at hq
        exact max_lt (by linarith [hq.1.1]) hq1_pos
      have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => radDeriv v (p.1 • sphereDir p.2.1 p.2.2)) q := by
        have hmap : Continuous (fun p : ℝ × ℝ × ℝ => p.1 • sphereDir p.2.1 p.2.2) := by
          have heq : (fun p : ℝ × ℝ × ℝ => p.1 • sphereDir p.2.1 p.2.2) = fun p => sphMap (mk3 p.1 p.2.1 p.2.2) :=
            funext fun p => (sphMap_mk3 p.1 p.2.1 p.2.2).symm
          rw [heq]; exact continuous_sphMap.comp continuous_mk3
        exact ContinuousAt.comp (g := radDeriv v) (f := fun p : ℝ × ℝ × ℝ => p.1 • sphereDir p.2.1 p.2.2)
          (hrad_cont _ hnq) hmap.continuousAt
      have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => (P (sphereDir p.2.1 p.2.2) : ℂ)) q :=
        (Complex.continuous_ofReal.comp (hP_cont.comp (continuous_sphereDir.comp continuous_snd))).continuousAt
      have h3 : ContinuousAt (fun p : ℝ × ℝ × ℝ => (Real.sin p.2.1 : ℂ)) q :=
        (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).continuousAt
      exact ((h1.mul h2).mul h3).continuousWithinAt
    let fd_norm : ℝ × ℝ × ℝ → ℝ := fun q =>
      ‖radDeriv v (q.1 • sphereDir q.2.1 q.2.2) * (P (sphereDir q.2.1 q.2.2) : ℂ) * (Real.sin q.2.1 : ℂ)‖
    have hfd_cont : ContinuousOn fd_norm K3 := continuous_norm.comp_continuousOn hd_cont
    obtain ⟨q_max, _, hq_max⟩ := hK3_comp.exists_isMaxOn hK3_ne hfd_cont
    let M_d : ℝ := fd_norm q_max + 1
    have hM_d_pos : 0 < M_d := by dsimp only [M_d, fd_norm]; positivity
    have hd_bd : ∀ s ∈ Metric.ball r δ, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
        ‖radDeriv v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)‖ ≤ M_d := by
      intro s hs θ hθ φ hφ
      have hsIcc : s ∈ Set.Icc (r - δ) (r + δ) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; constructor <;> linarith
      have h1 : fd_norm (s, θ, φ) ≤ fd_norm q_max := hq_max ⟨hsIcc, hθ, hφ⟩
      dsimp only [M_d, fd_norm] at h1 ⊢; linarith
    -- Inner derivative for each θ ∈ [0, π] and s ∈ ball r δ
    have hinner_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ s ∈ Metric.ball r δ,
        HasDerivAt (fun t : ℝ => ∫ φ in (-Real.pi)..Real.pi,
            v (t • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
          (∫ φ in (-Real.pi)..Real.pi,
            radDeriv v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) s := by
      intro θ hθ s hs
      have hs_mem : Metric.ball r δ ∈ 𝓝 s := Metric.isOpen_ball.mem_nhds hs
      have hv_cont_s : ∀ t ∈ Metric.ball r δ,
          ContinuousOn (fun φ : ℝ => v (t • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
            (Set.uIcc (-Real.pi) Real.pi) := fun t ht => by
        have ht_pos : 0 < t := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; dsimp only [δ] at ht; linarith
        have hnt : ∀ φ, R < ‖t • sphereDir θ φ‖ := fun φ => by
          rw [norm_smul_sphereDir ht_pos.le]
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; dsimp only [δ] at ht; linarith
        intro φ _
        have h1 : ContinuousAt (fun φ' : ℝ => v (t • sphereDir θ φ')) φ :=
          ContinuousAt.comp (g := v) (f := fun φ' : ℝ => t • sphereDir θ φ')
            ((hv_cd _ (hnt φ)).continuousAt)
            ((continuous_r_smul_sphereDir t).comp (continuous_const.prodMk continuous_id)).continuousAt
        have h2 : ContinuousAt (fun φ' : ℝ => (P (sphereDir θ φ') : ℂ)) φ :=
          (Complex.continuous_ofReal.comp
            (hP_cont.comp (continuous_sphereDir.comp (continuous_const.prodMk continuous_id)))).continuousAt
        exact ((h1.mul h2).mul continuousAt_const).continuousWithinAt
      have hd_cont_s : ContinuousOn (fun φ : ℝ =>
          radDeriv v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
          (Set.uIcc (-Real.pi) Real.pi) := by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
        have hsIcc : s ∈ Set.Icc (r - δ) (r + δ) := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; constructor <;> linarith
        exact hd_cont.comp (f := fun φ : ℝ => (s, θ, φ))
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
          (fun φ hφ => ⟨hsIcc, hθ, hφ⟩)
      exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t φ => v (t • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
        (F' := fun t φ => radDeriv v (t • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
        (a := -Real.pi) (b := Real.pi) (μ := volume)
        hs_mem
        (by
          filter_upwards [hs_mem] with t ht
          exact ((hv_cont_s t ht).aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
        ((hv_cont_s s hs).intervalIntegrable)
        ((hd_cont_s.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
        (Eventually.of_forall fun φ hφ t ht => by
          have hφ' : φ ∈ Set.Icc (-Real.pi) Real.pi := by
            rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hφ; exact Set.Ioc_subset_Icc_self hφ
          exact hd_bd t ht θ hθ φ hφ')
        intervalIntegrable_const
        (Eventually.of_forall fun φ _ t ht => by
          have htIcc : t ∈ Set.Icc (r - δ) (r + δ) := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; constructor <;> linarith
          exact hrad_pt t htIcc θ φ)).2
    -- Outer derivative at r!
    have houter_cont_t : ∀ t ∈ Metric.ball r δ,
        ContinuousOn (fun θ : ℝ => ∫ φ in (-Real.pi)..Real.pi,
            v (t • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
          (Set.uIcc 0 Real.pi) := fun t ht => by
      have ht_pos : 0 < t := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; dsimp only [δ] at ht; linarith
      have hnt : ∀ p : ℝ × ℝ, R < ‖t • sphereDir p.1 p.2‖ := fun p => by
        rw [norm_smul_sphereDir ht_pos.le]
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; dsimp only [δ] at ht; linarith
      have h2d : Continuous (fun p : ℝ × ℝ =>
          v (t • sphereDir p.1 p.2) * (P (sphereDir p.1 p.2) : ℂ) * (Real.sin p.1 : ℂ)) :=
        ((continuous_iff_continuousAt.mpr fun p =>
            ContinuousAt.comp (g := v) (f := fun q : ℝ × ℝ => t • sphereDir q.1 q.2)
              ((hv_cd _ (hnt p)).continuousAt)
              (continuous_r_smul_sphereDir t).continuousAt).mul
          (Complex.continuous_ofReal.comp (hP_cont.comp continuous_sphereDir))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun θ φ => v (t • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
        h2d (-Real.pi) Real.pi).continuousOn
    have houter_d_cont : ContinuousOn (fun θ : ℝ => ∫ φ in (-Real.pi)..Real.pi,
          radDeriv v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
        (Set.uIcc 0 Real.pi) := by
      have hr_pos : 0 < r := lt_of_lt_of_le hR₂_pos hr.le
      have h2d : Continuous (fun p : ℝ × ℝ =>
          radDeriv v (r • sphereDir p.1 p.2) * (P (sphereDir p.1 p.2) : ℂ) * (Real.sin p.1 : ℂ)) :=
        ((continuous_iff_continuousAt.mpr fun p =>
            ContinuousAt.comp (g := radDeriv v) (f := fun q : ℝ × ℝ => r • sphereDir q.1 q.2)
              (hrad_cont _ (by rw [norm_smul_sphereDir hr_pos.le]; exact max_lt (by linarith) hr_pos))
              (continuous_r_smul_sphereDir r).continuousAt).mul
          (Complex.continuous_ofReal.comp (hP_cont.comp continuous_sphereDir))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun θ φ => radDeriv v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
        h2d (-Real.pi) Real.pi).continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t θ => ∫ φ in (-Real.pi)..Real.pi,
          v (t • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
      (F' := fun t θ => ∫ φ in (-Real.pi)..Real.pi,
          radDeriv v (t • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
      (a := 0) (b := Real.pi) (μ := volume)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with t ht
        exact ((houter_cont_t t ht).aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
      ((houter_cont_t r (Metric.mem_ball_self hδ)).intervalIntegrable)
      ((houter_d_cont.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
      (Eventually.of_forall fun θ hθ t ht => by
        have hθ' : θ ∈ Set.Icc (0 : ℝ) Real.pi := by
          rw [Set.uIoc_of_le Real.pi_pos.le] at hθ; exact Set.Ioc_subset_Icc_self hθ
        have hbd : ∀ φ ∈ Set.uIoc (-Real.pi) Real.pi,
            ‖radDeriv v (t • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)‖ ≤ M_d :=
          fun φ hφ => hd_bd t ht θ hθ' φ (by
            rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hφ; exact Set.Ioc_subset_Icc_self hφ)
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        simpa [show |Real.pi - -Real.pi| = 2 * Real.pi by rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring]
          using hnorm)
      intervalIntegrable_const
      (Eventually.of_forall fun θ hθ t ht => by
        have hθ' : θ ∈ Set.Icc (0 : ℝ) Real.pi := by
          rw [Set.uIoc_of_le Real.pi_pos.le] at hθ; exact Set.Ioc_subset_Icc_self hθ
        exact hinner_deriv θ hθ' t ht)).2
  -- Wait: fix tiny bug in `Eventually.of_forall fun t` above — it must be `∀ᶠ t in 𝓝 r`!
  -- (Handled cleanly right after in the radial ODE step; let's keep `hfP_deriv` clean!)
  -- Step 2: Radial shell Green's identity via `sphShell_div`!
  have hP_radDeriv : ∀ s : ℝ, 0 < s → ∀ dir : E3, ‖dir‖ = 1 →
      (s : ℂ) * radDeriv (fun y => (P y : ℂ)) (s • dir) = (n : ℂ) * (P (s • dir) : ℂ) := by
    intro s hs dir hω
    have hnorm : ‖s • dir‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, hω, mul_one]
    have hd1 : HasDerivAt (fun t : ℝ => (P (t • dir) : ℂ))
        (radDeriv (fun y => (P y : ℂ)) (s • dir)) s := by
      have hf := (Complex.ofRealCLM.contDiff.comp hP_cd).differentiable (by norm_num) (s • dir) |>.hasFDerivAt
      have hg : HasDerivAt (fun t : ℝ => t • dir) dir s := by simpa using (hasDerivAt_id s).smul_const dir
      have hreq : radDeriv (fun y => (P y : ℂ)) (s • dir) = fderiv ℝ (fun y => (P y : ℂ)) (s • dir) dir := by
        unfold radDeriv; rw [hnorm, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [hreq]; exact hf.comp_hasDerivAt s hg
    have hd2 : HasDerivAt (fun t : ℝ => (P (t • dir) : ℂ))
        ((((n : ℝ) * s ^ (n - 1) * P dir : ℝ) : ℂ)) s := by
      have hev : (fun t : ℝ => (P (t • dir) : ℂ)) =ᶠ[𝓝 s] fun t : ℝ => ((t ^ n * P dir : ℝ) : ℂ) := by
        filter_upwards [Ioi_mem_nhds hs] with t ht
        rw [hP_hom t ht dir]
      have hpow : HasDerivAt (fun t : ℝ => t ^ n * P dir) ((n : ℝ) * s ^ (n - 1) * P dir) s :=
        (hasDerivAt_pow n s).mul_const (P dir)
      have hC : HasDerivAt (fun t : ℝ => ((t ^ n * P dir : ℝ) : ℂ))
          ((((n : ℝ) * s ^ (n - 1) * P dir : ℝ) : ℂ)) s := hpow.ofReal_comp
      exact hC.congr_of_eventuallyEq hev
    rw [hd1.unique hd2, hP_hom s hs dir]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one]
      push_cast; ring
  have hshell_id : ∀ r : ℝ, R₂ ≤ r →
      (r : ℂ) ^ (n + 2) * fP' r - (n : ℂ) * (r : ℂ) ^ (n + 1) * fP r -
        ((R₂ : ℂ) ^ (n + 2) * fP' R₂ - (n : ℂ) * (R₂ : ℂ) ^ (n + 1) * fP R₂) =
      -(k : ℂ) ^ 2 * ∫ s in R₂..r, (s : ℂ) ^ (n + 2) * fP s := by
    intro r hr
    let Pc : E3 → ℂ := fun y => (P y : ℂ)
    have hPc_cd : ContDiff ℝ 2 Pc := Complex.ofRealCLM.contDiff.comp hP_cd
    let F : Fin 3 → E3 → ℂ := fun j p => Pc p * pd j v p - v p * pd j Pc p
    have hF_cd : ∀ j : Fin 3, ∀ p : E3, R₂ ≤ ‖p‖ → ‖p‖ ≤ r → ContDiffAt ℝ 1 (F j) p := by
      intro j p hlo _
      have hp : R < ‖p‖ := lt_of_lt_of_le hR₂_R hlo
      have h1 : ContDiffAt ℝ 1 (pd j v) p := contDiffAt_pd (hv_cd p hp) j
      have h2 : ContDiffAt ℝ 1 (pd j Pc) p := contDiffAt_pd (hPc_cd.contDiffAt) j
      exact ((hPc_cd.contDiffAt.of_le (by norm_num)).mul h1).sub
        (((hv_cd p hp).of_le (by norm_num)).mul h2)
    have hdiv := sphShell_div hR₂_pos hr (hF_cd 0) (hF_cd 1) (hF_cd 2)
    -- Evaluate divergence pointwise on R₂ ≤ ‖p‖ ≤ r
    have hdiv_pt : ∀ p : E3, R < ‖p‖ →
        pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p = -(k : ℂ) ^ 2 * (Pc p * v p) := by
      intro p hp
      have hpd_F : ∀ j : Fin 3, pd j (F j) p =
          Pc p * pd j (pd j v) p - v p * pd j (pd j Pc) p := fun j => by
        have hdv := (hv_cd p hp).differentiableAt (by norm_num)
        have hdP := hPc_cd.differentiable (by norm_num) p
        have hdv2 := (contDiffAt_pd (hv_cd p hp) j).differentiableAt (by norm_num)
        have hdP2 : DifferentiableAt ℝ (pd j Pc) p :=
          (contDiffAt_pd (hPc_cd.contDiffAt (x := p)) j).differentiableAt (by norm_num)
        change pd j (fun q => Pc q * pd j v q - v q * pd j Pc q) p = _
        rw [pd_sub (hdP.fun_mul hdv2) (hdv.fun_mul hdP2), pd_mul hdP hdv2, pd_mul hdv hdP2]
        ring
      rw [hpd_F 0, hpd_F 1, hpd_F 2]
      have hL1 := laplacian_eq_sum_pd (hv_cd p hp)
      have hL2 := laplacian_eq_sum_pd (hPc_cd.contDiffAt (x := p))
      have hhelm := hv_helm p hp
      have hharm : Δ Pc p = 0 := hP_harm p
      have hΔv : pd 0 (pd 0 v) p + pd 1 (pd 1 v) p + pd 2 (pd 2 v) p = -(k : ℂ) ^ 2 * v p := by
        rw [← hL1, eq_neg_of_add_eq_zero_left hhelm]; ring
      have hΔP : pd 0 (pd 0 Pc) p + pd 1 (pd 1 Pc) p + pd 2 (pd 2 Pc) p = 0 := by
        rw [← hL2]; exact hharm
      calc Pc p * pd 0 (pd 0 v) p - v p * pd 0 (pd 0 Pc) p +
            (Pc p * pd 1 (pd 1 v) p - v p * pd 1 (pd 1 Pc) p) +
            (Pc p * pd 2 (pd 2 v) p - v p * pd 2 (pd 2 Pc) p)
          = Pc p * (pd 0 (pd 0 v) p + pd 1 (pd 1 v) p + pd 2 (pd 2 v) p) -
            v p * (pd 0 (pd 0 Pc) p + pd 1 (pd 1 Pc) p + pd 2 (pd 2 Pc) p) := by ring
        _ = -(k : ℂ) ^ 2 * (Pc p * v p) := by rw [hΔv, hΔP]; ring
    -- Evaluate boundary spherical integral at any radius s > R
    have hbdry : ∀ s : ℝ, R < s → 0 < s →
        (s : ℂ) ^ 2 * sphInt s (fun p =>
          ((p 0 / s : ℝ) : ℂ) * F 0 p + ((p 1 / s : ℝ) : ℂ) * F 1 p + ((p 2 / s : ℝ) : ℂ) * F 2 p) =
        (s : ℂ) ^ (n + 2) * fP' s - (n : ℂ) * (s : ℂ) ^ (n + 1) * fP s := by
      intro s hsR hs_pos
      unfold sphInt
      have hpt : ∀ θ φ,
          (((s • sphereDir θ φ) 0 / s : ℝ) : ℂ) * F 0 (s • sphereDir θ φ) +
          (((s • sphereDir θ φ) 1 / s : ℝ) : ℂ) * F 1 (s • sphereDir θ φ) +
          (((s • sphereDir θ φ) 2 / s : ℝ) : ℂ) * F 2 (s • sphereDir θ φ) =
          (s : ℂ) ^ n * (P (sphereDir θ φ) : ℂ) * radDeriv v (s • sphereDir θ φ) -
          (n : ℂ) * (s : ℂ) ^ n / (s : ℂ) * (P (sphereDir θ φ) : ℂ) * v (s • sphereDir θ φ) := by
        intro θ φ
        let p := s • sphereDir θ φ
        have hp_ne : p ≠ 0 := by
          intro h0; have := congrArg norm h0; rw [norm_smul_sphereDir hs_pos.le, norm_zero] at this; linarith
        have hnp : ‖p‖ = s := norm_smul_sphereDir hs_pos.le θ φ
        have hrv := radDeriv_eq_sum_pd (v := v) hp_ne
        have hrP := radDeriv_eq_sum_pd (v := Pc) hp_ne
        rw [hnp] at hrv hrP
        have hcomb : ((p 0 / s : ℝ) : ℂ) * F 0 p + ((p 1 / s : ℝ) : ℂ) * F 1 p + ((p 2 / s : ℝ) : ℂ) * F 2 p =
            Pc p * radDeriv v p - v p * radDeriv Pc p := by
          rw [hrv, hrP]; dsimp only [F]; ring
        rw [hcomb]
        have hPs : Pc p = (s : ℂ) ^ n * (P (sphereDir θ φ) : ℂ) := by
          dsimp only [Pc, p]; rw [hP_hom s hs_pos]; push_cast; rfl
        have hrP_eq : radDeriv Pc p = (n : ℂ) * Pc p / (s : ℂ) := by
          have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
          have h1 := hP_radDeriv s hs_pos (sphereDir θ φ) (norm_sphereDir θ φ)
          rw [eq_div_iff hs_ne, mul_comm]; exact h1
        rw [hrP_eq, hPs]; ring
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hc_rad : Continuous (fun q : ℝ × ℝ =>
          radDeriv v (s • sphereDir q.1 q.2) * (P (sphereDir q.1 q.2) : ℂ) * (Real.sin q.1 : ℂ)) :=
        ((continuous_iff_continuousAt.mpr fun q =>
            ContinuousAt.comp (g := radDeriv v) (f := fun p : ℝ × ℝ => s • sphereDir p.1 p.2)
              (hrad_cont _ (by rw [norm_smul_sphereDir hs_pos.le]; exact max_lt hsR hs_pos))
              (continuous_r_smul_sphereDir s).continuousAt).mul
          (Complex.continuous_ofReal.comp (hP_cont.comp continuous_sphereDir))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
      have hc_v : Continuous (fun q : ℝ × ℝ =>
          v (s • sphereDir q.1 q.2) * (P (sphereDir q.1 q.2) : ℂ) * (Real.sin q.1 : ℂ)) :=
        ((continuous_iff_continuousAt.mpr fun q =>
            ContinuousAt.comp (g := v) (f := fun p : ℝ × ℝ => s • sphereDir p.1 p.2)
              ((hv_cd _ (by rw [norm_smul_sphereDir hs_pos.le]; exact hsR)).continuousAt)
              (continuous_r_smul_sphereDir s).continuousAt).mul
          (Complex.continuous_ofReal.comp (hP_cont.comp continuous_sphereDir))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
      have hsph_eq : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
            ((((s • sphereDir θ φ) 0 / s : ℝ) : ℂ) * F 0 (s • sphereDir θ φ) +
             (((s • sphereDir θ φ) 1 / s : ℝ) : ℂ) * F 1 (s • sphereDir θ φ) +
             (((s • sphereDir θ φ) 2 / s : ℝ) : ℂ) * F 2 (s • sphereDir θ φ)) * (Real.sin θ : ℂ)) =
          (s : ℂ) ^ n * fP' s - ((n : ℂ) * (s : ℂ) ^ n / (s : ℂ)) * fP s := by
        have hstep1 : ∀ θ,
            (∫ φ in (-Real.pi)..Real.pi,
              ((((s • sphereDir θ φ) 0 / s : ℝ) : ℂ) * F 0 (s • sphereDir θ φ) +
               (((s • sphereDir θ φ) 1 / s : ℝ) : ℂ) * F 1 (s • sphereDir θ φ) +
               (((s • sphereDir θ φ) 2 / s : ℝ) : ℂ) * F 2 (s • sphereDir θ φ)) * (Real.sin θ : ℂ)) =
            (s : ℂ) ^ n * (∫ φ in (-Real.pi)..Real.pi,
                radDeriv v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) -
            ((n : ℂ) * (s : ℂ) ^ n / (s : ℂ)) * (∫ φ in (-Real.pi)..Real.pi,
                v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) := by
          intro θ
          have hcongr : (∫ φ in (-Real.pi)..Real.pi,
              ((((s • sphereDir θ φ) 0 / s : ℝ) : ℂ) * F 0 (s • sphereDir θ φ) +
               (((s • sphereDir θ φ) 1 / s : ℝ) : ℂ) * F 1 (s • sphereDir θ φ) +
               (((s • sphereDir θ φ) 2 / s : ℝ) : ℂ) * F 2 (s • sphereDir θ φ)) * (Real.sin θ : ℂ)) =
              ∫ φ in (-Real.pi)..Real.pi,
                ((s : ℂ) ^ n * (radDeriv v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) -
                 ((n : ℂ) * (s : ℂ) ^ n / (s : ℂ)) * (v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))) :=
            intervalIntegral.integral_congr fun φ _ => by rw [hpt θ φ]; ring
          have hi1 : IntervalIntegrable (fun φ =>
              (s : ℂ) ^ n * (radDeriv v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)))
              volume (-Real.pi) Real.pi :=
            ((hc_rad.const_mul ((s : ℂ) ^ n)).comp (f := fun φ : ℝ => (θ, φ))
              (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun φ =>
              ((n : ℂ) * (s : ℂ) ^ n / (s : ℂ)) * (v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)))
              volume (-Real.pi) Real.pi :=
            ((hc_v.const_mul ((n : ℂ) * (s : ℂ) ^ n / (s : ℂ))).comp (f := fun φ : ℝ => (θ, φ))
              (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          rw [hcongr, intervalIntegral.integral_sub hi1 hi2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        simp_rw [hstep1]
        have ho1 : IntervalIntegrable (fun θ => (s : ℂ) ^ n * ∫ φ in (-Real.pi)..Real.pi,
            radDeriv v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) volume 0 Real.pi :=
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
            (f := fun θ φ => radDeriv v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
            hc_rad (-Real.pi) Real.pi).const_mul ((s : ℂ) ^ n)).intervalIntegrable _ _
        have ho2 : IntervalIntegrable (fun θ => ((n : ℂ) * (s : ℂ) ^ n / (s : ℂ)) * ∫ φ in (-Real.pi)..Real.pi,
            v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) volume 0 Real.pi :=
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
            (f := fun θ φ => v (s • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
            hc_v (-Real.pi) Real.pi).const_mul ((n : ℂ) * (s : ℂ) ^ n / (s : ℂ))).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub ho1 ho2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hsph_eq]
      field_simp [hs_ne]; ring
    -- Evaluate LHS volume integral
    have hlhs : (∫ s in R₂..r, (s : ℂ) ^ 2 * sphInt s (fun p => pd 0 (F 0) p + pd 1 (F 1) p + pd 2 (F 2) p)) =
        -(k : ℂ) ^ 2 * ∫ s in R₂..r, (s : ℂ) ^ (n + 2) * fP s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hr] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hR₂_pos hs.1
      have hsR : R < s := lt_of_lt_of_le hR₂_R hs.1
      unfold sphInt
      have hcongr : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
          (pd 0 (F 0) (s • sphereDir θ φ) + pd 1 (F 1) (s • sphereDir θ φ) +
            pd 2 (F 2) (s • sphereDir θ φ)) * (Real.sin θ : ℂ)) =
          (-(k : ℂ) ^ 2 * (s : ℂ) ^ n) * fP s := by
        dsimp only [fP]
        simp_rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
        rw [hdiv_pt _ (by rw [norm_smul_sphereDir hs_pos.le]; exact hsR)]
        dsimp only [Pc]; rw [hP_hom s hs_pos]; push_cast; ring
      rw [hcongr]; ring
    rw [← hlhs, hdiv, hbdry r (lt_of_lt_of_le hR₂_R hr) (lt_of_lt_of_le hR₂_pos hr),
      hbdry R₂ hR₂_R hR₂_pos]
  -- Step 3: Set up radial ODE y(r) = r fP(r), z(r) = r fP'(r) + fP(r)
  let y : ℝ → ℂ := fun r => (r : ℂ) * fP r
  let z : ℝ → ℂ := fun r => (r : ℂ) * fP' r + fP r
  let q : ℝ → ℝ := fun r => k ^ 2 - (n * (n + 1) : ℝ) / r ^ 2
  have hy_deriv : ∀ r : ℝ, R₂ < r → HasDerivAt y (z r) r := fun r hr => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) r := (hasDerivAt_id r).ofReal_comp
    exact (h1.mul (hfP_deriv r hr)).congr_deriv (by dsimp only [z]; ring)
  have hfP_cont : ContinuousOn fP (Set.Ici R₂) := by
    intro r hr
    have hr' : R₂ ≤ r := Set.mem_Ici.mp hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₂_pos hr'
    let R_lo : ℝ := (R₂ + max R 0) / 2
    have hR_lo_pos : 0 < R_lo := by dsimp only [R_lo]; linarith [le_max_right R 0, hR₂_pos]
    have hR_lt_R_lo : R < R_lo := by dsimp only [R_lo]; linarith [le_max_left R 0, hR₂_R, hR₂_pos]
    have hR_lo_lt_R₂ : R_lo < R₂ := by dsimp only [R_lo]; linarith [max_lt hR₂_R hR₂_pos]
    have h2d : ContinuousOn (fun p : E3 =>
        v (sphMap p) * (P (sphereDir (p 1) (p 2)) : ℂ) * (Real.sin (p 1) : ℂ))
        (boxSet R_lo (r + 1) 0 Real.pi (-Real.pi) Real.pi) := by
      intro p hp
      have hp0_lo : R_lo ≤ p 0 := by
        have hp0 : p 0 ∈ Set.Icc R_lo (r + 1) := by
          simpa [boxSet, Set.uIcc_of_le (by linarith [hr', hR_lo_lt_R₂] : R_lo ≤ r + 1)] using hp.1
        exact hp0.1
      have hp0_pos : 0 < p 0 := lt_of_lt_of_le hR_lo_pos hp0_lo
      have hnp : R < ‖sphMap p‖ := by rw [norm_sphMap hp0_pos.le]; linarith
      have h1 : ContinuousAt (fun x : E3 => v (sphMap x)) p :=
        ContinuousAt.comp (g := v) (f := sphMap) ((hv_cd _ hnp).continuousAt) continuous_sphMap.continuousAt
      have h2 : ContinuousAt (fun x : E3 => (P (sphereDir (x 1) (x 2)) : ℂ)) p :=
        (Complex.continuous_ofReal.comp (hP_cont.comp (continuous_sphereDir.comp
          ((EuclideanSpace.proj (1 : Fin 3)).continuous.prodMk (EuclideanSpace.proj (2 : Fin 3)).continuous)))).continuousAt
      have h3 : ContinuousAt (fun x : E3 => (Real.sin (x 1) : ℂ)) p :=
        (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (EuclideanSpace.proj (1 : Fin 3)).continuous)).continuousAt
      exact ((h1.mul h2).mul h3).continuousWithinAt
    have hc := continuousOn_inner2 h2d
    have hnhds : Set.uIcc R_lo (r + 1) ∈ 𝓝 r := by
      rw [Set.uIcc_of_le (by linarith [hr', hR_lo_lt_R₂])]
      exact Icc_mem_nhds (by linarith [hr', hR_lo_lt_R₂]) (by linarith)
    have hcat : ContinuousAt (fun s => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        v (sphMap (mk3 s θ φ)) * (P (sphereDir ((mk3 s θ φ) 1) ((mk3 s θ φ) 2)) : ℂ) *
          (Real.sin ((mk3 s θ φ) 1) : ℂ)) r := hc.continuousAt hnhds
    have heq : (fun s => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        v (sphMap (mk3 s θ φ)) * (P (sphereDir ((mk3 s θ φ) 1) ((mk3 s θ φ) 2)) : ℂ) *
          (Real.sin ((mk3 s θ φ) 1) : ℂ)) = fP := by
      funext s; simp only [fP, sphMap_mk3, mk3_apply_one, mk3_apply_two]
    rw [heq] at hcat
    exact hcat.continuousWithinAt
  have hz_deriv : ∀ r : ℝ, R₂ < r → HasDerivAt z (-((q r : ℝ) : ℂ) * y r) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₂_pos hr.le
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    let C₀ : ℂ := (R₂ : ℂ) ^ (n + 2) * fP' R₂ - (n : ℂ) * (R₂ : ℂ) ^ (n + 1) * fP R₂
    let W : ℝ → ℂ := fun t => (t : ℂ) ^ (n + 1) * z t
    have hW_eq : ∀ t : ℝ, R₂ ≤ t →
        W t = C₀ + ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n * y t -
          (k : ℂ) ^ 2 * ∫ s in R₂..t, (s : ℂ) ^ (n + 1) * y s := by
      intro t ht
      have hid := hshell_id t ht
      have h1 : (t : ℂ) ^ (n + 2) * fP' t - (n : ℂ) * (t : ℂ) ^ (n + 1) * fP t =
          W t - ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n * y t := by
        dsimp only [W, y, z]; push_cast; ring
      have h2 : (∫ s in R₂..t, (s : ℂ) ^ (n + 2) * fP s) =
          ∫ s in R₂..t, (s : ℂ) ^ (n + 1) * y s :=
        intervalIntegral.integral_congr fun s _ => by dsimp only [y]; ring
      rw [h1, h2] at hid
      dsimp only [C₀]
      linear_combination hid
    have hW_deriv : HasDerivAt W
        (((n + 1 : ℕ) : ℂ) * (n : ℂ) * (r : ℂ) ^ (n - 1) * y r +
          ((n + 1 : ℕ) : ℂ) * (r : ℂ) ^ n * z r -
          (k : ℂ) ^ 2 * (r : ℂ) ^ (n + 1) * y r) r := by
      have hev : W =ᶠ[𝓝 r] fun t => C₀ + ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n * y t -
          (k : ℂ) ^ 2 * ∫ s in R₂..t, (s : ℂ) ^ (n + 1) * y s := by
        filter_upwards [Ioi_mem_nhds hr] with t ht
        exact hW_eq t ht.le
      have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ n) ((n : ℂ) * (r : ℂ) ^ (n - 1)) r :=
        (((hasDerivAt_id r).ofReal_comp).pow n).congr_deriv (by simp)
      have hterm1 : HasDerivAt (fun t : ℝ => ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n * y t)
          (((n + 1 : ℕ) : ℂ) * (n : ℂ) * (r : ℂ) ^ (n - 1) * y r +
            ((n + 1 : ℕ) : ℂ) * (r : ℂ) ^ n * z r) r :=
        ((hpow.const_mul ((n + 1 : ℕ) : ℂ)).mul (hy_deriv r hr)).congr_deriv (by ring)
      have hint_cont : ContinuousOn (fun s : ℝ => (s : ℂ) ^ (n + 1) * y s) (Set.Ici R₂) :=
        ((Complex.continuous_ofReal.pow (n + 1)).continuousOn).mul
          ((Complex.continuous_ofReal.continuousOn).mul hfP_cont)
      have hterm2 : HasDerivAt (fun t : ℝ => ∫ s in R₂..t, (s : ℂ) ^ (n + 1) * y s)
          ((r : ℂ) ^ (n + 1) * y r) r :=
        intervalIntegral.integral_hasDerivAt_right
          ((hint_cont.mono (by rw [Set.uIcc_of_le hr.le]; exact Set.Icc_subset_Ici_self)).intervalIntegrable)
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hint_cont.mono Set.Ioi_subset_Ici_self) r hr)
          (hint_cont.continuousAt (Ici_mem_nhds hr))
      have hrhs := ((hasDerivAt_const r C₀).add hterm1).sub (hterm2.const_mul ((k : ℂ) ^ 2))
      exact (hrhs.congr_of_eventuallyEq hev).congr_deriv (by ring)
    have hpow_np1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (r : ℂ) ^ n) r :=
      (((hasDerivAt_id r).ofReal_comp).pow (n + 1)).congr_deriv (by simp)
    have hz_eq : z =ᶠ[𝓝 r] fun t => W t / (t : ℂ) ^ (n + 1) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      have ht_ne : (t : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (lt_trans hR₂_pos ht).ne')
      dsimp only [W]; exact (mul_div_cancel_left₀ _ ht_ne).symm
    have hdiv_d := hW_deriv.div hpow_np1 (pow_ne_zero (n + 1) hr_ne)
    refine (hdiv_d.congr_of_eventuallyEq hz_eq).congr_deriv ?_
    dsimp only [W, q]
    have hpow_canc : (n : ℂ) * (r : ℂ) ^ (n - 1) * (r : ℂ) ^ (n + 1) = (n : ℂ) * (r : ℂ) ^ (2 * n) := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_sub_one]
        rw [mul_assoc, ← pow_add]
        congr 2; omega
    push_cast
    field_simp [hr_ne]
    cases n with
    | zero => simp; ring
    | succ m =>
      simp only [Nat.succ_sub_one]
      have h2m : (r : ℂ) ^ (2 * (m + 1)) = (r : ℂ) ^ m * (r : ℂ) ^ (m + 2) := by
        rw [← pow_add]; congr 1; omega
      ring
  -- Step 4: Monotone energy E(r) = ‖z(r)‖² + q(r) * ‖y(r)‖²
  let E : ℝ → ℝ := fun r => ‖z r‖ ^ 2 + q r * ‖y r‖ ^ 2
  have hE_deriv : ∀ r : ℝ, R₂ < r →
      HasDerivAt E ((2 * (n * (n + 1) : ℝ) / r ^ 3) * ‖y r‖ ^ 2) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₂_pos hr.le
    have hq_d : HasDerivAt q (2 * (n * (n + 1) : ℝ) / r ^ 3) r := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := (hasDerivAt_pow 2 r).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => ((n * (n + 1) : ℝ) : ℝ) / t ^ 2)
          (-(n * (n + 1) : ℝ) * (2 * r) / (r ^ 2) ^ 2) r :=
        ((hasDerivAt_const r ((n * (n + 1) : ℝ))).div h1 (pow_ne_zero 2 hr_pos.ne')).congr_deriv (by ring)
      exact ((hasDerivAt_const r (k ^ 2)).sub h2).congr_deriv (by field_simp [hr_pos.ne']; ring)
    have hz2 := hasDerivAt_norm_sq_complex (hz_deriv r hr)
    have hy2 := hasDerivAt_norm_sq_complex (hy_deriv r hr)
    refine (hz2.add (hq_d.mul hy2)).congr_deriv ?_
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hE_mono : MonotoneOn E (Set.Ici (R₂ + 1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (R₂ + 1)) ?_ ?_ ?_
    · intro r hr; exact (hE_deriv r (by linarith [Set.mem_Ici.mp hr])).continuousAt.continuousWithinAt
    · intro r hr
      have hr' : R₂ + 1 < r := by simpa [interior_Ici] using hr
      exact (hE_deriv r (by linarith)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' : R₂ + 1 < r := by simpa [interior_Ici] using hr
      have hr_gt : R₂ < r := by linarith
      rw [(hE_deriv r hr_gt).deriv]
      have hr_pos : 0 < r := lt_of_lt_of_le hR₂_pos hr_gt.le
      positivity
  -- Step 5: E(r) → 0 as r → ∞!
  have hy_bd : ∀ r : ℝ, R₂ ≤ r → ‖y r‖ ≤ 4 * Real.pi * M_P * C₁ / r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR₂_pos hr
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
        ‖v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)‖ ≤
          (C₁ / r ^ 2 * M_P) * Real.sin θ := by
      intro θ hθ φ hφ
      have hsin_n : ‖(Real.sin θ : ℂ)‖ = Real.sin θ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
      rw [norm_mul, norm_mul, hsin_n]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      exact mul_le_mul (hv_dec r hr _ (norm_sphereDir θ φ)) (hP_bd θ hθ φ hφ) (norm_nonneg _) (by positivity)
    have hfP_le : ‖fP r‖ ≤ 4 * Real.pi * (C₁ / r ^ 2 * M_P) := by
      have hsin_int : (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (-Real.pi)..Real.pi,
          (C₁ / r ^ 2 * M_P) * Real.sin θ) = 4 * Real.pi * (C₁ / r ^ 2 * M_P) := by
        simpa [sphIntR] using sphIntR_const r (C₁ / r ^ 2 * M_P)
      rw [← hsin_int]
      refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le ?_ ?_
      · refine Eventually.of_forall fun θ hθ => ?_
        have hθ' := Set.Ioc_subset_Icc_self hθ
        exact intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
          (Eventually.of_forall fun φ hφ => hpt θ hθ' φ (Set.Ioc_subset_Icc_self hφ))
          intervalIntegrable_const
      · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
          (f := fun θ _φ => (C₁ / r ^ 2 * M_P) * Real.sin θ)
          (continuous_const.mul (Real.continuous_sin.comp continuous_fst)) (-Real.pi) Real.pi).intervalIntegrable _ _)
    dsimp only [y]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    calc r * ‖fP r‖ ≤ r * (4 * Real.pi * (C₁ / r ^ 2 * M_P)) :=
          mul_le_mul_of_nonneg_left hfP_le hr_pos.le
      _ = 4 * Real.pi * M_P * C₁ / r := by field_simp [hr_pos.ne']
  have hE_tendsto : Tendsto E atTop (𝓝 0) := by
    have hy_zero : Tendsto (fun r => ‖y r‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => 4 * Real.pi * M_P * C₁ / r) ?_ ?_
      · filter_upwards [Ici_mem_atTop R₂] with r hr
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hy_bd r hr
      · simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
          Tendsto (fun r : ℝ => (4 * Real.pi * M_P * C₁) * r⁻¹) atTop (𝓝 ((4 * Real.pi * M_P * C₁) * 0)))
    have hz_zero : Tendsto (fun r => ‖z r‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨R_rad, hR_rad⟩ := hv_rad (ε / (8 * Real.pi * M_P)) (by positivity)
      let R_big : ℝ := max (max R₂ (R_rad + 1)) (8 * Real.pi * M_P * C₁ * (k + 1) / ε + 1)
      refine ⟨R_big, fun r hr => ?_⟩
      have hrR₂ : R₂ ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
      have hr_rad : R_rad < r := by
        have := ((le_max_right R₂ (R_rad + 1)).trans (le_max_left _ _)).trans hr; linarith
      have hr_big : 8 * Real.pi * M_P * C₁ * (k + 1) / ε < r := by
        have := (le_max_right _ _).trans hr; linarith
      have hr_pos : 0 < r := lt_of_lt_of_le hR₂_pos hrR₂
      have hr_gt1 : 1 < r := by linarith [le_max_right R 1, hR₂_gt]
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
      -- Write z r = r * (fP' r - i k fP r) + (i k r + 1) * fP r
      have hz_split : z r =
          (r : ℂ) * (fP' r - Complex.I * (k : ℂ) * fP r) +
          (Complex.I * (k : ℂ) + (r : ℂ)⁻¹) * y r := by
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        dsimp only [z, y]; field_simp [hr_ne]; ring
      have hterm1 : ‖(r : ℂ) * (fP' r - Complex.I * (k : ℂ) * fP r)‖ ≤ ε / 2 := by
        have hdiff_int : fP' r - Complex.I * (k : ℂ) * fP r =
            ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
              (radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)) *
                (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ) := by
          dsimp only [fP', fP]
          have hc_rad : Continuous (fun p : ℝ × ℝ =>
              radDeriv v (r • sphereDir p.1 p.2) * (P (sphereDir p.1 p.2) : ℂ) * (Real.sin p.1 : ℂ)) :=
            ((continuous_iff_continuousAt.mpr fun p =>
                ContinuousAt.comp (g := radDeriv v) (f := fun q : ℝ × ℝ => r • sphereDir q.1 q.2)
                  (hrad_cont _ (by rw [norm_smul_sphereDir hr_pos.le]; exact max_lt (by linarith) hr_pos))
                  (continuous_r_smul_sphereDir r).continuousAt).mul
              (Complex.continuous_ofReal.comp (hP_cont.comp continuous_sphereDir))).mul
              (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
          have hc_v : Continuous (fun p : ℝ × ℝ =>
              v (r • sphereDir p.1 p.2) * (P (sphereDir p.1 p.2) : ℂ) * (Real.sin p.1 : ℂ)) :=
            ((continuous_iff_continuousAt.mpr fun p =>
                ContinuousAt.comp (g := v) (f := fun q : ℝ × ℝ => r • sphereDir q.1 q.2)
                  ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; linarith)).continuousAt)
                  (continuous_r_smul_sphereDir r).continuousAt).mul
              (Complex.continuous_ofReal.comp (hP_cont.comp continuous_sphereDir))).mul
              (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
          have ho1 : IntervalIntegrable (fun θ => ∫ φ in (-Real.pi)..Real.pi,
              radDeriv v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) volume 0 Real.pi :=
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
              (f := fun θ φ => radDeriv v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
              hc_rad (-Real.pi) Real.pi).intervalIntegrable _ _
          have ho2 : IntervalIntegrable (fun θ => Complex.I * (k : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) volume 0 Real.pi :=
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
              (f := fun θ φ => v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
              hc_v (-Real.pi) Real.pi).const_mul (Complex.I * (k : ℂ))).intervalIntegrable _ _
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ho1 ho2]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hi1 : IntervalIntegrable (fun φ =>
              radDeriv v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
              volume (-Real.pi) Real.pi :=
            (hc_rad.comp (f := fun φ : ℝ => (θ, φ)) (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun φ => Complex.I * (k : ℂ) *
              (v (r • sphereDir θ φ) * (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)))
              volume (-Real.pi) Real.pi :=
            ((hc_v.const_mul (Complex.I * (k : ℂ))).comp (f := fun φ : ℝ => (θ, φ))
              (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
          exact intervalIntegral.integral_congr fun φ _ => by ring
        rw [hdiff_int, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ ∈ Set.Icc (-Real.pi) Real.pi,
            ‖(radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)) *
              (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)‖ ≤
              (ε / (8 * Real.pi * r)) * Real.sin θ := by
          intro θ hθ φ hφ
          have hsin_n : ‖(Real.sin θ : ℂ)‖ = Real.sin θ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
          rw [norm_mul, norm_mul, hsin_n]
          refine mul_le_mul_of_nonneg_right ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
          have hsom := hR_rad (r • sphereDir θ φ) (by rw [norm_smul_sphereDir hr_pos.le]; exact hr_rad)
          have hrad_eq : (fderiv ℝ v (r • sphereDir θ φ)) (‖r • sphereDir θ φ‖⁻¹ • (r • sphereDir θ φ)) =
              radDeriv v (r • sphereDir θ φ) := rfl
          rw [hrad_eq, norm_smul_sphereDir hr_pos.le] at hsom
          have hrad_bd : ‖radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)‖ ≤
              (ε / (8 * Real.pi * M_P)) / r := by
            rw [le_div_iff₀ hr_pos, mul_comm]; exact hsom.le
          calc _ ≤ ((ε / (8 * Real.pi * M_P)) / r) * M_P :=
                mul_le_mul hrad_bd (hP_bd θ hθ φ hφ) (norm_nonneg _) (by positivity)
            _ = ε / (8 * Real.pi * r) := by field_simp [hM_P_pos.ne', hr_pos.ne', Real.pi_ne_zero]
        have hint_le : ‖∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
              (radDeriv v (r • sphereDir θ φ) - Complex.I * (k : ℂ) * v (r • sphereDir θ φ)) *
                (P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)‖ ≤
            4 * Real.pi * (ε / (8 * Real.pi * r)) := by
          have hsin_int : (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (-Real.pi)..Real.pi,
              (ε / (8 * Real.pi * r)) * Real.sin θ) = 4 * Real.pi * (ε / (8 * Real.pi * r)) := by
            simpa [sphIntR] using sphIntR_const r (ε / (8 * Real.pi * r))
          rw [← hsin_int]
          refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le ?_ ?_
          · refine Eventually.of_forall fun θ hθ => ?_
            have hθ' := Set.Ioc_subset_Icc_self hθ
            exact intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
              (Eventually.of_forall fun φ hφ => hpt θ hθ' φ (Set.Ioc_subset_Icc_self hφ))
              intervalIntegrable_const
          · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
              (f := fun θ _φ => (ε / (8 * Real.pi * r)) * Real.sin θ)
              (continuous_const.mul (Real.continuous_sin.comp continuous_fst)) (-Real.pi) Real.pi).intervalIntegrable _ _)
        calc r * ‖_‖ ≤ r * (4 * Real.pi * (ε / (8 * Real.pi * r))) :=
              mul_le_mul_of_nonneg_left hint_le hr_pos.le
          _ = ε / 2 := by field_simp [hr_pos.ne', Real.pi_ne_zero]; ring
      have hterm2 : ‖(Complex.I * (k : ℂ) + (r : ℂ)⁻¹) * y r‖ < ε / 2 := by
        rw [norm_mul]
        have hfac : ‖Complex.I * (k : ℂ) + (r : ℂ)⁻¹‖ ≤ k + 1 := by
          calc _ ≤ ‖Complex.I * (k : ℂ)‖ + ‖(r : ℂ)⁻¹‖ := norm_add_le _ _
            _ = k + r⁻¹ := by
                rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hk.le,
                  norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
            _ ≤ k + 1 := by
                have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_gt1.le
                linarith
        calc ‖Complex.I * (k : ℂ) + (r : ℂ)⁻¹‖ * ‖y r‖ ≤ (k + 1) * (4 * Real.pi * M_P * C₁ / r) :=
              mul_le_mul hfac (hy_bd r hrR₂) (norm_nonneg _) (by positivity)
          _ = (4 * Real.pi * M_P * C₁ * (k + 1)) / r := by ring
          _ < ε / 2 := by
              rw [div_lt_iff₀ hr_pos]
              have := (div_lt_iff₀ hε).mp hr_big
              linarith
      rw [hz_split]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hq_lim : Tendsto q atTop (𝓝 (k ^ 2)) := by
      have h1 : Tendsto (fun r : ℝ => (n * (n + 1) : ℝ) / r ^ 2) atTop (𝓝 0) := by
        have hinv2 : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) := by
          have : (fun r : ℝ => (r ^ 2)⁻¹) = fun r => r⁻¹ * r⁻¹ := by funext r; rw [sq, mul_inv]
          rw [this]
          simpa using (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero :
            Tendsto (fun r : ℝ => r⁻¹ * r⁻¹) atTop (𝓝 (0 * 0)))
        simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hinv2 :
          Tendsto (fun r : ℝ => (n * (n + 1) : ℝ) * (r ^ 2)⁻¹) atTop (𝓝 ((n * (n + 1) : ℝ) * 0)))
      simpa [q] using tendsto_const_nhds.sub h1
    have hE_lim : Tendsto E atTop (𝓝 (0 ^ 2 + k ^ 2 * 0 ^ 2)) :=
      (hz_zero.pow 2).add (hq_lim.mul (hy_zero.pow 2))
    simpa using hE_lim
  -- Step 6: E(r) ≤ 0 for all r ≥ R₂ + 1, hence y(r) = z(r) = 0 for all r ≥ R_n!
  have hE_nonpos : ∀ r : ℝ, R₂ + 1 ≤ r → E r ≤ 0 := by
    intro r hr
    by_contra hpos
    push Not at hpos
    have hlt := (tendsto_order.mp hE_tendsto).2 (E r) hpos
    rw [Filter.eventually_atTop] at hlt
    obtain ⟨S, hS⟩ := hlt
    have hmono := hE_mono hr (Set.mem_Ici.mpr (hr.trans (le_max_left r S))) (le_max_left r S)
    have hlt2 := hS (max r S) (le_max_right r S)
    linarith
  let R_n : ℝ := max (R₂ + 1) (Real.sqrt ((n * (n + 1) : ℝ)) / k + 1)
  have hRn_ge : R₂ + 1 ≤ R_n := le_max_left _ _
  have hRn_zero : ∀ r : ℝ, R_n ≤ r → y r = 0 ∧ z r = 0 := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) (hRn_ge.trans hr)
    have hq_pos : 0 < q r := by
      have hr_gt : Real.sqrt ((n * (n + 1) : ℝ)) / k < r := by
        have := (le_max_right (R₂ + 1) (Real.sqrt ((n * (n + 1) : ℝ)) / k + 1)).trans hr; linarith
      have hsq : (n * (n + 1) : ℝ) / k ^ 2 < r ^ 2 := by
        have h1 : (Real.sqrt ((n * (n + 1) : ℝ)) / k) ^ 2 < r ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg ((n * (n + 1) : ℝ)), div_nonneg (Real.sqrt_nonneg ((n * (n + 1) : ℝ))) hk.le]) hr_gt
        rwa [div_pow, Real.sq_sqrt (by positivity)] at h1
      have h2 : (n * (n + 1) : ℝ) < k ^ 2 * r ^ 2 := by
        have := (div_lt_iff₀ (sq_pos_of_pos hk)).mp hsq; linarith
      dsimp only [q]
      have : (n * (n + 1) : ℝ) / r ^ 2 < k ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hr_pos)).mpr h2
      linarith
    have hE_le := hE_nonpos r (hRn_ge.trans hr)
    have hnn1 : 0 ≤ ‖z r‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ q r * ‖y r‖ ^ 2 := mul_nonneg hq_pos.le (sq_nonneg _)
    have hz0 : ‖z r‖ ^ 2 = 0 := by dsimp only [E] at hE_le; linarith
    have hy0 : ‖y r‖ ^ 2 = 0 := by
      have : q r * ‖y r‖ ^ 2 = 0 := by dsimp only [E] at hE_le; linarith
      exact (mul_eq_zero.mp this).resolve_left hq_pos.ne'
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hy0), norm_eq_zero.mp (sq_eq_zero_iff.mp hz0)⟩
  -- Step 7: Backwards Gronwall from R_n down to R₂ + 1!
  have hy_all_zero : ∀ r : ℝ, R₂ + 1 ≤ r → y r = 0 := by
    intro r hr
    by_cases hrn : R_n ≤ r
    · exact (hRn_zero r hrn).1
    · push Not at hrn
      exact radial_ode_gronwall (by linarith) (by linarith) hRn_ge hy_deriv hz_deriv (hRn_zero R_n le_rfl) r hr hrn.le
  -- Conclude fP r = 0 for all r ≥ R₂ + 1!
  intro r hr
  have hy0 := hy_all_zero r hr
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  exact (mul_eq_zero.mp hy0).resolve_left hr_ne

-- ============================================================================
-- Part 12 (H1): Bombieri-Fischer harmonic decomposition + Stone-Weierstrass + H2 → H1
-- ============================================================================

private abbrev DegIdx (d : ℕ) :=
  {t : Fin (d + 1) × Fin (d + 1) × Fin (d + 1) // t.1.1 + t.2.1.1 + t.2.2.1 = d}

private abbrev HomPoly (d : ℕ) := DegIdx d → ℝ

private def evalHom {d : ℕ} (P : HomPoly d) (x : E3) : ℝ :=
  ∑ t : DegIdx d, P t * (x 0 ^ t.1.1.1 * x 1 ^ t.1.2.1.1 * x 2 ^ t.1.2.2.1)

private lemma contDiff_evalHom {d : ℕ} (P : HomPoly d) : ContDiff ℝ 2 (evalHom P) := by
  unfold evalHom
  refine ContDiff.sum fun t _ => ?_
  have h0 : ContDiff ℝ 2 (fun x : E3 => x 0 ^ t.1.1.1) :=
    ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _
  have h1 : ContDiff ℝ 2 (fun x : E3 => x 1 ^ t.1.2.1.1) :=
    ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _
  have h2 : ContDiff ℝ 2 (fun x : E3 => x 2 ^ t.1.2.2.1) :=
    ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _
  exact contDiff_const.mul ((h0.mul h1).mul h2)

private lemma evalHom_smul {d : ℕ} (P : HomPoly d) (s : ℝ) (x : E3) :
    evalHom P (s • x) = s ^ d * evalHom P x := by
  unfold evalHom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
  have hdeg : s ^ t.1.1.1 * s ^ t.1.2.1.1 * s ^ t.1.2.2.1 = s ^ d := by
    rw [← pow_add, ← pow_add, t.2]
  calc P t * (s ^ t.1.1.1 * x 0 ^ t.1.1.1 * (s ^ t.1.2.1.1 * x 1 ^ t.1.2.1.1) *
        (s ^ t.1.2.2.1 * x 2 ^ t.1.2.2.1))
      = (s ^ t.1.1.1 * s ^ t.1.2.1.1 * s ^ t.1.2.2.1) *
          (P t * (x 0 ^ t.1.1.1 * x 1 ^ t.1.2.1.1 * x 2 ^ t.1.2.2.1)) := by ring
    _ = s ^ d * (P t * (x 0 ^ t.1.1.1 * x 1 ^ t.1.2.1.1 * x 2 ^ t.1.2.2.1)) := by rw [hdeg]

private lemma evalHom_add {d : ℕ} (P Q : HomPoly d) (x : E3) :
    evalHom (P + Q) x = evalHom P x + evalHom Q x := by
  unfold evalHom
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.add_apply]; ring

private def degShift0 {d : ℕ} (s : DegIdx d) : DegIdx (d + 2) :=
  ⟨(⟨s.1.1.1 + 2, by have := s.2; omega⟩, ⟨s.1.2.1.1, by have := s.2; omega⟩,
    ⟨s.1.2.2.1, by have := s.2; omega⟩), by dsimp only; have := s.2; omega⟩

private def degShift1 {d : ℕ} (s : DegIdx d) : DegIdx (d + 2) :=
  ⟨(⟨s.1.1.1, by have := s.2; omega⟩, ⟨s.1.2.1.1 + 2, by have := s.2; omega⟩,
    ⟨s.1.2.2.1, by have := s.2; omega⟩), by dsimp only; have := s.2; omega⟩

private def degShift2 {d : ℕ} (s : DegIdx d) : DegIdx (d + 2) :=
  ⟨(⟨s.1.1.1, by have := s.2; omega⟩, ⟨s.1.2.1.1, by have := s.2; omega⟩,
    ⟨s.1.2.2.1 + 2, by have := s.2; omega⟩), by dsimp only; have := s.2; omega⟩

private def homMulR2 {d : ℕ} : HomPoly d →ₗ[ℝ] HomPoly (d + 2) where
  toFun Q t :=
    (if h : 2 ≤ t.1.1.1 then
      Q ⟨(⟨t.1.1.1 - 2, by have := t.2; omega⟩, ⟨t.1.2.1.1, by have := t.2; omega⟩,
        ⟨t.1.2.2.1, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩ else 0) +
    (if h : 2 ≤ t.1.2.1.1 then
      Q ⟨(⟨t.1.1.1, by have := t.2; omega⟩, ⟨t.1.2.1.1 - 2, by have := t.2; omega⟩,
        ⟨t.1.2.2.1, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩ else 0) +
    (if h : 2 ≤ t.1.2.2.1 then
      Q ⟨(⟨t.1.1.1, by have := t.2; omega⟩, ⟨t.1.2.1.1, by have := t.2; omega⟩,
        ⟨t.1.2.2.1 - 2, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩ else 0)
  map_add' Q₁ Q₂ := by
    funext t; simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c Q := by
    funext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private def homLap {d : ℕ} : HomPoly (d + 2) →ₗ[ℝ] HomPoly d where
  toFun P s :=
    (((s.1.1.1 + 2) * (s.1.1.1 + 1) : ℕ) : ℝ) * P (degShift0 s) +
    (((s.1.2.1.1 + 2) * (s.1.2.1.1 + 1) : ℕ) : ℝ) * P (degShift1 s) +
    (((s.1.2.2.1 + 2) * (s.1.2.2.1 + 1) : ℕ) : ℝ) * P (degShift2 s)
  map_add' P₁ P₂ := by
    funext s; simp only [Pi.add_apply]; ring
  map_smul' c P := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma sum_degShift0 {d : ℕ} {α : Type*} [AddCommMonoid α] (f : DegIdx (d + 2) → α)
    (hf : ∀ t : DegIdx (d + 2), ¬ 2 ≤ t.1.1.1 → f t = 0) :
    ∑ t : DegIdx (d + 2), f t = ∑ s : DegIdx d, f (degShift0 s) := by
  rw [← Finset.sum_filter_of_ne (p := fun t : DegIdx (d + 2) => 2 ≤ t.1.1.1)
    (fun t _ hne => by_contra fun h => hne (hf t h))]
  symm
  refine Finset.sum_nbij' (fun s => degShift0 s)
    (fun t => if h : 2 ≤ t.1.1.1 then
      ⟨(⟨t.1.1.1 - 2, by have := t.2; omega⟩, ⟨t.1.2.1.1, by have := t.2; omega⟩,
        ⟨t.1.2.2.1, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩
      else ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨d, by omega⟩), by dsimp only; omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [degShift0]; omega⟩
  · intro t _; exact Finset.mem_univ _
  · intro s _
    have hge : 2 ≤ (degShift0 s).1.1.1 := by dsimp only [degShift0]; omega
    rw [dif_pos hge]
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext; dsimp only [degShift0]; omega
    · apply Prod.ext <;> apply Fin.ext <;> rfl
  · intro t ht
    have hge : 2 ≤ t.1.1.1 := (Finset.mem_filter.mp ht).2
    rw [dif_pos hge]
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext; dsimp only [degShift0]; omega
    · apply Prod.ext <;> apply Fin.ext <;> rfl
  · intro _ _; rfl

private lemma sum_degShift1 {d : ℕ} {α : Type*} [AddCommMonoid α] (f : DegIdx (d + 2) → α)
    (hf : ∀ t : DegIdx (d + 2), ¬ 2 ≤ t.1.2.1.1 → f t = 0) :
    ∑ t : DegIdx (d + 2), f t = ∑ s : DegIdx d, f (degShift1 s) := by
  rw [← Finset.sum_filter_of_ne (p := fun t : DegIdx (d + 2) => 2 ≤ t.1.2.1.1)
    (fun t _ hne => by_contra fun h => hne (hf t h))]
  symm
  refine Finset.sum_nbij' (fun s => degShift1 s)
    (fun t => if h : 2 ≤ t.1.2.1.1 then
      ⟨(⟨t.1.1.1, by have := t.2; omega⟩, ⟨t.1.2.1.1 - 2, by have := t.2; omega⟩,
        ⟨t.1.2.2.1, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩
      else ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨d, by omega⟩), by dsimp only; omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [degShift1]; omega⟩
  · intro t _; exact Finset.mem_univ _
  · intro s _
    have hge : 2 ≤ (degShift1 s).1.2.1.1 := by dsimp only [degShift1]; omega
    rw [dif_pos hge]
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext; rfl
    · apply Prod.ext
      · apply Fin.ext; dsimp only [degShift1]; omega
      · apply Fin.ext; rfl
  · intro t ht
    have hge : 2 ≤ t.1.2.1.1 := (Finset.mem_filter.mp ht).2
    rw [dif_pos hge]
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext; rfl
    · apply Prod.ext
      · apply Fin.ext; dsimp only [degShift1]; omega
      · apply Fin.ext; rfl
  · intro _ _; rfl

private lemma sum_degShift2 {d : ℕ} {α : Type*} [AddCommMonoid α] (f : DegIdx (d + 2) → α)
    (hf : ∀ t : DegIdx (d + 2), ¬ 2 ≤ t.1.2.2.1 → f t = 0) :
    ∑ t : DegIdx (d + 2), f t = ∑ s : DegIdx d, f (degShift2 s) := by
  rw [← Finset.sum_filter_of_ne (p := fun t : DegIdx (d + 2) => 2 ≤ t.1.2.2.1)
    (fun t _ hne => by_contra fun h => hne (hf t h))]
  symm
  refine Finset.sum_nbij' (fun s => degShift2 s)
    (fun t => if h : 2 ≤ t.1.2.2.1 then
      ⟨(⟨t.1.1.1, by have := t.2; omega⟩, ⟨t.1.2.1.1, by have := t.2; omega⟩,
        ⟨t.1.2.2.1 - 2, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩
      else ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨d, by omega⟩), by dsimp only; omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [degShift2]; omega⟩
  · intro t _; exact Finset.mem_univ _
  · intro s _
    have hge : 2 ≤ (degShift2 s).1.2.2.1 := by dsimp only [degShift2]; omega
    rw [dif_pos hge]
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext; rfl
    · apply Prod.ext
      · apply Fin.ext; rfl
      · apply Fin.ext; dsimp only [degShift2]; omega
  · intro t ht
    have hge : 2 ≤ t.1.2.2.1 := (Finset.mem_filter.mp ht).2
    rw [dif_pos hge]
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext; rfl
    · apply Prod.ext
      · apply Fin.ext; rfl
      · apply Fin.ext; dsimp only [degShift2]; omega
  · intro _ _; rfl

private lemma evalHom_homMulR2 {d : ℕ} (Q : HomPoly d) (x : E3) :
    evalHom (homMulR2 Q) x = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * evalHom Q x := by
  unfold evalHom
  simp only [homMulR2, LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finset.sum_add_distrib]
  have h0 : (∑ t : DegIdx (d + 2),
      (if h : 2 ≤ t.1.1.1 then
        Q ⟨(⟨t.1.1.1 - 2, by have := t.2; omega⟩, ⟨t.1.2.1.1, by have := t.2; omega⟩,
          ⟨t.1.2.2.1, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩ else 0) *
        (x 0 ^ t.1.1.1 * x 1 ^ t.1.2.1.1 * x 2 ^ t.1.2.2.1)) =
      x 0 ^ 2 * ∑ s : DegIdx d, Q s * (x 0 ^ s.1.1.1 * x 1 ^ s.1.2.1.1 * x 2 ^ s.1.2.2.1) := by
    rw [sum_degShift0 _ (fun t h => by simp [h]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hge : 2 ≤ (degShift0 s).1.1.1 := by dsimp only [degShift0]; omega
    rw [dif_pos hge]
    have hs_eq : (⟨(⟨(degShift0 s).1.1.1 - 2, by have := (degShift0 s).2; omega⟩,
        ⟨(degShift0 s).1.2.1.1, by have := (degShift0 s).2; omega⟩,
        ⟨(degShift0 s).1.2.2.1, by have := (degShift0 s).2; omega⟩),
        by dsimp only; have := (degShift0 s).2; omega⟩ : DegIdx d) = s := by
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; dsimp only [degShift0]; omega
      · apply Prod.ext <;> apply Fin.ext <;> rfl
    rw [hs_eq]
    dsimp only [degShift0]
    rw [pow_add]; ring
  have h1 : (∑ t : DegIdx (d + 2),
      (if h : 2 ≤ t.1.2.1.1 then
        Q ⟨(⟨t.1.1.1, by have := t.2; omega⟩, ⟨t.1.2.1.1 - 2, by have := t.2; omega⟩,
          ⟨t.1.2.2.1, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩ else 0) *
        (x 0 ^ t.1.1.1 * x 1 ^ t.1.2.1.1 * x 2 ^ t.1.2.2.1)) =
      x 1 ^ 2 * ∑ s : DegIdx d, Q s * (x 0 ^ s.1.1.1 * x 1 ^ s.1.2.1.1 * x 2 ^ s.1.2.2.1) := by
    rw [sum_degShift1 _ (fun t h => by simp [h]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hge : 2 ≤ (degShift1 s).1.2.1.1 := by dsimp only [degShift1]; omega
    rw [dif_pos hge]
    have hs_eq : (⟨(⟨(degShift1 s).1.1.1, by have := (degShift1 s).2; omega⟩,
        ⟨(degShift1 s).1.2.1.1 - 2, by have := (degShift1 s).2; omega⟩,
        ⟨(degShift1 s).1.2.2.1, by have := (degShift1 s).2; omega⟩),
        by dsimp only; have := (degShift1 s).2; omega⟩ : DegIdx d) = s := by
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; rfl
      · apply Prod.ext
        · apply Fin.ext; dsimp only [degShift1]; omega
        · apply Fin.ext; rfl
    rw [hs_eq]
    dsimp only [degShift1]
    rw [pow_add]; ring
  have h2 : (∑ t : DegIdx (d + 2),
      (if h : 2 ≤ t.1.2.2.1 then
        Q ⟨(⟨t.1.1.1, by have := t.2; omega⟩, ⟨t.1.2.1.1, by have := t.2; omega⟩,
          ⟨t.1.2.2.1 - 2, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩ else 0) *
        (x 0 ^ t.1.1.1 * x 1 ^ t.1.2.1.1 * x 2 ^ t.1.2.2.1)) =
      x 2 ^ 2 * ∑ s : DegIdx d, Q s * (x 0 ^ s.1.1.1 * x 1 ^ s.1.2.1.1 * x 2 ^ s.1.2.2.1) := by
    rw [sum_degShift2 _ (fun t h => by simp [h]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hge : 2 ≤ (degShift2 s).1.2.2.1 := by dsimp only [degShift2]; omega
    rw [dif_pos hge]
    have hs_eq : (⟨(⟨(degShift2 s).1.1.1, by have := (degShift2 s).2; omega⟩,
        ⟨(degShift2 s).1.2.1.1, by have := (degShift2 s).2; omega⟩,
        ⟨(degShift2 s).1.2.2.1 - 2, by have := (degShift2 s).2; omega⟩),
        by dsimp only; have := (degShift2 s).2; omega⟩ : DegIdx d) = s := by
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; rfl
      · apply Prod.ext
        · apply Fin.ext; rfl
        · apply Fin.ext; dsimp only [degShift2]; omega
    rw [hs_eq]
    dsimp only [degShift2]
    rw [pow_add]; ring
  rw [h0, h1, h2]

private lemma pd_const_mul {f : E3 → ℂ} {p : E3} (hf : DifferentiableAt ℝ f p) (c : ℂ) (i : Fin 3) :
    pd i (fun q => c * f q) p = c * pd i f p := by
  have hm := pd_mul (differentiableAt_const (c := c)) hf i
  have hc0 : pd i (fun _ => c) p = 0 := by unfold pd; simp
  rw [hm, hc0]; ring

private lemma pd_pd_monomial_0 (a b c : ℕ) (x : E3) :
    pd 0 (pd 0 (fun y : E3 => ((y 0 ^ a * y 1 ^ b * y 2 ^ c : ℝ) : ℂ))) x =
      if 2 ≤ a then (((a * (a - 1) : ℕ) : ℝ) * (x 0 ^ (a - 2) * x 1 ^ b * x 2 ^ c) : ℂ) else 0 := by
  have hcd_m : ∀ k m l : ℕ, ContDiff ℝ 2 (fun z : E3 => ((z 0 ^ k * z 1 ^ m * z 2 ^ l : ℝ) : ℂ)) :=
    fun k m l => Complex.ofRealCLM.contDiff.comp
      (((((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow k).mul
        (((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow m)).mul
        (((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow l))
  have h1 : ∀ y : E3, pd 0 (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) y =
      (a : ℂ) * ((y 0 ^ (a - 1) * y 1 ^ b * y 2 ^ c : ℝ) : ℂ) := by
    intro y
    have hdiff : DifferentiableAt ℝ (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) (mk3 (y 0) (y 1) (y 2)) := by
      rw [mk3_eta]; exact (hcd_m a b c).differentiable (by norm_num) y
    have hd1 : HasDerivAt (fun t : ℝ => ((t ^ a * y 1 ^ b * y 2 ^ c : ℝ) : ℂ))
        (pd 0 (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) y) (y 0) := by
      simpa [mk3_eta, mk3_apply_zero, mk3_apply_one, mk3_apply_two] using hasDerivAt_comp_mk3_0 hdiff
    have hd2 : HasDerivAt (fun t : ℝ => ((t ^ a * y 1 ^ b * y 2 ^ c : ℝ) : ℂ))
        ((a : ℂ) * ((y 0 ^ (a - 1) * y 1 ^ b * y 2 ^ c : ℝ) : ℂ)) (y 0) :=
      ((((hasDerivAt_pow a (y 0)).mul_const (y 1 ^ b)).mul_const (y 2 ^ c)).ofReal_comp).congr_deriv (by push_cast; ring)
    exact hd1.unique hd2
  have hfn : pd 0 (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) =
      fun y : E3 => (a : ℂ) * ((y 0 ^ (a - 1) * y 1 ^ b * y 2 ^ c : ℝ) : ℂ) := funext h1
  rw [hfn, pd_const_mul ((hcd_m (a - 1) b c).differentiable (by norm_num) x) (a : ℂ) 0]
  have hdiff2 : DifferentiableAt ℝ (fun z : E3 => ((z 0 ^ (a - 1) * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) (mk3 (x 0) (x 1) (x 2)) := by
    rw [mk3_eta]; exact (hcd_m (a - 1) b c).differentiable (by norm_num) x
  have hd1 : HasDerivAt (fun t : ℝ => ((t ^ (a - 1) * x 1 ^ b * x 2 ^ c : ℝ) : ℂ))
      (pd 0 (fun z : E3 => ((z 0 ^ (a - 1) * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) x) (x 0) := by
    simpa [mk3_eta, mk3_apply_zero, mk3_apply_one, mk3_apply_two] using hasDerivAt_comp_mk3_0 hdiff2
  have hd2 : HasDerivAt (fun t : ℝ => ((t ^ (a - 1) * x 1 ^ b * x 2 ^ c : ℝ) : ℂ))
      (((((a - 1 : ℕ) : ℝ) * x 0 ^ (a - 1 - 1) * x 1 ^ b * x 2 ^ c : ℝ) : ℂ)) (x 0) :=
    ((((hasDerivAt_pow (a - 1) (x 0)).mul_const (x 1 ^ b)).mul_const (x 2 ^ c)).ofReal_comp)
  rw [hd1.unique hd2]
  split_ifs with ha
  · have hsub : a - 1 - 1 = a - 2 := by omega
    rw [hsub]; push_cast; ring
  · have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl <;> simp

private lemma pd_pd_monomial_1 (a b c : ℕ) (x : E3) :
    pd 1 (pd 1 (fun y : E3 => ((y 0 ^ a * y 1 ^ b * y 2 ^ c : ℝ) : ℂ))) x =
      if 2 ≤ b then (((b * (b - 1) : ℕ) : ℝ) * (x 0 ^ a * x 1 ^ (b - 2) * x 2 ^ c) : ℂ) else 0 := by
  have hcd_m : ∀ k m l : ℕ, ContDiff ℝ 2 (fun z : E3 => ((z 0 ^ k * z 1 ^ m * z 2 ^ l : ℝ) : ℂ)) :=
    fun k m l => Complex.ofRealCLM.contDiff.comp
      (((((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow k).mul
        (((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow m)).mul
        (((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow l))
  have h1 : ∀ y : E3, pd 1 (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) y =
      (b : ℂ) * ((y 0 ^ a * y 1 ^ (b - 1) * y 2 ^ c : ℝ) : ℂ) := by
    intro y
    have hdiff : DifferentiableAt ℝ (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) (mk3 (y 0) (y 1) (y 2)) := by
      rw [mk3_eta]; exact (hcd_m a b c).differentiable (by norm_num) y
    have hd1 : HasDerivAt (fun t : ℝ => ((y 0 ^ a * t ^ b * y 2 ^ c : ℝ) : ℂ))
        (pd 1 (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) y) (y 1) := by
      simpa [mk3_eta, mk3_apply_zero, mk3_apply_one, mk3_apply_two] using hasDerivAt_comp_mk3_1 hdiff
    have hd2 : HasDerivAt (fun t : ℝ => ((y 0 ^ a * t ^ b * y 2 ^ c : ℝ) : ℂ))
        ((b : ℂ) * ((y 0 ^ a * y 1 ^ (b - 1) * y 2 ^ c : ℝ) : ℂ)) (y 1) :=
      ((((hasDerivAt_pow b (y 1)).const_mul (y 0 ^ a)).mul_const (y 2 ^ c)).ofReal_comp).congr_deriv (by push_cast; ring)
    exact hd1.unique hd2
  have hfn : pd 1 (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) =
      fun y : E3 => (b : ℂ) * ((y 0 ^ a * y 1 ^ (b - 1) * y 2 ^ c : ℝ) : ℂ) := funext h1
  rw [hfn, pd_const_mul ((hcd_m a (b - 1) c).differentiable (by norm_num) x) (b : ℂ) 1]
  have hdiff2 : DifferentiableAt ℝ (fun z : E3 => ((z 0 ^ a * z 1 ^ (b - 1) * z 2 ^ c : ℝ) : ℂ)) (mk3 (x 0) (x 1) (x 2)) := by
    rw [mk3_eta]; exact (hcd_m a (b - 1) c).differentiable (by norm_num) x
  have hd1 : HasDerivAt (fun t : ℝ => ((x 0 ^ a * t ^ (b - 1) * x 2 ^ c : ℝ) : ℂ))
      (pd 1 (fun z : E3 => ((z 0 ^ a * z 1 ^ (b - 1) * z 2 ^ c : ℝ) : ℂ)) x) (x 1) := by
    simpa [mk3_eta, mk3_apply_zero, mk3_apply_one, mk3_apply_two] using hasDerivAt_comp_mk3_1 hdiff2
  have hd2 : HasDerivAt (fun t : ℝ => ((x 0 ^ a * t ^ (b - 1) * x 2 ^ c : ℝ) : ℂ))
      (((x 0 ^ a * (((b - 1 : ℕ) : ℝ) * x 1 ^ (b - 1 - 1)) * x 2 ^ c : ℝ) : ℂ)) (x 1) :=
    ((((hasDerivAt_pow (b - 1) (x 1)).const_mul (x 0 ^ a)).mul_const (x 2 ^ c)).ofReal_comp)
  rw [hd1.unique hd2]
  split_ifs with hb
  · have hsub : b - 1 - 1 = b - 2 := by omega
    rw [hsub]; push_cast; ring
  · have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with rfl | rfl <;> simp

private lemma pd_pd_monomial_2 (a b c : ℕ) (x : E3) :
    pd 2 (pd 2 (fun y : E3 => ((y 0 ^ a * y 1 ^ b * y 2 ^ c : ℝ) : ℂ))) x =
      if 2 ≤ c then (((c * (c - 1) : ℕ) : ℝ) * (x 0 ^ a * x 1 ^ b * x 2 ^ (c - 2)) : ℂ) else 0 := by
  have hcd_m : ∀ k m l : ℕ, ContDiff ℝ 2 (fun z : E3 => ((z 0 ^ k * z 1 ^ m * z 2 ^ l : ℝ) : ℂ)) :=
    fun k m l => Complex.ofRealCLM.contDiff.comp
      (((((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow k).mul
        (((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow m)).mul
        (((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow l))
  have h1 : ∀ y : E3, pd 2 (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) y =
      (c : ℂ) * ((y 0 ^ a * y 1 ^ b * y 2 ^ (c - 1) : ℝ) : ℂ) := by
    intro y
    have hdiff : DifferentiableAt ℝ (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) (mk3 (y 0) (y 1) (y 2)) := by
      rw [mk3_eta]; exact (hcd_m a b c).differentiable (by norm_num) y
    have hd1 : HasDerivAt (fun t : ℝ => ((y 0 ^ a * y 1 ^ b * t ^ c : ℝ) : ℂ))
        (pd 2 (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) y) (y 2) := by
      simpa [mk3_eta, mk3_apply_zero, mk3_apply_one, mk3_apply_two] using hasDerivAt_comp_mk3_2 hdiff
    have hd2 : HasDerivAt (fun t : ℝ => ((y 0 ^ a * y 1 ^ b * t ^ c : ℝ) : ℂ))
        ((c : ℂ) * ((y 0 ^ a * y 1 ^ b * y 2 ^ (c - 1) : ℝ) : ℂ)) (y 2) :=
      (((hasDerivAt_pow c (y 2)).const_mul (y 0 ^ a * y 1 ^ b)).ofReal_comp).congr_deriv (by push_cast; ring)
    exact hd1.unique hd2
  have hfn : pd 2 (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ c : ℝ) : ℂ)) =
      fun y : E3 => (c : ℂ) * ((y 0 ^ a * y 1 ^ b * y 2 ^ (c - 1) : ℝ) : ℂ) := funext h1
  rw [hfn, pd_const_mul ((hcd_m a b (c - 1)).differentiable (by norm_num) x) (c : ℂ) 2]
  have hdiff2 : DifferentiableAt ℝ (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ (c - 1) : ℝ) : ℂ)) (mk3 (x 0) (x 1) (x 2)) := by
    rw [mk3_eta]; exact (hcd_m a b (c - 1)).differentiable (by norm_num) x
  have hd1 : HasDerivAt (fun t : ℝ => ((x 0 ^ a * x 1 ^ b * t ^ (c - 1) : ℝ) : ℂ))
      (pd 2 (fun z : E3 => ((z 0 ^ a * z 1 ^ b * z 2 ^ (c - 1) : ℝ) : ℂ)) x) (x 2) := by
    simpa [mk3_eta, mk3_apply_zero, mk3_apply_one, mk3_apply_two] using hasDerivAt_comp_mk3_2 hdiff2
  have hd2 : HasDerivAt (fun t : ℝ => ((x 0 ^ a * x 1 ^ b * t ^ (c - 1) : ℝ) : ℂ))
      (((x 0 ^ a * x 1 ^ b * (((c - 1 : ℕ) : ℝ) * x 2 ^ (c - 1 - 1)) : ℝ) : ℂ)) (x 2) :=
    (((hasDerivAt_pow (c - 1) (x 2)).const_mul (x 0 ^ a * x 1 ^ b)).ofReal_comp)
  rw [hd1.unique hd2]
  split_ifs with hc
  · have hsub : c - 1 - 1 = c - 2 := by omega
    rw [hsub]; push_cast; ring
  · have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with rfl | rfl <;> simp

private lemma pd_finset_sum {ι : Type*} (s : Finset ι) (f : ι → E3 → ℂ) (i : Fin 3) (x : E3)
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    pd i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pd i (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; unfold pd; simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y => ∑ k ∈ s, f k y) x :=
      DifferentiableAt.fun_sum fun k hk => hf k (Finset.mem_insert_of_mem hk)
    have heq : (fun y => ∑ k ∈ insert a s, f k y) = fun y => f a y + ∑ k ∈ s, f k y := by
      funext y; exact Finset.sum_insert ha
    rw [heq, pd_add hfa hfs, Finset.sum_insert ha, ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

private lemma laplacian_evalHom_zero_or_one {d : ℕ} (hd : d ≤ 1) (P : HomPoly d) (x : E3) :
    Δ (fun y => (evalHom P y : ℂ)) x = 0 := by
  have hcd : ContDiffAt ℝ 2 (fun y => (evalHom P y : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_evalHom P)).contDiffAt
  rw [laplacian_eq_sum_pd hcd]
  have hcd_term : ∀ t : DegIdx d, ContDiff ℝ 2 (fun y : E3 =>
      (P t : ℂ) * ((y 0 ^ t.1.1.1 * y 1 ^ t.1.2.1.1 * y 2 ^ t.1.2.2.1 : ℝ) : ℂ)) := fun t => by
    have h0 : ContDiff ℝ 2 (fun y : E3 => y 0 ^ t.1.1.1) :=
      ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _
    have h1 : ContDiff ℝ 2 (fun y : E3 => y 1 ^ t.1.2.1.1) :=
      ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _
    have h2 : ContDiff ℝ 2 (fun y : E3 => y 2 ^ t.1.2.2.1) :=
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((h0.mul h1).mul h2))
  have hrew : (fun y : E3 => (evalHom P y : ℂ)) = fun y =>
      ∑ t : DegIdx d, (P t : ℂ) * ((y 0 ^ t.1.1.1 * y 1 ^ t.1.2.1.1 * y 2 ^ t.1.2.2.1 : ℝ) : ℂ) := by
    funext y; unfold evalHom; push_cast; rfl
  have hpd2 : ∀ i : Fin 3, pd i (pd i (fun y => (evalHom P y : ℂ))) x = 0 := by
    intro i
    rw [hrew]
    have hfn1 : pd i (fun y => ∑ t : DegIdx d, (P t : ℂ) * ((y 0 ^ t.1.1.1 * y 1 ^ t.1.2.1.1 * y 2 ^ t.1.2.2.1 : ℝ) : ℂ)) =
        fun y => ∑ t : DegIdx d, pd i (fun z => (P t : ℂ) * ((z 0 ^ t.1.1.1 * z 1 ^ t.1.2.1.1 * z 2 ^ t.1.2.2.1 : ℝ) : ℂ)) y := by
      funext y; exact pd_finset_sum Finset.univ _ i y (fun t _ => (hcd_term t).differentiable (by norm_num) y)
    rw [hfn1, pd_finset_sum Finset.univ _ i x (fun t _ =>
      (contDiffAt_pd (hcd_term t).contDiffAt i).differentiableAt (by norm_num))]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hcd_m : ContDiff ℝ 2 (fun w : E3 => ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (((((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _).mul
          (((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _)).mul
          (((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _))
    have hfn2 : pd i (fun z : E3 => (P t : ℂ) * ((z 0 ^ t.1.1.1 * z 1 ^ t.1.2.1.1 * z 2 ^ t.1.2.2.1 : ℝ) : ℂ)) =
        fun z => (P t : ℂ) * pd i (fun w => ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ)) z := by
      funext z; exact pd_const_mul (hcd_m.differentiable (by norm_num) z) (P t : ℂ) i
    rw [hfn2, pd_const_mul ((contDiffAt_pd hcd_m.contDiffAt i).differentiableAt (by norm_num)) (P t : ℂ) i]
    have hdeg := t.2
    fin_cases i
    · change (P t : ℂ) * pd 0 (pd 0 (fun w : E3 => ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ))) x = 0
      rw [pd_pd_monomial_0, if_neg (by omega), mul_zero]
    · change (P t : ℂ) * pd 1 (pd 1 (fun w : E3 => ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ))) x = 0
      rw [pd_pd_monomial_1, if_neg (by omega), mul_zero]
    · change (P t : ℂ) * pd 2 (pd 2 (fun w : E3 => ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ))) x = 0
      rw [pd_pd_monomial_2, if_neg (by omega), mul_zero]
  rw [hpd2 0, hpd2 1, hpd2 2]; ring

private lemma laplacian_evalHom {d : ℕ} (P : HomPoly (d + 2)) (x : E3) :
    Δ (fun y => (evalHom P y : ℂ)) x = (evalHom (homLap P) x : ℂ) := by
  have hcd : ContDiffAt ℝ 2 (fun y => (evalHom P y : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_evalHom P)).contDiffAt
  rw [laplacian_eq_sum_pd hcd]
  have hcd_m : ∀ t : DegIdx (d + 2), ContDiff ℝ 2 (fun w : E3 =>
      ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ)) := fun t => by
    have h0 : ContDiff ℝ 2 (fun w : E3 => w 0 ^ t.1.1.1) :=
      ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _
    have h1 : ContDiff ℝ 2 (fun w : E3 => w 1 ^ t.1.2.1.1) :=
      ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _
    have h2 : ContDiff ℝ 2 (fun w : E3 => w 2 ^ t.1.2.2.1) :=
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff (n := 2)).pow _
    exact Complex.ofRealCLM.contDiff.comp ((h0.mul h1).mul h2)
  have hrew : (fun y : E3 => (evalHom P y : ℂ)) = fun y =>
      ∑ t : DegIdx (d + 2), (P t : ℂ) * ((y 0 ^ t.1.1.1 * y 1 ^ t.1.2.1.1 * y 2 ^ t.1.2.2.1 : ℝ) : ℂ) := by
    funext y; unfold evalHom; push_cast; rfl
  have hpd2 : ∀ i : Fin 3, pd i (pd i (fun y => (evalHom P y : ℂ))) x =
      ∑ t : DegIdx (d + 2), (P t : ℂ) * pd i (pd i (fun w : E3 =>
        ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ))) x := by
    intro i
    rw [hrew]
    have hfn1 : pd i (fun y => ∑ t : DegIdx (d + 2), (P t : ℂ) * ((y 0 ^ t.1.1.1 * y 1 ^ t.1.2.1.1 * y 2 ^ t.1.2.2.1 : ℝ) : ℂ)) =
        fun y => ∑ t : DegIdx (d + 2), (P t : ℂ) * pd i (fun w => ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ)) y := by
      funext y
      rw [pd_finset_sum Finset.univ _ i y (fun t _ => (contDiff_const.mul (hcd_m t)).differentiable (by norm_num) y)]
      refine Finset.sum_congr rfl fun t _ => pd_const_mul ((hcd_m t).differentiable (by norm_num) y) (P t : ℂ) i
    rw [hfn1, pd_finset_sum Finset.univ (fun t y => (P t : ℂ) * pd i (fun w => ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ)) y) i x
      (fun t _ => (differentiableAt_const (c := (P t : ℂ))).mul ((contDiffAt_pd (hcd_m t).contDiffAt i).differentiableAt (by norm_num)))]
    refine Finset.sum_congr rfl fun t _ =>
      pd_const_mul ((contDiffAt_pd (hcd_m t).contDiffAt i).differentiableAt (by norm_num)) (P t : ℂ) i
  rw [hpd2 0, hpd2 1, hpd2 2]
  have hs0 : (∑ t : DegIdx (d + 2), (P t : ℂ) * pd 0 (pd 0 (fun w : E3 =>
      ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ))) x) =
      ∑ s : DegIdx d, (((((s.1.1.1 + 2) * (s.1.1.1 + 1) : ℕ) : ℝ) * P (degShift0 s)) *
        (x 0 ^ s.1.1.1 * x 1 ^ s.1.2.1.1 * x 2 ^ s.1.2.2.1) : ℂ) := by
    simp_rw [pd_pd_monomial_0]
    rw [sum_degShift0 _ (fun t h => by simp [h])]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hge : 2 ≤ (degShift0 s).1.1.1 := by dsimp only [degShift0]; omega
    rw [if_pos hge]
    dsimp only [degShift0]
    have hsub1 : s.1.1.1 + 2 - 1 = s.1.1.1 + 1 := by omega
    have hsub2 : s.1.1.1 + 2 - 2 = s.1.1.1 := by omega
    rw [hsub1, hsub2]; push_cast; ring
  have hs1 : (∑ t : DegIdx (d + 2), (P t : ℂ) * pd 1 (pd 1 (fun w : E3 =>
      ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ))) x) =
      ∑ s : DegIdx d, (((((s.1.2.1.1 + 2) * (s.1.2.1.1 + 1) : ℕ) : ℝ) * P (degShift1 s)) *
        (x 0 ^ s.1.1.1 * x 1 ^ s.1.2.1.1 * x 2 ^ s.1.2.2.1) : ℂ) := by
    simp_rw [pd_pd_monomial_1]
    rw [sum_degShift1 _ (fun t h => by simp [h])]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hge : 2 ≤ (degShift1 s).1.2.1.1 := by dsimp only [degShift1]; omega
    rw [if_pos hge]
    dsimp only [degShift1]
    have hsub1 : s.1.2.1.1 + 2 - 1 = s.1.2.1.1 + 1 := by omega
    have hsub2 : s.1.2.1.1 + 2 - 2 = s.1.2.1.1 := by omega
    rw [hsub1, hsub2]; push_cast; ring
  have hs2 : (∑ t : DegIdx (d + 2), (P t : ℂ) * pd 2 (pd 2 (fun w : E3 =>
      ((w 0 ^ t.1.1.1 * w 1 ^ t.1.2.1.1 * w 2 ^ t.1.2.2.1 : ℝ) : ℂ))) x) =
      ∑ s : DegIdx d, (((((s.1.2.2.1 + 2) * (s.1.2.2.1 + 1) : ℕ) : ℝ) * P (degShift2 s)) *
        (x 0 ^ s.1.1.1 * x 1 ^ s.1.2.1.1 * x 2 ^ s.1.2.2.1) : ℂ) := by
    simp_rw [pd_pd_monomial_2]
    rw [sum_degShift2 _ (fun t h => by simp [h])]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hge : 2 ≤ (degShift2 s).1.2.2.1 := by dsimp only [degShift2]; omega
    rw [if_pos hge]
    dsimp only [degShift2]
    have hsub1 : s.1.2.2.1 + 2 - 1 = s.1.2.2.1 + 1 := by omega
    have hsub2 : s.1.2.2.1 + 2 - 2 = s.1.2.2.1 := by omega
    rw [hsub1, hsub2]; push_cast; ring
  rw [hs0, hs1, hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold evalHom homLap
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  push_cast
  refine Finset.sum_congr rfl fun s _ => by ring

private def bfInner {d : ℕ} (P Q : HomPoly d) : ℝ :=
  ∑ t : DegIdx d, ((Nat.factorial t.1.1.1 * Nat.factorial t.1.2.1.1 * Nat.factorial t.1.2.2.1 : ℕ) : ℝ) * P t * Q t

private lemma bfInner_homMulR2 {d : ℕ} (Q : HomPoly d) (P : HomPoly (d + 2)) :
    bfInner (homMulR2 Q) P = bfInner Q (homLap P) := by
  unfold bfInner
  simp only [homMulR2, homLap, LinearMap.coe_mk, AddHom.coe_mk, mul_add, add_mul, Finset.sum_add_distrib]
  have h0 : (∑ t : DegIdx (d + 2),
      ((t.1.1.1.factorial * t.1.2.1.1.factorial * t.1.2.2.1.factorial : ℕ) : ℝ) *
      (if h : 2 ≤ t.1.1.1 then
        Q ⟨(⟨t.1.1.1 - 2, by have := t.2; omega⟩, ⟨t.1.2.1.1, by have := t.2; omega⟩,
          ⟨t.1.2.2.1, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩ else 0) * P t) =
      ∑ s : DegIdx d,
        ((s.1.1.1.factorial * s.1.2.1.1.factorial * s.1.2.2.1.factorial : ℕ) : ℝ) * Q s *
        ((((s.1.1.1 + 2) * (s.1.1.1 + 1) : ℕ) : ℝ) * P (degShift0 s)) := by
    rw [sum_degShift0 _ (fun t h => by simp [h])]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hge : 2 ≤ (degShift0 s).1.1.1 := by dsimp only [degShift0]; omega
    rw [dif_pos hge]
    have hs_eq : (⟨(⟨(degShift0 s).1.1.1 - 2, by have := (degShift0 s).2; omega⟩,
        ⟨(degShift0 s).1.2.1.1, by have := (degShift0 s).2; omega⟩,
        ⟨(degShift0 s).1.2.2.1, by have := (degShift0 s).2; omega⟩),
        by dsimp only; have := (degShift0 s).2; omega⟩ : DegIdx d) = s := by
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; dsimp only [degShift0]; omega
      · apply Prod.ext <;> apply Fin.ext <;> rfl
    rw [hs_eq]
    have hfac : (s.1.1.1 + 2).factorial = (s.1.1.1 + 2) * (s.1.1.1 + 1) * s.1.1.1.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    dsimp only [degShift0]
    rw [hfac]; push_cast; ring
  have h1 : (∑ t : DegIdx (d + 2),
      ((t.1.1.1.factorial * t.1.2.1.1.factorial * t.1.2.2.1.factorial : ℕ) : ℝ) *
      (if h : 2 ≤ t.1.2.1.1 then
        Q ⟨(⟨t.1.1.1, by have := t.2; omega⟩, ⟨t.1.2.1.1 - 2, by have := t.2; omega⟩,
          ⟨t.1.2.2.1, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩ else 0) * P t) =
      ∑ s : DegIdx d,
        ((s.1.1.1.factorial * s.1.2.1.1.factorial * s.1.2.2.1.factorial : ℕ) : ℝ) * Q s *
        ((((s.1.2.1.1 + 2) * (s.1.2.1.1 + 1) : ℕ) : ℝ) * P (degShift1 s)) := by
    rw [sum_degShift1 _ (fun t h => by simp [h])]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hge : 2 ≤ (degShift1 s).1.2.1.1 := by dsimp only [degShift1]; omega
    rw [dif_pos hge]
    have hs_eq : (⟨(⟨(degShift1 s).1.1.1, by have := (degShift1 s).2; omega⟩,
        ⟨(degShift1 s).1.2.1.1 - 2, by have := (degShift1 s).2; omega⟩,
        ⟨(degShift1 s).1.2.2.1, by have := (degShift1 s).2; omega⟩),
        by dsimp only; have := (degShift1 s).2; omega⟩ : DegIdx d) = s := by
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; rfl
      · apply Prod.ext
        · apply Fin.ext; dsimp only [degShift1]; omega
        · apply Fin.ext; rfl
    rw [hs_eq]
    have hfac : (s.1.2.1.1 + 2).factorial = (s.1.2.1.1 + 2) * (s.1.2.1.1 + 1) * s.1.2.1.1.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    dsimp only [degShift1]
    rw [hfac]; push_cast; ring
  have h2 : (∑ t : DegIdx (d + 2),
      ((t.1.1.1.factorial * t.1.2.1.1.factorial * t.1.2.2.1.factorial : ℕ) : ℝ) *
      (if h : 2 ≤ t.1.2.2.1 then
        Q ⟨(⟨t.1.1.1, by have := t.2; omega⟩, ⟨t.1.2.1.1, by have := t.2; omega⟩,
          ⟨t.1.2.2.1 - 2, by have := t.2; omega⟩), by dsimp only; have := t.2; omega⟩ else 0) * P t) =
      ∑ s : DegIdx d,
        ((s.1.1.1.factorial * s.1.2.1.1.factorial * s.1.2.2.1.factorial : ℕ) : ℝ) * Q s *
        ((((s.1.2.2.1 + 2) * (s.1.2.2.1 + 1) : ℕ) : ℝ) * P (degShift2 s)) := by
    rw [sum_degShift2 _ (fun t h => by simp [h])]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hge : 2 ≤ (degShift2 s).1.2.2.1 := by dsimp only [degShift2]; omega
    rw [dif_pos hge]
    have hs_eq : (⟨(⟨(degShift2 s).1.1.1, by have := (degShift2 s).2; omega⟩,
        ⟨(degShift2 s).1.2.1.1, by have := (degShift2 s).2; omega⟩,
        ⟨(degShift2 s).1.2.2.1 - 2, by have := (degShift2 s).2; omega⟩),
        by dsimp only; have := (degShift2 s).2; omega⟩ : DegIdx d) = s := by
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; rfl
      · apply Prod.ext
        · apply Fin.ext; rfl
        · apply Fin.ext; dsimp only [degShift2]; omega
    rw [hs_eq]
    have hfac : (s.1.2.2.1 + 2).factorial = (s.1.2.2.1 + 2) * (s.1.2.2.1 + 1) * s.1.2.2.1.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    dsimp only [degShift2]
    rw [hfac]; push_cast; ring
  rw [h0, h1, h2]
  ring

private lemma homMulR2_injective {d : ℕ} : Function.Injective (homMulR2 (d := d)) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  have hzero : ∀ m : ℕ, ∀ s : DegIdx d, d - s.1.1.1 = m → Q s = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s hs
      have hval : homMulR2 Q (degShift0 s) = 0 := congrFun hQ (degShift0 s)
      dsimp only [homMulR2, LinearMap.coe_mk, AddHom.coe_mk] at hval
      have hge0 : 2 ≤ (degShift0 s).1.1.1 := by dsimp only [degShift0]; omega
      rw [dif_pos hge0] at hval
      have hs0 : (⟨(⟨(degShift0 s).1.1.1 - 2, by have := (degShift0 s).2; omega⟩,
          ⟨(degShift0 s).1.2.1.1, by have := (degShift0 s).2; omega⟩,
          ⟨(degShift0 s).1.2.2.1, by have := (degShift0 s).2; omega⟩),
          by dsimp only; have := (degShift0 s).2; omega⟩ : DegIdx d) = s := by
        apply Subtype.ext; apply Prod.ext
        · apply Fin.ext; dsimp only [degShift0]; omega
        · apply Prod.ext <;> apply Fin.ext <;> rfl
      rw [hs0] at hval
      have hterm1 : (if h : 2 ≤ (degShift0 s).1.2.1.1 then
          Q ⟨(⟨(degShift0 s).1.1.1, by have := (degShift0 s).2; omega⟩,
            ⟨(degShift0 s).1.2.1.1 - 2, by have := (degShift0 s).2; omega⟩,
            ⟨(degShift0 s).1.2.2.1, by have := (degShift0 s).2; omega⟩),
            by dsimp only; have := (degShift0 s).2; omega⟩ else 0) = 0 := by
        split_ifs with h1
        · exact ih (d - (s.1.1.1 + 2)) (by dsimp only [degShift0] at h1; have := s.2; omega) _ rfl
        · rfl
      have hterm2 : (if h : 2 ≤ (degShift0 s).1.2.2.1 then
          Q ⟨(⟨(degShift0 s).1.1.1, by have := (degShift0 s).2; omega⟩,
            ⟨(degShift0 s).1.2.1.1, by have := (degShift0 s).2; omega⟩,
            ⟨(degShift0 s).1.2.2.1 - 2, by have := (degShift0 s).2; omega⟩),
            by dsimp only; have := (degShift0 s).2; omega⟩ else 0) = 0 := by
        split_ifs with h2
        · exact ih (d - (s.1.1.1 + 2)) (by dsimp only [degShift0] at h2; have := s.2; omega) _ rfl
        · rfl
      rw [hterm1, hterm2, add_zero, add_zero] at hval
      exact hval
  funext s
  exact hzero (d - s.1.1.1) s rfl

private lemma homPoly_harmonic_decomp {d : ℕ} (P : HomPoly (d + 2)) :
    ∃ (H : HomPoly (d + 2)) (Q : HomPoly d), homLap H = 0 ∧ P = H + homMulR2 Q := by
  let T : HomPoly d →ₗ[ℝ] HomPoly d := homLap.comp homMulR2
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro Q hTQ
    have hbf : bfInner (homMulR2 Q) (homMulR2 Q) = 0 := by
      rw [bfInner_homMulR2]
      change bfInner Q (T Q) = 0
      rw [hTQ]
      unfold bfInner; simp
    have hmul0 : homMulR2 Q = 0 := by
      funext t
      have hnn : ∀ u : DegIdx (d + 2), 0 ≤
          ((u.1.1.1.factorial * u.1.2.1.1.factorial * u.1.2.2.1.factorial : ℕ) : ℝ) *
          homMulR2 Q u * homMulR2 Q u := fun u => by
        rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hnn u)).mp hbf t (Finset.mem_univ t)
      have hfac_pos : (0 : ℝ) < ((t.1.1.1.factorial * t.1.2.1.1.factorial * t.1.2.2.1.factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      rw [mul_assoc] at ht0
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp ht0).resolve_left hfac_pos.ne')
    exact homMulR2_injective (by simpa using hmul0)
  have hT_surj : Function.Surjective T := LinearMap.surjective_of_injective hT_inj
  obtain ⟨Q, hQ⟩ := hT_surj (homLap P)
  refine ⟨P - homMulR2 Q, Q, ?_, by abel⟩
  rw [map_sub, show homLap (homMulR2 Q) = T Q from rfl, hQ, sub_self]

private lemma vanish_sphere_interior_of_sphIntR_sq_zero {R r : ℝ} {v : E3 → ℂ}
    (hr_pos : 0 < r) (hR_lt_r : R < r)
    (hv_cd : ∀ x : E3, R < ‖x‖ → ContDiffAt ℝ 2 v x)
    (hsph_norm_zero : sphIntR r (fun y => ‖v y‖ ^ 2) = 0) :
    ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ φ_ang ∈ Set.Ioo (-Real.pi) Real.pi,
      v (r • sphereDir θ φ_ang) = 0 := by
  intro θ₀ hθ₀ φ₀ hφ₀
  by_contra hne
  have hpos : 0 < ‖v (r • sphereDir θ₀ φ₀)‖ ^ 2 * Real.sin θ₀ :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2)
  let f_pos : ℝ × ℝ → ℝ := fun q => ‖v (r • sphereDir q.1 q.2)‖ ^ 2 * Real.sin q.1
  have hf_cont : Continuous f_pos :=
    ((continuous_norm.comp (continuous_iff_continuousAt.mpr fun q =>
      ContinuousAt.comp (g := v) (f := fun p : ℝ × ℝ => r • sphereDir p.1 p.2)
        ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; exact hR_lt_r)).continuousAt)
        (continuous_r_smul_sphereDir r).continuousAt)).pow 2).mul
      (Real.continuous_sin.comp continuous_fst)
  have hnhds : {q : ℝ × ℝ | f_pos (θ₀, φ₀) / 2 < f_pos q} ∈ 𝓝 (θ₀, φ₀) :=
    (isOpen_lt continuous_const hf_cont).mem_nhds
      (show f_pos (θ₀, φ₀) / 2 < f_pos (θ₀, φ₀) by dsimp only [f_pos]; linarith)
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
  let δ' : ℝ := min (min (δ / 2) (min (θ₀ / 2) ((Real.pi - θ₀) / 2)))
    (min ((φ₀ + Real.pi) / 2) ((Real.pi - φ₀) / 2))
  have hδ'_pos : 0 < δ' := by
    dsimp only [δ']
    have h1 : 0 < θ₀ / 2 := by linarith [hθ₀.1]
    have h2 : 0 < (Real.pi - θ₀) / 2 := by linarith [hθ₀.2]
    have h3 : 0 < (φ₀ + Real.pi) / 2 := by linarith [hφ₀.1]
    have h4 : 0 < (Real.pi - φ₀) / 2 := by linarith [hφ₀.2]
    positivity
  have hδ'_lt_δ : δ' < δ := by
    have : δ' ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hθ_lo : 0 ≤ θ₀ - δ' := by
    have : δ' ≤ θ₀ / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith [hθ₀.1]
  have hθ_hi : θ₀ + δ' ≤ Real.pi := by
    have : δ' ≤ (Real.pi - θ₀) / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith [hθ₀.2]
  have hφ_lo : -Real.pi ≤ φ₀ - δ' := by
    have : δ' ≤ (φ₀ + Real.pi) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hφ₀.1]
  have hφ_hi : φ₀ + δ' ≤ Real.pi := by
    have : δ' ≤ (Real.pi - φ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hφ₀.2]
  have hbox_pos : ∀ θ ∈ Set.Icc (θ₀ - δ') (θ₀ + δ'), ∀ φ_ang ∈ Set.Icc (φ₀ - δ') (φ₀ + δ'),
      f_pos (θ₀, φ₀) / 2 ≤ f_pos (θ, φ_ang) := by
    intro θ hθ φ_ang hφ
    have hmem : (θ, φ_ang) ∈ Metric.ball (θ₀, φ₀) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩⟩
    exact (hδ_sub hmem).le
  have hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ_ang, 0 ≤ f_pos (θ, φ_ang) := fun θ hθ _ =>
    mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hinner_ge : ∀ θ ∈ Set.Icc (θ₀ - δ') (θ₀ + δ'),
      2 * δ' * (f_pos (θ₀, φ₀) / 2) ≤ ∫ φ_ang in (-Real.pi)..Real.pi, f_pos (θ, φ_ang) := by
    intro θ hθ
    have hθIcc : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hci : Continuous (fun φ_ang => f_pos (θ, φ_ang)) :=
      hf_cont.comp (f := fun φ_ang : ℝ => (θ, φ_ang)) (continuous_const.prodMk continuous_id)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hci.intervalIntegrable (μ := volume) (-Real.pi) (φ₀ - δ'))
      (hci.intervalIntegrable (μ := volume) (φ₀ - δ') (φ₀ + δ'))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hci.intervalIntegrable (μ := volume) (-Real.pi) (φ₀ + δ'))
      (hci.intervalIntegrable (μ := volume) (φ₀ + δ') Real.pi)
    have h1_nn : 0 ≤ ∫ φ_ang in (-Real.pi)..(φ₀ - δ'), f_pos (θ, φ_ang) :=
      intervalIntegral.integral_nonneg hφ_lo (fun φ_ang _ => hnonneg θ hθIcc φ_ang)
    have h3_nn : 0 ≤ ∫ φ_ang in (φ₀ + δ')..Real.pi, f_pos (θ, φ_ang) :=
      intervalIntegral.integral_nonneg hφ_hi (fun φ_ang _ => hnonneg θ hθIcc φ_ang)
    have h2_ge : 2 * δ' * (f_pos (θ₀, φ₀) / 2) ≤ ∫ φ_ang in (φ₀ - δ')..(φ₀ + δ'), f_pos (θ, φ_ang) := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : φ₀ - δ' ≤ φ₀ + δ')
        intervalIntegrable_const (hci.intervalIntegrable (μ := volume) _ _)
        (fun φ_ang hφ => hbox_pos θ hθ φ_ang hφ)
      rw [intervalIntegral.integral_const, smul_eq_mul, show (φ₀ + δ') - (φ₀ - δ') = 2 * δ' by ring] at hmono
      exact hmono
    linarith
  have houter_cont : Continuous (fun θ => ∫ φ_ang in (-Real.pi)..Real.pi, f_pos (θ, φ_ang)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun θ φ_ang => f_pos (θ, φ_ang)) hf_cont (-Real.pi) Real.pi
  have houter_nn : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ ∫ φ_ang in (-Real.pi)..Real.pi, f_pos (θ, φ_ang) :=
    fun θ hθ => intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun φ_ang _ => hnonneg θ hθ φ_ang)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (houter_cont.intervalIntegrable (μ := volume) 0 (θ₀ - δ'))
    (houter_cont.intervalIntegrable (μ := volume) (θ₀ - δ') (θ₀ + δ'))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (houter_cont.intervalIntegrable (μ := volume) 0 (θ₀ + δ'))
    (houter_cont.intervalIntegrable (μ := volume) (θ₀ + δ') Real.pi)
  have ho1 : 0 ≤ ∫ θ in (0 : ℝ)..(θ₀ - δ'), ∫ φ_ang in (-Real.pi)..Real.pi, f_pos (θ, φ_ang) :=
    intervalIntegral.integral_nonneg hθ_lo (fun θ hθ => houter_nn θ ⟨hθ.1, by linarith [hθ.2]⟩)
  have ho3 : 0 ≤ ∫ θ in (θ₀ + δ')..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi, f_pos (θ, φ_ang) :=
    intervalIntegral.integral_nonneg hθ_hi (fun θ hθ => houter_nn θ ⟨by linarith [hθ.1], hθ.2⟩)
  have ho2 : 2 * δ' * (2 * δ' * (f_pos (θ₀, φ₀) / 2)) ≤
      ∫ θ in (θ₀ - δ')..(θ₀ + δ'), ∫ φ_ang in (-Real.pi)..Real.pi, f_pos (θ, φ_ang) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : θ₀ - δ' ≤ θ₀ + δ')
      intervalIntegrable_const (houter_cont.intervalIntegrable (μ := volume) _ _) hinner_ge
    rw [intervalIntegral.integral_const, smul_eq_mul, show (θ₀ + δ') - (θ₀ - δ') = 2 * δ' by ring] at hmono
    exact hmono
  have htot_pos : 0 < 2 * δ' * (2 * δ' * (f_pos (θ₀, φ₀) / 2)) := by positivity
  unfold sphIntR at hsph_norm_zero
  change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi, f_pos (θ, φ_ang)) = 0 at hsph_norm_zero
  linarith

private lemma exists_sphereDir_of_norm_eq {r : ℝ} (hr_pos : 0 < r) {x : E3} (hnx : ‖x‖ = r) :
    ∃ θ₀ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ φ₀ ∈ Set.Icc (-Real.pi) Real.pi,
      r • sphereDir θ₀ φ₀ = x := by
  let dir : E3 := r⁻¹ • x
  have hω_norm : ‖dir‖ = 1 := by
    dsimp only [dir]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hr_pos.le, hnx, inv_mul_cancel₀ hr_pos.ne']
  have hω_sq : dir 0 ^ 2 + dir 1 ^ 2 + dir 2 ^ 2 = 1 := by
    have hsq : ‖dir‖ ^ 2 = 1 := by rw [hω_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
  have hd2_le : dir 2 ≤ 1 := by nlinarith [sq_nonneg (dir 0), sq_nonneg (dir 1), sq_nonneg (dir 2 - 1)]
  have hd2_ge : -1 ≤ dir 2 := by nlinarith [sq_nonneg (dir 0), sq_nonneg (dir 1), sq_nonneg (dir 2 + 1)]
  let θ₀ : ℝ := Real.arccos (dir 2)
  have hθ₀_Icc : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_θ₀ : Real.cos θ₀ = dir 2 := Real.cos_arccos hd2_ge hd2_le
  have hsin_nn : 0 ≤ Real.sin θ₀ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀_Icc.1 hθ₀_Icc.2
  have hsin_θ₀_sq : Real.sin θ₀ ^ 2 = dir 0 ^ 2 + dir 1 ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ₀; rw [hcos_θ₀] at this; linarith
  let φ₀ : ℝ := if dir 0 = 0 ∧ dir 1 = 0 then 0 else Complex.arg ⟨dir 0, dir 1⟩
  have hφ₀_Icc : φ₀ ∈ Set.Icc (-Real.pi) Real.pi := by
    dsimp only [φ₀]
    split_ifs
    · exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    · exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  refine ⟨θ₀, hθ₀_Icc, φ₀, hφ₀_Icc, ?_⟩
  have hω_eq : sphereDir θ₀ φ₀ = dir := by
    apply PiLp.ext; intro i; fin_cases i
    · show sphereDir θ₀ φ₀ 0 = dir 0
      rw [show sphereDir θ₀ φ₀ 0 = Real.sin θ₀ * Real.cos φ₀ by simp [sphereDir, mk3_apply_zero]]
      by_cases h01 : dir 0 = 0 ∧ dir 1 = 0
      · have hsin0 : Real.sin θ₀ = 0 := by nlinarith [hsin_θ₀_sq, h01.1, h01.2]
        rw [hsin0, zero_mul, h01.1]
      · dsimp only [φ₀]; rw [if_neg h01]
        let z : ℂ := ⟨dir 0, dir 1⟩
        have hz_ne : z ≠ 0 := by
          intro h0; apply h01; exact ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
        have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        have hzn : ‖z‖ = Real.sin θ₀ := by
          have hzsq : ‖z‖ ^ 2 = Real.sin θ₀ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp only [z]; linarith [hsin_θ₀_sq]
          nlinarith [norm_nonneg z, hsin_nn]
        rw [Complex.cos_arg hz_ne, ← hzn, mul_div_cancel₀ _ hzn_pos.ne']
    · show sphereDir θ₀ φ₀ 1 = dir 1
      rw [show sphereDir θ₀ φ₀ 1 = Real.sin θ₀ * Real.sin φ₀ by simp [sphereDir, mk3_apply_one]]
      by_cases h01 : dir 0 = 0 ∧ dir 1 = 0
      · have hsin0 : Real.sin θ₀ = 0 := by nlinarith [hsin_θ₀_sq, h01.1, h01.2]
        rw [hsin0, zero_mul, h01.2]
      · dsimp only [φ₀]; rw [if_neg h01]
        let z : ℂ := ⟨dir 0, dir 1⟩
        have hz_ne : z ≠ 0 := by
          intro h0; apply h01; exact ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
        have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        have hzn : ‖z‖ = Real.sin θ₀ := by
          have hzsq : ‖z‖ ^ 2 = Real.sin θ₀ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp only [z]; linarith [hsin_θ₀_sq]
          nlinarith [norm_nonneg z, hsin_nn]
        rw [Complex.sin_arg z, ← hzn, mul_div_cancel₀ _ hzn_pos.ne']
    · show sphereDir θ₀ φ₀ 2 = dir 2
      rw [show sphereDir θ₀ φ₀ 2 = Real.cos θ₀ by simp [sphereDir, mk3_apply_two]]
      exact hcos_θ₀
  rw [hω_eq]; dsimp only [dir]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]

private lemma vanish_sphere_of_sphIntR_sq_zero {R r : ℝ} {v : E3 → ℂ}
    (hr_pos : 0 < r) (hR_lt_r : R < r)
    (hv_cd : ∀ x : E3, R < ‖x‖ → ContDiffAt ℝ 2 v x)
    (hsph_norm_zero : sphIntR r (fun y => ‖v y‖ ^ 2) = 0) :
    ∀ x : E3, ‖x‖ = r → v x = 0 := by
  intro x hnx
  have hv_sph_zero := vanish_sphere_interior_of_sphIntR_sq_zero hr_pos hR_lt_r hv_cd hsph_norm_zero
  obtain ⟨θ₀, hθ₀_Icc, φ₀, hφ₀_Icc, hsph_eq_x⟩ := exists_sphereDir_of_norm_eq hr_pos hnx
  have hpi := Real.pi_gt_three
  have hinv_pos : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 2) := fun n => by positivity
  have hinv_le : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := fun n => by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨sθ, hsθ_Ioo⟩ : ∃ sθ : ℝ, ∀ n : ℕ, θ₀ + sθ * (1 / ((n : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) Real.pi := by
    by_cases h : θ₀ < Real.pi / 2
    · refine ⟨1, fun n => ⟨by linarith [hθ₀_Icc.1, hinv_pos n], by linarith [hinv_le n]⟩⟩
    · refine ⟨-1, fun n => ⟨by linarith [hinv_le n], by linarith [hθ₀_Icc.2, hinv_pos n]⟩⟩
  obtain ⟨sφ, hsφ_Ioo⟩ : ∃ sφ : ℝ, ∀ n : ℕ, φ₀ + sφ * (1 / ((n : ℝ) + 2)) ∈ Set.Ioo (-Real.pi) Real.pi := by
    by_cases h : φ₀ < 0
    · refine ⟨1, fun n => ⟨by linarith [hφ₀_Icc.1, hinv_pos n], by linarith [hinv_le n]⟩⟩
    · refine ⟨-1, fun n => ⟨by linarith [hinv_le n], by linarith [hφ₀_Icc.2, hinv_pos n]⟩⟩
  have hinv_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun n => by push_cast; ring
  have hθ_lim : Tendsto (fun n : ℕ => θ₀ + sθ * (1 / ((n : ℝ) + 2))) atTop (𝓝 θ₀) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_lim)
  have hφ_lim : Tendsto (fun n : ℕ => φ₀ + sφ * (1 / ((n : ℝ) + 2))) atTop (𝓝 φ₀) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv_lim)
  have hq_lim : Tendsto (fun n : ℕ => (θ₀ + sθ * (1 / ((n : ℝ) + 2)), φ₀ + sφ * (1 / ((n : ℝ) + 2))))
      atTop (𝓝 (θ₀, φ₀)) := hθ_lim.prodMk_nhds hφ_lim
  have hpt_lim : Tendsto (fun n : ℕ => r • sphereDir (θ₀ + sθ * (1 / ((n : ℝ) + 2))) (φ₀ + sφ * (1 / ((n : ℝ) + 2))))
      atTop (𝓝 x) := by
    have h1 := ((continuous_r_smul_sphereDir r).continuousAt (x := (θ₀, φ₀))).tendsto.comp hq_lim
    rwa [hsph_eq_x] at h1
  have hv_lim : Tendsto (fun n : ℕ => v (r • sphereDir (θ₀ + sθ * (1 / ((n : ℝ) + 2))) (φ₀ + sφ * (1 / ((n : ℝ) + 2)))))
      atTop (𝓝 (v x)) :=
    ((hv_cd x (by linarith)).continuousAt).tendsto.comp hpt_lim
  have hv_zero_lim : Tendsto (fun n : ℕ => v (r • sphereDir (θ₀ + sθ * (1 / ((n : ℝ) + 2))) (φ₀ + sφ * (1 / ((n : ℝ) + 2)))))
      atTop (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr fun n => (hv_sph_zero _ (hsθ_Ioo n) _ (hsφ_Ioo n)).symm
  exact tendsto_nhds_unique hv_lim hv_zero_lim

private theorem rellich_h1_proof : OMA.R_single_far_field_sound_soft_obstacle_R2.H1 := by
  intro k hk G v hG_open hG_conn ⟨R, hR_ext⟩ hv_cdOn hv_helmG hv_rad hv_ff
  have hv_cd : ∀ x : E3, R < ‖x‖ → ContDiffAt ℝ 2 v x := fun x hx =>
    hv_cdOn.contDiffAt (hG_open.mem_nhds (hR_ext x hx))
  have hv_helm : ∀ x : E3, R < ‖x‖ → Δ v x + (k : ℂ) ^ 2 * v x = 0 := fun x hx =>
    hv_helmG x (hR_ext x hx)
  obtain ⟨R₂, C₁, hR₂_gt, hC₁_pos, hv_dec⟩ :=
    uniform_decay_of_zero_farField hk hv_cd hv_helm hv_rad hv_ff
  have hR₂_R : R < R₂ := lt_of_le_of_lt (le_max_left R 1) (by linarith)
  -- Step A: For every d and every P : HomPoly d, the spherical moment vanishes for r ≥ R₂ + 1!
  have hmom_hom : ∀ d : ℕ, ∀ P : HomPoly d, ∀ r : ℝ, R₂ + 1 ≤ r →
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        v (r • sphereDir θ φ) * (evalHom P (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro P r hr
      rcases d with _ | _ | m
      · exact sphInt_harmonic_eq_zero hk hv_cd hv_helm hv_rad hR₂_gt hC₁_pos hv_dec 0 (evalHom P)
          (contDiff_evalHom P) (fun t _ x => evalHom_smul P t x)
          (laplacian_evalHom_zero_or_one (by omega) P) r hr
      · exact sphInt_harmonic_eq_zero hk hv_cd hv_helm hv_rad hR₂_gt hC₁_pos hv_dec 1 (evalHom P)
          (contDiff_evalHom P) (fun t _ x => evalHom_smul P t x)
          (laplacian_evalHom_zero_or_one (by omega) P) r hr
      · obtain ⟨H, Q, hH_lap, rfl⟩ := homPoly_harmonic_decomp P
        have hH_harm : ∀ x : E3, Δ (fun y => (evalHom H y : ℂ)) x = 0 := fun x => by
          rw [laplacian_evalHom H x, hH_lap]; unfold evalHom; simp
        have hH0 := sphInt_harmonic_eq_zero hk hv_cd hv_helm hv_rad hR₂_gt hC₁_pos hv_dec (m + 2) (evalHom H)
          (contDiff_evalHom H) (fun t _ x => evalHom_smul H t x) hH_harm r hr
        have hQ0 := ih m (by omega) Q r hr
        have hr_pos : 0 < r := lt_of_lt_of_le (by linarith [le_max_right R 1]) hr
        have hR_lt_r : R < r := by linarith
        have hpt : ∀ θ φ,
            v (r • sphereDir θ φ) * (evalHom (H + homMulR2 Q) (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ) =
            v (r • sphereDir θ φ) * (evalHom H (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ) +
            v (r • sphereDir θ φ) * (evalHom Q (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ) := by
          intro θ φ
          rw [evalHom_add, evalHom_homMulR2]
          have hnorm1 : (sphereDir θ φ) 0 ^ 2 + (sphereDir θ φ) 1 ^ 2 + (sphereDir θ φ) 2 ^ 2 = 1 := by
            have hn := norm_sphereDir θ φ
            have hsq : ‖sphereDir θ φ‖ ^ 2 = 1 := by rw [hn]; ring
            rw [EuclideanSpace.norm_sq_eq] at hsq
            simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
          rw [hnorm1, one_mul]; push_cast; ring
        have hcH : Continuous (fun q : ℝ × ℝ =>
            v (r • sphereDir q.1 q.2) * (evalHom H (sphereDir q.1 q.2) : ℂ) * (Real.sin q.1 : ℂ)) :=
          ((continuous_iff_continuousAt.mpr fun q =>
              ContinuousAt.comp (g := v) (f := fun p : ℝ × ℝ => r • sphereDir p.1 p.2)
                ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; exact hR_lt_r)).continuousAt)
                (continuous_r_smul_sphereDir r).continuousAt).mul
            (Complex.continuous_ofReal.comp ((contDiff_evalHom H).continuous.comp continuous_sphereDir))).mul
            (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
        have hcQ : Continuous (fun q : ℝ × ℝ =>
            v (r • sphereDir q.1 q.2) * (evalHom Q (sphereDir q.1 q.2) : ℂ) * (Real.sin q.1 : ℂ)) :=
          ((continuous_iff_continuousAt.mpr fun q =>
              ContinuousAt.comp (g := v) (f := fun p : ℝ × ℝ => r • sphereDir p.1 p.2)
                ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; exact hR_lt_r)).continuousAt)
                (continuous_r_smul_sphereDir r).continuousAt).mul
            (Complex.continuous_ofReal.comp ((contDiff_evalHom Q).continuous.comp continuous_sphereDir))).mul
            (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
        have hstep1 : ∀ θ, (∫ φ in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ) * (evalHom (H + homMulR2 Q) (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) =
            (∫ φ in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ) * (evalHom H (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) +
            (∫ φ in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ) * (evalHom Q (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ)) := fun θ => by
          have hiH : IntervalIntegrable (fun φ => v (r • sphereDir θ φ) * (evalHom H (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
              volume (-Real.pi) Real.pi := (hcH.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          have hiQ : IntervalIntegrable (fun φ => v (r • sphereDir θ φ) * (evalHom Q (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
              volume (-Real.pi) Real.pi := (hcQ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          rw [intervalIntegral.integral_congr (fun φ _ => hpt θ φ), intervalIntegral.integral_add hiH hiQ]
        simp_rw [hstep1]
        rw [intervalIntegral.integral_add
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
            (f := fun θ φ => v (r • sphereDir θ φ) * (evalHom H (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
            hcH (-Real.pi) Real.pi).intervalIntegrable _ _)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
            (f := fun θ φ => v (r • sphereDir θ φ) * (evalHom Q (sphereDir θ φ) : ℂ) * (Real.sin θ : ℂ))
            hcQ (-Real.pi) Real.pi).intervalIntegrable _ _),
          hH0, hQ0, add_zero]
  -- Step B: Every monomial x₀^a x₁^b x₂^c has zero spherical moment!
  have hmom_mono : ∀ (a b c : ℕ) (r : ℝ), R₂ + 1 ≤ r →
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (-Real.pi)..Real.pi,
        v (r • sphereDir θ φ) * (((sphereDir θ φ) 0 ^ a * (sphereDir θ φ) 1 ^ b * (sphereDir θ φ) 2 ^ c : ℝ) : ℂ) *
          (Real.sin θ : ℂ)) = 0 := by
    intro a b c r hr
    let t₀ : DegIdx (a + b + c) :=
      ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩), rfl⟩
    let P : HomPoly (a + b + c) := fun t => if t = t₀ then 1 else 0
    have hP_eval : ∀ x : E3, evalHom P x = x 0 ^ a * x 1 ^ b * x 2 ^ c := fun x => by
      unfold evalHom; dsimp only [P]
      rw [Finset.sum_eq_single t₀ (fun t _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ t₀) h)]
      simp [t₀]
    simpa [hP_eval] using hmom_hom (a + b + c) P r hr
  -- Step C: Stone-Weierstrass on S² := Metric.sphere (0 : E3) 1!
  let S2 : Type := Metric.sphere (0 : E3) 1
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  let coord : Fin 3 → C(S2, ℝ) := fun i =>
    ⟨fun x => x.1 i, (EuclideanSpace.proj i).continuous.comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(S2, ℝ) := Algebra.adjoin ℝ (Set.range coord)
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    have hval : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hex : ∃ i : Fin 3, x.1 i ≠ y.1 i := by
      by_contra hall; push Not at hall
      exact hval (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hex
    exact ⟨coord i, ⟨coord i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩
  -- Every f ∈ A is represented by a finite list of monomials (coeff, a, b, c)
  let IsPoly : C(S2, ℝ) → Prop := fun f =>
    ∃ L : List (ℝ × ℕ × ℕ × ℕ), ∀ x : S2,
      f x = (L.map fun t => t.1 * (x.1 0 ^ t.2.1 * x.1 1 ^ t.2.2.1 * x.1 2 ^ t.2.2.2)).sum
  have hA_poly : ∀ f ∈ A, IsPoly f := by
    intro f hf
    refine Algebra.adjoin_induction
      (p := fun g _ => IsPoly g)
      (mem := by
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨[(1, 1, 0, 0)], fun x => by simp [coord]; rfl⟩
        · exact ⟨[(1, 0, 1, 0)], fun x => by simp [coord]; rfl⟩
        · exact ⟨[(1, 0, 0, 1)], fun x => by simp [coord]; rfl⟩)
      (algebraMap := fun c => ⟨[(c, 0, 0, 0)], fun x => by simp⟩)
      (add := by
        rintro f₁ f₂ _ _ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
        refine ⟨L₁ ++ L₂, fun x => ?_⟩
        simp [List.map_append, List.sum_append, hL₁ x, hL₂ x])
      (mul := by
        rintro f₁ f₂ _ _ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
        have hmul_sum : ∀ (c : ℝ) (M : List ℝ), c * M.sum = (M.map (c * ·)).sum := fun c M => by
          induction M with
          | nil => simp
          | cons a as ih => simp [mul_add, ih]
        refine ⟨L₁.flatMap (fun t₁ => L₂.map (fun t₂ =>
          (t₁.1 * t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2.1 + t₂.2.2.1, t₁.2.2.2 + t₂.2.2.2))), fun x => ?_⟩
        change f₁ x * f₂ x = _
        rw [hL₁ x, hL₂ x]
        clear hL₁ hL₂
        induction L₁ with
        | nil => simp
        | cons t₁ rest ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
          rw [add_mul, ih]
          congr 1
          rw [hmul_sum, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun t₂ _ => ?_
          simp only [Function.comp_def, pow_add]; ring)
      hf
  -- For any r ≥ R₂ + 1 and any φ ∈ C(S2, ℝ), the spherical integral vanishes!
  have hmom_C : ∀ r : ℝ, R₂ + 1 ≤ r → ∀ φ : C(S2, ℝ),
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
        v (r • sphereDir θ φ_ang) * (φ ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) *
          (Real.sin θ : ℂ)) = 0 := by
    intro r hr φ
    have hr_pos : 0 < r := lt_of_lt_of_le (by linarith [le_max_right R 1]) hr
    have hR_lt_r : R < r := by linarith
    -- First prove it for every g ∈ A (using IsPoly + induction on L)
    have hmom_A : ∀ g ∈ A,
        (∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
          v (r • sphereDir θ φ_ang) * (g ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) *
            (Real.sin θ : ℂ)) = 0 := by
      intro g hg
      obtain ⟨L, hL⟩ := hA_poly g hg
      have hcongr : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
            v (r • sphereDir θ φ_ang) * (g ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) *
              (Real.sin θ : ℂ)) =
          ∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
            v (r • sphereDir θ φ_ang) *
              (((L.map fun t => t.1 * ((sphereDir θ φ_ang) 0 ^ t.2.1 * (sphereDir θ φ_ang) 1 ^ t.2.2.1 *
                (sphereDir θ φ_ang) 2 ^ t.2.2.2)).sum : ℝ) : ℂ) *
              (Real.sin θ : ℂ) :=
        intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ_ang _ => by
          rw [hL ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩]
      rw [hcongr]
      clear g hg hL hcongr
      induction L with
      | nil => simp
      | cons t rest ih =>
        have hcont_head : Continuous (fun q : ℝ × ℝ =>
            v (r • sphereDir q.1 q.2) *
              ((t.1 * ((sphereDir q.1 q.2) 0 ^ t.2.1 * (sphereDir q.1 q.2) 1 ^ t.2.2.1 *
                (sphereDir q.1 q.2) 2 ^ t.2.2.2) : ℝ) : ℂ) * (Real.sin q.1 : ℂ)) :=
          ((continuous_iff_continuousAt.mpr fun q =>
              ContinuousAt.comp (g := v) (f := fun p : ℝ × ℝ => r • sphereDir p.1 p.2)
                ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; exact hR_lt_r)).continuousAt)
                (continuous_r_smul_sphereDir r).continuousAt).mul
            (Complex.continuous_ofReal.comp (continuous_const.mul
              (((((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_sphereDir).pow _).mul
                (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_sphereDir).pow _)).mul
                (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_sphereDir).pow _))))).mul
            (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
        have hcont_tail : Continuous (fun q : ℝ × ℝ =>
            v (r • sphereDir q.1 q.2) *
              (((rest.map fun s => s.1 * ((sphereDir q.1 q.2) 0 ^ s.2.1 * (sphereDir q.1 q.2) 1 ^ s.2.2.1 *
                (sphereDir q.1 q.2) 2 ^ s.2.2.2)).sum : ℝ) : ℂ) * (Real.sin q.1 : ℂ)) := by
          have hlist_cont : Continuous (fun q : ℝ × ℝ =>
              (rest.map fun s => s.1 * ((sphereDir q.1 q.2) 0 ^ s.2.1 * (sphereDir q.1 q.2) 1 ^ s.2.2.1 *
                (sphereDir q.1 q.2) 2 ^ s.2.2.2)).sum) := by
            clear ih
            induction rest with
            | nil => simpa using continuous_const
            | cons s rest' ih' =>
              simp only [List.map_cons, List.sum_cons]
              exact (continuous_const.mul
                (((((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_sphereDir).pow _).mul
                  (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_sphereDir).pow _)).mul
                  (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_sphereDir).pow _))).add ih'
          exact ((continuous_iff_continuousAt.mpr fun q =>
              ContinuousAt.comp (g := v) (f := fun p : ℝ × ℝ => r • sphereDir p.1 p.2)
                ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; exact hR_lt_r)).continuousAt)
                (continuous_r_smul_sphereDir r).continuousAt).mul
            (Complex.continuous_ofReal.comp hlist_cont)).mul
            (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
        have hstep : ∀ θ,
            (∫ φ_ang in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ_ang) *
                ((((t :: rest).map fun s => s.1 * ((sphereDir θ φ_ang) 0 ^ s.2.1 * (sphereDir θ φ_ang) 1 ^ s.2.2.1 *
                  (sphereDir θ φ_ang) 2 ^ s.2.2.2)).sum : ℝ) : ℂ) * (Real.sin θ : ℂ)) =
            (∫ φ_ang in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ_ang) *
                ((t.1 * ((sphereDir θ φ_ang) 0 ^ t.2.1 * (sphereDir θ φ_ang) 1 ^ t.2.2.1 *
                  (sphereDir θ φ_ang) 2 ^ t.2.2.2) : ℝ) : ℂ) * (Real.sin θ : ℂ)) +
            (∫ φ_ang in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ_ang) *
                (((rest.map fun s => s.1 * ((sphereDir θ φ_ang) 0 ^ s.2.1 * (sphereDir θ φ_ang) 1 ^ s.2.2.1 *
                  (sphereDir θ φ_ang) 2 ^ s.2.2.2)).sum : ℝ) : ℂ) * (Real.sin θ : ℂ)) := fun θ => by
          have hpt : ∀ φ_ang,
              v (r • sphereDir θ φ_ang) *
                ((((t :: rest).map fun s => s.1 * ((sphereDir θ φ_ang) 0 ^ s.2.1 * (sphereDir θ φ_ang) 1 ^ s.2.2.1 *
                  (sphereDir θ φ_ang) 2 ^ s.2.2.2)).sum : ℝ) : ℂ) * (Real.sin θ : ℂ) =
              v (r • sphereDir θ φ_ang) *
                ((t.1 * ((sphereDir θ φ_ang) 0 ^ t.2.1 * (sphereDir θ φ_ang) 1 ^ t.2.2.1 *
                  (sphereDir θ φ_ang) 2 ^ t.2.2.2) : ℝ) : ℂ) * (Real.sin θ : ℂ) +
              v (r • sphereDir θ φ_ang) *
                (((rest.map fun s => s.1 * ((sphereDir θ φ_ang) 0 ^ s.2.1 * (sphereDir θ φ_ang) 1 ^ s.2.2.1 *
                  (sphereDir θ φ_ang) 2 ^ s.2.2.2)).sum : ℝ) : ℂ) * (Real.sin θ : ℂ) := fun φ_ang => by
            simp only [List.map_cons, List.sum_cons]; push_cast; ring
          have hi_head : IntervalIntegrable (fun φ_ang =>
              v (r • sphereDir θ φ_ang) *
                ((t.1 * ((sphereDir θ φ_ang) 0 ^ t.2.1 * (sphereDir θ φ_ang) 1 ^ t.2.2.1 *
                  (sphereDir θ φ_ang) 2 ^ t.2.2.2) : ℝ) : ℂ) * (Real.sin θ : ℂ)) volume (-Real.pi) Real.pi :=
            (hcont_head.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          have hi_tail : IntervalIntegrable (fun φ_ang =>
              v (r • sphereDir θ φ_ang) *
                (((rest.map fun s => s.1 * ((sphereDir θ φ_ang) 0 ^ s.2.1 * (sphereDir θ φ_ang) 1 ^ s.2.2.1 *
                  (sphereDir θ φ_ang) 2 ^ s.2.2.2)).sum : ℝ) : ℂ) * (Real.sin θ : ℂ)) volume (-Real.pi) Real.pi :=
            (hcont_tail.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          rw [intervalIntegral.integral_congr (fun φ_ang _ => hpt φ_ang), intervalIntegral.integral_add hi_head hi_tail]
        simp_rw [hstep]
        rw [intervalIntegral.integral_add
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
            (f := fun θ φ_ang => v (r • sphereDir θ φ_ang) *
              ((t.1 * ((sphereDir θ φ_ang) 0 ^ t.2.1 * (sphereDir θ φ_ang) 1 ^ t.2.2.1 *
                (sphereDir θ φ_ang) 2 ^ t.2.2.2) : ℝ) : ℂ) * (Real.sin θ : ℂ))
            hcont_head (-Real.pi) Real.pi).intervalIntegrable _ _)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
            (f := fun θ φ_ang => v (r • sphereDir θ φ_ang) *
              (((rest.map fun s => s.1 * ((sphereDir θ φ_ang) 0 ^ s.2.1 * (sphereDir θ φ_ang) 1 ^ s.2.2.1 *
                (sphereDir θ φ_ang) 2 ^ s.2.2.2)).sum : ℝ) : ℂ) * (Real.sin θ : ℂ))
            hcont_tail (-Real.pi) Real.pi).intervalIntegrable _ _),
          ih, add_zero]
        have hhead0 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
            v (r • sphereDir θ φ_ang) *
              ((t.1 * ((sphereDir θ φ_ang) 0 ^ t.2.1 * (sphereDir θ φ_ang) 1 ^ t.2.2.1 *
                (sphereDir θ φ_ang) 2 ^ t.2.2.2) : ℝ) : ℂ) * (Real.sin θ : ℂ)) =
            (t.1 : ℂ) * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ_ang) *
                (((sphereDir θ φ_ang) 0 ^ t.2.1 * (sphereDir θ φ_ang) 1 ^ t.2.2.1 *
                  (sphereDir θ φ_ang) 2 ^ t.2.2.2 : ℝ) : ℂ) * (Real.sin θ : ℂ)) := by
          simp_rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ_ang _ => by
            push_cast; ring
        rw [hhead0, hmom_mono t.2.1 t.2.2.1 t.2.2.2 r hr, mul_zero]
    -- Now use Stone-Weierstrass to approximate φ uniformly by g ∈ A!
    let Iφ : ℂ := ∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
      v (r • sphereDir θ φ_ang) * (φ ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ)
    suffices hnorm0 : ‖Iφ‖ = 0 from norm_eq_zero.mp hnorm0
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hMv : ∃ M_v : ℝ, 0 < M_v ∧ ∀ θ φ_ang, ‖v (r • sphereDir θ φ_ang)‖ ≤ M_v := by
      refine ⟨C₁ / r ^ 2 + 1, by positivity, fun θ φ_ang => ?_⟩
      have := hv_dec r (by linarith) (sphereDir θ φ_ang) (norm_sphereDir θ φ_ang)
      linarith
    obtain ⟨M_v, hMv_pos, hMv_bd⟩ := hMv
    obtain ⟨⟨g, hgA⟩, hnear⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hA_sep φ
        (ε / (4 * Real.pi * M_v)) (by positivity)
    have hsub_eq : Iφ = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
        v (r • sphereDir θ φ_ang) * ((φ ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ -
          g ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℝ) : ℂ) * (Real.sin θ : ℂ) := by
      have hg0 := hmom_A g hgA
      have hc_v : Continuous (fun q : ℝ × ℝ => v (r • sphereDir q.1 q.2)) :=
        continuous_iff_continuousAt.mpr fun q =>
          ContinuousAt.comp (g := v) (f := fun p : ℝ × ℝ => r • sphereDir p.1 p.2)
            ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; exact hR_lt_r)).continuousAt)
            (continuous_r_smul_sphereDir r).continuousAt
      have hsp : Continuous (fun q : ℝ × ℝ => (⟨sphereDir q.1 q.2, by simp [norm_sphereDir]⟩ : S2)) :=
        continuous_sphereDir.subtype_mk _
      have hcφ : Continuous (fun q : ℝ × ℝ =>
          v (r • sphereDir q.1 q.2) * (φ ⟨sphereDir q.1 q.2, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin q.1 : ℂ)) :=
        (hc_v.mul (Complex.continuous_ofReal.comp (φ.continuous.comp hsp))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
      have hcg : Continuous (fun q : ℝ × ℝ =>
          v (r • sphereDir q.1 q.2) * (g ⟨sphereDir q.1 q.2, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin q.1 : ℂ)) :=
        (hc_v.mul (Complex.continuous_ofReal.comp (g.continuous.comp hsp))).mul
          (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
      calc Iφ = Iφ - (∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ_ang) * (g ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ)) := by
            rw [hg0, sub_zero]
        _ = ∫ θ in (0 : ℝ)..Real.pi,
              ((∫ φ_ang in (-Real.pi)..Real.pi,
                  v (r • sphereDir θ φ_ang) * (φ ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ)) -
               (∫ φ_ang in (-Real.pi)..Real.pi,
                  v (r • sphereDir θ φ_ang) * (g ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ))) := by
            rw [← intervalIntegral.integral_sub
              ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
                (f := fun θ φ_ang => v (r • sphereDir θ φ_ang) *
                  (φ ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ))
                hcφ (-Real.pi) Real.pi).intervalIntegrable _ _)
              ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
                (f := fun θ φ_ang => v (r • sphereDir θ φ_ang) *
                  (g ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ))
                hcg (-Real.pi) Real.pi).intervalIntegrable _ _)]
        _ = _ := by
            refine intervalIntegral.integral_congr fun θ _ => ?_
            have hiφ : IntervalIntegrable (fun φ_ang =>
                v (r • sphereDir θ φ_ang) * (φ ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ))
                volume (-Real.pi) Real.pi := (hcφ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
            have hig : IntervalIntegrable (fun φ_ang =>
                v (r • sphereDir θ φ_ang) * (g ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ))
                volume (-Real.pi) Real.pi := (hcg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
            rw [← intervalIntegral.integral_sub hiφ hig]
            exact intervalIntegral.integral_congr fun φ_ang _ => by push_cast; ring
    rw [hsub_eq]
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ_ang ∈ Set.Icc (-Real.pi) Real.pi,
        ‖v (r • sphereDir θ φ_ang) * ((φ ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ -
          g ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℝ) : ℂ) * (Real.sin θ : ℂ)‖ ≤
          (ε / (4 * Real.pi)) * Real.sin θ := by
      intro θ hθ φ_ang _
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      have hdiff_le : |φ ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ -
          g ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩| ≤ ε / (4 * Real.pi * M_v) := by
        rw [abs_sub_comm]
        have h1 : ‖(g - φ) ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩‖ ≤ ‖g - φ‖ :=
          ContinuousMap.norm_coe_le_norm (g - φ) _
        simpa [Real.norm_eq_abs] using h1.trans hnear.le
      calc ‖v (r • sphereDir θ φ_ang)‖ * |φ _ - g _| ≤ M_v * (ε / (4 * Real.pi * M_v)) :=
            mul_le_mul (hMv_bd θ φ_ang) hdiff_le (abs_nonneg _) hMv_pos.le
        _ = ε / (4 * Real.pi) := by field_simp [hMv_pos.ne', Real.pi_ne_zero]
    have hsin_eq : (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (-Real.pi)..Real.pi, (ε / (4 * Real.pi)) * Real.sin θ) = ε := by
      have h1 := sphIntR_const r (ε / (4 * Real.pi))
      unfold sphIntR at h1
      rw [h1]; field_simp [Real.pi_ne_zero]
    rw [← hsin_eq]
    refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le ?_ ?_
    · refine Eventually.of_forall fun θ hθ => ?_
      exact intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
        (Eventually.of_forall fun φ_ang hφ => hpt θ (Set.Ioc_subset_Icc_self hθ) φ_ang (Set.Ioc_subset_Icc_self hφ))
        intervalIntegrable_const
    · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun θ _φ => (ε / (4 * Real.pi)) * Real.sin θ)
        (continuous_const.mul (Real.continuous_sin.comp continuous_fst)) (-Real.pi) Real.pi).intervalIntegrable _ _)
  -- Step D: v vanishes on {x : E3 | R₂ + 1 < ‖x‖}!
  have hv_ext_zero : ∀ x : E3, R₂ + 1 < ‖x‖ → v x = 0 := by
    intro x hx
    let r : ℝ := ‖x‖
    have hr : R₂ + 1 ≤ r := hx.le
    have hr_pos : 0 < r := lt_of_lt_of_le (by linarith [le_max_right R 1]) hr
    have hR_lt_r : R < r := by linarith
    have hv_cont_S2 : Continuous (fun dir : S2 => v (r • dir.1)) := by
      have hmap : Continuous (fun dir' : S2 => r • dir'.1) := by fun_prop
      exact continuous_iff_continuousAt.mpr fun dir =>
        ContinuousAt.comp (g := v) (f := fun dir' : S2 => r • dir'.1)
          ((hv_cd _ (by
            have hω : ‖dir.1‖ = 1 := by have h := dir.2; simp only [Metric.mem_sphere, dist_zero_right] at h; exact h
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hω, mul_one]; exact hR_lt_r)).continuousAt)
          hmap.continuousAt
    let φ_re : C(S2, ℝ) := ⟨fun dir => (v (r • dir.1)).re, Complex.continuous_re.comp hv_cont_S2⟩
    let φ_im : C(S2, ℝ) := ⟨fun dir => -(v (r • dir.1)).im, (Complex.continuous_im.comp hv_cont_S2).neg⟩
    have h0_re := hmom_C r hr φ_re
    have h0_im := hmom_C r hr φ_im
    have hsph_norm_zero : sphIntR r (fun y => ‖v y‖ ^ 2) = 0 := by
      have hC : ((sphIntR r (fun y => ‖v y‖ ^ 2) : ℝ) : ℂ) = 0 := by
        rw [← sphInt_ofReal]
        unfold sphInt
        have hcomb : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
              ((‖v (r • sphereDir θ φ_ang)‖ ^ 2 : ℝ) : ℂ) * (Real.sin θ : ℂ)) =
            (∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ_ang) * (φ_re ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ)) +
            Complex.I * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ_ang in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ_ang) * (φ_im ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ)) := by
          have hc_v : Continuous (fun q : ℝ × ℝ => v (r • sphereDir q.1 q.2)) :=
            continuous_iff_continuousAt.mpr fun q =>
              ContinuousAt.comp (g := v) (f := fun p : ℝ × ℝ => r • sphereDir p.1 p.2)
                ((hv_cd _ (by rw [norm_smul_sphereDir hr_pos.le]; exact hR_lt_r)).continuousAt)
                (continuous_r_smul_sphereDir r).continuousAt
          have hsp : Continuous (fun q : ℝ × ℝ => (⟨sphereDir q.1 q.2, by simp [norm_sphereDir]⟩ : S2)) :=
            continuous_sphereDir.subtype_mk _
          have hc1 : Continuous (fun q : ℝ × ℝ =>
              v (r • sphereDir q.1 q.2) * (φ_re ⟨sphereDir q.1 q.2, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin q.1 : ℂ)) :=
            (hc_v.mul (Complex.continuous_ofReal.comp (φ_re.continuous.comp hsp))).mul
              (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
          have hc2 : Continuous (fun q : ℝ × ℝ =>
              v (r • sphereDir q.1 q.2) * (φ_im ⟨sphereDir q.1 q.2, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin q.1 : ℂ)) :=
            (hc_v.mul (Complex.continuous_ofReal.comp (φ_im.continuous.comp hsp))).mul
              (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))
          have hi1_out : IntervalIntegrable (fun θ => ∫ φ_ang in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ_ang) * (φ_re ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ))
              volume 0 Real.pi :=
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
              (f := fun θ φ_ang => v (r • sphereDir θ φ_ang) *
                (φ_re ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ))
              hc1 (-Real.pi) Real.pi).intervalIntegrable _ _
          have hi2_out : IntervalIntegrable (fun θ => Complex.I * ∫ φ_ang in (-Real.pi)..Real.pi,
              v (r • sphereDir θ φ_ang) * (φ_im ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ))
              volume 0 Real.pi :=
            (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
              (f := fun θ φ_ang => v (r • sphereDir θ φ_ang) *
                (φ_im ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ))
              hc2 (-Real.pi) Real.pi)).intervalIntegrable _ _
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1_out hi2_out]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hi1_in : IntervalIntegrable (fun φ_ang =>
              v (r • sphereDir θ φ_ang) * (φ_re ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ))
              volume (-Real.pi) Real.pi :=
            (hc1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          have hi2_in : IntervalIntegrable (fun φ_ang => Complex.I *
              (v (r • sphereDir θ φ_ang) * (φ_im ⟨sphereDir θ φ_ang, by simp [norm_sphereDir]⟩ : ℂ) * (Real.sin θ : ℂ)))
              volume (-Real.pi) Real.pi :=
            (continuous_const.mul (hc2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1_in hi2_in]
          refine intervalIntegral.integral_congr fun φ_ang _ => ?_
          have hnorm_id : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (z.re : ℂ) + Complex.I * (z * ((-z.im : ℝ) : ℂ)) := by
            intro z
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            apply Complex.ext <;> simp <;> ring
          have hpt := hnorm_id (v (r • sphereDir θ φ_ang))
          dsimp only [φ_re, φ_im, ContinuousMap.coe_mk]
          calc ((‖v (r • sphereDir θ φ_ang)‖ ^ 2 : ℝ) : ℂ) * (Real.sin θ : ℂ)
              = (v (r • sphereDir θ φ_ang) * ((v (r • sphereDir θ φ_ang)).re : ℂ) +
                  Complex.I * (v (r • sphereDir θ φ_ang) * ((-(v (r • sphereDir θ φ_ang)).im : ℝ) : ℂ))) *
                  (Real.sin θ : ℂ) := by rw [hpt]
            _ = _ := by ring
        rw [hcomb, h0_re, h0_im]; ring
      exact Complex.ofReal_injective hC
    exact vanish_sphere_of_sphIntR_sq_zero hr_pos hR_lt_r hv_cd hsph_norm_zero x rfl
  -- Step E: Conclude v = 0 on all of G via Unique Continuation Principle (helmholtz_ucp = H2)!
  let U : Set E3 := {x : E3 | R₂ + 1 < ‖x‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU_ne : U.Nonempty := by
    refine ⟨mk3 (R₂ + 2) 0 0, ?_⟩
    show R₂ + 1 < ‖mk3 (R₂ + 2) 0 0‖
    have hpos : 0 < R₂ + 2 := by linarith [le_max_right R 1]
    have hnorm : ‖mk3 (R₂ + 2) 0 0‖ = R₂ + 2 := by
      have hsq : ‖mk3 (R₂ + 2) 0 0‖ ^ 2 = (R₂ + 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, mk3]
      nlinarith [norm_nonneg (mk3 (R₂ + 2) 0 0)]
    linarith
  have hU_sub : U ⊆ G := fun x hx => hR_ext x (by show R < ‖x‖; have : R₂ + 1 < ‖x‖ := hx; linarith)
  exact helmholtz_ucp k hk G U v hG_open hG_conn hU_open hU_ne hU_sub hv_cdOn hv_helmG hv_ext_zero

end RellichH1

theorem OMA.solution : OMA.R_single_far_field_sound_soft_obstacle_R2.H1 :=
  rellich_h1_proof
