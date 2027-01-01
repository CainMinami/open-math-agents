import OMAStatements.S_mo_434486_c2

open Set Filter Topology
open scoped RealInnerProductSpace

namespace OMA.P_mo_434486_c2

/-! ### 1. Basic gradient and line-slice helpers on real Hilbert spaces -/

lemma inner_gradient_eq_fderiv {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x v : E) :
    ⟪gradient f x, v⟫ = fderiv ℝ f x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

lemma hasDerivAt_line {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) ⟪gradient f (x + t • v), v⟫ t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have h2 := (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  rwa [← inner_gradient_eq_fderiv] at h2

lemma hasDerivAt_norm_sq_half {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) :
    HasGradientAt (fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasFDerivAt_id x).norm_sq.const_mul (1 / 2 : ℝ)
  have hfe : (InnerProductSpace.toDual ℝ E x) =
      (1 / 2 : ℝ) • (2 • (innerSL ℝ) (id x) ∘SL ContinuousLinearMap.id ℝ E) := by
    ext v; simp
  have hfun : (fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) = fun y : E => (1 / 2 : ℝ) * ‖id y‖ ^ 2 := rfl
  rw [hfun, hfe]
  exact h

lemma fderiv_quad_sub {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f) (L : ℝ) (x : E) :
    HasGradientAt (fun y : E => L / 2 * ‖y‖ ^ 2 - f y) (L • x - gradient f x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hq : HasFDerivAt (fun y : E => L / 2 * ‖y‖ ^ 2) (InnerProductSpace.toDual ℝ E (L • x)) x := by
    have h := (hasDerivAt_norm_sq_half x).hasFDerivAt.const_mul L
    have hfun : (fun y : E => L / 2 * ‖y‖ ^ 2) = fun y : E => L * ((1 / 2 : ℝ) * ‖y‖ ^ 2) := by
      ext y; ring
    have hfe : InnerProductSpace.toDual ℝ E (L • x) = L • InnerProductSpace.toDual ℝ E x := by
      ext v; simp
    rw [hfun, hfe]; exact h
  have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f x)) x := by
    rw [← hasGradientAt_iff_hasFDerivAt]; exact (hf x).hasFDerivAt.hasGradientAt
  have hsub := hq.sub hf'
  rw [← map_sub] at hsub
  exact hsub

lemma convexOn_of_monotone_gradient {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f)
    (hmono : ∀ x y : E, 0 ≤ ⟪gradient f x - gradient f y, x - y⟫) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  let φ : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hφd : ∀ t : ℝ, HasDerivAt φ ⟪gradient f (x + t • (y - x)), y - x⟫ t :=
    fun t => hasDerivAt_line hf x (y - x) t
  have hφ_diff : Differentiable ℝ φ := fun t => (hφd t).differentiableAt
  have hderiv_mono : Monotone (deriv φ) := by
    intro s t hst
    rw [(hφd s).deriv, (hφd t).deriv]
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hm := hmono (x + t • (y - x)) (x + s • (y - x))
      have hdiff_pt : (x + t • (y - x)) - (x + s • (y - x)) = (t - s) • (y - x) := by
        rw [sub_smul]; abel
      rw [hdiff_pt, inner_smul_right, inner_sub_left] at hm
      have hpos : 0 < t - s := sub_pos.mpr hlt
      nlinarith
  have hle : φ b ≤ a * φ 0 + b * φ 1 := by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; norm_num
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; norm_num
      · have hb_lt : b < 1 := by linarith
        obtain ⟨c₁, hc₁, hs₁⟩ := exists_deriv_eq_slope φ hb_pos
          hφ_diff.continuous.continuousOn hφ_diff.differentiableOn
        obtain ⟨c₂, hc₂, hs₂⟩ := exists_deriv_eq_slope φ hb_lt
          hφ_diff.continuous.continuousOn hφ_diff.differentiableOn
        have hcm : deriv φ c₁ ≤ deriv φ c₂ := hderiv_mono (le_trans hc₁.2.le hc₂.1.le)
        rw [hs₁, hs₂, sub_zero, div_le_div_iff₀ hb_pos (sub_pos.mpr hb_lt)] at hcm
        have : a = 1 - b := by linarith
        rw [this]; nlinarith
  have hpt : x + b • (y - x) = a • x + b • y := by
    have : a = 1 - b := by linarith
    rw [this, sub_smul, one_smul, smul_sub]; abel
  simpa only [φ, hpt, zero_smul, add_zero, one_smul, add_sub_cancel, smul_eq_mul] using hle

lemma first_order_of_convexOn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (x y : E) :
    f x + ⟪gradient f x, y - x⟫ ≤ f y := by
  have hslope : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (f (x + t • (y - x)) - f x) / t ≤ f y - f x := by
    intro t ht0 ht1
    have h := hconv.2 (mem_univ x) (mem_univ y) (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hpt] at h
    simp only [smul_eq_mul] at h
    rw [div_le_iff₀ ht0]
    linarith
  have hd : HasDerivAt (fun t : ℝ => f (x + t • (y - x))) ⟪gradient f x, y - x⟫ 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_line hf x (y - x) 0
  have htend : Tendsto (fun t : ℝ => (f (x + t • (y - x)) - f x) / t) (𝓝[>] 0)
      (𝓝 ⟪gradient f x, y - x⟫) := by
    have h1 := hd.tendsto_slope_zero_right
    simpa only [smul_eq_mul, inv_mul_eq_div, zero_add, zero_smul, add_zero] using h1
  have hle : ⟪gradient f x, y - x⟫ ≤ f y - f x :=
    le_of_tendsto htend (by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hslope t ht.1 ht.2)
  linarith

/-! ### 2. Six-way equivalence for `C¹` convex `L`-smooth functions -/

lemma six_way_equiv (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : ℝ) (hL : 0 < L) (hf1 : ContDiff ℝ 1 f) (hconv : ConvexOn ℝ Set.univ f) :
    let c1 := ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖
    let c2 := ConvexOn ℝ Set.univ (fun x : E => L / 2 * ‖x‖ ^ 2 - f x)
    let c3 := ∀ x y : E, f y ≤ f x + ⟪gradient f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2
    let c4 := ∀ x y : E, ⟪gradient f x - gradient f y, x - y⟫ ≤ L * ‖x - y‖ ^ 2
    let c5 := ∀ x y : E,
      f x + ⟪gradient f x, y - x⟫ + 1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y
    let c6 := ∀ x y : E,
      1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫
    (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c3 ↔ c4) ∧ (c4 ↔ c5) ∧ (c5 ↔ c6) := by
  have hf : Differentiable ℝ f := hf1.differentiable (by norm_num)
  intro c1 c2 c3 c4 c5 c6
  have h14 : c1 → c4 := fun h1 x y =>
    calc ⟪gradient f x - gradient f y, x - y⟫
        ≤ ‖gradient f x - gradient f y‖ * ‖x - y‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖x - y‖) * ‖x - y‖ := mul_le_mul_of_nonneg_right (h1 x y) (norm_nonneg _)
      _ = L * ‖x - y‖ ^ 2 := by ring
  have h42 : c4 → c2 := fun h4 => by
    let g : E → ℝ := fun x => L / 2 * ‖x‖ ^ 2 - f x
    have hg_grad : ∀ x : E, gradient g x = L • x - gradient f x :=
      fun x => (fderiv_quad_sub hf L x).gradient
    have hg_diff : Differentiable ℝ g := fun x => (fderiv_quad_sub hf L x).hasFDerivAt.differentiableAt
    refine convexOn_of_monotone_gradient hg_diff fun x y => ?_
    rw [hg_grad x, hg_grad y,
      show (L • x - gradient f x) - (L • y - gradient f y) =
        L • (x - y) - (gradient f x - gradient f y) by rw [smul_sub]; abel,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    linarith [h4 x y]
  have h23 : c2 → c3 := fun h2 x y => by
    let g : E → ℝ := fun z => L / 2 * ‖z‖ ^ 2 - f z
    have hg_grad : gradient g x = L • x - gradient f x := (fderiv_quad_sub hf L x).gradient
    have hg_diff : Differentiable ℝ g := fun z => (fderiv_quad_sub hf L z).hasFDerivAt.differentiableAt
    have hfo := first_order_of_convexOn h2 hg_diff x y
    rw [hg_grad, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hfo
    have hsq : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫ + ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hlin : ⟪x, y - x⟫ = ⟪x, y⟫ - ‖x‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hfo' : L / 2 * ‖x‖ ^ 2 - f x + (L * ⟪x, y - x⟫ - ⟪gradient f x, y - x⟫) ≤
        L / 2 * ‖y‖ ^ 2 - f y := hfo
    nlinarith [hsq, hlin]
  have h35 : c3 → c5 := fun h3 x y => by
    let φ : E → ℝ := fun z => f z - f x - ⟪gradient f x, z - x⟫
    have hφ_nonneg : ∀ z : E, 0 ≤ φ z := fun z => by
      dsimp only [φ]; linarith [first_order_of_convexOn hconv hf x z]
    have hφ_grad : ∀ z : E, HasGradientAt φ (gradient f z - gradient f x) z := fun z => by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hlin : HasFDerivAt (fun w : E => ⟪gradient f x, w - x⟫)
          (InnerProductSpace.toDual ℝ E (gradient f x)) z := by
        have h1 : HasFDerivAt (fun w : E => w - x) (ContinuousLinearMap.id ℝ E) z :=
          (hasFDerivAt_id z).sub_const x
        have h2 := (InnerProductSpace.toDual ℝ E (gradient f x)).hasFDerivAt.comp z h1
        have hfe : InnerProductSpace.toDual ℝ E (gradient f x) =
            InnerProductSpace.toDual ℝ E (gradient f x) ∘SL ContinuousLinearMap.id ℝ E := by
          ext v; simp
        rw [hfe]; exact h2
      have hfz : HasFDerivAt (fun w : E => f w - f x) (InnerProductSpace.toDual ℝ E (gradient f z)) z := by
        rw [← hasGradientAt_iff_hasFDerivAt]
        exact (hf z).hasFDerivAt.hasGradientAt.sub_const (f x)
      have hsub := hfz.sub hlin
      rw [← map_sub] at hsub
      exact hsub
    have hφ_sm : ∀ z w : E, φ w ≤ φ z + ⟪gradient f z - gradient f x, w - z⟫ + L / 2 * ‖w - z‖ ^ 2 := by
      intro z w
      have h := h3 z w
      dsimp only [φ]
      rw [inner_sub_left, show w - x = (w - z) + (z - x) by abel, inner_add_right]
      linarith
    let v : E := gradient f y - gradient f x
    let z : E := y - (1 / L) • v
    have hstep := hφ_sm y z
    have hzy : z - y = -(1 / L) • v := by simp [z]
    rw [hzy, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_neg (by linarith [show 0 < 1 / L by positivity] : -(1 / L) < 0),
      show ⟪gradient f y - gradient f x, v⟫ = ‖v‖ ^ 2 by exact real_inner_self_eq_norm_sq v,
      mul_pow] at hstep
    have h0 := hφ_nonneg z
    have halg : -(1 / L) * ‖v‖ ^ 2 + L / 2 * ((-( -(1 / L))) ^ 2 * ‖v‖ ^ 2) =
        -(1 / (2 * L)) * ‖v‖ ^ 2 := by
      field_simp [hL.ne']; ring
    have hnorm_sym : ‖v‖ ^ 2 = ‖gradient f x - gradient f y‖ ^ 2 := by
      dsimp only [v]; rw [norm_sub_rev]
    have hstep' : f z - f x - ⟪gradient f x, z - x⟫ ≤
        f y - f x - ⟪gradient f x, y - x⟫ - 1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 := by
      rw [← hnorm_sym]; linarith [hstep, halg]
    have h0' : 0 ≤ f z - f x - ⟪gradient f x, z - x⟫ := h0
    linarith
  have h56 : c5 → c6 := fun h5 x y => by
    have ha := h5 x y
    have hb := h5 y x
    rw [norm_sub_rev (gradient f y) (gradient f x)] at hb
    have hsum : ⟪gradient f x, y - x⟫ + ⟪gradient f y, x - y⟫ =
        -⟪gradient f x - gradient f y, x - y⟫ := by
      rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
    have hhalf : 1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 +
        1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 =
        1 / L * ‖gradient f x - gradient f y‖ ^ 2 := by ring
    linarith [ha, hb, hsum, hhalf]
  have h61 : c6 → c1 := fun h6 x y => by
    by_cases h0 : ‖gradient f x - gradient f y‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖gradient f x - gradient f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤
          ‖gradient f x - gradient f y‖ * ‖x - y‖ :=
        (h6 x y).trans (real_inner_le_norm _ _)
      have h2 : 1 / L * ‖gradient f x - gradient f y‖ ≤ ‖x - y‖ := by
        nlinarith [sq (‖gradient f x - gradient f y‖)]
      calc ‖gradient f x - gradient f y‖
          = L * (1 / L * ‖gradient f x - gradient f y‖) := by field_simp [hL.ne']
        _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left h2 hL.le
  have h12 : c1 ↔ c2 := ⟨fun h => h42 (h14 h), fun h => h61 (h56 (h35 (h23 h)))⟩
  have h23' : c2 ↔ c3 := ⟨h23, fun h => h42 (h14 (h61 (h56 (h35 h))))⟩
  have h34' : c3 ↔ c4 := ⟨fun h => h14 (h61 (h56 (h35 h))), fun h => h23 (h42 h)⟩
  have h45' : c4 ↔ c5 := ⟨fun h => h35 (h23 (h42 h)), fun h => h14 (h61 (h56 h))⟩
  have h56' : c5 ↔ c6 := ⟨h56, fun h => h35 (h23 (h42 (h14 (h61 h))))⟩
  exact ⟨h12, h23', h34', h45', h56'⟩

/-! ### 3. Second-difference characterization without assuming `C¹` -/

lemma exists_subgradient_of_convexOn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f) (x : E) :
    ∃ p : E, ∀ y : E, f x + ⟪p, y - x⟫ ≤ f y := by
  have hcont : Continuous f :=
    continuousOn_univ.mp (by
      simpa only [interior_univ] using hconv.continuousOn_interior)
  let epi : Set (E × ℝ) := {z : E × ℝ | f z.1 < z.2}
  have hconv_epi : Convex ℝ epi := by
    intro u hu v hv a b ha hb hab
    simp only [epi, mem_ofPred_eq] at hu hv ⊢
    change f (a • u.1 + b • v.1) < a * u.2 + b * v.2
    have h1 := hconv.2 (mem_univ u.1) (mem_univ v.1) ha hb hab
    simp only [smul_eq_mul] at h1
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hv
    · have h2 : a * f u.1 < a * u.2 := mul_lt_mul_of_pos_left hu ha_pos
      have h3 : b * f v.1 ≤ b * v.2 := mul_le_mul_of_nonneg_left hv.le hb
      linarith
  have hopen_epi : IsOpen epi :=
    isOpen_lt (hcont.comp continuous_fst) continuous_snd
  have hnotmem : (x, f x) ∉ epi := by simp [epi]
  obtain ⟨Λ, hΛ⟩ := geometric_hahn_banach_point_open hconv_epi hopen_epi hnotmem
  let α : ℝ := Λ (0, 1)
  have hα_pos : 0 < α := by
    have h := hΛ (x, f x + 1) (by simp [epi])
    have heq : Λ (x, f x + 1) - Λ (x, f x) = α := by
      rw [← map_sub, show (x, f x + 1) - (x, f x) = (0, 1) by ext <;> simp]
    linarith
  let ℓ : StrongDual ℝ E := Λ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let u : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  let p : E := -(α⁻¹ • u)
  refine ⟨p, fun y => ?_⟩
  have hle : Λ (x, f x) ≤ Λ (y, f y) := by
    have ht : Tendsto (fun n : ℕ => (y, f y + (1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (y, f y)) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hΛt : Tendsto (fun n : ℕ => Λ (y, f y + (1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (Λ (y, f y))) :=
      Λ.continuous.continuousAt.tendsto.comp ht
    exact ge_of_tendsto hΛt (Eventually.of_forall fun n =>
      (hΛ (y, f y + (1 : ℝ) / ((n : ℝ) + 1)) (by simp [epi]; positivity)).le)
  have hdiff : Λ (y, f y) - Λ (x, f x) = ⟪u, y - x⟫ + α * (f y - f x) := by
    have hsp : (y, f y) - (x, f x) = (y - x, 0) + (f y - f x) • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [← map_sub, hsp, map_add, map_smul, smul_eq_mul]
    have h1 : Λ (y - x, 0) = ⟪u, y - x⟫ := by
      change ℓ (y - x) = ⟪u, y - x⟫
      simp [u, InnerProductSpace.toDual_symm_apply]
    rw [h1]; dsimp only [α]; ring
  have h0 : 0 ≤ ⟪u, y - x⟫ + α * (f y - f x) := by linarith
  have hinner : ⟪p, y - x⟫ = -(α⁻¹ * ⟪u, y - x⟫) := by
    simp [p, inner_neg_left, inner_smul_left]
  rw [hinner]
  have hdiv : -(α⁻¹ * ⟪u, y - x⟫) ≤ f y - f x := by
    have h := mul_le_mul_of_nonneg_left (show -⟪u, y - x⟫ ≤ α * (f y - f x) by linarith)
      (inv_pos.mpr hα_pos).le
    rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at h
    exact h
  linarith

lemma second_diff_char (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] (f : E → ℝ) (L : ℝ) (hL : 0 < L)
    (hconv : ConvexOn ℝ Set.univ f) :
    (∀ x h : E, f (x + h) + f (x - h) - 2 * f x ≤ L * ‖h‖ ^ 2) ↔
      (ContDiff ℝ 1 f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) := by
  constructor
  · intro hsd
    have hsub : ∀ x : E, ∃ p : E, ∀ h : E,
        0 ≤ f (x + h) - f x - ⟪p, h⟫ ∧ f (x + h) - f x - ⟪p, h⟫ ≤ L * ‖h‖ ^ 2 := by
      intro x
      obtain ⟨p, hp⟩ := exists_subgradient_of_convexOn hconv x
      refine ⟨p, fun h => ?_⟩
      have h1 : ⟪p, h⟫ ≤ f (x + h) - f x := by
        have := hp (x + h); rw [add_sub_cancel_left] at this; linarith
      have h2 : -⟪p, h⟫ ≤ f (x - h) - f x := by
        have := hp (x - h)
        rw [show x - h - x = -h by abel, inner_neg_right] at this
        linarith
      exact ⟨by linarith, by linarith [hsd x h]⟩
    choose p hp using hsub
    have hgrad : ∀ x : E, HasGradientAt f (p x) x := by
      intro x
      rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < c / L)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have ⟨h0, h1⟩ := hp x h
      simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_of_nonneg h0]
      calc f (x + h) - f x - ⟪p x, h⟫
          ≤ L * ‖h‖ ^ 2 := h1
        _ = (L * ‖h‖) * ‖h‖ := by ring
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right
              (by calc L * ‖h‖ ≤ L * (c / L) := mul_le_mul_of_nonneg_left hh.le hL.le
                _ = c := mul_div_cancel₀ c hL.ne') (norm_nonneg h)
    have hf_diff : Differentiable ℝ f := fun x => (hgrad x).hasFDerivAt.differentiableAt
    have hp_eq : ∀ x : E, gradient f x = p x := fun x => (hgrad x).gradient
    have hquad_step : ∀ x h : E,
        f (x + h) - f x - ⟪p x, h⟫ ≤
          2 * (f (x + (1 / 2 : ℝ) • h) - f x - ⟪p x, (1 / 2 : ℝ) • h⟫) + L / 4 * ‖h‖ ^ 2 := by
      intro x h
      have hsd1 := hsd (x + (1 / 2 : ℝ) • h) ((1 / 2 : ℝ) • h)
      have ha : x + (1 / 2 : ℝ) • h + (1 / 2 : ℝ) • h = x + h := by
        rw [add_assoc, ← add_smul]; norm_num
      have hb : x + (1 / 2 : ℝ) • h - (1 / 2 : ℝ) • h = x := by abel
      rw [ha, hb, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        mul_pow] at hsd1
      rw [inner_smul_right]
      linarith
    have hquad_iter : ∀ (k : ℕ) (x h : E),
        f (x + h) - f x - ⟪p x, h⟫ ≤
          2 ^ k * (f (x + ((2 : ℝ)⁻¹ ^ k) • h) - f x - ⟪p x, ((2 : ℝ)⁻¹ ^ k) • h⟫) +
            L / 2 * (1 - (2 : ℝ)⁻¹ ^ k) * ‖h‖ ^ 2 := by
      intro k
      induction k with
      | zero => intro x h; simp
      | succ k ih =>
        intro x h
        have hstep := hquad_step x (((2 : ℝ)⁻¹ ^ k) • h)
        have hhalf : (1 / 2 : ℝ) • ((2 : ℝ)⁻¹ ^ k) • h = ((2 : ℝ)⁻¹ ^ (k + 1)) • h := by
          rw [smul_smul, pow_succ']; simp [one_div]
        rw [hhalf, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < (2 : ℝ)⁻¹ ^ k), mul_pow] at hstep
        have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 ^ k)
        have halg1 : (2 : ℝ) ^ k * 2 = 2 ^ (k + 1) := by rw [pow_succ]
        have halg2 : (2 : ℝ) ^ k * (L / 4 * (((2 : ℝ)⁻¹ ^ k) ^ 2 * ‖h‖ ^ 2)) +
            L / 2 * (1 - (2 : ℝ)⁻¹ ^ k) * ‖h‖ ^ 2 =
            L / 2 * (1 - (2 : ℝ)⁻¹ ^ (k + 1)) * ‖h‖ ^ 2 := by
          have hpow : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ 2 = (2 : ℝ)⁻¹ ^ k := by
            rw [sq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
              one_pow, one_mul]
          calc (2 : ℝ) ^ k * (L / 4 * (((2 : ℝ)⁻¹ ^ k) ^ 2 * ‖h‖ ^ 2)) +
                L / 2 * (1 - (2 : ℝ)⁻¹ ^ k) * ‖h‖ ^ 2
              = L / 4 * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ 2) * ‖h‖ ^ 2 +
                L / 2 * (1 - (2 : ℝ)⁻¹ ^ k) * ‖h‖ ^ 2 := by ring
            _ = L / 4 * (2 : ℝ)⁻¹ ^ k * ‖h‖ ^ 2 +
                L / 2 * (1 - (2 : ℝ)⁻¹ ^ k) * ‖h‖ ^ 2 := by rw [hpow]
            _ = L / 2 * (1 - (2 : ℝ)⁻¹ ^ (k + 1)) * ‖h‖ ^ 2 := by rw [pow_succ]; ring
        rw [mul_add, ← mul_assoc, halg1] at hmul
        linarith [ih x h, hmul, halg2]
    have hc3 : ∀ x y : E, f y ≤ f x + ⟪gradient f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
      intro x y
      rw [hp_eq x]
      have hle_k : ∀ k : ℕ,
          f (x + (y - x)) - f x - ⟪p x, y - x⟫ ≤
            L * (2 : ℝ)⁻¹ ^ k * ‖y - x‖ ^ 2 + L / 2 * (1 - (2 : ℝ)⁻¹ ^ k) * ‖y - x‖ ^ 2 := by
        intro k
        have h1 := hquad_iter k x (y - x)
        have h2 := (hp x (((2 : ℝ)⁻¹ ^ k) • (y - x))).2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 : ℝ)⁻¹ ^ k),
          mul_pow] at h2
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ k)
        have hpow : (2 : ℝ) ^ k * (L * (((2 : ℝ)⁻¹ ^ k) ^ 2 * ‖y - x‖ ^ 2)) =
            L * (2 : ℝ)⁻¹ ^ k * ‖y - x‖ ^ 2 := by
          have hp0 : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ 2 = (2 : ℝ)⁻¹ ^ k := by
            rw [sq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
              one_pow, one_mul]
          calc (2 : ℝ) ^ k * (L * (((2 : ℝ)⁻¹ ^ k) ^ 2 * ‖y - x‖ ^ 2))
              = L * ((2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ 2) * ‖y - x‖ ^ 2 := by ring
            _ = L * (2 : ℝ)⁻¹ ^ k * ‖y - x‖ ^ 2 := by rw [hp0]
        have hmul' : (2 : ℝ) ^ k * (f (x + ((2 : ℝ)⁻¹ ^ k) • (y - x)) - f x -
              ⟪p x, ((2 : ℝ)⁻¹ ^ k) • (y - x)⟫) ≤ L * (2 : ℝ)⁻¹ ^ k * ‖y - x‖ ^ 2 := by
          rw [← hpow]; exact hmul
        linarith
      have ht0 : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have htend : Tendsto (fun k : ℕ =>
          L * (2 : ℝ)⁻¹ ^ k * ‖y - x‖ ^ 2 + L / 2 * (1 - (2 : ℝ)⁻¹ ^ k) * ‖y - x‖ ^ 2)
          atTop (𝓝 (L / 2 * ‖y - x‖ ^ 2)) := by
        have := ((ht0.const_mul L).mul_const (‖y - x‖ ^ 2)).add
          ((((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).const_mul (L / 2)).mul_const (‖y - x‖ ^ 2))
        simpa using this
      have hres := ge_of_tendsto htend (Eventually.of_forall hle_k)
      rw [add_sub_cancel] at hres
      linarith
    have hc5 : ∀ x y : E,
        f x + ⟪gradient f x, y - x⟫ + 1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y := by
      intro x y
      let φ : E → ℝ := fun z => f z - f x - ⟪gradient f x, z - x⟫
      have hφ_nonneg : ∀ z : E, 0 ≤ φ z := fun z => by
        dsimp only [φ]; linarith [first_order_of_convexOn hconv hf_diff x z]
      let v : E := gradient f y - gradient f x
      let z : E := y - (1 / L) • v
      have hstep : φ z ≤ φ y + ⟪v, z - y⟫ + L / 2 * ‖z - y‖ ^ 2 := by
        dsimp only [φ, v]
        rw [inner_sub_left, show z - x = (z - y) + (y - x) by abel, inner_add_right]
        linarith [hc3 y z]
      have hzy : z - y = -(1 / L) • v := by simp [z]
      rw [hzy, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_neg (by linarith [show 0 < 1 / L by positivity] : -(1 / L) < 0),
        show ⟪v, v⟫ = ‖v‖ ^ 2 by exact real_inner_self_eq_norm_sq v, mul_pow] at hstep
      have halg : -(1 / L) * ‖v‖ ^ 2 + L / 2 * ((-( -(1 / L))) ^ 2 * ‖v‖ ^ 2) =
          -(1 / (2 * L)) * ‖v‖ ^ 2 := by field_simp [hL.ne']; ring
      have hns : ‖v‖ ^ 2 = ‖gradient f x - gradient f y‖ ^ 2 := by
        dsimp only [v]; rw [norm_sub_rev]
      have hstep' : f z - f x - ⟪gradient f x, z - x⟫ ≤
          f y - f x - ⟪gradient f x, y - x⟫ - 1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 := by
        rw [← hns]; linarith [hstep, halg]
      have h0' : 0 ≤ f z - f x - ⟪gradient f x, z - x⟫ := hφ_nonneg z
      linarith
    have hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
      intro x y
      have h6 : 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫ := by
        have ha := hc5 x y
        have hb := hc5 y x
        rw [norm_sub_rev (gradient f y) (gradient f x)] at hb
        have hsum : ⟪gradient f x, y - x⟫ + ⟪gradient f y, x - y⟫ =
            -⟪gradient f x - gradient f y, x - y⟫ := by
          rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
        have hhalf : 1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 +
            1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 =
            1 / L * ‖gradient f x - gradient f y‖ ^ 2 := by ring
        linarith [ha, hb, hsum, hhalf]
      by_cases h0 : ‖gradient f x - gradient f y‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖gradient f x - gradient f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have h1 : 1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤
            ‖gradient f x - gradient f y‖ * ‖x - y‖ := h6.trans (real_inner_le_norm _ _)
        have h2 : 1 / L * ‖gradient f x - gradient f y‖ ≤ ‖x - y‖ := by nlinarith
        calc ‖gradient f x - gradient f y‖
            = L * (1 / L * ‖gradient f x - gradient f y‖) := by field_simp [hL.ne']
          _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left h2 hL.le
    have hcont_grad : Continuous (gradient f) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y => by
        simpa [dist_eq_norm, Real.coe_toNNReal L hL.le] using hlip x y).continuous
    have hcont_fderiv : Continuous (fderiv ℝ f) := by
      have heq : fderiv ℝ f = fun x => InnerProductSpace.toDual ℝ E (gradient f x) := by
        ext x v; simp [gradient]
      rw [heq]
      exact (InnerProductSpace.toDual ℝ E).continuous.comp hcont_grad
    exact ⟨contDiff_one_iff_fderiv.mpr ⟨hf_diff, hcont_fderiv⟩, hlip⟩
  · rintro ⟨hf1, hlip⟩ x h
    have heq := six_way_equiv E f L hL hf1 hconv
    have h3 := heq.2.1.mp (heq.1.mp hlip)
    have ha := h3 x (x + h)
    have hb := h3 x (x - h)
    rw [add_sub_cancel_left] at ha
    rw [show x - h - x = -h by abel, inner_neg_right, norm_neg] at hb
    linarith

/-! ### 4. `C²` Hessian characterizations -/

lemma hasDerivAt_line_second {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf2 : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪gradient f (x + s • v), v⟫)
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v v) t := by
  have hfd_diff : Differentiable ℝ (fderiv ℝ f) :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v)) (fderiv ℝ (fderiv ℝ f) (x + t • v) v) t :=
    (hfd_diff (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := h2.clm_apply (hasDerivAt_const t v)
  have heq : (fun s : ℝ => ⟪gradient f (x + s • v), v⟫) = (fun s : ℝ => fderiv ℝ f (x + s • v) v) :=
    funext fun s => inner_gradient_eq_fderiv f (x + s • v) v
  rw [heq]
  simpa only [ContinuousLinearMap.map_zero, add_zero] using h3

lemma c2_convex_iff (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hf2 : ContDiff ℝ 2 f) :
    ConvexOn ℝ Set.univ f ↔ ∀ x v : E, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  have hf1 : ContDiff ℝ 1 f := hf2.of_le (by norm_num)
  have hf : Differentiable ℝ f := hf1.differentiable (by norm_num)
  constructor
  · intro hconv x v
    let φ : ℝ → ℝ := fun t => f (x + t • v)
    have hφ_conv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
      have hpt : x + (a • s + b • t) • v = a • (x + s • v) + b • (x + t • v) := by
        calc x + (a • s + b • t) • v
            = (a + b) • x + (a * s + b * t) • v := by rw [hab, one_smul, smul_eq_mul, smul_eq_mul]
          _ = a • (x + s • v) + b • (x + t • v) := by
                rw [add_smul, add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
      dsimp only [φ]; rw [hpt]
      exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab
    have hφd : ∀ t : ℝ, HasDerivAt φ ⟪gradient f (x + t • v), v⟫ t :=
      fun t => hasDerivAt_line hf x v t
    have hφd2 : HasDerivAt (deriv φ) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
      have heq : deriv φ = fun t => ⟪gradient f (x + t • v), v⟫ := funext fun t => (hφd t).deriv
      rw [heq]
      simpa only [zero_smul, add_zero] using hasDerivAt_line_second hf2 x v 0
    have hmono : ∀ t : ℝ, 0 < t → 0 ≤ (deriv φ t - deriv φ 0) / t := by
      intro t ht
      have h1 := first_order_of_convexOn hconv hf x (x + t • v)
      have h2 := first_order_of_convexOn hconv hf (x + t • v) x
      rw [add_sub_cancel_left, inner_smul_right] at h1
      rw [show x - (x + t • v) = (-t) • v by rw [neg_smul]; abel, inner_smul_right] at h2
      rw [(hφd t).deriv, (hφd 0).deriv, zero_smul, add_zero]
      exact div_nonneg (by nlinarith) ht.le
    have htend : Tendsto (fun t : ℝ => (deriv φ t - deriv φ 0) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (fderiv ℝ f) x v v)) := by
      simpa only [smul_eq_mul, inv_mul_eq_div, zero_add] using hφd2.tendsto_slope_zero_right
    exact ge_of_tendsto htend (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hmono t ht)
  · intro hpsd
    refine convexOn_of_monotone_gradient hf fun x y => ?_
    let ψ : ℝ → ℝ := fun t => ⟪gradient f (x + t • (y - x)), y - x⟫
    have hψd : ∀ t : ℝ, HasDerivAt ψ (fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) (y - x)) t :=
      fun t => hasDerivAt_line_second hf2 x (y - x) t
    have hmono : Monotone ψ := monotone_of_deriv_nonneg (fun t => (hψd t).differentiableAt)
      fun t => by rw [(hψd t).deriv]; exact hpsd _ _
    have h := hmono (by norm_num : (0 : ℝ) ≤ 1)
    dsimp only [ψ] at h
    rw [zero_smul, add_zero, one_smul, add_sub_cancel] at h
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_neg_right] at h
    rw [inner_sub_left]
    linarith

lemma c2_smooth_convex_iff (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (L : ℝ) (hL : 0 < L) (hf2 : ContDiff ℝ 2 f) :
    (ConvexOn ℝ Set.univ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ↔
      (∀ x v : E,
        0 ≤ fderiv ℝ (fderiv ℝ f) x v v ∧ fderiv ℝ (fderiv ℝ f) x v v ≤ L * ‖v‖ ^ 2) := by
  have hf1 : ContDiff ℝ 1 f := hf2.of_le (by norm_num)
  have hf : Differentiable ℝ f := hf1.differentiable (by norm_num)
  have hg2 : ContDiff ℝ 2 (fun x : E => L / 2 * ‖x‖ ^ 2 - f x) :=
    (contDiff_const.mul (by
      have heq : (fun x : E => ‖x‖ ^ 2) = fun x : E => ⟪x, x⟫ := funext fun x => (real_inner_self_eq_norm_sq x).symm
      rw [heq]; exact contDiff_id.inner ℝ contDiff_id)).sub hf2
  have hg_fderiv2 : ∀ x v : E,
      fderiv ℝ (fderiv ℝ (fun y : E => L / 2 * ‖y‖ ^ 2 - f y)) x v v =
        L * ‖v‖ ^ 2 - fderiv ℝ (fderiv ℝ f) x v v := by
    intro x v
    have hd_q : ∀ y : E, fderiv ℝ (fun z : E => L / 2 * ‖z‖ ^ 2 - f z) y =
        (InnerProductSpace.toDual ℝ E (L • y)) - fderiv ℝ f y := by
      intro y
      have h := (fderiv_quad_sub hf L y).hasFDerivAt.fderiv
      rw [h]; ext w; simp [InnerProductSpace.toDual_apply_apply]
    have hq_lin : HasFDerivAt (fun y : E => InnerProductSpace.toDual ℝ E (L • y))
        ((innerSL ℝ).comp (L • ContinuousLinearMap.id ℝ E)) x := by
      have h1 : HasFDerivAt (fun y : E => L • y) (L • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul L
      exact (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).hasFDerivAt.comp x h1
    have hf_fd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
      ((hf2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
    have hsub := (hq_lin.sub hf_fd).fderiv
    rw [show fderiv ℝ (fun z : E => L / 2 * ‖z‖ ^ 2 - f z) =
        (fun y => InnerProductSpace.toDual ℝ E (L • y)) - fderiv ℝ f from funext hd_q, hsub]
    change (innerSL ℝ (L • v)) v - fderiv ℝ (fderiv ℝ f) x v v =
      L * ‖v‖ ^ 2 - fderiv ℝ (fderiv ℝ f) x v v
    simp only [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  constructor
  · rintro ⟨hconv, hlip⟩ x v
    have hconv_g : ConvexOn ℝ Set.univ (fun y : E => L / 2 * ‖y‖ ^ 2 - f y) :=
      (six_way_equiv E f L hL hf1 hconv).1.mp hlip
    have h1 := (c2_convex_iff E f hf2).mp hconv x v
    have h2 := (c2_convex_iff E _ hg2).mp hconv_g x v
    rw [hg_fderiv2 x v] at h2
    exact ⟨h1, by linarith⟩
  · intro h
    have hconv : ConvexOn ℝ Set.univ f := (c2_convex_iff E f hf2).mpr fun x v => (h x v).1
    have hconv_g : ConvexOn ℝ Set.univ (fun y : E => L / 2 * ‖y‖ ^ 2 - f y) :=
      (c2_convex_iff E _ hg2).mpr fun x v => by rw [hg_fderiv2 x v]; linarith [(h x v).2]
    exact ⟨hconv, (six_way_equiv E f L hL hf1 hconv).1.mpr hconv_g⟩

end OMA.P_mo_434486_c2

theorem OMA.solution : type_of% @OMA.S_mo_434486_c2.main :=
  ⟨fun _ hf hf' h2 => convexOn_univ_of_deriv2_nonneg hf hf' h2,
   OMA.P_mo_434486_c2.six_way_equiv,
   OMA.P_mo_434486_c2.second_diff_char,
   OMA.P_mo_434486_c2.c2_convex_iff,
   OMA.P_mo_434486_c2.c2_smooth_convex_iff⟩
