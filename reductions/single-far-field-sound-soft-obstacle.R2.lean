import OMAStatements.S_single_far_field_sound_soft_obstacle

-- Reduction single-far-field-sound-soft-obstacle.R2 of Determine a smooth sound-soft obstacle from one far-field pattern
-- Credit: @para1lel
-- Classical Schiffer / Colton-Kress reduction to Rellich + unique continuation + Dirichlet eigenfunction obstruction.

namespace OMA.R_single_far_field_sound_soft_obstacle_R2

open Filter Topology Asymptotics Laplacian
open scoped ContDiff
open OMA.S_single_far_field_sound_soft_obstacle

/-! ### Part 1: Smooth obstacles are regular open sets -/

private lemma obstacle_regular_open {D : Set E3} (hD : IsObstacle D) :
    interior (closure D) = D := by
  rcases hD with ⟨hopen, _, _, _, hsmooth⟩
  apply Set.Subset.antisymm _ (interior_maximal subset_closure hopen)
  intro x hx
  by_contra hxD
  have hxcl : x ∈ closure D := interior_subset hx
  have hxfr : x ∈ frontier D := ⟨hxcl, by rwa [hopen.interior_eq]⟩
  rcases hsmooth x hxfr with ⟨U, hU, φ, hφ, hderiv_ne, hDU⟩
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ0 : φ x = 0 := by
    rcases lt_trichotomy (φ x) 0 with hlt | heq | hgt
    · exact absurd ((hDU.symm ▸ ⟨hlt, mem_of_mem_nhds hU⟩ : x ∈ D ∩ U).1) hxD
    · exact heq
    · have hposU : {y : E3 | 0 < φ y} ∩ U ∈ 𝓝 x :=
        Filter.inter_mem ((isOpen_lt continuous_const hφ_cont).mem_nhds hgt) hU
      rcases mem_closure_iff_nhds.mp hxcl _ hposU with ⟨y, ⟨hypos, hyU⟩, hyD⟩
      change 0 < φ y at hypos
      have hylt : φ y < 0 := (hDU ▸ ⟨hyD, hyU⟩ : y ∈ {y | φ y < 0} ∩ U).1
      linarith
  have hv_ex : ∃ v : E3, 0 < fderiv ℝ φ x v := by
    by_contra hall
    push Not at hall
    apply hderiv_ne
    ext v
    have h1 : fderiv ℝ φ x v ≤ 0 := hall v
    have h2 : fderiv ℝ φ x (-v) ≤ 0 := hall (-v)
    rw [map_neg] at h2
    change (fderiv ℝ φ x) v = 0
    linarith
  rcases hv_ex with ⟨v, hv⟩
  have hgamma : HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
    have h1 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v) := by
      simpa using (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
    exact h1.comp_hasDerivAt 0 h2
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < φ (x + t • v) := by
    have hslope : Tendsto (slope (fun t : ℝ => φ (x + t • v)) 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ φ x v)) :=
      (hasDerivAt_iff_tendsto_slope.mp hgamma).mono_left
        (nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht))
    filter_upwards [hslope.eventually (Ioi_mem_nhds hv), self_mem_nhdsWithin] with t ht htpos
    rw [slope_def_field, sub_zero] at ht
    have h0 : φ (x + (0 : ℝ) • v) = 0 := by simpa using hφ0
    rw [h0, sub_zero] at ht
    have hmul : 0 < t * (φ (x + t • v) / t) := mul_pos htpos ht
    rwa [mul_div_cancel₀ _ (ne_of_gt htpos)] at hmul
  have hpath_cont : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpath_lim : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h0 : Tendsto (fun t : ℝ => x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using hpath_cont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev_int : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • v ∈ interior (closure D) :=
    hpath_lim.eventually (isOpen_interior.mem_nhds hx)
  have hev_U : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • v ∈ interior U :=
    hpath_lim.eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU))
  rcases (hev_pos.and (hev_int.and hev_U)).exists with ⟨t, htpos, htint, htU⟩
  have ht_not_cl : x + t • v ∉ closure D := by
    intro hcl
    have hnh : {y : E3 | 0 < φ y} ∩ interior U ∈ 𝓝 (x + t • v) :=
      Filter.inter_mem ((isOpen_lt continuous_const hφ_cont).mem_nhds htpos)
        (isOpen_interior.mem_nhds htU)
    rcases mem_closure_iff_nhds.mp hcl _ hnh with ⟨y, ⟨hypos, hyU⟩, hyD⟩
    change 0 < φ y at hypos
    have hylt : φ y < 0 := (hDU ▸ ⟨hyD, interior_subset hyU⟩ : y ∈ {y | φ y < 0} ∩ U).1
    linarith
  exact ht_not_cl (interior_subset htint)

/-! ### Part 2: Connectedness of the exterior of a closed ball in `E3` -/

private lemma exists_orth_norm_gt (x y : E3) (R : ℝ) (hR : 0 ≤ R) :
    ∃ z : E3, R + 1 ≤ ‖z‖ ∧ inner ℝ x z = 0 ∧ inner ℝ y z = 0 := by
  let L : E3 →ₗ[ℝ] ℝ × ℝ :=
    (innerSL ℝ x).toLinearMap.prod (innerSL ℝ y).toLinearMap
  have hlt : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ E3 := by
    simp [E3, Module.finrank_prod]
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (ℝ × ℝ) :=
      Submodule.finrank_le _
    omega
  have hnt : Nontrivial (LinearMap.ker L) := Module.nontrivial_of_finrank_pos hker_pos
  rcases exists_ne (0 : LinearMap.ker L) with ⟨⟨z0, hz0_mem⟩, hz0_ne⟩
  have hz0_nz : z0 ≠ 0 := fun h => hz0_ne (Subtype.ext h)
  have hz0_norm : 0 < ‖z0‖ := norm_pos_iff.mpr hz0_nz
  have hz0_eq : L z0 = 0 := hz0_mem
  have hx0 : inner ℝ x z0 = 0 := congrArg Prod.fst hz0_eq
  have hy0 : inner ℝ y z0 = 0 := congrArg Prod.snd hz0_eq
  refine ⟨((R + 1) / ‖z0‖) • z0, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hz0_norm.le),
      div_mul_cancel₀ _ (ne_of_gt hz0_norm)]
  · rw [inner_smul_right, hx0, mul_zero]
  · rw [inner_smul_right, hy0, mul_zero]

private lemma joinedIn_radial_double {R : ℝ} (hR : 0 ≤ R) {x : E3} (hx : R < ‖x‖) :
    JoinedIn {z : E3 | R < ‖z‖} x ((2 : ℝ) • x) := by
  refine ⟨{
    toFun := fun t => ((1 + (t : ℝ)) : ℝ) • x
    continuous_toFun := (continuous_const.add continuous_subtype_val).smul continuous_const
    source' := by simp
    target' := by norm_num
  }, ?_⟩
  intro t
  show R < ‖(1 + (t : ℝ)) • x‖
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith

private lemma joinedIn_orth_segment {R : ℝ} (hR : 0 ≤ R) {x z : E3}
    (hx : R < ‖x‖) (hz : R < ‖z‖) (horth : inner ℝ x z = 0) :
    JoinedIn {w : E3 | R < ‖w‖} ((2 : ℝ) • x) ((2 : ℝ) • z) := by
  refine ⟨{
    toFun := fun t => ((1 - (t : ℝ)) • ((2 : ℝ) • x)) + ((t : ℝ) • ((2 : ℝ) • z))
    continuous_toFun :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    source' := by simp
    target' := by simp
  }, ?_⟩
  intro t
  show R < ‖(1 - (t : ℝ)) • ((2 : ℝ) • x) + (t : ℝ) • ((2 : ℝ) • z)‖
  have hsq : ‖(1 - (t : ℝ)) • ((2 : ℝ) • x) + (t : ℝ) • ((2 : ℝ) • z)‖ ^ 2 =
      4 * (1 - (t : ℝ)) ^ 2 * ‖x‖ ^ 2 + 4 * (t : ℝ) ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_add_sq_real]
    have h1 : inner ℝ ((1 - (t : ℝ)) • ((2 : ℝ) • x)) ((t : ℝ) • ((2 : ℝ) • z)) = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, horth]
      ring
    rw [h1, norm_smul, norm_smul, norm_smul, norm_smul]
    simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq1 : |1 - (t : ℝ)| ^ 2 = (1 - (t : ℝ)) ^ 2 := sq_abs _
    have hsq2 : |(t : ℝ)| ^ 2 = (t : ℝ) ^ 2 := sq_abs _
    nlinarith
  have hlt_sq : R ^ 2 < ‖(1 - (t : ℝ)) • ((2 : ℝ) • x) + (t : ℝ) • ((2 : ℝ) • z)‖ ^ 2 := by
    rw [hsq]
    have h1 : (1 / 2 : ℝ) ≤ (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]
    have h2 : R ^ 2 < ‖x‖ ^ 2 := by nlinarith
    have h3 : R ^ 2 < ‖z‖ ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < (1 - (t : ℝ)) ^ 2 ∨ (0 : ℝ) < (t : ℝ) ^ 2 := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg (1 - (t : ℝ)), sq_nonneg (t : ℝ)]
    have hstrict : 4 * ((1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2) * R ^ 2 <
        4 * (1 - (t : ℝ)) ^ 2 * ‖x‖ ^ 2 + 4 * (t : ℝ) ^ 2 * ‖z‖ ^ 2 := by
      rcases hpos with hp | hp
      · nlinarith [mul_lt_mul_of_pos_left h2 hp, mul_le_mul_of_nonneg_left h3.le (sq_nonneg (t : ℝ))]
      · nlinarith [mul_le_mul_of_nonneg_left h2.le (sq_nonneg (1 - (t : ℝ))), mul_lt_mul_of_pos_left h3 hp]
    nlinarith [sq_nonneg R]
  nlinarith [norm_nonneg ((1 - (t : ℝ)) • ((2 : ℝ) • x) + (t : ℝ) • ((2 : ℝ) • z))]

private lemma isConnected_outer_E3 (R : ℝ) (hR : 0 ≤ R) :
    IsConnected {x : E3 | R < ‖x‖} := by
  have hne : ({x : E3 | R < ‖x‖}).Nonempty := by
    let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (R + 1)
    refine ⟨e0, ?_⟩
    show R < ‖e0‖
    have he0 : ‖e0‖ = |R + 1| := by simp [e0]
    rw [he0, abs_of_pos (by linarith)]
    linarith
  have hpc : IsPathConnected {x : E3 | R < ‖x‖} := by
    rcases hne with ⟨x0, hx0⟩
    refine ⟨x0, hx0, fun y hy => ?_⟩
    rcases exists_orth_norm_gt x0 y R hR with ⟨z, hzR, hxz, hyz⟩
    have hz : R < ‖z‖ := by linarith
    have h1 := joinedIn_radial_double hR hx0
    have h2 := joinedIn_orth_segment hR hx0 hz hxz
    have h3 := (joinedIn_orth_segment hR hy hz hyz).symm
    have h4 := (joinedIn_radial_double hR hy).symm
    exact ((h1.trans h2).trans h3).trans h4
  exact hpc.isConnected

/-! ### Part 3: Unbounded exterior component and trapped eigen-domain -/

private lemma exists_unbounded_component {D₁ D₂ : Set E3}
    (hD₁ : IsObstacle D₁) (hD₂ : IsObstacle D₂) :
    ∃ G : Set E3,
      IsOpen G ∧ IsConnected G ∧ G ⊆ (closure D₁ ∪ closure D₂)ᶜ ∧
      (∃ R : ℝ, ∀ x : E3, R < ‖x‖ → x ∈ G) ∧
      frontier G ⊆ frontier D₁ ∪ frontier D₂ := by
  have hbd : Bornology.IsBounded (closure D₁ ∪ closure D₂) :=
    hD₁.2.2.1.closure.union hD₂.2.2.1.closure
  rcases hbd.subset_closedBall (0 : E3) with ⟨R0, hR0⟩
  let R : ℝ := max R0 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have houter_sub : {x : E3 | R < ‖x‖} ⊆ (closure D₁ ∪ closure D₂)ᶜ := by
    intro x hx hmem
    have hle : ‖x‖ ≤ R0 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hmem
    have : R0 ≤ R := le_max_left _ _
    linarith [show R < ‖x‖ from hx]
  have hconn_outer := isConnected_outer_E3 R hR_nonneg
  rcases hconn_outer.nonempty with ⟨x0, hx0⟩
  let U : Set E3 := (closure D₁ ∪ closure D₂)ᶜ
  have hU_open : IsOpen U := (isClosed_closure.union isClosed_closure).isOpen_compl
  let G : Set E3 := connectedComponentIn U x0
  have hx0U : x0 ∈ U := houter_sub hx0
  have hG_open : IsOpen G := hU_open.connectedComponentIn
  have hG_conn : IsConnected G := isConnected_connectedComponentIn_iff.mpr hx0U
  have hG_sub : G ⊆ U := connectedComponentIn_subset U x0
  have houter_sub_G : {x : E3 | R < ‖x‖} ⊆ G :=
    hconn_outer.isPreconnected.subset_connectedComponentIn hx0 houter_sub
  have hG_closed_in_U : closure G ∩ U ⊆ G := by
    intro x ⟨hxcl, hxU⟩
    have hpre : IsPreconnected (G ∪ {x}) := by
      have hsub1 : G ⊆ G ∪ {x} := Set.subset_union_left
      have hsub2 : G ∪ {x} ⊆ closure G := Set.union_subset subset_closure (Set.singleton_subset_iff.mpr hxcl)
      exact hG_conn.isPreconnected.subset_closure hsub1 hsub2
    have hsubU : G ∪ {x} ⊆ U := Set.union_subset hG_sub (Set.singleton_subset_iff.mpr hxU)
    exact hpre.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hx0U)) hsubU (Or.inr rfl)
  have hfr : frontier G ⊆ frontier D₁ ∪ frontier D₂ := by
    intro x ⟨hxcl, hxnotint⟩
    rw [hG_open.interior_eq] at hxnotint
    have hx_not_U : x ∉ U := fun hxU => hxnotint (hG_closed_in_U ⟨hxcl, hxU⟩)
    have hx_in_cl : x ∈ closure D₁ ∪ closure D₂ := not_not.mp hx_not_U
    have hx_not_D1 : x ∉ D₁ := by
      intro hxD1
      rcases mem_closure_iff_nhds.mp hxcl D₁ (hD₁.1.mem_nhds hxD1) with ⟨y, hyD1, hyG⟩
      exact (hG_sub hyG) (Or.inl (subset_closure hyD1))
    have hx_not_D2 : x ∉ D₂ := by
      intro hxD2
      rcases mem_closure_iff_nhds.mp hxcl D₂ (hD₂.1.mem_nhds hxD2) with ⟨y, hyD2, hyG⟩
      exact (hG_sub hyG) (Or.inr (subset_closure hyD2))
    rcases hx_in_cl with h1 | h2
    · exact Or.inl ⟨h1, by rwa [hD₁.1.interior_eq]⟩
    · exact Or.inr ⟨h2, by rwa [hD₂.1.interior_eq]⟩
  exact ⟨G, hG_open, hG_conn, hG_sub, ⟨R, fun x hx => houter_sub_G hx⟩, hfr⟩

private lemma trapped_domain_props {D₁ D₂ G : Set E3}
    (_hD₁ : IsObstacle D₁) (hD₂ : IsObstacle D₂)
    (hG_open : IsOpen G) (_hG_sub : G ⊆ (closure D₁ ∪ closure D₂)ᶜ)
    (hG_outer : ∃ R : ℝ, ∀ x : E3, R < ‖x‖ → x ∈ G)
    (hG_fr : frontier G ⊆ frontier D₁ ∪ frontier D₂) :
    let Ω := (closure G ∪ closure D₂)ᶜ
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω ⊆ (closure D₂)ᶜ ∧
      frontier Ω ⊆ (frontier G ∩ frontier D₁) ∪ frontier D₂ := by
  intro Ω
  have hΩ_open : IsOpen Ω := (isClosed_closure.union isClosed_closure).isOpen_compl
  have hΩ_bd : Bornology.IsBounded Ω := by
    rcases hG_outer with ⟨R, hR⟩
    refine Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : E3)) (r := max R 0)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hxG : x ∈ G := hR x (lt_of_le_of_lt (le_max_left R 0) hgt)
    exact hx (Or.inl (subset_closure hxG))
  have hΩ_sub : Ω ⊆ (closure D₂)ᶜ := fun x hx h2 => hx (Or.inr h2)
  have hΩ_fr : frontier Ω ⊆ (frontier G ∩ frontier D₁) ∪ frontier D₂ := by
    intro x ⟨hxcl, hxnotint⟩
    rw [hΩ_open.interior_eq] at hxnotint
    have hx_in : x ∈ closure G ∪ closure D₂ := not_not.mp hxnotint
    have hx_not_G : x ∉ G := by
      intro hxG
      rcases mem_closure_iff_nhds.mp hxcl G (hG_open.mem_nhds hxG) with ⟨y, hyG, hyΩ⟩
      exact hyΩ (Or.inl (subset_closure hyG))
    have hx_not_D2 : x ∉ D₂ := by
      intro hxD2
      rcases mem_closure_iff_nhds.mp hxcl D₂ (hD₂.1.mem_nhds hxD2) with ⟨y, hyD2, hyΩ⟩
      exact hyΩ (Or.inr (subset_closure hyD2))
    rcases hx_in with hxclG | hxclD2
    · have hxfrG : x ∈ frontier G := ⟨hxclG, by rwa [hG_open.interior_eq]⟩
      rcases hG_fr hxfrG with hxfr1 | hxfr2
      · exact Or.inl ⟨hxfrG, hxfr1⟩
      · exact Or.inr hxfr2
    · exact Or.inr ⟨hxclD2, by rwa [hD₂.1.interior_eq]⟩
  exact ⟨hΩ_open, hΩ_bd, hΩ_sub, hΩ_fr⟩

private lemma exists_nonempty_trapped_of_ne {D₁ D₂ G : Set E3}
    (hD₁ : IsObstacle D₁) (hD₂ : IsObstacle D₂)
    (hG_sub : G ⊆ (closure D₁ ∪ closure D₂)ᶜ) (hne : D₁ ≠ D₂) :
    ((closure G ∪ closure D₂)ᶜ).Nonempty ∨ ((closure G ∪ closure D₁)ᶜ).Nonempty := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hemp2, hemp1⟩
  have hD1_sub_D2 : D₁ ⊆ D₂ := by
    have hD1_disj_clG : Disjoint D₁ (closure G) := by
      rw [Set.disjoint_left]
      intro x hxD1 hxclG
      rcases mem_closure_iff_nhds.mp hxclG D₁ (hD₁.1.mem_nhds hxD1) with ⟨y, hyD1, hyG⟩
      exact (hG_sub hyG) (Or.inl (subset_closure hyD1))
    have hD1_sub_clD2 : D₁ ⊆ closure D₂ := by
      intro x hxD1
      have hmem : x ∈ closure G ∪ closure D₂ := by
        by_contra hnot
        have : x ∈ (closure G ∪ closure D₂)ᶜ := hnot
        rw [hemp2] at this
        exact this
      rcases hmem with hclG | hclD2
      · exact absurd hclG (Set.disjoint_left.mp hD1_disj_clG hxD1)
      · exact hclD2
    calc D₁ ⊆ interior (closure D₂) := interior_maximal hD1_sub_clD2 hD₁.1
      _ = D₂ := obstacle_regular_open hD₂
  have hD2_sub_D1 : D₂ ⊆ D₁ := by
    have hD2_disj_clG : Disjoint D₂ (closure G) := by
      rw [Set.disjoint_left]
      intro x hxD2 hxclG
      rcases mem_closure_iff_nhds.mp hxclG D₂ (hD₂.1.mem_nhds hxD2) with ⟨y, hyD2, hyG⟩
      exact (hG_sub hyG) (Or.inr (subset_closure hyD2))
    have hD2_sub_clD1 : D₂ ⊆ closure D₁ := by
      intro x hxD2
      have hmem : x ∈ closure G ∪ closure D₁ := by
        by_contra hnot
        have : x ∈ (closure G ∪ closure D₁)ᶜ := hnot
        rw [hemp1] at this
        exact this
      rcases hmem with hclG | hclD1
      · exact absurd hclG (Set.disjoint_left.mp hD2_disj_clG hxD2)
      · exact hclD1
    calc D₂ ⊆ interior (closure D₁) := interior_maximal hD2_sub_clD1 hD₂.1
      _ = D₁ := obstacle_regular_open hD₁
  exact hne (Set.Subset.antisymm hD1_sub_D2 hD2_sub_D1)

private lemma eq_zero_on_frontier_trapped {k : ℝ} {d : E3} {D₁ D₂ G Ω : Set E3}
    {u₁ u₂ : E3 → ℂ}
    (hD₁ : IsObstacle D₁) (hD₂ : IsObstacle D₂)
    (hu₁ : IsTotalField k d D₁ u₁) (hu₂ : IsTotalField k d D₂ u₂)
    (hG_sub : G ⊆ (closure D₁ ∪ closure D₂)ᶜ)
    (heq : ∀ x ∈ G, u₁ x = u₂ x)
    (hfr : frontier Ω ⊆ (frontier G ∩ frontier D₁) ∪ frontier D₂) :
    ∀ x ∈ frontier Ω, u₂ x = 0 := by
  intro x hx
  rcases hfr hx with ⟨hxfrG, hxfr1⟩ | hxfr2
  · have hx_not_D1 : x ∉ D₁ := by
      have := hxfr1.2
      rwa [hD₁.1.interior_eq] at this
    have hx_not_D2 : x ∉ D₂ := by
      intro hxD2
      rcases mem_closure_iff_nhds.mp hxfrG.1 D₂ (hD₂.1.mem_nhds hxD2) with ⟨y, hyD2, hyG⟩
      exact (hG_sub hyG) (Or.inr (subset_closure hyD2))
    have hG_sub_D1c : G ⊆ D₁ᶜ := fun y hyG hyD1 => (hG_sub hyG) (Or.inl (subset_closure hyD1))
    have hG_sub_D2c : G ⊆ D₂ᶜ := fun y hyG hyD2 => (hG_sub hyG) (Or.inr (subset_closure hyD2))
    have : Filter.NeBot (𝓝[G] x) := mem_closure_iff_nhdsWithin_neBot.mp hxfrG.1
    have ht1 : Tendsto u₁ (𝓝[G] x) (𝓝 (u₁ x)) :=
      (hu₁.2.1 x hx_not_D1).mono_left (nhdsWithin_mono x hG_sub_D1c)
    have ht2 : Tendsto u₂ (𝓝[G] x) (𝓝 (u₂ x)) :=
      (hu₂.2.1 x hx_not_D2).mono_left (nhdsWithin_mono x hG_sub_D2c)
    have ht1' : Tendsto u₂ (𝓝[G] x) (𝓝 (u₁ x)) :=
      ht1.congr' (Filter.eventuallyEq_iff_exists_mem.mpr ⟨G, self_mem_nhdsWithin, heq⟩)
    have hux : u₂ x = u₁ x := tendsto_nhds_unique ht2 ht1'
    rw [hux, hu₁.2.2.2.1 x hxfr1]
  · exact hu₂.2.2.2.1 x hxfr2

/-! ### Part 4: Linearity of Helmholtz, Sommerfeld, and Far-Field; Nonvanishing of Total Fields -/

private lemma diff_isRadiating {k : ℝ} {d : E3} {D₁ D₂ : Set E3} {u₁ u₂ : E3 → ℂ}
    (hu₁ : IsTotalField k d D₁ u₁) (hu₂ : IsTotalField k d D₂ u₂)
    (hbd : Bornology.IsBounded (closure D₁ ∪ closure D₂)) :
    IsRadiating k (fun x => u₁ x - u₂ x) := by
  intro ε hε
  rcases hbd.subset_closedBall (0 : E3) with ⟨R0, hR0⟩
  rcases hu₁.2.2.2.2 (ε / 2) (half_pos hε) with ⟨R1, hR1⟩
  rcases hu₂.2.2.2.2 (ε / 2) (half_pos hε) with ⟨R2, hR2⟩
  refine ⟨max R0 (max R1 R2), fun x hx => ?_⟩
  have hxR0 : R0 < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
  have hxR1 : R1 < ‖x‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx
  have hxR2 : R2 < ‖x‖ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx
  have hx_not_cl : x ∉ closure D₁ ∪ closure D₂ := by
    intro hmem
    have hle : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hmem
    linarith
  have hx1 : x ∈ (closure D₁)ᶜ := fun h => hx_not_cl (Or.inl h)
  have hx2 : x ∈ (closure D₂)ᶜ := fun h => hx_not_cl (Or.inr h)
  have hpw_diff : DifferentiableAt ℝ (planeWave k d) x := by
    unfold planeWave
    refine DifferentiableAt.cexp ?_
    refine DifferentiableAt.const_mul ?_ Complex.I
    refine Complex.ofRealCLM.differentiableAt.comp x ?_
    exact ((innerSL ℝ d).differentiableAt).const_mul k
  have hd1 : DifferentiableAt ℝ (fun y => u₁ y - planeWave k d y) x :=
    ((hu₁.1.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds hx1)).differentiableAt (by norm_num)).sub hpw_diff
  have hd2 : DifferentiableAt ℝ (fun y => u₂ y - planeWave k d y) x :=
    ((hu₂.1.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds hx2)).differentiableAt (by norm_num)).sub hpw_diff
  have hfun_eq : (fun y => u₁ y - u₂ y) =
      (fun y => (u₁ y - planeWave k d y) - (u₂ y - planeWave k d y)) := by
    ext y; ring
  rw [hfun_eq]
  have hfsub : fderiv ℝ (fun y => (u₁ y - planeWave k d y) - (u₂ y - planeWave k d y)) x =
      fderiv ℝ (fun y => u₁ y - planeWave k d y) x - fderiv ℝ (fun y => u₂ y - planeWave k d y) x :=
    fderiv_sub hd1 hd2
  rw [hfsub, FunLike.coe_sub, Pi.sub_apply]
  have halg :
      (fderiv ℝ (fun y => u₁ y - planeWave k d y) x (‖x‖⁻¹ • x) -
        fderiv ℝ (fun y => u₂ y - planeWave k d y) x (‖x‖⁻¹ • x)) -
        Complex.I * (k : ℂ) * ((u₁ x - planeWave k d x) - (u₂ x - planeWave k d x)) =
      (fderiv ℝ (fun y => u₁ y - planeWave k d y) x (‖x‖⁻¹ • x) -
        Complex.I * (k : ℂ) * (u₁ x - planeWave k d x)) -
      (fderiv ℝ (fun y => u₂ y - planeWave k d y) x (‖x‖⁻¹ • x) -
        Complex.I * (k : ℂ) * (u₂ x - planeWave k d x)) := by ring
  rw [halg]
  have htri : ‖(fderiv ℝ (fun y => u₁ y - planeWave k d y) x (‖x‖⁻¹ • x) -
        Complex.I * (k : ℂ) * (u₁ x - planeWave k d x)) -
      (fderiv ℝ (fun y => u₂ y - planeWave k d y) x (‖x‖⁻¹ • x) -
        Complex.I * (k : ℂ) * (u₂ x - planeWave k d x))‖ ≤
      ‖fderiv ℝ (fun y => u₁ y - planeWave k d y) x (‖x‖⁻¹ • x) -
        Complex.I * (k : ℂ) * (u₁ x - planeWave k d x)‖ +
      ‖fderiv ℝ (fun y => u₂ y - planeWave k d y) x (‖x‖⁻¹ • x) -
        Complex.I * (k : ℂ) * (u₂ x - planeWave k d x)‖ := norm_sub_le _ _
  have h1 := hR1 x hxR1
  have h2 := hR2 x hxR2
  nlinarith [norm_nonneg x]

private lemma diff_hasFarField_zero {k : ℝ} {d w : E3} {u₁ u₂ : E3 → ℂ} {A : ℂ}
    (h1 : HasFarField k (fun x => u₁ x - planeWave k d x) w A)
    (h2 : HasFarField k (fun x => u₂ x - planeWave k d x) w A) :
    HasFarField k (fun x => u₁ x - u₂ x) w 0 := by
  unfold HasFarField at h1 h2 ⊢
  have hsub := h1.sub h2
  refine hsub.congr' (Filter.Eventually.of_forall fun r => ?_) Filter.EventuallyEq.rfl
  ring

private lemma diff_helmholtz {k : ℝ} {d : E3} {D₁ D₂ G : Set E3} {u₁ u₂ : E3 → ℂ}
    (hu₁ : IsTotalField k d D₁ u₁) (hu₂ : IsTotalField k d D₂ u₂)
    (hG_sub : G ⊆ (closure D₁ ∪ closure D₂)ᶜ) :
    ContDiffOn ℝ 2 (fun x => u₁ x - u₂ x) G ∧
      ∀ x ∈ G, Δ (fun y => u₁ y - u₂ y) x + (k : ℂ) ^ 2 * (u₁ x - u₂ x) = 0 := by
  have hG1 : G ⊆ (closure D₁)ᶜ := fun x hx h1 => (hG_sub hx) (Or.inl h1)
  have hG2 : G ⊆ (closure D₂)ᶜ := fun x hx h2 => (hG_sub hx) (Or.inr h2)
  refine ⟨(hu₁.1.mono hG1).sub (hu₂.1.mono hG2), fun x hx => ?_⟩
  have hcd1 : ContDiffAt ℝ 2 u₁ x := hu₁.1.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds (hG1 hx))
  have hcd2 : ContDiffAt ℝ 2 u₂ x := hu₂.1.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds (hG2 hx))
  change Δ (u₁ - u₂) x + (k : ℂ) ^ 2 * (u₁ x - u₂ x) = 0
  rw [hcd1.laplacian_sub hcd2]
  have h1 := hu₁.2.2.1 x (hG1 hx)
  have h2 := hu₂.2.2.1 x (hG2 hx)
  linear_combination h1 - h2

private lemma totalField_not_identically_zero {k : ℝ} {d : E3} {D : Set E3} {u : E3 → ℂ} {A : ℂ}
    (hD : IsObstacle D) (hd : ‖d‖ = 1)
    (hff : HasFarField k (fun x => u x - planeWave k d x) d A) :
    ∃ x ∈ (closure D)ᶜ, u x ≠ 0 := by
  rcases hD.2.2.1.closure.subset_closedBall (0 : E3) with ⟨R0, hR0⟩
  rcases hff.bound with ⟨C, hC⟩
  have hC' : ∀ᶠ r : ℝ in atTop,
      ‖(r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
        (u (r • d) - planeWave k d (r • d)) - A‖ ≤ C * ‖r⁻¹‖ := hC
  have hev_r : ∀ᶠ r : ℝ in atTop, max (max R0 1) (2 * (‖A‖ + |C| + 1)) < r :=
    Filter.eventually_gt_atTop _
  rcases (hC'.and hev_r).exists with ⟨r, hbr, hr_gt⟩
  have hrR0 : R0 < r := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hr_gt
  have hr1 : (1 : ℝ) < r := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hr_gt
  have hr_big : 2 * (‖A‖ + |C| + 1) < r := lt_of_le_of_lt (le_max_right _ _) hr_gt
  have hr_pos : 0 < r := by linarith
  refine ⟨r • d, ?_, ?_⟩
  · intro hmem
    have hle : ‖r • d‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hmem
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hd, mul_one] at hle
    linarith
  · intro hu0
    have hnorm_pw : ‖planeWave k d (r • d)‖ = 1 := by
      unfold planeWave
      have : Complex.I * ((k * inner ℝ d (r • d) : ℝ) : ℂ) = ((k * inner ℝ d (r • d) : ℝ) : ℂ) * Complex.I :=
        mul_comm _ _
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnorm_exp : ‖Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ)))‖ = 1 := by
      have : -(Complex.I * (k : ℂ) * (r : ℂ)) = ((-(k * r) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnorm_prod : ‖(r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
        (u (r • d) - planeWave k d (r • d))‖ = r := by
      rw [hu0, zero_sub, norm_mul, norm_mul, norm_neg, hnorm_pw, hnorm_exp, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, mul_one, mul_one]
    have hrev : r - ‖A‖ ≤ ‖(r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
        (u (r • d) - planeWave k d (r • d)) - A‖ := by
      have h := norm_sub_norm_le
        ((r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
          (u (r • d) - planeWave k d (r • d))) A
      linarith [h, hnorm_prod]
    have hinv_le : ‖r⁻¹‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_le_one_of_one_le₀ hr1.le
    have hC_le : C * ‖r⁻¹‖ ≤ |C| := by
      calc C * ‖r⁻¹‖ ≤ |C| * ‖r⁻¹‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hinv_le (abs_nonneg C)
        _ = |C| := mul_one _
    linarith [norm_nonneg A, abs_nonneg C]

/-! ### Part 5: Reduction Hypotheses (`H1`, `H2`, `H3`) and Main Theorem -/

/-- H1 (Rellich's Lemma + Exterior Unique Continuation, Colton-Kress Theorem 2.14):
any radiating `C²` Helmholtz solution on an unbounded connected open exterior domain
with vanishing far-field pattern vanishes identically on that domain. -/
def H1 : Prop :=
  ∀ (k : ℝ), 0 < k →
    ∀ (G : Set E3) (v : E3 → ℂ),
      IsOpen G → IsConnected G → (∃ R : ℝ, ∀ x : E3, R < ‖x‖ → x ∈ G) →
      ContDiffOn ℝ 2 v G →
      (∀ x ∈ G, Δ v x + (k : ℂ) ^ 2 * v x = 0) →
      IsRadiating k v →
      (∀ w : E3, ‖w‖ = 1 → HasFarField k v w 0) →
      ∀ x ∈ G, v x = 0

/-- H2 (Interior Unique Continuation for the Helmholtz equation):
any `C²` Helmholtz solution on a connected open set that vanishes on a nonempty open subset
vanishes identically on the whole connected open set. -/
def H2 : Prop :=
  ∀ (k : ℝ), 0 < k →
    ∀ (U Ω : Set E3) (u : E3 → ℂ),
      IsOpen U → IsConnected U → IsOpen Ω → Ω.Nonempty → Ω ⊆ U →
      ContDiffOn ℝ 2 u U →
      (∀ x ∈ U, Δ u x + (k : ℂ) ^ 2 * u x = 0) →
      (∀ x ∈ Ω, u x = 0) →
      ∀ x ∈ U, u x = 0

/-- H3 (Schiffer's Single-Wave Dirichlet Eigenfunction Obstruction):
two smooth sound-soft obstacles whose total fields for a single incident plane wave agree on
an unbounded exterior domain cannot trap a nonempty bounded open domain `Ω` inside one
exterior on which that total field is a nontrivial classical Dirichlet eigenfunction of `-Δ`. -/
def H3 : Prop :=
  ∀ (k : ℝ) (d : E3), 0 < k → ‖d‖ = 1 →
    ∀ (D₁ D₂ : Set E3) (u₁ u₂ : E3 → ℂ) (G Ω : Set E3),
      IsObstacle D₁ → IsObstacle D₂ →
      IsTotalField k d D₁ u₁ → IsTotalField k d D₂ u₂ →
      IsOpen G → IsConnected G → G ⊆ (closure D₁ ∪ closure D₂)ᶜ →
      (∃ R : ℝ, ∀ x : E3, R < ‖x‖ → x ∈ G) →
      (∀ x ∈ G, u₁ x = u₂ x) →
      IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → Ω ⊆ (closure D₂)ᶜ →
      frontier Ω ⊆ frontier D₁ ∪ frontier D₂ →
      (∀ x ∈ frontier Ω, u₂ x = 0) →
      (∃ x ∈ Ω, u₂ x ≠ 0) →
      False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_single_far_field_sound_soft_obstacle.main := by
  intro h1 h2 h3 k d hk hd D₁ D₂ u₁ u₂ A₁ A₂ hD₁ hD₂ hu₁ hu₂ hff₁ hff₂ hAeq
  by_contra hne
  rcases exists_unbounded_component hD₁ hD₂ with ⟨G, hG_open, hG_conn, hG_sub, hG_outer, hG_fr⟩
  have hbd : Bornology.IsBounded (closure D₁ ∪ closure D₂) :=
    hD₁.2.2.1.closure.union hD₂.2.2.1.closure
  have ⟨hv_cd, hv_helm⟩ := diff_helmholtz hu₁ hu₂ hG_sub
  have hv_rad : IsRadiating k (fun x => u₁ x - u₂ x) := diff_isRadiating hu₁ hu₂ hbd
  have hv_ff : ∀ w : E3, ‖w‖ = 1 → HasFarField k (fun x => u₁ x - u₂ x) w 0 := by
    intro w hw
    have h2' := hff₂ w hw
    rw [← hAeq w hw] at h2'
    exact diff_hasFarField_zero (hff₁ w hw) h2'
  have hv_zero : ∀ x ∈ G, u₁ x - u₂ x = 0 :=
    h1 k hk G (fun x => u₁ x - u₂ x) hG_open hG_conn hG_outer hv_cd hv_helm hv_rad hv_ff
  have hu_eq : ∀ x ∈ G, u₁ x = u₂ x := fun x hx => sub_eq_zero.mp (hv_zero x hx)
  rcases exists_nonempty_trapped_of_ne hD₁ hD₂ hG_sub hne with hΩ2_ne | hΩ1_ne
  · let Ω := (closure G ∪ closure D₂)ᶜ
    rcases trapped_domain_props hD₁ hD₂ hG_open hG_sub hG_outer hG_fr with
      ⟨hΩ_open, hΩ_bd, hΩ_sub, hΩ_fr⟩
    have hΩ_zero : ∀ x ∈ frontier Ω, u₂ x = 0 :=
      eq_zero_on_frontier_trapped hD₁ hD₂ hu₁ hu₂ hG_sub hu_eq hΩ_fr
    have hΩ_nontriv : ∃ x ∈ Ω, u₂ x ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero_ext : ∀ x ∈ (closure D₂)ᶜ, u₂ x = 0 :=
        h2 k hk (closure D₂)ᶜ Ω u₂ isClosed_closure.isOpen_compl hD₂.2.2.2.1
          hΩ_open hΩ2_ne hΩ_sub hu₂.1 hu₂.2.2.1 hall
      rcases totalField_not_identically_zero hD₂ hd (hff₂ d hd) with ⟨x, hx, hux⟩
      exact hux (hzero_ext x hx)
    have hΩ_fr' : frontier Ω ⊆ frontier D₁ ∪ frontier D₂ := fun x hx => by
      rcases hΩ_fr hx with ⟨_, h1'⟩ | h2'
      · exact Or.inl h1'
      · exact Or.inr h2'
    exact h3 k d hk hd D₁ D₂ u₁ u₂ G Ω hD₁ hD₂ hu₁ hu₂ hG_open hG_conn hG_sub hG_outer
      hu_eq hΩ_open hΩ2_ne hΩ_bd hΩ_sub hΩ_fr' hΩ_zero hΩ_nontriv
  · let Ω := (closure G ∪ closure D₁)ᶜ
    have hG_sub' : G ⊆ (closure D₂ ∪ closure D₁)ᶜ := by
      intro x hx; simpa [Set.union_comm] using hG_sub hx
    have hG_fr' : frontier G ⊆ frontier D₂ ∪ frontier D₁ := by
      intro x hx; simpa [Set.union_comm] using hG_fr hx
    have hu_eq' : ∀ x ∈ G, u₂ x = u₁ x := fun x hx => (hu_eq x hx).symm
    rcases trapped_domain_props hD₂ hD₁ hG_open hG_sub' hG_outer hG_fr' with
      ⟨hΩ_open, hΩ_bd, hΩ_sub, hΩ_fr⟩
    have hΩ_zero : ∀ x ∈ frontier Ω, u₁ x = 0 :=
      eq_zero_on_frontier_trapped hD₂ hD₁ hu₂ hu₁ hG_sub' hu_eq' hΩ_fr
    have hΩ_nontriv : ∃ x ∈ Ω, u₁ x ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero_ext : ∀ x ∈ (closure D₁)ᶜ, u₁ x = 0 :=
        h2 k hk (closure D₁)ᶜ Ω u₁ isClosed_closure.isOpen_compl hD₁.2.2.2.1
          hΩ_open hΩ1_ne hΩ_sub hu₁.1 hu₁.2.2.1 hall
      rcases totalField_not_identically_zero hD₁ hd (hff₁ d hd) with ⟨x, hx, hux⟩
      exact hux (hzero_ext x hx)
    have hΩ_fr' : frontier Ω ⊆ frontier D₂ ∪ frontier D₁ := fun x hx => by
      rcases hΩ_fr hx with ⟨_, h2'⟩ | h1'
      · exact Or.inl h2'
      · exact Or.inr h1'
    exact h3 k d hk hd D₂ D₁ u₂ u₁ G Ω hD₂ hD₁ hu₂ hu₁ hG_open hG_conn hG_sub' hG_outer
      hu_eq' hΩ_open hΩ1_ne hΩ_bd hΩ_sub hΩ_fr' hΩ_zero hΩ_nontriv

end OMA.R_single_far_field_sound_soft_obstacle_R2
