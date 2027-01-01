import OMAStatements.S_mo_239319_c2
open OMA.S_mo_239319_c2 Filter Topology Set
open scoped ZeroAtInfty SchwartzMap Laplacian LineDeriv RealInnerProductSpace

noncomputable section
namespace Green

private lemma second (f g : ℝ → ℝ) (a : ℝ) (h : ∀ t, HasDerivAt f (g t) t)
    (d : HasDerivAt g a 0) (m : ∀ t, f t ≤ f 0) : a ≤ 0 := by
  have hm : IsLocalMax f 0 := Filter.Eventually.of_forall m
  have hz : g 0 = 0 := (h 0).deriv.symm.trans hm.deriv_eq_zero
  by_contra! ha
  have hp := (hasDerivAt_iff_tendsto_slope_left_right.mp d).2.eventually
    (lt_mem_nhds ha)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hp
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g hr
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  have hs : 0 < slope g 0 t := hsub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
  rw [slope_def_field, hz, sub_zero, sub_zero, he, sub_zero] at hs
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (m r)) hr.le) ht.1.le)) hs

private lemma along (u : 𝓢(Space, ℝ)) (x v : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • v)) (∂_{v} u (x + t • v)) t := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact u.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd

private lemma directional (u : 𝓢(Space, ℝ)) (x v w : Space) (c : ℝ)
    (m : ∀ z, u z - c * Real.cos ⟪z,w⟫ ≤ u x - c * Real.cos ⟪x,w⟫) :
    ∂_{v} (∂_{v} u) x + c * Real.cos ⟪x,w⟫ * ⟪v,w⟫ ^ 2 ≤ 0 := by
  let p := fun t : ℝ => ⟪x,w⟫ + t * ⟪v,w⟫
  have dp (t : ℝ) : HasDerivAt p ⟪v,w⟫ t := by
    simpa [p] using ((hasDerivAt_id' t).mul_const ⟪v,w⟫).const_add ⟪x,w⟫
  apply second (fun t => u (x + t • v) - c * Real.cos (p t))
    (fun t => ∂_{v} u (x + t • v) - c * (-Real.sin (p t) * ⟪v,w⟫))
  · intro t
    exact (along u x v t).sub (((dp t).cos).const_mul c)
  · convert! (along (∂_{v} u) x v 0).sub
      (((dp 0).sin.neg.mul_const ⟪v,w⟫).const_mul c) using 1
    simp [p]
    ring
  · intro t
    simpa [p, inner_add_left, real_inner_smul_left] using m (x + t • v)

private def L : 𝓢(Space, ℝ) →ₗ[ℝ] C₀(Space, ℝ) :=
  (SchwartzMap.toZeroAtInftyCLM ℝ Space ℝ).toLinearMap.comp
    ((LineDeriv.laplacianCLM ℝ Space 𝓢(Space, ℝ) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ)) -
      SchwartzMap.smulLeftCLM ℝ (fun x : Space => ‖x‖ ^ 2)).toLinearMap

private lemma formula (u : 𝓢(Space, ℝ)) (x : Space) :
    L u x = Δ u x - ‖x‖ ^ 2 * u x := by
  simp [L, SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq Space)]

set_option maxHeartbeats 800000 in
private lemma upper (u : 𝓢(Space, ℝ)) (y : Space) : u y ≤ 4 * ‖L u‖ := by
  by_contra! h
  let c := u y / 4
  have hc : 0 < c := by unfold c; linarith [norm_nonneg (L u)]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let F := fun z : Space => u z - c * Real.cos ⟪z,b 0⟫
  have hy : 3 * c ≤ F y := by
    have e : u y = 4 * c := by unfold c; ring
    unfold F
    nlinarith [Real.cos_le_one ⟪y,b 0⟫]
  obtain ⟨K, hk, hs⟩ := mem_cocompact.mp (u.tendsto_cocompact.eventually (gt_mem_nhds hc))
  have cont : Continuous F := by
    unfold F
    exact u.continuous.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_id.inner continuous_const)))
  obtain ⟨x, _, hx⟩ := (hk.insert y).exists_isMaxOn (insert_nonempty y K) cont.continuousOn
  have hfx : 3 * c ≤ F x := hy.trans (hx (mem_insert y K))
  have m (z : Space) : F z ≤ F x := by
    by_cases hz : z ∈ K
    · exact hx (mem_insert_of_mem _ hz)
    have hu : u z < c := hs hz
    apply le_trans _ hfx
    unfold F
    nlinarith [Real.neg_one_le_cos ⟪z,b 0⟫]
  have ux : 2 * c ≤ u x := by
    unfold F at hfx
    nlinarith [Real.neg_one_le_cos ⟪x,b 0⟫]
  have lap : Δ u x + c * Real.cos ⟪x,b 0⟫ ≤ 0 := by
    rw [SchwartzMap.laplacian_eq_sum b, sum_apply]
    have s := Finset.sum_nonpos (s := Finset.univ)
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => directional u x (b i) (b 0) c m)
    simpa [Finset.sum_add_distrib, b.inner_eq_ite, ite_pow] using s
  have hi : ⟪x,b 0⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hn := norm_inner_le_norm (𝕜 := ℝ) x (b 0)
    rw [b.orthonormal.1, mul_one, Real.norm_eq_abs] at hn
    simpa using pow_le_pow_left₀ (abs_nonneg _) hn 2
  have hl : ‖L u x‖ ≤ ‖L u‖ := by
    have hn :=
      (L u).toBCF.norm_coe_le_norm x
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at hn
    exact hn
  rw [formula, Real.norm_eq_abs] at hl
  have low := (abs_le.mp hl).1
  have hc' : ‖L u‖ < c := by unfold c; linarith
  have hcos : 1 - ‖x‖ ^ 2 / 2 ≤ Real.cos ⟪x,b 0⟫ :=
    le_trans (by linarith) Real.one_sub_sq_div_two_le_cos
  linarith [mul_le_mul_of_nonneg_left hcos hc.le,
    mul_le_mul_of_nonneg_left ux (sq_nonneg ‖x‖), mul_nonneg hc.le (sq_nonneg ‖x‖)]

private lemma estimate (u : 𝓢(Space, ℝ)) (y : Space) : ‖u y‖ ≤ 4 * ‖L u‖ := by
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨neg_le.mp ?_, upper u y⟩
  simpa using upper (-u) y

private lemma inj : Function.Injective L := by
  apply (injective_iff_map_eq_zero L).2
  intro u hu
  ext y
  have h := estimate u y
  rw [hu, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h

private lemma kernel (y : Space) :
    ∃ g : C₀(Space, ℝ) →L[ℝ] ℝ, ∀ u : 𝓢(Space, ℝ), g (L u) = u y := by
  let e := LinearEquiv.ofInjective L inj
  let ev : 𝓢(Space, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => u y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let l := ev.comp e.symm.toLinearMap
  have bound : ∀ z : LinearMap.range L, ‖l z‖ ≤ 4 * ‖z‖ := by
    intro z
    obtain ⟨u, rfl⟩ := e.surjective z
    change ‖e.symm (e u) y‖ ≤ 4 * ‖L u‖
    rw [e.symm_apply_apply]
    exact estimate u y
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq (LinearMap.range L) (l.mkContinuous 4 bound)
  refine ⟨g, fun u => ?_⟩
  have he := hg (e u)
  change g (L u) = e.symm (e u) y at he
  rwa [e.symm_apply_apply] at he

end Green

theorem OMA.solution : type_of% @OMA.S_mo_239319_c2.main := by
  choose G hG using Green.kernel
  exact ⟨G, fun y φ => ⟨Green.L φ, Green.formula φ, hG y φ⟩⟩

end
