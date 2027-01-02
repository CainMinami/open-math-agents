import OMAStatements.S_mo_338238_c2

open MeasureTheory Set
namespace OMA.S_mo_338238_c2

variable {r : ℝ} {v : ℝ × ℝ}

lemma balance (h : v ∈ disk r) : scale r v ^ 2 * q v + q v = r ^ 2 := by
  unfold scale
  rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr h.2.le), Real.sq_sqrt h.1.le,
    div_mul_cancel₀ _ h.1.ne', sub_add_cancel]

lemma radius (h : v ∈ disk r) : q (f r v) = r ^ 2 - q v := by
  rw [← balance h]
  simp [q, f]
  ring

lemma maps (r : ℝ) : MapsTo (f r) (disk r) (disk r) := by
  intro v hv
  change 0 < q (f r v) ∧ q (f r v) < r ^ 2
  rw [radius hv]
  exact ⟨sub_pos.mpr hv.2, sub_lt_self _ hv.1⟩

lemma twice (h : v ∈ disk r) : f r (f r v) = -v := by
  have hp := Real.sqrt_pos.2 h.1
  have ht := Real.sqrt_pos.2 (sub_pos.mpr h.2)
  have e : scale r (f r v) * scale r v = 1 := by
    unfold scale
    rw [radius h, sub_sub_cancel]
    field_simp
  simp [f] at e
  ext <;> simp [f, ← mul_assoc, e]

lemma jac (h : v ∈ disk r) :
    DifferentiableAt ℝ (f r) v ∧ (fderiv ℝ (f r) v).det = -1 := by
  have dx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) v := hasFDerivAt_fst
  have dy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) v := hasFDerivAt_snd
  have dq := (dx.pow 2).add (dy.pow 2)
  have d : DifferentiableAt ℝ q v := dq.differentiableAt
  have da : DifferentiableAt ℝ (scale r) v := by
    unfold scale
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.fun_mul
    · exact (d.const_sub (r ^ 2)).sqrt (sub_pos.mpr h.2).ne'
    · exact (d.sqrt h.1.ne').inv (Real.sqrt_pos.mpr h.1).ne'
  have df := da.hasFDerivAt.smul (dy.neg.prodMk dx)
  refine ⟨df.differentiableAt, ?_⟩
  have near : ∀ᶠ w in nhds v, w ∈ disk r :=
    (d.continuousAt.eventually (lt_mem_nhds h.1)).and
      (d.continuousAt.eventually (gt_mem_nhds h.2))
  have db := ((da.hasFDerivAt.pow 2).mul dq).add dq
  have zero := db.unique ((hasFDerivAt_const (𝕜 := ℝ) (r ^ 2) v).congr_of_eventuallyEq
    (near.mono fun _ hw => balance hw))
  have radial := DFunLike.congr_fun zero v
  simp [smul_eq_mul] at radial
  have decomp : fderiv ℝ (scale r) v v =
      v.1 * fderiv ℝ (scale r) v (1,0) + v.2 * fderiv ℝ (scale r) v (0,1) := by
    have he := (map_add (fderiv ℝ (scale r) v) (v.1 • ((1,0) : ℝ × ℝ)) (v.2 • ((0,1) : ℝ × ℝ)))
    rw [map_smul, map_smul] at he
    simpa using he
  rw [decomp] at radial
  refine (congrArg ContinuousLinearMap.det df.fderiv).trans ?_
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  apply mul_left_cancel₀ h.1.ne'
  unfold q
  linear_combination radial / 2

end OMA.S_mo_338238_c2

open OMA.S_mo_338238_c2

theorem OMA.solution : type_of% @OMA.S_mo_338238_c2.main := by
  intro r _
  have inj : InjOn (f r) (disk r) := by
    intro x hx y hy e
    exact neg_injective ((twice hx).symm.trans ((congrArg (f r) e).trans (twice hy)))
  refine ⟨⟨maps r, inj, ?_⟩, fun _ h => (jac h).2, ?_⟩
  · intro y hy
    have hn : -y ∈ disk r := by simpa [disk, q] using hy
    exact ⟨f r (-y), maps r hn, (twice hn).trans (neg_neg y)⟩
  · intro s hs sub
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image (f' := fderiv ℝ (f r)) volume hs
      (fun x hx => (jac (sub hx)).1.hasFDerivAt.hasFDerivWithinAt) (inj.mono sub)]
    calc
      _ = ∫⁻ _ in s, (1 : ENNReal) ∂volume := by
        apply setLIntegral_congr_fun hs
        intro x hx
        simp [(jac (sub hx)).2]
      _ = _ := by simp
