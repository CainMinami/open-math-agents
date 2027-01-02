import OMAStatements.S_mo_359321_c2

open Manifold OMA.S_mo_359321_c2
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_359321_c2.main := by
  intro E _ _ _ M _ _ _ _ _ _ d b k e B he hB orth t a ha vel G geo hG x
  dsimp only
  have da := (ha.mdifferentiable (by simp)) x
  have dg := mdifferentiableAt_id.prodMk da
  refine ⟨?_, (hG x).comp x dg, ?_⟩
  · rw [← vel x]
    exact (geo x).self_of_nhds
  have h : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun p => G (p, a p)) x =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun p => G (p, a x)) x +
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun u => G (x, u)) (a x)).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x) := by
    have chain := mfderiv_comp x (g := G) (f := fun p => (id p, a p)) (hG x) dg
    rw [mfderiv_prodMk mdifferentiableAt_id da, mfderiv_id] at chain
    refine chain.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    let w : TangentSpace ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) (x, a x) :=
      ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)).prod
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x)) v
    exact mfderiv_prod_eq_add_apply (v := w) (hG x)
  refine ⟨h, ?_⟩
  rw [h, ← LinearMap.det_toMatrix b.toBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
      b.coe_toBasis, ← orth (G (x, a x))]
  simp only [inFrame, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  <;> rfl
