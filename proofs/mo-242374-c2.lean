import OMAStatements.S_mo_242374_c2

open scoped ENat ContDiff Manifold Topology

theorem OMA.solution : type_of% @OMA.S_mo_242374_c2.main := by
  intro E F _ _ _ _ _ _ H K _ _ I J G M _ _ _ _ _ _ _ _ _ _ _ p s π
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have smooth (w : GroupLieAlgebra I G) (g : G) :
      ContMDiffAt I I.tangent 1
        (fun x => (⟨x, mulInvariantVectorField w x⟩ : TangentBundle I G)) g :=
    (contMDiffAt_mulInvariantVectorField w).of_le (by simp)
  have orbit : ContMDiff I J ∞ π :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := J) (G := G) (M := M) (n := ∞)).comp
      (contMDiff_id.prodMk (contMDiff_const (c := p)))
  have velocity (w : GroupLieAlgebra I G) (γ : ℝ → G) (h₀ : γ 0 = 1)
      (hγ : IsMIntegralCurveAt γ (mulInvariantVectorField w) 0) :
      mfderiv 𝓘(ℝ, ℝ) J (π ∘ γ) 0 1 = mfderiv I J π 1 w := by
    rw [mfderiv_comp 0 (orbit.mdifferentiableAt (by simp))
      hγ.hasMFDerivAt.mdifferentiableAt, hγ.hasMFDerivAt.mfderiv]
    change mfderiv I J π (γ 0) ((1 : ℝ) • mulInvariantVectorField w (γ 0)) = _
    rw [one_smul]
    have he : (fun x : G => (1 : G) * x) = id := funext one_mul
    have hw : mulInvariantVectorField w 1 = w := by
      unfold mulInvariantVectorField
      rw [he, mfderiv_id]
      rfl
    rw [h₀, hw]
  constructor
  · intro hs v
    obtain ⟨γ, h₀, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
      0 (smooth (s v) 1)
    refine ⟨γ, h₀, hγ, ?_, (velocity _ γ h₀ hγ).trans (hs v), ?_⟩
    · simp [π, h₀]
    · intro δ hd hδ
      exact (isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
        (smooth (s v) (δ 0)) hδ hγ (hd.trans h₀.symm)).fun_comp π
  · intro hc v
    obtain ⟨γ, h₀, hγ, _, hv, _⟩ := hc v
    exact (velocity _ γ h₀ hγ).symm.trans hv
