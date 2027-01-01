import OMAStatements.S_mo_403602_c2

open CategoryTheory Opposite MeasureTheory Set OMA.S_mo_403602_c2

private def transposeAdj : dual.rightOp ⊣ dual :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y => {
      toFun := fun p => ModuleCat.ofHom
        (LinearMap.flip (show Y.unop →ₗ[ℝ] Module.Dual ℝ X from p.unop.hom))
      invFun := fun p => (ModuleCat.ofHom
        (LinearMap.flip (show X →ₗ[ℝ] Module.Dual ℝ Y.unop from p.hom))).op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    homEquiv_naturality_left_symm := by intros; rfl
    homEquiv_naturality_right := by intros; rfl }

private theorem stokes (n : ℕ) :
    (exterior n).dualMap.comp (cellPair n) = (facePair n).comp (boundary n) := by
  apply Finsupp.lhom_ext
  intro b r
  apply LinearMap.ext
  intro f
  have hf : ContDiff ℝ 1 f.val := f.property
  have h := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable
    b.lo b.hi b.le f.val (fderiv ℝ f.val) ∅ countable_empty hf.continuous.continuousOn
    (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt)
    ((exterior n f).continuous.integrableOn_Icc)
  simp only [LinearMap.comp_apply, cellPair, boundary, Finsupp.linearCombination_single,
    LinearMap.dualMap_apply, map_smul, LinearMap.smul_apply, map_sum, map_sub,
    LinearMap.sum_apply, LinearMap.sub_apply]
  congr 1
  simpa [facePair, Finsupp.linearCombination_single, integrate, traceForm, side, exterior] using h

private theorem transfer (A : dual.rightOp ⊣ dual) {X Y U W : V}
    (b : X ⟶ Y) (d : U ⟶ W) (p : X ⟶ dual.obj (op W)) (q : Y ⟶ dual.obj (op U))
    (h : p ≫ dual.map d.op = b ≫ q) :
    d ≫ adjunct A (Y := W) p = adjunct A (Y := U) q ≫ dual.map b.op := by
  have e := congrArg (A.homEquiv X (op U)).symm h
  rw [A.homEquiv_naturality_right_symm, A.homEquiv_naturality_left_symm] at e
  exact congrArg Quiver.Hom.unop e

theorem OMA.solution : type_of% @OMA.S_mo_403602_c2.main := by
  refine ⟨transposeAdj, ?_, ?_⟩
  · intro X Y p x y
    rfl
  · intro n
    apply transfer
    exact ModuleCat.hom_ext (stokes n)
