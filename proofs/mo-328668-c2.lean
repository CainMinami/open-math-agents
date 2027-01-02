import OMAStatements.S_mo_328668_c2

open OMA.S_mo_328668_c2 CategoryTheory
noncomputable section

private lemma twiceF (a : F) : a + a = 0 := by revert a; decide
private lemma squareF (a : F) : a * a = a := by revert a; decide

private def contract (S : SSet.{0}) (n : ℕ) : symmT S n →ₗ[F] Homol S n where
  toFun t :=
    { toFun := fun x => t.val x x
      map_add' := by
        intro x y
        simp only [map_add, LinearMap.add_apply]
        rw [t.property y x, add_assoc, ← add_assoc (t.val x y), twiceF, zero_add]
      map_smul' := by
        intro c x
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← mul_assoc, squareF] }
  map_add' := by intro a b; apply LinearMap.ext; intro x; rfl
  map_smul' := by intro c a; apply LinearMap.ext; intro x; rfl

private abbrev P : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (Bool : Type)

private def coords : H P 0 ≃ₗ[F] (Bool → F) :=
  ((B P 0).quotEquivOfEqBot rfl).trans
    { toFun := fun x => x.val
      invFun := fun f => ⟨f, by
        apply LinearMap.mem_ker.mpr
        funext s
        change (∑ _ : Fin 2, f s) = 0
        rw [Fin.sum_univ_two, twiceF]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def prod0 : Cup P 0 where
  toFun x :=
    { toFun := fun y => coords.symm (coords x * coords y)
      map_add' := by intro y z; rw [map_add, mul_add, map_add]
      map_smul' := by intro c y; simp }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change coords.symm (coords (x+y) * coords z) = _ + _
    rw [map_add, add_mul, map_add]
    rfl
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    change coords.symm (coords (c • x) * coords y) = c • coords.symm (coords x * coords y)
    rw [map_smul, smul_mul_assoc, map_smul]

private lemma prod0_apply (x y : H P 0) :
    coords (prod0 x y) = coords x * coords y :=
  coords.apply_symm_apply _

private lemma aw0 : IsCup prod0 := by
  constructor
  · intro x y
    apply coords.injective
    rw [prod0_apply, prod0_apply, mul_comm]
  · intro x y
    let z := prod0 ((B P 0).mkQ x) ((B P 0).mkQ y)
    refine ⟨(B P 0).quotEquivOfEqBot rfl z, ?_, ?_⟩
    · intro s
      exact congrFun (prod0_apply ((B P 0).mkQ x) ((B P 0).mkQ y)) s
    · exact ((B P 0).quotEquivOfEqBot rfl).symm_apply_apply z

private def ev0 (i : Bool) : Homol P 0 :=
  (LinearMap.proj i).comp coords.toLinearMap

private lemma obstruction : ¬ Full prod0 LinearMap.id := by
  rintro ⟨D, h, _⟩
  let x := coords.symm (fun i => if i then 1 else 0)
  let y := coords.symm (fun i => if i then 0 else 1)
  have e := map_add (D (cross (ev0 true) (ev0 false))) x y
  rw [h, h, h, map_add, map_add] at e
  simp [x, y, ev0] at e

theorem OMA.solution : type_of% @OMA.S_mo_328668_c2.main := by
  constructor
  · intro X S _ _ n
    refine ⟨contract S n, fun _ _ => rfl, ?_⟩
    intro m hm Sq hs a
    have h : delta m a ∈ symmT S n := by
      intro x y
      exact congrArg a (hm.1 x y)
    refine ⟨⟨delta m a, h⟩, rfl, ?_⟩
    apply LinearMap.ext
    intro x
    exact congrArg a (hs x).symm
  · refine ⟨TopCat.of Bool, P, ⟨TopCat.toSSetIsoConst (TopCat.of Bool)⟩,
      ?_, 0, prod0, LinearMap.id, aw0, ?_, obstruction⟩
    · intro k
      let : FiniteDimensional F (Co P k) :=
        inferInstanceAs (FiniteDimensional F (Bool → F))
      unfold H
      infer_instance
    · intro x
      apply coords.injective
      rw [prod0_apply]
      funext i
      exact (squareF (coords x i)).symm

end
