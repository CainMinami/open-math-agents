import OMAStatements.S_mo_477616_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open OMA.S_mo_477616_c2

noncomputable section

namespace OMA.S_mo_477616_c2

variable {X Y : Scheme.{0}}

section FibreSum

variable (ℓ : ℕ) [Fact ℓ.Prime] [IsIntegral X] (f : X ⟶ Y) (w : FibreWeights f)

/-- ℚₗ 的开球是开闭集。对有限和使用乘积拓扑，只需在邻域内找到
把各项重新配对的排列，不需要给纤维中的点连续编号。 -/
private lemma continuous_fibre_sum (U : Y.ProEt) (s : C(↥(pullback U.hom f), Coeff ℓ)) :
    Continuous (fun y : U.left ↦ ∑ i, s (w.point U y i)) := by
  let value := fun z ↦ (s z).down
  let total := fun v : Fin (degree f) → ℚ_[ℓ] ↦ ∑ i, (ULift.up (v i) : Coeff ℓ)
  have htotal : Continuous total :=
    continuous_finsetSum _ (fun i _ ↦ continuous_uliftUp.comp (continuous_apply i))
  rw [continuous_def]
  intro O hO
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let v := fun i ↦ value (w.point U y i)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (htotal.isOpen_preimage O hO) v (show total v ∈ O from hy)
  let B := fun i ↦ value ⁻¹' Metric.ball (v i) ε
  have hopen := w.clopens U B (fun i ↦
    (IsUltrametricDist.isClopen_ball (v i) ε).preimage
      (continuous_uliftDown.comp s.continuous))
  refine Filter.mem_of_superset (hopen.mem_nhds (x := y)
    ⟨Equiv.refl _, fun i ↦ Metric.mem_ball_self hε⟩) ?_
  rintro z ⟨σ, hσ⟩
  have hz : (fun i ↦ value (w.point U z (σ i))) ∈ Metric.ball v ε :=
    (dist_pi_lt_iff hε).mpr hσ
  change (∑ i, s (w.point U z i)) ∈ O
  rw [← Equiv.sum_comp σ (fun i ↦ s (w.point U z i))]
  exact hball hz

private def traceApp (U : Y.ProEt) :
    (directImage ℓ f).val.obj (op U) ⟶ (constantQ ℓ Y).val.obj (op U) :=
  ModuleCat.ofHom (X := (directImage ℓ f).val.obj (op U))
    (Y := (constantQ ℓ Y).val.obj (op U))
    { toFun := fun s ↦ (⟨_, continuous_fibre_sum ℓ f w U s⟩ : C(U.left, Coeff ℓ))
      map_add' := by
        intro a b
        change C(↥(pullback U.hom f), Coeff ℓ) at a b
        apply ContinuousMap.ext
        intro y
        change (∑ i, (a (w.point U y i) + b (w.point U y i))) =
          (∑ i, a (w.point U y i)) + ∑ i, b (w.point U y i)
        exact Finset.sum_add_distrib
      map_smul' := by
        intro r a
        change C(U.left, Coeff ℓ) at r
        change C(↥(pullback U.hom f), Coeff ℓ) at a
        apply ContinuousMap.ext
        intro y
        change (∑ i, r (pullback.fst U.hom f (w.point U y i)) * a (w.point U y i)) =
          r y * ∑ i, a (w.point U y i)
        simp only [w.liesOver, Finset.mul_sum] }

private def fibreTrace : directImage ℓ f ⟶ constantQ ℓ Y where
  val.app U := traceApp ℓ f w U.unop
  val.naturality {V U} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change C(↥(pullback V.unop.hom f), Coeff ℓ) at a
    apply ContinuousMap.ext
    intro y
    let z := ((ProEt.forget Y).map g.unop).left y
    change (∑ i, a (onPullback f g.unop (w.point U.unop y i))) =
      ∑ i, a (w.point V.unop z i)
    obtain ⟨σ, hσ⟩ := w.baseChange g.unop y
    simp_rw [hσ]
    exact Equiv.sum_comp σ (fun i ↦ a (w.point V.unop z i))

private lemma trace_of_weights [IsIntegral Y] :
    ∃ tr : directImage ℓ f ⟶ constantQ ℓ Y,
      IsFibreTrace ℓ f w tr ∧ traceAtGeneric ℓ f tr = (degree f : ℚ_[ℓ]) := by
  refine ⟨fibreTrace ℓ f w, fun _ _ _ ↦ rfl, ?_⟩
  change (∑ _ : Fin (degree f), (1 : Coeff ℓ)).down = (degree f : ℚ_[ℓ])
  change ULift.ringEquiv (∑ _ : Fin (degree f), (1 : Coeff ℓ)) = _
  simp

end FibreSum

private lemma degree_pos [IsIntegral X] (f : X ⟶ Y) [IsFinite f] : 0 < degree f := by
  let x := genericPoint X
  have : IsClosedImmersion (f.asFiberHom x) :=
    .of_isPreimmersion _ (isClosed_discrete _)
  have hf : IsFinite (Spec.map (f.residueFieldMap x)) := by
    rw [← f.asFiberHom_fiberToSpecResidueField x]
    infer_instance
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) :=
    (IsFinite.SpecMap_iff _).mp hf
  exact Module.finrank_pos

variable (ℓ : ℕ) [Fact ℓ.Prime] [IsIntegral Y]

private def ev (g : constantQ ℓ Y ⟶ constantQ ℓ Y) : ℚ_[ℓ] :=
  let U := op (ProEt.mk (𝟙 Y))
  let s : C(Y, Coeff ℓ) := g.val.app U (1 : C(Y, Coeff ℓ))
  (s (genericPoint Y)).down

private lemma ev_injective : Function.Injective (ev (Y := Y) ℓ) := by
  intro g h e
  let T := op (ProEt.mk (𝟙 Y))
  let E := SheafOfModules.unitHomEquiv (SheafOfModules.unit (rings ℓ Y))
  have hT : (E g).val T = (E h).val T := by
    let s : C(Y, Coeff ℓ) := (E g).val T
    let t : C(Y, Coeff ℓ) := (E h).val T
    change s = t
    apply ContinuousMap.ext
    intro y
    rw [← ((genericPoint_specializes y).map s.continuous).eq,
        ← ((genericPoint_specializes y).map t.continuous).eq]
    exact ULift.ext _ _ e
  apply E.injective
  apply PresheafOfModules.sections_ext
  intro U
  let π : U.unop ⟶ T.unop :=
    MorphismProperty.Over.homMk U.unop.hom (Category.comp_id _) trivial
  exact ((E g).property π.op).symm.trans
    ((congrArg _ hT).trans ((E h).property π.op))

private lemma ev_nsmul (d : ℕ) (g : constantQ ℓ Y ⟶ constantQ ℓ Y) :
    ev ℓ (d • g) = d • ev ℓ g := by
  induction d with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, ← ih]
    rfl

private lemma ev_surjective : Function.Surjective (ev (Y := Y) ℓ) := by
  intro c
  let E := SheafOfModules.unitHomEquiv (SheafOfModules.unit (rings ℓ Y))
  let s : (SheafOfModules.unit (rings ℓ Y)).sections :=
    PresheafOfModules.sectionsMk
      (fun U ↦ ContinuousMap.const U.unop.left (ULift.up c : Coeff ℓ))
      (by intros; rfl)
  refine ⟨E.symm s, ?_⟩
  let T := op (ProEt.mk (𝟙 Y))
  let eval : C(Y, Coeff ℓ) → ℚ_[ℓ] := fun a ↦ (a (genericPoint Y)).down
  change eval ((E (E.symm s)).val T) = c
  rw [Equiv.apply_symm_apply]
  rfl

private lemma sheaf_formula [IsIntegral X] (f : X ⟶ Y)
    (tr : directImage ℓ f ⟶ constantQ ℓ Y)
    (htr : traceAtGeneric ℓ f tr = (degree f : ℚ_[ℓ])) :
    adjUnit ℓ f ≫ tr = degree f • 𝟙 (constantQ ℓ Y) := by
  apply ev_injective
  rw [ev_nsmul, nsmul_eq_mul]
  change traceAtGeneric ℓ f tr = (degree f : ℚ_[ℓ]) * 1
  exact htr.trans (mul_one _).symm

private lemma inverse_degree (d : ℕ) (hd : 0 < d) :
    ∃ s : constantQ ℓ Y ⟶ constantQ ℓ Y, d • s = 𝟙 _ := by
  obtain ⟨s, hs⟩ := ev_surjective (Y := Y) ℓ (d : ℚ_[ℓ])⁻¹
  refine ⟨s, ev_injective ℓ ?_⟩
  rw [ev_nsmul, hs, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')]
  rfl

private lemma derived_decomposition
    {C : Type 2} [Category.{1} C] [Abelian C] [HasDerivedCategory.{2} C]
    {A B : C} (i : A ⟶ B) (t : B ⟶ A) (d : ℕ)
    (hi : i ≫ t = d • 𝟙 A) (s : A ⟶ A) (hs : d • s = 𝟙 A) :
    let D := DerivedCategory.singleFunctor C 0
    Decomposes (D.map i) (D.map t) d := by
  let D := DerivedCategory.singleFunctor C 0
  have h₁ : D.map i ≫ D.map t = d • 𝟙 (D.obj A) := by
    rw [← D.map_comp, hi, D.map_nsmul, D.map_id]
  have h₂ : d • D.map s = 𝟙 (D.obj A) := by
    rw [← D.map_nsmul, hs, D.map_id]
  let r := D.map t ≫ D.map s
  have hr : D.map i ≫ r = 𝟙 _ := by
    unfold r
    rw [← Category.assoc, h₁, Preadditive.nsmul_comp, Category.id_comp, h₂]
  refine ⟨h₁, r, hr, ?_, ?_⟩
  · unfold r
    rw [← Preadditive.comp_nsmul, h₂, Category.comp_id]
  · intro K q δ H
    have : IsSplitMono (D.map i) := .mk' ⟨r, hr⟩
    have hδ : δ = 0 := Triangle.mor₃_eq_zero_of_mono₁ _ H
      (inferInstanceAs (Mono (D.map i)))
    have hq : D.map i ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ H
    have hin : D.map i ≫ biprod.lift r q = biprod.inl := by
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, hr, biprod.inl_fst]
      · rw [Category.assoc, biprod.lift_snd, hq, biprod.inl_snd]
    let φ : Triangle.mk (D.map i) q δ ⟶ binaryBiproductTriangle (D.obj A) K :=
      { hom₁ := 𝟙 _
        hom₂ := biprod.lift r q
        hom₃ := 𝟙 _
        comm₁ := hin.trans (Category.id_comp _).symm
        comm₂ := (Category.comp_id q).trans (biprod.lift_snd _ _).symm
        comm₃ := by
          rw [Triangle.mk_mor₃, hδ]
          exact zero_comp.trans comp_zero.symm }
    have : IsIso (biprod.lift r q) :=
      isIso₂_of_isIso₁₃ φ H (binaryBiproductTriangle_distinguished _ _)
        (IsIso.id _) (IsIso.id _)
    exact ⟨hδ, asIso (biprod.lift r q), hin, biprod.lift_fst _ _, biprod.lift_snd _ _⟩

end OMA.S_mo_477616_c2

theorem OMA.solution : type_of% @OMA.S_mo_477616_c2.main := by
  intro p ℓ hp hℓ hne X Y hX hY a b ga gb sa sb la ca lb cb f hf hdom overBase
  refine ⟨fun w ↦ trace_of_weights ℓ f w, ?_⟩
  intro tr htr
  obtain ⟨s, hs⟩ := inverse_degree (Y := Y) ℓ (degree f) (degree_pos f)
  let := HasDerivedCategory.standard (Modules ℓ Y)
  exact derived_decomposition _ _ _ (sheaf_formula ℓ f tr htr) s hs

end
