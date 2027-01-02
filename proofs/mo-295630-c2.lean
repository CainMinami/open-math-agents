import OMAStatements.S_mo_295630_c2

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

/-- 将待证命题用于 G 的恒等映射和到平凡群的结构映射。单位截面使后者在层上分裂满射。 -/
private lemma consequence (h : type_of% @OMA.S_mo_295630_c2.main)
    (S : Scheme.{0}) (G : Over S) [GrpObj G] : LocallyOfFiniteType G.hom := by
  let Y := (Scheme.fppfTopology.over S).yoneda
  have he : Epi (Y.map (toUnit G)) := by
    have hs : Y.map (1 : 𝟙_ (Over S) ⟶ G) ≫ Y.map (toUnit G) = 𝟙 _ := by
      rw [← Y.map_comp, Subsingleton.elim ((1 : 𝟙_ (Over S) ⟶ G) ≫ toUnit G) (𝟙 _), Y.map_id]
    exact ⟨fun {Z} f g e => by
      simpa only [← Category.assoc, hs, Category.id_comp] using
        congrArg (fun k => Y.map (1 : 𝟙_ (Over S) ⟶ G) ≫ k) e⟩
  have hf := (h S G G (𝟙_ (Over S)) (𝟙 G) (toUnit G) (by
    intro T
    exact ⟨by simp [Function.Injective], fun y =>
      ⟨fun _ => ⟨y, Category.comp_id _⟩, fun _ => Subsingleton.elim _ _⟩⟩) he).2.2
  change LocallyOfFinitePresentation G.hom at hf
  infer_instance

private abbrev M := ℕ → ZMod 2

private lemma notFG : ¬ AddGroup.FG M := by
  intro h
  have ht := IsAddTorsion.module_of_finite (ZMod 2) M
  have := AddCommGroup.finite_of_fg_isAddTorsion M ht
  exact not_finite M

/-- 对角化群 Spec ℤ[M] 若局部有限型，则其特征群 M 有限生成，与 M 为无限挠群矛盾。 -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295630_c2.main) := by
  intro h
  let R := CommRingCat.of ℤ
  let A := CommRingCat.of (AddMonoidAlgebra ℤ M)
  have hf := consequence h (Spec R) ((Spec A).asOver (Spec R))
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ M)))) at hf
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hf
  apply notFG
  apply (AddMonoidAlgebra.finiteType_iff_group_fg (R := ℤ)).mp
  simpa [RingHom.finiteType_algebraMap] using hf
