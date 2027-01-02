import OMAStatements.S_mo_131169_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_131169_c2

noncomputable section
namespace FiniteSumConstruction

variable {C : Type 1} [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
  {K : Type} [Field K] {X : C} (e : K ≃+* End X)

abbrev copies (X : C) (m : ℕ) := fun _ : Fin m => X

def realize {m n : ℕ} (A : Matrix (Fin n) (Fin m) K) :
    (⨁ copies X m) ⟶ ⨁ copies X n :=
  biproduct.matrix (f := copies X m) (g := copies X n) fun i j => e (A j i)

lemma realize_one (m : ℕ) :
    realize e (1 : Matrix (Fin m) (Fin m) K) = 𝟙 _ := by
  apply biproduct.matrixEquiv.injective
  funext i j
  change biproduct.components (biproduct.matrix _) i j = biproduct.components (𝟙 _) i j
  rw [biproduct.matrix_components, biproduct.components, Category.id_comp, Matrix.one_apply]
  by_cases h : j = i
  · subst j
    rw [if_pos rfl, map_one, biproduct.ι_π_self]
    rfl
  · rw [if_neg h, map_zero, biproduct.ι_π_ne _ (Ne.symm h)]

lemma realize_mul {m n p : ℕ} (B : Matrix (Fin p) (Fin n) K)
    (A : Matrix (Fin n) (Fin m) K) :
    realize e (B * A) = realize e A ≫ realize e B := by
  apply biproduct.matrixEquiv.injective
  funext i j
  simp only [realize, biproduct.matrixEquiv_apply, biproduct.components, Category.assoc,
    biproduct.matrix_π, biproduct.ι_matrix_assoc, biproduct.ι_desc, biproduct.lift_desc,
    Matrix.mul_apply, map_sum, map_mul]
  rfl

lemma realize_bijective (m n : ℕ) :
    Function.Bijective (realize e (m := m) (n := n)) := by
  constructor
  · intro A B h
    ext j i
    apply e.injective
    simpa only [realize, biproduct.matrix_components] using
      congrArg (fun f => biproduct.components f i j) h
  · intro f
    refine ⟨Matrix.of fun j i => e.symm (biproduct.components f i j), ?_⟩
    simp only [realize, Matrix.of_apply, RingEquiv.apply_symm_apply, biproduct.components_matrix]

/- 为每个有限维向量空间选基。矩阵的列对应源直和项，行对应目标直和项。 -/
def embed : FGModuleCat.{0} K ⥤ C where
  obj V := ⨁ copies X (Module.finrank K V)
  map {V W} f := realize e (LinearMap.toMatrix (Module.finBasis K V)
    (Module.finBasis K W) f.hom.hom)
  map_id V := by
    rw [FGModuleCat.hom_hom_id, LinearMap.toMatrix_id, realize_one]
  map_comp {V W U} f g := by
    rw [FGModuleCat.hom_hom_comp, LinearMap.toMatrix_comp _ (Module.finBasis K W) _,
      realize_mul]

instance : (embed e).Faithful where
  map_injective {V W} f g h := by
    apply FGModuleCat.hom_ext
    apply (LinearMap.toMatrix (Module.finBasis K V) (Module.finBasis K W)).injective
    exact (realize_bijective e _ _).1 h

instance : (embed e).Full where
  map_surjective {V W} f := by
    obtain ⟨A, hA⟩ := (realize_bijective e (Module.finrank K V) (Module.finrank K W)).2 f
    let t := LinearMap.toMatrix (Module.finBasis K V) (Module.finBasis K W)
    refine ⟨FGModuleCat.ofHom (t.symm A), ?_⟩
    change realize e (t (t.symm A)) = f
    rw [LinearEquiv.apply_symm_apply, hA]

lemma image_eq : (embed e).essImage = finiteSums X := by
  funext Y
  apply propext
  constructor
  · rintro ⟨V, h⟩
    exact ⟨Module.finrank K V, h⟩
  · rintro ⟨m, h⟩
    refine ⟨FGModuleCat.of K (Fin m → K), ?_⟩
    change Nonempty ((⨁ copies X (Module.finrank K (Fin m → K))) ≅ Y)
    rw [Module.finrank_pi, Fintype.card_fin]
    exact h

end FiniteSumConstruction
open FiniteSumConstruction

theorem OMA.solution : type_of% @OMA.S_mo_131169_c2.main := by
  intro C _ _ _ _ _ _ _ n _hn _period K _ X e
  refine ⟨⟨1, ⟨biproductUniqueIso (fun _ : Fin 1 => X)⟩⟩, ?_, ?_⟩
  · intro h
    exact zero_ne_one (e.injective (h.eq_of_src (e 0) (e 1)))
  rw [← image_eq e]
  let E := (embed e).toEssImage.asEquivalence
  let : HasFiniteProducts (embed e).EssImageSubcategory :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence E.inverse⟩
  exact ⟨⟨E⟩, ⟨abelianOfEquivalence E.inverse⟩⟩

end
