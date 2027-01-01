import OMAStatements.S_mo_382082_c2

/-!
取 A 为有限维 𝔽₂ 向量空间范畴，Y 为每个次数都放一份单位、微分全为零的复形在
D(A) 中的像。Y 与自身的每个移位同构。若有题设的张量，函子 X ↦ H⁰(Q(X) ⊗ Y)
便将单位的每个单项复形都送到与 𝔽₂ 同构的对象。这些单项复形在原复形中是
两两正交的直和项，所以 H⁰(Y ⊗ Y) 有无穷多个不同的自同态，与其为有限集矛盾。
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HomologicalComplex

namespace OMA.Counterexample382082

noncomputable section

abbrev A := FGModuleCat.{0} (ZMod 2)

lemma finiteEnd (V : A) : Finite (V ⟶ V) := by
  let : Finite V := Module.finite_of_finite (ZMod 2)
  exact Finite.of_injective (fun f : V ⟶ V => (f.hom.hom : V → V))
    (fun _ _ h => FGModuleCat.hom_ext (LinearMap.ext (congrFun h)))

lemma unit_ne_zero : ¬ IsZero (𝟙_ A) := by
  intro h
  have he := (IsZero.iff_id_eq_zero _).mp h
  have he' := congrArg (fun f : 𝟙_ A ⟶ 𝟙_ A => f.hom.hom (1 : ZMod 2)) he
  exact one_ne_zero (show (1 : ZMod 2) = 0 from he')

section
variable {C : Type 1} [Category.{0} C] [Abelian C] (U : C)

/-- 在每个次数都放置 U，所有微分为零。 -/
def spread : CochainComplex C ℤ where
  X _ := U
  d _ _ := 0

abbrev point (n : ℤ) := (single C (ComplexShape.up ℤ) n).obj U

def incl (n : ℤ) : point U n ⟶ spread U :=
  mkHomFromSingle (𝟙 U : U ⟶ (spread U).X n) (by intros; exact comp_zero)

def proj (n : ℤ) : spread U ⟶ point U n :=
  mkHomToSingle (𝟙 U : (spread U).X n ⟶ U) (by intros; exact zero_comp)

lemma splitAt (n : ℤ) : incl U n ≫ proj U n = 𝟙 _ := by
  apply from_single_hom_ext
  simp only [incl, proj, comp_f, id_f]
  erw [mkHomFromSingle_f, mkHomToSingle_f, Category.comp_id, Category.id_comp,
    Iso.hom_inv_id]

lemma orthogonal {i j : ℤ} (h : i ≠ j) : incl U i ≫ proj U j = 0 := by
  apply from_single_hom_ext
  exact (isZero_single_obj_X _ j U i h).eq_of_tgt _ _

/-- 将所有单项复形送到非零对象会产生无穷多个不同的自同态。 -/
lemma obstruction (F : CochainComplex C ℤ ⥤ A) [F.PreservesZeroMorphisms]
    (hF : ∀ n, ¬ IsZero (F.obj (point U n))) : False := by
  let := finiteEnd (F.obj (spread U))
  let p := fun n : ℤ => F.map (proj U n ≫ incl U n)
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra h
    apply hF i
    apply (IsZero.iff_id_eq_zero _).mpr
    have e := congrArg (fun f => F.map (incl U i) ≫ f ≫ F.map (proj U i)) hij
    dsimp only [p] at e
    rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← F.map_comp,
      Category.assoc (proj U i), splitAt, Category.comp_id, splitAt,
      ← Category.assoc (incl U i), ← Category.assoc (incl U i),
      orthogonal U h, zero_comp, zero_comp, F.map_zero, F.map_id] at e
    exact e
  have := Finite.of_injective p hinj
  exact not_finite ℤ

def periodic (n : ℤ) : (spread U)⟦n⟧ ≅ spread U :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl U)
    (by intros; simp [spread])

variable [HasDerivedCategory.{1} C]

def periodicQ (n : ℤ) :
    (DerivedCategory.Q.obj (spread U))⟦n⟧ ≅ DerivedCategory.Q.obj (spread U) :=
  ((DerivedCategory.Q.commShiftIso n).app (spread U)).symm ≪≫
    DerivedCategory.Q.mapIso (periodic U n)

def homologySpread :
    (DerivedCategory.homologyFunctor C 0).obj (DerivedCategory.Q.obj (spread U)) ≅ U :=
  (DerivedCategory.homologyFunctorFactors C 0).app (spread U) ≪≫
    ((spread U).isoHomologyπ _ 0 rfl rfl).symm ≪≫
    (spread U).iCyclesIso 0 _ rfl rfl

/-- 对任意与移位相容的函子，只要它把零次单项复形送到周期对象，
就能确定所有其他次数单项复形的像。 -/
def pointImage (F : DerivedCategory C ⥤ DerivedCategory C) [F.CommShift ℤ]
    (e : F.obj ((DerivedCategory.singleFunctor C 0).obj U) ≅
      DerivedCategory.Q.obj (spread U)) (n : ℤ) :
    F.obj (DerivedCategory.Q.obj (point U n)) ≅ DerivedCategory.Q.obj (spread U) :=
  F.mapIso (((DerivedCategory.singleFunctors C).shiftIso (-n) n 0
    (neg_add_cancel n)).app U).symm ≪≫
  (F.commShiftIso (-n)).app ((DerivedCategory.singleFunctor C 0).obj U) ≪≫
  (shiftFunctor (DerivedCategory C) (-n)).mapIso e ≪≫ periodicQ U (-n)

end

lemma impossible [HasDerivedCategory.{1} A] [MonoidalCategory (DerivedCategory A)]
    [MonoidalPreadditive (DerivedCategory A)]
    (e : (DerivedCategory.singleFunctor A 0).obj (𝟙_ A) ≅ 𝟙_ (DerivedCategory A))
    (h : ∀ Y : DerivedCategory A, S_mo_382082_c2.ExactInOneVariable A (tensorRight Y)) :
    False := by
  let U := 𝟙_ A
  let Y := DerivedCategory.Q.obj (spread U)
  let H := DerivedCategory.homologyFunctor A 0
  obtain ⟨s, _⟩ := h Y
  have e₀ : (tensorRight Y).obj ((DerivedCategory.singleFunctor A 0).obj U) ≅ Y :=
    (tensorRight Y).mapIso e ≪≫ λ_ Y
  apply obstruction U (DerivedCategory.Q ⋙ tensorRight Y ⋙ H)
  intro n hz
  have en := pointImage U (tensorRight Y) e₀ n
  exact unit_ne_zero (hz.of_iso (H.mapIso en ≪≫ homologySpread U).symm)

end

end OMA.Counterexample382082

open OMA.Counterexample382082

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382082_c2.main) := by
  intro h
  let := HasDerivedCategory.standard A
  obtain ⟨m, a, ⟨e⟩, t⟩ := h A
  exact impossible e (fun Y => (t Y).1)
