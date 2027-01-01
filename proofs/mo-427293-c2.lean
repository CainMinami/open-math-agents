import OMAStatements.S_mo_427293_c2
import Mathlib

/-!
The key identity: the name of `F f` is the image of the name of `f` under `|F|`, followed by the comparison map. Faithfulness
and conservativity both follow from it, because naming morphisms is a bijection.
-/

namespace Star427293

open CategoryTheory MonoidalCategory MonoidalClosed Functor.LaxMonoidal OMA.S_mo_427293_c2

variable {C D : Type} [Category.{0} C] [MonoidalCategory C] [MonoidalClosed C]
  [Category.{0} D] [MonoidalCategory D] [MonoidalClosed D]

lemma name_bij (x y : C) : Function.Bijective (name : (x ⟶ y) → _) := by
  constructor
  · intro f g h
    have h1 := curry_injective h
    exact (cancel_epi _).mp h1
  · intro p
    refine ⟨(ρ_ x).inv ≫ uncurry p, ?_⟩
    unfold name
    rw [Iso.hom_inv_id_assoc, curry_uncurry]

/-- The name of `F f` in terms of points and the comparison map. -/
lemma name_map (F : C ⥤ D) [F.LaxMonoidal] {x y : C} (f : x ⟶ y) :
    name (F.map f) = onPoints F _ (name f) ≫ comparison F x y := by
  unfold onPoints comparison
  rw [← curry_natural_left]
  unfold name
  congr 1
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← F.map_comp,
    whiskerLeft_curry_ihom_ev_app, F.map_comp, ← right_unitality_assoc]

lemma name_comp_right {x y z : C} (f : x ⟶ y) (g : y ⟶ z) : name f ≫ (ihom x).map g = name (f ≫ g) := by
  unfold name
  rw [← curry_natural_right, Category.assoc]

lemma name_comp_left {x y z : C} (f : x ⟶ y) (g : y ⟶ z) : name g ≫ (pre f).app z = name (f ≫ g) := by
  unfold name
  rw [curry_pre_app, rightUnitor_naturality_assoc]

lemma faithful_part (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] (α : ∀ x, F.obj x ≅ G.obj x)
    (hp : ∀ x p, onPoints F x p ≫ (α x).hom = onPoints G x p)
    (hc : ∀ x y, comparison F x y ≫ (ihom (F.obj x)).map (α y).hom =
        (α ((ihom x).obj y)).hom ≫ comparison G x y ≫ (pre (α x).hom).app (G.obj y))
    (x y : C) (f : x ⟶ y) : F.map f ≫ (α y).hom = (α x).hom ≫ G.map f := by
  apply (name_bij _ _).1
  rw [← name_comp_right, ← name_comp_left, name_map, name_map, Category.assoc, hc, Category.assoc,
    ← hp, Category.assoc]

lemma conservative_part (F : C ⥤ D) [F.LaxMonoidal] (hc : ∀ x y, IsIso (comparison F x y))
    (hp : ∀ x, Function.Bijective (onPoints F x)) : F.Full ∧ F.Faithful ∧ (F.EssSurj → F.IsEquivalence) := by
  have hfull : F.Full := by
    refine ⟨fun {x y} g => ?_⟩
    have := hc x y
    obtain ⟨p, hpp⟩ := (hp _).2 (name g ≫ inv (comparison F x y))
    obtain ⟨f, rfl⟩ := (name_bij x y).2 p
    refine ⟨f, (name_bij _ _).1 ?_⟩
    rw [name_map, hpp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hfaith : F.Faithful := by
    refine ⟨fun {x y} f g h => ?_⟩
    have := hc x y
    have h1 := congrArg name h
    rw [name_map, name_map, cancel_mono] at h1
    exact (name_bij x y).1 ((hp _).1 h1)
  exact ⟨hfull, hfaith, fun hs => { full := hfull, faithful := hfaith, essSurj := hs }⟩

end Star427293

open Star427293 CategoryTheory MonoidalCategory MonoidalClosed OMA.S_mo_427293_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_427293_c2.main := by
  intro C D _ _ _ _ _ _
  refine ⟨⟨name_bij, fun x => ?_, fun x y z f g => curry'_comp f g⟩,
    fun F G _ _ α hp hc x y f => faithful_part F G α hp hc x y f, fun F _ hc hp => conservative_part F hc hp⟩
  unfold name
  rw [Category.comp_id]
