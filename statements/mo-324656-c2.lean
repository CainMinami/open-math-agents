-- corrects: mo-324656
import Mathlib

/-!
MathOverflow 324656, Adjoint for Spv, the Space of Valuations.

We use spaces equipped with a ring of global observables and a valuation at
each point. The comparisons |a| ≤ |b| ≠ 0 must define opens. Morphisms pull
back observables and preserve the pointwise comparisons. This gives a
structured-space analogue of the global sections adjunction without
requiring a structure sheaf.
-/
namespace OMA.S_mo_324656_c2
open CategoryTheory Opposite

structure Space where
  pts : Type
  top : TopologicalSpace pts
  ring : CommRingCat.{0}
  val : pts → ValuativeRel ring
  opens : ∀ a b : ring, @IsOpen pts top {x | (val x).vle a b ∧ ¬ (val x).vle b 0}


instance spaceTopology (X : Space) : TopologicalSpace X.pts := X.top

structure Map (X Y : Space) where
  base : X.pts → Y.pts
  cont : @Continuous X.pts Y.pts X.top Y.top base
  back : Y.ring ⟶ X.ring
  compat : ∀ x a b, (Y.val (base x)).vle a b ↔ (X.val x).vle (back a) (back b)

instance : Category Space where
  Hom := Map
  id X := ⟨id, continuous_id, 𝟙 X.ring, fun _ _ _ => Iff.rfl⟩
  comp f g := ⟨g.base ∘ f.base, g.cont.comp f.cont, g.back ≫ f.back,
    fun x a b => (g.compat (f.base x) a b).trans (f.compat x _ _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev glob : Space ⥤ CommRingCat.{0}ᵒᵖ where
  obj X := op X.ring
  map f := Quiver.Hom.op (Map.back f)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev pull {A R : CommRingCat.{0}} (f : A ⟶ R) (v : ValuativeRel R) : ValuativeRel A where
  vle a b := v.vle (f a) (f b)
  vle_total _ _ := v.vle_total _ _
  vle_trans := v.vle_trans
  vle_add h k := by simpa using v.vle_add h k
  mul_vle_mul_left h z := by simpa using v.mul_vle_mul_left h (f z)
  vle_mul_cancel h k := v.vle_mul_cancel (by simpa using h) (by simpa using k)
  not_vle_one_zero := by simp only [map_one, map_zero]; exact v.not_vle_one_zero
  vle_mul_comm := by intros; simp only [map_mul, mul_comm]; exact (v.vle_total _ _).elim id id

def subbasis (A : CommRingCat.{0}) : Set (Set (ValuativeRel A)) :=
  {s | ∃ a b : A, s = {v | v.vle a b ∧ ¬ v.vle b 0}}

abbrev spectrum (A : CommRingCat.{0}) : Space where
  pts := ValuativeRel A
  top := TopologicalSpace.generateFrom (subbasis A)
  ring := A
  val := id
  opens a b := TopologicalSpace.isOpen_generateFrom_of_mem
    (g := subbasis A) ⟨a, b, rfl⟩

def spv : CommRingCat.{0}ᵒᵖ ⥤ Space where
  obj A := spectrum A.unop
  map {A B} f := show Map (spectrum A.unop) (spectrum B.unop) from
    ⟨pull f.unop, by
      apply continuous_generateFrom_iff.mpr
      rintro _ ⟨a, b, rfl⟩
      apply TopologicalSpace.isOpen_generateFrom_of_mem (g := subbasis A.unop)
      refine ⟨f.unop a, f.unop b, ?_⟩
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, pull, map_zero],
      f.unop, fun _ _ _ => Iff.rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main : ∃ adj : glob ⊣ spv, ∀ (X : Space) (A : CommRingCat.{0})
    (g : X ⟶ spv.obj (op A)), (adj.homEquiv X (op A)).symm g = glob.map g := by sorry

end OMA.S_mo_324656_c2
