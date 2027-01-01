-- corrects: mo-495763
import Mathlib

/-!
MathOverflow 495763. We use Kock's square presentation as in
de Jong, Kraus, Paoli and Pradal, A study of Kock's fat Delta.
Only the vertical maps are required to be epic. The top map is monic.
-/
namespace OMA.S_mo_495763_c2
open CategoryTheory Opposite

structure Fat where
  arrow : Arrow SimplexCategory
  epi : Epi arrow.hom

structure Square (X Y : Fat) where
  sq : X.arrow ⟶ Y.arrow
  mono : Mono sq.left

instance : Category Fat where
  Hom := Square
  id X := ⟨𝟙 X.arrow, by change Mono (𝟙 X.arrow.left); infer_instance⟩
  comp f g := ⟨f.sq ≫ g.sq, by
    have := f.mono
    have := g.mono
    change Mono (f.sq.left ≫ g.sq.left)
    infer_instance⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [Category.assoc]

def target : Fat ⥤ SimplexCategory where
  obj X := X.arrow.right
  map f := f.sq.right
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev simplex (n : SimplexCategory) := nerve (Over n)
abbrev slice (n : SimplexCategory) := CostructuredArrow target n

/-- A fat simplex together with a chain of subordinal inclusions
mapping pointwise surjectively onto its underlying chain. -/
structure Lifted (n : SimplexCategory) (k : SimplexCategoryᵒᵖ) where
  base : (simplex n).obj k
  top : Fin (k.unop.len + 1) ⥤ SimplexCategory
  quotientMap : top ⟶ base ⋙ Over.forget n
  mono : ∀ {i j} (f : i ⟶ j), Mono (top.map f)
  epi : ∀ i, Epi (quotientMap.app i)

def liftedSimplex (n : SimplexCategory) : SSet where
  obj := Lifted n
  map f := ↾fun x ↦
    let F := (SimplexCategory.toCat.map f.unop).toFunctor
    { base := (simplex n).map f x.base
      top := F ⋙ x.top
      quotientMap := Functor.whiskerLeft F x.quotientMap
      mono := fun g => x.mono (F.map g)
      epi := fun i => x.epi (F.obj i) }
  map_id _ := rfl
  map_comp _ _ := rfl

def forgetLift (n : SimplexCategory) : liftedSimplex n ⟶ simplex n where
  app _ := ↾fun x ↦ x.base
  naturality _ _ _ := rfl

def project (n : SimplexCategory) : slice n ⥤ Over n where
  obj X := Over.mk X.hom
  map f := Over.homMk (target.map f.left) (CostructuredArrow.w f)
  map_id _ := rfl
  map_comp _ _ := rfl

def push {n m : SimplexCategory} (u : n ⟶ m) : liftedSimplex n ⟶ liftedSimplex m where
  app k := ↾fun x ↦
    { base := (nerveMap (Over.map u)).app k x.base
      top := x.top
      quotientMap := x.quotientMap
      mono := x.mono
      epi := x.epi }
  naturality _ _ _ := rfl

/-- The nerve of Kock's category over each ordinal is the simplicial set
of lifts of the Bousfield–Kan fat simplex, compatibly with projection
and with postcomposition in the ordinal. -/
theorem main :
    ∃ e : ∀ n, nerve (slice n) ≅ liftedSimplex n,
      (∀ n, (e n).hom ≫ forgetLift n = nerveMap (project n)) ∧
      ∀ {n m : SimplexCategory} (u : n ⟶ m),
        nerveMap (CostructuredArrow.map (S := target) u) ≫ (e m).hom =
          (e n).hom ≫ push u := by sorry

end OMA.S_mo_495763_c2
