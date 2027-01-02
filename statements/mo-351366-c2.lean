-- corrects: mo-351366
import Mathlib

/-!
Morphisms of hammocks in the simplicial localization, https://mathoverflow.net/questions/351366
Credit: @Harry-Jing

What the source asks: in the hammock localization of Dwyer and Kan (Calculating simplicial
localizations) a morphism of hammocks is a natural transformation of zigzags which fixes the ends
and whose vertical maps lie in `W`. Can the last condition be dropped, so that the vertical maps are
arbitrary maps of `C`, and does one still get an equivalent simplicially enriched category modelling
the localization? (The question asks for a reference for this claim.)

What this edition states: a PARTIAL answer, on the level of components and homotopy categories.
Both simplicially enriched categories are constructed here in full (zigzags of arbitrary length,
hammocks of every width, reductions, simplicial operators, composition by juxtaposition), together
with the comparison functor `relaxation` between them, which is the identity on objects. Then:
(1) for every category `C` with a wide subcategory `W`, the comparison functor is bijective on the
    components of all simplicial sets of morphisms, that is, it induces an isomorphism of homotopy
    categories;
(2) for both versions (and for every class of vertical maps in between) two zigzags of arbitrary
    length lie in the same component if and only if they have the same value in `C[W⁻¹]`, and every
    map of `C[W⁻¹]` is such a value: both homotopy categories are the localization `C[W⁻¹]`;
(3) if `W` has the two-out-of-three property, every relaxed map between 3-arrow zigzags
    `X ⟵ A ⟶ B ⟵ Y` automatically has its vertical maps in `W`;
(4) if `(C, W)` admits a 3-arrow calculus, then every component of either simplicial set of hammocks
    contains a 3-arrow zigzag, and two 3-arrow zigzags lie in the same component if and only if they
    are connected by relaxed maps of 3-arrow zigzags.

Whose result: (3) and (4) are the content of the answer in the thread (two-out-of-three, working
from the outside to the inside, makes the condition automatic for 3-arrow zigzags; a 3-arrow calculus
reduces everything to those), which refers to Dwyer, Hirschhorn, Kan and Smith, Homotopy Limit Functors on
Model Categories and Homotopical Categories, 3.2, 7.7 and 11.2. For `V = W`, (2) is due to Dwyer and
Kan; (1), and (2) for arbitrary vertical maps, is the part on components of the remark of C. Rezk
quoted in the thread (the condition turns out not to be necessary), with a direct proof here.

What is NOT covered: that the comparison maps are weak equivalences of simplicial sets, that is, the
bijectivity on the homotopy groups in degrees `≥ 1`, which the full claim of the question needs.

What the earlier statement got wrong: it never formed the hammock localization; it compared the
components of hammocks of one fixed shape at a time, which says nothing about the simplicial
category, where zigzags of all shapes are identified through the reductions.

Conventions: an `n`-simplex is a hammock of width `n` modulo the two reductions of Dwyer and Kan
(omit a column of identities, compose adjacent columns of the same direction), instead of its reduced
representative. `V` is the class of admissible vertical maps: `V = W` is the version of Dwyer and Kan,
`V = ⊤` the relaxed one. `W` is a wide subcategory: `W.IsMultiplicative`. The thread works with the
two-out-of-six property, which implies the two-out-of-three property assumed in (3). The thread once
prints the 3-arrow shape with its last arrow reversed; as it says itself, it has two backward arrows
and one forward arrow. The 3-arrow calculus asks for functorial completions of zigzags, not for actual
pushouts and pullbacks; so it covers the partial model categories of Barwick and Kan mentioned in the
thread (https://arxiv.org/abs/1102.2512, 2.1), where these completions are pushouts and pullbacks.
-/

namespace OMA.S_mo_351366_c2

open CategoryTheory MonoidalCategory Opposite

universe v u

section Hammocks

variable {C : Type u} [Category.{v} C]

/-- A vertical line of a hammock of width `n`: a chain `A₀ ⟶ A₁ ⟶ ⋯ ⟶ Aₙ` in `C` all of whose maps
belong to the class `V` of admissible vertical maps. (The class `W` of weak equivalences is only
recorded here, because the columns between two lines depend on it.) -/
structure Line (W V : MorphismProperty C) (n : SimplexCategory) where
  /-- the chain of objects and vertical maps -/
  chain : Fin (n.len + 1) ⥤ C
  /-- every vertical map is admissible -/
  vert : ∀ ⦃i j : Fin (n.len + 1)⦄ (h : i ⟶ j), V (chain.map h)

/-- The constant line at an object `X`: the two ends of a hammock are of this form. -/
def Line.const (W V : MorphismProperty C) [V.ContainsIdentities] (n : SimplexCategory) (X : C) :
    Line W V n where
  chain := (Functor.const _).obj X
  vert _ _ _ := V.id_mem X

/-- Omitting and repeating rows, as prescribed by a monotone map `α`. -/
def Line.restrict {W V : MorphismProperty C} {m n : SimplexCategory} (α : m ⟶ n)
    (A : Line W V n) : Line W V m where
  chain := α.toOrderHom.monotone.functor ⋙ A.chain
  vert _ _ h := A.vert (α.toOrderHom.monotone.functor.map h)

/-- A column of a hammock: the horizontal maps between two consecutive vertical lines, either all
pointing to the right, or all pointing to the left and then all in `W`; the squares commute. -/
inductive Column {W V : MorphismProperty C} {n : SimplexCategory} (A B : Line W V n) : Type v
  /-- a column of maps pointing to the right -/
  | right (f : A.chain ⟶ B.chain) : Column A B
  /-- a column of weak equivalences pointing to the left -/
  | left (w : B.chain ⟶ A.chain) (hw : ∀ i, W (w.app i)) : Column A B

/-- Vertical lines and columns form a quiver; its paths are the (unreduced) hammocks. -/
instance (W V : MorphismProperty C) (n : SimplexCategory) : Quiver (Line W V n) where
  Hom A B := Column A B

/-- The one-column hammock given by maps to the right. -/
def rightCol {W V : MorphismProperty C} {n : SimplexCategory} {A B : Line W V n}
    (f : A.chain ⟶ B.chain) : (Paths.of (Line W V n)).obj A ⟶ (Paths.of (Line W V n)).obj B :=
  (Paths.of (Line W V n)).map (Column.right f)

/-- The one-column hammock given by weak equivalences to the left. -/
def leftCol {W V : MorphismProperty C} {n : SimplexCategory} {A B : Line W V n}
    (w : B.chain ⟶ A.chain) (hw : ∀ i, W (w.app i)) :
    (Paths.of (Line W V n)).obj A ⟶ (Paths.of (Line W V n)).obj B :=
  (Paths.of (Line W V n)).map (Column.left w hw)

/-- The Dwyer--Kan reductions of hammocks: omit a column consisting of identities, and compose two
adjacent columns which point in the same direction. -/
inductive Reduction (W V : MorphismProperty C) (n : SimplexCategory) :
    HomRel (Paths (Line W V n))
  | right_id (A : Line W V n) : Reduction W V n (rightCol (𝟙 A.chain)) (𝟙 _)
  | right_comp {A B D : Line W V n} (f : A.chain ⟶ B.chain) (g : B.chain ⟶ D.chain) :
      Reduction W V n (rightCol (f ≫ g)) (rightCol f ≫ rightCol g)
  | left_id (A : Line W V n) (h : ∀ i, W ((𝟙 A.chain : A.chain ⟶ A.chain).app i)) :
      Reduction W V n (leftCol (𝟙 A.chain) h) (𝟙 _)
  | left_comp {A B D : Line W V n} (w : B.chain ⟶ A.chain) (w' : D.chain ⟶ B.chain)
      (hw : ∀ i, W (w.app i)) (hw' : ∀ i, W (w'.app i)) (h : ∀ i, W ((w' ≫ w).app i)) :
      Reduction W V n (leftCol (w' ≫ w) h) (leftCol w hw ≫ leftCol w' hw')

/-- Hammocks of width `n`, of arbitrary length, between arbitrary vertical lines, up to reduction.
Composition is juxtaposition. -/
abbrev Ham (W V : MorphismProperty C) (n : SimplexCategory) :=
  CategoryTheory.Quotient (Reduction W V n)

/-- The end `X` of a hammock of width `n`. -/
abbrev Ham.pt (W V : MorphismProperty C) [V.ContainsIdentities] (n : SimplexCategory) (X : C) :
    Ham W V n :=
  (CategoryTheory.Quotient.functor _).obj ((Paths.of _).obj (Line.const W V n X))

/-- A rule for the columns which respects the reductions extends to a functor on hammocks. -/
noncomputable def Ham.extend {W V : MorphismProperty C} {n : SimplexCategory} {D : Type*} [Category* D]
    (o : Line W V n → D)
    (r : ∀ {A B : Line W V n}, (A.chain ⟶ B.chain) → (o A ⟶ o B))
    (l : ∀ {A B : Line W V n} (w : B.chain ⟶ A.chain), (∀ i, W (w.app i)) → (o A ⟶ o B))
    (r_id : ∀ A : Line W V n, r (𝟙 A.chain) = 𝟙 (o A))
    (r_comp : ∀ {A B D : Line W V n} (f : A.chain ⟶ B.chain) (g : B.chain ⟶ D.chain),
      r (f ≫ g) = r f ≫ r g)
    (l_id : ∀ (A : Line W V n) h, l (𝟙 A.chain) h = 𝟙 (o A))
    (l_comp : ∀ {A B D : Line W V n} (w : B.chain ⟶ A.chain) (w' : D.chain ⟶ B.chain) hw hw' h,
      l (w' ≫ w) h = l w hw ≫ l w' hw') :
    Ham W V n ⥤ D :=
  CategoryTheory.Quotient.lift _
    (Paths.lift
      { obj := o
        map := fun {_ _} c => Column.rec (fun f => r f) (fun w hw => l w hw) c })
    (by
      intro A B p q h
      cases h with
      | right_id A => exact (Category.id_comp _).trans (r_id A)
      | right_comp f g =>
        refine (Category.id_comp _).trans ((r_comp f g).trans ?_)
        exact congrArg (· ≫ r g) (Category.id_comp (r f)).symm
      | left_id A h => exact (Category.id_comp _).trans (l_id A h)
      | left_comp w w' hw hw' h =>
        refine (Category.id_comp _).trans ((l_comp w w' hw hw' h).trans ?_)
        exact congrArg (· ≫ l w' hw') (Category.id_comp (l w hw)).symm)

/-- The class of a one-column hammock given by maps to the right. -/
def Ham.right {W V : MorphismProperty C} {n : SimplexCategory} {A B : Line W V n}
    (f : A.chain ⟶ B.chain) :
    (CategoryTheory.Quotient.functor (Reduction W V n)).obj ((Paths.of (Line W V n)).obj A) ⟶
      (CategoryTheory.Quotient.functor (Reduction W V n)).obj ((Paths.of (Line W V n)).obj B) :=
  (CategoryTheory.Quotient.functor (Reduction W V n)).map (rightCol f)

/-- The class of a one-column hammock given by weak equivalences to the left. -/
def Ham.left {W V : MorphismProperty C} {n : SimplexCategory} {A B : Line W V n}
    (w : B.chain ⟶ A.chain) (hw : ∀ i, W (w.app i)) :
    (CategoryTheory.Quotient.functor (Reduction W V n)).obj ((Paths.of (Line W V n)).obj A) ⟶
      (CategoryTheory.Quotient.functor (Reduction W V n)).obj ((Paths.of (Line W V n)).obj B) :=
  (CategoryTheory.Quotient.functor (Reduction W V n)).map (leftCol w hw)

/-- The simplicial operators on hammocks: omit and repeat rows, then reduce. -/
noncomputable def Ham.restrict (W V : MorphismProperty C) {m n : SimplexCategory} (α : m ⟶ n) :
    Ham W V n ⥤ Ham W V m :=
  Ham.extend
    (fun A => (CategoryTheory.Quotient.functor (Reduction W V m)).obj ((Paths.of _).obj (A.restrict α)))
    (fun {A B} f => Ham.right (A := A.restrict α) (B := B.restrict α)
      (Functor.whiskerLeft α.toOrderHom.monotone.functor f))
    (fun {A B} w hw => Ham.left (A := A.restrict α) (B := B.restrict α)
      (Functor.whiskerLeft α.toOrderHom.monotone.functor w) (fun _ => hw _))
    (fun A => CategoryTheory.Quotient.sound _ (Reduction.right_id (A.restrict α)))
    (fun {A B D} f g => CategoryTheory.Quotient.sound _ (Reduction.right_comp (A := A.restrict α)
      (B := B.restrict α) (D := D.restrict α) (Functor.whiskerLeft _ f) (Functor.whiskerLeft _ g)))
    (fun A h => CategoryTheory.Quotient.sound _ (Reduction.left_id (A.restrict α) (fun _ => h _)))
    (fun {A B D} w w' hw hw' h => CategoryTheory.Quotient.sound _ (Reduction.left_comp (A := A.restrict α)
      (B := B.restrict α) (D := D.restrict α) (Functor.whiskerLeft _ w) (Functor.whiskerLeft _ w')
      (fun _ => hw _) (fun _ => hw' _) (fun _ => h _)))

/-- The simplicial set of hammocks from `X` to `Y` (of arbitrary length, up to reduction) whose
vertical maps are in `V`. -/
noncomputable def Ham.space (W V : MorphismProperty C) [V.ContainsIdentities] (X Y : C) : SSet.{max u v} where
  obj n := Ham.pt W V n.unop X ⟶ Ham.pt W V n.unop Y
  map α := ↾fun h => (Ham.restrict W V α.unop).map h
  map_id n := by
    have key : Ham.restrict W V (𝟙 n.unop) = 𝟭 _ := by
      refine CategoryTheory.Quotient.lift_unique' _ _ _ (Paths.ext_functor rfl ?_)
      rintro A B (f | ⟨w, hw⟩) <;>
      · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        exact Category.id_comp _
    ext h
    refine (Functor.congr_hom key h).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  map_comp α β := by
    have key : Ham.restrict W V (β.unop ≫ α.unop) =
        Ham.restrict W V α.unop ⋙ Ham.restrict W V β.unop := by
      refine CategoryTheory.Quotient.lift_unique' _ _ _ (Paths.ext_functor rfl ?_)
      rintro A B (f | ⟨w, hw⟩)
      · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        have hr : ∀ {m n : SimplexCategory} (γ : m ⟶ n) {A B : Line W V n}
            (f : A.chain ⟶ B.chain), (Ham.restrict W V γ).map (Ham.right f) =
              Ham.right (A := A.restrict γ) (B := B.restrict γ)
                (Functor.whiskerLeft γ.toOrderHom.monotone.functor f) :=
          fun _ _ _ _ => Category.id_comp _
        exact (hr _ f).trans
          ((congrArg (Ham.restrict W V β.unop).map (hr α.unop f)).trans (hr β.unop _)).symm
      · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        have hl : ∀ {m n : SimplexCategory} (γ : m ⟶ n) {A B : Line W V n}
            (w : B.chain ⟶ A.chain) (hw : ∀ i, W (w.app i)),
            (Ham.restrict W V γ).map (Ham.left w hw) =
              Ham.left (A := A.restrict γ) (B := B.restrict γ)
                (Functor.whiskerLeft γ.toOrderHom.monotone.functor w) (fun _ => hw _) :=
          fun _ _ _ _ _ => Category.id_comp _
        exact (hl _ w hw).trans
          ((congrArg (Ham.restrict W V β.unop).map (hl α.unop w hw)).trans (hl β.unop _ _)).symm
    ext h
    refine (Functor.congr_hom key h).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- The objects of the hammock localization of `(C, W)` with vertical maps in `V`: those of `C`. -/
structure HamLoc (W V : MorphismProperty C) where
  /-- the underlying object of `C` -/
  of : C

/-- The hammock localization as a simplicially enriched category: the simplicial sets of morphisms
are the simplicial sets of hammocks, the composition is juxtaposition.
For `V = W` this is the hammock localization `L^H(C, W)` of Dwyer and Kan; for `V = ⊤` it is the
relaxed version of the question, where the vertical maps are arbitrary maps of `C`. -/
noncomputable instance (W V : MorphismProperty C) [V.ContainsIdentities] :
    EnrichedCategory SSet.{max u v} (HamLoc W V) where
  Hom X Y := Ham.space W V X.of Y.of
  id X :=
    { app := fun n => ↾fun _ => 𝟙 (Ham.pt W V n.unop X.of)
      naturality := by
        intro m n α
        ext p
        exact ((Ham.restrict W V α.unop).map_id (Ham.pt W V m.unop X.of)).symm }
  comp X Y Z :=
    { app := fun n => ↾fun p => (show Ham.pt W V n.unop X.of ⟶ Ham.pt W V n.unop Y.of from p.1) ≫
        (show Ham.pt W V n.unop Y.of ⟶ Ham.pt W V n.unop Z.of from p.2)
      naturality := by
        intro m n α
        ext p
        exact ((Ham.restrict W V α.unop).map_comp _ _).symm }
  id_comp X Y := by
    ext n h
    exact Category.id_comp (X := Ham.pt W V n.unop X.of) (Y := Ham.pt W V n.unop Y.of) h
  comp_id X Y := by
    ext n h
    exact Category.comp_id (X := Ham.pt W V n.unop X.of) (Y := Ham.pt W V n.unop Y.of) h
  assoc X Y Z T := by
    ext n h
    exact Category.assoc (W := Ham.pt W V n.unop X.of) (X := Ham.pt W V n.unop Y.of)
      (Y := Ham.pt W V n.unop Z.of) (Z := Ham.pt W V n.unop T.of) h.1 h.2.1 h.2.2

/-- A vertical line with maps in `V`, regarded as a vertical line with arbitrary maps. -/
def Line.relax {W V : MorphismProperty C} {n : SimplexCategory} (A : Line W V n) :
    Line W ⊤ n where
  chain := A.chain
  vert _ _ _ := trivial

/-- Dropping the condition on the vertical maps: a hammock with vertical maps in `V` is a hammock
with arbitrary vertical maps. -/
noncomputable def Ham.relax (W V : MorphismProperty C) (n : SimplexCategory) :
    Ham W V n ⥤ Ham W ⊤ n :=
  Ham.extend
    (fun A => (CategoryTheory.Quotient.functor (Reduction W ⊤ n)).obj ((Paths.of _).obj A.relax))
    (fun {A B} f => Ham.right (A := A.relax) (B := B.relax) f)
    (fun {A B} w hw => Ham.left (A := A.relax) (B := B.relax) w hw)
    (fun A => CategoryTheory.Quotient.sound _ (Reduction.right_id A.relax))
    (fun {A B D} f g => CategoryTheory.Quotient.sound _
      (Reduction.right_comp (A := A.relax) (B := B.relax) (D := D.relax) f g))
    (fun A h => CategoryTheory.Quotient.sound _ (Reduction.left_id A.relax h))
    (fun {A B D} w w' hw hw' h => CategoryTheory.Quotient.sound _
      (Reduction.left_comp (A := A.relax) (B := B.relax) (D := D.relax) w w' hw hw' h))

/-- The comparison of the question: the simplicially enriched functor, identity on objects, from
the hammock localization with vertical maps in `V` to the one with arbitrary vertical maps. -/
noncomputable def relaxation (W V : MorphismProperty C) [V.ContainsIdentities] :
    EnrichedFunctor SSet.{max u v} (HamLoc W V) (HamLoc W (⊤ : MorphismProperty C)) where
  obj X := ⟨X.of⟩
  map X Y :=
    { app := fun n => ↾fun h => (show Ham.pt W ⊤ n.unop X.of ⟶ Ham.pt W ⊤ n.unop Y.of from
        (Ham.relax W V n.unop).map (X := Ham.pt W V n.unop X.of) (Y := Ham.pt W V n.unop Y.of) h)
      naturality := by
        intro m n α
        have key : Ham.restrict W V α.unop ⋙ Ham.relax W V n.unop =
            Ham.relax W V m.unop ⋙ Ham.restrict W ⊤ α.unop := by
          refine CategoryTheory.Quotient.lift_unique' _ _ _ (Paths.ext_functor ?_ ?_)
          · rfl
          rintro A B (f | ⟨w, hw⟩)
          · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
            exact (congrArg (Ham.relax W V n.unop).map (Category.id_comp (Ham.right
              (A := A.restrict α.unop) (B := B.restrict α.unop) (Functor.whiskerLeft _ f)))).trans
              ((Category.id_comp _).trans
              ((congrArg (Ham.restrict W ⊤ α.unop).map (Category.id_comp (Ham.right
                (A := A.relax) (B := B.relax) f))).trans (Category.id_comp _)).symm)
          · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
            exact (congrArg (Ham.relax W V n.unop).map (Category.id_comp (Ham.left
              (A := A.restrict α.unop) (B := B.restrict α.unop) (Functor.whiskerLeft _ w)
                (fun _ => hw _)))).trans
              ((Category.id_comp _).trans
              ((congrArg (Ham.restrict W ⊤ α.unop).map (Category.id_comp (Ham.left
                (A := A.relax) (B := B.relax) w hw))).trans (Category.id_comp _)).symm)
        ext h
        refine (Functor.congr_hom key h).trans ?_
        exact (Category.id_comp _).trans (Category.comp_id _) }
  map_id X := by
    ext n h
    exact (Ham.relax W V n.unop).map_id (Ham.pt W V n.unop X.of)
  map_comp X Y Z := by
    ext n h
    exact (Ham.relax W V n.unop).map_comp (X := Ham.pt W V n.unop X.of)
      (Y := Ham.pt W V n.unop Y.of) (Z := Ham.pt W V n.unop Z.of) h.1 h.2

/-- The value of a zigzag in the localized category `C[W⁻¹]`: compose the maps to the right and the
inverses of the maps to the left. -/
noncomputable def value (W V : MorphismProperty C) :
    Ham W V (SimplexCategory.mk 0) ⥤ W.Localization :=
  Ham.extend
    (fun A => W.Q.obj (A.chain.obj 0))
    (fun f => W.Q.map (f.app 0))
    (fun w hw => (Localization.Construction.wIso (w.app 0) (hw 0)).inv)
    (fun _ => W.Q.map_id _)
    (fun _ _ => W.Q.map_comp _ _)
    (fun A h => congrArg Iso.inv (show Localization.Construction.wIso (NatTrans.app (𝟙 A.chain) 0) (h 0) =
      Iso.refl _ from Iso.ext (W.Q.map_id _)))
    (fun w w' hw hw' h => congrArg Iso.inv
      (show Localization.Construction.wIso (NatTrans.app (w' ≫ w) 0) (h 0) =
        Localization.Construction.wIso (w'.app 0) (hw' 0) ≪≫
          Localization.Construction.wIso (w.app 0) (hw 0) from Iso.ext (W.Q.map_comp _ _)))

/-- The value in `C[W⁻¹]` of a vertex of the simplicial set of hammocks from `X` to `Y`. -/
noncomputable def Ham.val {W V : MorphismProperty C} [V.ContainsIdentities] {X Y : C}
    (h : Ham.pt W V (SimplexCategory.mk 0) X ⟶ Ham.pt W V (SimplexCategory.mk 0) Y) :
    W.Q.obj X ⟶ W.Q.obj Y :=
  (value W V).map h

/-- A 3-arrow zigzag `X ⟵ A ⟶ B ⟵ Y`, the two maps to the left being weak equivalences. -/
structure Zig (W : MorphismProperty C) (X Y : C) where
  /-- the object `A` -/
  A : C
  /-- the object `B` -/
  B : C
  /-- the first map, to the left -/
  u : A ⟶ X
  /-- the middle map, to the right -/
  f : A ⟶ B
  /-- the last map, to the left -/
  v : Y ⟶ B
  /-- the first map is a weak equivalence -/
  hu : W u
  /-- the last map is a weak equivalence -/
  hv : W v

/-- A relaxed hammock map between 3-arrow zigzags: a natural transformation which is the identity
on both ends, with no condition on its two vertical maps. -/
structure ZigMap {W : MorphismProperty C} {X Y : C} (z z' : Zig W X Y) where
  /-- the first vertical map -/
  a : z.A ⟶ z'.A
  /-- the second vertical map -/
  b : z.B ⟶ z'.B
  /-- the left square commutes -/
  comm_u : a ≫ z'.u = z.u
  /-- the middle square commutes -/
  comm_f : z.f ≫ b = a ≫ z'.f
  /-- the right square commutes -/
  comm_v : z.v ≫ b = z'.v

/-- A 3-arrow zigzag as a vertex of the simplicial set of hammocks. -/
noncomputable def Zig.ham {W : MorphismProperty C} (V : MorphismProperty C)
    [V.ContainsIdentities] {X Y : C} (z : Zig W X Y) :
    Ham.pt W V (SimplexCategory.mk 0) X ⟶ Ham.pt W V (SimplexCategory.mk 0) Y :=
  Ham.left (A := Line.const W V _ X) (B := Line.const W V _ z.A)
      ((Functor.const _).map z.u) (fun _ => z.hu) ≫
    Ham.right (A := Line.const W V _ z.A) (B := Line.const W V _ z.B)
      ((Functor.const _).map z.f) ≫
    Ham.left (A := Line.const W V _ z.B) (B := Line.const W V _ Y)
      ((Functor.const _).map z.v) (fun _ => z.hv)

/-- A 3-arrow calculus on `(C, W)` in the sense of Dwyer, Hirschhorn, Kan and Smith: two
subcategories `U` and `V` of `W` with functorial completions of zigzags and functorial
factorizations (for a model category: the trivial cofibrations and the trivial fibrations). -/
structure ThreeArrowCalculus (W : MorphismProperty C) where
  /-- the class `U` -/
  U : MorphismProperty C
  /-- the class `V` -/
  V : MorphismProperty C
  /-- `U` is a subcategory containing all objects -/
  U_mul : U.IsMultiplicative
  /-- `V` is a subcategory containing all objects -/
  V_mul : V.IsMultiplicative
  /-- `U` is contained in `W` -/
  U_le : U ≤ W
  /-- `V` is contained in `W` -/
  V_le : V ≤ W
  /-- (i) the object `B'` completing `A' ⟵ A ⟶ B`, where `A ⟶ A'` is in `U` -/
  push {A A' B : C} (u : A ⟶ A') (f : A ⟶ B) (hu : U u) : C
  /-- the map `A' ⟶ B'` -/
  pushF {A A' B : C} (u : A ⟶ A') (f : A ⟶ B) (hu : U u) : A' ⟶ push u f hu
  /-- the map `B ⟶ B'` -/
  pushU {A A' B : C} (u : A ⟶ A') (f : A ⟶ B) (hu : U u) : B ⟶ push u f hu
  /-- `B ⟶ B'` is in `U` -/
  pushU_mem {A A' B : C} (u : A ⟶ A') (f : A ⟶ B) (hu : U u) : U (pushU u f hu)
  /-- the completed square commutes -/
  push_comm {A A' B : C} (u : A ⟶ A') (f : A ⟶ B) (hu : U u) :
    u ≫ pushF u f hu = f ≫ pushU u f hu
  /-- `B ⟶ B'` is an isomorphism when `A ⟶ A'` is one -/
  pushU_iso {A A' B : C} (u : A ⟶ A') (f : A ⟶ B) (hu : U u) : IsIso u → IsIso (pushU u f hu)
  /-- the completion is functorial: action on maps of zigzags -/
  pushMap {A A' B D D' E : C} {u : A ⟶ A'} {f : A ⟶ B} (hu : U u) {u' : D ⟶ D'} {f' : D ⟶ E}
    (hu' : U u') (a : A ⟶ D) (a' : A' ⟶ D') (b : B ⟶ E) (h : u ≫ a' = a ≫ u')
    (h' : f ≫ b = a ≫ f') : push u f hu ⟶ push u' f' hu'
  /-- naturality of `A' ⟶ B'` -/
  pushF_map {A A' B D D' E : C} {u : A ⟶ A'} {f : A ⟶ B} (hu : U u) {u' : D ⟶ D'} {f' : D ⟶ E}
    (hu' : U u') (a : A ⟶ D) (a' : A' ⟶ D') (b : B ⟶ E) (h : u ≫ a' = a ≫ u')
    (h' : f ≫ b = a ≫ f') :
    pushF u f hu ≫ pushMap hu hu' a a' b h h' = a' ≫ pushF u' f' hu'
  /-- naturality of `B ⟶ B'` -/
  pushU_map {A A' B D D' E : C} {u : A ⟶ A'} {f : A ⟶ B} (hu : U u) {u' : D ⟶ D'} {f' : D ⟶ E}
    (hu' : U u') (a : A ⟶ D) (a' : A' ⟶ D') (b : B ⟶ E) (h : u ≫ a' = a ≫ u')
    (h' : f ≫ b = a ≫ f') :
    pushU u f hu ≫ pushMap hu hu' a a' b h h' = b ≫ pushU u' f' hu'
  /-- functoriality: identities -/
  pushMap_id {A A' B : C} {u : A ⟶ A'} {f : A ⟶ B} (hu : U u) (h : u ≫ 𝟙 A' = 𝟙 A ≫ u)
    (h' : f ≫ 𝟙 B = 𝟙 A ≫ f) : pushMap hu hu (𝟙 A) (𝟙 A') (𝟙 B) h h' = 𝟙 _
  /-- functoriality: composition -/
  pushMap_comp {A A' B D D' E K K' L : C} {u : A ⟶ A'} {f : A ⟶ B} (hu : U u) {u' : D ⟶ D'}
    {f' : D ⟶ E} (hu' : U u') {u'' : K ⟶ K'} {f'' : K ⟶ L} (hu'' : U u'') (a : A ⟶ D)
    (a' : A' ⟶ D') (b : B ⟶ E) (h : u ≫ a' = a ≫ u') (h' : f ≫ b = a ≫ f') (d : D ⟶ K)
    (d' : D' ⟶ K') (e : E ⟶ L) (k : u' ≫ d' = d ≫ u'') (k' : f' ≫ e = d ≫ f'')
    (l : u ≫ (a' ≫ d') = (a ≫ d) ≫ u'') (l' : f ≫ (b ≫ e) = (a ≫ d) ≫ f'') :
    pushMap hu hu'' (a ≫ d) (a' ≫ d') (b ≫ e) l l' =
      pushMap hu hu' a a' b h h' ≫ pushMap hu' hu'' d d' e k k'
  /-- (ii) the object `X'` completing `X ⟶ Y' ⟵ Y`, where `Y ⟶ Y'` is in `V` -/
  pull {X Y Y' : C} (g : X ⟶ Y') (v : Y ⟶ Y') (hv : V v) : C
  /-- the map `X' ⟶ X` -/
  pullV {X Y Y' : C} (g : X ⟶ Y') (v : Y ⟶ Y') (hv : V v) : pull g v hv ⟶ X
  /-- the map `X' ⟶ Y` -/
  pullF {X Y Y' : C} (g : X ⟶ Y') (v : Y ⟶ Y') (hv : V v) : pull g v hv ⟶ Y
  /-- `X' ⟶ X` is in `V` -/
  pullV_mem {X Y Y' : C} (g : X ⟶ Y') (v : Y ⟶ Y') (hv : V v) : V (pullV g v hv)
  /-- the completed square commutes -/
  pull_comm {X Y Y' : C} (g : X ⟶ Y') (v : Y ⟶ Y') (hv : V v) :
    pullV g v hv ≫ g = pullF g v hv ≫ v
  /-- `X' ⟶ X` is an isomorphism when `Y ⟶ Y'` is one -/
  pullV_iso {X Y Y' : C} (g : X ⟶ Y') (v : Y ⟶ Y') (hv : V v) : IsIso v → IsIso (pullV g v hv)
  /-- the completion is functorial: action on maps of zigzags -/
  pullMap {X Y Y' S T T' : C} {g : X ⟶ Y'} {v : Y ⟶ Y'} (hv : V v) {g' : S ⟶ T'} {v' : T ⟶ T'}
    (hv' : V v') (x : X ⟶ S) (y : Y ⟶ T) (y' : Y' ⟶ T') (h : g ≫ y' = x ≫ g')
    (h' : v ≫ y' = y ≫ v') : pull g v hv ⟶ pull g' v' hv'
  /-- naturality of `X' ⟶ X` -/
  pullV_map {X Y Y' S T T' : C} {g : X ⟶ Y'} {v : Y ⟶ Y'} (hv : V v) {g' : S ⟶ T'} {v' : T ⟶ T'}
    (hv' : V v') (x : X ⟶ S) (y : Y ⟶ T) (y' : Y' ⟶ T') (h : g ≫ y' = x ≫ g')
    (h' : v ≫ y' = y ≫ v') :
    pullMap hv hv' x y y' h h' ≫ pullV g' v' hv' = pullV g v hv ≫ x
  /-- naturality of `X' ⟶ Y` -/
  pullF_map {X Y Y' S T T' : C} {g : X ⟶ Y'} {v : Y ⟶ Y'} (hv : V v) {g' : S ⟶ T'} {v' : T ⟶ T'}
    (hv' : V v') (x : X ⟶ S) (y : Y ⟶ T) (y' : Y' ⟶ T') (h : g ≫ y' = x ≫ g')
    (h' : v ≫ y' = y ≫ v') :
    pullMap hv hv' x y y' h h' ≫ pullF g' v' hv' = pullF g v hv ≫ y
  /-- functoriality: identities -/
  pullMap_id {X Y Y' : C} {g : X ⟶ Y'} {v : Y ⟶ Y'} (hv : V v) (h : g ≫ 𝟙 Y' = 𝟙 X ≫ g)
    (h' : v ≫ 𝟙 Y' = 𝟙 Y ≫ v) : pullMap hv hv (𝟙 X) (𝟙 Y) (𝟙 Y') h h' = 𝟙 _
  /-- functoriality: composition -/
  pullMap_comp {X Y Y' S T T' K L L' : C} {g : X ⟶ Y'} {v : Y ⟶ Y'} (hv : V v) {g' : S ⟶ T'}
    {v' : T ⟶ T'} (hv' : V v') {g'' : K ⟶ L'} {v'' : L ⟶ L'} (hv'' : V v'') (x : X ⟶ S)
    (y : Y ⟶ T) (y' : Y' ⟶ T') (h : g ≫ y' = x ≫ g') (h' : v ≫ y' = y ≫ v') (s : S ⟶ K)
    (t : T ⟶ L) (t' : T' ⟶ L') (k : g' ≫ t' = s ≫ g'') (k' : v' ≫ t' = t ≫ v'')
    (l : g ≫ (y' ≫ t') = (x ≫ s) ≫ g'') (l' : v ≫ (y' ≫ t') = (y ≫ t) ≫ v'') :
    pullMap hv hv'' (x ≫ s) (y ≫ t) (y' ≫ t') l l' =
      pullMap hv hv' x y y' h h' ≫ pullMap hv' hv'' s t t' k k'
  /-- (iii) the middle object of the factorization of a weak equivalence -/
  fac {A B : C} (w : A ⟶ B) (hw : W w) : C
  /-- the first factor -/
  facU {A B : C} (w : A ⟶ B) (hw : W w) : A ⟶ fac w hw
  /-- the second factor -/
  facV {A B : C} (w : A ⟶ B) (hw : W w) : fac w hw ⟶ B
  /-- the first factor is in `U` -/
  facU_mem {A B : C} (w : A ⟶ B) (hw : W w) : U (facU w hw)
  /-- the second factor is in `V` -/
  facV_mem {A B : C} (w : A ⟶ B) (hw : W w) : V (facV w hw)
  /-- it is a factorization -/
  fac_comp {A B : C} (w : A ⟶ B) (hw : W w) : facU w hw ≫ facV w hw = w
  /-- the factorization is functorial: action on commutative squares -/
  facMap {A B A' B' : C} {w : A ⟶ B} (hw : W w) {w' : A' ⟶ B'} (hw' : W w') (a : A ⟶ A')
    (b : B ⟶ B') (h : w ≫ b = a ≫ w') : fac w hw ⟶ fac w' hw'
  /-- naturality of the first factor -/
  facU_map {A B A' B' : C} {w : A ⟶ B} (hw : W w) {w' : A' ⟶ B'} (hw' : W w') (a : A ⟶ A')
    (b : B ⟶ B') (h : w ≫ b = a ≫ w') : facU w hw ≫ facMap hw hw' a b h = a ≫ facU w' hw'
  /-- naturality of the second factor -/
  facV_map {A B A' B' : C} {w : A ⟶ B} (hw : W w) {w' : A' ⟶ B'} (hw' : W w') (a : A ⟶ A')
    (b : B ⟶ B') (h : w ≫ b = a ≫ w') : facMap hw hw' a b h ≫ facV w' hw' = facV w hw ≫ b
  /-- functoriality: identities -/
  facMap_id {A B : C} {w : A ⟶ B} (hw : W w) (h : w ≫ 𝟙 B = 𝟙 A ≫ w) :
    facMap hw hw (𝟙 A) (𝟙 B) h = 𝟙 _
  /-- functoriality: composition -/
  facMap_comp {A B A' B' A'' B'' : C} {w : A ⟶ B} (hw : W w) {w' : A' ⟶ B'} (hw' : W w')
    {w'' : A'' ⟶ B''} (hw'' : W w'') (a : A ⟶ A') (b : B ⟶ B') (h : w ≫ b = a ≫ w')
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') (h' : w' ≫ b' = a' ≫ w'')
    (l : w ≫ (b ≫ b') = (a ≫ a') ≫ w'') :
    facMap hw hw'' (a ≫ a') (b ≫ b') l = facMap hw hw' a b h ≫ facMap hw' hw'' a' b' h'

end Hammocks

open Simplicial

/-- Relaxing the condition on the vertical maps of hammocks does not change the homotopy category.
(1) The comparison functor from the hammock localization of Dwyer and Kan to the relaxed one is
bijective on components of the simplicial sets of morphisms.
(2) For every class `V ⊇ W` of admissible vertical maps (in particular `V = W` and `V = ⊤`), the
value in `C[W⁻¹]` identifies these components with the maps of the localization `C[W⁻¹]`.
(3) Under two-out-of-three, relaxed maps of 3-arrow zigzags have their vertical maps in `W`.
(4) Under a 3-arrow calculus, the components of the simplicial sets of hammocks are exactly the
classes of 3-arrow zigzags modulo relaxed maps. -/
theorem main : ∀ {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative],
    (∀ X Y : HamLoc W W, Function.Bijective (SSet.mapπ₀ ((relaxation W W).map X Y))) ∧
    (∀ (V : MorphismProperty C) [V.ContainsIdentities], W ≤ V → ∀ X Y : HamLoc W V,
      (∀ a b : (X ⟶[SSet.{max u v}] Y) _⦋0⦌,
        SSet.π₀.mk a = SSet.π₀.mk b ↔ Ham.val (W := W) (V := V) a = Ham.val b) ∧
      (∀ φ : W.Q.obj X.of ⟶ W.Q.obj Y.of, ∃ a : (X ⟶[SSet.{max u v}] Y) _⦋0⦌,
        Ham.val (W := W) (V := V) a = φ)) ∧
    (W.HasTwoOutOfThreeProperty → ∀ (X Y : C) (z z' : Zig W X Y) (m : ZigMap z z'),
      W m.a ∧ W m.b) ∧
    (Nonempty (ThreeArrowCalculus W) → ∀ X Y : C,
      (∀ (V : MorphismProperty C) [V.ContainsIdentities], W ≤ V →
        (∀ z z' : Zig W X Y,
          SSet.π₀.mk (X := Ham.space W V X Y) (z.ham V) =
            SSet.π₀.mk (X := Ham.space W V X Y) (z'.ham V) ↔
          Relation.EqvGen (fun z z' : Zig W X Y => Nonempty (ZigMap z z')) z z') ∧
        (∀ c : SSet.π₀ (Ham.space W V X Y), ∃ z : Zig W X Y,
          SSet.π₀.mk (X := Ham.space W V X Y) (z.ham V) = c))) := by sorry

end OMA.S_mo_351366_c2
