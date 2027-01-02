import OMAStatements.S_mo_351366_c2
import Mathlib

/-!
Proof of mo-351366-c2. Source of the argument: the answer at https://mathoverflow.net/questions/351366
(two-out-of-three and 3-arrow calculus, after Dwyer, Hirschhorn, Kan and Smith) for the 3-arrow part;
Dwyer and Kan (Calculating simplicial localizations) for the components of the hammock localization.

Idea. Hammocks of width one preserve the value in the localized category, by naturality along the
zigzag. Conversely the components of hammocks form a category in which every map of `W` is
invertible (the hammocks `1 ⟶ w w⁻¹` and `w⁻¹ w ⟶ 1` have vertical maps in `W`), so the localization
maps to it, and the class of a zigzag is the image of its value. For the 3-arrow part, pushing a
3-arrow zigzag along a map of its right end gives a functor to types, by functoriality of the 3-arrow
calculus; it inverts `W`, hence extends to the localization, and the value of a zigzag sends the class
of the identity to the class of the zigzag.
-/

namespace OMA.P_mo_351366_c2

open CategoryTheory MonoidalCategory Opposite OMA.S_mo_351366_c2

universe v u

section Spaces

variable {C : Type u} [Category.{v} C] {W V : MorphismProperty C}

theorem restrict_right {m n : SimplexCategory} (γ : m ⟶ n) {A B : Line W V n}
    (f : A.chain ⟶ B.chain) : (Ham.restrict W V γ).map (Ham.right f) =
      Ham.right (A := A.restrict γ) (B := B.restrict γ)
        (Functor.whiskerLeft γ.toOrderHom.monotone.functor f) :=
  Category.id_comp _

theorem restrict_left {m n : SimplexCategory} (γ : m ⟶ n) {A B : Line W V n}
    (w : B.chain ⟶ A.chain) (hw : ∀ i, W (w.app i)) :
    (Ham.restrict W V γ).map (Ham.left w hw) =
      Ham.left (A := A.restrict γ) (B := B.restrict γ)
        (Functor.whiskerLeft γ.toOrderHom.monotone.functor w) (fun _ => hw _) :=
  Category.id_comp _

theorem value_right {A B : Line W V (SimplexCategory.mk 0)} (f : A.chain ⟶ B.chain) :
    (value W V).map (Ham.right f) = W.Q.map (f.app 0) :=
  Category.id_comp _

theorem value_left {A B : Line W V (SimplexCategory.mk 0)} (w : B.chain ⟶ A.chain)
    (hw : ∀ i, W (w.app i)) :
    (value W V).map (Ham.left w hw) =
      (Localization.Construction.wIso (w.app 0) (hw 0)).inv :=
  Category.id_comp _

/-- the first vertical map of a line of width one -/
def vmap (A : Line W V (SimplexCategory.mk 1)) :
    (A.restrict (SimplexCategory.δ 1)).chain.obj 0 ⟶
      (A.restrict (SimplexCategory.δ 0)).chain.obj 0 :=
  A.chain.map (homOfLE (by decide))

theorem edge_nat {A B : Line W V (SimplexCategory.mk 1)} (p : Quiver.Path A B) :
    (value W V).map ((Ham.restrict W V (SimplexCategory.δ 1)).map
      ((CategoryTheory.Quotient.functor (Reduction W V _)).map
        (X := (Paths.of (Line W V _)).obj A) (Y := (Paths.of (Line W V _)).obj B) p)) ≫
      W.Q.map (vmap B) =
    W.Q.map (vmap A) ≫ (value W V).map ((Ham.restrict W V (SimplexCategory.δ 0)).map
      ((CategoryTheory.Quotient.functor (Reduction W V _)).map
        (X := (Paths.of (Line W V _)).obj A) (Y := (Paths.of (Line W V _)).obj B) p)) := by
  induction p with
  | nil => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | @cons B D p c ih =>
    have step : (value W V).map ((Ham.restrict W V (SimplexCategory.δ 1)).map
        ((CategoryTheory.Quotient.functor (Reduction W V _)).map
          ((Paths.of (Line W V _)).map c))) ≫ W.Q.map (vmap D) =
        W.Q.map (vmap B) ≫ (value W V).map ((Ham.restrict W V (SimplexCategory.δ 0)).map
        ((CategoryTheory.Quotient.functor (Reduction W V _)).map
          ((Paths.of (Line W V _)).map c))) := by
      rcases c with (f | ⟨w, hw⟩)
      · have h1 := (congrArg (value W V).map
          (restrict_right (SimplexCategory.δ 1) f)).trans (value_right _)
        have h0 := (congrArg (value W V).map
          (restrict_right (SimplexCategory.δ 0) f)).trans (value_right _)
        refine (congrArg (· ≫ W.Q.map (vmap D)) h1).trans
          (Eq.trans ?_ (congrArg (W.Q.map (vmap B) ≫ ·) h0).symm)
        refine (W.Q.map_comp _ _).symm.trans (Eq.trans ?_ (W.Q.map_comp _ _))
        exact congrArg W.Q.map (f.naturality _).symm
      · have h1 := (congrArg (value W V).map
          (restrict_left (SimplexCategory.δ 1) w hw)).trans (value_left _ _)
        have h0 := (congrArg (value W V).map
          (restrict_left (SimplexCategory.δ 0) w hw)).trans (value_left _ _)
        refine (congrArg (· ≫ W.Q.map (vmap D)) h1).trans
          (Eq.trans ?_ (congrArg (W.Q.map (vmap B) ≫ ·) h0).symm)
        refine (Iso.inv_comp_eq _).2 ?_
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine (Iso.eq_comp_inv _).2 ?_
        refine (W.Q.map_comp _ _).symm.trans (Eq.trans ?_ (W.Q.map_comp _ _))
        exact congrArg W.Q.map (w.naturality _)
    have h1 := (Ham.restrict W V (SimplexCategory.δ 1) ⋙ value W V).map_comp
      ((CategoryTheory.Quotient.functor (Reduction W V _)).map
        (X := (Paths.of (Line W V _)).obj A) (Y := (Paths.of (Line W V _)).obj B) p)
      ((CategoryTheory.Quotient.functor (Reduction W V _)).map ((Paths.of (Line W V _)).map c))
    have h0 := (Ham.restrict W V (SimplexCategory.δ 0) ⋙ value W V).map_comp
      ((CategoryTheory.Quotient.functor (Reduction W V _)).map
        (X := (Paths.of (Line W V _)).obj A) (Y := (Paths.of (Line W V _)).obj B) p)
      ((CategoryTheory.Quotient.functor (Reduction W V _)).map ((Paths.of (Line W V _)).map c))
    refine (congrArg (· ≫ W.Q.map (vmap D)) h1).trans
      (Eq.trans ?_ (congrArg (W.Q.map (vmap A) ≫ ·) h0).symm)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) step).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ih).trans ?_
    exact Category.assoc _ _ _

variable [V.ContainsIdentities]

theorem val_edge {X Y : C} {a b : Ham.pt W V (SimplexCategory.mk 0) X ⟶
      Ham.pt W V (SimplexCategory.mk 0) Y}
    (e : SSet.Edge (X := Ham.space W V X Y) a b) : Ham.val a = Ham.val b := by
  obtain ⟨p, hp⟩ := (CategoryTheory.Quotient.functor (Reduction W V _)).map_surjective e.edge
  have h := edge_nat (W := W) (V := V) p
  have h1 : Ham.val a = (value W V).map ((Ham.restrict W V (SimplexCategory.δ 1)).map
      ((CategoryTheory.Quotient.functor (Reduction W V _)).map p)) := by
    rw [hp]
    exact congrArg (value W V).map e.src_eq.symm
  have h0 : Ham.val b = (value W V).map ((Ham.restrict W V (SimplexCategory.δ 0)).map
      ((CategoryTheory.Quotient.functor (Reduction W V _)).map p)) := by
    rw [hp]
    exact congrArg (value W V).map e.tgt_eq.symm
  rw [h1, h0]
  have hX : W.Q.map (vmap (Line.const W V _ X)) = 𝟙 _ := W.Q.map_id _
  have hY : W.Q.map (vmap (Line.const W V _ Y)) = 𝟙 _ := W.Q.map_id _
  have h' := (congrArg (_ ≫ ·) hY).symm.trans (h.trans (congrArg (· ≫ _) hX))
  exact (Category.comp_id _).symm.trans (h'.trans (Category.id_comp _))

/-- juxtaposition of edges -/
noncomputable def mulEdge {X Y Z : C} {a b : Ham.pt W V (SimplexCategory.mk 0) X ⟶
      Ham.pt W V (SimplexCategory.mk 0) Y} {c d : Ham.pt W V (SimplexCategory.mk 0) Y ⟶
      Ham.pt W V (SimplexCategory.mk 0) Z}
    (e : SSet.Edge (X := Ham.space W V X Y) a b) (e' : SSet.Edge (X := Ham.space W V Y Z) c d) :
    SSet.Edge (X := Ham.space W V X Z) (a ≫ c) (b ≫ d) where
  edge := show Ham.pt W V (SimplexCategory.mk 1) X ⟶ Ham.pt W V (SimplexCategory.mk 1) Z from
    (show Ham.pt W V (SimplexCategory.mk 1) X ⟶ Ham.pt W V (SimplexCategory.mk 1) Y from e.edge) ≫
    (show Ham.pt W V (SimplexCategory.mk 1) Y ⟶ Ham.pt W V (SimplexCategory.mk 1) Z from e'.edge)
  src_eq := ((Ham.restrict W V (SimplexCategory.δ 1)).map_comp _ _).trans
    (congrArg₂ (· ≫ ·) e.src_eq e'.src_eq)
  tgt_eq := ((Ham.restrict W V (SimplexCategory.δ 0)).map_comp _ _).trans
    (congrArg₂ (· ≫ ·) e.tgt_eq e'.tgt_eq)


/-- constant one-column hammocks to the right -/
noncomputable def ptR (W V : MorphismProperty C) [V.ContainsIdentities] {X Y : C} (f : X ⟶ Y) :
    Ham.pt W V (SimplexCategory.mk 0) X ⟶ Ham.pt W V (SimplexCategory.mk 0) Y :=
  Ham.right (A := Line.const W V _ X) (B := Line.const W V _ Y) ((Functor.const _).map f)

/-- constant one-column hammocks to the left -/
noncomputable def ptL (W V : MorphismProperty C) [V.ContainsIdentities] {X Y : C} (w : Y ⟶ X)
    (hw : W w) :
    Ham.pt W V (SimplexCategory.mk 0) X ⟶ Ham.pt W V (SimplexCategory.mk 0) Y :=
  Ham.left (A := Line.const W V _ X) (B := Line.const W V _ Y) ((Functor.const _).map w)
    (fun _ => hw)

theorem ptR_id (X : C) : ptR W V (𝟙 X) = 𝟙 _ :=
  CategoryTheory.Quotient.sound _ (Reduction.right_id (Line.const W V _ X))

theorem ptL_id (X : C) (h : W (𝟙 X)) : ptL W V (𝟙 X) h = 𝟙 _ :=
  CategoryTheory.Quotient.sound _ (Reduction.left_id (Line.const W V _ X) (fun _ => h))

theorem ptR_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ptR W V (f ≫ g) = ptR W V f ≫ ptR W V g := by
  refine Eq.trans ?_ (CategoryTheory.Quotient.sound _ (Reduction.right_comp
    (A := Line.const W V (SimplexCategory.mk 0) X) (B := Line.const W V _ Y)
    (D := Line.const W V _ Z) ((Functor.const _).map f) ((Functor.const _).map g)))
  exact congrArg (Ham.right (A := Line.const W V (SimplexCategory.mk 0) X)
    (B := Line.const W V _ Z)) ((Functor.const _).map_comp f g)

theorem line_eq (A : Line W V (SimplexCategory.mk 0)) :
    A = Line.const W V _ (A.chain.obj 0) := by
  obtain ⟨F, hF⟩ := A
  have : F = (Functor.const _).obj (F.obj 0) := by
    refine CategoryTheory.Functor.ext (fun i => ?_) ?_
    · exact congrArg F.obj (Subsingleton.elim (α := Fin 1) i 0)
    · intro i j h
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
      simp
  simp only [Line.const, Line.mk.injEq]
  exact this

theorem const_map {X Y : C}
    (f : (Line.const W V (SimplexCategory.mk 0) X).chain ⟶ (Line.const W V _ Y).chain) :
    f = (Functor.const _).map (f.app 0) := by
  apply NatTrans.ext
  funext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  rfl

theorem norm_RL {X Y : C} (A : Line W V (SimplexCategory.mk 0))
    (f : (Line.const W V _ X).chain ⟶ A.chain) (g : (Line.const W V _ Y).chain ⟶ A.chain)
    (hg : ∀ i, W (g.app i)) :
    Ham.right f ≫ Ham.left g hg = ptR W V (f.app 0) ≫ ptL W V (g.app 0) (hg 0) := by
  obtain ⟨A0, rfl⟩ : ∃ A0, A = Line.const W V _ A0 := ⟨_, line_eq A⟩
  have hf := const_map f
  have hg' := const_map g
  refine congrArg₂ (· ≫ ·) (congrArg Ham.right hf) ?_
  unfold ptL
  congr 1

theorem norm_LR {X Y : C} (A : Line W V (SimplexCategory.mk 0))
    (f : A.chain ⟶ (Line.const W V _ X).chain) (g : A.chain ⟶ (Line.const W V _ Y).chain)
    (hf : ∀ i, W (f.app i)) :
    Ham.left f hf ≫ Ham.right g = ptL W V (f.app 0) (hf 0) ≫ ptR W V (g.app 0) := by
  obtain ⟨A0, rfl⟩ : ∃ A0, A = Line.const W V _ A0 := ⟨_, line_eq A⟩
  have hf' := const_map f
  have hg' := const_map g
  refine congrArg₂ (· ≫ ·) ?_ (congrArg Ham.right hg')
  unfold ptL
  congr 1

/-- the vertical line given by a weak equivalence -/
def wLine (hWV : W ≤ V) {X Y : C} (w : X ⟶ Y) (hw : W w) : Line W V (SimplexCategory.mk 1) where
  chain := ComposableArrows.mk₁ w
  vert := by
    intro i j h
    have hij := leOfHom h
    match i, j, h, hij with
    | ⟨0, _⟩, ⟨0, _⟩, _, _ => exact V.id_mem _
    | ⟨0, _⟩, ⟨1, _⟩, _, _ => exact hWV _ hw
    | ⟨1, _⟩, ⟨1, _⟩, _, _ => exact V.id_mem _
    | ⟨1, _⟩, ⟨0, _⟩, _, hij => exact absurd hij (by simp)

/-- from the constant line at the source -/
def fromS (hWV : W ≤ V) {X Y : C} (w : X ⟶ Y) (hw : W w) :
    (Line.const W V _ X).chain ⟶ (wLine hWV w hw).chain :=
  ComposableArrows.homMk₁ (F := (Functor.const _).obj X) (G := ComposableArrows.mk₁ w) (𝟙 X) w
    (by simp; rfl)

/-- to the constant line at the target -/
def toT (hWV : W ≤ V) {X Y : C} (w : X ⟶ Y) (hw : W w) :
    (wLine hWV w hw).chain ⟶ (Line.const W V _ Y).chain :=
  ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ w) (G := (Functor.const _).obj Y) w (𝟙 Y)
    (by simp; rfl)

theorem fromS_mem [W.ContainsIdentities] (hWV : W ≤ V) {X Y : C} (w : X ⟶ Y) (hw : W w) :
    ∀ i, W ((fromS hWV w hw).app i) := by
  intro i
  match i with
  | ⟨0, _⟩ => exact W.id_mem X
  | ⟨1, _⟩ => exact hw

theorem toT_mem [W.ContainsIdentities] (hWV : W ≤ V) {X Y : C} (w : X ⟶ Y) (hw : W w) :
    ∀ i, W ((toT hWV w hw).app i) := by
  intro i
  match i with
  | ⟨0, _⟩ => exact hw
  | ⟨1, _⟩ => exact W.id_mem Y

/-- an edge of the simplicial set of hammocks -/
def mkEdge {X Y : C} {a b : Ham.pt W V (SimplexCategory.mk 0) X ⟶
      Ham.pt W V (SimplexCategory.mk 0) Y}
    (e : Ham.pt W V (SimplexCategory.mk 1) X ⟶ Ham.pt W V (SimplexCategory.mk 1) Y)
    (h1 : (Ham.restrict W V (SimplexCategory.δ 1)).map e = a)
    (h0 : (Ham.restrict W V (SimplexCategory.δ 0)).map e = b) :
    SSet.Edge (X := Ham.space W V X Y) a b where
  edge := e
  src_eq := h1
  tgt_eq := h0

/-- the hammock from the identity to `w w⁻¹` -/
noncomputable def edgeRL [W.ContainsIdentities] (hWV : W ≤ V) {X Y : C} (w : X ⟶ Y) (hw : W w) :
    SSet.Edge (X := Ham.space W V X X) (𝟙 (Ham.pt W V (SimplexCategory.mk 0) X))
      (ptR W V w ≫ ptL W V w hw) :=
  mkEdge (Ham.right (A := Line.const W V _ X) (fromS hWV w hw) ≫
    Ham.left (B := Line.const W V _ X) (fromS hWV w hw) (fromS_mem hWV w hw))
  (by
    refine ((Ham.restrict W V (SimplexCategory.δ 1)).map_comp _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (restrict_right _ _) (restrict_left _ _ _)).trans ?_
    refine (norm_RL (X := X) (Y := X) _ _ _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (ptR_id X) (ptL_id X (W.id_mem X))).trans ?_
    exact Category.comp_id _)
  (by
    refine ((Ham.restrict W V (SimplexCategory.δ 0)).map_comp _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (restrict_right _ _) (restrict_left _ _ _)).trans ?_
    exact norm_RL (X := X) (Y := X) _ _ _ _)

/-- the hammock from `w⁻¹ w` to the identity -/
noncomputable def edgeLR [W.ContainsIdentities] (hWV : W ≤ V) {X Y : C} (w : X ⟶ Y) (hw : W w) :
    SSet.Edge (X := Ham.space W V Y Y) (ptL W V w hw ≫ ptR W V w)
      (𝟙 (Ham.pt W V (SimplexCategory.mk 0) Y)) :=
  mkEdge (Ham.left (A := Line.const W V _ Y) (toT hWV w hw) (toT_mem hWV w hw) ≫
    Ham.right (B := Line.const W V _ Y) (toT hWV w hw))
  (by
    refine ((Ham.restrict W V (SimplexCategory.δ 1)).map_comp _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (restrict_left _ _ _) (restrict_right _ _)).trans ?_
    exact norm_LR (X := Y) (Y := Y) _ _ _ _)
  (by
    refine ((Ham.restrict W V (SimplexCategory.δ 0)).map_comp _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (restrict_left _ _ _) (restrict_right _ _)).trans ?_
    refine (norm_LR (X := Y) (Y := Y) _ _ _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (ptL_id Y (W.id_mem Y)) (ptR_id Y)).trans ?_
    exact Category.comp_id _)

/-- objects of the homotopy category of the hammock localization -/
structure HoObj (W V : MorphismProperty C) where
  /-- the underlying object -/
  of : C

/-- the component of a vertex -/
noncomputable def cl {X Y : C} (h : Ham.pt W V (SimplexCategory.mk 0) X ⟶
    Ham.pt W V (SimplexCategory.mk 0) Y) : SSet.π₀ (Ham.space W V X Y) :=
  SSet.π₀.mk (X := Ham.space W V X Y) h

theorem cl_sound {X Y : C} {a b : Ham.pt W V (SimplexCategory.mk 0) X ⟶
      Ham.pt W V (SimplexCategory.mk 0) Y}
    (e : SSet.Edge (X := Ham.space W V X Y) a b) : cl a = cl b :=
  SSet.π₀.sound e

/-- the identity edge -/
noncomputable def idEdge {X Y : C} (a : Ham.pt W V (SimplexCategory.mk 0) X ⟶
      Ham.pt W V (SimplexCategory.mk 0) Y) : SSet.Edge (X := Ham.space W V X Y) a a :=
  SSet.Edge.id (X := Ham.space W V X Y) a

/-- composition of components -/
noncomputable def clComp {X Y Z : C} (a : SSet.π₀ (Ham.space W V X Y))
    (b : SSet.π₀ (Ham.space W V Y Z)) : SSet.π₀ (Ham.space W V X Z) :=
  SSet.π₀.lift (X := Ham.space W V X Y) (fun a => SSet.π₀.lift (X := Ham.space W V Y Z)
    (fun b => cl ((show Ham.pt W V (SimplexCategory.mk 0) X ⟶ Ham.pt W V _ Y from a) ≫
      (show Ham.pt W V (SimplexCategory.mk 0) Y ⟶ Ham.pt W V _ Z from b)))
    (fun _ _ e => cl_sound (mulEdge (idEdge _) e)) b)
    (fun a a' e => by
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
      exact cl_sound (mulEdge e (idEdge _))) a

theorem clComp_mk {X Y Z : C} (a : Ham.pt W V (SimplexCategory.mk 0) X ⟶
      Ham.pt W V (SimplexCategory.mk 0) Y) (b : Ham.pt W V (SimplexCategory.mk 0) Y ⟶
      Ham.pt W V (SimplexCategory.mk 0) Z) : clComp (cl a) (cl b) = cl (a ≫ b) := rfl

noncomputable instance : Category (HoObj W V) where
  Hom X Y := SSet.π₀ (Ham.space W V X.of Y.of)
  id X := cl (𝟙 _)
  comp a b := clComp a b
  id_comp a := by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    exact congrArg cl (Category.id_comp (X := Ham.pt W V _ _) (Y := Ham.pt W V _ _) a)
  comp_id a := by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    exact congrArg cl (Category.comp_id (X := Ham.pt W V _ _) (Y := Ham.pt W V _ _) a)
  assoc a b c := by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    exact congrArg cl (Category.assoc (W := Ham.pt W V _ _) (X := Ham.pt W V _ _)
      (Y := Ham.pt W V _ _) (Z := Ham.pt W V _ _) a b c)

/-- the functor from `C` to the homotopy category -/
noncomputable def J (W V : MorphismProperty C) [V.ContainsIdentities] : C ⥤ HoObj W V where
  obj X := ⟨X⟩
  map f := cl (ptR W V f)
  map_id X := congrArg cl (ptR_id X)
  map_comp f g := congrArg cl (ptR_comp f g)

/-- weak equivalences become isomorphisms -/
noncomputable def jIso [W.ContainsIdentities] (hWV : W ≤ V) {X Y : C} (w : X ⟶ Y) (hw : W w) :
    (J W V).obj X ≅ (J W V).obj Y where
  hom := (J W V).map w
  inv := cl (ptL W V w hw)
  hom_inv_id := (cl_sound (edgeRL hWV w hw)).symm
  inv_hom_id := cl_sound (edgeLR hWV w hw)

theorem J_inv [W.ContainsIdentities] (hWV : W ≤ V) : W.IsInvertedBy (J W V) :=
  fun _ _ w hw => (jIso hWV w hw).isIso_hom

/-- the induced functor on the localization -/
noncomputable def JL [W.ContainsIdentities] (hWV : W ≤ V) : W.Localization ⥤ HoObj W V :=
  Localization.Construction.lift (J W V) (J_inv hWV)

theorem JL_map [W.ContainsIdentities] (hWV : W ≤ V) {X Y : C} (f : X ⟶ Y) :
    (JL hWV).map (W.Q.map f) = (J W V).map f := by
  have := Functor.congr_hom (Localization.Construction.fac (J W V) (J_inv hWV)) f
  exact this.trans ((Category.id_comp _).trans (Category.comp_id _))

theorem JL_inv [W.ContainsIdentities] (hWV : W ≤ V) {X Y : C} (w : X ⟶ Y) (hw : W w) :
    (JL hWV).map (Localization.Construction.wIso w hw).inv = cl (ptL W V w hw) := by
  have h : (JL hWV).mapIso (Localization.Construction.wIso w hw) = jIso hWV w hw :=
    Iso.ext (JL_map hWV w)
  exact congrArg Iso.inv h

theorem JL_val [W.ContainsIdentities] (hWV : W ≤ V) {X : C} {A : Line W V (SimplexCategory.mk 0)}
    (p : Quiver.Path (Line.const W V _ X) A) :
    ∀ (Y : C) (h : A = Line.const W V _ Y),
      (JL hWV).map (Ham.val (X := X) (Y := Y)
        ((CategoryTheory.Quotient.functor (Reduction W V _)).map
          (X := (Paths.of (Line W V _)).obj _) (Y := (Paths.of (Line W V _)).obj _) (h ▸ p))) =
      cl ((CategoryTheory.Quotient.functor (Reduction W V _)).map
          (X := (Paths.of (Line W V _)).obj _) (Y := (Paths.of (Line W V _)).obj _) (h ▸ p)) := by
  induction p with
  | nil =>
    intro Y h
    have hXY : X = Y := congrArg (fun A : Line W V _ => A.chain.obj 0) h
    subst hXY
    exact (JL hWV).map_id _
  | @cons B D p c ih =>
    intro Y h
    subst h
    obtain ⟨Z, rfl⟩ : ∃ Z, B = Line.const W V _ Z := ⟨_, line_eq B⟩
    have ih := ih Z rfl
    have step : (JL hWV).map (Ham.val (X := Z) (Y := Y)
        ((CategoryTheory.Quotient.functor (Reduction W V _)).map
          ((Paths.of (Line W V _)).map c))) =
        cl ((CategoryTheory.Quotient.functor (Reduction W V _)).map
          ((Paths.of (Line W V _)).map c)) := by
      rcases c with (f | ⟨w, hw⟩)
      · obtain ⟨f0, rfl⟩ : ∃ f0, f = (Functor.const _).map f0 := ⟨_, const_map f⟩
        exact (congrArg (JL hWV).map (value_right _)).trans (JL_map hWV f0)
      · obtain ⟨f0, rfl⟩ : ∃ f0, w = (Functor.const _).map f0 := ⟨_, const_map w⟩
        exact (congrArg (JL hWV).map (value_left _ _)).trans (JL_inv hWV f0 (hw 0))
    exact (((value W V) ⋙ JL hWV).map_comp
      ((CategoryTheory.Quotient.functor (Reduction W V _)).map
        (X := (Paths.of (Line W V _)).obj _) (Y := (Paths.of (Line W V _)).obj _) p)
      ((CategoryTheory.Quotient.functor (Reduction W V _)).map
          ((Paths.of (Line W V _)).map c))).trans (congrArg₂ (· ≫ ·) ih step)

theorem JL_val' [W.ContainsIdentities] (hWV : W ≤ V) {X Y : C}
    (a : Ham.pt W V (SimplexCategory.mk 0) X ⟶ Ham.pt W V (SimplexCategory.mk 0) Y) :
    (JL hWV).map (Ham.val a) = cl a := by
  obtain ⟨p, hp⟩ := (CategoryTheory.Quotient.functor (Reduction W V _)).map_surjective a
  rw [← hp]
  exact JL_val hWV p Y rfl

theorem cl_eq_iff [W.ContainsIdentities] (hWV : W ≤ V) {X Y : C}
    (a b : Ham.pt W V (SimplexCategory.mk 0) X ⟶ Ham.pt W V (SimplexCategory.mk 0) Y) :
    cl a = cl b ↔ Ham.val a = Ham.val b := by
  constructor
  · intro h
    exact congrArg (SSet.π₀.lift (X := Ham.space W V X Y)
      (fun a => Ham.val (W := W) (V := V) (X := X) (Y := Y) a) (fun _ _ e => val_edge e)) h
  · intro h
    rw [← JL_val' hWV a, ← JL_val' hWV b, h]

theorem val_surj {X Y : C} (φ : W.Q.obj X ⟶ W.Q.obj Y) :
    ∃ a : Ham.pt W V (SimplexCategory.mk 0) X ⟶ Ham.pt W V (SimplexCategory.mk 0) Y,
      Ham.val a = φ := by
  let P : MorphismProperty W.Localization := fun X Y φ =>
    ∃ a : Ham.pt W V (SimplexCategory.mk 0) X.as.obj ⟶ Ham.pt W V (SimplexCategory.mk 0) Y.as.obj,
      Ham.val a = φ
  have : P.IsStableUnderComposition := ⟨by
    rintro X Y Z f g ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a ≫ b, (value W V).map_comp a b⟩⟩
  have h : P = ⊤ := Localization.Construction.morphismProperty_eq_top P
    (fun X Y f => ⟨ptR W V f, value_right _⟩) (fun X Y w hw => ⟨ptL W V w hw, value_left _ _⟩)
  have h' : P φ := by rw [h]; trivial
  exact h'

end Spaces

end OMA.P_mo_351366_c2

namespace OMA.P_mo_351366_c2

open CategoryTheory MonoidalCategory Opposite OMA.S_mo_351366_c2

universe v u

section Three

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

/-- hammock maps of 3-arrow zigzags over a map `g` of the right ends -/
def Over' {X Y Y' : C} (g : Y ⟶ Y') (z : Zig W X Y) (z' : Zig W X Y') : Prop :=
  ∃ (a : z.A ⟶ z'.A) (b : z.B ⟶ z'.B), a ≫ z'.u = z.u ∧ z.f ≫ b = a ≫ z'.f ∧ z.v ≫ b = g ≫ z'.v

theorem over_id {X Y : C} (z z' : Zig W X Y) : Over' (𝟙 Y) z z' ↔ Nonempty (ZigMap z z') := by
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    exact ⟨⟨a, b, h1, h2, by simpa using h3⟩⟩
  · rintro ⟨⟨a, b, h1, h2, h3⟩⟩
    exact ⟨a, b, h1, h2, by simpa using h3⟩

theorem over_comp {X Y Y' Y'' : C} {g : Y ⟶ Y'} {g' : Y' ⟶ Y''} {z : Zig W X Y}
    {z' : Zig W X Y'} {z'' : Zig W X Y''} (h : Over' g z z') (h' : Over' g' z' z'') :
    Over' (g ≫ g') z z'' := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  obtain ⟨a', b', h1', h2', h3'⟩ := h'
  refine ⟨a ≫ a', b ≫ b', by simp [h1, h1'], ?_, ?_⟩
  · rw [← Category.assoc, h2, Category.assoc, h2', Category.assoc]
  · rw [← Category.assoc, h3, Category.assoc, h3', Category.assoc]

theorem zig_two_of_three [W.HasTwoOutOfThreeProperty] {X Y : C} {z z' : Zig W X Y}
    (m : ZigMap z z') : W m.a ∧ W m.b := by
  constructor
  · exact W.of_postcomp _ _ z'.hu (by rw [m.comm_u]; exact z.hu)
  · exact W.of_precomp _ _ z.hv (by rw [m.comm_v]; exact z'.hv)

variable [W.IsMultiplicative] (T : ThreeArrowCalculus W)

/-- replace the last arrow by an arrow in `U` -/
def tilde {X Y : C} (z : Zig W X Y) : Zig W X Y where
  A := T.pull z.f (T.facV z.v z.hv) (T.facV_mem _ _)
  B := T.fac z.v z.hv
  u := T.pullV z.f (T.facV z.v z.hv) (T.facV_mem _ _) ≫ z.u
  f := T.pullF z.f (T.facV z.v z.hv) (T.facV_mem _ _)
  v := T.facU z.v z.hv
  hu := W.comp_mem _ _ (T.V_le _ (T.pullV_mem _ _ _)) z.hu
  hv := T.U_le _ (T.facU_mem _ _)

theorem tilde_to {X Y : C} (z : Zig W X Y) : Over' (𝟙 Y) (tilde T z) z :=
  ⟨T.pullV z.f (T.facV z.v z.hv) (T.facV_mem _ _), T.facV z.v z.hv, rfl,
    (T.pull_comm _ _ _).symm, by rw [Category.id_comp]; exact T.fac_comp _ _⟩

theorem tilde_over {X Y Y' : C} {g : Y ⟶ Y'} {z : Zig W X Y} {z' : Zig W X Y'}
    (h : Over' g z z') : Over' g (tilde T z) (tilde T z') := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  refine ⟨T.pullMap (T.facV_mem _ _) (T.facV_mem _ _) a (T.facMap z.hv z'.hv g b h3) b h2
    (T.facV_map _ _ _ _ _).symm, T.facMap z.hv z'.hv g b h3, ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ z'.u) (T.pullV_map _ _ _ _ _ _ _)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1)
  · exact (T.pullF_map _ _ _ _ _ _ _).symm
  · exact T.facU_map _ _ _ _ _

/-- push a 3-arrow zigzag along a map of the right end -/
def hat {X Y Y' : C} (g : Y ⟶ Y') (z : Zig W X Y) : Zig W X Y' where
  A := (tilde T z).A
  B := T.push (T.facU z.v z.hv) g (T.facU_mem _ _)
  u := (tilde T z).u
  f := (tilde T z).f ≫ T.pushF (T.facU z.v z.hv) g (T.facU_mem _ _)
  v := T.pushU (T.facU z.v z.hv) g (T.facU_mem _ _)
  hu := (tilde T z).hu
  hv := T.U_le _ (T.pushU_mem _ _ _)

theorem tilde_hat {X Y Y' : C} (g : Y ⟶ Y') (z : Zig W X Y) : Over' g (tilde T z) (hat T g z) :=
  ⟨𝟙 _, T.pushF (T.facU z.v z.hv) g (T.facU_mem _ _), Category.id_comp _,
    (Category.id_comp _).symm, T.push_comm _ _ _⟩

theorem hat_over {X Y Y' Z Z' : C} {g : Y ⟶ Y'} {z : Zig W X Y} {z' : Zig W X Y'}
    (h : Over' g z z') (k : Y ⟶ Z) (k' : Y' ⟶ Z') (l : Z ⟶ Z') (sq : k ≫ l = g ≫ k') :
    Over' l (hat T k z) (hat T k' z') := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  refine ⟨T.pullMap (T.facV_mem _ _) (T.facV_mem _ _) a (T.facMap z.hv z'.hv g b h3) b h2
    (T.facV_map _ _ _ _ _).symm,
    T.pushMap (T.facU_mem _ _) (T.facU_mem _ _) g (T.facMap z.hv z'.hv g b h3) l
      (T.facU_map _ _ _ _ _) sq, ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ z'.u) (T.pullV_map _ _ _ _ _ _ _)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1)
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (T.pushF_map _ _ _ _ _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ T.pushF (T.facU z'.v z'.hv) k' (T.facU_mem _ _))
      (T.pullF_map (T.facV_mem _ _) (T.facV_mem _ _) a (T.facMap z.hv z'.hv g b h3) b h2
        (T.facV_map _ _ _ _ _).symm).symm).trans ?_
    exact Category.assoc _ _ _
  · exact T.pushU_map _ _ _ _ _ _ _

variable (W) in
/-- classes of 3-arrow zigzags -/
abbrev Cl (X Y : C) := Quot (fun z z' : Zig W X Y => Over' (𝟙 Y) z z')

theorem hat_eq {X Y Y' : C} {g : Y ⟶ Y'} {z : Zig W X Y} {z' : Zig W X Y'}
    (h : Over' g z z') : (Quot.mk _ (hat T g z) : Cl W X Y') = Quot.mk _ z' := by
  have h1 : Over' (𝟙 Y') (hat T g z) (hat T (𝟙 Y') z') := hat_over T h g (𝟙 _) (𝟙 _) rfl
  have h2 : Over' (𝟙 Y') (tilde T z') (hat T (𝟙 Y') z') := tilde_hat T (𝟙 _) z'
  exact (Quot.sound h1).trans ((Quot.sound h2).symm.trans (Quot.sound (tilde_to T z')))

/-- the functor of classes of zigzags -/
def G (X : C) : C ⥤ Type (max u v) where
  obj Y := Cl W X Y
  map {Y Y'} g := ↾(Quot.lift (fun z => (Quot.mk _ (hat T g z) : Cl W X Y'))
    (fun z z' h => Quot.sound (hat_over T h g g (𝟙 _) (by simp))))
  map_id Y := by
    ext c
    obtain ⟨z, rfl⟩ := Quot.exists_rep c
    exact hat_eq T (g := 𝟙 Y) (z := z) (z' := z) ⟨𝟙 _, 𝟙 _, by simp, by simp, by simp⟩
  map_comp {Y Y' Y''} g g' := by
    ext c
    obtain ⟨z, rfl⟩ := Quot.exists_rep c
    have h1 : Over' (𝟙 Y'') (hat T (g ≫ g') (tilde T (tilde T z))) (hat T (g ≫ g') (tilde T z)) :=
      hat_over T (tilde_to T (tilde T z)) _ _ _ (by simp)
    have h2 : Over' (𝟙 Y'') (hat T (g ≫ g') (tilde T z)) (hat T (g ≫ g') z) :=
      hat_over T (tilde_to T z) _ _ _ (by simp)
    have h3 : Over' (g ≫ g') (tilde T (tilde T z)) (hat T g' (hat T g z)) :=
      over_comp (tilde_over T (tilde_hat T g z)) (tilde_hat T g' _)
    exact (Quot.sound h2).symm.trans ((Quot.sound h1).symm.trans (hat_eq T h3))

theorem G_map {X Y Y' : C} {g : Y ⟶ Y'} {z : Zig W X Y} {z' : Zig W X Y'} (h : Over' g z z') :
    (G T X).map g (Quot.mk _ z : Cl W X Y) = (Quot.mk _ z' : Cl W X Y') :=
  hat_eq T h

/-- precompose the last arrow with a weak equivalence -/
def back {X Y Y' : C} (w : Y ⟶ Y') (hw : W w) (z : Zig W X Y') : Zig W X Y where
  A := z.A
  B := z.B
  u := z.u
  f := z.f
  v := w ≫ z.v
  hu := z.hu
  hv := W.comp_mem _ _ hw z.hv

theorem back_to {X Y Y' : C} (w : Y ⟶ Y') (hw : W w) (z : Zig W X Y') :
    Over' w (back w hw z) z :=
  ⟨𝟙 _, 𝟙 _, Category.id_comp _, (Category.comp_id _).trans (Category.id_comp _).symm,
    Category.comp_id _⟩

theorem back_over {X Y Y' : C} (w : Y ⟶ Y') (hw : W w) {z : Zig W X Y} {z' : Zig W X Y'}
    (h : Over' w z z') : Over' (𝟙 Y) z (back w hw z') := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  exact ⟨a, b, h1, h2, h3.trans (Category.id_comp _).symm⟩

/-- weak equivalences act by bijections -/
def gIso (X : C) {Y Y' : C} (w : Y ⟶ Y') (hw : W w) : (G T X).obj Y ≅ (G T X).obj Y' where
  hom := (G T X).map w
  inv := ↾(Quot.lift (fun z => (Quot.mk _ (back w hw z) : Cl W X Y))
    (fun z z' h => Quot.sound (back_over w hw (by
      have := over_comp (back_to w hw z) h
      rwa [Category.comp_id] at this))))
  hom_inv_id := by
    ext c
    obtain ⟨z, rfl⟩ := Quot.exists_rep c
    exact (Quot.sound (back_over w hw (tilde_hat T w z))).symm.trans (Quot.sound (tilde_to T z))
  inv_hom_id := by
    ext c
    obtain ⟨z, rfl⟩ := Quot.exists_rep c
    exact G_map T (back_to w hw z)

theorem G_inv (X : C) : W.IsInvertedBy (G T X) := fun _ _ w hw => (gIso T X w hw).isIso_hom

/-- the induced functor on the localization -/
noncomputable def Loca (X : C) : W.Localization ⥤ Type (max u v) :=
  Localization.Construction.lift (G T X) (G_inv T X)

theorem Loca_map (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    (Loca T X).map (W.Q.map f) = (G T X).map f := by
  have := Functor.congr_hom (Localization.Construction.fac (G T X) (G_inv T X)) f
  exact this.trans ((Category.id_comp _).trans (Category.comp_id _))

theorem Loca_inv (X : C) {Y Y' : C} (w : Y ⟶ Y') (hw : W w) :
    (Loca T X).map (Localization.Construction.wIso w hw).inv = (gIso T X w hw).inv := by
  have h : (Loca T X).mapIso (Localization.Construction.wIso w hw) = gIso T X w hw :=
    Iso.ext (Loca_map T X w)
  exact congrArg Iso.inv h

theorem gIso_inv_apply (X : C) {Y Y' : C} (w : Y ⟶ Y') (hw : W w) {z : Zig W X Y}
    {z' : Zig W X Y'} (h : Over' w z z') :
    (gIso T X w hw).inv (Quot.mk _ z' : Cl W X Y') = (Quot.mk _ z : Cl W X Y) :=
  (Quot.sound (back_over w hw h)).symm

/-- the value of a 3-arrow zigzag -/
noncomputable def zval {X Y : C} (z : Zig W X Y) : W.Q.obj X ⟶ W.Q.obj Y :=
  (Localization.Construction.wIso z.u z.hu).inv ≫ W.Q.map z.f ≫
    (Localization.Construction.wIso z.v z.hv).inv

/-- the identity zigzag -/
def zid (X : C) : Zig W X X := ⟨X, X, 𝟙 X, 𝟙 X, 𝟙 X, W.id_mem X, W.id_mem X⟩

theorem Loca_zval {X Y : C} (z : Zig W X Y) :
    (Loca T X).map (zval z) (Quot.mk _ (zid X) : Cl W X X) = (Quot.mk _ z : Cl W X Y) := by
  let z1 : Zig W X z.A := ⟨z.A, z.A, z.u, 𝟙 _, 𝟙 _, z.hu, W.id_mem _⟩
  let z2 : Zig W X z.B := ⟨z.A, z.B, z.u, z.f, 𝟙 _, z.hu, W.id_mem _⟩
  have e1 : Over' z.u z1 (zid X) := ⟨z.u, z.u, by simp [z1, zid], by simp [z1, zid],
    by simp [z1, zid]⟩
  have e2 : Over' z.f z1 z2 := ⟨𝟙 _, z.f, by simp [z1, z2], by simp [z1, z2], by simp [z1, z2]⟩
  have e3 : Over' z.v z z2 := ⟨𝟙 _, 𝟙 _, by simp [z2], by simp [z2], by simp [z2]⟩
  have h := ((Loca T X).map_comp (Localization.Construction.wIso z.u z.hu).inv
    (W.Q.map z.f ≫ (Localization.Construction.wIso z.v z.hv).inv)).trans
    (congrArg₂ (· ≫ ·) (Loca_inv T X z.u z.hu) (((Loca T X).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (Loca_map T X z.f) (Loca_inv T X z.v z.hv))))
  refine (ConcreteCategory.congr_hom h _).trans ?_
  change (gIso T X z.v z.hv).inv ((G T X).map z.f ((gIso T X z.u z.hu).inv (Quot.mk _ (zid X)))) = _
  erw [gIso_inv_apply T X z.u z.hu e1, G_map T e2, gIso_inv_apply T X z.v z.hv e3]

omit [W.IsMultiplicative] in
theorem zval_over {X Y Y' : C} {g : Y ⟶ Y'} {z : Zig W X Y} {z' : Zig W X Y'} (h : Over' g z z') :
    zval z ≫ W.Q.map g = zval z' := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have hu : ∀ {P R : C} (w : P ⟶ R) (hw : W w),
      (Localization.Construction.wIso w hw).hom = W.Q.map w := fun _ _ => rfl
  unfold zval
  rw [← cancel_epi (Localization.Construction.wIso z.u z.hu).hom,
    ← cancel_mono (Localization.Construction.wIso z'.v z'.hv).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hu, hu, ← W.Q.map_comp g, ← h3, ← h1, W.Q.map_comp, W.Q.map_comp,
    ← hu z.v z.hv, ← hu z'.u z'.hu]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [← W.Q.map_comp, ← W.Q.map_comp, h2]

theorem zval_surj (T : ThreeArrowCalculus W) {X Y : C} (φ : W.Q.obj X ⟶ W.Q.obj Y) :
    ∃ z : Zig W X Y, zval z = φ := by
  let P : MorphismProperty W.Localization := fun Y Y' φ =>
    ∀ z : Zig W X Y.as.obj, ∃ z' : Zig W X Y'.as.obj, zval z' = zval z ≫ φ
  have : P.IsStableUnderComposition := ⟨by
    intro Y Y' Y'' f g hf hg z
    obtain ⟨z', hz'⟩ := hf z
    obtain ⟨z'', hz''⟩ := hg z'
    exact ⟨z'', hz''.trans ((congrArg (· ≫ g) hz').trans (Category.assoc _ _ _))⟩⟩
  have h : P = ⊤ := Localization.Construction.morphismProperty_eq_top P
    (fun Y Y' f z => ⟨hat T f z, by
      have e1 := zval_over (tilde_hat T f z)
      have e2 := zval_over (tilde_to T z)
      rw [W.Q.map_id, Category.comp_id] at e2
      exact e1.symm.trans (congrArg (· ≫ W.Q.map f) e2)⟩)
    (fun Y Y' w hw z => ⟨back w hw z, by
      refine (Iso.eq_comp_inv _).2 ?_
      exact zval_over (back_to w hw z)⟩)
  have h' : P φ := by rw [h]; trivial
  obtain ⟨z, hz⟩ := h' (zid X)
  refine ⟨z, hz.trans ?_⟩
  have : zval (W := W) (zid X) = 𝟙 _ := by
    have := zval_over (W := W) (g := 𝟙 X) (z := zid X) (z' := zid X)
      ⟨𝟙 _, 𝟙 _, by simp, by simp, by simp⟩
    have hi : (Localization.Construction.wIso (𝟙 X) (W.id_mem X)) = Iso.refl (W.Q.obj X) :=
      Iso.ext (W.Q.map_id X)
    change (Localization.Construction.wIso (𝟙 X) (W.id_mem X)).inv ≫ W.Q.map (𝟙 X) ≫
      (Localization.Construction.wIso (𝟙 X) (W.id_mem X)).inv = _
    rw [hi, W.Q.map_id]
    simp
  exact (congrArg (· ≫ φ) this).trans (Category.id_comp _)

theorem zval_eq_iff (T : ThreeArrowCalculus W) {X Y : C} (z z' : Zig W X Y) :
    zval z = zval z' ↔ Relation.EqvGen (fun z z' : Zig W X Y => Nonempty (ZigMap z z')) z z' := by
  constructor
  · intro h
    have h1 : (Quot.mk _ z : Cl W X Y) = Quot.mk _ z' := by
      rw [← Loca_zval T z, ← Loca_zval T z', h]
    have h2 := Quot.eqvGen_exact h1
    exact Relation.EqvGen.mono (fun a b hab => (over_id a b).1 hab) _ _ h2
  · intro h
    induction h with
    | rel a b hab =>
      have := zval_over ((over_id a b).2 hab)
      rwa [W.Q.map_id, Category.comp_id] at this
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

omit [W.IsMultiplicative] in
theorem val_ham {V : MorphismProperty C} [V.ContainsIdentities] {X Y : C} (z : Zig W X Y) :
    Ham.val (z.ham V) = zval z := by
  refine ((value W V).map_comp _ _).trans (congrArg₂ (· ≫ ·) (value_left _ _) ?_)
  exact ((value W V).map_comp _ _).trans (congrArg₂ (· ≫ ·) (value_right _) (value_left _ _))

end Three

section Comparison

variable {C : Type u} [Category.{v} C] {W V : MorphismProperty C}

theorem relax_value : Ham.relax W V (SimplexCategory.mk 0) ⋙ value W ⊤ = value W V := by
  refine CategoryTheory.Quotient.lift_unique' _ _ _ (Paths.ext_functor ?_ ?_)
  · rfl
  rintro A B (f | ⟨w, hw⟩)
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (value W ⊤).map (Category.id_comp (Ham.right
      (A := A.relax) (B := B.relax) f))).trans
      ((value_right (A := A.relax) (B := B.relax) f).trans (value_right (V := V) f).symm)
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (value W ⊤).map (Category.id_comp (Ham.left
      (A := A.relax) (B := B.relax) w hw))).trans
      ((value_left (A := A.relax) (B := B.relax) w hw).trans (value_left (V := V) w hw).symm)

theorem val_relax [V.ContainsIdentities] {X Y : C}
    (a : Ham.pt W V (SimplexCategory.mk 0) X ⟶ Ham.pt W V (SimplexCategory.mk 0) Y) :
    Ham.val (W := W) (V := ⊤) (X := X) (Y := Y)
      ((Ham.relax W V (SimplexCategory.mk 0)).map a) = Ham.val a := by
  refine (Functor.congr_hom relax_value a).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

end Comparison

end OMA.P_mo_351366_c2

open CategoryTheory OMA.S_mo_351366_c2 OMA.P_mo_351366_c2

theorem OMA.solution : type_of% @OMA.S_mo_351366_c2.main := by
  intro C _ W _
  have hT : W ≤ (⊤ : MorphismProperty C) := fun _ _ _ _ => trivial
  refine ⟨?_, ?_, fun _ _ _ _ _ m => zig_two_of_three m, ?_⟩
  · intro X Y
    constructor
    · intro c d h
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective d
      have h' := (cl_eq_iff (W := W) (V := ⊤) hT (X := X.of) (Y := Y.of)
        ((Ham.relax W W _).map a) ((Ham.relax W W _).map b)).1 h
      exact (cl_eq_iff (W := W) (V := W) le_rfl (X := X.of) (Y := Y.of) a b).2
        ((val_relax a).symm.trans (h'.trans (val_relax b)))
    · intro d
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective d
      obtain ⟨a, ha⟩ := val_surj (W := W) (V := W) (X := X.of) (Y := Y.of)
        (Ham.val (W := W) (V := ⊤) (X := X.of) (Y := Y.of) b)
      refine ⟨SSet.π₀.mk a, ?_⟩
      exact (cl_eq_iff (W := W) (V := ⊤) hT (X := X.of) (Y := Y.of)
        ((Ham.relax W W _).map a) b).2 ((val_relax a).trans ha)
  · intro V _ hWV X Y
    exact ⟨fun a b => cl_eq_iff hWV (X := X.of) (Y := Y.of) a b, fun φ => val_surj φ⟩
  · rintro ⟨T⟩ X Y V _ hWV
    refine ⟨fun z z' => ?_, fun c => ?_⟩
    · refine (cl_eq_iff hWV (z.ham V) (z'.ham V)).trans ?_
      rw [val_ham, val_ham]
      exact zval_eq_iff T z z'
    · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨z, hz⟩ := zval_surj T (Ham.val (W := W) (V := V) (X := X) (Y := Y) a)
      refine ⟨z, (cl_eq_iff hWV (X := X) (Y := Y) (z.ham V) a).2 ?_⟩
      rw [val_ham, hz]
