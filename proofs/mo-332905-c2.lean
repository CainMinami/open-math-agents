import OMAStatements.S_mo_332905_c2
import Mathlib

/-!
Proof of mo-332905-c2. Source of the counterexample: Sam Gunningham, comments of
https://mathoverflow.net/questions/332905 (the derived coinvariants of the sign representation of the
group of order 2 vanish in characteristic not 2).

Sketch. Let F be the sign representation on K in degree 0, seen in Fun(BG, A). The nontrivial
element of G is central, so it gives a natural automorphism of F, equal to -1, and it acts as the
identity on constant diagrams. By naturality every map α from F to a constant diagram satisfies
α ∘ (-1) = α. The localization A inherits a sum functor and codiagonals from complexes (two
applications of its universal property), which makes the two inclusions of F in F ⊕ F jointly epic;
so α ∘ 2 = α ∘ 0, and α = α ∘ 0 because 2 is invertible. Applied to the unit F → const (colim F)
this shows that colim sends the map F → 0 to an equivalence. But F → 0 is not an equivalence,
since the functor H⁰ descends to A.
-/

namespace C2H

open CategoryTheory SSet Simplicial MonoidalCategory OMA.S_mo_332905_c2
universe w v

def vx {K L : SSet.{w}} (f : K ⟶ L) : (Functor.functorHom K L) _⦋0⦌ := Functor.HomObj.ofNatTrans f
abbrev Edg {K L : SSet.{w}} (f g : K ⟶ L) := SSet.Edge (X := Functor.functorHom K L) (vx f) (vx g)

def cell {A B : QCat.{w}} {f g : Func A B} (e : Edg f.sset g.sset) :
   f ⟶ g := CatEnrichedOrdinary.Hom.mk (C := QCat.{w}) (X := A) (Y := B) (SSet.Truncated.HomotopyCategory.homMk e)

theorem cell_id {A B : QCat.{w}} (f : Func A B) :
   cell (SSet.Edge.id (X := Functor.functorHom A.obj B.obj) (vx f.sset)) = 𝟙 f := by
  refine CatEnrichedOrdinary.Hom.ext (C := QCat.{w}) _ _ ?_
  exact SSet.Truncated.HomotopyCategory.homMk_id _

theorem cell_comp {A B : QCat.{w}} {f g h : Func A B} {e : Edg f.sset g.sset}
  {e' : Edg g.sset h.sset}
  {e'' : Edg f.sset h.sset} (s : SSet.Edge.CompStruct e e' e'') :
   cell e ≫ cell e' = cell e'' := by
  refine CatEnrichedOrdinary.Hom.ext (C := QCat.{w}) _ _ ?_
  exact SSet.Truncated.HomotopyCategory.homMk_comp_homMk s

/-- composition in sHom -/
def cmpS (A B C : SSet.{w}) : Functor.functorHom A B ⊗ Functor.functorHom B C ⟶ Functor.functorHom A C :=
  eComp SSet.{w} A B C

theorem cmpS_vx {A B C : SSet.{w}} (f : A ⟶ B) (g : B ⟶ C) :
  (cmpS A B C).app _ (vx f, vx g) = vx (f ≫ g) := rfl

def Edg.hcomp {A B C : SSet.{w}} {f f' : A ⟶ B} {g g' : B ⟶ C} (e : Edg f f') (e' : Edg g g') :
  Edg (f ≫ g) (f' ≫ g') :=
  (Truncated.Edge.map (Truncated.Edge.tensor e e')
      ((truncation 2).map (cmpS A B C)))

theorem cell_hComp {A B C : QCat.{w}} {f f' : Func A B} {g g' : Func B C}
  (e : Edg f.sset f'.sset)
  (e' : Edg g.sset g'.sset) :
  CatEnrichedOrdinary.hComp (C := QCat.{w}) (a := A) (b := B) (c := C) (cell e) (cell e') = 
   cell (A := A) (B := C) (f := f ≫ g) (g := f' ≫ g') (e.hcomp e') := by
  refine CatEnrichedOrdinary.Hom.ext (C := QCat.{w}) _ _ ?_
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  exact (congrArg (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (cmpS A.obj B.obj C.obj))).map 
    (SSet.Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk e e') :)

theorem cell_wl {A B C : QCat.{w}} {f : Func A B} {g g' : Func B C}
  (e' : Edg g.sset g'.sset) :
  Bicategory.whiskerLeft f (cell e') = 
   cell (A := A) (B := C) (f := f ≫ g) (g := f ≫ g') (Edg.hcomp (SSet.Edge.id (X := Functor.functorHom A.obj B.obj) (vx f.sset)) e') :=
  (congrArg (fun z => CatEnrichedOrdinary.hComp (C := QCat.{w}) (a := A) (b := B) (c := C) z (cell e')) (cell_id f).symm).trans
    (cell_hComp _ _)
theorem cell_wr {A B C : QCat.{w}} {f f' : Func A B} {g : Func B C}
  (e' : Edg f.sset f'.sset) :
  Bicategory.whiskerRight (cell e') g = 
   cell (A := A) (B := C) (f := f ≫ g) (g := f' ≫ g) (Edg.hcomp e' (SSet.Edge.id (X := Functor.functorHom B.obj C.obj) (vx g.sset))) :=
  (congrArg (fun z => CatEnrichedOrdinary.hComp (C := QCat.{w}) (a := A) (b := B) (c := C) (cell e') z) (cell_id g).symm).trans
    (cell_hComp _ _)

def evS (A B : SSet.{w}) : Functor.functorHom A B ⊗ A ⟶ B where
  app n := ↾fun x => x.1.app n (𝟙 _) x.2
  naturality n m f := by
    ext ⟨x, a⟩
    have := ConcreteCategory.congr_hom (x.naturality f (𝟙 _)) a
    have h : 𝟙 n ≫ f = f ≫ 𝟙 m := by simp
    refine Eq.trans ?_ this
    exact congrArg (fun z => x.app m z (A.map f a)) h.symm

noncomputable def Kf (A B : SSet.{w}) : (hoFunctor.obj (Functor.functorHom A B)) ⥤ (hoFunctor.obj A) ⥤ (hoFunctor.obj B) :=
  SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (evS A B)))

theorem Kf_obj {A B : SSet.{w}} (f : A ⟶ B) : (Kf A B).obj (SSet.Truncated.HomotopyCategory.mk (vx f)) = (hoFunctor.map f).toFunctor := by
  refine SSet.Truncated.HomotopyCategory.functor_ext (fun x => rfl) ?_
  intro x y e
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem bridge {A B : QCat.{w}} {f g : Func A B} (α : f ≅ g) : Nonempty ((hoFunctor.map f.sset).toFunctor ≅ (hoFunctor.map g.sset).toFunctor) := by
  have a : (SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (Functor.functorHom A.obj B.obj)) (vx f.sset)) ≅ (SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (Functor.functorHom A.obj B.obj)) (vx g.sset)) :=
    ⟨CatEnrichedOrdinary.Hom.base (C := QCat.{w}) α.hom, CatEnrichedOrdinary.Hom.base (C := QCat.{w}) α.inv,
      congrArg (CatEnrichedOrdinary.Hom.base (C := QCat.{w})) α.hom_inv_id, congrArg (CatEnrichedOrdinary.Hom.base (C := QCat.{w})) α.inv_hom_id⟩
  exact ⟨eqToIso (Kf_obj _).symm ≪≫ (Kf A.obj B.obj).mapIso a ≪≫ eqToIso (Kf_obj _)⟩


section nervePart
variable {J D C B : Type*} [Category* J] [Category* D] [Category* C] [Category* B]
def pr (H : J ⥤ D ⥤ C) (x : J ⥤ D) : J ⥤ C where
  obj j := (H.obj j).obj (x.obj j)
  map f := (H.map f).app _ ≫ (H.obj _).map (x.map f)
end nervePart

section
variable {D C B : Type w} [Category.{w} D] [Category.{w} C] [Category.{w} B]
open ComposableArrows
def ph (D C : Type w) [Category.{w} D] [Category.{w} C] : nerve (D ⥤ C) ⟶ Functor.functorHom (nerve D) (nerve C) where
  app n := ↾fun σ => { app := fun m a => ↾fun x => pr ((nerve (D ⥤ C)).map a σ) x
                       naturality := fun {m m'} f a => by
                          ext x
                          change pr ((nerve (D ⥤ C)).map (a ≫ f) σ) ((nerve D).map f x) = (nerve C).map f (pr ((nerve (D ⥤ C)).map a σ) x)
                          rw [Functor.map_comp_apply]
                          rfl }
  naturality n n' f := by
    ext σ m a x
    change pr ((nerve (D ⥤ C)).map a ((nerve (D ⥤ C)).map f σ)) x = pr ((nerve (D ⥤ C)).map (f ≫ a) σ) x
    rw [Functor.map_comp_apply]

theorem ph_zero (F : D ⥤ C) (s : ComposableArrows (D ⥤ C) 0) (h : s = mk₀ F) : (ph D C).app (Opposite.op ⦋0⦌) s = vx (nerveMap F) := by
  subst h
  refine Functor.functorHom_ext ?_
  intro m a
  ext x
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

def nedge {F G : D ⥤ C} (η : F ⟶ G) : Edg (nerveMap F) (nerveMap G) :=
  SSet.Edge.mk ((ph D C).app (Opposite.op ⦋1⦌) (mk₁ η)) 
    (((ph D C).naturality_apply (SimplexCategory.δ 1).op (mk₁ η)).symm.trans (ph_zero F _ (ComposableArrows.ext₀ rfl)))
    (((ph D C).naturality_apply (SimplexCategory.δ 0).op (mk₁ η)).symm.trans (ph_zero G _ (ComposableArrows.ext₀ rfl)))

theorem nedge_id (F : D ⥤ C) : nedge (𝟙 F) = SSet.Edge.id (X := Functor.functorHom (nerve D) (nerve C)) (vx (nerveMap F)) := by
  refine SSet.Edge.ext ?_
  refine (congrArg ((ph D C).app (Opposite.op ⦋1⦌)) (nerve.σ₀_mk₀_eq F).symm).trans ?_
  refine ((ph D C).naturality_apply (SimplexCategory.σ 0).op (mk₀ F)).trans ?_
  exact congrArg (SimplicialObject.σ (Functor.functorHom (nerve D) (nerve C)) 0) (ph_zero F _ rfl)

def nedge_comp {F G H : D ⥤ C} (η : F ⟶ G) (θ : G ⟶ H) : SSet.Edge.CompStruct (nedge η) (nedge θ) (nedge (η ≫ θ)) :=
  SSet.Edge.CompStruct.mk ((ph D C).app (Opposite.op ⦋2⦌) (mk₂ η θ))
    (by exact ((ph D C).naturality_apply (SimplexCategory.δ 2).op (mk₂ η θ)).symm.trans (congrArg ((ph D C).app (Opposite.op ⦋1⦌)) (nerve.δ₂_mk₂_eq η θ)))
    (by exact ((ph D C).naturality_apply (SimplexCategory.δ 0).op (mk₂ η θ)).symm.trans (congrArg ((ph D C).app (Opposite.op ⦋1⦌)) (nerve.δ₀_mk₂_eq η θ)))
    (by exact ((ph D C).naturality_apply (SimplexCategory.δ 1).op (mk₂ η θ)).symm.trans (congrArg ((ph D C).app (Opposite.op ⦋1⦌)) (nerve.δ₁_mk₂_eq η θ)))

theorem nedge_wl (F : B ⥤ D) {G H : D ⥤ C} (η : G ⟶ H) :
   nedge (Functor.whiskerLeft F η) = Edg.hcomp (SSet.Edge.id (X := Functor.functorHom (nerve B) (nerve D)) (vx (nerveMap F))) (nedge η) := by
  refine SSet.Edge.ext ?_
  have : mk₁ (Functor.whiskerLeft F η) = mk₁ η ⋙ (Functor.whiskeringLeft _ _ _).obj F := by
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (ph B C).app (Opposite.op ⦋1⦌) (mk₁ (Functor.whiskerLeft F η)) = _
  rw [this]
  rfl

theorem nedge_wr {F G : B ⥤ D} (η : F ⟶ G) (H : D ⥤ C)  :
   nedge (Functor.whiskerRight η H) = Edg.hcomp (nedge η) (SSet.Edge.id (X := Functor.functorHom (nerve D) (nerve C)) (vx (nerveMap H))) := by
  refine SSet.Edge.ext ?_
  have : mk₁ (Functor.whiskerRight η H) = mk₁ η ⋙ (Functor.whiskeringRight _ _ _).obj H := by
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (ph B C).app (Opposite.op ⦋1⦌) (mk₁ (Functor.whiskerRight η H)) = _
  rw [this]
  refine Functor.functorHom_ext ?_
  intro m a
  ext x
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (H.map_comp _ _).symm
end

open SSet.Truncated.HomotopyCategory in
noncomputable def WL {A B C : SSet.{w}} (f : A ⟶ B) : hoFunctor.obj (Functor.functorHom B C) ⥤ hoFunctor.obj (Functor.functorHom A C) :=
  (BinaryProduct.curriedInverse ((truncation 2).obj (Functor.functorHom A B)) ((truncation 2).obj (Functor.functorHom B C))).obj (mk (vx f)) ⋙
    SSet.Truncated.mapHomotopyCategory ((truncation 2).map (cmpS A B C))

open SSet.Truncated.HomotopyCategory in
noncomputable def WR {A B C : SSet.{w}} (g : B ⟶ C) : hoFunctor.obj (Functor.functorHom A B) ⥤ hoFunctor.obj (Functor.functorHom A C) :=
  (BinaryProduct.curriedInverse ((truncation 2).obj (Functor.functorHom A B)) ((truncation 2).obj (Functor.functorHom B C))).flip.obj (mk (vx g)) ⋙
    SSet.Truncated.mapHomotopyCategory ((truncation 2).map (cmpS A B C))

theorem mu_map {X Y : SSet.{w}} {x x' : hoFunctor.obj X} {y y' : hoFunctor.obj Y} (f : x ⟶ x') (g : y ⟶ y') :
    (Functor.LaxMonoidal.μ hoFunctor X Y).toFunctor.map (Prod.mkHom f g) =
      ((SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse ((truncation 2).obj X) ((truncation 2).obj Y)).map f).app y ≫
      ((SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse ((truncation 2).obj X) ((truncation 2).obj Y)).obj x').map g := by
  let I := SSet.Truncated.HomotopyCategory.BinaryProduct.inverse ((truncation 2).obj X) ((truncation 2).obj Y)
  have h1 : (Functor.LaxMonoidal.μ hoFunctor X Y).toFunctor = I ⋙ SSet.Truncated.mapHomotopyCategory (Functor.LaxMonoidal.μ (truncation 2) X Y) := rfl
  have h2 : SSet.Truncated.mapHomotopyCategory (Functor.LaxMonoidal.μ (truncation.{w} 2) X Y) = 𝟭 _ :=
    SSet.Truncated.HomotopyCategory.functor_ext (fun _ => rfl) (fun _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h3 : (Functor.LaxMonoidal.μ hoFunctor X Y).toFunctor = I := h1.trans (congrArg (fun z => I ⋙ z) h2)
  obtain ⟨a, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective x
  obtain ⟨a', rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective x'
  obtain ⟨b, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective y
  obtain ⟨b', rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective y'
  exact (CategoryTheory.Functor.congr_hom h3 (Prod.mkHom f g)).trans ((Category.id_comp _).trans (Category.comp_id _))

theorem base_wl {A B C : QCat.{w}} (f : Func A B) {g g' : Func B C} (η : g ⟶ g') :
    CatEnrichedOrdinary.Hom.base (C := QCat.{w}) (Bicategory.whiskerLeft f η) =
      (WL f.sset).map (CatEnrichedOrdinary.Hom.base (C := QCat.{w}) η) := by
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  refine congrArg (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (cmpS A.obj B.obj C.obj))).map ?_
  let cI := SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse ((truncation 2).obj (Functor.functorHom A.obj B.obj)) ((truncation 2).obj (Functor.functorHom B.obj C.obj))
  have h : cI.map (𝟙 (SSet.Truncated.HomotopyCategory.mk (vx f.sset))) = 𝟙 _ := cI.map_id _
  have h2 := congrArg (fun z => NatTrans.app z (SSet.Truncated.HomotopyCategory.mk (vx g.sset))) h
  refine (mu_map _ _).trans ?_
  exact (congrArg (fun z => z ≫ (cI.obj (SSet.Truncated.HomotopyCategory.mk (vx f.sset))).map (CatEnrichedOrdinary.Hom.base (C := QCat.{w}) η)) h2).trans (Category.id_comp _)

theorem base_wr {A B C : QCat.{w}} {f f' : Func A B} (η : f ⟶ f') (g : Func B C) :
    CatEnrichedOrdinary.Hom.base (C := QCat.{w}) (Bicategory.whiskerRight η g) =
      (WR g.sset).map (CatEnrichedOrdinary.Hom.base (C := QCat.{w}) η) := by
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  refine congrArg (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (cmpS A.obj B.obj C.obj))).map ?_
  let cI := SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse ((truncation 2).obj (Functor.functorHom A.obj B.obj)) ((truncation 2).obj (Functor.functorHom B.obj C.obj))
  have h : (cI.obj (SSet.Truncated.HomotopyCategory.mk (vx f'.sset))).map (𝟙 (SSet.Truncated.HomotopyCategory.mk (vx g.sset))) = 𝟙 _ := (cI.obj (SSet.Truncated.HomotopyCategory.mk (vx f'.sset))).map_id _
  refine (mu_map _ _).trans ?_
  exact (congrArg (fun z => (cI.map (CatEnrichedOrdinary.Hom.base (C := QCat.{w}) η)).app (SSet.Truncated.HomotopyCategory.mk (vx g.sset)) ≫ z) h).trans (Category.comp_id _)

theorem vx_surj {A B : SSet.{w}} (x : (Functor.functorHom A B) _⦋0⦌) : ∃ u : A ⟶ B, vx u = x := by
  refine ⟨{ app := fun n => x.app n (SimplexCategory.const n.unop ⦋0⦌ 0).op, naturality := fun n m f => ?_ }, ?_⟩
  · have := x.naturality f (SimplexCategory.const n.unop ⦋0⦌ 0).op
    exact this
  · refine Functor.functorHom_ext (fun n a => ?_)
    exact congrArg (x.app n) (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- component of the action of a 2-cell on homotopy categories -/
noncomputable def cmpt {A B : SSet.{w}} {p q : hoFunctor.obj (Functor.functorHom A B)} (α : p ⟶ q) (a : hoFunctor.obj A) :
   ((Kf A B).obj p).obj a ⟶ ((Kf A B).obj q).obj a := ((Kf A B).map α).app a


open SSet.Truncated.HomotopyCategory in
theorem cmpt_edge {A B : SSet.{w}} {u u' : A ⟶ B} (e : Edg u u') (a : A _⦋0⦌) :
    cmpt (homMk e) (mk a) = homMk (V := (truncation 2).obj B) (x₀ := u.app _ a) (x₁ := u'.app _ a)
      (Truncated.Edge.map (Truncated.Edge.tensor e (.id (X := (truncation 2).obj A) a)) ((truncation 2).map (evS A B))) := by
  rfl

open SSet.Truncated.HomotopyCategory in
theorem CL {A B C : SSet.{w}} (f : A ⟶ B) {u u' : B ⟶ C} (α : (mk (vx u) : hoFunctor.obj (Functor.functorHom B C)) ⟶ mk (vx u')) (a : A _⦋0⦌) :
   cmpt ((WL f).map α) (mk a) = cmpt α (mk (f.app _ a)) := by
  have h : WL f ⋙ Kf A C ⋙ (evaluation _ _).obj (mk a) = Kf B C ⋙ (evaluation _ _).obj (mk (f.app _ a)) := by
    refine SSet.Truncated.HomotopyCategory.functor_ext (fun x => ?_) (fun x y e => ?_)
    · obtain ⟨u, rfl⟩ := vx_surj x
      rfl
    · obtain ⟨u, rfl⟩ := vx_surj x
      obtain ⟨v, rfl⟩ := vx_surj y
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      refine congrArg (homMk (V := (truncation 2).obj C) (x₀ := u.app _ (f.app _ a)) (x₁ := v.app _ (f.app _ a))) (Truncated.Edge.ext ?_)
      exact congrArg (e.edge.app _ (𝟙 _)) (f.naturality_apply (SimplexCategory.σ 0).op a)
  have h2 := Functor.congr_hom h α
  exact h2.trans ((Category.id_comp _).trans (Category.comp_id _))

open SSet.Truncated.HomotopyCategory in
theorem CR {A B C : SSet.{w}} (g : B ⟶ C) {u u' : A ⟶ B} (α : (mk (vx u) : hoFunctor.obj (Functor.functorHom A B)) ⟶ mk (vx u')) (a : A _⦋0⦌) :
   cmpt ((WR g).map α) (mk a) = (hoFunctor.map g).toFunctor.map (cmpt α (mk a)) := by
  have h : WR g ⋙ Kf A C ⋙ (evaluation _ _).obj (mk a) = Kf A B ⋙ (evaluation _ _).obj (mk a) ⋙ (hoFunctor.map g).toFunctor := by
    refine SSet.Truncated.HomotopyCategory.functor_ext (fun x => ?_) (fun x y e => ?_)
    · obtain ⟨u, rfl⟩ := vx_surj x
      rfl
    · obtain ⟨u, rfl⟩ := vx_surj x
      obtain ⟨v, rfl⟩ := vx_surj y
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      rfl
  have h2 := Functor.congr_hom h α
  exact h2.trans ((Category.id_comp _).trans (Category.comp_id _))

theorem cmpt_comp {A B : SSet.{w}} {p q r : hoFunctor.obj (Functor.functorHom A B)} (α : p ⟶ q) (β : q ⟶ r) (a : hoFunctor.obj A) :
    cmpt (α ≫ β) a = cmpt α a ≫ cmpt β a := by
  simp only [cmpt, CategoryTheory.Functor.map_comp, NatTrans.comp_app]

/-- 2-cell to natural transformation -/
noncomputable def h2 {A B : SSet.{w}} {f g : A ⟶ B} (α : (SSet.Truncated.HomotopyCategory.mk (vx f) : hoFunctor.obj (Functor.functorHom A B)) ⟶ SSet.Truncated.HomotopyCategory.mk (vx g))
    {F G : hoFunctor.obj A ⥤ hoFunctor.obj B} (hF : F = (hoFunctor.map f).toFunctor) (hG : G = (hoFunctor.map g).toFunctor) : F ⟶ G :=
  eqToHom (hF.trans (Kf_obj f).symm) ≫ (Kf A B).map α ≫ eqToHom ((Kf_obj g).trans hG.symm)

theorem h2_app {A B : SSet.{w}} {f g : A ⟶ B} (α : (SSet.Truncated.HomotopyCategory.mk (vx f) : hoFunctor.obj (Functor.functorHom A B)) ⟶ SSet.Truncated.HomotopyCategory.mk (vx g))
    {F G : hoFunctor.obj A ⥤ hoFunctor.obj B} (hF : F = (hoFunctor.map f).toFunctor) (hG : G = (hoFunctor.map g).toFunctor) (a : hoFunctor.obj A) :
    (h2 α hF hG).app a = eqToHom (congrArg (fun z => z.obj a) (hF.trans (Kf_obj f).symm)) ≫ cmpt α a ≫ eqToHom (congrArg (fun z => z.obj a) ((Kf_obj g).trans hG.symm)) := by
  unfold h2 cmpt
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]

theorem bic_left {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    Bicategory.whiskerRight adj.unit f ≫ (Bicategory.associator f g f).hom ≫ Bicategory.whiskerLeft f adj.counit = (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv := by
  have := adj.left_triangle
  simpa [Bicategory.leftZigzag, bicategoricalComp] using this

theorem bic_right {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    Bicategory.whiskerLeft g adj.unit ≫ (Bicategory.associator g f g).inv ≫ Bicategory.whiskerRight adj.counit g = (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv := by
  have := adj.right_triangle
  simpa [Bicategory.rightZigzag, bicategoricalComp] using this

abbrev bs {A B : QCat.{w}} {f g : Func A B} (α : f ⟶ g) : (SSet.Truncated.HomotopyCategory.mk (vx f.sset) : hoFunctor.obj (Functor.functorHom A.obj B.obj)) ⟶ SSet.Truncated.HomotopyCategory.mk (vx g.sset) :=
  CatEnrichedOrdinary.Hom.base (C := QCat.{w}) α

open SSet.Truncated.HomotopyCategory in
noncomputable def hAdj {A B : QCat.{w}} {L : Func A B} {R : Func B A} (adj : Bicategory.Adjunction L R) :
    (hoFunctor.map L.sset).toFunctor ⊣ (hoFunctor.map R.sset).toFunctor where
  unit := h2 (f := 𝟙 A.obj) (g := L.sset ≫ R.sset) (bs adj.unit) (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)).symm
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp L.sset R.sset)).symm
  counit := h2 (f := R.sset ≫ L.sset) (g := 𝟙 B.obj) (bs adj.counit) (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp R.sset L.sset)).symm
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)).symm
  left_triangle_components x := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    have h := congrArg (fun z => cmpt (bs z) (mk a)) (bic_left adj)
    have e1 : cmpt (bs (Bicategory.whiskerRight adj.unit L)) (mk a) = (hoFunctor.map L.sset).toFunctor.map (cmpt (bs adj.unit) (mk a)) :=
      (congrArg (fun z => cmpt z (mk a)) (base_wr adj.unit L)).trans (CR (u := 𝟙 A.obj) (u' := L.sset ≫ R.sset) L.sset (bs adj.unit) a)
    have e2 : cmpt (bs (Bicategory.whiskerLeft L adj.counit)) (mk a) = cmpt (bs adj.counit) (mk (L.sset.app _ a)) :=
      (congrArg (fun z => cmpt z (mk a)) (base_wl L adj.counit)).trans (CL (u := R.sset ≫ L.sset) (u' := 𝟙 B.obj) L.sset (bs adj.counit) a)
    have e3 : cmpt (bs ((Bicategory.leftUnitor L).hom ≫ (Bicategory.rightUnitor L).inv)) (mk a) = 𝟙 _ := by
      have : (Bicategory.leftUnitor L).hom ≫ (Bicategory.rightUnitor L).inv = 𝟙 L := Category.id_comp _
      exact (congrArg (fun z => cmpt (bs z) (mk a)) this).trans (congrArg (fun z => NatTrans.app z (mk a)) ((Kf A.obj B.obj).map_id _))
    have e4 : cmpt (bs (Bicategory.whiskerRight adj.unit L ≫ (Bicategory.associator L R L).hom ≫ Bicategory.whiskerLeft L adj.counit)) (mk a) =
        cmpt (bs (Bicategory.whiskerRight adj.unit L)) (mk a) ≫ cmpt (bs (Bicategory.whiskerLeft L adj.counit)) (mk a) := by
      have : (Bicategory.associator L R L).hom ≫ Bicategory.whiskerLeft L adj.counit = Bicategory.whiskerLeft L adj.counit := Category.id_comp _
      exact (congrArg (fun z => cmpt (bs (Bicategory.whiskerRight adj.unit L ≫ z)) (mk a)) this).trans (cmpt_comp _ _ _)
    have e5 := (congrArg₂ (fun z z' => z ≫ z') e1 e2).symm.trans (e4.symm.trans (h.trans e3))
    refine Eq.trans ?_ e5
    refine congrArg₂ (fun z z' => z ≫ z') (congrArg (hoFunctor.map L.sset).toFunctor.map ?_) ?_
    · exact (h2_app _ _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _))
    · exact (h2_app _ _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _))
  right_triangle_components x := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    have h := congrArg (fun z => cmpt (bs z) (mk a)) (bic_right adj)
    have e1 : cmpt (bs (Bicategory.whiskerRight adj.counit R)) (mk a) = (hoFunctor.map R.sset).toFunctor.map (cmpt (bs adj.counit) (mk a)) :=
      (congrArg (fun z => cmpt z (mk a)) (base_wr adj.counit R)).trans (CR (u := R.sset ≫ L.sset) (u' := 𝟙 B.obj) R.sset (bs adj.counit) a)
    have e2 : cmpt (bs (Bicategory.whiskerLeft R adj.unit)) (mk a) = cmpt (bs adj.unit) (mk (R.sset.app _ a)) :=
      (congrArg (fun z => cmpt z (mk a)) (base_wl R adj.unit)).trans (CL (u := 𝟙 A.obj) (u' := L.sset ≫ R.sset) R.sset (bs adj.unit) a)
    have e3 : cmpt (bs ((Bicategory.rightUnitor R).hom ≫ (Bicategory.leftUnitor R).inv)) (mk a) = 𝟙 _ := by
      have : (Bicategory.rightUnitor R).hom ≫ (Bicategory.leftUnitor R).inv = 𝟙 R := Category.id_comp _
      exact (congrArg (fun z => cmpt (bs z) (mk a)) this).trans (congrArg (fun z => NatTrans.app z (mk a)) ((Kf B.obj A.obj).map_id _))
    have e4 : cmpt (bs (Bicategory.whiskerLeft R adj.unit ≫ (Bicategory.associator R L R).inv ≫ Bicategory.whiskerRight adj.counit R)) (mk a) =
        cmpt (bs (Bicategory.whiskerLeft R adj.unit)) (mk a) ≫ cmpt (bs (Bicategory.whiskerRight adj.counit R)) (mk a) := by
      have : (Bicategory.associator R L R).inv ≫ Bicategory.whiskerRight adj.counit R = Bicategory.whiskerRight adj.counit R := Category.id_comp _
      exact (congrArg (fun z => cmpt (bs (Bicategory.whiskerLeft R adj.unit ≫ z)) (mk a)) this).trans (cmpt_comp _ _ _)
    have e5 := (congrArg₂ (fun z z' => z ≫ z') e2 e1).symm.trans (e4.symm.trans (h.trans e3))
    refine Eq.trans ?_ e5
    refine congrArg₂ (fun z z' => z ≫ z') ?_ (congrArg (hoFunctor.map R.sset).toFunctor.map ?_)
    · exact (h2_app _ _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _))
    · exact (h2_app _ _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _))



end C2H

namespace C2H
open CategoryTheory SSet Simplicial MonoidalCategory OMA.S_mo_332905_c2
universe w v

abbrev HF (A B : SSet.{w}) := hoFunctor.obj (Functor.functorHom A B)
abbrev ob {A B : SSet.{w}} (f : A ⟶ B) : HF A B := SSet.Truncated.HomotopyCategory.mk (vx f)
abbrev Cel {A B : SSet.{w}} (f g : A ⟶ B) := ob f ⟶ ob g
abbrev ce {A B : SSet.{w}} {f g : A ⟶ B} (e : Edg f g) : Cel f g := SSet.Truncated.HomotopyCategory.homMk e

theorem ob_surj {A B : SSet.{w}} (x : HF A B) : ∃ u : A ⟶ B, ob u = x := by
  obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective x
  obtain ⟨u, rfl⟩ := vx_surj x
  exact ⟨u, rfl⟩

theorem cel_ind {A B : SSet.{w}} (P : ∀ (f g : A ⟶ B), Cel f g → Prop)
    (h1 : ∀ f g (e : Edg f g), P f g (ce e))
    (h2 : ∀ f g h (α : Cel f g) (β : Cel g h), P f g α → P g h β → P f h (α ≫ β)) :
    ∀ f g (α : Cel f g), P f g α := by
  let W : MorphismProperty (SSet.Truncated.HomotopyCategory ((truncation 2).obj (Functor.functorHom A B))) :=
    fun x y α => ∀ f g (hx : ob f = x) (hy : ob g = y), P f g (cast (by subst hx hy; rfl) α)
  have hinj : ∀ f g : A ⟶ B, ob f = ob g → f = g := by
    intro f g h
    have h3 := congrArg (hoFunctor.obj.equiv _) h
    have h4 : vx f = vx g := h3
    ext n x
    exact ConcreteCategory.congr_hom (Functor.HomObj.congr_app h4 n (SimplexCategory.const n.unop ⦋0⦌ 0).op) x
  have : W.IsMultiplicative :=
    { id_mem := by
        intro x f g hx hy
        subst hx
        have := hinj _ _ hy
        subst this
        have e := h1 g g (SSet.Edge.id (X := Functor.functorHom A B) (vx g))
        have e2 : ce (SSet.Edge.id (X := Functor.functorHom A B) (vx g)) = 𝟙 (ob g) := SSet.Truncated.HomotopyCategory.homMk_id _
        rw [e2] at e
        exact e
      comp_mem := by
        intro x y z α β hα hβ f h hx hz
        obtain ⟨g, rfl⟩ := ob_surj y
        subst hx hz
        exact h2 _ _ _ _ _ (hα f g rfl rfl) (hβ g h rfl rfl) }
  have hW : W = ⊤ := by
    apply SSet.Truncated.HomotopyCategory.morphismProperty_eq_top
    intro x y e f g hx hy
    obtain ⟨x, rfl⟩ := vx_surj x
    obtain ⟨y, rfl⟩ := vx_surj y
    have := hinj _ _ hx
    subst this
    have := hinj _ _ hy
    subst this
    exact h1 _ _ e
  intro f g α
  have h : W α := by rw [hW]; trivial
  exact h f g rfl rfl

section
variable {A B C D X Y : SSet.{w}}

noncomputable def wl (f : A ⟶ B) {g g' : B ⟶ C} (α : Cel g g') : Cel (f ≫ g) (f ≫ g') := (WL f).map α
noncomputable def wr {f f' : A ⟶ B} (α : Cel f f') (g : B ⟶ C) : Cel (f ≫ g) (f' ≫ g) := (WR g).map α

theorem wl_comp (f : A ⟶ B) {g g' g'' : B ⟶ C} (α : Cel g g') (β : Cel g' g'') : wl f (α ≫ β) = wl f α ≫ wl f β := (WL f).map_comp _ _
theorem wr_comp {f f' f'' : A ⟶ B} (α : Cel f f') (β : Cel f' f'') (g : B ⟶ C) : wr (α ≫ β) g = wr α g ≫ wr β g := (WR g).map_comp _ _
theorem wl_id (f : A ⟶ B) (g : B ⟶ C) : wl f (𝟙 (ob g)) = 𝟙 (ob (f ≫ g)) := (WL f).map_id _
theorem wr_id (f : A ⟶ B) (g : B ⟶ C) : wr (𝟙 (ob f)) g = 𝟙 (ob (f ≫ g)) := (WR g).map_id _

theorem wl_ce (f : A ⟶ B) {g g' : B ⟶ C} (e : Edg g g') :
    wl f (ce e) = ce (Edg.hcomp (SSet.Edge.id (X := Functor.functorHom A B) (vx f)) e) := rfl
theorem wr_ce {f f' : A ⟶ B} (e : Edg f f') (g : B ⟶ C) :
    wr (ce e) g = ce (Edg.hcomp e (SSet.Edge.id (X := Functor.functorHom B C) (vx g))) := rfl

theorem exch {f f' : A ⟶ B} {g g' : B ⟶ C} (α : Cel f f') (β : Cel g g') :
    wr α g ≫ wl f' β = wl f β ≫ wr α g' := by
  let F := SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse ((truncation 2).obj (Functor.functorHom A B)) ((truncation 2).obj (Functor.functorHom B C))
  let G := SSet.Truncated.mapHomotopyCategory ((truncation 2).map (cmpS A B C))
  have h := (F.map α).naturality β
  have h' := congrArg G.map h
  exact (G.map_comp _ _).symm.trans (h'.symm.trans (G.map_comp _ _))

theorem wl_wl (f : A ⟶ B) (g : B ⟶ C) {h h' : C ⟶ D} (α : Cel h h') :
    wl (f ≫ g) α = (wl f (wl g α) :) := by
  revert α
  refine cel_ind (fun h h' α => wl (f ≫ g) α = (wl f (wl g α) :)) ?_ ?_ h h'
  · intro h h' e; rfl
  · intro h h' h'' α β h1 h2
    rw [wl_comp, h1, h2, wl_comp, wl_comp]; rfl

theorem wr_wr {f f' : A ⟶ B} (α : Cel f f') (g : B ⟶ C) (h : C ⟶ D)  :
    wr α (g ≫ h) = (wr (wr α g) h :) := by
  revert α
  refine cel_ind (fun f f' α => wr α (g ≫ h) = (wr (wr α g) h :)) ?_ ?_ f f'
  · intro h h' e; rfl
  · intro h h' h'' α β h1 h2
    rw [wr_comp, h1, h2, wr_comp, wr_comp]; rfl

theorem wl_wr (f : A ⟶ B) {g g' : B ⟶ C} (α : Cel g g') (h : C ⟶ D)  :
    wl f (wr α h) = (wr (wl f α) h :) := by
  revert α
  refine cel_ind (fun g g' α => wl f (wr α h) = (wr (wl f α) h :)) ?_ ?_ g g'
  · intro h h' e; rfl
  · intro h h' h'' α β h1 h2
    rw [wr_comp, wl_comp, h1, h2, wl_comp, wr_comp]; rfl

theorem wl_one {g g' : B ⟶ C} (α : Cel g g') : wl (𝟙 B) α = α := by
  revert α
  refine cel_ind (fun g g' α => wl (𝟙 B) α = α) ?_ ?_ g g'
  · intro h h' e; rfl
  · intro h h' h'' α β h1 h2
    rw [wl_comp, h1, h2]; rfl

theorem wr_one {g g' : B ⟶ C} (α : Cel g g') : wr α (𝟙 C) = α := by
  revert α
  refine cel_ind (fun g g' α => wr α (𝟙 C) = α) ?_ ?_ g g'
  · intro h h' e; rfl
  · intro h h' h'' α β h1 h2
    rw [wr_comp, h1, h2]; rfl

/-- pairing -/
def liftS (X A B : SSet.{w}) : Functor.functorHom X A ⊗ Functor.functorHom X B ⟶ Functor.functorHom X (A ⊗ B) where
  app n := ↾fun p => { app := fun m a => ↾fun x => (p.1.app m a x, p.2.app m a x)
                       naturality := fun {m m'} f a => by
                         refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
                         have h1 := ConcreteCategory.congr_hom (p.1.naturality f a) x
                         have h2 := ConcreteCategory.congr_hom (p.2.naturality f a) x
                         exact Prod.ext h1 h2 }
  naturality n n' f := by
    rfl

abbrev lft (f : X ⟶ A) (g : X ⟶ B) : X ⟶ A ⊗ B := CartesianMonoidalCategory.lift f g

noncomputable def PR (X A B : SSet.{w}) : HF X A ⥤ HF X B ⥤ HF X (A ⊗ B) :=
  SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (liftS X A B)))

noncomputable def pr2 {f f' : X ⟶ A} {g g' : X ⟶ B} (α : Cel f f') (β : Cel g g') : Cel (lft f g) (lft f' g') :=
  ((PR X A B).map α).app (ob g) ≫ ((PR X A B).obj (ob f')).map β

theorem pr2_comp {f f' f'' : X ⟶ A} {g g' g'' : X ⟶ B} (α : Cel f f') (β : Cel g g') (α' : Cel f' f'') (β' : Cel g' g'') :
    pr2 (α ≫ α') (β ≫ β') = pr2 α β ≫ pr2 α' β' := by
  have e1 := ((PR X A B).map α').naturality β
  have e2 := congrArg (fun z => NatTrans.app z (ob g)) ((PR X A B).map_comp α α')
  have e3 := ((PR X A B).obj (ob f'')).map_comp β β'
  refine (congrArg₂ (fun a b => a ≫ b) e2 e3).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (fun z => ((PR X A B).map α).app (ob g) ≫ z) ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (fun z => z ≫ ((PR X A B).obj (ob f'')).map β') e1.symm

theorem pr2_id (f : X ⟶ A) (g : X ⟶ B) : pr2 (𝟙 (ob f)) (𝟙 (ob g)) = 𝟙 (ob (lft f g)) := by
  refine (congrArg₂ (fun a b => a ≫ b) (congrArg (fun z => NatTrans.app z (ob g)) ((PR X A B).map_id (ob f))) (((PR X A B).obj (ob f)).map_id (ob g))).trans ?_
  exact Category.comp_id _

def Edg.pr {f f' : X ⟶ A} {g g' : X ⟶ B} (e : Edg f f') (e' : Edg g g') : Edg (lft f g) (lft f' g') :=
  Truncated.Edge.map (Truncated.Edge.tensor e e') ((truncation 2).map (liftS X A B))

theorem pr2_ce {f f' : X ⟶ A} {g g' : X ⟶ B} (e : Edg f f') (e' : Edg g g') : pr2 (ce e) (ce e') = ce (e.pr e') := by
  let F := SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse ((truncation 2).obj (Functor.functorHom X A)) ((truncation 2).obj (Functor.functorHom X B))
  let G := SSet.Truncated.mapHomotopyCategory ((truncation 2).map (liftS X A B))
  have h : (F.map (ce e)).app (ob g) ≫ (F.obj (ob f')).map (ce e') = SSet.Truncated.HomotopyCategory.homMk (Truncated.Edge.tensor e e') :=
    SSet.Truncated.HomotopyCategory.homMk_comp_homMk ((Truncated.Edge.CompStruct.compId e).tensor (Truncated.Edge.CompStruct.idComp e'))
  exact (G.map_comp _ _).symm.trans (congrArg G.map h)

def Dl (A : SSet.{w}) : A ⟶ A ⊗ A := lft (𝟙 A) (𝟙 A)
theorem lft_Dl (f : X ⟶ A) : lft f f = f ≫ Dl A := rfl

theorem edge_diag {f f' : X ⟶ A} (e : Edg f f') : e.pr e = (Edg.hcomp e (SSet.Edge.id (X := Functor.functorHom A (A ⊗ A)) (vx (Dl A))) :) := by
  refine Truncated.Edge.ext ?_
  refine Functor.functorHom_ext (fun m a => ?_)
  rfl

noncomputable def wrD {f f' : X ⟶ A} (α : Cel f f') : Cel (lft f f) (lft f' f') := wr α (Dl A)

theorem wrD_comp {f f' f'' : X ⟶ A} (α : Cel f f') (β : Cel f' f'') : wrD (α ≫ β) = wrD α ≫ wrD β := wr_comp _ _ _
theorem wrD_ce {f f' : X ⟶ A} (e : Edg f f') : wrD (ce e) = ce (e.pr e) := by
  rw [edge_diag]; rfl

theorem pr2_diag {f f' : X ⟶ A} (α : Cel f f') : pr2 α α = wrD α := by
  refine cel_ind (fun f f' α => pr2 α α = wrD α) ?_ ?_ f f' α
  · intro h h' e
    exact (pr2_ce e e).trans (wrD_ce e).symm
  · intro h h' h'' α β h1 h2
    exact (pr2_comp _ _ _ _).trans ((congrArg₂ (fun a b => a ≫ b) h1 h2).trans (wrD_comp _ _).symm)

theorem ce_id (f : X ⟶ A) : ce (SSet.Edge.id (X := Functor.functorHom X A) (vx f)) = 𝟙 (ob f) := SSet.Truncated.HomotopyCategory.homMk_id _

theorem pr2_l {f f' : X ⟶ A} {g g' : X ⟶ B} (α : Cel f f') (β : Cel g g') : pr2 α β = pr2 α (𝟙 (ob g)) ≫ pr2 (𝟙 (ob f')) β :=
  (congrArg₂ (fun a b => pr2 a b) (Category.comp_id α).symm (Category.id_comp β).symm).trans (pr2_comp _ _ _ _)

noncomputable def wrT {f f' : X ⟶ A} {g g' : X ⟶ B} (α : Cel (lft f g) (lft f' g')) (u : A ⟶ C) (v : B ⟶ D) :
    Cel (lft (f ≫ u) (g ≫ v)) (lft (f' ≫ u) (g' ≫ v)) := wr α (u ⊗ₘ v)
theorem wrT_comp {f f' f'' : X ⟶ A} {g g' g'' : X ⟶ B} (α : Cel (lft f g) (lft f' g')) (α' : Cel (lft f' g') (lft f'' g'')) (u : A ⟶ C) (v : B ⟶ D) :
    wrT (α ≫ α') u v = wrT α u v ≫ wrT α' u v := wr_comp _ _ _
theorem edge_T {f f' : X ⟶ A} {g g' : X ⟶ B} (e : Edg f f') (e' : Edg g g') (u : A ⟶ C) (v : B ⟶ D) :
    Edg.pr (Edg.hcomp e (SSet.Edge.id (X := Functor.functorHom A C) (vx u))) (Edg.hcomp e' (SSet.Edge.id (X := Functor.functorHom B D) (vx v)))
     = (Edg.hcomp (e.pr e') (SSet.Edge.id (X := Functor.functorHom (A ⊗ B) (C ⊗ D)) (vx (u ⊗ₘ v))) :) := by
  refine Truncated.Edge.ext ?_
  refine Functor.functorHom_ext (fun m a => ?_)
  rfl

theorem wrT_ce {f f' : X ⟶ A} {g g' : X ⟶ B} (e : Edg f f') (e' : Edg g g') (u : A ⟶ C) (v : B ⟶ D) :
    pr2 (wr (ce e) u) (wr (ce e') v) = wrT (pr2 (ce e) (ce e')) u v := by
  rw [pr2_ce]
  exact (pr2_ce (Edg.hcomp e (SSet.Edge.id (X := Functor.functorHom A C) (vx u))) (Edg.hcomp e' (SSet.Edge.id (X := Functor.functorHom B D) (vx v)))).trans
    ((congrArg ce (edge_T e e' u v)).trans rfl)

theorem pr2_wr {f f' : X ⟶ A} {g g' : X ⟶ B} (α : Cel f f') (β : Cel g g') (u : A ⟶ C) (v : B ⟶ D) :
    pr2 (wr α u) (wr β v) = wrT (pr2 α β) u v := by
  have ha : ∀ g : X ⟶ B, pr2 (wr α u) (wr (𝟙 (ob g)) v) = wrT (pr2 α (𝟙 (ob g))) u v := by
    intro g
    refine cel_ind (fun f f' α => pr2 (wr α u) (wr (𝟙 (ob g)) v) = wrT (pr2 α (𝟙 (ob g))) u v) ?_ ?_ f f' α
    · intro h h' e
      rw [← ce_id g]; exact wrT_ce _ _ _ _
    · intro h h' h'' α β h1 h2
      have e0 : 𝟙 (ob g) = 𝟙 (ob g) ≫ 𝟙 (ob g) := (Category.comp_id _).symm
      have e1 : pr2 (α ≫ β) (𝟙 (ob g)) = pr2 α (𝟙 (ob g)) ≫ pr2 β (𝟙 (ob g)) :=
        (congrArg (fun z => pr2 (α ≫ β) z) e0).trans (pr2_comp _ _ _ _)
      have e2 : pr2 (wr (α ≫ β) u) (wr (𝟙 (ob g)) v) = pr2 (wr α u) (wr (𝟙 (ob g)) v) ≫ pr2 (wr β u) (wr (𝟙 (ob g)) v) :=
        (congrArg₂ (fun z z' => pr2 z z') (wr_comp α β u) ((congrArg (fun z => wr z v) e0).trans (wr_comp _ _ _))).trans (pr2_comp _ _ _ _)
      rw [e1, e2, h1, h2, wrT_comp]
  have hb : ∀ f : X ⟶ A, pr2 (wr (𝟙 (ob f)) u) (wr β v) = wrT (pr2 (𝟙 (ob f)) β) u v := by
    intro g
    refine cel_ind (fun f f' β => pr2 (wr (𝟙 (ob g)) u) (wr β v) = wrT (pr2 (𝟙 (ob g)) β) u v) ?_ ?_ _ _ β
    · intro h h' e
      rw [← ce_id g]; exact wrT_ce _ _ _ _
    · intro h h' h'' α β h1 h2
      have e0 : 𝟙 (ob g) = 𝟙 (ob g) ≫ 𝟙 (ob g) := (Category.comp_id _).symm
      have e1 : pr2 (𝟙 (ob g)) (α ≫ β) = pr2 (𝟙 (ob g)) α ≫ pr2 (𝟙 (ob g)) β :=
        (congrArg (fun z => pr2 z (α ≫ β)) e0).trans (pr2_comp _ _ _ _)
      have e2 : pr2 (wr (𝟙 (ob g)) u) (wr (α ≫ β) v) = pr2 (wr (𝟙 (ob g)) u) (wr α v) ≫ pr2 (wr (𝟙 (ob g)) u) (wr β v) :=
        (congrArg₂ (fun z z' => pr2 z z') ((congrArg (fun z => wr z u) e0).trans (wr_comp _ _ _)) (wr_comp α β v)).trans (pr2_comp _ _ _ _)
      rw [e1, e2, h1, h2, wrT_comp]
  have h1 := ha g
  have h2 := hb f'
  rw [wr_id] at h1 h2
  rw [pr2_l α β, wrT_comp, ← h1, ← h2]
  exact pr2_l _ _

end
end C2H

namespace C2H
open CategoryTheory SSet Simplicial MonoidalCategory OMA.S_mo_332905_c2
universe w v

section
variable {J C D E : Type w} [Category.{w} J] [Category.{w} C] [Category.{w} D] [Category.{w} E]

def Nc {F G : J ⥤ C} (η : F ⟶ G) : Cel (nerveMap F) (nerveMap G) := ce (nedge η)
theorem Nc_id (F : J ⥤ C) : Nc (𝟙 F) = 𝟙 (ob (nerveMap F)) := (congrArg ce (nedge_id F)).trans (ce_id _)
theorem Nc_comp {F G H : J ⥤ C} (η : F ⟶ G) (θ : G ⟶ H) : Nc (η ≫ θ) = Nc η ≫ Nc θ :=
  (SSet.Truncated.HomotopyCategory.homMk_comp_homMk (nedge_comp η θ)).symm
theorem Nc_wl (F : J ⥤ C) {G H : C ⥤ D} (η : G ⟶ H) : Nc (Functor.whiskerLeft F η) = (wl (nerveMap F) (Nc η) :) :=
  (congrArg ce (nedge_wl F η)).trans rfl
theorem Nc_wr {F G : J ⥤ C} (η : F ⟶ G) (H : C ⥤ D) : Nc (Functor.whiskerRight η H) = (wr (Nc η) (nerveMap H) :) :=
  (congrArg ce (nedge_wr η H)).trans rfl

def muN (C D : Type w) [Category.{w} C] [Category.{w} D] : nerve C ⊗ nerve D ⟶ nerve (C × D) where
  app n := ↾fun p => Functor.prod' p.1 p.2
  naturality n m f := by rfl

theorem muN_lft (F : J ⥤ C) (G : J ⥤ D) : lft (nerveMap F) (nerveMap G) ≫ muN C D = nerveMap (F.prod' G) := by rfl

theorem edge_mu {F F' : J ⥤ C} {G G' : J ⥤ D} (η : F ⟶ F') (θ : G ⟶ G') :
    (Edg.hcomp ((nedge η).pr (nedge θ)) (SSet.Edge.id (X := Functor.functorHom (nerve C ⊗ nerve D) (nerve (C × D))) (vx (muN C D))) :) =
      nedge (show F.prod' G ⟶ F'.prod' G' from NatTrans.prod' η θ) := by
  refine Truncated.Edge.ext ?_
  have h0 : ComposableArrows.mk₁ (show F.prod' G ⟶ F'.prod' G' from NatTrans.prod' η θ) =
      Functor.prod' (ComposableArrows.mk₁ η) (ComposableArrows.mk₁ θ) ⋙ prodFunctorToFunctorProd J C D :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  change _ = (ph J (C × D)).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (show F.prod' G ⟶ F'.prod' G' from NatTrans.prod' η θ))
  rw [h0]
  refine Functor.functorHom_ext (fun m a => ?_)
  ext x
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun i j f => ?_)
  · rfl
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl

def smN (B : C × C ⥤ C) : nerve C ⊗ nerve C ⟶ nerve C := muN C C ≫ nerveMap B

/-- the sum of two cells -/
theorem Nc_pr (B : C × C ⥤ C) {F F' : J ⥤ C} {G G' : J ⥤ C} (η : F ⟶ F') (θ : G ⟶ G') :
    (wr (pr2 (Nc η) (Nc θ)) (smN B) :) = Nc (Functor.whiskerRight (show F.prod' G ⟶ F'.prod' G' from NatTrans.prod' η θ) B) := by
  have e1 : pr2 (Nc η) (Nc θ) = ce ((nedge η).pr (nedge θ)) := pr2_ce _ _
  have e2 := congrArg (fun z => wr z (nerveMap B)) (congrArg (fun z => ce z) (edge_mu η θ))
  rw [Nc_wr]
  refine Eq.trans ?_ e2
  rw [e1]
  exact wr_wr _ _ _

theorem chain {𝒞 : Type*} [Category* 𝒞] {P0 P1 P2 Q Q' G : 𝒞} {Pab : P0 ⟶ P1} {Ppp : P1 ⟶ P2} {E : P2 ⟶ G} {EY : P1 ⟶ Q}
    {p : Q ⟶ G} {T2 : P1 ⟶ Q'} {n : Q' ⟶ Q} {T : P0 ⟶ Q} {m : Q ⟶ Q'} (h1 : Ppp ≫ E = EY ≫ p) (h2 : EY = T2 ≫ n)
    (h3 : Pab ≫ T2 = T ≫ m) (h4 : m ≫ n = 𝟙 Q) : T ≫ p = (Pab ≫ Ppp) ≫ E := by
  rw [Category.assoc, h1, h2, ← Category.assoc, ← Category.assoc, h3, Category.assoc T, h4, Category.comp_id]

section main
variable {A : SSet.{w}} (ℓ : nerve C ⟶ A) (B : C × C ⥤ C) (S : A ⊗ A ⟶ A)
  (θ : ob ((ℓ ⊗ₘ ℓ) ≫ S) ≅ ob (smN B ≫ ℓ))
  (nab : Functor.diag C ⋙ B ⟶ 𝟭 C)
  (ε : Cel (Dl A ≫ S) (𝟙 A))

def cS (f : nerve J ⟶ A) := lft f f ≫ S
def cl2 (V W : J ⥤ C) : nerve J ⟶ A := lft (nerveMap V ≫ ℓ) (nerveMap W ≫ ℓ) ≫ S
def cY (V : J ⥤ C) : nerve J ⟶ A := nerveMap V ≫ ℓ

noncomputable def cT (V W : J ⥤ C) : Cel (cl2 ℓ S V W) (cY ℓ (V.prod' W ⋙ B)) :=
  wl (lft (nerveMap V) (nerveMap W)) θ.hom
noncomputable def cTi (V W : J ⥤ C) : Cel (cY ℓ (V.prod' W ⋙ B)) (cl2 ℓ S V W) :=
  wl (lft (nerveMap V) (nerveMap W)) θ.inv
theorem cTi_cT (V W : J ⥤ C) : cTi ℓ B S θ V W ≫ cT ℓ B S θ V W = 𝟙 _ := by
  have h := congrArg (fun z => wl (lft (nerveMap V) (nerveMap W)) z) θ.inv_hom_id
  exact (wl_comp _ _ _).symm.trans (h.trans (wl_id _ _))

noncomputable def cN {V W : J ⥤ C} (η : V ⟶ W) : Cel (cY ℓ V) (cY ℓ W) := wr (Nc η) ℓ
theorem cN_comp {V W U : J ⥤ C} (η : V ⟶ W) (ξ : W ⟶ U) : cN ℓ (η ≫ ξ) = cN ℓ η ≫ cN ℓ ξ := by
  unfold cN; rw [Nc_comp, wr_comp]; rfl
theorem cN_id (V : J ⥤ C) : cN ℓ (𝟙 V) = 𝟙 _ := by
  unfold cN; rw [Nc_id, wr_id]; rfl

noncomputable def cP {V W : J ⥤ C} {G : nerve J ⟶ A} (a : Cel (cY ℓ V) G) (b : Cel (cY ℓ W) G) : Cel (cl2 ℓ S V W) (cS S G) :=
  wr (pr2 (f := nerveMap V ≫ ℓ) (g := nerveMap W ≫ ℓ) a b) S
noncomputable def cE (G : nerve J ⟶ A) : Cel (cS S G) G := wl G ε

theorem cP_comp {V W Y : J ⥤ C} {G : nerve J ⟶ A} (a : Cel (cY ℓ V) (cY ℓ Y)) (b : Cel (cY ℓ W) (cY ℓ Y)) (p : Cel (cY ℓ Y) G) :
    cP ℓ S (a ≫ p) (b ≫ p) = cP ℓ S a b ≫ cP ℓ S p p := by
  refine (congrArg (fun z => wr z S) (pr2_comp (f := nerveMap V ≫ ℓ) (g := nerveMap W ≫ ℓ) a b p p)).trans (wr_comp _ _ _)

theorem cP_E {Y : J ⥤ C} {G : nerve J ⟶ A} (p : Cel (cY ℓ Y) G) :
    cP ℓ S p p ≫ cE S ε G = cE S ε (cY ℓ Y) ≫ p := by
  have h1 : cP ℓ S p p = (wr p (Dl A ≫ S) :) := by
    refine (congrArg (fun z => wr z S) (pr2_diag (f := cY ℓ Y) p)).trans ?_
    exact (wr_wr _ _ _).symm
  have h2 := exch p ε
  have h3 := wr_one p
  refine (congrArg (fun z => z ≫ cE S ε G) h1).trans (h2.trans ?_)
  exact congrArg (fun z => cE S ε (cY ℓ Y) ≫ z) h3

theorem cP_T {V W Y : J ⥤ C} (a : V ⟶ Y) (b : W ⟶ Y) :
    cP ℓ S (cN ℓ a) (cN ℓ b) ≫ cT ℓ B S θ Y Y = cT ℓ B S θ V W ≫
      cN ℓ (Functor.whiskerRight (show V.prod' W ⟶ Y.prod' Y from NatTrans.prod' a b) B) := by
  have h1 : cP ℓ S (cN ℓ a) (cN ℓ b) = (wr (pr2 (Nc a) (Nc b)) ((ℓ ⊗ₘ ℓ) ≫ S) :) := by
    refine (congrArg (fun z => wr z S) (pr2_wr (Nc a) (Nc b) ℓ ℓ)).trans ?_
    exact (wr_wr _ _ _).symm
  have h2 := exch (pr2 (Nc a) (Nc b)) θ.hom
  have h3 : (wr (pr2 (Nc a) (Nc b)) (smN B ≫ ℓ) :) =
     cN ℓ (Functor.whiskerRight (show V.prod' W ⟶ Y.prod' Y from NatTrans.prod' a b) B) := by
    refine (wr_wr _ _ _).trans ?_
    exact congrArg (fun z => wr z ℓ) (Nc_pr B a b)
  refine (congrArg (fun z => z ≫ cT ℓ B S θ Y Y) h1).trans (h2.trans ?_)
  exact congrArg (fun z => cT ℓ B S θ V W ≫ z) h3

/-- the codiagonal, in functor categories -/
def nabJ (Y : J ⥤ C) : Y.prod' Y ⋙ B ⟶ Y := Functor.whiskerLeft Y nab

theorem cE_Y (hε : (wl ℓ ε :) = cT (J := C) ℓ B S θ (𝟭 C) (𝟭 C) ≫ cN ℓ (nabJ B nab (𝟭 C))) (Y : J ⥤ C) :
    cE S ε (cY ℓ Y) = cT ℓ B S θ Y Y ≫ cN ℓ (nabJ B nab Y) := by
  have h1 : cE S ε (cY ℓ Y) = (wl (nerveMap Y) (wl ℓ ε) :) := wl_wl _ _ _
  refine h1.trans ((congrArg (fun z => wl (nerveMap Y) z) hε).trans ((wl_comp _ _ _).trans ?_))
  have h2 : (wl (nerveMap Y) (cT (J := C) ℓ B S θ (𝟭 C) (𝟭 C)) :) = cT ℓ B S θ Y Y := (wl_wl _ _ _).symm
  have h3 : (wl (nerveMap Y) (cN ℓ (nabJ B nab (𝟭 C))) :) = cN ℓ (nabJ B nab Y) := by
    refine (wl_wr _ _ _).trans ?_
    exact congrArg (fun z => wr z ℓ) (Nc_wl Y (nabJ B nab (𝟭 C))).symm
  exact congrArg₂ (fun a b => a ≫ b) h2 h3

theorem joint (hε : (wl ℓ ε :) = cT (J := C) ℓ B S θ (𝟭 C) (𝟭 C) ≫ cN ℓ (nabJ B nab (𝟭 C)))
    {V W Y : J ⥤ C} (hY : Y = V.prod' W ⋙ B) (a : V ⟶ Y) (b : W ⟶ Y)
    (hab : (Functor.whiskerRight (show V.prod' W ⟶ Y.prod' Y from NatTrans.prod' a b) B) ≫ nabJ B nab Y = eqToHom hY.symm)
    {G : nerve J ⟶ A} (p q : Cel (cY ℓ Y) G) (ha : cN ℓ a ≫ p = cN ℓ a ≫ q) (hb : cN ℓ b ≫ p = cN ℓ b ≫ q) : p = q := by
  subst hY
  have key : ∀ p : Cel (cY ℓ (V.prod' W ⋙ B)) G, p = cTi ℓ B S θ V W ≫ cP ℓ S (cN ℓ a ≫ p) (cN ℓ b ≫ p) ≫ cE S ε G := by
    intro p
    have e : cT ℓ B S θ V W ≫ p = cP ℓ S (cN ℓ a ≫ p) (cN ℓ b ≫ p) ≫ cE S ε G := by
      refine Eq.trans ?_ (congrArg (fun z => z ≫ cE S ε G) (cP_comp ℓ S (cN ℓ a) (cN ℓ b) p)).symm
      refine chain (cP_E ℓ S ε p) (cE_Y ℓ B S θ nab ε hε _) (cP_T ℓ B S θ a b) ?_
      rw [← cN_comp, hab, eqToHom_refl, cN_id]
    rw [← e, ← Category.assoc, cTi_cT, Category.id_comp]
  rw [key p, key q, ha, hb]
end main

end
end C2H

namespace C2H
open CategoryTheory SSet Simplicial MonoidalCategory OMA.S_mo_332905_c2
universe w v u

section
variable {A B C D : SSet.{w}}
def preS (ℓ : A ⟶ B) (Z : SSet.{w}) : Functor.functorHom B Z ⟶ Functor.functorHom A Z where
  app n := ↾fun x => { app := fun m a => ℓ.app m ≫ x.app m a
                       naturality := fun {m m'} f a => by
                         refine ConcreteCategory.hom_ext _ _ (fun y => ?_)
                         have h1 := ConcreteCategory.congr_hom (x.naturality f a) (ℓ.app m y)
                         refine Eq.trans ?_ h1
                         exact congrArg (x.app m' _) (ℓ.naturality_apply f y) }
  naturality n n' f := by rfl

theorem pre_eq (ℓ : A ⟶ B) (Z : SSet.{w}) : (MonoidalClosed.pre ℓ).app Z = preS ℓ Z := by
  apply MonoidalClosed.uncurry_injective
  refine (MonoidalClosed.uncurry_pre ℓ Z).trans (Eq.trans ?_ (MonoidalClosed.uncurry_eq (A := A) (Y := (ihom B).obj Z) (X := Z) (preS ℓ Z)).symm)
  rfl

theorem hoMap_pre (ℓ : A ⟶ B) (Z : SSet.{w}) : hoMap ((MonoidalClosed.pre ℓ).app Z) = WL ℓ := by
  rw [pre_eq]
  refine SSet.Truncated.HomotopyCategory.functor_ext (fun x => ?_) (fun x y e => ?_)
  · obtain ⟨u, rfl⟩ := vx_surj x
    rfl
  · obtain ⟨u, rfl⟩ := vx_surj x
    obtain ⟨v, rfl⟩ := vx_surj y
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl

/-- an isomorphism of maps gives an isomorphism of functors on homotopy categories -/
theorem nat_iso {f g : A ⟶ B} (i : ob f ≅ ob g) : Nonempty (hoMap f ≅ hoMap g) :=
  ⟨eqToIso (Kf_obj _).symm ≪≫ (Kf A B).mapIso i ≪≫ eqToIso (Kf_obj _)⟩

theorem hoMap_comp (f : A ⟶ B) (g : B ⟶ C) : hoMap (f ≫ g) = hoMap f ⋙ hoMap g :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)
theorem hoMap_id : hoMap (𝟙 A) = 𝟭 _ := congrArg Cat.Hom.toFunctor (hoFunctor.map_id A)

noncomputable def wlI (f : A ⟶ B) {g g' : B ⟶ C} (i : ob g ≅ ob g') : ob (f ≫ g) ≅ ob (f ≫ g') := (WL f).mapIso i

end

section
variable {C C' : Type w} [Category.{w} C] [Category.{w} C']
def kp (C : Type w) [Category.{w} C] : C ⥤ hoFunctor.obj (nerve C) where
  obj d := SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve C)) (ComposableArrows.mk₀ d)
  map f := SSet.Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (nerve C)) (nerve.edgeMk f)
  map_id d := by
    rw [nerve.edgeMk_id]
    exact SSet.Truncated.HomotopyCategory.homMk_id _
  map_comp f g := (SSet.Truncated.HomotopyCategory.homMk_comp_homMk
      ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some).symm
theorem toHo_kp (D : Type*) [Category* D] : toHo.{w} D = AsSmall.up ⋙ kp (AsSmall.{w} D) := rfl

theorem heq_homMk {V : SSet.Truncated.{w} 2} {x y x' y' : V.obj (Opposite.op ⟨⦋0⦌, by decide⟩)} (e : Truncated.Edge x y) (e' : Truncated.Edge x' y')
    (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) : HEq (SSet.Truncated.HomotopyCategory.homMk e) (SSet.Truncated.HomotopyCategory.homMk e') := by
  subst hx hy
  rw [Truncated.Edge.ext h]

theorem kp_nat (G : C ⥤ C') : kp C ⋙ hoMap (nerveMap G) = G ⋙ kp C' := by
  have h0 : ∀ i : C, (nerveMap G).app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ i) = ComposableArrows.mk₀ (G.obj i) :=
    fun i => ComposableArrows.ext₀ rfl
  refine CategoryTheory.Functor.hext (fun i => ?_) (fun i j f => ?_)
  · exact congrArg (SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve C'))) (h0 i)
  · exact heq_homMk (V := (truncation 2).obj (nerve C')) _ _ (h0 i) (h0 j) (nerveMap_app_mk₁ G f)
theorem kp_reflects {c c' : C} (f : c ⟶ c') [IsIso ((kp C).map f)] : IsIso f := by
  let q : hoFunctor.obj (nerve C) ⥤ C := SSet.Truncated.HomotopyCategory.functorEquiv.symm (𝟙 ((truncation 2).obj (nerve C)))
  have h : kp C ⋙ q = 𝟭 C := by
    refine CategoryTheory.Functor.ext (fun i => ?_) (fun i j f => ?_)
    · rfl
    · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans (nerve.homEquiv_edgeMk f)
  have h2 : IsIso ((kp C ⋙ q).map f) := inferInstanceAs (IsIso (q.map ((kp C).map f)))
  rw [h] at h2
  exact h2

theorem sec_l (B : C × C ⥤ C) (c : C) : lft (SSet.const (ComposableArrows.mk₀ c : (nerve C) _⦋0⦌)) (𝟙 (nerve C)) ≫ smN B = nerveMap (Prod.sectR c C ⋙ B) := by
  have : lft (SSet.const (ComposableArrows.mk₀ c : (nerve C) _⦋0⦌)) (𝟙 (nerve C)) ≫ muN C C = nerveMap (Prod.sectR c C) := by
    ext n x
    refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j f => ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl
  rw [smN, ← Category.assoc, this]; rfl
theorem sec_r (B : C × C ⥤ C) (c : C) : lft (𝟙 (nerve C)) (SSet.const (ComposableArrows.mk₀ c : (nerve C) _⦋0⦌)) ≫ smN B = nerveMap (Prod.sectL C c ⋙ B) := by
  have : lft (𝟙 (nerve C)) (SSet.const (ComposableArrows.mk₀ c : (nerve C) _⦋0⦌)) ≫ muN C C = nerveMap (Prod.sectL C c) := by
    ext n x
    refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j f => ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl
  rw [smN, ← Category.assoc, this]; rfl


/-- constant maps -/
noncomputable def dgS (Y A : SSet.{w}) : A ⟶ (ihom Y).obj A := MonoidalClosed.curry (CartesianMonoidalCategory.snd Y A)

theorem dgS_obj (Y A : SSet.{w}) (a : A _⦋0⦌) : (hoMap (dgS Y A)).obj (SSet.Truncated.HomotopyCategory.mk a) = ob (SSet.const a) := by
  refine congrArg (SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (Functor.functorHom Y A))) ?_
  refine Functor.functorHom_ext (fun m b => ?_)
  ext y
  refine congrArg (fun z => A.map z a) ?_
  exact Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- for S : Y × A → Z, functoriality of S(-, a) in a -/
theorem vary {Y A Z : SSet.{w}} (S : Y ⊗ A ⟶ Z) {a a' : A _⦋0⦌}
    (i : (SSet.Truncated.HomotopyCategory.mk a : hoFunctor.obj A) ≅ SSet.Truncated.HomotopyCategory.mk a') :
    Nonempty (hoMap (lft (𝟙 Y) (SSet.const a) ≫ S) ≅ hoMap (lft (𝟙 Y) (SSet.const a') ≫ S)) := by
  let j : ob (SSet.const a : Y ⟶ A) ≅ ob (SSet.const a') := eqToIso (dgS_obj Y A a).symm ≪≫ (hoMap (dgS Y A)).mapIso i ≪≫ eqToIso (dgS_obj Y A a')
  let j2 : ob (lft (𝟙 Y) (SSet.const a)) ≅ ob (lft (𝟙 Y) (SSet.const a')) :=
    ⟨pr2 (𝟙 (ob (𝟙 Y))) j.hom, pr2 (𝟙 (ob (𝟙 Y))) j.inv,
      (pr2_comp _ _ _ _).symm.trans ((congrArg₂ (fun z z' => pr2 z z') (Category.comp_id _) j.hom_inv_id).trans (pr2_id _ _)),
      (pr2_comp _ _ _ _).symm.trans ((congrArg₂ (fun z z' => pr2 z z') (Category.comp_id _) j.inv_hom_id).trans (pr2_id _ _))⟩
  exact nat_iso ((WR S).mapIso j2)
end

end C2H

namespace C2H
open CategoryTheory SSet Simplicial MonoidalCategory OMA.S_mo_332905_c2
universe w v u

section
variable {D : Type (u + 1)} [Category.{u} D] {W : MorphismProperty D} {A : QCat.{u + 1}}
  {ℓ : nerve (AsSmall.{u + 1} D) ⟶ A.obj}

abbrev Sm (D : Type (u + 1)) [Category.{u} D] := AsSmall.{u + 1} D

def up2 (B₀ : D × D ⥤ D) : Sm D × Sm D ⥤ Sm D := (AsSmall.down.prod AsSmall.down) ⋙ B₀ ⋙ AsSmall.up

theorem toHo_map (G : Sm D ⥤ Sm D) (G₀ : D ⥤ D) (h : AsSmall.up ⋙ G = G₀ ⋙ AsSmall.up) :
    toHo.{u + 1} D ⋙ hoMap (nerveMap G ≫ ℓ) = G₀ ⋙ toHo D ⋙ hoMap ℓ := by
  have h1 := kp_nat G
  have h2 : toHo.{u + 1} D ⋙ hoMap (nerveMap G ≫ ℓ) = AsSmall.up ⋙ (kp (Sm D) ⋙ hoMap (nerveMap G)) ⋙ hoMap ℓ :=
    congrArg (fun z => toHo.{u + 1} D ⋙ z) (hoMap_comp (nerveMap G) ℓ)
  refine h2.trans ((congrArg (fun z => AsSmall.up ⋙ z ⋙ hoMap ℓ) h1).trans ?_)
  exact congrArg (fun z => z ⋙ kp (Sm D) ⋙ hoMap ℓ) h

theorem inv_of_comp {E : Type*} [Category* E] {G₀ : D ⥤ D} {F : D ⥤ E} (hF : W.IsInvertedBy F)
    (hG : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f → W (G₀.map f)) : W.IsInvertedBy (G₀ ⋙ F) :=
  fun _ _ f hf => hF _ (hG f hf)

def swp (A B : SSet.{w}) : A ⊗ B ⟶ B ⊗ A := lft (CartesianMonoidalCategory.snd A B) (CartesianMonoidalCategory.fst A B)

theorem descend (hℓ : IsInftyLocalization W A ℓ) (B₀ : D × D ⥤ D)
    (hB : ∀ ⦃p q : D × D⦄ (f : p ⟶ q), W f.1 → W f.2 → W (B₀.map f)) (hid : ∀ d, W (𝟙 d)) :
    ∃ S : A.obj ⊗ A.obj ⟶ A.obj, Nonempty (ob ((ℓ ⊗ₘ ℓ) ≫ S) ≅ ob (smN (up2 B₀) ≫ ℓ)) := by
  obtain ⟨S1, ⟨i1⟩⟩ := hℓ.lift (nerve (Sm D)) A (smN (up2 B₀) ≫ ℓ) (by
    intro t
    obtain ⟨c, rfl⟩ := ComposableArrows.mk₀_surjective t
    have e : CartesianMonoidalCategory.lift (SSet.const (ComposableArrows.mk₀ c)) (𝟙 _) ≫ smN (up2 B₀) ≫ ℓ =
       nerveMap (Prod.sectR c (Sm D) ⋙ up2 B₀) ≫ ℓ := by
      rw [← Category.assoc]; exact congrArg (fun z => z ≫ ℓ) (sec_l (up2 B₀) c)
    have e2 := toHo_map (ℓ := ℓ) (Prod.sectR c (Sm D) ⋙ up2 B₀) (Prod.sectR (AsSmall.down.obj c) D ⋙ B₀) rfl
    have e3 : W.IsInvertedBy (toHo D ⋙ hoMap (nerveMap (Prod.sectR c (Sm D) ⋙ up2 B₀) ≫ ℓ)) := by
      rw [e2]
      exact inv_of_comp hℓ.inverts (fun x y f hf => hB _ (hid _) hf)
    exact (congrArg (fun z => W.IsInvertedBy (toHo D ⋙ hoMap z)) e).mpr e3)
  obtain ⟨S2, ⟨i2⟩⟩ := hℓ.lift A.obj A (swp A.obj (nerve (Sm D)) ≫ S1) (by
    intro t
    have e : CartesianMonoidalCategory.lift (SSet.const t) (𝟙 (nerve (Sm D))) ≫ swp A.obj (nerve (Sm D)) ≫ S1 =
       lft (𝟙 _) (SSet.const t) ≫ S1 := rfl
    refine (congrArg (fun z => W.IsInvertedBy (toHo D ⋙ hoMap z)) e).mpr ?_
    obtain ⟨d, ⟨j⟩⟩ := hℓ.surj (SSet.Truncated.HomotopyCategory.mk t)
    obtain ⟨v⟩ := vary S1 j
    have e1 : lft (𝟙 _) (SSet.const (ℓ.app _ (ComposableArrows.mk₀ (AsSmall.up.obj d)))) ≫ S1 =
      lft (𝟙 _) (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj d))) ≫ (nerve (Sm D)) ◁ ℓ ≫ S1 := by
      rw [← Category.assoc]
      refine congrArg (fun z => z ≫ S1) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · simp only [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_whiskerLeft]
        exact (SSet.const_comp _ _).symm
    obtain ⟨v2⟩ := nat_iso (wlI (lft (𝟙 _) (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj d)))) i1)
    have e2 : lft (𝟙 (nerve (Sm D))) (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj d))) ≫ smN (up2 B₀) ≫ ℓ =
       nerveMap (Prod.sectL (Sm D) (AsSmall.up.obj d) ⋙ up2 B₀) ≫ ℓ := by
      rw [← Category.assoc]; exact congrArg (fun z => z ≫ ℓ) (sec_r (up2 B₀) _)
    have e3 := toHo_map (ℓ := ℓ) (Prod.sectL (Sm D) (AsSmall.up.obj d) ⋙ up2 B₀) (Prod.sectL D d ⋙ B₀) rfl
    have e4 : W.IsInvertedBy (toHo D ⋙ hoMap (nerveMap (Prod.sectL (Sm D) (AsSmall.up.obj d) ⋙ up2 B₀) ≫ ℓ)) := by
      rw [e3]
      exact inv_of_comp hℓ.inverts (fun x y f hf => hB _ hf (hid _))
    have e5 := (congrArg (fun z => W.IsInvertedBy (toHo D ⋙ hoMap z)) e2).mpr e4
    have e6 := (MorphismProperty.IsInvertedBy.iff_of_iso W (Functor.isoWhiskerLeft (toHo D) v2)).mpr e5
    have e7 := (congrArg (fun z => W.IsInvertedBy (toHo D ⋙ hoMap z)) e1).mpr e6
    exact (MorphismProperty.IsInvertedBy.iff_of_iso W (Functor.isoWhiskerLeft (toHo D) v)).mp e7)
  refine ⟨swp _ _ ≫ S2, ⟨?_⟩⟩
  have f1 : (ℓ ⊗ₘ ℓ) ≫ swp A.obj A.obj ≫ S2 = (swp _ _ ≫ (ℓ ▷ nerve (Sm D))) ≫ A.obj ◁ ℓ ≫ S2 := rfl
  have f2 : (swp (nerve (Sm D)) (nerve (Sm D)) ≫ (ℓ ▷ nerve (Sm D))) ≫ swp A.obj (nerve (Sm D)) ≫ S1 = nerve (Sm D) ◁ ℓ ≫ S1 := rfl
  exact eqToIso (congrArg ob f1) ≪≫ wlI _ i2 ≪≫ eqToIso (congrArg ob f2) ≪≫ i1

/-- the codiagonal -/
theorem descend_eps (hℓ : IsInftyLocalization W A ℓ) (S : A.obj ⊗ A.obj ⟶ A.obj)
    (n : Cel (ℓ ≫ Dl A.obj ≫ S) (ℓ ≫ 𝟙 A.obj)) : ∃ ε : Cel (Dl A.obj ≫ S) (𝟙 A.obj), (wl ℓ ε :) = n := by
  have h := hℓ.full A
  have h2 : (WL ℓ).Full := (congrArg (fun F : hoFunctor.obj (Functor.functorHom A.obj A.obj) ⥤ hoFunctor.obj (Functor.functorHom (nerve (Sm D)) A.obj) => F.Full) (hoMap_pre ℓ A.obj)).mp h
  exact h2.map_surjective (X := ob (Dl A.obj ≫ S)) (Y := ob (𝟙 A.obj)) n

end
end C2H

namespace C2H
open CategoryTheory SSet Simplicial MonoidalCategory OMA.S_mo_332905_c2 CategoryTheory.Limits
universe w v u

section
variable {D : Type (u + 1)} [Category.{u} D] {W : MorphismProperty D} {A : QCat.{u + 1}}
  (ℓ : nerve (AsSmall.{u + 1} D) ⟶ A.obj)

abbrev SG := SingleObj ℤˣ
abbrev Jc := AsSmall.{u + 1} SG

def Uu (U : SG ⥤ D) : Jc.{u} ⥤ Sm D := AsSmall.down ⋙ U ⋙ AsSmall.up
def UuM {U U' : SG ⥤ D} (η : U ⟶ U') : Uu U ⟶ Uu U' := Functor.whiskerLeft AsSmall.down (Functor.whiskerRight η AsSmall.up)
theorem UuM_comp {U U' U'' : SG ⥤ D} (η : U ⟶ U') (ξ : U' ⟶ U'') : UuM (η ≫ ξ) = UuM η ≫ UuM ξ := by
  ext x; rfl
theorem UuM_id (U : SG ⥤ D) : UuM (𝟙 U) = 𝟙 _ := by
  ext x; rfl

def phO (U : SG ⥤ D) : nerve Jc.{u} ⟶ A.obj := cY ℓ (Uu U)
noncomputable def phM {U U' : SG ⥤ D} (η : U ⟶ U') : Cel (phO ℓ U) (phO ℓ U') := cN ℓ (UuM η)
theorem phM_comp {U U' U'' : SG ⥤ D} (η : U ⟶ U') (ξ : U' ⟶ U'') : phM ℓ (η ≫ ξ) = phM ℓ η ≫ phM ℓ ξ := by
  unfold phM; rw [UuM_comp, cN_comp]; rfl
theorem phM_id (U : SG ⥤ D) : phM ℓ (𝟙 U) = 𝟙 _ := by
  unfold phM; rw [UuM_id, cN_id]; rfl

noncomputable def cop (D : Type (u + 1)) [Category.{u} D] [HasBinaryCoproducts D] : D × D ⥤ D where
  obj p := p.1 ⨿ p.2
  map f := coprod.map f.1 f.2

variable [HasBinaryCoproducts D]

theorem nab_aux {a b : D} (f : a ⟶ b) : coprod.map f f ≫ coprod.desc (𝟙 b) (𝟙 b) = coprod.desc (𝟙 a) (𝟙 a) ≫ f := by simp

noncomputable def nabU : Functor.diag (Sm D) ⋙ up2 (cop D) ⟶ 𝟭 (Sm D) where
  app x := ULift.up (coprod.desc (𝟙 (AsSmall.down.obj x)) (𝟙 (AsSmall.down.obj x)))
  naturality x y f := by
    refine ULift.ext _ _ ?_
    exact nab_aux f.down

noncomputable def inlU (V W : SG ⥤ D) : V ⟶ V.prod' W ⋙ cop D where
  app x := (coprod.inl : V.obj x ⟶ V.obj x ⨿ W.obj x)
  naturality x y f := by
    exact (coprod.inl_map (V.map f) (W.map f)).symm
noncomputable def inrU (V W : SG ⥤ D) : W ⟶ V.prod' W ⋙ cop D where
  app x := (coprod.inr : W.obj x ⟶ V.obj x ⨿ W.obj x)
  naturality x y f := by
    exact (coprod.inr_map (V.map f) (W.map f)).symm

theorem jointU (hℓ : IsInftyLocalization W A ℓ)
    (hB : ∀ ⦃p q : D × D⦄ (f : p ⟶ q), W f.1 → W f.2 → W ((cop D).map f)) (hid : ∀ d, W (𝟙 d))
    (V W' : SG ⥤ D) {G : nerve Jc.{u} ⟶ A.obj} (p q : Cel (phO ℓ (V.prod' W' ⋙ cop D)) G)
    (ha : phM ℓ (inlU V W') ≫ p = phM ℓ (inlU V W') ≫ q) (hb : phM ℓ (inrU V W') ≫ p = phM ℓ (inrU V W') ≫ q) : p = q := by
  obtain ⟨S, ⟨θ⟩⟩ := descend hℓ (cop D) hB hid
  obtain ⟨ε, hε⟩ := descend_eps hℓ S (cT (J := Sm D) ℓ (up2 (cop D)) S θ (𝟭 _) (𝟭 _) ≫ cN ℓ (nabJ (up2 (cop D)) nabU (𝟭 _)))
  refine joint (J := Jc.{u}) ℓ (up2 (cop D)) S θ nabU ε hε (V := Uu V) (W := Uu W') (Y := Uu (V.prod' W' ⋙ cop D)) rfl (UuM (inlU V W')) (UuM (inrU V W')) ?_ p q ha hb
  refine Eq.trans ?_ (eqToHom_refl _ rfl).symm
  ext x
  refine ULift.ext _ _ ?_
  change coprod.map (coprod.inl : V.obj _ ⟶ V.obj _ ⨿ W'.obj _) (coprod.inr : W'.obj _ ⟶ V.obj _ ⨿ W'.obj _) ≫ coprod.desc (𝟙 _) (𝟙 _) = 𝟙 _
  simp

end

section
variable {D : Type (u + 1)} [Category.{u} D] [Preadditive D] {W : MorphismProperty D} {A : QCat.{u + 1}}
  (ℓ : nerve (AsSmall.{u + 1} D) ⟶ A.obj)

/-- the sign representation on c -/
def sgn (c : D) : SG ⥤ D where
  obj _ := c
  map g := (((show ℤˣ from g) : ℤˣ) : ℤ) • 𝟙 c
  map_id x := by
    change (((1 : ℤˣ) : ℤˣ) : ℤ) • 𝟙 c = 𝟙 c
    simp
  map_comp {x y z} f g := by
    change (((show ℤˣ from g) * (show ℤˣ from f) : ℤˣ) : ℤ) • 𝟙 c = ((((show ℤˣ from f) : ℤˣ) : ℤ) • 𝟙 c) ≫ ((((show ℤˣ from g) : ℤˣ) : ℤ) • 𝟙 c)
    simp [mul_smul]

def sM {c d : D} (f : c ⟶ d) : sgn c ⟶ sgn d where
  app _ := f
  naturality x y g := by
    change ((((show ℤˣ from g) : ℤˣ) : ℤ) • 𝟙 c) ≫ f = f ≫ ((((show ℤˣ from g) : ℤˣ) : ℤ) • 𝟙 d)
    simp

theorem sM_comp {c d e : D} (f : c ⟶ d) (g : d ⟶ e) : sM (f ≫ g) = sM f ≫ sM g := by ext x; rfl
theorem sM_id (c : D) : sM (𝟙 c) = 𝟙 (sgn c) := by ext x; rfl

def cen : 𝟭 Jc.{u} ⟶ 𝟭 Jc.{u} where
  app x := (AsSmall.up.map (show AsSmall.down.obj x ⟶ AsSmall.down.obj x from (-1 : ℤˣ)) : AsSmall.up.obj _ ⟶ AsSmall.up.obj _)
  naturality x y f := by
    refine ULift.ext _ _ ?_
    exact mul_comm (G := ℤˣ) _ _

theorem central (c : D) {a : A.obj _⦋0⦌} (α : Cel (phO ℓ (sgn c)) (SSet.const a)) :
    phM ℓ (sM ((-1 : ℤ) • 𝟙 c)) ≫ α = α := by
  have h1 : phM ℓ (sM ((-1 : ℤ) • 𝟙 c)) = (wr (Nc cen) (phO ℓ (sgn c)) :) := by
    have e : UuM (sM ((-1 : ℤ) • 𝟙 c)) = Functor.whiskerRight cen.{u} (Uu (sgn c)) := by
      ext x
      refine ULift.ext _ _ ?_
      change (-1 : ℤ) • 𝟙 c = (((-1 : ℤˣ) : ℤˣ) : ℤ) • 𝟙 c
      simp
    refine Eq.trans ?_ (wr_wr (Nc cen.{u}) (nerveMap (Uu (sgn c))) ℓ).symm
    unfold phM cN
    rw [e, Nc_wr]; rfl
  have h2 := exch (Nc cen.{u}) α
  have h3 : (wr (Nc cen.{u}) (SSet.const a : nerve Jc.{u} ⟶ A.obj) :) = 𝟙 (ob (SSet.const a : nerve Jc.{u} ⟶ A.obj)) := by
    refine Eq.trans ?_ (ce_id _)
    refine (wr_ce _ _).trans ?_
    refine congrArg ce (Truncated.Edge.ext ?_)
    refine Functor.functorHom_ext (fun m b => ?_)
    rfl
  have h4 := wl_one α
  refine (congrArg (fun z => z ≫ α) h1).trans ?_
  refine (congrArg (fun z => (wr (Nc cen.{u}) (phO ℓ (sgn c)) :) ≫ z) h4.symm).trans (h2.trans ?_)
  exact (congrArg₂ (fun z z' => z ≫ z') h4 h3).trans (Category.comp_id _)

variable [HasBinaryCoproducts D]

theorem kill (hℓ : IsInftyLocalization W A ℓ)
    (hB : ∀ ⦃p q : D × D⦄ (f : p ⟶ q), W f.1 → W f.2 → W ((cop D).map f)) (hid : ∀ d, W (𝟙 d))
    (c : D) (h : c ⟶ c) (hh : h ≫ ((2 : ℤ) • 𝟙 c) = 𝟙 c) {a : A.obj _⦋0⦌} (α : Cel (phO ℓ (sgn c)) (SSet.const a)) :
    phM ℓ (sM (0 : c ⟶ c)) ≫ α = α := by
  let Y := (sgn c).prod' (sgn c) ⋙ cop D
  let s (n : ℤ) : Y ⟶ sgn c :=
    { app := fun _ => (coprod.desc (𝟙 c) (n • 𝟙 c) : c ⨿ c ⟶ c)
      naturality := fun x y g => by
        change coprod.map ((((show ℤˣ from g) : ℤˣ) : ℤ) • 𝟙 c) ((((show ℤˣ from g) : ℤˣ) : ℤ) • 𝟙 c) ≫ coprod.desc (𝟙 c) (n • 𝟙 c) = 
          coprod.desc (𝟙 c) (n • 𝟙 c) ≫ ((((show ℤˣ from g) : ℤˣ) : ℤ) • 𝟙 c)
        rw [coprod.map_desc, coprod.desc_comp, Category.comp_id, Category.id_comp, Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp,
          Category.id_comp] }
  let δ : sgn c ⟶ Y := inlU _ _ + inrU _ _
  have e1 : ∀ n, inlU (sgn c) (sgn c) ≫ s n = 𝟙 _ := by
    intro n; ext x
    exact coprod.inl_desc (𝟙 c) (n • 𝟙 c)
  have e2 : ∀ n, inrU (sgn c) (sgn c) ≫ s n = sM (n • 𝟙 c) := by
    intro n; ext x
    exact coprod.inr_desc (𝟙 c) (n • 𝟙 c)
  have e3 : ∀ n, δ ≫ s n = sM ((1 + n) • 𝟙 c) := by
    intro n
    rw [Preadditive.add_comp, e1, e2]
    ext x
    change 𝟙 c + n • 𝟙 c = (1 + n) • 𝟙 c
    rw [add_smul, one_smul]
  have hs : phM ℓ (s 1) ≫ α = phM ℓ (s (-1)) ≫ α := by
    refine jointU ℓ hℓ hB hid (sgn c) (sgn c) _ _ ?_ ?_
    · rw [← Category.assoc, ← Category.assoc, ← phM_comp, ← phM_comp, e1, e1]
    · rw [← Category.assoc, ← Category.assoc, ← phM_comp, ← phM_comp, e2, e2, central, one_smul, sM_id, phM_id, Category.id_comp]
  have hs2 := congrArg (fun z => phM ℓ δ ≫ z) hs
  simp only [← Category.assoc, ← phM_comp, e3] at hs2
  have hs3 := congrArg (fun z => phM ℓ (sM h) ≫ z) hs2
  simp only [← Category.assoc, ← phM_comp, ← sM_comp] at hs3
  have e4 : h ≫ (((1 : ℤ) + 1) • 𝟙 c) = 𝟙 c := hh
  have e5 : h ≫ (((1 : ℤ) + -1) • 𝟙 c) = 0 := by simp
  rw [e4, e5, sM_id, phM_id, Category.id_comp] at hs3
  exact hs3.symm
end
end C2H

namespace C2H
open CategoryTheory SSet Simplicial MonoidalCategory OMA.S_mo_332905_c2 CategoryTheory.Limits
universe w v u

section
variable {D : Type (u + 1)} [Category.{u} D] [Preadditive D] {W : MorphismProperty D} {A : QCat.{u + 1}}
  (ℓ : nerve (AsSmall.{u + 1} D) ⟶ A.obj)

theorem iso_tr {C E : Type*} [Category* C] [Category* E] {F G : C ⥤ E} (e : F = G) {x y : C} (f : x ⟶ y) (h : IsIso (F.map f)) : IsIso (G.map f) := by
  subst e; exact h
theorem iso_heq {E : Type*} [Category* E] {a b a' b' : E} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : HEq f g) (hf : IsIso f) : IsIso g := by
  subst ha hb; cases h; exact hf

theorem slide {X Y E T : SSet.{w}} (t : T _⦋0⦌) (l : X ⟶ Y) (F : T ⊗ Y ⟶ E) :
    lft (SSet.const t) (𝟙 X) ≫ T ◁ l ≫ F = l ≫ lft (SSet.const t) (𝟙 Y) ≫ F := by
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (fun z => z ≫ F) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · simp

theorem slide2 {X Y E T : SSet.{w}} (t : T _⦋0⦌) (l : X ⟶ Y) (F : T ⊗ Y ⟶ E) (G : X ⟶ E)
    (i : ob (T ◁ l ≫ F) ≅ ob (CartesianMonoidalCategory.snd T X ≫ G)) : ∃ φ : Y ⟶ E, Nonempty (hoMap l ⋙ hoMap φ ≅ hoMap G) := by
  refine ⟨lft (SSet.const t) (𝟙 Y) ≫ F, ?_⟩
  obtain ⟨j⟩ := nat_iso (wlI (lft (SSet.const t) (𝟙 X)) i)
  have e1 := (congrArg hoMap (slide t l F)).trans (hoMap_comp l (lft (SSet.const t) (𝟙 Y) ≫ F))
  have e2 : lft (SSet.const t) (𝟙 X) ≫ CartesianMonoidalCategory.snd T X ≫ G = G := rfl
  exact ⟨eqToIso e1.symm ≪≫ j ≪≫ eqToIso (congrArg hoMap e2)⟩

theorem detect {M : Type (u + 1)} [Category.{u} M] (hℓ : IsInftyLocalization W A ℓ) (H : D ⥤ M) (hH : W.IsInvertedBy H) {x y : D} (f : x ⟶ y)
    (hf : IsIso ((toHo.{u + 1} D ⋙ hoMap ℓ).map f)) : IsIso (H.map f) := by
  let H' : Sm D ⥤ Sm M := AsSmall.down ⋙ H ⋙ AsSmall.up
  have e : toHo.{u + 1} D ⋙ hoMap (nerveMap H') = H ⋙ AsSmall.up ⋙ kp (Sm M) := congrArg (fun z => AsSmall.up ⋙ z) (kp_nat H')
  have hH' : W.IsInvertedBy (toHo.{u + 1} D ⋙ hoMap (nerveMap H')) := by
    intro a b g hg
    have : IsIso (H.map g) := hH g hg
    have h2 : IsIso ((H ⋙ AsSmall.up ⋙ kp (Sm M)).map g) := inferInstanceAs (IsIso ((AsSmall.up ⋙ kp (Sm M)).map (H.map g)))
    exact iso_tr e.symm g h2
  obtain ⟨F', ⟨i⟩⟩ := hℓ.lift (nerve (Sm D)) (ofCategory.{u + 1} M) (CartesianMonoidalCategory.snd _ _ ≫ nerveMap H') (fun t => hH')
  obtain ⟨φ, ⟨j⟩⟩ := slide2 (ComposableArrows.mk₀ (AsSmall.up.obj x)) ℓ F' (nerveMap H') i
  have h1 : IsIso (((toHo.{u + 1} D ⋙ hoMap ℓ) ⋙ hoMap φ).map f) := Functor.map_isIso (hoMap φ) ((toHo.{u + 1} D ⋙ hoMap ℓ).map f)
  have h2 : IsIso ((toHo.{u + 1} D ⋙ hoMap (nerveMap H')).map f) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerLeft (toHo.{u + 1} D) j) f).mp h1
  have h4 : IsIso ((H ⋙ AsSmall.up ⋙ kp (Sm M)).map f) := iso_tr e f h2
  have h5 : IsIso ((kp (Sm M)).map (AsSmall.up.map (H.map f))) := h4
  have h6 := kp_reflects (AsSmall.up.{u, u + 1, u + 1}.map (H.map f))
  have h7 : IsIso (AsSmall.down.map (AsSmall.up.{u, u + 1, u + 1}.map (H.map f))) := inferInstance
  exact h7

theorem cmpt_Nc {J C : Type w} [Category.{w} J] [Category.{w} C] {F G : J ⥤ C} (η : F ⟶ G) (j : J) :
    HEq (cmpt (Nc η) ((kp J).obj j)) ((kp C).map (η.app j)) := by
  refine heq_homMk (V := (truncation 2).obj (nerve C)) _ _ ?_ ?_ ?_
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl
  · refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (fun z => η.app j ≫ z) (G.map_id j)).trans (Category.comp_id _)

/-- evaluation of an isomorphism at the point -/
theorem ev_iso {U U' : SG ⥤ D} (η : U ⟶ U') (h : IsIso (phM ℓ η)) : IsIso ((toHo.{u + 1} D ⋙ hoMap ℓ).map (η.app (SingleObj.star _))) := by
  let p : hoFunctor.obj (nerve Jc.{u}) := (kp Jc.{u}).obj (AsSmall.up.obj (SingleObj.star _))
  have h1 : IsIso (cmpt (phM ℓ η) p) := by
    have : IsIso ((Kf (nerve Jc.{u}) A.obj).map (phM ℓ η)) := Functor.map_isIso _ _
    exact NatIso.isIso_app_of_isIso _ p
  have h2 : cmpt (phM ℓ η) p = (hoMap ℓ).map (cmpt (Nc (UuM η)) p) := CR ℓ (Nc (UuM η)) _
  rw [h2] at h1
  have h3 := cmpt_Nc (UuM.{u} η) (AsSmall.up.obj (SingleObj.star _))
  have g1 : ((Kf (nerve Jc.{u}) (nerve (Sm D))).obj (ob (nerveMap (Uu U)))).obj p = (toHo.{u + 1} D).obj (U.obj (SingleObj.star _)) :=
    congrArg (SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve (Sm D)))) (ComposableArrows.ext₀ rfl)
  have g2 : ((Kf (nerve Jc.{u}) (nerve (Sm D))).obj (ob (nerveMap (Uu U')))).obj p = (toHo.{u + 1} D).obj (U'.obj (SingleObj.star _)) :=
    congrArg (SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve (Sm D)))) (ComposableArrows.ext₀ rfl)
  have h4 : ∀ {a b a' b' : hoFunctor.obj (nerve (Sm D))} (f : a ⟶ b) (g : a' ⟶ b') (_ : a = a') (_ : b = b') (_ : HEq f g),
      IsIso ((hoMap ℓ).map f) → IsIso ((hoMap ℓ).map g) := by
    intro a b a' b' f g ha hb hh hf
    subst ha hb; cases hh; exact hf
  exact h4 _ _ g1 g2 h3 h1

theorem abs_iso {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {L : 𝒜 ⥤ ℬ} {R : ℬ ⥤ 𝒜} (ad : L ⊣ R) {F G : 𝒜} (m : F ⟶ G) (m' : G ⟶ F)
    (h : (m ≫ m') ≫ ad.unit.app F = ad.unit.app F) (h' : m' ≫ m = 𝟙 G) : IsIso (L.map m) := by
  refine ⟨L.map m', ?_, ?_⟩
  · rw [← Functor.map_comp]
    apply (ad.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality, CategoryTheory.Functor.map_id]
    exact h.trans (Category.comp_id _).symm
  · rw [← Functor.map_comp, h', CategoryTheory.Functor.map_id]

theorem abs_can {𝒜 : Type*} [Category* 𝒜] {F X Y : 𝒜} {m : F ⟶ F} {n : F ⟶ X} (e : X = Y) (k : m ≫ n ≫ eqToHom e = n ≫ eqToHom e) : m ≫ n = n := by
  subst e; simpa using k

variable [HasBinaryCoproducts D]
theorem not_cons (hℓ : IsInftyLocalization W A ℓ)
    (hB : ∀ ⦃p q : D × D⦄ (f : p ⟶ q), W f.1 → W f.2 → W ((cop D).map f)) (hid : ∀ d, W (𝟙 d))
    (c : D) (h : c ⟶ c) (hh : h ≫ ((2 : ℤ) • 𝟙 c) = 𝟙 c) {M : Type (u + 1)} [Category.{u} M] (H : D ⥤ M) (hH : W.IsInvertedBy H)
    (z : D) (hz : IsZero z) (hc : ¬ IsIso (H.map (0 : c ⟶ z)))
    (L : Func (FunCat (nerve Jc.{u}) A) A) (hL : IsColimitFunctor L) : ¬ IsConservative L := by
  intro hcons
  obtain ⟨a⟩ := hL
  have ad := hAdj a
  let F : hoFunctor.obj (FunCat (nerve Jc.{u}) A).obj := ob (phO ℓ (sgn c))
  have key : phM ℓ (sM (0 : c ⟶ c)) ≫ ad.unit.app F = ad.unit.app F := by
    obtain ⟨b, hb⟩ := SSet.Truncated.HomotopyCategory.mk_surjective ((hoFunctor.map L.sset).toFunctor.obj F)
    have e : (hoFunctor.map (diag (nerve Jc.{u}) A).sset).toFunctor.obj ((hoFunctor.map L.sset).toFunctor.obj F) = ob (SSet.const b) := by
      rw [← hb]; exact dgS_obj _ _ b
    exact abs_can e (kill ℓ hℓ hB hid c h hh (a := b) (ad.unit.app F ≫ eqToHom e))
  let m : F ⟶ ob (phO ℓ (sgn z)) := phM ℓ (sM (0 : c ⟶ z))
  let m' : ob (phO ℓ (sgn z)) ⟶ F := phM ℓ (sM (0 : z ⟶ c))
  have mm : m ≫ m' = phM ℓ (sM (0 : c ⟶ c)) := by
    have : (0 : c ⟶ z) ≫ (0 : z ⟶ c) = (0 : c ⟶ c) := by simp
    have e := phM_comp ℓ (sM (0 : c ⟶ z)) (sM (0 : z ⟶ c))
    rw [← sM_comp, this] at e
    exact e.symm
  have mm' : m' ≫ m = 𝟙 _ := by
    have : (0 : z ⟶ c) ≫ (0 : c ⟶ z) = 𝟙 z := hz.eq_of_src _ _
    have e := phM_comp ℓ (sM (0 : z ⟶ c)) (sM (0 : c ⟶ z))
    rw [← sM_comp, this, sM_id, phM_id] at e
    exact e.symm
  have hi : IsIso ((hoFunctor.map L.sset).toFunctor.map m) :=
    abs_iso ad m m' ((congrArg (fun z => z ≫ ad.unit.app F) mm).trans key) mm'
  have hm : IsIso m := @Functor.ReflectsIsomorphisms.reflects _ _ _ _ _ hcons _ _ m hi
  exact hc (detect ℓ hℓ H hH (0 : c ⟶ z) (ev_iso ℓ (sM (0 : c ⟶ z)) hm))
end

section
variable (K : Type u) [Field K]
abbrev Ch := CochainComplex (ModuleCat.{u} K) ℤ

theorem qi_id (d : Ch K) : HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.up ℤ) (𝟙 d) := by
  rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance

theorem qi_cop ⦃p q : Ch K × Ch K⦄ (f : p ⟶ q) (h1 : HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.up ℤ) f.1)
    (h2 : HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.up ℤ) f.2) :
    HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.up ℤ) ((cop (Ch K)).map f) := by
  rw [HomologicalComplex.mem_quasiIso_iff] at h1 h2 ⊢
  refine ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) i
  have g1 : IsIso (H.map f.1) := inferInstanceAs (IsIso (HomologicalComplex.homologyMap f.1 i))
  have g2 : IsIso (H.map f.2) := inferInstanceAs (IsIso (HomologicalComplex.homologyMap f.2 i))
  have : PreservesFiniteBiproducts H := inferInstance
  have : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
  have := preservesBinaryCoproducts_of_preservesBinaryBiproducts H
  have n := coprodComparison_natural H f.1 f.2
  have : IsIso (coprodComparison H p.1 p.2 ≫ H.map (coprod.map f.1 f.2)) := by rw [n]; infer_instance
  exact IsIso.of_isIso_comp_left (coprodComparison H p.1 p.2) (H.map (coprod.map f.1 f.2))

theorem final (h2 : (2 : K) ≠ 0) (A : QCat.{u + 1})
    (ℓ : (ofCategory.{u + 1} (CochainComplex (ModuleCat.{u} K) ℤ)).obj ⟶ A.obj)
    (hℓ : IsInftyLocalization
      (HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.up ℤ)) A ℓ)
    (L : Func (FunCat (ofCategory.{u + 1} (SingleObj ℤˣ)).obj A) A) (hL : IsColimitFunctor L) :
    ¬ IsConservative L := by
  let S := HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.up ℤ) 0
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.up ℤ) 0
  let k := ModuleCat.of K K
  obtain ⟨z, hz⟩ := HasZeroObject.zero (C := Ch K)
  refine not_cons (D := Ch K) ℓ hℓ (qi_cop K) (qi_id K) (S.obj k) (S.map (ModuleCat.ofHom ((2 : K)⁻¹ • LinearMap.id))) ?_ H ?_ z hz ?_ L hL
  · rw [Preadditive.comp_zsmul, Category.comp_id, ← Functor.map_zsmul, ← S.map_id]
    congr 1
    ext
    simp [h2]
  · intro a b f hf
    rw [HomologicalComplex.mem_quasiIso_iff] at hf
    exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap f 0))
  · intro hi
    have z1 : IsZero (H.obj z) := H.map_isZero hz
    have z2 : IsZero (H.obj (S.obj k)) := z1.of_iso (@asIso _ _ _ _ _ hi)
    have z3 : IsZero k := z2.of_iso ((HomologicalComplex.homologyFunctorSingleIso (ModuleCat.{u} K) (ComplexShape.up ℤ) 0).app k).symm
    have z4 : (𝟙 k) = 0 := z3.eq_of_src _ _
    have z5 := congrArg (fun z => z.hom (1 : K)) z4
    exact one_ne_zero (α := K) z5
end
end C2H

theorem OMA.solution : type_of% @OMA.S_mo_332905_c2.main := by
  intro K _ h2 A ℓ hℓ L hL
  exact C2H.final K h2 A ℓ hℓ L hL
