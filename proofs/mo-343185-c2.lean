import OMAStatements.S_mo_343185_c2
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory
open OMA.S_mo_343185_c2
namespace Solution
section
variable {B : Type 1} [CategoryStruct.{0} B] [∀ x y : B, Category.{0} (x ⟶ y)]
  (D : LaxData B) {x y : B} (f : x ⟶ y) (g : y ⟶ x)
  (eta : 𝟙 x ⟶ f ≫ g) (eps : g ≫ f ⟶ 𝟙 y)

theorem atId {C E : Type} [Category C] [Category E] {F : C ⥤ E} {G : E ⥤ C}
    (T : F ⊣ G) (a : C) :
    T.homEquiv a (F.obj a) (𝟙 _) = T.unit.app a := by
  change T.unit.app a ≫ G.map (𝟙 (F.obj a)) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id (T.unit.app a)

theorem symmAtId {C E : Type} [Category C] [Category E] {F : C ⥤ E} {G : E ⥤ C}
    (T : F ⊣ G) (b : E) :
    (T.homEquiv (G.obj b) b).symm (𝟙 _) = T.counit.app b := by
  change F.map (𝟙 (G.obj b)) ≫ T.counit.app b = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

theorem mates : Triangles D f g eta eps ↔ Mates D f g eta eps := by
  constructor
  · rintro ⟨T, h⟩
    refine ⟨fun z => { homEquiv := (T z).homEquiv
                       homEquiv_naturality_left_symm := (T z).homEquiv_naturality_left_symm
                       homEquiv_naturality_right := (T z).homEquiv_naturality_right }, ?_⟩
    dsimp only
    convert h using 1
    · funext z a
      exact atId (T z) a
    · funext z b
      exact symmAtId (T z) b
  · rintro ⟨E, h⟩
    exact ⟨fun z => CategoryTheory.Adjunction.mkOfHomEquiv (E z), h⟩

theorem pastings : Triangles D f g eta eps → Pastings D f g eta eps := by
  rintro ⟨T, hu, hg, hA, hv, _⟩
  constructor
  · have hn := (T x).counit.naturality (D.l f)
    have ht := (T x).left_triangle_components (𝟙 x)
    dsimp only [Functor.comp_map, Functor.id_map, post] at hn ht
    rw [← hv f, ← hu, D.Rcomp, Category.assoc, hn, ← Category.assoc, ht, Category.id_comp]
  · refine ⟨D.r g ≫ (T y).unit.app g, ?_, ?_⟩
    · rw [Category.assoc, hA]
    · rw [Category.assoc, hg, Category.comp_id]
end

section
variable {B : Type 1} [Bicategory.{0,0} B] {x y : B} (f : x ⟶ y) (g : y ⟶ x)
  (eta : 𝟙 x ⟶ f ≫ g) (eps : g ≫ f ⟶ 𝟙 y)

theorem recover (h : Triangles ordinary f g eta eps) :
    ∃ T : Bicategory.Adjunction f g, T.unit = eta ∧ T.counit = eps := by
  obtain ⟨hl, t, ht, hr⟩ := pastings _ _ _ _ _ h
  dsimp only [ordinary] at hl ht hr
  refine ⟨⟨eta, eps, ?_, ?_⟩, rfl, rfl⟩
  · apply (cancel_mono (ρ_ f).hom).mp
    calc
      _ = eta ▷ f ≫ (α_ f g f).hom ≫ f ◁ eps ≫ (ρ_ f).hom := by
        unfold leftZigzag
        bicategory
      _ = _ := by rw [hl]; bicategory
  · apply (cancel_mono (λ_ g).hom).mp
    calc
      _ = g ◁ eta ≫ (α_ g f g).inv ≫ eps ▷ g ≫ (λ_ g).hom := by
        unfold rightZigzag
        bicategory
      _ = _ := by rw [← ht, Category.assoc, Iso.hom_inv_id_assoc, hr]; bicategory

def U {z : B} (h : z ⟶ x) : h ⟶ (h ≫ f) ≫ g :=
  (ρ_ h).inv ≫ h ◁ eta ≫ (α_ h f g).inv

def V {z : B} (k : z ⟶ y) : (k ≫ g) ≫ f ⟶ k :=
  (α_ k g f).hom ≫ k ◁ eps ≫ (ρ_ k).hom

set_option maxHeartbeats 1200000 in
theorem extend (T : Bicategory.Adjunction f g) :
    Triangles ordinary f g T.unit T.counit := by
  let S : ∀ z : B, post ordinary f z ⊣ post ordinary g z := fun z =>
    { unit := { app := U f g T.unit
                naturality := by
                  intro h k s
                  change s ≫ U f g T.unit k = U f g T.unit h ≫ s ▷ f ▷ g
                  unfold U
                  calc
                    _ = (ρ_ h).inv ≫ (s ▷ 𝟙 x ≫ k ◁ T.unit) ≫ (α_ k f g).inv := by bicategory
                    _ = _ := by rw [← whisker_exchange]; bicategory }
      counit := { app := V f g T.counit
                  naturality := by
                    intro h k s
                    change s ▷ g ▷ f ≫ V f g T.counit k = V f g T.counit h ≫ s
                    unfold V
                    calc
                      _ = (α_ h g f).hom ≫ (s ▷ (g ≫ f) ≫ k ◁ T.counit) ≫ (ρ_ k).hom := by bicategory
                      _ = _ := by rw [← whisker_exchange]; bicategory }
      left_triangle_components := by
        intro h
        change U f g T.unit h ▷ f ≫ V f g T.counit (h ≫ f) = 𝟙 (h ≫ f)
        calc
          _ = h ◁ ((λ_ f).inv ≫ leftZigzag T.unit T.counit ≫ (ρ_ f).hom) := by
            unfold U V leftZigzag
            bicategory
          _ = _ := by rw [T.left_triangle]; bicategory
      right_triangle_components := by
        intro k
        change U f g T.unit (k ≫ g) ≫ V f g T.counit k ▷ g = 𝟙 (k ≫ g)
        calc
          _ = k ◁ ((ρ_ g).inv ≫ rightZigzag T.unit T.counit ≫ (λ_ g).hom) := by
            unfold U V rightZigzag
            bicategory
          _ = _ := by rw [T.right_triangle]; bicategory }
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change U f g T.unit (𝟙 x) ≫ (λ_ f).hom ▷ g = T.unit
    unfold U
    bicategory
  · change U f g T.unit g ≫ T.counit ▷ g ≫ (λ_ g).hom = 𝟙 g
    calc
      _ = (ρ_ g).inv ≫ rightZigzag T.unit T.counit ≫ (λ_ g).hom := by
        unfold U rightZigzag
        bicategory
      _ = _ := by rw [T.right_triangle]; bicategory
  · intros; dsimp only [S, ordinary, U]; bicategory
  · intros; rfl
  · intros; dsimp only [S, ordinary, U]; bicategory
  · intros; dsimp only [S, ordinary, V]; bicategory
end
section
inductive Point : Type 1 where
  | unit

local instance one : CategoryStruct.{0} Point where
  Hom _ _ := Bool
  id _ := false
  comp a _ := a

local instance thin (x y : Point) : Category.{0} (x ⟶ y) :=
  inferInstanceAs (Category Bool)

def projection : LaxData Point where
  L := @fun _ _ _ a _ _ _ => 𝟙 a
  R s _ := s
  A a _ _ := 𝟙 a
  l a := homOfLE (X := Bool) (show false ≤ (a : Bool) from bot_le)
  r a := 𝟙 a
  Lid := by intros; apply Subsingleton.elim
  Rid := by intros; apply Subsingleton.elim
  Lcomp := by intros; apply Subsingleton.elim
  Rcomp := by intros; apply Subsingleton.elim
  exchange := by intros; apply Subsingleton.elim
  ln := by intros; apply Subsingleton.elim
  rn := by intros; apply Subsingleton.elim
  n₁ := by intros; apply Subsingleton.elim
  n₂ := by intros; apply Subsingleton.elim
  n₃ := by intros; apply Subsingleton.elim
  pent := by intros; apply Subsingleton.elim
  tri := by intros; apply Subsingleton.elim
  lu := by intros; apply Subsingleton.elim
  ru := by intros; apply Subsingleton.elim
  uu := by intros; apply Subsingleton.elim

theorem witness : Witness Point := by
  let x : Point := Point.unit
  let f : x ⟶ x := true
  let g : x ⟶ x := false
  refine ⟨projection, x, x, f, g, projection.l f, 𝟙 g, ?_, ?_⟩
  · refine ⟨fun z => (CategoryTheory.Adjunction.id : 𝟭 (z ⟶ x) ⊣ 𝟭 (z ⟶ x)), ?_⟩
    unfold Compatible
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> apply Subsingleton.elim
  · intro hi
    have h : true ≤ false := leOfHom (inv (projection.l f))
    exact (by decide : ¬ true ≤ false) h
end
end Solution

theorem OMA.solution : type_of% @OMA.S_mo_343185_c2.main := by
  constructor
  · intros
    exact ⟨Solution.mates _ _ _ _ _, Solution.pastings _ _ _ _ _⟩
  · refine ⟨?_, Solution.Point, Solution.one, Solution.thin, Solution.witness⟩
    intro B inst x y f g eta eps
    refine ⟨Solution.recover f g eta eps, ?_⟩
    rintro ⟨T, rfl, rfl⟩
    exact Solution.extend f g T
