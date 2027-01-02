import OMAStatements.S_mo_500554_c2

/-!
# Dubuc's step fails under the functor-category coequalizer hypothesis

We refute `main`: there are categories `A`, `B`, `C` (in every universe) with functors
`R : A ⥤ B`, `U : B ⥤ C`, adjunctions `F ⊣ U` and `F' ⊣ R ⋙ U`, `A` with all coequalizers, and the
canonical fork `FUFU ⇉ FU → 1_B` a coequalizer in the functor category `B ⥤ B`, for which `εR` is
not an epimorphism in `A ⥤ B`. (Here `R` also has no left adjoint.)

Proof sketch (a small version of a counterexample proposed in screening, rechecked here).
* `B` has a full subcategory of abelian groups, indexed by codes `zero | z2 | free X | sum X Y`
  (the trivial group, `Z/2`, the free abelian group on the carrier of `X`, and `X × Y`), plus one
  more object `pt`. Morphisms: group homomorphisms between groups; `Hom(X, pt) = P X`, the functions
  `Hom(Z/2, X) → Z/2` sending `0` to `0` (composition by precomposition); `Hom(pt, Y)` is a point
  (the zero map); `Hom(pt, pt) = {1, 0}`. `B` has zero morphisms and the trivial group is a zero
  object. `C` has the same codes as objects and all functions between the carriers as morphisms;
  `U` forgets (`U pt` = the one-point set), `F` is the free abelian group, and `F ⊣ U` because free
  abelian groups have no 2-torsion, so `Hom(F S, pt) = P(F S)` is a point.
* `A` is the terminal category (it has coequalizers), `R` picks `pt`, and `F' ⊣ R ⋙ U` because
  `U pt` is terminal in `C`. `εR` is not epi: `Hom(F U pt, pt)` is a point, but `1 ≠ 0` on `pt`.
* The fork is a coequalizer in `B ⥤ B`: let `H : B ⥤ B` and `α : FU ⟶ H` coequalize `FUε, εFU`.
  Case I, `H(0) = pt`: then `H X = pt` for all `X` and `H(X ⟶ 0)` is an isomorphism, so `β = 0` is
  the unique factorisation. Case II, `H(0)` a group: using `X ⟶ X × X ⟶ X` one sees that `H` maps
  groups to groups; on groups `β` comes from the coequalizer `F U F U X ⇉ F U X → X` in abelian
  groups. If `H pt` is a group, `β_pt = 0`. If `H pt = pt`, naturality against the maps
  `Z/2 ⟶ X` shows that `β_pt` must be `0` or the identity, according to whether `β_{Z/2} ≫ H δ`
  vanishes, where `δ` is the nonzero element of `P(Z/2)`; this choice is natural and unique.

Prior work: the question's comments (Naïm Camille Favier: Mathlib has the adjoint triangle
theorem; Mario Carneiro: Mathlib and Huq 1970 assume a pointwise coequalizer; David Roberts) do not
settle the functor-category version. The idea of the counterexample (abelian groups with an extra
object detecting 2-torsion) comes from an unpublished screening note in this project; the small
version, the case analysis and the Lean proof are ours.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA_mo_500554_c2_aux

universe vA vB vC uA uB uC

/-- Codes for the abelian groups used. -/
inductive Code : Type
  | zero
  | z2
  | free (X : Code)
  | sum (X Y : Code)

/-- Carrier of a code. -/
def T : Code → Type
  | .zero => PUnit
  | .z2 => ZMod 2
  | .free X => FreeAbelianGroup (T X)
  | .sum X Y => T X × T Y

instance instT : (X : Code) → AddCommGroup (T X)
  | .zero => inferInstanceAs (AddCommGroup PUnit)
  | .z2 => inferInstanceAs (AddCommGroup (ZMod 2))
  | .free X => inferInstanceAs (AddCommGroup (FreeAbelianGroup (T X)))
  | .sum X Y => @Prod.instAddCommGroup _ _ (instT X) (instT Y)

/-- The presheaf `P`: pointed functions on `Hom(Z/2, X)`. -/
structure P (X : Code) : Type where
  f : (ZMod 2 →+ T X) → ZMod 2
  f0 : f 0 = 0

lemma P.ext {X : Code} {φ ψ : P X} (h : φ.f = ψ.f) : φ = ψ := by
  cases φ; cases ψ; subst h; rfl

instance (X : Code) : Zero (P X) := ⟨⟨fun _ => 0, rfl⟩⟩

@[simp] lemma P.zero_f (X : Code) (h : ZMod 2 →+ T X) : (0 : P X).f h = 0 := rfl

/-- Pull back along a homomorphism. -/
def P.comap {X Y : Code} (g : T X →+ T Y) (φ : P Y) : P X :=
  ⟨fun h => φ.f (g.comp h), by simp [φ.f0]⟩

@[simp] lemma P.comap_f {X Y : Code} (g : T X →+ T Y) (φ : P Y) (h : ZMod 2 →+ T X) :
    (P.comap g φ).f h = φ.f (g.comp h) := rfl

/-- Objects of the category `B`: the point `pt` and the groups. -/
inductive Ob : Type uB
  | pt
  | grp (X : Code)

/-- Raw morphisms. -/
def RHom : Ob.{uB} → Ob.{uB} → Type
  | .grp X, .grp Y => T X →+ T Y
  | .grp X, .pt => P X
  | .pt, .grp _ => Unit
  | .pt, .pt => Bool

def rid : (X : Ob.{uB}) → RHom X X
  | .grp X => AddMonoidHom.id (T X)
  | .pt => true

def rcomp : {X Y Z : Ob.{uB}} → RHom X Y → RHom Y Z → RHom X Z
  | .grp _, .grp _, .grp _, f, g => AddMonoidHom.comp (g : _ →+ _) f
  | .grp _, .grp _, .pt, f, φ => P.comap f φ
  | .grp _, .pt, .grp _, _, _ => (0 : _ →+ _)
  | .grp _, .pt, .pt, φ, e => cond (show Bool from e) φ (0 : P _)
  | .pt, .grp _, .grp _, _, _ => ()
  | .pt, .grp _, .pt, _, _ => false
  | .pt, .pt, .grp _, _, _ => ()
  | .pt, .pt, .pt, e, e' => (show Bool from e) && (show Bool from e')

def rzero : (X Y : Ob.{uB}) → RHom X Y
  | .grp _, .grp _ => (0 : _ →+ _)
  | .grp _, .pt => (0 : P _)
  | .pt, .grp _ => ()
  | .pt, .pt => false

instance catB : Category.{vB} Ob.{uB} where
  Hom X Y := ULift.{vB} (RHom X Y)
  id X := ⟨rid X⟩
  comp f g := ⟨rcomp f.down g.down⟩
  id_comp := by
    rintro (_|X) (_|Y) ⟨f⟩ <;> simp only [rid, rcomp] <;> rfl
  comp_id := by
    rintro (_|X) (_|Y) ⟨f⟩ <;> simp only [rid, rcomp]
    all_goals first | rfl | (cases f <;> rfl)
  assoc := by
    rintro (_|W) (_|X) (_|Y) (_|Z) ⟨f⟩ ⟨g⟩ ⟨h⟩ <;> simp only [rcomp] <;> congr 1
    all_goals first
      | rfl
      | (cases f <;> cases g <;> cases h <;> rfl)
      | (cases f <;> rfl)
      | (cases g <;> cases h <;> rfl)
      | exact AddMonoidHom.comp_zero _
      | (apply P.ext; funext k; simp [P.comap, h.f0]; rfl)

lemma comp_down {X Y Z : Ob.{uB}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).down = rcomp f.down g.down := rfl

lemma id_down (X : Ob.{uB}) : (𝟙 X : X ⟶ X).down = rid X := rfl

lemma hom_ext {X Y : Ob.{uB}} {f g : X ⟶ Y} (h : f.down = g.down) : f = g := ULift.ext _ _ h

instance zeroHom (X Y : Ob.{uB}) : Zero (X ⟶ Y) := ⟨⟨rzero X Y⟩⟩

lemma zero_down (X Y : Ob.{uB}) : (0 : X ⟶ Y).down = rzero X Y := rfl

instance zeroB : HasZeroMorphisms Ob.{uB} where
  comp_zero := by
    rintro (_|X) (_|Y) ⟨f⟩ (_|Z) <;> apply hom_ext <;> simp only [comp_down, zero_down, rcomp, rzero]
    all_goals first
      | rfl
      | (cases f <;> rfl)
  zero_comp := by
    rintro (_|X) (_|Y) (_|Z) ⟨f⟩ <;> apply hom_ext <;> simp only [comp_down, zero_down, rcomp, rzero]
    all_goals first
      | rfl
      | (cases f <;> rfl)
      | exact AddMonoidHom.comp_zero _
      | (apply P.ext; funext k; simp [P.comap, f.f0])

/-- Objects of `C`: codes, standing for the underlying sets. -/
structure CObj : Type uC where
  code : Code

instance catC : Category.{vC} CObj.{uC} where
  Hom X Y := ULift.{vC} (T X.code → T Y.code)
  id X := ⟨id⟩
  comp f g := ⟨g.down ∘ f.down⟩

lemma C_hom_ext {X Y : CObj.{uC}} {f g : X ⟶ Y} (h : f.down = g.down) : f = g := ULift.ext _ _ h

def uc : Ob.{uB} → Code
  | .pt => .zero
  | .grp X => X

def rU : {X Y : Ob.{uB}} → RHom X Y → T (uc X) → T (uc Y)
  | .grp X, .grp Y, f => ⇑(show T X →+ T Y from f)
  | .grp _, .pt, _ => fun _ => (0 : T .zero)
  | .pt, .grp _, _ => fun _ => 0
  | .pt, .pt, _ => id

instance : Subsingleton (T .zero) := inferInstanceAs (Subsingleton PUnit)

/-- The functor `U : B ⥤ C`. -/
def UU : Ob.{uB} ⥤ CObj.{uC} where
  obj X := ⟨uc X⟩
  map f := ⟨rU f.down⟩
  map_id := by rintro (_|X) <;> rfl
  map_comp := by
    rintro (_|X) (_|Y) (_|Z) ⟨f⟩ ⟨g⟩ <;> apply C_hom_ext <;> funext x <;>
      simp only [comp_down, rcomp, rU] <;>
      first | rfl | exact Subsingleton.elim _ _ | exact (map_zero (show T _ →+ T _ from g)).symm

/-- The functor `F : C ⥤ B`, free abelian group. -/
def FF : CObj.{uC} ⥤ Ob.{uB} where
  obj X := .grp (.free X.code)
  map f := ⟨(FreeAbelianGroup.map f.down : FreeAbelianGroup _ →+ FreeAbelianGroup _)⟩
  map_id X := hom_ext (FreeAbelianGroup.map_id (α := T X.code))
  map_comp f g := hom_ext (FreeAbelianGroup.map_comp (f := f.down) (g := g.down))

lemma free_torsion {α : Type} (y : FreeAbelianGroup α) (h : y + y = 0) : y = 0 := by
  let e := FreeAbelianGroup.equivFinsupp α
  have h2 : e y + e y = 0 := by rw [← map_add, h, map_zero]
  have h3 : e y = 0 := by
    ext a
    have := congrArg (fun g => g a) h2
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    omega
  exact e.injective (by rw [h3, map_zero])

lemma z2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

lemma z2_hom_free {α : Type} (h : ZMod 2 →+ FreeAbelianGroup α) : h = 0 := by
  ext x
  apply free_torsion
  rw [← map_add, z2_add_self, map_zero]

instance P_free_sub (X : Code) : Subsingleton (P (.free X)) := by
  constructor
  intro φ ψ
  apply P.ext; funext h
  have : h = 0 := z2_hom_free (α := T X) h
  rw [this, φ.f0, ψ.f0]

instance hom_free_pt_sub (X : Code) : Subsingleton (Ob.grp.{uB} (.free X) ⟶ Ob.pt) :=
  ⟨fun a b => hom_ext (Subsingleton.elim (α := P (.free X)) a.down b.down)⟩

def rcounit : (X : Ob.{uB}) → RHom (.grp (.free (uc X))) X
  | .grp X => (FreeAbelianGroup.lift id : FreeAbelianGroup (T X) →+ T X)
  | .pt => (0 : P _)

lemma FU_map_down {X Y : Ob.{uB}} (f : X ⟶ Y) :
    ((UU.{uB, uC, vB, vC} ⋙ FF).map f).down =
      (FreeAbelianGroup.map (rU f.down) : FreeAbelianGroup _ →+ FreeAbelianGroup _) := rfl

def counit : UU ⋙ FF ⟶ 𝟭 Ob.{uB} where
  app X := ⟨rcounit X⟩
  naturality := by
    rintro (_|X) (_|Y) ⟨f⟩
    · exact hom_ext (Subsingleton.elim (α := P (.free _)) _ _)
    · apply hom_ext
      dsimp only [comp_down, Functor.comp_map, Functor.id_map, FF, UU, uc, rU, rcounit, rcomp]
      apply FreeAbelianGroup.lift_ext; intro x
      change T .zero at x
      show FreeAbelianGroup.lift (id : T Y → T Y)
        (FreeAbelianGroup.map (fun _ : T .zero => (0 : T Y)) (FreeAbelianGroup.of x)) = 0
      rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of]; rfl
    · exact hom_ext (Subsingleton.elim (α := P (.free _)) _ _)
    · change T X →+ T Y at f
      apply hom_ext
      dsimp only [comp_down, Functor.comp_map, Functor.id_map, FF, UU, uc, rU, rcounit, rcomp]
      apply FreeAbelianGroup.lift_ext; intro x
      change T X at x
      show FreeAbelianGroup.lift (id : T Y → T Y) (FreeAbelianGroup.map ⇑f (FreeAbelianGroup.of x)) =
        f (FreeAbelianGroup.lift (id : T X → T X) (FreeAbelianGroup.of x))
      rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of]; rfl

def unit : 𝟭 CObj.{uC} ⟶ FF ⋙ UU where
  app X := ⟨FreeAbelianGroup.of⟩
  naturality := by intro X Y f; rfl

/-- The adjunction `F ⊣ U`. -/
def adj : FF ⊣ UU where
  unit := unit
  counit := counit
  left_triangle_components X := by
    apply hom_ext
    show (FreeAbelianGroup.lift id : FreeAbelianGroup (FreeAbelianGroup (T X.code)) →+
      FreeAbelianGroup (T X.code)).comp (FreeAbelianGroup.map FreeAbelianGroup.of) = AddMonoidHom.id _
    apply FreeAbelianGroup.lift_ext; intro x; simp
  right_triangle_components Y := by
    apply C_hom_ext; funext x
    rcases Y with _ | Y
    · exact Subsingleton.elim (α := T .zero) _ _
    · change T Y at x
      exact FreeAbelianGroup.lift_apply_of (id : T Y → T Y) x

/-- The terminal category `A`. -/
inductive AObj : Type uA
  | star

instance catA : Category.{vA} AObj.{uA} where
  Hom _ _ := PUnit.{vA + 1}
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

instance (X Y : AObj.{uA}) : Subsingleton (X ⟶ Y) := inferInstanceAs (Subsingleton PUnit)

instance hasCoeqA : HasCoequalizers AObj.{uA} := by
  have : ∀ {X Y : AObj.{uA}} {f g : X ⟶ Y}, HasColimit (parallelPair f g) := by
    intro X Y f g
    exact ⟨⟨⟨Cofork.ofπ (𝟙 Y) (Subsingleton.elim _ _),
      Cofork.IsColimit.mk _ (fun _ => ⟨⟩) (fun _ => Subsingleton.elim _ _)
        (fun _ _ _ => Subsingleton.elim _ _)⟩⟩⟩
  exact hasCoequalizers_of_hasColimit_parallelPair AObj

def RR : AObj.{uA} ⥤ Ob.{uB} where
  obj _ := .pt
  map _ := 𝟙 _

def FF' : CObj.{uC} ⥤ AObj.{uA} where
  obj _ := .star
  map _ := ⟨⟩

def adj' : FF' ⊣ RR ⋙ UU where
  unit := { app := fun X => ⟨fun _ => (0 : T .zero)⟩
            naturality := by
              intro X Y f; apply C_hom_ext; funext x; exact Subsingleton.elim (α := T .zero) _ _ }
  counit := { app := fun _ => ⟨⟩ }
  left_triangle_components X := Subsingleton.elim _ _
  right_triangle_components Y := by
    apply C_hom_ext; funext x; exact Subsingleton.elim (α := T .zero) _ _


/-! ### `εR` is not an epimorphism -/

theorem not_epi : ¬ Epi (Functor.whiskerLeft (RR : AObj.{uA} ⥤ Ob.{uB}) (adj : FF ⊣ UU).counit) := by
  intro hE
  let x : RR ⋙ 𝟭 Ob ⟶ (RR : AObj.{uA} ⥤ Ob.{uB}) :=
    { app := fun _ => 𝟙 Ob.pt
      naturality := by intros; simp [RR] }
  let y : RR ⋙ 𝟭 Ob ⟶ (RR : AObj.{uA} ⥤ Ob.{uB}) :=
    { app := fun _ => (0 : Ob.pt ⟶ Ob.pt)
      naturality := by intros; simp [RR] }
  have hxy : x = y := hE.left_cancellation x y (by
    ext a
    exact hom_ext (Subsingleton.elim (α := P (.free .zero)) _ _))
  have := congrArg (fun t => (t.app AObj.star).down) hxy
  exact Bool.noConfusion this

/-! ### Facts about the category `B` -/

lemma z2_cases (v : ZMod 2) : v = 0 ∨ v = 1 := by
  revert v; decide

instance sub_z_src (Y : Ob.{uB}) : Subsingleton (Ob.grp .zero ⟶ Y) := by
  constructor; intro a b; apply hom_ext
  rcases Y with _ | Y
  · apply P.ext; funext h
    have : h = 0 := by ext x; exact Subsingleton.elim (α := T .zero) _ _
    rw [this, a.down.f0, b.down.f0]
  · rcases a with ⟨a⟩; rcases b with ⟨b⟩
    change T .zero →+ T Y at a b
    show a = b
    ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]

instance sub_z_tgt (Y : Ob.{uB}) : Subsingleton (Y ⟶ Ob.grp .zero) := by
  constructor; intro a b; apply hom_ext
  rcases Y with _ | Y
  · rfl
  · rcases a with ⟨a⟩; rcases b with ⟨b⟩
    change T Y →+ T .zero at a b
    show a = b
    ext x; exact Subsingleton.elim (α := T .zero) _ _

lemma sub_pt_grp {Y Z : Ob.{uB}} (hY : Y = .pt) (hZ : Z ≠ .pt) : Subsingleton (Y ⟶ Z) := by
  subst hY; rcases Z with _ | Z
  · exact absurd rfl hZ
  · exact ⟨fun a b => hom_ext rfl⟩

lemma sub_free_pt (c : Code) {Y : Ob.{uB}} (hY : Y = .pt) : Subsingleton (Ob.grp (.free c) ⟶ Y) := by
  subst hY; infer_instance

lemma id_ne_zero {Y : Ob.{uB}} (hY : Y = .pt) : (𝟙 Y : Y ⟶ Y) ≠ 0 := by
  subst hY; intro h; exact Bool.noConfusion (congrArg ULift.down h)

lemma pt_pt_cases {Y Y' : Ob.{uB}} (hY : Y = .pt) (hY' : Y' = .pt) (e : Y ⟶ Y') :
    e = 0 ∨ IsIso e := by
  subst hY hY'
  rcases e with ⟨e⟩
  cases e
  · left; rfl
  · right; change IsIso (𝟙 Ob.pt); infer_instance

lemma iso_ne_zero {Y Y' : Ob.{uB}} (hY : Y = .pt) (e : Y ⟶ Y') [IsIso e] : e ≠ 0 := by
  intro h
  subst h
  have := IsIso.hom_inv_id (0 : Y ⟶ Y')
  rw [zero_comp] at this
  exact id_ne_zero hY this.symm

lemma pt_pt_nonzero_eq {Y Y' : Ob.{uB}} (hY : Y = .pt) (hY' : Y' = .pt) (e e' : Y ⟶ Y')
    (he : e ≠ 0) (he' : e' ≠ 0) : e = e' := by
  subst hY hY'
  rcases e with ⟨e⟩; rcases e' with ⟨e'⟩
  cases e
  · exact absurd rfl he
  · cases e'
    · exact absurd rfl he'
    · rfl

/-- The nonzero element `δ` of `Hom(Z/2, pt) = P(Z/2)`. -/
def δ : Ob.grp.{uB} .z2 ⟶ Ob.pt :=
  ⟨⟨fun h => (show ZMod 2 →+ ZMod 2 from h) 1, rfl⟩⟩

lemma δ_ne_zero : (δ : Ob.grp.{uB} .z2 ⟶ Ob.pt) ≠ 0 := by
  intro h
  have := congrArg (fun t => t.down.f (AddMonoidHom.id (ZMod 2))) h
  exact absurd this (by decide)

lemma z2_endo (h : ZMod 2 →+ ZMod 2) : h = 0 ∨ h = AddMonoidHom.id _ := by
  rcases z2_cases (h 1) with h1 | h1
  · left; ext x
    rcases z2_cases x with rfl | rfl
    · rw [map_zero, map_zero]
    · rw [h1]; rfl
  · right; ext x
    rcases z2_cases x with rfl | rfl
    · rw [map_zero, map_zero]
    · rw [h1]; rfl

lemma z2_two {Y : Ob.{uB}} (hY : Y = .pt) (k k' : Ob.grp .z2 ⟶ Y) (hk : k ≠ 0) (hk' : k' ≠ 0) :
    k = k' := by
  subst hY
  have key : ∀ k : Ob.grp.{uB} .z2 ⟶ Ob.pt, k ≠ 0 →
      ∀ h : ZMod 2 →+ ZMod 2, k.down.f h = h 1 := by
    intro k hk h
    have hid : k.down.f (AddMonoidHom.id (ZMod 2)) = 1 := by
      rcases z2_cases (k.down.f (AddMonoidHom.id (ZMod 2))) with hv | hv
      · exfalso; apply hk; apply hom_ext; apply P.ext; funext h
        rcases z2_endo h with rfl | rfl
        · exact k.down.f0
        · exact hv
      · exact hv
    rcases z2_endo h with rfl | rfl
    · exact k.down.f0
    · exact hid
  apply hom_ext; apply P.ext; funext h
  rw [key k hk h, key k' hk' h]

lemma sep {X' : Code} {Y : Ob.{uB}} (hY : Y = .pt) (φ φ' : Ob.grp X' ⟶ Y)
    (H : ∀ h : Ob.grp .z2 ⟶ Ob.grp X', h ≫ φ = h ≫ φ') : φ = φ' := by
  subst hY
  apply hom_ext; apply P.ext; funext k
  have := congrArg (fun t => t.down.f (AddMonoidHom.id (ZMod 2))) (H ⟨k⟩)
  exact this

lemma δ_cancel {Y : Ob.{uB}} (hY : Y = .pt) (e e' : Ob.pt ⟶ Y) (h : δ ≫ e = δ ≫ e') : e = e' := by
  subst hY
  rcases e with ⟨e⟩; rcases e' with ⟨e'⟩
  cases e <;> cases e'
  · rfl
  · exfalso; exact δ_ne_zero h.symm
  · exfalso; exact δ_ne_zero h
  · rfl


/-! ### The canonical presentation of an abelian group is a coequalizer -/

lemma coeq (X' : Code) {Y : Ob.{uB}} (hY : Y ≠ .pt) (a : (UU.{uB, uC, vB, vC} ⋙ FF.{uB, uC, vC, vB}).obj (Ob.grp X') ⟶ Y)
    (ha : (UU.{uB, uC, vB, vC} ⋙ FF.{uB, uC, vC, vB}).map ((adj.{vC, vB, uC, uB}).counit.app (Ob.grp X')) ≫ a =
      (adj.{vC, vB, uC, uB}).counit.app ((UU.{uB, uC, vB, vC} ⋙ FF.{uB, uC, vC, vB}).obj (Ob.grp X')) ≫ a) :
    ∃ b : Ob.grp X' ⟶ Y, (adj.{vC, vB, uC, uB}).counit.app (Ob.grp X') ≫ b = a := by
  rcases Y with _ | Y
  · exact absurd rfl hY
  rcases a with ⟨a⟩
  change FreeAbelianGroup (T X') →+ T Y at a
  have ha2 : a.comp (FreeAbelianGroup.map ⇑(FreeAbelianGroup.lift (id : T X' → T X'))) =
      a.comp (FreeAbelianGroup.lift (id : FreeAbelianGroup (T X') → FreeAbelianGroup (T X'))) :=
    congrArg ULift.down ha
  have key : ∀ w, a (FreeAbelianGroup.map ⇑(FreeAbelianGroup.lift (id : T X' → T X')) w) =
      a (FreeAbelianGroup.lift (id : FreeAbelianGroup (T X') → FreeAbelianGroup (T X')) w) :=
    fun w => DFunLike.congr_fun ha2 w
  let b : T X' →+ T Y := AddMonoidHom.mk' (fun x => a (FreeAbelianGroup.of x)) (by
    intro x y
    have := key (FreeAbelianGroup.of (FreeAbelianGroup.of x + FreeAbelianGroup.of y))
    rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of, map_add,
      FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of] at this
    rw [← map_add]
    exact this)
  refine ⟨⟨b⟩, ?_⟩
  apply hom_ext
  show b.comp (FreeAbelianGroup.lift (id : T X' → T X')) = a
  apply FreeAbelianGroup.lift_ext; intro x
  show b (FreeAbelianGroup.lift (id : T X' → T X') (FreeAbelianGroup.of x)) = a (FreeAbelianGroup.of x)
  rw [FreeAbelianGroup.lift_apply_of]; rfl

lemma epiG (X' : Code) {Y : Ob.{uB}} (hY : Y ≠ .pt) (b b' : Ob.grp X' ⟶ Y)
    (h : (adj.{vC, vB, uC, uB}).counit.app (Ob.grp X') ≫ b = (adj.{vC, vB, uC, uB}).counit.app (Ob.grp X') ≫ b') :
    b = b' := by
  rcases Y with _ | Y
  · exact absurd rfl hY
  rcases b with ⟨b⟩; rcases b' with ⟨b'⟩
  change T X' →+ T Y at b b'
  have h2 : b.comp (FreeAbelianGroup.lift (id : T X' → T X')) =
      b'.comp (FreeAbelianGroup.lift (id : T X' → T X')) := congrArg ULift.down h
  apply hom_ext
  show b = b'
  ext x
  have := DFunLike.congr_fun h2 (FreeAbelianGroup.of x)
  simpa using this

lemma sum_maps (X' : Code) : ∃ (i1 i2 : Ob.grp.{uB} X' ⟶ Ob.grp (.sum X' X'))
    (p1 p2 : Ob.grp (.sum X' X') ⟶ Ob.grp X'), i1 ≫ p1 = 𝟙 _ ∧ i2 ≫ p2 = 𝟙 _ ∧ i1 ≫ p2 = 0 :=
  ⟨⟨AddMonoidHom.inl (T X') (T X')⟩, ⟨AddMonoidHom.inr (T X') (T X')⟩,
    ⟨AddMonoidHom.fst (T X') (T X')⟩, ⟨AddMonoidHom.snd (T X') (T X')⟩,
    hom_ext (AddMonoidHom.ext fun _ => rfl), hom_ext (AddMonoidHom.ext fun _ => rfl),
    hom_ext (AddMonoidHom.ext fun _ => rfl)⟩

lemma FU_zero_pt : (UU.{uB, uC, vB, vC} ⋙ FF.{uB, uC, vC, vB}).map (0 : Ob.grp.{uB} .zero ⟶ Ob.pt) =
    𝟙 ((UU.{uB, uC, vB, vC} ⋙ FF.{uB, uC, vC, vB}).obj (Ob.grp .zero)) := by
  apply hom_ext
  show FreeAbelianGroup.map (fun _ : T .zero => (0 : T .zero)) = AddMonoidHom.id _
  apply FreeAbelianGroup.lift_ext; intro x
  show FreeAbelianGroup.of _ = FreeAbelianGroup.of x
  congr 1


/-! ### The canonical fork is a coequalizer in `B ⥤ B` -/

theorem key (H : Ob.{uB} ⥤ Ob.{uB}) (α : UU.{uB, uC, vB, vC} ⋙ FF.{uB, uC, vC, vB} ⟶ H)
    (hα : ∀ X, (UU.{uB, uC, vB, vC} ⋙ FF.{uB, uC, vC, vB}).map ((adj.{vC, vB, uC, uB}).counit.app X) ≫ α.app X =
      (adj.{vC, vB, uC, uB}).counit.app ((UU.{uB, uC, vB, vC} ⋙ FF.{uB, uC, vC, vB}).obj X) ≫ α.app X) :
    ∃! β : 𝟭 Ob.{uB} ⟶ H, (adj.{vC, vB, uC, uB}).counit ≫ β = α := by
  classical
  have hzz : ∀ X : Ob.{uB}, (0 : Ob.grp .zero ⟶ X) ≫ (0 : X ⟶ Ob.grp .zero) = 𝟙 _ :=
    fun X => Subsingleton.elim _ _
  by_cases hz : H.obj (Ob.grp .zero) = .pt
  · -- Case I: `H` sends the zero object to `pt`; then `H` is constant at `pt` and `β = 0`.
    have hall : ∀ X, H.obj X = .pt := by
      intro X; by_contra hX
      have e := congrArg H.map (hzz X)
      rw [H.map_comp, H.map_id] at e
      have h0 : H.map (0 : Ob.grp .zero ⟶ X) = 0 := (sub_pt_grp hz hX).elim _ _
      rw [h0, zero_comp] at e
      exact id_ne_zero hz e.symm
    have hiso : ∀ X, IsIso (H.map (0 : X ⟶ Ob.grp .zero)) := by
      intro X
      have e := congrArg H.map (hzz X)
      rw [H.map_comp, H.map_id] at e
      rcases pt_pt_cases (hall X) hz (H.map (0 : X ⟶ Ob.grp .zero)) with h | h
      · rw [h, comp_zero] at e; exact absurd e.symm (id_ne_zero hz)
      · exact h
    let β0 : 𝟭 Ob ⟶ H := { app := fun X => 0, naturality := by intros; simp }
    refine ⟨β0, ?_, ?_⟩
    · ext X
      exact @Subsingleton.elim _ (sub_free_pt (uc X) (hall X)) _ _
    · intro β _
      ext X
      have nat := β.naturality (0 : X ⟶ Ob.grp .zero)
      have hb0 : β.app (Ob.grp .zero) = 0 := @Subsingleton.elim _ (sub_z_src _) _ _
      rw [hb0, comp_zero] at nat
      rw [← cancel_mono (H.map (0 : X ⟶ Ob.grp .zero))]
      rw [← nat]
      show (0 : X ⟶ H.obj (Ob.grp .zero)) = (0 : X ⟶ H.obj X) ≫ H.map (0 : X ⟶ Ob.grp .zero)
      rw [zero_comp]
  · -- Case II: `H` sends the zero object to a group.
    have hgrp : ∀ X', H.obj (Ob.grp X') ≠ .pt := by
      intro X' hX'
      obtain ⟨i1, i2, p1, p2, h11, h22, h12⟩ := sum_maps.{uB} X'
      have e1 := congrArg H.map h11; rw [H.map_comp, H.map_id] at e1
      have e2 := congrArg H.map h22; rw [H.map_comp, H.map_id] at e2
      have hS : H.obj (Ob.grp (.sum X' X')) = .pt := by
        by_contra hS
        have : H.map i1 = 0 := (sub_pt_grp hX' hS).elim _ _
        rw [this, zero_comp] at e1; exact id_ne_zero hX' e1.symm
      have iso1 : IsIso (H.map i1) := by
        rcases pt_pt_cases hX' hS (H.map i1) with h | h
        · rw [h, zero_comp] at e1; exact absurd e1.symm (id_ne_zero hX')
        · exact h
      have iso2 : IsIso (H.map p2) := by
        rcases pt_pt_cases hS hX' (H.map p2) with h | h
        · rw [h, comp_zero] at e2; exact absurd e2.symm (id_ne_zero hX')
        · exact h
      have h0 : H.map (i1 ≫ p2) = 0 := by
        rw [h12, ← comp_zero (f := (0 : Ob.grp X' ⟶ Ob.grp .zero)), H.map_comp]
        have : H.map (0 : Ob.grp X' ⟶ Ob.grp .zero) = 0 := (sub_pt_grp hX' hz).elim _ _
        rw [this, zero_comp]
      rw [H.map_comp] at h0
      exact iso_ne_zero hX' (H.map i1 ≫ H.map p2) h0
    have hb : ∀ X', ∃ b : Ob.grp X' ⟶ H.obj (Ob.grp X'),
        (adj.{vC, vB, uC, uB}).counit.app (Ob.grp X') ≫ b = α.app (Ob.grp X') :=
      fun X' => coeq X' (hgrp X') _ (hα _)
    choose b hb using hb
    have bnat : ∀ X' Y' (f : Ob.grp X' ⟶ Ob.grp Y'), f ≫ b Y' = b X' ≫ H.map f := by
      intro X' Y' f
      apply epiG X' (hgrp Y')
      have n1 := (adj.{vC, vB, uC, uB}).counit.naturality f
      have n2 := α.naturality f
      simp only [Functor.id_map] at n1
      rw [← Category.assoc, ← n1, Category.assoc, hb, ← Category.assoc, hb, n2]
    have hαz : α.app (Ob.grp .zero) = 0 := by
      rw [← hb .zero, Subsingleton.elim (b .zero) 0, comp_zero]
    by_cases hp : H.obj .pt = .pt
    · -- Subcase IIb: `H pt = pt`.
      have Hpp : H.map (0 : Ob.pt ⟶ Ob.pt) = 0 := by
        rw [← comp_zero (f := (0 : Ob.pt ⟶ Ob.grp .zero)), H.map_comp,
          (sub_pt_grp hp hz).elim (H.map _) 0, zero_comp]
      have Hgp : ∀ X', H.map (0 : Ob.grp X' ⟶ Ob.pt) = 0 := by
        intro X'
        rw [← comp_zero (f := (0 : Ob.grp X' ⟶ Ob.pt)) (Z := Ob.pt), H.map_comp, Hpp, comp_zero]
      let ι : Ob.pt ⟶ H.obj .pt := eqToHom hp.symm
      let c : Ob.pt ⟶ H.obj .pt := if b .z2 ≫ H.map δ = 0 then 0 else ι
      have hstar : ∀ k : Ob.grp .z2 ⟶ Ob.pt, k ≫ c = b .z2 ≫ H.map k := by
        intro k
        by_cases hk : k = 0
        · subst hk; rw [zero_comp, Hgp, comp_zero]
        · have hkδ : k = δ := z2_two rfl k δ hk δ_ne_zero
          subst hkδ
          by_cases hc : b .z2 ≫ H.map δ = 0
          · simp only [c, if_pos hc, comp_zero, hc]
          · simp only [c, if_neg hc]
            apply z2_two hp _ _ _ hc
            intro h0
            apply δ_ne_zero
            have := h0 =≫ inv ι
            simpa [ι] using this
      let β : 𝟭 Ob ⟶ H :=
        { app := fun X => match X with
            | .pt => c
            | .grp X' => b X'
          naturality := by
            rintro (_|X') (_|Y') f
            · show f ≫ c = c ≫ H.map f
              rcases pt_pt_cases rfl rfl f with h | h
              · subst h; rw [zero_comp, Hpp, comp_zero]
              · have : f = 𝟙 _ :=
                  pt_pt_nonzero_eq rfl rfl f (𝟙 _) (iso_ne_zero rfl f) (id_ne_zero rfl)
                subst this; simp
            · show f ≫ b Y' = c ≫ H.map f
              exact (sub_pt_grp rfl (hgrp Y')).elim _ _
            · show f ≫ c = b X' ≫ H.map f
              apply sep hp
              intro h
              rw [← Category.assoc, hstar (h ≫ f), ← Category.assoc, bnat .z2 X' h,
                Category.assoc, ← H.map_comp]
            · exact bnat X' Y' f }
      refine ⟨β, ?_, ?_⟩
      · ext X
        rcases X with _ | X'
        · exact @Subsingleton.elim _ (sub_free_pt .zero hp) _ _
        · exact hb X'
      · intro β' hβ'
        have hβ'g : ∀ X', β'.app (Ob.grp X') = b X' := by
          intro X'
          apply epiG X' (hgrp X')
          rw [hb X']
          have := NatTrans.congr_app hβ' (Ob.grp X')
          simpa using this
        ext X
        rcases X with _ | X'
        · show β'.app .pt = c
          apply δ_cancel hp
          rw [hstar δ]
          have n := β'.naturality δ
          simp only [Functor.id_map] at n
          rw [n, hβ'g]
        · exact hβ'g X'
    · -- Subcase IIa: `H pt` is a group.
      have hαpt : α.app .pt = 0 := by
        have n := α.naturality (0 : Ob.grp .zero ⟶ Ob.pt)
        rw [hαz, zero_comp, FU_zero_pt] at n
        exact (Category.id_comp (α.app Ob.pt)).symm.trans n
      let β : 𝟭 Ob ⟶ H :=
        { app := fun X => match X with
            | .pt => 0
            | .grp X' => b X'
          naturality := by
            rintro (_|X') (_|Y') f
            · exact (sub_pt_grp rfl hp).elim _ _
            · exact (sub_pt_grp rfl (hgrp Y')).elim _ _
            · show f ≫ 0 = b X' ≫ H.map f
              apply epiG X' hp
              have n2 := α.naturality f
              rw [comp_zero, comp_zero, ← Category.assoc, hb, ← n2, hαpt, comp_zero]
            · exact bnat X' Y' f }
      refine ⟨β, ?_, ?_⟩
      · ext X
        rcases X with _ | X'
        · show (adj.{vC, vB, uC, uB}).counit.app Ob.pt ≫ 0 = α.app Ob.pt
          rw [comp_zero, hαpt]
        · exact hb X'
      · intro β' hβ'
        ext X
        rcases X with _ | X'
        · exact (sub_pt_grp rfl hp).elim _ _
        · apply epiG X' (hgrp X')
          rw [hb X']
          have := NatTrans.congr_app hβ' (Ob.grp X')
          simpa using this


/-- The canonical fork of `F ⊣ U` is a coequalizer in `B ⥤ B`. -/
noncomputable def colim :
    IsColimit (OMA.S_mo_500554_c2.canonicalFork (adj.{vC, vB, uC, uB})) :=
  Cofork.IsColimit.ofExistsUnique (fun s => by
    have hα : ∀ X, (UU.{uB, uC, vB, vC} ⋙ FF.{uB, uC, vC, vB}).map
        ((adj.{vC, vB, uC, uB}).counit.app X) ≫ s.π.app X =
        (adj.{vC, vB, uC, uB}).counit.app ((UU.{uB, uC, vB, vC} ⋙ FF.{uB, uC, vC, vB}).obj X) ≫
          s.π.app X := by
      intro X
      have := NatTrans.congr_app s.condition X
      simpa using this
    exact key s.pt s.π hα)

end OMA_mo_500554_c2_aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500554_c2.main) := by
  intro h
  exact OMA_mo_500554_c2_aux.not_epi
    (h OMA_mo_500554_c2_aux.RR OMA_mo_500554_c2_aux.UU OMA_mo_500554_c2_aux.FF
      OMA_mo_500554_c2_aux.FF' OMA_mo_500554_c2_aux.adj OMA_mo_500554_c2_aux.adj'
      OMA_mo_500554_c2_aux.colim)
