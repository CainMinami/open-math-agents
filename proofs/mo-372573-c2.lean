import OMAStatements.S_mo_372573_c2
import Mathlib

/-!
Proof of mo-372573-c2. The question https://mathoverflow.net/questions/372573 has no answer on its page; the argument
below is this edition's own.

Idea. (1) `W_ℓ(j)` is given by generators and relations, so a lax descent datum `(x, ξ)` in `X : D_ℓ^op ⥤ Cat` extends to
exactly one 2-natural transformation `W_ℓ ⟶ X`: a 1-morphism `u : 1 ⟶ j` goes to `X(u)(x)`, a 2-morphism `a` to
`X(a)_x`, and `ξ_v` to `X(v)(ξ)`; the relations of `W_ℓ` are the images under `X(w)` of the two equations of a datum.
(2) In `Δ_split ∘ Q` there is the datum `[0]` with `[1] ⟶ [0]`; let `θ` be the transformation that it classifies. For an
algebra `a : T x ⟶ x` and a map `f : [m] ⟶ [n]` of `Δ_split`, let `f'` be the restriction of `f` to the `m` elements below
the top, a map from the ordinal `m` to the ordinal `n + 1`. Then `T^m x ⟶ T^(n+1) x = T^n (T x) ⟶ T^n x`, first `F(f')` and
then `T^n a`, is the only possible value at `f` of an equivariant functor with `[0] ↦ x`, because
`f = (f' + [0]) ≫ (n + ([1] ⟶ [0]))`; the unit law and the associativity law of `a` say that this formula is functorial. So
evaluation at the datum is an isomorphism from `{Δ_split, F}` to the algebras. (3) Lax descent data of `F ∘ Q` are algebras.
The composite of the comparison functor of `θ` with the isomorphisms of (1) and (3) is the isomorphism of (2), so the
comparison functor is an isomorphism.
-/

open CategoryTheory OMA.S_mo_372573_c2

namespace OMA.P_mo_372573_c2

universe v u v₁ u₁ v₂ u₂

/-- A strict 2-functor `F : BΔ_a ⥤ Cat`, where `BΔ_a` is the one-object 2-category of the strict monoidal category
`(Δ_a, +, 0)`: the category `F(∗)`, a functor for every 1-morphism `n` of `BΔ_a`, a natural transformation for every
2-morphism, strictly compatible with vertical composition, with the unit `0`, with composition `m ∘ n = m + n` of
1-morphisms, and with horizontal composition `f ⊕ g` of 2-morphisms. -/
structure OFun where
  /-- The value at the unique object of `BΔ_a`. -/
  C : Type u
  [cat : Category.{v} C]
  /-- The value at a 1-morphism. -/
  act : ℕ → C ⥤ C
  /-- The value at a 2-morphism. -/
  act₂ : ∀ {m n : ℕ}, (Fin m →o Fin n) → (act m ⟶ act n)
  act₂_id : ∀ n : ℕ, act₂ (OrderHom.id : Fin n →o Fin n) = 𝟙 (act n)
  act₂_comp : ∀ {m n k : ℕ} (f : Fin m →o Fin n) (g : Fin n →o Fin k), act₂ (g.comp f) = act₂ f ≫ act₂ g
  act_zero : act 0 = 𝟭 C
  act_add : ∀ m n : ℕ, act (m + n) = act n ⋙ act m
  act₂_add : ∀ {m n m' n' : ℕ} (f : Fin m →o Fin n) (g : Fin m' →o Fin n'),
    act₂ (osum f g) = eqToHom (act_add m m') ≫ (act₂ g ◫ act₂ f) ≫ eqToHom (act_add n n').symm

instance (F : OFun.{v,u}) : Category.{v} F.C := F.cat

/-- A strict 2-natural transformation `W ⟶ F` between 2-functors `BΔ_a ⥤ Cat`. -/
structure ONat (W : OFun.{v₁, u₁}) (F : OFun.{v₂, u₂}) where
  /-- The component at the unique object. -/
  fn : W.C ⥤ F.C
  comm : ∀ n : ℕ, W.act n ⋙ fn = fn ⋙ F.act n
  comm₂ : ∀ {m n : ℕ} (f : Fin m →o Fin n), Functor.whiskerRight (W.act₂ f) fn =
    eqToHom (comm m) ≫ Functor.whiskerLeft fn (F.act₂ f) ≫ eqToHom (comm n).symm

/-- A modification between strict 2-natural transformations. -/
structure OMod {W : OFun.{v₁, u₁}} {F : OFun.{v₂, u₂}} (h k : ONat W F) where
  /-- The component at the unique object. -/
  nat : h.fn ⟶ k.fn
  comm : ∀ n : ℕ, Functor.whiskerLeft (W.act n) nat =
    eqToHom (h.comm n) ≫ Functor.whiskerRight nat (F.act n) ≫ eqToHom (k.comm n).symm

/-- Two modifications with the same component are equal. -/
def OMod.ext {W : OFun.{v₁, u₁}} {F : OFun.{v₂, u₂}} {h k : ONat W F} {a b : OMod h k}
    (e : a.nat = b.nat) : a = b := by
  cases a; cases b; cases e; rfl

/-- The category `[BΔ_a, Cat](W, F)` of strict 2-natural transformations and modifications. By definition it is the
limit `{W, F}` of `F` weighted by `W`. -/
instance (W : OFun.{v₁, u₁}) (F : OFun.{v₂, u₂}) : Category (ONat W F) where
  Hom := OMod
  id h := ⟨𝟙 h.fn, fun n => by ext x; simp⟩
  comp a b := ⟨a.nat ≫ b.nat, fun n => by
    have h1 := a.comm n
    have h2 := b.comm n
    ext x
    have h1 := congrArg (fun t => t.app x) h1
    have h2 := congrArg (fun t => t.app x) h2
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, eqToHom_app, Functor.whiskerRight_app] at h1 h2
    simp [h1, h2]⟩
  id_comp a := by apply OMod.ext; exact Category.id_comp _
  comp_id a := by apply OMod.ext; exact Category.comp_id _
  assoc a b c := by apply OMod.ext; exact Category.assoc _ _ _

/-- A lax co-coherence datum in `Cat`, `X₁ ⇄ X₂ ⇶ X₃` with five 2-cells. This is the same thing as a 2-functor
`D_ℓ^op ⥤ Cat`, where `D_ℓ^op` is the 2-category that gives the shape for lax co-coherence data. -/
structure OCo where
  /-- The first object. -/
  X₁ : Type u
  /-- The second object. -/
  X₂ : Type u
  /-- The third object. -/
  X₃ : Type u
  [cat₁ : Category.{v} X₁]
  [cat₂ : Category.{v} X₂]
  [cat₃ : Category.{v} X₃]
  /-- First arrow `X₁ ⟶ X₂`. -/
  d : X₁ ⥤ X₂
  /-- Second arrow `X₁ ⟶ X₂`. -/
  c : X₁ ⥤ X₂
  /-- The arrow back. -/
  e : X₂ ⥤ X₁
  /-- First arrow `X₂ ⟶ X₃`. -/
  p : X₂ ⥤ X₃
  /-- Second arrow `X₂ ⟶ X₃`. -/
  q : X₂ ⥤ X₃
  /-- Third arrow `X₂ ⟶ X₃`. -/
  r : X₂ ⥤ X₃
  /-- The 2-cell `1 ⟶ e d`. -/
  δ : 𝟭 X₁ ⟶ d ⋙ e
  /-- The 2-cell `e c ⟶ 1`. -/
  γ : c ⋙ e ⟶ 𝟭 X₁
  /-- The 2-cell `p d ⟶ q d`. -/
  κ : d ⋙ p ⟶ d ⋙ q
  /-- The 2-cell `q c ⟶ r c`. -/
  lam : c ⋙ q ⟶ c ⋙ r
  /-- The 2-cell `p c ⟶ r d`. -/
  ρ : c ⋙ p ⟶ d ⋙ r

instance (D : OCo.{v, u}) : Category.{v} D.X₁ := D.cat₁
instance (D : OCo.{v, u}) : Category.{v} D.X₂ := D.cat₂
instance (D : OCo.{v, u}) : Category.{v} D.X₃ := D.cat₃

/-- An object of the lax descent object of a lax co-coherence datum: an object `x` of `X₁` with a morphism
`ξ : d x ⟶ c x` subject to the associativity and the unit equation (an inserter followed by two equifiers). -/
structure ODesc (D : OCo.{v, u}) where
  /-- The object of `X₁`. -/
  obj : D.X₁
  /-- The inserted morphism. -/
  ξ : D.d.obj obj ⟶ D.c.obj obj
  assoc : D.p.map ξ ≫ D.ρ.app obj ≫ D.r.map ξ = D.κ.app obj ≫ D.q.map ξ ≫ D.lam.app obj
  unit : D.δ.app obj ≫ D.e.map ξ ≫ D.γ.app obj = 𝟙 obj

/-- A morphism of the lax descent object: a morphism of `X₁` compatible with the inserted morphisms. -/
structure ODescHom {D : OCo.{v, u}} (a b : ODesc D) where
  /-- The underlying morphism. -/
  hom : a.obj ⟶ b.obj
  comm : D.d.map hom ≫ b.ξ = a.ξ ≫ D.c.map hom

/-- Two morphisms of the lax descent object with the same underlying morphism are equal. -/
def ODescHom.ext {D : OCo.{v, u}} {a b : ODesc D} {f g : ODescHom a b} (e : f.hom = g.hom) : f = g := by
  cases f; cases g; cases e; rfl

/-- The lax descent object of a lax co-coherence datum `D` in `Cat`; it is the limit of `D : D_ℓ^op ⥤ Cat`
weighted by Lack's weight (Lack, Codescent objects and coherence, Propositions 2.1 and 2.2). -/
instance (D : OCo.{v, u}) : Category.{v} (ODesc D) where
  Hom := ODescHom
  id a := ⟨𝟙 a.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp f := by apply ODescHom.ext; exact Category.id_comp _
  comp_id f := by apply ODescHom.ext; exact Category.comp_id _
  assoc f g h := by apply ODescHom.ext; exact Category.assoc _ _ _

/-- The unit `1 ⟶ T` of the monad classified by `F : BΔ_a ⥤ Cat`, where `T = F(1)`: the image of `0 ⟶ 1`. -/
def OFun.unit (F : OFun.{v, u}) : 𝟭 F.C ⟶ F.act 1 :=
  eqToHom F.act_zero.symm ≫ F.act₂ (collapse 0)

/-- The multiplication `T T ⟶ T` of the monad classified by `F : BΔ_a ⥤ Cat`: the image of `2 ⟶ 1`. -/
def OFun.mult (F : OFun.{v, u}) : F.act 1 ⋙ F.act 1 ⟶ F.act 1 :=
  eqToHom (F.act_add 1 1).symm ≫ F.act₂ (collapse 2)

/-- The unfolding `F ∘ Q` of a 2-functor `F : BΔ_a ⥤ Cat`, where `Q : D_ℓ^op ⥤ BΔ_a` is the 2-functor sending the
three objects to `∗`, the arrows `d, p` to `1`, the arrows `c, e, q, r` to the identity `0`, the 2-cell `δ` to
`0 ⟶ 1`, the 2-cell `κ` to `2 ⟶ 1` and the other 2-cells to identities. It is the diagram `C ⇄ C ⇶ C` of the
question, with arrows `T, 1, 1` and `T, 1, 1`, and with the unit and the multiplication as its 2-cells. -/
def OFun.unfold (F : OFun.{v, u}) : OCo.{v, u} where
  X₁ := F.C
  X₂ := F.C
  X₃ := F.C
  d := F.act 1
  c := 𝟭 F.C
  e := 𝟭 F.C
  p := F.act 1
  q := 𝟭 F.C
  r := 𝟭 F.C
  δ := F.unit ≫ (Functor.rightUnitor _).inv
  γ := (Functor.leftUnitor _).hom
  κ := F.mult ≫ (Functor.rightUnitor _).inv
  lam := 𝟙 _
  ρ := (Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv

/-- The action of a 2-natural transformation `h : W ⟶ F` on lax descent data, `x ↦ h(x)` and `ξ ↦ h(ξ)`. For a fixed
`u` in the lax descent object of `W ∘ Q` this is a functor from `{W, F}` to the lax descent object of `F ∘ Q`. -/
def oeval {W : OFun.{v₁, u₁}} (w : ODesc W.unfold) (F : OFun.{v₂, u₂}) :
    ONat W F ⥤ ODesc F.unfold where
  obj h :=
    { obj := h.fn.obj w.obj
      ξ := eqToHom (CategoryTheory.Functor.congr_obj (h.comm 1) w.obj).symm ≫ h.fn.map w.ξ
      assoc := by
        obtain ⟨x, ξ, ha, hu⟩ := w
        change W.C at x
        change (W.act 1).obj x ⟶ x at ξ
        change (W.act 1).map ξ ≫ (𝟙 _ ≫ 𝟙 _) ≫ ξ = (W.mult.app x ≫ 𝟙 _) ≫ ξ ≫ 𝟙 _ at ha
        change (F.act 1).map (eqToHom _ ≫ h.fn.map ξ) ≫ (𝟙 _ ≫ 𝟙 _) ≫ (eqToHom _ ≫ h.fn.map ξ) =
          (F.mult.app (h.fn.obj x) ≫ 𝟙 _) ≫ (eqToHom _ ≫ h.fn.map ξ) ≫ 𝟙 _
        have h1 := congrArg h.fn.map ha
        have h2 := CategoryTheory.Functor.congr_hom (h.comm 1) ξ
        have h3 := congrArg (fun t => t.app x) (h.comm₂ (collapse 2))
        simp only [OFun.mult, Functor.map_comp, NatTrans.comp_app, eqToHom_app,
          Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_map, eqToHom_map,
          Category.id_comp, Category.comp_id, Category.assoc] at h1 h2 h3 ⊢
        rw [h2, h3] at h1
        rw [← cancel_epi (eqToHom (show h.fn.obj ((W.act 1).obj ((W.act 1).obj x)) =
          (F.act 1).obj ((F.act 1).obj (h.fn.obj x)) from
            (CategoryTheory.Functor.congr_obj (h.comm 1) _).trans
              (congrArg (F.act 1).obj (CategoryTheory.Functor.congr_obj (h.comm 1) _))))]
        simpa using h1
      unit := by
        obtain ⟨x, ξ, ha, hu⟩ := w
        change W.C at x
        change (W.act 1).obj x ⟶ x at ξ
        change (W.unit.app x ≫ 𝟙 _) ≫ ξ ≫ 𝟙 _ = 𝟙 x at hu
        change (F.unit.app (h.fn.obj x) ≫ 𝟙 _) ≫ (eqToHom _ ≫ h.fn.map ξ) ≫ 𝟙 _ = 𝟙 (h.fn.obj x)
        have h1 := congrArg h.fn.map hu
        have h3 := congrArg (fun t => t.app x) (h.comm₂ (collapse 0))
        simp only [OFun.unit, Functor.map_comp, NatTrans.comp_app, eqToHom_app,
          Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_map, eqToHom_map,
          Category.id_comp, Category.comp_id, Category.assoc, Functor.map_id] at h1 h3 ⊢
        rw [h3] at h1
        simpa using h1 }
  map {h k} θ :=
    { hom := θ.nat.app w.obj
      comm := by
        obtain ⟨x, ξ, ha, hu⟩ := w
        change W.C at x
        change (W.act 1).obj x ⟶ x at ξ
        change (F.act 1).map (θ.nat.app x) ≫ (eqToHom _ ≫ k.fn.map ξ) =
          (eqToHom _ ≫ h.fn.map ξ) ≫ θ.nat.app x
        have h1 := congrArg (fun t => t.app x) (θ.comm 1)
        have h2 := θ.nat.naturality ξ
        simp only [NatTrans.comp_app, eqToHom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h1
        rw [Category.assoc, h2, h1]
        simp }
  map_id h := rfl
  map_comp f g := rfl

/-- A 2-functor on `BΔ_a` with its one object left implicit. -/
def toOld (F : CatFunctor.{v, u} BDelta) : OFun.{v, u} where
  C := F.C ()
  act n := F.pow n
  act₂ f := F.pow₂ f
  act₂_id := F.pow₂_id
  act₂_comp := F.pow₂_comp
  act_zero := F.pow_zero
  act_add := F.pow_add
  act₂_add {m n m' n'} f g := by
    have h : osum f g = (osum (oid n) g).comp (osum f (oid m')) := osum_comp f (oid n) (oid m') g
    rw [h, F.pow₂_comp]
    ext x
    rw [NatTrans.comp_app, F.pow₂_left, F.pow₂_right]
    simp [NatTrans.hcomp_app]

/-- The weight `Δ_split`. -/
def oW : OFun.{0, 0} := toOld splitWeight

section gen
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

lemma isCatIso_of (Φ : A ⥤ B) (hinj : Function.Injective Φ.obj) (g : B → A) (hg : ∀ b, Φ.obj (g b) = b)
    (hf : ∀ {a b : A} (f f' : a ⟶ b), Φ.map f = Φ.map f' → f = f')
    (hfull : ∀ {a b : A} (f : Φ.obj a ⟶ Φ.obj b), ∃ f' : a ⟶ b, Φ.map f' = f) : IsCatIso Φ := by
  choose l hl using @hfull
  refine ⟨{ obj := g
            map := fun {a b} f => l (eqToHom (hg a) ≫ f ≫ eqToHom (hg b).symm)
            map_id := fun a => by apply hf; rw [hl]; simp
            map_comp := fun f f' => by apply hf; rw [hl, Φ.map_comp, hl, hl]; simp }, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun a => hinj (hg _)) (fun a b f => ?_)
    apply hf
    simp only [Functor.comp_map, Functor.id_map, Φ.map_comp, eqToHom_map]
    rw [hl]
  · refine CategoryTheory.Functor.ext (fun a => hg _) (fun a b f => ?_)
    simp only [Functor.comp_map, Functor.id_map]
    rw [hl]
end gen

variable (F : OFun.{v, u})

lemma add_obj (m n : ℕ) (x : F.C) : (F.act (m + n)).obj x = (F.act m).obj ((F.act n).obj x) :=
  CategoryTheory.Functor.congr_obj (F.act_add m n) x

lemma add_map (m n : ℕ) {x y : F.C} (f : x ⟶ y) : (F.act (m + n)).map f =
    eqToHom (add_obj F m n x) ≫ (F.act m).map ((F.act n).map f) ≫ eqToHom (add_obj F m n y).symm :=
  CategoryTheory.Functor.congr_hom (F.act_add m n) f

lemma zero_obj (x : F.C) : (F.act 0).obj x = x := CategoryTheory.Functor.congr_obj F.act_zero x

lemma zero_map {x y : F.C} (f : x ⟶ y) : (F.act 0).map f =
    eqToHom (zero_obj F x) ≫ f ≫ eqToHom (zero_obj F y).symm :=
  CategoryTheory.Functor.congr_hom F.act_zero f

lemma add₂ {m n m' n' : ℕ} (f : Fin m →o Fin n) (g : Fin m' →o Fin n') (x : F.C) :
    (F.act₂ (osum f g)).app x = eqToHom (add_obj F m m' x) ≫ (F.act₂ f).app ((F.act m').obj x) ≫
      (F.act n).map ((F.act₂ g).app x) ≫ eqToHom (add_obj F n n' x).symm := by
  rw [F.act₂_add]
  simp [NatTrans.hcomp_app]

lemma olt {m n m' n' : ℕ} (f : Fin m →o Fin n) (g : Fin m' →o Fin n') (i : Fin (m + m')) (h : i.val < m) :
    (osum f g i).val = (f ⟨i.val, h⟩).val := congrArg Fin.val (dif_pos h)

lemma oge {m n m' n' : ℕ} (f : Fin m →o Fin n) (g : Fin m' →o Fin n') (i : Fin (m + m'))
    (h : ¬ i.val < m) : (osum f g i).val = n + (g ⟨i.val - m, by omega⟩).val := congrArg Fin.val (dif_neg h)

/-- The restriction of a morphism of `Δ_split` to the elements below the top. -/
def res {m n : ℕ} (f : (⟨m⟩ : SplitOrd) ⟶ ⟨n⟩) : Fin m →o Fin (n + 1) where
  toFun i := f.map i.castSucc
  monotone' i j h := f.map.monotone (by simpa using h)

lemma fold_eq {m n : ℕ} (f : (⟨m⟩ : SplitOrd) ⟶ ⟨n⟩) (i : Fin (m + 1)) :
    (f.map i).val = (osum (m := n) (n := n) OrderHom.id (collapse 2)
      (osum (m' := 1) (n' := 1) (res f) OrderHom.id i)).val := by
  by_cases hi : i.val < m
  · have h3 : (osum (m' := 1) (n' := 1) (res f) OrderHom.id i).val = (f.map i).val := olt _ _ i hi
    have h4 := (f.map i).isLt
    change _ < n + 1 at h4
    by_cases h5 : (osum (m' := 1) (n' := 1) (res f) OrderHom.id i).val < n
    · exact ((olt OrderHom.id (collapse 2) _ h5).trans h3).symm
    · refine Eq.trans ?_ (oge OrderHom.id (collapse 2) _ h5).symm
      change _ = n + 0
      omega
  · have hj2 : i = Fin.last m := by apply Fin.ext; simp; omega
    have hg : (f.map (Fin.last m)).val = n := congrArg Fin.val f.map_last
    have h3 : (osum (m' := 1) (n' := 1) (res f) OrderHom.id i).val = (n + 1) + (i.val - m) := oge _ _ i hi
    have h5 : ¬ (osum (m' := 1) (n' := 1) (res f) OrderHom.id i).val < n := by omega
    refine Eq.trans ?_ (oge OrderHom.id (collapse 2) _ h5).symm
    have hg2 : (f.map i).val = n := by rw [hj2]; exact hg
    exact hg2

section clean
variable (x : F.C) (a : (F.act 1).obj x ⟶ x)

/-- The value on a morphism of `Δ_split` of the functor classified by an algebra. -/
def ex {m n : ℕ} (f : (⟨m⟩ : SplitOrd) ⟶ ⟨n⟩) : (F.act m).obj x ⟶ (F.act n).obj x :=
  (F.act₂ (res f)).app x ≫ eqToHom (add_obj F n 1 x) ≫ (F.act n).map a

lemma ex_id (hu : (F.act₂ (collapse 0)).app x ≫ a = eqToHom (zero_obj F x)) (n : ℕ) :
    ex F x a (𝟙 (⟨n⟩ : SplitOrd)) = 𝟙 _ := by
  have h : res (𝟙 (⟨n⟩ : SplitOrd)) = osum (OrderHom.id : Fin n →o Fin n) (collapse 0) := by
    ext i
    have hi : i.val < n := i.isLt
    exact (olt (OrderHom.id : Fin n →o Fin n) (collapse 0) i hi).symm
  have h2 := add₂ F (OrderHom.id : Fin n →o Fin n) (collapse 0) x
  unfold ex
  rw [h]
  erw [h2]
  simp only [F.act₂_id, NatTrans.id_app, Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl]
  rw [← Functor.map_comp, hu, eqToHom_map, eqToHom_trans, eqToHom_refl]

lemma ex_comp (ha : (F.act₂ (collapse 2)).app x ≫ a =
    eqToHom (add_obj F 1 1 x) ≫ (F.act 1).map a ≫ a) {m n p : ℕ}
    (f : (⟨m⟩ : SplitOrd) ⟶ ⟨n⟩) (g : (⟨n⟩ : SplitOrd) ⟶ ⟨p⟩) :
    ex F x a (f ≫ g) = ex F x a f ≫ ex F x a g := by
  have h : res (f ≫ g) = ((osum (m := p) (n := p) OrderHom.id (collapse 2)).comp
      (osum (m' := 1) (n' := 1) (res g) OrderHom.id)).comp (res f) := by
    ext i
    exact fold_eq g (f.map i.castSucc)
  unfold ex
  rw [h, F.act₂_comp, F.act₂_comp]
  simp only [NatTrans.comp_app, Category.assoc]
  congr 1
  have e1 : (F.act₂ (osum (m' := 1) (n' := 1) (res g) OrderHom.id)).app x = eqToHom (add_obj F n 1 x) ≫
      (F.act₂ (res g)).app ((F.act 1).obj x) ≫ eqToHom (add_obj F (p + 1) 1 x).symm := by
    rw [add₂, F.act₂_id, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have e2 : (F.act₂ (osum (m := p) (n := p) OrderHom.id (collapse 2))).app x =
      eqToHom (add_obj F p (1 + 1) x) ≫
      (F.act p).map ((F.act₂ (collapse 2)).app x) ≫ eqToHom (add_obj F p 1 x).symm := by
    rw [add₂, F.act₂_id, NatTrans.id_app, Category.id_comp]
  have e3 : (F.act p).map ((F.act₂ (collapse 2)).app x) ≫ (F.act p).map a =
      eqToHom (congrArg (F.act p).obj (add_obj F 1 1 x)) ≫ (F.act p).map ((F.act 1).map a) ≫
        (F.act p).map a := by
    rw [← Functor.map_comp, ha, Functor.map_comp, Functor.map_comp, eqToHom_map]
  rw [(F.act₂ (res g)).naturality_assoc a, add_map F p 1, e1]
  erw [e2]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, e3]

lemma ex_osum {m n k l : ℕ} (φ : Fin k →o Fin l) (g : (⟨m⟩ : SplitOrd) ⟶ ⟨n⟩)
    (f : (⟨k + m⟩ : SplitOrd) ⟶ ⟨l + n⟩) (h : res f = osum φ (res g)) :
    ex F x a f = eqToHom (add_obj F k m x) ≫ (F.act₂ φ).app _ ≫ (F.act l).map (ex F x a g) ≫
      eqToHom (add_obj F l n x).symm := by
  unfold ex
  rw [h]
  erw [add₂ F φ (res g) x]
  rw [add_map F l n]
  simp only [Category.assoc, Functor.map_comp, eqToHom_map, eqToHom_trans_assoc]

lemma ex_natural (y : F.C) (b : (F.act 1).obj y ⟶ y) (t : x ⟶ y) (ht : (F.act 1).map t ≫ b = a ≫ t)
    {m n : ℕ} (f : (⟨m⟩ : SplitOrd) ⟶ ⟨n⟩) :
    ex F x a f ≫ (F.act n).map t = (F.act m).map t ≫ ex F y b f := by
  unfold ex
  rw [(F.act₂ (res f)).naturality_assoc t, add_map F n 1]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp, ← Functor.map_comp, ht]

end clean

lemma res_left (k : ℕ) {m n : ℕ} (g : (⟨m⟩ : SplitOrd) ⟶ ⟨n⟩) :
    res (splitLeft k g) = osum (OrderHom.id : Fin k →o Fin k) (res g) := by
  ext i
  rfl

lemma res_right {k l : ℕ} (φ : Fin k →o Fin l) (m : ℕ) :
    res (splitRight φ ⟨m⟩) = osum φ (res (𝟙 (⟨m⟩ : SplitOrd))) := by
  ext i
  rfl

lemma comm₂_iff {W : OFun.{v₁, u₁}} (fn : W.C ⥤ F.C) (c : ∀ n, W.act n ⋙ fn = fn ⋙ F.act n) {m n : ℕ}
    (f : Fin m →o Fin n) : (Functor.whiskerRight (W.act₂ f) fn =
      eqToHom (c m) ≫ Functor.whiskerLeft fn (F.act₂ f) ≫ eqToHom (c n).symm) ↔
    ∀ s : W.C, fn.map ((W.act₂ f).app s) = eqToHom (CategoryTheory.Functor.congr_obj (c m) s) ≫
      (F.act₂ f).app (fn.obj s) ≫ eqToHom (CategoryTheory.Functor.congr_obj (c n) s).symm := by
  constructor
  · intro h s
    simpa using congrArg (fun t => t.app s) h
  · intro h
    ext s
    simpa using h s

lemma modif_iff {W : OFun.{v₁, u₁}} {h k : ONat W F} (nat : h.fn ⟶ k.fn) (n : ℕ) :
    (Functor.whiskerLeft (W.act n) nat =
      eqToHom (h.comm n) ≫ Functor.whiskerRight nat (F.act n) ≫ eqToHom (k.comm n).symm) ↔
    ∀ s : W.C, nat.app ((W.act n).obj s) = eqToHom (CategoryTheory.Functor.congr_obj (h.comm n) s) ≫
      (F.act n).map (nat.app s) ≫ eqToHom (CategoryTheory.Functor.congr_obj (k.comm n) s).symm := by
  constructor
  · intro h s
    simpa using congrArg (fun t => t.app s) h
  · intro h
    ext s
    simpa using h s

variable {F}

/-- A functor on `Δ_split` strictly compatible with the actions, with clean types. -/
structure EF (F : OFun.{v, u}) where
  /-- The functor. -/
  G : SplitOrd ⥤ F.C
  co : ∀ (n : ℕ) (s : SplitOrd), G.obj ⟨n + s.top⟩ = (F.act n).obj (G.obj s)
  cm : ∀ (n : ℕ) {s t : SplitOrd} (f : s ⟶ t), G.map (splitLeft n f) =
    eqToHom (co n s) ≫ (F.act n).map (G.map f) ≫ eqToHom (co n t).symm
  cr : ∀ {m n : ℕ} (f : Fin m →o Fin n) (s : SplitOrd), G.map (splitRight f s) =
    eqToHom (co m s) ≫ (F.act₂ f).app (G.obj s) ≫ eqToHom (co n s).symm

/-- Forget. -/
def toEF (h : ONat oW F) : EF F where
  G := h.fn
  co n s := CategoryTheory.Functor.congr_obj (h.comm n) s
  cm n {s t} f := CategoryTheory.Functor.congr_hom (h.comm n) f
  cr {m n} f s := (comm₂_iff F h.fn h.comm f).1 (h.comm₂ f) s

lemma EF.comm (h : EF F) (n : ℕ) : oW.act n ⋙ h.G = h.G ⋙ F.act n :=
  CategoryTheory.Functor.ext (fun s => h.co n s) (fun _ _ f => h.cm n f)

/-- Build. -/
def ofEF (h : EF F) : ONat oW F where
  fn := h.G
  comm := h.comm
  comm₂ {m n} f := (comm₂_iff F (W := oW) h.G h.comm f).2 (fun s => h.cr f s)

/-- The map `[1] ⟶ [0]`. -/
def sig : (⟨1⟩ : SplitOrd) ⟶ ⟨0⟩ where
  map := collapse 2
  map_last := rfl

lemma to_zero_ext {s : SplitOrd} (f g : s ⟶ ⟨0⟩) : f = g := by
  refine SplitHom.ext (OrderHom.ext _ _ (funext fun i => ?_))
  exact Subsingleton.elim (α := Fin 1) _ _

/-- The universal lax descent datum in `Δ_split`. -/
def w0 : ODesc oW.unfold where
  obj := (⟨0⟩ : SplitOrd)
  ξ := sig
  assoc := to_zero_ext _ _
  unit := to_zero_ext _ _

lemma factor {m n : ℕ} (f : (⟨m⟩ : SplitOrd) ⟶ ⟨n⟩) :
    f = splitRight (res f) ⟨0⟩ ≫ splitLeft n sig :=
  SplitHom.ext (OrderHom.ext _ _ (funext fun i => Fin.ext (fold_eq f i)))

/-- The object of an equivariant functor. -/
def EF.x (h : EF F) : F.C := h.G.obj ⟨0⟩

/-- The algebra structure of an equivariant functor. -/
def EF.a (h : EF F) : (F.act 1).obj (h.G.obj ⟨0⟩) ⟶ h.G.obj ⟨0⟩ := eqToHom (h.co 1 ⟨0⟩).symm ≫ h.G.map sig

lemma EF.map_eq (h : EF F) {m n : ℕ} (f : (⟨m⟩ : SplitOrd) ⟶ ⟨n⟩) :
    h.G.map f = eqToHom (h.co m ⟨0⟩) ≫ ex F (h.G.obj ⟨0⟩) h.a f ≫ eqToHom (h.co n ⟨0⟩).symm := by
  have h1 := h.cr (res f) ⟨0⟩
  have h2 := h.cm n sig
  have h0 : h.G.map f = h.G.map (splitRight (res f) ⟨0⟩) ≫ h.G.map (splitLeft n sig) :=
    (congrArg h.G.map (factor f)).trans (h.G.map_comp _ _)
  rw [h0, h1, h2]
  unfold ex EF.a
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]

lemma desc_unit (x : F.C) (a : (F.act 1).obj x ⟶ x) (h : (F.unit.app x ≫ 𝟙 _) ≫ a ≫ 𝟙 _ = 𝟙 x) :
    (F.act₂ (collapse 0)).app x ≫ a = eqToHom (zero_obj F x) := by
  simp only [OFun.unit, NatTrans.comp_app, eqToHom_app, Category.comp_id, Category.assoc] at h
  rw [eqToHom_comp_iff] at h
  simpa using h

lemma desc_assoc (x : F.C) (a : (F.act 1).obj x ⟶ x)
    (h : (F.act 1).map a ≫ (𝟙 _ ≫ 𝟙 _) ≫ a = (F.mult.app x ≫ 𝟙 _) ≫ a ≫ 𝟙 _) :
    (F.act₂ (collapse 2)).app x ≫ a = eqToHom (add_obj F 1 1 x) ≫ (F.act 1).map a ≫ a := by
  simp only [OFun.mult, NatTrans.comp_app, eqToHom_app, Category.comp_id, Category.assoc,
    Category.id_comp] at h
  rw [h]
  simp

/-- The equivariant functor classified by an algebra. -/
def build (x : F.C) (a : (F.act 1).obj x ⟶ x) (hu : (F.act₂ (collapse 0)).app x ≫ a = eqToHom (zero_obj F x))
    (ha : (F.act₂ (collapse 2)).app x ≫ a = eqToHom (add_obj F 1 1 x) ≫ (F.act 1).map a ≫ a) : EF F where
  G :=
    { obj := fun s => (F.act s.top).obj x
      map := fun f => ex F x a f
      map_id := fun s => ex_id F x a hu s.top
      map_comp := fun f g => ex_comp F x a ha f g }
  co n s := add_obj F n s.top x
  cm n {s t} f := by
    have h := ex_osum F x a (OrderHom.id : Fin n →o Fin n) f (splitLeft n f) (res_left n f)
    rw [F.act₂_id, NatTrans.id_app, Category.id_comp] at h
    exact h
  cr {m n} f s := by
    have h := ex_osum F x a f (𝟙 (⟨s.top⟩ : SplitOrd)) (splitRight f s) (res_right f s.top)
    rw [ex_id F x a hu, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h

lemma odesc_ext {d d' : ODesc F.unfold} (h : d.obj = d'.obj) (h' : HEq d.ξ d'.ξ) : d = d' := by
  obtain ⟨x, a, h1, h2⟩ := d
  obtain ⟨x', a', h1', h2'⟩ := d'
  cases h
  cases h'
  rfl

lemma ex_sig (x : F.C) (a : (F.act 1).obj x ⟶ x) : HEq (ex F x a sig) a := by
  unfold ex
  have h : res sig = (OrderHom.id : Fin 1 →o Fin 1) := by
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [h, zero_map]
  have h2 : (F.act₂ (OrderHom.id : Fin 1 →o Fin 1)).app x = 𝟙 ((F.act 1).obj x) := by
    rw [F.act₂_id, NatTrans.id_app]
  erw [h2, Category.id_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact comp_eqToHom_heq _ _

lemma ef_ext {h h' : EF F} (hx : h.G.obj ⟨0⟩ = h'.G.obj ⟨0⟩) (ha : HEq h.a h'.a) : h.G = h'.G := by
  have gen : ∀ (x y : F.C) (a : (F.act 1).obj x ⟶ x) (b : (F.act 1).obj y ⟶ y) (_ : x = y) (_ : HEq a b)
      {m n : ℕ} (f : (⟨m⟩ : SplitOrd) ⟶ ⟨n⟩), HEq (ex F x a f) (ex F y b f) := by
    rintro x _ a _ rfl h m n f
    cases h
    rfl
  refine CategoryTheory.Functor.hext (fun s => (h.co s.top ⟨0⟩).trans
    ((congrArg (F.act s.top).obj hx).trans (h'.co s.top ⟨0⟩).symm)) (fun s t f => ?_)
  rw [h.map_eq f, h'.map_eq f]
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  refine HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  exact gen _ _ _ _ hx ha f

lemma twoNat_ext {h h' : ONat oW F} (e : (toEF h).G = (toEF h').G) : h = h' := by
  obtain ⟨G, _, _⟩ := h
  obtain ⟨G', _, _⟩ := h'
  have e2 : G = G' := e
  subst e2
  rfl

/-- The modification determined by a morphism of algebras. -/
def buildHom {h k : ONat oW F} (t : (toEF h).G.obj ⟨0⟩ ⟶ (toEF k).G.obj ⟨0⟩)
    (ht : (F.act 1).map t ≫ (toEF k).a = (toEF h).a ≫ t) : h ⟶ k where
  nat :=
    { app := fun s => eqToHom ((toEF h).co s.top ⟨0⟩) ≫ (F.act s.top).map t ≫
        eqToHom ((toEF k).co s.top ⟨0⟩).symm
      naturality := by
        have key : ∀ (a b : SplitOrd) (f : a ⟶ b), (toEF h).G.map f ≫
            eqToHom ((toEF h).co b.top ⟨0⟩) ≫ (F.act b.top).map t ≫ eqToHom ((toEF k).co b.top ⟨0⟩).symm =
            (eqToHom ((toEF h).co a.top ⟨0⟩) ≫ (F.act a.top).map t ≫ eqToHom ((toEF k).co a.top ⟨0⟩).symm) ≫
              (toEF k).G.map f := by
          intro a b f
          have h3 := ex_natural F _ (toEF h).a _ (toEF k).a t ht f
          rw [(toEF h).map_eq f, (toEF k).map_eq f]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [reassoc_of% h3]
        exact key }
  comm n := by
    refine (modif_iff F _ n).2 ?_
    have key : ∀ s : SplitOrd, eqToHom ((toEF h).co (n + s.top) ⟨0⟩) ≫ (F.act (n + s.top)).map t ≫
        eqToHom ((toEF k).co (n + s.top) ⟨0⟩).symm = eqToHom ((toEF h).co n s) ≫
        (F.act n).map (eqToHom ((toEF h).co s.top ⟨0⟩) ≫ (F.act s.top).map t ≫
          eqToHom ((toEF k).co s.top ⟨0⟩).symm) ≫ eqToHom ((toEF k).co n s).symm := by
      intro s
      rw [add_map]
      simp only [Category.assoc, Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]
    exact key

lemma oeval_w0 (F : OFun.{v, u}) : IsCatIso (oeval w0 F) := by
  refine isCatIso_of _ ?_ (fun d => ofEF (build d.obj d.ξ (desc_unit d.obj d.ξ d.unit)
    (desc_assoc d.obj d.ξ d.assoc))) ?_ ?_ ?_
  · intro h h' e
    have hx : (toEF h).G.obj ⟨0⟩ = (toEF h').G.obj ⟨0⟩ := congrArg ODesc.obj e
    have ha : HEq (toEF h).a (toEF h').a := by
      have gen : ∀ d d' : ODesc F.unfold, d = d' → HEq d.ξ d'.ξ := by
        rintro d _ rfl
        rfl
      exact gen _ _ e
    exact twoNat_ext (ef_ext hx ha)
  · intro d
    have h1 : ((build d.obj d.ξ (desc_unit d.obj d.ξ d.unit) (desc_assoc d.obj d.ξ d.assoc)).a) =
      eqToHom (add_obj F 1 0 d.obj).symm ≫ ex F d.obj d.ξ sig := rfl
    refine odesc_ext (zero_obj F d.obj) ?_
    exact (heq_of_eq h1).trans ((eqToHom_comp_heq _ _).trans (ex_sig d.obj d.ξ))
  · intro h k θ θ' e
    apply OMod.ext
    have e2 : θ.nat.app (⟨0⟩ : SplitOrd) = θ'.nat.app (⟨0⟩ : SplitOrd) := congrArg ODescHom.hom e
    refine NatTrans.ext (funext fun s => ?_)
    have h1 := (modif_iff F θ.nat (SplitOrd.top s)).1 (θ.comm _) (⟨0⟩ : SplitOrd)
    have h2 := (modif_iff F θ'.nat (SplitOrd.top s)).1 (θ'.comm _) (⟨0⟩ : SplitOrd)
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [e2]
  · intro h k t
    refine ⟨buildHom t.hom t.comm, ?_⟩
    apply ODescHom.ext
    have key : ∀ (x y : F.C) (t : x ⟶ y) (h1 : x = (F.act 0).obj x) (h2 : (F.act 0).obj y = y),
        eqToHom h1 ≫ (F.act 0).map t ≫ eqToHom h2 = t := by
      intro x y t h1 h2
      rw [zero_map]
      simp
    exact key _ _ t.hom _ _



section heq
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

lemma map_heq (G : A ⥤ B) {x y x' y' : A} (hx : x = x') (hy : y = y') {f : x ⟶ y} {f' : x' ⟶ y'} (h : HEq f f') :
    HEq (G.map f) (G.map f') := by
  cases hx; cases hy; cases h; rfl

lemma functor_heq {G G' : A ⥤ B} (h : G = G') {x y : A} (f : x ⟶ y) : HEq (G.map f) (G'.map f) := by
  cases h; rfl

lemma id_heq {x y : A} (h : x = y) : HEq (𝟙 x) (𝟙 y) := by cases h; rfl

lemma eqToHom_heq {x y z : A} (h : x = y) (h' : x = z) : HEq (eqToHom h) (𝟙 z) := by
  cases h; cases h'; rfl

lemma app_heq (t : A → B) {S T : A ⥤ B} (a : S ⟶ T) {x y : A} (h : x = y) : HEq (a.app x) (a.app y) := by
  cases h; rfl

lemma comp_id_heq {x y z : A} (f : x ⟶ y) {g : y ⟶ z} (h : y = z) (hg : HEq g (𝟙 z)) : HEq (f ≫ g) f := by
  cases h; cases hg; exact heq_of_eq (Category.comp_id f)

lemma id_comp_heq {x y z : A} {g : x ⟶ y} (f : y ⟶ z) (h : x = y) (hg : HEq g (𝟙 y)) : HEq (g ≫ f) f := by
  cases h; cases hg; exact heq_of_eq (Category.id_comp f)
end heq

lemma isCatIso_comp {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u} [Category.{v} C]
    {Φ : A ⥤ B} {Ψ : B ⥤ C} (h : IsCatIso Φ) (k : IsCatIso Ψ) : IsCatIso (Φ ⋙ Ψ) := by
  obtain ⟨Φ', h1, h2⟩ := h
  obtain ⟨Ψ', k1, k2⟩ := k
  refine ⟨Ψ' ⋙ Φ', ?_, ?_⟩
  · calc (Φ ⋙ Ψ) ⋙ Ψ' ⋙ Φ' = Φ ⋙ (Ψ ⋙ Ψ') ⋙ Φ' := rfl
      _ = 𝟭 A := by rw [k1]; exact h1
  · calc (Ψ' ⋙ Φ') ⋙ Φ ⋙ Ψ = Ψ' ⋙ (Φ' ⋙ Φ) ⋙ Ψ := rfl
      _ = 𝟭 C := by rw [h2]; exact k2

lemma isCatIso_cancel {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u} [Category.{v} C]
    {Φ : A ⥤ B} {Ψ : B ⥤ C} (h : IsCatIso (Φ ⋙ Ψ)) (k : IsCatIso Ψ) : IsCatIso Φ := by
  obtain ⟨Ψ', k1, k2⟩ := k
  have h' := isCatIso_comp h ⟨Ψ, k2, k1⟩
  have e : (Φ ⋙ Ψ) ⋙ Ψ' = Φ := by
    calc (Φ ⋙ Ψ) ⋙ Ψ' = Φ ⋙ (Ψ ⋙ Ψ') := rfl
      _ = Φ := by rw [k1]; rfl
  rwa [e] at h'

/-- Repackaging of 2-natural transformations. -/
def repack (W : CatFunctor.{v₁, u₁} BDelta) (F : CatFunctor.{v, u} BDelta) :
    TwoNat W F ⥤ ONat (toOld W) (toOld F) where
  obj h :=
    { fn := h.fn ()
      comm := fun n => h.comm (i := ()) (j := ()) n
      comm₂ := fun {m n} f => (conj_eqToHom_iff_heq' _ _ _ _).2 (h.comm₂ (i := ()) (j := ()) (f := m) (g := n) f) }
  map {h k} m :=
    { nat := m.nat ()
      comm := fun n => (conj_eqToHom_iff_heq' _ _ _ _).2 (m.comm (i := ()) (j := ()) n) }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma repack_iso (W : CatFunctor.{v₁, u₁} BDelta) (F : CatFunctor.{v, u} BDelta) : IsCatIso (repack W F) :=
  ⟨{ obj := fun h =>
      { fn := fun _ => h.fn
        comm := fun {_ _} n => h.comm n
        comm₂ := fun {_ _ m n} f => (conj_eqToHom_iff_heq' _ _ _ _).1 (h.comm₂ (m := m) (n := n) f) }
     map := fun {h k} m =>
      { nat := fun _ => m.nat
        comm := fun {_ _} n => (conj_eqToHom_iff_heq' _ _ _ _).1 (m.comm n) }
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl }, rfl, rfl⟩

section algebras
variable (F : CatFunctor.{v, u} BDelta)

lemma pow_zero_obj (x : F.C ()) : (F.pow 0).obj x = x := CategoryTheory.Functor.congr_obj F.pow_zero x

lemma pow_zero_map {x y : F.C ()} (f : x ⟶ y) : HEq ((F.pow 0).map f) f := functor_heq F.pow_zero f

lemma val_δ : cellVal (PreCell.δ (.nil : OMA.S_mo_372573_c2.Path .one .one)).mk = collapse 0 := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  exact i.elim0

lemma val_κ : cellVal (PreCell.κ (.nil : OMA.S_mo_372573_c2.Path .three .three)).mk = collapse 2 := by
  refine OrderHom.ext _ _ (funext fun i => Fin.ext ?_)
  exact (osum_ge (oid 0) (collapse 2) i.val i.isLt (Nat.not_lt_zero _)).trans (Nat.zero_add _)

lemma η_heq (x : F.C ()) : HEq ((F.restrict Q).loop (PreCell.δ .nil).mk x) (F.η.app x) := by
  refine (castHEq _ _ _).trans ?_
  have h : (F.restrict Q).act₂ (i := .one) (j := .one) (PreCell.δ .nil).mk = F.pow₂ (collapse 0) :=
    congrArg (fun t => F.pow₂ t) val_δ
  rw [h]
  simp only [CatFunctor.η, NatTrans.comp_app, eqToHom_app]
  exact (eqToHom_comp_heq _ _).symm

lemma μ_heq (x : F.C ()) : HEq ((F.restrict Q).square (PreCell.κ .nil).mk x) (F.μ.app x) := by
  refine (castHEq _ _ _).trans ?_
  have h : (F.restrict Q).act₂ (i := .one) (j := .three) (PreCell.κ .nil).mk = F.pow₂ (collapse 2) :=
    congrArg (fun t => F.pow₂ t) val_κ
  rw [h]
  simp only [CatFunctor.μ, NatTrans.comp_app, eqToHom_app]
  exact (eqToHom_comp_heq _ _).symm

lemma γ_heq (x : F.C ()) : HEq ((F.restrict Q).loop (PreCell.γ .nil).mk x) (𝟙 x) := by
  refine (castHEq _ _ _).trans ?_
  have h : (F.restrict Q).act₂ (i := .one) (j := .one) (PreCell.γ .nil).mk = 𝟙 (F.pow 0) := F.pow₂_id 0
  rw [h]
  exact id_heq (pow_zero_obj F x)

lemma lam_heq (x : F.C ()) : HEq ((F.restrict Q).square (PreCell.lam .nil).mk x) (𝟙 x) := by
  refine (castHEq _ _ _).trans ?_
  have h : (F.restrict Q).act₂ (i := .one) (j := .three) (PreCell.lam .nil).mk = 𝟙 (F.pow 0) := F.pow₂_id 0
  rw [h]
  exact id_heq (pow_zero_obj F x)

lemma ρ_heq (x : F.C ()) : HEq ((F.restrict Q).square (PreCell.ρ .nil).mk x) (𝟙 ((F.pow 1).obj x)) := by
  refine (castHEq _ _ _).trans ?_
  have h : (F.restrict Q).act₂ (i := .one) (j := .three) (PreCell.ρ .nil).mk = 𝟙 (F.pow 1) := F.pow₂_id 1
  rw [h]
  exact HEq.rfl

variable {F} {x : F.C ()} (ξ : (F.pow 1).obj x ⟶ (F.pow 0).obj x) (a : (F.pow 1).obj x ⟶ x) (h : HEq ξ a)
include h

lemma unit_side : HEq ((F.restrict Q).loop (PreCell.δ .nil).mk x ≫ ((F.restrict Q).gen .e).map ξ)
    (F.η.app x ≫ a) := by
  have h0 := pow_zero_obj F
  exact heqComp rfl (h0 _) ((h0 _).trans (h0 _)) (η_heq F x) ((pow_zero_map F ξ).trans h)

lemma assoc_left : HEq (((F.restrict Q).gen .p).map ξ ≫ (F.restrict Q).square (PreCell.ρ .nil).mk x ≫
    ((F.restrict Q).gen .r).map ξ ≫ (F.restrict Q).square (PreCell.lam .nil).mk x) ((F.pow 1).map a ≫ a) := by
  have h0 := pow_zero_obj F
  refine heqComp rfl (congrArg (F.pow 1).obj (h0 x)) ((h0 _).trans (h0 _)) (map_heq (F.pow 1) rfl (h0 x) h) ?_
  refine HEq.trans (heqComp (congrArg (F.pow 1).obj (h0 x)) (h0 _) ((h0 _).trans (h0 _)) (ρ_heq F x)
    (heqComp (h0 _) ((h0 _).trans (h0 _)) ((h0 _).trans (h0 _)) ((pow_zero_map F ξ).trans h) (lam_heq F x))) ?_
  exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id a))

lemma assoc_right : HEq ((F.restrict Q).square (PreCell.κ .nil).mk x ≫ ((F.restrict Q).gen .q).map ξ)
    (F.μ.app x ≫ a) := by
  have h0 := pow_zero_obj F
  exact heqComp rfl (h0 _) ((h0 _).trans (h0 _)) (μ_heq F x) ((pow_zero_map F ξ).trans h)
end algebras

/-- From lax descent data of the unfolding to algebras. -/
def toAlg (F : CatFunctor.{v, u} BDelta) : Desc (F.restrict Q) ⥤ F.monad.Algebra where
  obj d :=
    { A := d.obj
      a := d.ξ ≫ eqToHom (pow_zero_obj F d.obj)
      unit := eq_of_heq ((unit_side d.ξ _ (comp_eqToHom_heq _ _).symm).symm.trans ((heq_of_eq d.unit).trans (γ_heq F _)))
      assoc := eq_of_heq ((assoc_right d.ξ _ (comp_eqToHom_heq _ _).symm).symm.trans ((heq_of_eq d.assoc.symm).trans
        (assoc_left d.ξ _ (comp_eqToHom_heq _ _).symm))) }
  map {d d'} f :=
    { f := f.hom
      h := eq_of_heq ((heqComp rfl rfl (pow_zero_obj F _).symm HEq.rfl (comp_eqToHom_heq _ _)).trans
        ((heq_of_eq f.comm).trans (heqComp rfl (pow_zero_obj F _) (pow_zero_obj F _) (comp_eqToHom_heq _ _).symm
          (pow_zero_map F f.hom)))) }
  map_id _ := rfl
  map_comp _ _ := rfl

lemma desc_ext {X : CatFunctor.{v, u} Dl} {d d' : Desc X} (h : d.obj = d'.obj) (h' : HEq d.ξ d'.ξ) : d = d' := by
  obtain ⟨x, a, h1, h2⟩ := d
  obtain ⟨x', a', h1', h2'⟩ := d'
  cases h
  cases h'
  rfl

lemma toAlg_iso (F : CatFunctor.{v, u} BDelta) : IsCatIso (toAlg F) := by
  refine isCatIso_of _ ?_ (fun b => ⟨b.A, b.a ≫ eqToHom (pow_zero_obj F b.A).symm, ?_, ?_⟩) ?_ ?_ ?_
  · intro d d' h
    have h1 : d.obj = d'.obj := congrArg Monad.Algebra.A h
    have gen : ∀ b b' : F.monad.Algebra, b = b' → HEq b.a b'.a := by rintro b _ rfl; rfl
    exact desc_ext h1 ((comp_eqToHom_heq _ _).symm.trans ((gen _ _ h).trans (comp_eqToHom_heq _ _)))
  · exact eq_of_heq ((assoc_left _ b.a (comp_eqToHom_heq _ _)).trans ((heq_of_eq b.assoc.symm).trans
      (assoc_right _ b.a (comp_eqToHom_heq _ _)).symm))
  · exact eq_of_heq ((unit_side _ b.a (comp_eqToHom_heq _ _)).trans ((heq_of_eq b.unit).trans (γ_heq F _).symm))
  · intro b
    obtain ⟨A, a, _, _⟩ := b
    have h : (a ≫ eqToHom (pow_zero_obj F A).symm) ≫ eqToHom (pow_zero_obj F A) = a := by simp
    simp only [toAlg]
    congr 1
  · intro d d' f f' h
    exact DescHom.ext (congrArg Monad.Algebra.Hom.f h)
  · intro d d' f
    refine ⟨⟨f.f, ?_⟩, rfl⟩
    exact eq_of_heq ((heqComp rfl rfl (pow_zero_obj F _) HEq.rfl (comp_eqToHom_heq _ _).symm).trans
        ((heq_of_eq f.h).trans (heqComp rfl (pow_zero_obj F _) (pow_zero_obj F _) (comp_eqToHom_heq _ _).symm
          (pow_zero_map F f.f)).symm))

section lack

/-- 1-morphisms of `D_ℓ^op`. -/
abbrev DPath := OMA.S_mo_372573_c2.Path

/-- The universal lax descent datum in `W_ℓ`. -/
def wℓ : Desc lackWeight where
  obj := lackOb .nil
  ξ := (PreLack.ξ (.nil : DPath .two .two)).mk
  assoc := by
    have e1 : lackWeight.square (PreCell.ρ .nil).mk (lackOb .nil) = (PreLack.of (PreCell.ρ .nil).mk).mk :=
      eq_of_heq (castHEq _ _ _)
    have e2 : lackWeight.square (PreCell.κ .nil).mk (lackOb .nil) = (PreLack.of (PreCell.κ .nil).mk).mk :=
      eq_of_heq (castHEq _ _ _)
    have e3 : lackWeight.square (PreCell.lam .nil).mk (lackOb .nil) = (PreLack.of (PreCell.lam .nil).mk).mk :=
      eq_of_heq (castHEq _ _ _)
    rw [e1, e2, e3]
    exact Quot.sound (LackRel.descent .nil)
  unit := by
    have e1 : lackWeight.loop (PreCell.δ .nil).mk (lackOb .nil) = (PreLack.of (PreCell.δ .nil).mk).mk :=
      eq_of_heq (castHEq _ _ _)
    have e2 : lackWeight.loop (PreCell.γ .nil).mk (lackOb .nil) = (PreLack.of (PreCell.γ .nil).mk).mk :=
      eq_of_heq (castHEq _ _ _)
    rw [e1, e2]
    exact Quot.sound (LackRel.unit .nil)

variable {X : CatFunctor.{v, u} Dl}

/-- The action of a path. -/
abbrev pact (X : CatFunctor.{v, u} Dl) {i j : Ob} (f : DPath i j) : X.C i ⥤ X.C j := X.act f

/-- The action of a 2-cell. -/
abbrev pact₂ (X : CatFunctor.{v, u} Dl) {i j : Ob} {f g : DPath i j} (a : f ⟶ g) : pact X f ⟶ pact X g := X.act₂ a

lemma pact_comp {i j k : Ob} (f : DPath i j) (g : DPath j k) : pact X (f.comp g) = pact X f ⋙ pact X g :=
  X.act_comp f g

lemma pact_cons {i j k : Ob} (g : Gen i j) (f : DPath j k) : pact X (.cons g f) = X.gen g ⋙ pact X f :=
  X.act_comp (.cons g .nil : DPath i j) f

lemma pobj_cons {i j k : Ob} (g : Gen i j) (f : DPath j k) (x : X.C i) :
    (pact X (.cons g f)).obj x = (pact X f).obj ((X.gen g).obj x) := CategoryTheory.Functor.congr_obj (pact_cons g f) x

lemma pobj_comp {i j k : Ob} (f : DPath i j) (g : DPath j k) (x : X.C i) :
    (pact X (f.comp g)).obj x = (pact X g).obj ((pact X f).obj x) := CategoryTheory.Functor.congr_obj (pact_comp f g) x

lemma pobj_cons₂ {i j k l : Ob} (g : Gen i j) (g' : Gen j k) (f : DPath k l) (x : X.C i) :
    (pact X (.cons g (.cons g' f))).obj x = (pact X f).obj ((X.gen g').obj ((X.gen g).obj x)) :=
  (pobj_cons g _ x).trans (pobj_cons g' f _)

lemma pact₂_whiskL {i j k : Ob} (f : DPath i j) {g g' : DPath j k} (a : g ⟶ g') (x : X.C i) :
    HEq ((pact₂ X (whiskP f a)).app x) ((pact₂ X a).app ((pact X f).obj x)) :=
  appHEq (pact_comp _ _) (pact_comp _ _) (X.act₂_whiskL f a) x

lemma pact₂_whiskG {i j k : Ob} (g : Gen i j) {u v : DPath j k} (a : u ⟶ v) (x : X.C i) :
    HEq ((pact₂ X (whiskG g a)).app x) ((pact₂ X a).app ((X.gen g).obj x)) :=
  pact₂_whiskL (.cons g .nil : DPath i j) a x

lemma pact₂_whiskR {i j k : Ob} {f f' : DPath i j} (a : f ⟶ f') (g : DPath j k) (x : X.C i) :
    HEq ((pact₂ X (thenP a g)).app x) ((pact X g).map ((pact₂ X a).app x)) :=
  appHEq (pact_comp _ _) (pact_comp _ _) (X.act₂_whiskR a g) x

/-- The value of the 2-natural transformation classified by the datum `s` on formal morphisms. -/
def bmap (s : Desc X) {j : Ob} : {u v : DPath .one j} → PreLack u v → ((pact X u).obj s.obj ⟶ (pact X v).obj s.obj)
  | _, _, .of a => (pact₂ X a).app s.obj
  | _, _, .ξ v => eqToHom (pobj_cons .d v s.obj) ≫ (pact X v).map s.ξ ≫ eqToHom (pobj_cons .c v s.obj).symm
  | _, _, .comp a b => bmap s a ≫ bmap s b

lemma bmap_ξ_cons (s : Desc X) {j k : Ob} (g : Gen .two k) (w : DPath k j) :
    HEq (bmap s (.ξ (.cons g w))) ((pact X w).map ((X.gen g).map s.ξ)) :=
  (castHEq _ _ _).trans (functor_heq (pact_cons g w) s.ξ)

lemma bmap_square (s : Desc X) {j j' k l : Ob} {g : Gen .one j} {h : Gen j k} {g' : Gen .one j'}
    {h' : Gen j' k} (a : (.cons g (.cons h .nil) : DPath .one k) ⟶ .cons g' (.cons h' .nil)) (w : DPath k l) :
    HEq (bmap s (.of (thenP a w))) ((pact X w).map (X.square a s.obj)) :=
  (pact₂_whiskR a w s.obj).trans (mapCastHEq _ _ _ _).symm

lemma bmap_rel (s : Desc X) {j : Ob} {u v : DPath .one j} {a b : PreLack u v} (h : LackRel a b) :
    bmap s a = bmap s b := by
  induction h with
  | comp_left b _ ih => exact congrArg (fun t => t ≫ bmap s b) ih
  | comp_right a _ ih => exact congrArg (fun t => bmap s a ≫ t) ih
  | @id_comp u v a =>
    have h : (pact₂ X (𝟙 u)).app s.obj = 𝟙 _ := congrArg (fun t => t.app s.obj) (X.act₂_id (i := .one) (j := j) u)
    exact (congrArg (fun t => t ≫ bmap s a) h).trans (Category.id_comp _)
  | @comp_id u v a =>
    have h : (pact₂ X (𝟙 v)).app s.obj = 𝟙 _ := congrArg (fun t => t.app s.obj) (X.act₂_id (i := .one) (j := j) v)
    exact (congrArg (fun t => bmap s a ≫ t) h).trans (Category.comp_id _)
  | assoc a b c => exact Category.assoc _ _ _
  | of_comp a b => exact congrArg (fun t => t.app s.obj) (X.act₂_comp (i := .one) (j := j) a b)
  | @ξ_naturality v v' b =>
    exact eq_of_heq ((heqComp (pobj_cons _ _ _) (pobj_cons _ _ _) (pobj_cons _ _ _) (pact₂_whiskG .d b s.obj)
      (castHEq _ _ _)).trans ((heq_of_eq ((pact₂ X b).naturality s.ξ).symm).trans
        (heqComp (pobj_cons _ _ _) (pobj_cons _ _ _) (pobj_cons _ _ _) (castHEq _ _ _)
          (pact₂_whiskG .c b s.obj)).symm))
  | descent w =>
    have h1 := congrArg (pact X w).map s.assoc
    simp only [Functor.map_comp] at h1
    exact eq_of_heq ((heqComp (pobj_cons₂ _ _ _ _) (pobj_cons₂ _ _ _ _) (pobj_cons₂ _ _ _ _) (bmap_ξ_cons s .p w)
      (heqComp (pobj_cons₂ _ _ _ _) (pobj_cons₂ _ _ _ _) (pobj_cons₂ _ _ _ _) (bmap_square s (PreCell.ρ .nil).mk w)
        (heqComp (pobj_cons₂ _ _ _ _) (pobj_cons₂ _ _ _ _) (pobj_cons₂ _ _ _ _) (bmap_ξ_cons s .r w)
          (bmap_square s (PreCell.lam .nil).mk w)))).trans ((heq_of_eq h1).trans
      (heqComp (pobj_cons₂ _ _ _ _) (pobj_cons₂ _ _ _ _) (pobj_cons₂ _ _ _ _) (bmap_square s (PreCell.κ .nil).mk w)
        (bmap_ξ_cons s .q w)).symm))
  | unit w =>
    have h1 := congrArg (pact X w).map s.unit
    simp only [Functor.map_comp] at h1
    have e1 : HEq (bmap s (.of (PreCell.δ w).mk)) ((pact X w).map (X.loop (PreCell.δ .nil).mk s.obj)) :=
      (pact₂_whiskR (PreCell.δ .nil).mk w s.obj).trans (mapCastHEq _ _ _ _).symm
    have e2 : HEq (bmap s (.of (PreCell.γ w).mk)) ((pact X w).map (X.loop (PreCell.γ .nil).mk s.obj)) :=
      (pact₂_whiskR (PreCell.γ .nil).mk w s.obj).trans (mapCastHEq _ _ _ _).symm
    exact eq_of_heq ((heqComp rfl (pobj_cons₂ _ _ _ _) (pobj_cons₂ _ _ _ _) e1 (bmap_ξ_cons s .e w)).trans
      ((heq_of_eq h1).trans e2.symm))

/-- The functor `W_ℓ(j) ⥤ X(j)` classified by the datum `s`. -/
def bfun (s : Desc X) (j : Ob) : LackOb j ⥤ X.C j where
  obj u := (pact X u).obj s.obj
  map {u v} a := Quot.lift (bmap s) (fun _ _ h => bmap_rel s h) a
  map_id u := congrArg (fun t => t.app s.obj) (X.act₂_id (i := .one) (j := j) u)
  map_comp a b := by obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; rfl

lemma bmap_then (s : Desc X) {j k : Ob} (f : DPath j k) {u v : DPath .one j} (a : PreLack u v) :
    HEq (bmap s (a.then f)) ((pact X f).map (bmap s a)) := by
  induction a with
  | of a => exact pact₂_whiskR a f s.obj
  | ξ v => exact (castHEq _ _ _).trans ((functor_heq (pact_comp v f) s.ξ).trans (mapCastHEq (pact X f) _ _ _).symm)
  | comp a b iha ihb =>
    exact (heqComp (pobj_comp _ _ _) (pobj_comp _ _ _) (pobj_comp _ _ _) iha ihb).trans
      (heq_of_eq ((pact X f).map_comp _ _).symm)

/-- The 2-natural transformation `W_ℓ ⟶ X` classified by the datum `s`. -/
def build' (s : Desc X) : TwoNat lackWeight X where
  fn j := bfun s j
  comm {j k : Ob} (f : DPath j k) := by
    refine CategoryTheory.Functor.hext (fun u => pobj_comp u f s.obj) ?_
    rintro u v ⟨a⟩
    exact bmap_then s f a
  comm₂ {j k : Ob} {f g : DPath j k} a := natHEq
    (CategoryTheory.Functor.hext (fun u => pobj_comp u f s.obj) (by rintro u v ⟨a⟩; exact bmap_then s f a))
    (CategoryTheory.Functor.hext (fun u => pobj_comp u g s.obj) (by rintro u v ⟨a⟩; exact bmap_then s g a))
    (fun u => pact₂_whiskL (i := .one) u a s.obj)

lemma nat_obj (h : TwoNat lackWeight X) {j : Ob} (u : DPath .one j) :
    (h.fn j).obj (lackOb u) = (pact X u).obj ((h.fn .one).obj (lackOb .nil)) := h.obj_act (D := Dl) u (lackOb .nil)

lemma nat_map (h : TwoNat lackWeight X) {j : Ob} {u v : DPath .one j} (a : PreLack u v) :
    HEq ((h.fn j).map a.mk) (bmap ((evalAt wℓ X).obj h) a) := by
  induction a with
  | @of u v a => exact (conj_eqToHom_iff_heq' _ _ _ _).1 (h.map_act₂ (D := Dl) (i := .one) (j := j) a (lackOb .nil))
  | ξ v =>
    refine HEq.trans ((conj_eqToHom_iff_heq' _ _ _ _).1
      (h.map_act (D := Dl) (i := .two) (j := j) v (PreLack.ξ (.nil : DPath .two .two)).mk)) ?_
    exact (mapCastHEq (pact X v) _ _ _).symm.trans (castHEq _ _ _).symm
  | @comp u v w a b iha ihb =>
    exact (heq_of_eq ((h.fn j).map_comp a.mk b.mk)).trans
      (heqComp (nat_obj h u) (nat_obj h v) (nat_obj h w) iha ihb)

lemma twoNat_ext' {h h' : TwoNat lackWeight X} (e : ∀ j, h.fn j = h'.fn j) : h = h' := by
  obtain ⟨f, _, _⟩ := h
  obtain ⟨f', _, _⟩ := h'
  have : f = f' := funext e
  subst this
  rfl

lemma recon (h : TwoNat lackWeight X) : h = build' ((evalAt wℓ X).obj h) := by
  refine twoNat_ext' (fun j => CategoryTheory.Functor.hext (fun u => nat_obj h u) ?_)
  rintro u v ⟨a⟩
  exact nat_map h a

lemma eval_build (s : Desc X) : (evalAt wℓ X).obj (build' s) = s := by
  refine desc_ext (X.obj_nil s.obj) ?_
  refine (castHEq _ _ _).trans ((castHEq _ _ _).trans ?_)
  exact functor_heq (X.act_one .two) s.ξ

lemma bmap_hom {s s' : Desc X} (t : s ⟶ s') {j : Ob} {u v : DPath .one j} (a : PreLack u v) :
    bmap s a ≫ (pact X v).map t.hom = (pact X u).map t.hom ≫ bmap s' a := by
  induction a with
  | of a => exact ((pact₂ X a).naturality t.hom).symm
  | ξ v =>
    have h1 := congrArg (pact X v).map t.comm
    simp only [Functor.map_comp] at h1
    exact eq_of_heq ((heqComp (pobj_cons _ _ _) (pobj_cons _ _ _) (pobj_cons _ _ _) (castHEq _ _ _)
      (functor_heq (pact_cons .c v) t.hom)).trans ((heq_of_eq h1.symm).trans
        (heqComp (pobj_cons _ _ _) (pobj_cons _ _ _) (pobj_cons _ _ _) (functor_heq (pact_cons .d v) t.hom)
          (castHEq _ _ _)).symm))
  | comp a b iha ihb =>
    change (bmap s a ≫ bmap s b) ≫ _ = _ ≫ (bmap s' a ≫ bmap s' b)
    rw [Category.assoc, ihb, ← Category.assoc, iha, Category.assoc]

/-- The modification determined by a morphism of lax descent data. -/
def buildHom' {h k : TwoNat lackWeight X} (t : (evalAt wℓ X).obj h ⟶ (evalAt wℓ X).obj k) : h ⟶ k where
  nat j :=
    { app := fun u => eqToHom (nat_obj h u) ≫ (pact X u).map t.hom ≫ eqToHom (nat_obj k u).symm
      naturality := by
        rintro u v ⟨a⟩
        exact eq_of_heq ((heqComp (nat_obj h u) (nat_obj h v) (nat_obj k v) (nat_map h a) (castHEq _ _ _)).trans
          ((heq_of_eq (bmap_hom t a)).trans (heqComp (nat_obj h u) (nat_obj k u) (nat_obj k v) (castHEq _ _ _)
            (nat_map k a)).symm)) }
  comm {i j : Ob} (f : DPath i j) := natHEq (h.comm f) (k.comm f) (fun u =>
    (castHEq _ _ _).trans ((functor_heq (pact_comp (i := .one) u f) t.hom).trans (mapCastHEq (pact X f) _ _ _).symm))

lemma eval_lack (X : CatFunctor.{v, u} Dl) : IsCatIso (evalAt wℓ X) := by
  refine isCatIso_of _ ?_ build' eval_build ?_ ?_
  · intro h h' e
    rw [recon h, recon h', e]
  · intro h k θ θ' e
    apply Modif.ext
    intro j
    have e2 : (θ.nat .one).app (lackOb .nil) = (θ'.nat .one).app (lackOb .nil) := congrArg DescHom.hom e
    refine NatTrans.ext (funext fun u => ?_)
    have h1 := θ.app_act (D := Dl) (i := .one) (j := j) u (lackOb .nil)
    have h2 := θ'.app_act (D := Dl) (i := .one) (j := j) u (lackOb .nil)
    rw [e2] at h1
    exact h1.trans h2.symm
  · intro h k t
    refine ⟨buildHom' t, DescHom.ext ?_⟩
    exact eq_of_heq ((castHEq _ _ _).trans (functor_heq (X.act_one .one) t.hom))

end lack

/-- The lax descent datum in `Δ_split ∘ Q`. -/
def w1 : Desc (splitWeight.restrict Q) where
  obj := (⟨0⟩ : SplitOrd)
  ξ := sig
  assoc := to_zero_ext _ _
  unit := to_zero_ext _ _

/-- The unit of the Kan extension. -/
def θ0 : TwoNat lackWeight (splitWeight.restrict Q) := build' w1

lemma alg_unit (F : CatFunctor.{v, u} BDelta) (x : F.C ()) (a : (F.pow 1).obj x ⟶ x) :
    (F.η.app x ≫ 𝟙 _) ≫ a ≫ 𝟙 _ = 𝟙 x ↔ F.η.app x ≫ a = 𝟙 x := by
  rw [Category.comp_id, Category.comp_id]

lemma alg_assoc (F : CatFunctor.{v, u} BDelta) (x : F.C ()) (a : (F.pow 1).obj x ⟶ x) :
    (F.pow 1).map a ≫ (𝟙 _ ≫ 𝟙 _) ≫ a = (F.μ.app x ≫ 𝟙 _) ≫ a ≫ 𝟙 _ ↔
      F.μ.app x ≫ a = (F.pow 1).map a ≫ a := by
  rw [Category.comp_id, Category.comp_id, Category.comp_id, Category.id_comp]
  exact eq_comm

/-- From lax descent data of the strictified unfolding to algebras. -/
def toAlg' (F : CatFunctor.{v, u} BDelta) : ODesc (toOld F).unfold ⥤ F.monad.Algebra where
  obj d :=
    { A := d.obj
      a := d.ξ
      unit := (alg_unit F d.obj d.ξ).1 d.unit
      assoc := (alg_assoc F d.obj d.ξ).1 d.assoc }
  map f := ⟨f.hom, f.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma toAlg'_iso (F : CatFunctor.{v, u} BDelta) : IsCatIso (toAlg' F) :=
  ⟨{ obj := fun d =>
      { obj := d.A
        ξ := d.a
        unit := (alg_unit F d.A d.a).2 d.unit
        assoc := (alg_assoc F d.A d.a).2 d.assoc }
     map := fun f => ⟨f.f, f.h⟩
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl }, rfl, rfl⟩

lemma alg_ext {C : Type u} [Category.{v} C] {T : Monad C} {a b : T.Algebra} (h : a.A = b.A) (h' : HEq a.a b.a) :
    a = b := by
  obtain ⟨A, x, _, _⟩ := a
  obtain ⟨B, y, _, _⟩ := b
  cases h
  cases h'
  rfl

lemma algHom_heq {C : Type u} [Category.{v} C] {T : Monad C} {a b a' b' : T.Algebra} (h : a = a') (k : b = b')
    {f : a ⟶ b} {g : a' ⟶ b'} (e : HEq f.f g.f) : HEq f g := by
  cases h
  cases k
  exact heq_of_eq (Monad.Algebra.Hom.ext (eq_of_heq e))

/-- Evaluation at the datum of `Δ_split`. -/
lemma compare_eval (F : CatFunctor.{v, u} BDelta) :
    compare θ0 F ⋙ evalAt wℓ (F.restrict Q) ⋙ toAlg F = repack splitWeight F ⋙ oeval w0 (toOld F) ⋙ toAlg' F := by
  have ho : ∀ h : TwoNat splitWeight F, (compare θ0 F ⋙ evalAt wℓ (F.restrict Q) ⋙ toAlg F).obj h =
      (repack splitWeight F ⋙ oeval w0 (toOld F) ⋙ toAlg' F).obj h := by
    intro h
    refine alg_ext rfl ?_
    refine (comp_eqToHom_heq _ _).trans ((castHEq _ _ _).trans ?_)
    refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
    have e1 : HEq (bmap w1 (.ξ .nil)) sig := (castHEq _ _ _).trans (functor_heq splitAct_zero sig)
    exact map_heq (h.fn ()) rfl rfl e1
  refine CategoryTheory.Functor.hext ho ?_
  intro h k m
  exact algHom_heq (ho h) (ho k) HEq.rfl

lemma compare_iso (F : CatFunctor.{v, u} BDelta) : IsCatIso (compare θ0 F) := by
  have h1 : IsCatIso (compare θ0 F ⋙ evalAt wℓ (F.restrict Q) ⋙ toAlg F) := by
    rw [compare_eval F]
    exact isCatIso_comp (repack_iso _ _) (isCatIso_comp (oeval_w0 _) (toAlg'_iso F))
  exact isCatIso_cancel h1 (isCatIso_comp (eval_lack _) (toAlg_iso F))

end OMA.P_mo_372573_c2

open OMA.P_mo_372573_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_372573_c2.main :=
  ⟨wℓ, θ0, ⟨rfl, eval_lack⟩, ⟨rfl, compare_iso⟩, fun F => ⟨toAlg F, toAlg_iso F, rfl⟩⟩
