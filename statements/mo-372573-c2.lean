-- corrects: mo-372573
import Mathlib

/-!
Relation between two limit presentations of Eilenberg--Moore objects, https://mathoverflow.net/questions/372573
Credit: @Harry-Jing

What the source asks. A monad `T` on `C` is a 2-functor `T : BΔ_a ⥤ Cat`. Its Eilenberg--Moore category is the limit of
this 2-functor weighted by `W(∗) = Δ_split`. It is also the lax descent object of the unfolded diagram `C ⇄ C ⇶ C`
(arrows `T, 1, 1` and `T, 1, 1`, 2-cells from `μ` and `η`), which is a limit of shape `D_ℓ^op` weighted by Lack's weight
`W_ℓ`, the lax codescent object of the dual Yoneda embedding of `D_ℓ^op`. The question: can the unfolding be made
precise, and can one go from one description to the other just by the calculus of weights?

What this edition states: the main question, answered yes. All the objects are defined below: the 2-category `D_ℓ^op` (`Dl`,
the free 2-category on its generating arrows and 2-cells), the 2-category `BΔ_a` (`BDelta`), the unfolding 2-functor
`Q : D_ℓ^op ⥤ BΔ_a`, the weight `W_ℓ` (`lackWeight`), the weight `Δ_split` (`splitWeight`), the weighted limit
`{W, X} = [D, Cat](W, X)` (the category `TwoNat W X` of 2-natural transformations and modifications), and the strict left
Kan extension of a weight along a 2-functor. The theorem:
1. `W_ℓ` has a lax descent datum `w` on the object `id_1` such that for every 2-functor `X : D_ℓ^op ⥤ Cat` the functor
   `h ↦ h(w)` is an isomorphism from `{W_ℓ, X}` to the lax descent object of `X`. So `W_ℓ` is the right weight.
2. There is a 2-natural transformation `θ : W_ℓ ⟶ Δ_split ∘ Q`, with `θ(id_1) = [0]`, that exhibits `Δ_split` as the left
   Kan extension of `W_ℓ` along `Q`: for every 2-functor `F : BΔ_a ⥤ Cat` the functor `h ↦ (h ∘ Q) θ` is an isomorphism
   from `{Δ_split, F}` to `{W_ℓ, F ∘ Q}`. This is the passage between the two descriptions by the calculus of weights.
3. For every `F : BΔ_a ⥤ Cat` the lax descent object of `F ∘ Q` is isomorphic, over `C = F(∗)`, to the category of
   algebras (the `Monad.Algebra` of Mathlib) of the monad that `F` classifies. So both limits are the
   Eilenberg--Moore category.

Whose result: the question has no answer on its page; this formulation and its proof are this edition's own. The shape
`D_ℓ^op`, the weight `W_ℓ` and the fact behind item 1 are from S. Lack, Codescent objects and coherence, Propositions 2.1
and 2.2, as quoted in the question.

What the earlier statement got wrong: it compared two hand-written categories of cones with the category of algebras, and
it contained no weight, no diagram of shape `D_ℓ^op` and no comparison of weights.

Not covered: the subsidiary question whether the lax descent object of a lax co-coherence datum is its (lax) bilimit.
Limits are taken in `Cat`; for a monad in another 2-category `K` one applies the theorem to the 2-functors `K(X, T-)`.

Conventions. 2-categories, 2-functors, 2-natural transformations and modifications are strict, as in the source. An
equation between 2-cells whose sources and targets agree only by a strict equality of 1-cells is written with `HEq`.
The Lean composition of 1-cells is in
diagrammatic order, while `e d` in these comments means first `d`, then `e`. The directions of the five generating 2-cells of `D_ℓ^op` are
`δ : 1 ⟶ e d`, `γ : 1 ⟶ e c`, `κ : p d ⟶ q d`, `λ : r c ⟶ q c`, `ρ : p c ⟶ r d`, so that `η` and `μ` are the values of `δ`
and `κ` in the unfolded diagram, as in the question, and the other three values are identities. The question does not
list the five 2-cells; they and the two equations of a descent datum are as in F. Lucatelli Nunes, On lifting of
biadjoints and lax algebras, https://arxiv.org/abs/1607.03087, section on lax descent objects.
`Δ_a` is the category of finite ordinals `n = {0 < ... < n-1}` and monotone maps, with the ordinal sum as product and the empty ordinal `0 = [-1]` as unit. `Δ_split` has the nonempty ordinals
`[n] = {0 < ... < n}` as objects and the monotone maps that preserve the largest element as morphisms; `Δ_a` acts on
it by adding an ordinal from below. (With the smallest element and addition from above one gets the other usual form.)
-/

namespace OMA.S_mo_372573_c2

open CategoryTheory

universe v u v₁ u₁ v₂ u₂ v₃ u₃

/-- A (small, strict) 2-category. -/
structure TwoCat where
  /-- The objects. -/
  Ob : Type
  /-- The 1-morphisms. -/
  Hom : Ob → Ob → Type
  /-- The 2-morphisms and their vertical composition. -/
  [cat : ∀ i j, Category.{0} (Hom i j)]
  /-- The identity 1-morphisms. -/
  one : ∀ i, Hom i i
  /-- The composite `i ⟶ j ⟶ k`, first `f` and then `g`. -/
  comp : ∀ {i j k}, Hom i j → Hom j k → Hom i k
  /-- Whiskering of a 2-morphism by a 1-morphism that comes first. -/
  whiskL : ∀ {i j k} (f : Hom i j) {g g' : Hom j k}, (g ⟶ g') → (comp f g ⟶ comp f g')
  /-- Whiskering of a 2-morphism by a 1-morphism that comes last. -/
  whiskR : ∀ {i j k} {f f' : Hom i j}, (f ⟶ f') → ∀ g : Hom j k, (comp f g ⟶ comp f' g)
  whiskL_id : ∀ {i j k} (f : Hom i j) (g : Hom j k), whiskL f (𝟙 g) = 𝟙 (comp f g)
  whiskL_comp : ∀ {i j k} (f : Hom i j) {g g' g'' : Hom j k} (a : g ⟶ g') (b : g' ⟶ g''),
    whiskL f (a ≫ b) = whiskL f a ≫ whiskL f b
  whiskR_id : ∀ {i j k} (f : Hom i j) (g : Hom j k), whiskR (𝟙 f) g = 𝟙 (comp f g)
  whiskR_comp : ∀ {i j k} {f f' f'' : Hom i j} (a : f ⟶ f') (b : f' ⟶ f'') (g : Hom j k),
    whiskR (a ≫ b) g = whiskR a g ≫ whiskR b g
  exchange : ∀ {i j k} {f f' : Hom i j} {g g' : Hom j k} (a : f ⟶ f') (b : g ⟶ g'),
    whiskR a g ≫ whiskL f' b = whiskL f b ≫ whiskR a g'
  one_comp : ∀ {i j} (f : Hom i j), comp (one i) f = f
  comp_one : ∀ {i j} (f : Hom i j), comp f (one j) = f
  assoc : ∀ {i j k l} (f : Hom i j) (g : Hom j k) (h : Hom k l), comp (comp f g) h = comp f (comp g h)
  one_whiskL : ∀ {i j} {g g' : Hom i j} (a : g ⟶ g'), HEq (whiskL (one i) a) a
  whiskR_one : ∀ {i j} {f f' : Hom i j} (a : f ⟶ f'), HEq (whiskR a (one j)) a
  comp_whiskL : ∀ {i j k l} (f : Hom i j) (g : Hom j k) {h h' : Hom k l} (a : h ⟶ h'),
    HEq (whiskL (comp f g) a) (whiskL f (whiskL g a))
  whiskR_whiskR : ∀ {i j k l} {f f' : Hom i j} (a : f ⟶ f') (g : Hom j k) (h : Hom k l),
    HEq (whiskR (whiskR a g) h) (whiskR a (comp g h))
  whiskL_whiskR : ∀ {i j k l} (f : Hom i j) {g g' : Hom j k} (a : g ⟶ g') (h : Hom k l),
    HEq (whiskR (whiskL f a) h) (whiskL f (whiskR a h))

instance (D : TwoCat) (i j : D.Ob) : Category.{0} (D.Hom i j) := D.cat i j

/-- A strict 2-functor between 2-categories. -/
structure TwoMap (D E : TwoCat) where
  /-- On objects. -/
  ob : D.Ob → E.Ob
  /-- On 1-morphisms. -/
  hom : ∀ {i j}, D.Hom i j → E.Hom (ob i) (ob j)
  /-- On 2-morphisms. -/
  cell : ∀ {i j} {f g : D.Hom i j}, (f ⟶ g) → (hom f ⟶ hom g)
  cell_id : ∀ {i j} (f : D.Hom i j), cell (𝟙 f) = 𝟙 (hom f)
  cell_comp : ∀ {i j} {f g h : D.Hom i j} (a : f ⟶ g) (b : g ⟶ h), cell (a ≫ b) = cell a ≫ cell b
  hom_one : ∀ i, hom (D.one i) = E.one (ob i)
  hom_comp : ∀ {i j k} (f : D.Hom i j) (g : D.Hom j k), hom (D.comp f g) = E.comp (hom f) (hom g)
  cell_whiskL : ∀ {i j k} (f : D.Hom i j) {g g' : D.Hom j k} (a : g ⟶ g'),
    HEq (cell (D.whiskL f a)) (E.whiskL (hom f) (cell a))
  cell_whiskR : ∀ {i j k} {f f' : D.Hom i j} (a : f ⟶ f') (g : D.Hom j k),
    HEq (cell (D.whiskR a g)) (E.whiskR (cell a) (hom g))

/-- A strict 2-functor `X : D ⥤ Cat`. A weight on `D` is such a 2-functor. -/
structure CatFunctor (D : TwoCat) where
  /-- The category `X(i)`. -/
  C : D.Ob → Type u
  [cat : ∀ i, Category.{v} (C i)]
  /-- The functor `X(f)`. -/
  act : ∀ {i j}, D.Hom i j → C i ⥤ C j
  /-- The natural transformation `X(a)`. -/
  act₂ : ∀ {i j} {f g : D.Hom i j}, (f ⟶ g) → (act f ⟶ act g)
  act₂_id : ∀ {i j} (f : D.Hom i j), act₂ (𝟙 f) = 𝟙 (act f)
  act₂_comp : ∀ {i j} {f g h : D.Hom i j} (a : f ⟶ g) (b : g ⟶ h), act₂ (a ≫ b) = act₂ a ≫ act₂ b
  act_one : ∀ i, act (D.one i) = 𝟭 (C i)
  act_comp : ∀ {i j k} (f : D.Hom i j) (g : D.Hom j k), act (D.comp f g) = act f ⋙ act g
  act₂_whiskL : ∀ {i j k} (f : D.Hom i j) {g g' : D.Hom j k} (a : g ⟶ g'),
    HEq (act₂ (D.whiskL f a)) (Functor.whiskerLeft (act f) (act₂ a))
  act₂_whiskR : ∀ {i j k} {f f' : D.Hom i j} (a : f ⟶ f') (g : D.Hom j k),
    HEq (act₂ (D.whiskR a g)) (Functor.whiskerRight (act₂ a) (act g))

instance {D : TwoCat} (X : CatFunctor.{v, u} D) (i : D.Ob) : Category.{v} (X.C i) := X.cat i

/-- A strict 2-natural transformation `W ⟶ X` between 2-functors `D ⥤ Cat`. -/
structure TwoNat {D : TwoCat} (W : CatFunctor.{v₁, u₁} D) (X : CatFunctor.{v₂, u₂} D) where
  /-- The components. -/
  fn : ∀ i, W.C i ⥤ X.C i
  comm : ∀ {i j} (f : D.Hom i j), W.act f ⋙ fn j = fn i ⋙ X.act f
  comm₂ : ∀ {i j} {f g : D.Hom i j} (a : f ⟶ g),
    HEq (Functor.whiskerRight (W.act₂ a) (fn j)) (Functor.whiskerLeft (fn i) (X.act₂ a))

/-- A modification between strict 2-natural transformations. -/
structure Modif {D : TwoCat} {W : CatFunctor.{v₁, u₁} D} {X : CatFunctor.{v₂, u₂} D} (h k : TwoNat W X) where
  /-- The components. -/
  nat : ∀ i, h.fn i ⟶ k.fn i
  comm : ∀ {i j} (f : D.Hom i j),
    HEq (Functor.whiskerLeft (W.act f) (nat j)) (Functor.whiskerRight (nat i) (X.act f))

/-- Two modifications with the same components are equal. -/
def Modif.ext {D : TwoCat} {W : CatFunctor.{v₁, u₁} D} {X : CatFunctor.{v₂, u₂} D} {h k : TwoNat W X}
    {a b : Modif h k} (e : ∀ i, a.nat i = b.nat i) : a = b := by
  obtain ⟨a, _⟩ := a
  obtain ⟨b, _⟩ := b
  have : a = b := funext e
  cases this; rfl

/-- Composites of heterogeneously equal morphisms are heterogeneously equal. -/
def heqComp {A : Type u} [Category.{v} A] {x y z x' y' z' : A} (hx : x = x') (hy : y = y') (hz : z = z')
    {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} (h : HEq f f') (k : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  cases hx; cases hy; cases hz; cases h; cases k; rfl

/-- The category `[D, Cat](W, X)` of 2-natural transformations and modifications. By definition it is the limit
`{W, X}` of the 2-functor `X : D ⥤ Cat` weighted by the weight `W : D ⥤ Cat`. -/
instance {D : TwoCat} (W : CatFunctor.{v₁, u₁} D) (X : CatFunctor.{v₂, u₂} D) : Category (TwoNat W X) where
  Hom := Modif
  id h := ⟨fun i => 𝟙 (h.fn i), fun f => by
    rw [Functor.whiskerLeft_id', Functor.whiskerRight_id']; rw [h.comm f]⟩
  comp a b := ⟨fun i => a.nat i ≫ b.nat i, fun {i j} f => by
    rw [Functor.whiskerLeft_comp, Functor.whiskerRight_comp]
    exact heqComp (TwoNat.comm _ f) (TwoNat.comm _ f) (TwoNat.comm _ f) (a.comm f) (b.comm f)⟩
  id_comp a := by apply Modif.ext; intro i; exact Category.id_comp _
  comp_id a := by apply Modif.ext; intro i; exact Category.comp_id _
  assoc a b c := by apply Modif.ext; intro i; exact Category.assoc _ _ _

/-- The restriction `F ∘ Q` of a 2-functor `F : E ⥤ Cat` along a 2-functor `Q : D ⥤ E`. -/
def CatFunctor.restrict {D E : TwoCat} (F : CatFunctor.{v, u} E) (Q : TwoMap D E) : CatFunctor.{v, u} D where
  C i := F.C (Q.ob i)
  act f := F.act (Q.hom f)
  act₂ a := F.act₂ (Q.cell a)
  act₂_id f := by rw [Q.cell_id, F.act₂_id]
  act₂_comp a b := by rw [Q.cell_comp, F.act₂_comp]
  act_one i := by rw [Q.hom_one, F.act_one]
  act_comp f g := by rw [Q.hom_comp, F.act_comp]
  act₂_whiskL {i j k} f {g g'} a := by
    have gen : ∀ {i j} {f g f' g' : E.Hom i j} (a : f ⟶ g) (b : f' ⟶ g'), f = f' → g = g' → HEq a b →
        HEq (F.act₂ a) (F.act₂ b) := by
      rintro i j f g _ _ a b rfl rfl h; cases h; rfl
    exact (gen _ _ (Q.hom_comp _ _) (Q.hom_comp _ _) (Q.cell_whiskL f a)).trans (F.act₂_whiskL _ _)
  act₂_whiskR {i j k f f'} a g := by
    have gen : ∀ {i j} {f g f' g' : E.Hom i j} (a : f ⟶ g) (b : f' ⟶ g'), f = f' → g = g' → HEq a b →
        HEq (F.act₂ a) (F.act₂ b) := by
      rintro i j f g _ _ a b rfl rfl h; cases h; rfl
    exact (gen _ _ (Q.hom_comp _ _) (Q.hom_comp _ _) (Q.cell_whiskR a g)).trans (F.act₂_whiskR _ _)

/-- For a 2-natural transformation `θ : V ⟶ W ∘ Q`, the functor `{W, F} ⥤ {V, F ∘ Q}`, `h ↦ (h ∘ Q) θ`, that `θ`
induces between the weighted limits. -/
def compare {D E : TwoCat} {Q : TwoMap D E} {V : CatFunctor.{v₁, u₁} D} {W : CatFunctor.{v₂, u₂} E}
    (θ : TwoNat V (W.restrict Q)) (F : CatFunctor.{v₃, u₃} E) : TwoNat W F ⥤ TwoNat V (F.restrict Q) where
  obj h :=
    { fn := fun i => θ.fn i ⋙ h.fn (Q.ob i)
      comm := fun {i j} f => (congrArg (fun H => H ⋙ h.fn (Q.ob j)) (θ.comm f)).trans
        (congrArg (fun H => θ.fn i ⋙ H) (h.comm (Q.hom f)))
      comm₂ := fun {i j f g} a => by
        have g1 : ∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
            {S T S' T' : A ⥤ B} (a : S ⟶ T) (b : S' ⟶ T') (H : B ⥤ C), S = S' → T = T' → HEq a b →
            HEq (Functor.whiskerRight a H) (Functor.whiskerRight b H) := by
          rintro A _ B _ C _ S T _ _ a b H rfl rfl h; cases h; rfl
        have g2 : ∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
            {S T S' T' : B ⥤ C} (a : S ⟶ T) (b : S' ⟶ T') (H : A ⥤ B), S = S' → T = T' → HEq a b →
            HEq (Functor.whiskerLeft H a) (Functor.whiskerLeft H b) := by
          rintro A _ B _ C _ S T _ _ a b H rfl rfl h; cases h; rfl
        exact (g1 _ _ (h.fn (Q.ob j)) (θ.comm f) (θ.comm g) (θ.comm₂ a)).trans
          (g2 _ _ (θ.fn i) (h.comm (Q.hom f)) (h.comm (Q.hom g)) (h.comm₂ (Q.cell a))) }
  map {h k} m :=
    { nat := fun i => Functor.whiskerLeft (θ.fn i) (m.nat (Q.ob i))
      comm := fun {i j} f => by
        have g2 : ∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
            {S T S' T' : B ⥤ C} (a : S ⟶ T) (b : S' ⟶ T') (H : A ⥤ B), S = S' → T = T' → HEq a b →
            HEq (Functor.whiskerLeft H a) (Functor.whiskerLeft H b) := by
          rintro A _ B _ C _ S T _ _ a b H rfl rfl h; cases h; rfl
        have g3 : ∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
            {H K : A ⥤ B} {S T : B ⥤ C} (a : S ⟶ T), H = K →
            HEq (Functor.whiskerLeft H a) (Functor.whiskerLeft K a) := by
          rintro A _ B _ C _ H _ S T a rfl; rfl
        exact (g3 (m.nat (Q.ob j)) (θ.comm f)).trans
          (g2 _ _ (θ.fn i) (h.comm (Q.hom f)) (k.comm (Q.hom f)) (m.comm (Q.hom f))) }
  map_id h := rfl
  map_comp m n := rfl

/-- A functor is an isomorphism of categories. -/
def IsCatIso {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (Φ : A ⥤ B) : Prop :=
  ∃ Ψ : B ⥤ A, Φ ⋙ Ψ = 𝟭 A ∧ Ψ ⋙ Φ = 𝟭 B

/-- A 2-natural transformation `θ : V ⟶ W ∘ Q` exhibits the weight `W` on `E` as the (strict, `Cat`-enriched) left Kan
extension of the weight `V` on `D` along the 2-functor `Q : D ⥤ E`: for every 2-functor `F : E ⥤ Cat` the functor
`[E, Cat](W, F) ⥤ [D, Cat](V, F ∘ Q)` induced by `θ` is an isomorphism of categories. -/
def IsLeftKanExtension {D E : TwoCat} (Q : TwoMap D E) (V : CatFunctor.{v₁, u₁} D) (W : CatFunctor.{v₂, u₂} E)
    (θ : TwoNat V (W.restrict Q)) : Prop :=
  ∀ F : CatFunctor.{v₃, u₃} E, IsCatIso (compare θ F)


/-- The three objects of the shape `D_ℓ^op` of lax co-coherence data. -/
inductive Ob
  | one
  | two
  | three

/-- The six generating 1-morphisms of `D_ℓ^op`. -/
inductive Gen : Ob → Ob → Type
  /-- First arrow `1 ⟶ 2`. -/
  | d : Gen .one .two
  /-- Second arrow `1 ⟶ 2`. -/
  | c : Gen .one .two
  /-- The arrow back `2 ⟶ 1`. -/
  | e : Gen .two .one
  /-- First arrow `2 ⟶ 3`. -/
  | p : Gen .two .three
  /-- Second arrow `2 ⟶ 3`. -/
  | q : Gen .two .three
  /-- Third arrow `2 ⟶ 3`. -/
  | r : Gen .two .three

/-- The 1-morphisms of `D_ℓ^op`: the paths of generators, where `cons g u` is first `g` and then `u`. -/
inductive Path : Ob → Ob → Type
  /-- The identity. -/
  | nil {i : Ob} : Path i i
  /-- First the generator `g`, then the path `u`. -/
  | cons {i j k : Ob} (g : Gen i j) (u : Path j k) : Path i k

/-- Concatenation of paths, the composition of 1-morphisms: first `u`, then `w`. -/
def Path.comp : {i j k : Ob} → Path i j → Path j k → Path i k
  | _, _, _, .nil, w => w
  | _, _, _, .cons g u, w => .cons g (u.comp w)

/-- Formal 2-morphisms of `D_ℓ^op`: the formal composites of the five generating 2-cells
`δ : 1 ⟶ e d`, `γ : 1 ⟶ e c`, `κ : p d ⟶ q d`, `λ : r c ⟶ q c`, `ρ : p c ⟶ r d`, each of them whiskered by a path `w`
that comes after it and by generators that come before it. -/
inductive PreCell : {i j : Ob} → Path i j → Path i j → Type
  /-- The identity 2-morphism. -/
  | id {i j : Ob} (u : Path i j) : PreCell u u
  /-- Vertical composition. -/
  | comp {i j : Ob} {u v w : Path i j} (a : PreCell u v) (b : PreCell v w) : PreCell u w
  /-- Whiskering by a generator that comes first. -/
  | whisk {i j k : Ob} (g : Gen i j) {u v : Path j k} (a : PreCell u v) : PreCell (.cons g u) (.cons g v)
  /-- The 2-cell `δ : 1 ⟶ e d`, followed by `w`. -/
  | δ {j : Ob} (w : Path .one j) : PreCell w (.cons .d (.cons .e w))
  /-- The 2-cell `γ : 1 ⟶ e c`, followed by `w`. -/
  | γ {j : Ob} (w : Path .one j) : PreCell w (.cons .c (.cons .e w))
  /-- The 2-cell `κ : p d ⟶ q d`, followed by `w`. -/
  | κ {j : Ob} (w : Path .three j) : PreCell (.cons .d (.cons .p w)) (.cons .d (.cons .q w))
  /-- The 2-cell `λ : r c ⟶ q c`, followed by `w`. -/
  | lam {j : Ob} (w : Path .three j) : PreCell (.cons .c (.cons .r w)) (.cons .c (.cons .q w))
  /-- The 2-cell `ρ : p c ⟶ r d`, followed by `w`. -/
  | ρ {j : Ob} (w : Path .three j) : PreCell (.cons .c (.cons .p w)) (.cons .d (.cons .r w))

/-- The relations between formal 2-morphisms: those that hold in every 2-category (category laws, functoriality of
whiskering, interchange) and no others, so that `D_ℓ^op` is the free 2-category on the generators. -/
inductive CellRel : {i j : Ob} → {u v : Path i j} → PreCell u v → PreCell u v → Prop
  | comp_left {i j : Ob} {u v w : Path i j} {a a' : PreCell u v} (b : PreCell v w) :
      CellRel a a' → CellRel (a.comp b) (a'.comp b)
  | comp_right {i j : Ob} {u v w : Path i j} (a : PreCell u v) {b b' : PreCell v w} :
      CellRel b b' → CellRel (a.comp b) (a.comp b')
  | whisk {i j k : Ob} (g : Gen i j) {u v : Path j k} {a a' : PreCell u v} :
      CellRel a a' → CellRel (a.whisk g) (a'.whisk g)
  | id_comp {i j : Ob} {u v : Path i j} (a : PreCell u v) : CellRel ((PreCell.id u).comp a) a
  | comp_id {i j : Ob} {u v : Path i j} (a : PreCell u v) : CellRel (a.comp (.id v)) a
  | assoc {i j : Ob} {u v w x : Path i j} (a : PreCell u v) (b : PreCell v w) (c : PreCell w x) :
      CellRel ((a.comp b).comp c) (a.comp (b.comp c))
  | whisk_id {i j k : Ob} (g : Gen i j) (u : Path j k) : CellRel ((PreCell.id u).whisk g) (.id (.cons g u))
  | whisk_comp {i j k : Ob} (g : Gen i j) {u v w : Path j k} (a : PreCell u v) (b : PreCell v w) :
      CellRel ((a.comp b).whisk g) ((a.whisk g).comp (b.whisk g))
  | δ {j : Ob} {w w' : Path .one j} (b : PreCell w w') :
      CellRel ((PreCell.δ w).comp ((b.whisk .e).whisk .d)) (b.comp (.δ w'))
  | γ {j : Ob} {w w' : Path .one j} (b : PreCell w w') :
      CellRel ((PreCell.γ w).comp ((b.whisk .e).whisk .c)) (b.comp (.γ w'))
  | κ {j : Ob} {w w' : Path .three j} (b : PreCell w w') :
      CellRel ((PreCell.κ w).comp ((b.whisk .q).whisk .d)) (((b.whisk .p).whisk .d).comp (.κ w'))
  | lam {j : Ob} {w w' : Path .three j} (b : PreCell w w') :
      CellRel ((PreCell.lam w).comp ((b.whisk .q).whisk .c)) (((b.whisk .r).whisk .c).comp (.lam w'))
  | ρ {j : Ob} {w w' : Path .three j} (b : PreCell w w') :
      CellRel ((PreCell.ρ w).comp ((b.whisk .r).whisk .d)) (((b.whisk .p).whisk .c).comp (.ρ w'))

/-- The 2-morphisms of `D_ℓ^op`. -/
def Cell {i j : Ob} (u v : Path i j) : Type := Quot (CellRel (u := u) (v := v))

/-- The category of 1-morphisms `i ⟶ j` of `D_ℓ^op` and the 2-morphisms between them. -/
instance (i j : Ob) : Category.{0} (Path i j) where
  Hom := Cell
  id u := Quot.mk _ (.id u)
  comp := Quot.map₂ PreCell.comp (fun a _ _ h => .comp_right a h) (fun _ _ b h => .comp_left b h)
  id_comp a := by obtain ⟨a⟩ := a; exact Quot.sound (.id_comp a)
  comp_id a := by obtain ⟨a⟩ := a; exact Quot.sound (.comp_id a)
  assoc a b c := by obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c; exact Quot.sound (.assoc a b c)

/-- The 2-morphism of `D_ℓ^op` represented by a formal one. -/
def PreCell.mk {i j : Ob} {u v : Path i j} (a : PreCell u v) : u ⟶ v := Quot.mk _ a

/-- Whiskering by a generator that comes first. -/
def whiskG {i j k : Ob} (g : Gen i j) {u v : Path j k} (a : u ⟶ v) : Path.cons g u ⟶ Path.cons g v :=
  Quot.map (PreCell.whisk g) (fun _ _ h => .whisk g h) a

/-- Whiskering by a path that comes first. -/
def whiskP : {i j k : Ob} → (f : Path i j) → {u v : Path j k} → (u ⟶ v) → (f.comp u ⟶ f.comp v)
  | _, _, _, .nil, _, _, a => a
  | _, _, _, .cons g f, _, _, a => whiskG g (whiskP f a)

/-- Whiskering of a formal 2-morphism by a path that comes last. -/
def PreCell.then : {i j k : Ob} → {u v : Path i j} → PreCell u v → (w : Path j k) → PreCell (u.comp w) (v.comp w)
  | _, _, _, _, _, .id u, w => .id (u.comp w)
  | _, _, _, _, _, .comp a b, w => (a.then w).comp (b.then w)
  | _, _, _, _, _, .whisk g a, w => (a.then w).whisk g
  | _, _, _, _, _, .δ x, w => .δ (x.comp w)
  | _, _, _, _, _, .γ x, w => .γ (x.comp w)
  | _, _, _, _, _, .κ x, w => .κ (x.comp w)
  | _, _, _, _, _, .lam x, w => .lam (x.comp w)
  | _, _, _, _, _, .ρ x, w => .ρ (x.comp w)

/-- Whiskering by a path that comes last respects the relations. -/
def CellRel.then {i j k : Ob} {u v : Path i j} {a b : PreCell u v} (h : CellRel a b) (w : Path j k) :
    CellRel (a.then w) (b.then w) := by
  induction h with
  | comp_left b _ ih => exact .comp_left _ (ih w)
  | comp_right a _ ih => exact .comp_right _ (ih w)
  | whisk g _ ih => exact .whisk g (ih w)
  | id_comp a => exact .id_comp _
  | comp_id a => exact .comp_id _
  | assoc a b c => exact .assoc _ _ _
  | whisk_id g u => exact .whisk_id _ _
  | whisk_comp g a b => exact .whisk_comp _ _ _
  | δ b => exact .δ _
  | γ b => exact .γ _
  | κ b => exact .κ _
  | lam b => exact .lam _
  | ρ b => exact .ρ _

/-- Whiskering of a 2-morphism by a path that comes last. -/
def thenP {i j k : Ob} {u v : Path i j} (a : u ⟶ v) (w : Path j k) : u.comp w ⟶ v.comp w :=
  Quot.map (fun b : PreCell u v => b.then w) (fun _ _ h => h.then w) a

/-- Composition with the identity path. -/
def Path.comp_nil' : {i j : Ob} → (u : Path i j) → u.comp .nil = u
  | _, _, .nil => rfl
  | _, _, .cons g u => congrArg (Path.cons g) u.comp_nil'

/-- Composition of paths is associative. -/
def Path.assoc' : {i j k l : Ob} → (u : Path i j) → (v : Path j k) → (w : Path k l) →
    (u.comp v).comp w = u.comp (v.comp w)
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons g u, v, w => congrArg (Path.cons g) (u.assoc' v w)

/-- Whiskering by a generator respects heterogeneous equality. -/
def whiskG_heq {i j k : Ob} (g : Gen i j) {u v u' v' : Path j k} {a : u ⟶ v} {b : u' ⟶ v'} (hu : u = u')
    (hv : v = v') (h : HEq a b) : HEq (whiskG g a) (whiskG g b) := by
  cases hu; cases hv; cases h; rfl

/-- Equality of formal 2-morphisms gives equality of 2-morphisms, along equalities of their sources and targets. -/
def mk_heq {i j : Ob} {u v u' v' : Path i j} {a : PreCell u v} {b : PreCell u' v'} (hu : u = u')
    (hv : v = v') (h : HEq a b) : HEq a.mk b.mk := by
  cases hu; cases hv; cases h; rfl

/-- The right unit law of whiskering, on formal 2-morphisms. -/
def PreCell.then_nil {i j : Ob} {u v : Path i j} (a : PreCell u v) : HEq (a.then .nil) a := by
  have hc : ∀ {i j : Ob} {u v w u' v' w' : Path i j} (a : PreCell u v) (b : PreCell v w) (a' : PreCell u' v')
      (b' : PreCell v' w'), u = u' → v = v' → w = w' → HEq a a' → HEq b b' → HEq (a.comp b) (a'.comp b') := by
    rintro i j u v w _ _ _ a b a' b' rfl rfl rfl h h'; cases h; cases h'; rfl
  have hw : ∀ {i j k : Ob} (g : Gen i j) {u v u' v' : Path j k} (a : PreCell u v) (a' : PreCell u' v'), u = u' →
      v = v' → HEq a a' → HEq (a.whisk g) (a'.whisk g) := by
    rintro i j k g u v _ _ a a' rfl rfl h; cases h; rfl
  have hg : ∀ {α : Type} {i j : Ob} {s t : α → Path i j} (f : ∀ w, PreCell (s w) (t w)) {w w' : α}, w = w' →
      HEq (f w) (f w') := by
    rintro α i j s t f w _ rfl; rfl
  induction a with
  | id w => exact hg (fun w => PreCell.id w) w.comp_nil'
  | comp a b iha ihb => exact hc _ _ _ _ (Path.comp_nil' _) (Path.comp_nil' _) (Path.comp_nil' _) iha ihb
  | whisk g a ih => exact hw g _ _ (Path.comp_nil' _) (Path.comp_nil' _) ih
  | δ w => exact hg (fun w => PreCell.δ w) w.comp_nil'
  | γ w => exact hg (fun w => PreCell.γ w) w.comp_nil'
  | κ w => exact hg (fun w => PreCell.κ w) w.comp_nil'
  | lam w => exact hg (fun w => PreCell.lam w) w.comp_nil'
  | ρ w => exact hg (fun w => PreCell.ρ w) w.comp_nil'

/-- The associativity law of whiskering, on formal 2-morphisms. -/
def PreCell.then_then {i j k l : Ob} {u v : Path i j} (a : PreCell u v) (x : Path j k) (y : Path k l) :
    HEq ((a.then x).then y) (a.then (x.comp y)) := by
  have hc : ∀ {i j : Ob} {u v w u' v' w' : Path i j} (a : PreCell u v) (b : PreCell v w) (a' : PreCell u' v')
      (b' : PreCell v' w'), u = u' → v = v' → w = w' → HEq a a' → HEq b b' → HEq (a.comp b) (a'.comp b') := by
    rintro i j u v w _ _ _ a b a' b' rfl rfl rfl h h'; cases h; cases h'; rfl
  have hw : ∀ {i j k : Ob} (g : Gen i j) {u v u' v' : Path j k} (a : PreCell u v) (a' : PreCell u' v'), u = u' →
      v = v' → HEq a a' → HEq (a.whisk g) (a'.whisk g) := by
    rintro i j k g u v _ _ a a' rfl rfl h; cases h; rfl
  have hg : ∀ {α : Type} {i j : Ob} {s t : α → Path i j} (f : ∀ w, PreCell (s w) (t w)) {w w' : α}, w = w' →
      HEq (f w) (f w') := by
    rintro α i j s t f w _ rfl; rfl
  induction a with
  | id w => exact hg (fun w => PreCell.id w) (w.assoc' x y)
  | comp a b iha ihb => exact hc _ _ _ _ (Path.assoc' _ _ _) (Path.assoc' _ _ _) (Path.assoc' _ _ _) (iha x) (ihb x)
  | whisk g a ih => exact hw g _ _ (Path.assoc' _ _ _) (Path.assoc' _ _ _) (ih x)
  | δ w => exact hg (fun w => PreCell.δ w) (w.assoc' x y)
  | γ w => exact hg (fun w => PreCell.γ w) (w.assoc' x y)
  | κ w => exact hg (fun w => PreCell.κ w) (w.assoc' x y)
  | lam w => exact hg (fun w => PreCell.lam w) (w.assoc' x y)
  | ρ w => exact hg (fun w => PreCell.ρ w) (w.assoc' x y)

/-- Whiskering by a path preserves identities. -/
def whiskP_id : {i j k : Ob} → (f : Path i j) → (u : Path j k) → whiskP f (𝟙 u) = 𝟙 (f.comp u)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons g f, u => (congrArg (whiskG g) (whiskP_id f u)).trans (Quot.sound (.whisk_id g _))

/-- Whiskering by a generator preserves vertical composition. -/
def whiskG_comp {i j k : Ob} (g : Gen i j) {u v w : Path j k} (a : u ⟶ v) (b : v ⟶ w) :
    whiskG g (a ≫ b) = whiskG g a ≫ whiskG g b := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; exact Quot.sound (.whisk_comp g a b)

/-- Whiskering by a path preserves vertical composition. -/
def whiskP_comp : {i j k : Ob} → (f : Path i j) → {u v w : Path j k} → (a : u ⟶ v) → (b : v ⟶ w) →
    whiskP f (a ≫ b) = whiskP f a ≫ whiskP f b
  | _, _, _, .nil, _, _, _, _, _ => rfl
  | _, _, _, .cons g f, _, _, _, a, b => (congrArg (whiskG g) (whiskP_comp f a b)).trans (whiskG_comp g _ _)

/-- The interchange law of `D_ℓ^op`. -/
def cell_exchange {i j k : Ob} {u u' : Path i j} {w w' : Path j k} (a : PreCell u u') (b : w ⟶ w') :
    (a.then w).mk ≫ whiskP u' b = whiskP u b ≫ (a.then w').mk := by
  induction a with
  | id u => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | comp a a' ih ih' =>
    change (PreCell.mk (a.then w) ≫ PreCell.mk (a'.then w)) ≫ _ = _ ≫ (PreCell.mk (a.then w') ≫ PreCell.mk (a'.then w'))
    rw [Category.assoc, ih', ← Category.assoc, ih, Category.assoc]
  | whisk g a ih =>
    exact (whiskG_comp g _ _).symm.trans ((congrArg (whiskG g) (ih _)).trans (whiskG_comp g _ _))
  | δ x =>
    change _ ≫ whiskG .d (whiskG .e (whiskP x b)) = whiskP x b ≫ _
    obtain ⟨b'⟩ := whiskP x b
    exact Quot.sound (.δ b')
  | γ x =>
    change _ ≫ whiskG .c (whiskG .e (whiskP x b)) = whiskP x b ≫ _
    obtain ⟨b'⟩ := whiskP x b
    exact Quot.sound (.γ b')
  | κ x =>
    change _ ≫ whiskG .d (whiskG .q (whiskP x b)) = whiskG .d (whiskG .p (whiskP x b)) ≫ _
    obtain ⟨b'⟩ := whiskP x b
    exact Quot.sound (.κ b')
  | lam x =>
    change _ ≫ whiskG .c (whiskG .q (whiskP x b)) = whiskG .c (whiskG .r (whiskP x b)) ≫ _
    obtain ⟨b'⟩ := whiskP x b
    exact Quot.sound (.lam b')
  | ρ x =>
    change _ ≫ whiskG .d (whiskG .r (whiskP x b)) = whiskG .c (whiskG .p (whiskP x b)) ≫ _
    obtain ⟨b'⟩ := whiskP x b
    exact Quot.sound (.ρ b')

/-- Whiskering by a composite path that comes first. -/
def comp_whiskP : {i j k l : Ob} → (f : Path i j) → (g : Path j k) → {u v : Path k l} → (a : u ⟶ v) →
    HEq (whiskP (f.comp g) a) (whiskP f (whiskP g a))
  | _, _, _, _, .nil, _, _, _, _ => HEq.rfl
  | _, _, _, _, .cons x f, g, _, _, a =>
    whiskG_heq x (Path.assoc' _ _ _) (Path.assoc' _ _ _) (comp_whiskP f g a)

/-- Whiskering on the two sides. -/
def whiskP_thenP : {i j k l : Ob} → (f : Path i j) → {u v : Path j k} → (a : u ⟶ v) → (w : Path k l) →
    HEq (thenP (whiskP f a) w) (whiskP f (thenP a w))
  | _, _, _, _, .nil, _, _, _, _ => HEq.rfl
  | _, _, _, _, .cons x f, _, _, a, w => by
    have h : thenP (whiskG x (whiskP f a)) w = whiskG x (thenP (whiskP f a) w) := by
      obtain ⟨a'⟩ := whiskP f a
      rfl
    exact (heq_of_eq h).trans (whiskG_heq x (Path.assoc' _ _ _) (Path.assoc' _ _ _) (whiskP_thenP f a w))

/-- The 2-category `D_ℓ^op`, the shape of lax co-coherence data: the free 2-category on three objects, the arrows
`d, c : 1 ⟶ 2`, `e : 2 ⟶ 1`, `p, q, r : 2 ⟶ 3` and the 2-cells `δ : 1 ⟶ e d`, `γ : 1 ⟶ e c`, `κ : p d ⟶ q d`,
`λ : r c ⟶ q c`, `ρ : p c ⟶ r d`. -/
abbrev Dl : TwoCat where
  Ob := Ob
  Hom := Path
  one _ := .nil
  comp := Path.comp
  whiskL f _ _ a := whiskP f a
  whiskR a g := thenP a g
  whiskL_id := whiskP_id
  whiskL_comp f _ _ _ a b := whiskP_comp f a b
  whiskR_id _ _ := rfl
  whiskR_comp a b g := by obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; rfl
  exchange a b := by obtain ⟨a⟩ := a; exact cell_exchange a b
  one_comp _ := rfl
  comp_one := Path.comp_nil'
  assoc := Path.assoc'
  one_whiskL _ := HEq.rfl
  whiskR_one a := by
    obtain ⟨a⟩ := a; exact mk_heq (Path.comp_nil' _) (Path.comp_nil' _) a.then_nil
  comp_whiskL f g _ _ a := comp_whiskP f g a
  whiskR_whiskR a g h := by
    obtain ⟨a⟩ := a; exact mk_heq (Path.assoc' _ _ _) (Path.assoc' _ _ _) (a.then_then g h)
  whiskL_whiskR f _ _ a h := whiskP_thenP f a h

/-- The ordinal sum `f ⊕ g` of two monotone maps between finite ordinals: the monoidal product of the augmented
simplex category `Δ_a`, whose objects are the finite ordinals `n = {0 < ... < n-1}` (so `n = 0` is the unit `[-1]`)
and whose morphisms `m ⟶ n` are the monotone maps `Fin m →o Fin n`. -/
def osum {m n m' n' : ℕ} (f : Fin m →o Fin n) (g : Fin m' →o Fin n') :
    Fin (m + m') →o Fin (n + n') where
  toFun i := if h : i.val < m then ⟨(f ⟨i.val, h⟩).val, by omega⟩
    else ⟨n + (g ⟨i.val - m, by omega⟩).val, by omega⟩
  monotone' := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [hi, hj, dite_true]
      exact f.monotone (a := ⟨i.val, hi⟩) (b := ⟨j.val, hj⟩) hij
    · simp only [hi, hj, dite_true, dite_false]
      change (f _).val ≤ n + _
      omega
    · omega
    · simp only [hi, hj, dite_false]
      have := g.monotone (a := ⟨i.val - m, by omega⟩) (b := ⟨j.val - m, by omega⟩)
        (show i.val - m ≤ j.val - m by omega)
      change n + (g _).val ≤ n + (g _).val
      have h2 : (g ⟨i.val - m, by omega⟩).val ≤ (g ⟨j.val - m, by omega⟩).val := this
      omega

/-- The unique monotone map from the ordinal `n` to the terminal ordinal `1 = {0}`. -/
def collapse (n : ℕ) : Fin n →o Fin 1 where
  toFun _ := 0
  monotone' _ _ _ := le_rfl

/-- Pointwise equality of monotone maps between finite ordinals, along equalities of the ordinals. -/
def finHEq {m n m' n' : ℕ} (hm : m = m') (hn : n = n') {f : Fin m →o Fin n} {g : Fin m' →o Fin n'}
    (h : ∀ (i : ℕ) (hi : i < m) (hi' : i < m'), (f ⟨i, hi⟩).val = (g ⟨i, hi'⟩).val) : HEq f g := by
  cases hm; cases hn
  exact heq_of_eq (OrderHom.ext _ _ (funext fun i => Fin.ext (h i.val i.isLt i.isLt)))

/-- The value of an ordinal sum below `m`. -/
def osum_lt {m n m' n' : ℕ} (f : Fin m →o Fin n) (g : Fin m' →o Fin n') (i : ℕ) (hi : i < m + m') (h : i < m) :
    (osum f g ⟨i, hi⟩).val = (f ⟨i, h⟩).val := congrArg Fin.val (dif_pos h)

/-- The value of an ordinal sum from `m` on. -/
def osum_ge {m n m' n' : ℕ} (f : Fin m →o Fin n) (g : Fin m' →o Fin n') (i : ℕ) (hi : i < m + m') (h : ¬ i < m) :
    (osum f g ⟨i, hi⟩).val = n + (g ⟨i - m, by omega⟩).val := congrArg Fin.val (dif_neg h)

/-- The ordinal sum of identities is an identity. -/
def osum_id (m n : ℕ) : osum (OrderHom.id : Fin m →o Fin m) (OrderHom.id : Fin n →o Fin n) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun i => Fin.ext ?_)
  obtain ⟨i, hi⟩ := i
  by_cases h : i < m
  · exact osum_lt _ _ i hi h
  · refine (osum_ge _ _ i hi h).trans ?_
    change m + (i - m) = i
    omega

/-- The ordinal sum preserves composition (interchange). -/
def osum_comp {m n k m' n' k' : ℕ} (f : Fin m →o Fin n) (g : Fin n →o Fin k) (f' : Fin m' →o Fin n')
    (g' : Fin n' →o Fin k') : osum (g.comp f) (g'.comp f') = (osum g g').comp (osum f f') := by
  refine OrderHom.ext _ _ (funext fun i => Fin.ext ?_)
  obtain ⟨i, hi⟩ := i
  by_cases h : i < m
  · refine (osum_lt _ _ i hi h).trans ?_
    have h1 : osum f f' ⟨i, hi⟩ = ⟨(f ⟨i, h⟩).val, by omega⟩ := Fin.ext (osum_lt f f' i hi h)
    change _ = (osum g g' (osum f f' ⟨i, hi⟩)).val
    rw [h1]
    exact (osum_lt g g' _ _ (f ⟨i, h⟩).isLt).symm
  · refine (osum_ge _ _ i hi h).trans ?_
    have h1 : osum f f' ⟨i, hi⟩ = ⟨n + (f' ⟨i - m, by omega⟩).val, by omega⟩ := Fin.ext (osum_ge f f' i hi h)
    change _ = (osum g g' (osum f f' ⟨i, hi⟩)).val
    rw [h1]
    refine Eq.trans ?_ (osum_ge g g' _ _ (by omega)).symm
    change k + (g' (f' _)).val = k + (g' _).val
    congr 3
    apply Fin.ext
    change _ = n + _ - n
    omega

/-- The ordinal sum is associative. -/
def osum_assoc {m n m' n' m'' n'' : ℕ} (f : Fin m →o Fin n) (g : Fin m' →o Fin n') (h : Fin m'' →o Fin n'') :
    HEq (osum (osum f g) h) (osum f (osum g h)) := by
  refine finHEq (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (fun i hi hi' => ?_)
  by_cases h1 : i < m
  · exact (osum_lt _ _ i hi (by omega)).trans ((osum_lt f g i _ h1).trans (osum_lt f _ i hi' h1).symm)
  · by_cases h2 : i < m + m'
    · refine (osum_lt _ _ i hi h2).trans ((osum_ge f g i _ h1).trans (Eq.trans ?_ (osum_ge f _ i hi' h1).symm))
      rw [osum_lt g h (i - m) _ (by omega)]
    · refine (osum_ge _ _ i hi h2).trans (Eq.trans ?_ (osum_ge f _ i hi' h1).symm)
      rw [osum_ge g h (i - m) _ (by omega), Nat.add_assoc]
      congr 4
      apply Fin.ext
      change i - (m + m') = i - m - m'
      omega

/-- The 1-morphisms of `BΔ_a`: the finite ordinals `n = {0 < ... < n-1}`. -/
def FinOrd : Type := ℕ

/-- The identity map of the ordinal `n`. -/
abbrev oid (n : ℕ) : Fin n →o Fin n := OrderHom.id

/-- The augmented simplex category `Δ_a`: finite ordinals and monotone maps. -/
instance : Category.{0} FinOrd where
  Hom (m n : ℕ) := Fin m →o Fin n
  id n := oid n
  comp {m n k : ℕ} (f : Fin m →o Fin n) (g : Fin n →o Fin k) := g.comp f

/-- The 2-category `BΔ_a`: the one-object 2-category of the strict monoidal category `(Δ_a, +, 0)`. The composite
`first n, then m` is the ordinal sum `m + n`. -/
abbrev BDelta : TwoCat where
  Ob := Unit
  Hom _ _ := FinOrd
  one _ := (0 : ℕ)
  comp n m := Nat.add m n
  whiskL n _ _ b := osum b (oid n)
  whiskR a m := osum (oid m) a
  whiskL_id n m := osum_id m n
  whiskL_comp n _ _ _ a b := osum_comp a b (oid n) (oid n)
  whiskR_id n m := osum_id m n
  whiskR_comp a b m := osum_comp (oid m) (oid m) a b
  exchange {_ _ _ n n' m m'} a b :=
    (osum_comp (oid m) b a (oid n')).symm.trans (osum_comp b (oid m') (oid n) a)
  one_comp _ := rfl
  comp_one n := Nat.zero_add n
  assoc a b c := (Nat.add_assoc c b a).symm
  one_whiskL {_ _ m m'} a := finHEq (m := Nat.add m 0) (n := Nat.add m' 0) rfl rfl
    (fun i hi hi' => osum_lt a (oid 0) i hi hi')
  whiskR_one {_ _ m m'} a := finHEq (m := Nat.add 0 m) (n := Nat.add 0 m') (Nat.zero_add _) (Nat.zero_add _)
    (fun i hi hi' => (osum_ge (oid 0) a i hi (Nat.not_lt_zero i)).trans (Nat.zero_add _))
  comp_whiskL {_ _ _ _} n m _ _ a := by
    have h := osum_assoc a (oid m) (oid n)
    have e : osum (oid m) (oid n) = oid (Nat.add m n) := osum_id m n
    rw [e] at h
    exact h.symm
  whiskR_whiskR {_ _ _ _ _ _} a m k := by
    have h := osum_assoc (oid k) (oid m) a
    have e : osum (oid k) (oid m) = oid (Nat.add k m) := osum_id k m
    rw [e] at h
    exact h.symm
  whiskL_whiskR {_ _ _ _} n _ _ a k := (osum_assoc (oid k) a (oid n)).symm

/-- The ordinal to which `Q : D_ℓ^op ⥤ BΔ_a` sends a generator: `d` and `p` go to `1`, the 1-morphism of `BΔ_a` that a
monad sends to `T`; the arrows `c, e, q, r` go to the identity `0`. -/
def Gen.val {i j : Ob} : Gen i j → ℕ
  | .d => 1
  | .p => 1
  | .c => 0
  | .e => 0
  | .q => 0
  | .r => 0

/-- The functor `Q` on 1-morphisms. -/
def Path.val : {i j : Ob} → Path i j → ℕ
  | _, _, .nil => 0
  | _, _, .cons g u => u.val + g.val

/-- The functor `Q` on formal 2-morphisms: `δ` goes to the unit `0 ⟶ 1`, `κ` goes to the multiplication `2 ⟶ 1`, and
`γ, λ, ρ` go to identities. -/
def PreCell.val : {i j : Ob} → {u v : Path i j} → PreCell u v → (Fin u.val →o Fin v.val)
  | _, _, _, _, .id _ => OrderHom.id
  | _, _, _, _, .comp a b => b.val.comp a.val
  | _, _, _, _, .whisk g a => osum a.val (OrderHom.id : Fin g.val →o Fin g.val)
  | _, _, _, _, .δ w => (osum (oid w.val) (collapse 0) : Fin (w.val + 0) →o Fin (w.val + 1))
  | _, _, _, _, .γ _ => OrderHom.id
  | _, _, _, _, .κ w => (osum (oid w.val) (collapse 2) : Fin (w.val + 2) →o Fin (w.val + 1))
  | _, _, _, _, .lam _ => OrderHom.id
  | _, _, _, _, .ρ _ => OrderHom.id

/-- Adding the empty ordinal changes nothing. -/
def osum_zero {m n : ℕ} (f : Fin m →o Fin n) :
    osum f (OrderHom.id : Fin 0 →o Fin 0) = f :=
  OrderHom.ext _ _ (funext fun i => Fin.ext (osum_lt f _ i.val i.isLt i.isLt))

/-- `Q` respects the relations of `D_ℓ^op`. -/
def CellRel.val {i j : Ob} {u v : Path i j} {a b : PreCell u v} (h : CellRel a b) : a.val = b.val := by
  induction h with
  | comp_left b _ ih => exact congrArg (fun t => b.val.comp t) ih
  | comp_right a _ ih => exact congrArg (fun t => OrderHom.comp t a.val) ih
  | whisk g _ ih => exact congrArg (fun t => osum t (OrderHom.id : Fin g.val →o Fin g.val)) ih
  | id_comp a => rfl
  | comp_id a => rfl
  | assoc a b c => rfl
  | whisk_id g u => exact osum_id _ _
  | whisk_comp g a b => exact osum_comp a.val b.val (OrderHom.id : Fin g.val →o Fin g.val) OrderHom.id
  | δ b =>
    change (osum (osum b.val (OrderHom.id : Fin 0 →o Fin 0)) (OrderHom.id : Fin 1 →o Fin 1)).comp
      (osum OrderHom.id (collapse 0)) = (osum OrderHom.id (collapse 0)).comp b.val
    have h := osum_comp OrderHom.id b.val (collapse 0) (OrderHom.id : Fin 1 →o Fin 1)
    have h' := osum_comp b.val OrderHom.id (OrderHom.id : Fin 0 →o Fin 0) (collapse 0)
    rw [osum_zero] at h' ⊢
    exact h.symm.trans h'
  | γ b =>
    change osum (osum b.val (OrderHom.id : Fin 0 →o Fin 0)) (OrderHom.id : Fin 0 →o Fin 0) = b.val
    rw [osum_zero, osum_zero]
  | @κ _ w w' b =>
    have h := osum_comp (oid w.val) b.val (collapse 2) (oid 1)
    have h' := osum_comp b.val (oid w'.val) (oid 2) (collapse 2)
    have h2 : osum (osum b.val (oid 1)) (oid 1) = osum b.val (oid 2) := by
      have h3 := eq_of_heq (osum_assoc b.val (oid 1) (oid 1))
      rw [osum_id] at h3
      exact h3
    have h4 : (osum (osum b.val (oid 0)) (oid 1)).comp (osum (oid w.val) (collapse 2)) =
        (osum (oid w'.val) (collapse 2)).comp
          (osum (osum b.val (oid 1)) (oid 1) : Fin (w.val + 1 + 1) →o Fin (w'.val + 1 + 1)) := by
      rw [osum_zero, h2]
      exact h.symm.trans h'
    exact h4
  | lam b => rfl
  | ρ b =>
    change (osum (osum b.val (OrderHom.id : Fin 0 →o Fin 0)) (OrderHom.id : Fin 1 →o Fin 1)) =
      osum (osum b.val (OrderHom.id : Fin 1 →o Fin 1)) (OrderHom.id : Fin 0 →o Fin 0)
    rw [osum_zero, osum_zero]

/-- `Q` preserves composition of 1-morphisms. -/
def Path.val_comp : {i j k : Ob} → (u : Path i j) → (w : Path j k) → (u.comp w).val = w.val + u.val
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons g u, w => (congrArg (fun t => t + g.val) (u.val_comp w)).trans (Nat.add_assoc _ _ _)

/-- The ordinal sum respects heterogeneous equality. -/
def osum_heq {m n m₁ n₁ k l k₁ l₁ : ℕ} {f : Fin m →o Fin n} {f₁ : Fin m₁ →o Fin n₁} {g : Fin k →o Fin l}
    {g₁ : Fin k₁ →o Fin l₁} (h1 : m = m₁) (h2 : n = n₁) (h3 : k = k₁) (h4 : l = l₁) (h : HEq f f₁) (h' : HEq g g₁) :
    HEq (osum f g) (osum f₁ g₁) := by
  cases h1; cases h2; cases h3; cases h4; cases h; cases h'; rfl

/-- The functor `Q` on 2-morphisms. -/
def cellVal {i j : Ob} {u v : Path i j} (a : u ⟶ v) : Fin u.val →o Fin v.val :=
  Quot.lift PreCell.val (fun _ _ h => h.val) a

/-- `Q` preserves whiskering by a path that comes first. -/
def cellVal_whiskP : {i j k : Ob} → (f : Path i j) → {u v : Path j k} → (a : u ⟶ v) →
    HEq (cellVal (whiskP f a)) (osum (cellVal a) (OrderHom.id : Fin f.val →o Fin f.val))
  | _, _, _, .nil, _, _, a => (heq_of_eq (osum_zero (cellVal a))).symm
  | _, _, _, .cons g f, u, v, a => by
    have h : cellVal (whiskG g (whiskP f a)) =
        osum (cellVal (whiskP f a)) (OrderHom.id : Fin g.val →o Fin g.val) := by
      obtain ⟨a'⟩ := whiskP f a
      rfl
    refine (heq_of_eq h).trans ((osum_heq (f.val_comp u) (f.val_comp v) rfl rfl (cellVal_whiskP f a) HEq.rfl).trans ?_)
    have h2 := osum_assoc (cellVal a) (OrderHom.id : Fin f.val →o Fin f.val) (OrderHom.id : Fin g.val →o Fin g.val)
    rw [osum_id] at h2
    exact h2

/-- `Q` preserves whiskering by a path that comes last. -/
def PreCell.val_then {i j k : Ob} {u v : Path i j} (a : PreCell u v) (w : Path j k) :
    HEq (a.then w).val (osum (OrderHom.id : Fin w.val →o Fin w.val) a.val) := by
  have hid : ∀ {m n : ℕ}, m = n → HEq (OrderHom.id : Fin m →o Fin m) (OrderHom.id : Fin n →o Fin n) := by
    rintro m _ rfl; rfl
  have hc : ∀ {a b c a' b' c' : ℕ} (f : Fin a →o Fin b) (g : Fin b →o Fin c) (f' : Fin a' →o Fin b')
      (g' : Fin b' →o Fin c'), a = a' → b = b' → c = c' → HEq f f' → HEq g g' → HEq (g.comp f) (g'.comp f') := by
    rintro a b c _ _ _ f g f' g' rfl rfl rfl h h'; cases h; cases h'; rfl
  induction a with
  | id u => exact (hid (u.val_comp w)).trans (heq_of_eq (osum_id _ _).symm)
  | @comp _ _ x y z a b iha ihb =>
    have h := osum_comp (OrderHom.id : Fin w.val →o Fin w.val) OrderHom.id a.val b.val
    exact (hc _ _ _ _ (x.val_comp w) (y.val_comp w) (z.val_comp w) (iha w) (ihb w)).trans (heq_of_eq h.symm)
  | @whisk _ _ _ g x y a ih =>
    exact (osum_heq (x.val_comp w) (y.val_comp w) rfl rfl (ih w) HEq.rfl).trans (osum_assoc _ _ _)
  | δ x =>
    refine (osum_heq (x.val_comp w) (x.val_comp w) rfl rfl ((hid (x.val_comp w)).trans
      (heq_of_eq (osum_id _ _).symm)) HEq.rfl).trans (osum_assoc _ _ _)
  | γ x => exact (hid (x.val_comp w)).trans (heq_of_eq (osum_id _ _).symm)
  | κ x =>
    exact (osum_heq (g := collapse 2) (g₁ := collapse 2) (x.val_comp w) (x.val_comp w) rfl rfl
      ((hid (x.val_comp w)).trans (heq_of_eq (osum_id _ _).symm)) HEq.rfl).trans
      (osum_assoc (oid w.val) (oid x.val) (collapse 2))
  | lam x => exact (hid (x.val_comp w)).trans (heq_of_eq (osum_id _ _).symm)
  | ρ x => exact (hid (congrArg Nat.succ (x.val_comp w))).trans (heq_of_eq (osum_id w.val (x.val + 1)).symm)

/-- The unfolding 2-functor `Q : D_ℓ^op ⥤ BΔ_a`. It sends the three objects to the unique object, the arrows `d, p` to
`1` and `c, e, q, r` to the identity `0`, the 2-cell `δ` to `0 ⟶ 1`, the 2-cell `κ` to `2 ⟶ 1`, and `γ, λ, ρ` to
identities. For the 2-functor `F : BΔ_a ⥤ Cat` of a monad `(T, η, μ)` on `C`, the composite `F ∘ Q` is the diagram
`C ⇄ C ⇶ C` of the question, with arrows `T, 1, 1` and `T, 1, 1` and with 2-cells `η` and `μ`. -/
def Q : TwoMap Dl BDelta where
  ob _ := ()
  hom u := u.val
  cell a := cellVal a
  cell_id _ := rfl
  cell_comp a b := by obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; rfl
  hom_one _ := rfl
  hom_comp := Path.val_comp
  cell_whiskL f _ _ a := cellVal_whiskP f a
  cell_whiskR a g := by obtain ⟨a⟩ := a; exact a.val_then g

/-- The objects of `Δ_split`: `⟨n⟩` is the nonempty ordinal `[n] = {0 < ... < n}`, which has `n + 1` elements. -/
structure SplitOrd where
  /-- The largest element of the ordinal. -/
  top : ℕ

/-- The morphisms of `Δ_split`: the monotone maps that preserve the largest element. -/
structure SplitHom (a b : SplitOrd) where
  /-- The underlying monotone map, a morphism of `Δ_a`. -/
  map : Fin (a.top + 1) →o Fin (b.top + 1)
  map_last : map (Fin.last a.top) = Fin.last b.top

/-- Two morphisms of `Δ_split` with the same underlying map are equal. -/
def SplitHom.ext {a b : SplitOrd} {f g : SplitHom a b} (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

/-- The category `Δ_split`, a subcategory of `Δ_a`. -/
instance : Category.{0} SplitOrd where
  Hom := SplitHom
  id a := ⟨OrderHom.id, rfl⟩
  comp f g := ⟨g.map.comp f.map, by simp [f.map_last, g.map_last]⟩

/-- The action of a 1-morphism `k` of `BΔ_a` on `Δ_split`, on morphisms: `f ↦ k + f`. -/
def splitLeft (k : ℕ) {s t : SplitOrd} (f : s ⟶ t) : SplitOrd.mk (k + s.top) ⟶ SplitOrd.mk (k + t.top) where
  map := osum (m := k) (n := k) (m' := s.top + 1) (n' := t.top + 1) OrderHom.id f.map
  map_last := by
    have h := congrArg Fin.val f.map_last
    apply Fin.ext
    simpa [osum, Fin.last] using h

/-- The action of a 2-morphism `f` of `BΔ_a` on `Δ_split`, at the object `s`: the map `f + s`. -/
def splitRight {m n : ℕ} (f : Fin m →o Fin n) (s : SplitOrd) :
    SplitOrd.mk (m + s.top) ⟶ SplitOrd.mk (n + s.top) where
  map := osum (m' := s.top + 1) (n' := s.top + 1) f OrderHom.id
  map_last := by
    apply Fin.ext
    simp [osum]

/-- Equality of morphisms of `Δ_split` along equalities of their sources and targets. -/
def splitHEq {a b a' b' : SplitOrd} (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
    (h : HEq f.map g.map) : HEq f g := by
  cases ha; cases hb
  exact heq_of_eq (SplitHom.ext (eq_of_heq h))

/-- Equality of natural transformations along equalities of their sources and targets. -/
def natHEq {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {S T S' T' : A ⥤ B} {a : S ⟶ T}
    {b : S' ⟶ T'} (hS : S = S') (hT : T = T') (h : ∀ x, HEq (a.app x) (b.app x)) : HEq a b := by
  cases hS; cases hT
  exact heq_of_eq (NatTrans.ext (funext fun x => eq_of_heq (h x)))

/-- The action of the 1-morphism `k` of `BΔ_a` on `Δ_split`, the functor `s ↦ k + s`. -/
def splitAct (k : ℕ) : SplitOrd ⥤ SplitOrd where
  obj s := ⟨k + s.top⟩
  map f := splitLeft k f
  map_id s := SplitHom.ext (osum_id k (s.top + 1))
  map_comp f g := SplitHom.ext (osum_comp (oid k) (oid k) f.map g.map)

/-- The action of `0` is the identity. -/
def splitAct_zero : splitAct 0 = 𝟭 SplitOrd :=
  CategoryTheory.Functor.hext (fun s => congrArg SplitOrd.mk (Nat.zero_add s.top))
    (fun s t f => splitHEq (congrArg SplitOrd.mk (Nat.zero_add s.top)) (congrArg SplitOrd.mk (Nat.zero_add t.top))
      (finHEq (m := 0 + (s.top + 1)) (n := 0 + (t.top + 1)) (Nat.zero_add _) (Nat.zero_add _)
        (fun i hi hi' => (osum_ge (oid 0) f.map i hi (Nat.not_lt_zero i)).trans (Nat.zero_add _))))

/-- The action of `m + n` is the composite of the actions of `n` and `m`. -/
def splitAct_add (n m : ℕ) : splitAct (m + n) = splitAct n ⋙ splitAct m :=
  CategoryTheory.Functor.hext (fun s => congrArg SplitOrd.mk (Nat.add_assoc m n s.top))
    (fun s t f => splitHEq (congrArg SplitOrd.mk (Nat.add_assoc m n s.top))
      (congrArg SplitOrd.mk (Nat.add_assoc m n t.top)) (by
        have h := osum_assoc (oid m) (oid n) f.map
        rw [show osum (oid m) (oid n) = oid (m + n) from osum_id m n] at h
        exact h))

/-- The weight `W : BΔ_a ⥤ Cat` of Eilenberg--Moore objects: `W(∗) = Δ_split`, and `Δ_a` acts on it by the
restriction of the ordinal sum, `n · s = n + s`. -/
def splitWeight : CatFunctor.{0, 0} BDelta where
  C _ := SplitOrd
  act k := splitAct k
  act₂ {_ _ m n} f :=
    { app := fun s => splitRight f s
      naturality := fun {s t} g => SplitHom.ext
        ((osum_comp (oid m) f g.map (oid (t.top + 1))).symm.trans
          (osum_comp f (oid n) (oid (s.top + 1)) g.map)) }
  act₂_id n := NatTrans.ext (funext fun s => SplitHom.ext (osum_id n (s.top + 1)))
  act₂_comp {_ _ _ _ _} f g := NatTrans.ext (funext fun s => SplitHom.ext
    (osum_comp f g (oid (s.top + 1)) (oid (s.top + 1))))
  act_one _ := splitAct_zero
  act_comp n m := splitAct_add n m
  act₂_whiskL {_ _ _} n {m m'} a := natHEq (splitAct_add n m) (splitAct_add n m') (fun s =>
    splitHEq (congrArg SplitOrd.mk (Nat.add_assoc _ _ _)) (congrArg SplitOrd.mk (Nat.add_assoc _ _ _)) (by
      have h := osum_assoc a (oid n) (oid (s.top + 1))
      have e : osum (oid n) (oid (s.top + 1)) = oid (Nat.add n (s.top + 1)) := osum_id _ _
      rw [e] at h
      exact h))
  act₂_whiskR {_ _ _ n n'} a m := natHEq (splitAct_add n m) (splitAct_add n' m) (fun s =>
    splitHEq (congrArg SplitOrd.mk (Nat.add_assoc _ _ _)) (congrArg SplitOrd.mk (Nat.add_assoc _ _ _))
      (osum_assoc (oid m) a (oid (s.top + 1))))

/-- The objects of the category `W_ℓ(j)`, the value at `j` of Lack's weight: the 1-morphisms `1 ⟶ j` of `D_ℓ^op`. -/
def LackOb (j : Ob) : Type := Path .one j

/-- Formal morphisms of `W_ℓ(j)`: the composites of 2-morphisms of `D_ℓ^op` between 1-morphisms `1 ⟶ j` and of new
morphisms `ξ_v : v d ⟶ v c`, one for each 1-morphism `v : 2 ⟶ j`. -/
inductive PreLack {j : Ob} : Path .one j → Path .one j → Type
  /-- A 2-morphism of `D_ℓ^op`. -/
  | of {u v : Path .one j} (a : u ⟶ v) : PreLack u v
  /-- The inserted morphism `ξ_v : v d ⟶ v c`. -/
  | ξ (v : Path .two j) : PreLack (.cons .d v) (.cons .c v)
  /-- Composition. -/
  | comp {u v w : Path .one j} (a : PreLack u v) (b : PreLack v w) : PreLack u w

/-- The relations between formal morphisms of `W_ℓ(j)`: the laws of a category, the functoriality of `of`, the
naturality of `ξ_v` in `v`, and the two equations of a lax codescent object, for every 1-morphism `w : 3 ⟶ j` and for
every 1-morphism `w : 1 ⟶ j`. -/
inductive LackRel {j : Ob} : {u v : Path .one j} → PreLack u v → PreLack u v → Prop
  | comp_left {u v w : Path .one j} {a a' : PreLack u v} (b : PreLack v w) :
      LackRel a a' → LackRel (a.comp b) (a'.comp b)
  | comp_right {u v w : Path .one j} (a : PreLack u v) {b b' : PreLack v w} :
      LackRel b b' → LackRel (a.comp b) (a.comp b')
  | id_comp {u v : Path .one j} (a : PreLack u v) : LackRel ((PreLack.of (𝟙 u)).comp a) a
  | comp_id {u v : Path .one j} (a : PreLack u v) : LackRel (a.comp (.of (𝟙 v))) a
  | assoc {u v w x : Path .one j} (a : PreLack u v) (b : PreLack v w) (c : PreLack w x) :
      LackRel ((a.comp b).comp c) (a.comp (b.comp c))
  | of_comp {u v w : Path .one j} (a : u ⟶ v) (b : v ⟶ w) : LackRel (.of (a ≫ b)) ((PreLack.of a).comp (.of b))
  | ξ_naturality {v v' : Path .two j} (b : v ⟶ v') :
      LackRel ((PreLack.of (whiskG .d b)).comp (.ξ v')) ((PreLack.ξ v).comp (.of (whiskG .c b)))
  | descent (w : Path .three j) :
      LackRel ((PreLack.ξ (.cons .p w)).comp ((PreLack.of (PreCell.ρ w).mk).comp
          ((PreLack.ξ (.cons .r w)).comp (.of (PreCell.lam w).mk))))
        ((PreLack.of (PreCell.κ w).mk).comp (.ξ (.cons .q w)))
  | unit (w : Path .one j) :
      LackRel ((PreLack.of (PreCell.δ w).mk).comp (.ξ (.cons .e w))) (.of (PreCell.γ w).mk)

/-- The category `W_ℓ(j)`: the lax codescent object in `Cat` of the lax coherence datum
`D_ℓ^op(3, j) ⇶ D_ℓ^op(2, j) ⇄ D_ℓ^op(1, j)` of representables, by generators and relations. -/
instance lackCat (j : Ob) : Category.{0} (LackOb j) where
  Hom u v := Quot (LackRel (j := j) (u := u) (v := v))
  id u := Quot.mk _ (.of (@CategoryStruct.id (Path .one j) _ u))
  comp := Quot.map₂ PreLack.comp (fun a _ _ h => .comp_right a h) (fun _ _ b h => .comp_left b h)
  id_comp a := by obtain ⟨a⟩ := a; exact Quot.sound (.id_comp a)
  comp_id a := by obtain ⟨a⟩ := a; exact Quot.sound (.comp_id a)
  assoc a b c := by obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c; exact Quot.sound (.assoc a b c)

/-- The object of `W_ℓ(j)` given by a 1-morphism. -/
def lackOb {j : Ob} (u : Path .one j) : LackOb j := u

/-- The morphism of `W_ℓ(j)` represented by a formal one. -/
def PreLack.mk {j : Ob} {u v : Path .one j} (a : PreLack u v) : lackOb u ⟶ lackOb v := Quot.mk _ a

/-- The action of a 1-morphism `f : j ⟶ k` of `D_ℓ^op` on formal morphisms of `W_ℓ(j)`. -/
def PreLack.then {j k : Ob} (f : Path j k) : {u v : Path .one j} → PreLack u v → PreLack (u.comp f) (v.comp f)
  | _, _, .of a => .of (thenP a f)
  | _, _, .ξ v => .ξ (v.comp f)
  | _, _, .comp a b => .comp (a.then f) (b.then f)

/-- Whiskering by a generator commutes with whiskering by a path on the other side. -/
def whiskG_then {i j k l : Ob} (g : Gen i j) {u v : Path j k} (a : u ⟶ v) (w : Path k l) :
    thenP (whiskG g a) w = whiskG g (thenP a w) := by
  obtain ⟨a⟩ := a; rfl

/-- Whiskering by a path that comes last preserves composition. -/
def thenP_comp {i j k : Ob} {u v w : Path i j} (a : u ⟶ v) (b : v ⟶ w) (f : Path j k) :
    thenP (a ≫ b) f = thenP a f ≫ thenP b f := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; rfl

/-- The action of a 1-morphism respects the relations of `W_ℓ`. -/
def LackRel.then {j k : Ob} (f : Path j k) {u v : Path .one j} {a b : PreLack u v} (h : LackRel a b) :
    LackRel (a.then f) (b.then f) := by
  induction h with
  | comp_left b _ ih => exact .comp_left _ ih
  | comp_right a _ ih => exact .comp_right _ ih
  | id_comp a => exact .id_comp _
  | comp_id a => exact .comp_id _
  | assoc a b c => exact .assoc _ _ _
  | of_comp a b =>
    simp only [PreLack.then]
    rw [thenP_comp]
    exact .of_comp _ _
  | ξ_naturality b =>
    simp only [PreLack.then]
    erw [whiskG_then .d b f, whiskG_then .c b f]
    exact .ξ_naturality (thenP b f)
  | descent w => exact .descent (w.comp f)
  | unit w => exact .unit (w.comp f)

/-- The functor `W_ℓ(f) : W_ℓ(j) ⥤ W_ℓ(k)`, `u ↦ f u`. -/
def lackAct {j k : Ob} (f : Path j k) : LackOb j ⥤ LackOb k where
  obj u := lackOb (Path.comp u f)
  map a := Quot.map (fun b => b.then f) (fun _ _ h => h.then f) a
  map_id u := rfl
  map_comp a b := by obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; rfl

/-- Equality of morphisms of `W_ℓ(j)` from equality of formal ones, along equalities of sources and targets. -/
def lackHEq {j : Ob} {u v u' v' : Path .one j} (hu : u = u') (hv : v = v') {a : PreLack u v} {b : PreLack u' v'}
    (h : HEq a b) : HEq a.mk b.mk := by
  cases hu; cases hv; cases h; rfl

/-- Equality of the morphisms `of a` along equalities of sources and targets. -/
def ofHEq {j : Ob} {u v u' v' : Path .one j} (hu : u = u') (hv : v = v') {a : u ⟶ v} {b : u' ⟶ v'}
    (h : HEq a b) : HEq (PreLack.of a) (PreLack.of b) := by
  cases hu; cases hv; cases h; rfl

/-- Congruence for formal composition in `W_ℓ(j)`. -/
def compHEq {j : Ob} {u v w u' v' w' : Path .one j} (hu : u = u') (hv : v = v') (hw : w = w') {a : PreLack u v}
    {b : PreLack v w} {a' : PreLack u' v'} {b' : PreLack v' w'} (h : HEq a a') (h' : HEq b b') :
    HEq (a.comp b) (a'.comp b') := by
  cases hu; cases hv; cases hw; cases h; cases h'; rfl

/-- Congruence for the inserted morphisms `ξ_v`. -/
def ξHEq {j : Ob} {v v' : Path .two j} (h : v = v') : HEq (PreLack.ξ v) (PreLack.ξ v') := by
  cases h; rfl

/-- `W_ℓ` preserves identity 1-morphisms. -/
def lackAct_one (j : Ob) : lackAct (.nil : Path j j) = 𝟭 (LackOb j) := by
  refine CategoryTheory.Functor.hext (fun u => Path.comp_nil' u) ?_
  rintro u v ⟨a⟩
  have h : ∀ {u v : Path .one j} (a : PreLack u v), HEq (a.then .nil) a := by
    intro u v a
    induction a with
    | of a => exact ofHEq (Path.comp_nil' _) (Path.comp_nil' _) (Dl.whiskR_one a)
    | ξ v => exact ξHEq v.comp_nil'
    | comp a b iha ihb => exact compHEq (Path.comp_nil' _) (Path.comp_nil' _) (Path.comp_nil' _) iha ihb
  exact lackHEq (Path.comp_nil' _) (Path.comp_nil' _) (h a)

/-- `W_ℓ` preserves composition of 1-morphisms. -/
def lackAct_comp {i j k : Ob} (f : Path i j) (g : Path j k) : lackAct (f.comp g) = lackAct f ⋙ lackAct g := by
  refine CategoryTheory.Functor.hext (fun u => (Path.assoc' u f g).symm) ?_
  rintro u v ⟨a⟩
  have h : ∀ {u v : Path .one i} (a : PreLack u v), HEq (a.then (f.comp g)) ((a.then f).then g) := by
    intro u v a
    induction a with
    | of a => exact ofHEq (Path.assoc' _ _ _).symm (Path.assoc' _ _ _).symm (Dl.whiskR_whiskR a f g).symm
    | ξ v => exact ξHEq (v.assoc' f g).symm
    | comp a b iha ihb =>
      exact compHEq (Path.assoc' _ _ _).symm (Path.assoc' _ _ _).symm (Path.assoc' _ _ _).symm iha ihb
  exact lackHEq (Path.assoc' _ _ _).symm (Path.assoc' _ _ _).symm (h a)

/-- Lack's weight `W_ℓ : D_ℓ^op ⥤ Cat`: the lax codescent object, computed objectwise, of the lax coherence datum that
the dual Yoneda embedding `(D_ℓ^op)^op ⥤ [D_ℓ^op, Cat]` provides. -/
def lackWeight : CatFunctor.{0, 0} Dl where
  C j := LackOb j
  cat j := lackCat j
  act f := lackAct f
  act₂ {i j : Ob} {f g : Path i j} a :=
    { app := fun u => (PreLack.of (whiskP (i := .one) u a)).mk
      naturality := by
        have key : ∀ {u v : Path .one i} (b : PreLack u v), (b.then f).mk ≫ (PreLack.of (whiskP v a)).mk =
            (PreLack.of (whiskP u a)).mk ≫ (b.then g).mk := by
          intro u v b
          induction b with
          | of b =>
            exact (Quot.sound (LackRel.of_comp _ _)).symm.trans
              ((congrArg (fun t => (PreLack.of t).mk) (Dl.exchange b a)).trans (Quot.sound (LackRel.of_comp _ _)))
          | ξ v => exact (Quot.sound (LackRel.ξ_naturality (whiskP v a))).symm
          | comp b b' ih ih' =>
            change (PreLack.mk (b.then f) ≫ PreLack.mk (b'.then f)) ≫ _ =
              _ ≫ (PreLack.mk (b.then g) ≫ PreLack.mk (b'.then g))
            rw [Category.assoc, ih', ← Category.assoc, ih, Category.assoc]
        rintro u v ⟨b⟩
        exact key b }
  act₂_id f := NatTrans.ext (funext fun u => congrArg (fun t => (PreLack.of t).mk) (whiskP_id (i := .one) u f))
  act₂_comp a b := NatTrans.ext (funext fun u =>
    (congrArg (fun t => (PreLack.of t).mk) (whiskP_comp (i := .one) u a b)).trans (Quot.sound (LackRel.of_comp _ _)))
  act_one j := lackAct_one j
  act_comp f g := lackAct_comp f g
  act₂_whiskL {i j k : Ob} (f : Path i j) _ _ a := natHEq (lackAct_comp _ _) (lackAct_comp _ _) (fun u =>
    lackHEq (Path.assoc' _ _ _).symm (Path.assoc' _ _ _).symm (ofHEq (Path.assoc' _ _ _).symm (Path.assoc' _ _ _).symm
      (comp_whiskP (i := .one) u f a).symm))
  act₂_whiskR {i j k : Ob} _ _ a (g : Path j k) := natHEq (lackAct_comp _ _) (lackAct_comp _ _) (fun u =>
    lackHEq (Path.assoc' _ _ _).symm (Path.assoc' _ _ _).symm (ofHEq (Path.assoc' _ _ _).symm (Path.assoc' _ _ _).symm
      (whiskP_thenP (i := .one) u a g).symm))

/-- The functor `X(g)` for a generating arrow `g` of `D_ℓ^op`. -/
def CatFunctor.gen (X : CatFunctor.{v, u} Dl) {i j : Ob} (g : Gen i j) : X.C i ⥤ X.C j := X.act (.cons g .nil)

/-- The value of `X` at a composite `h g` of two generating arrows. -/
def CatFunctor.obj_two (X : CatFunctor.{v, u} Dl) {i j k : Ob} (g : Gen i j) (h : Gen j k) (x : X.C i) :
    (X.act (.cons g (.cons h .nil) : Path i k)).obj x = (X.gen h).obj ((X.gen g).obj x) :=
  CategoryTheory.Functor.congr_obj (X.act_comp (.cons g .nil : Path i j) (.cons h .nil : Path j k)) x

/-- The value of `X` at an identity. -/
def CatFunctor.obj_nil (X : CatFunctor.{v, u} Dl) {i : Ob} (x : X.C i) : (X.act (.nil : Path i i)).obj x = x :=
  CategoryTheory.Functor.congr_obj (X.act_one i) x

/-- The component at `x` of the value of `X : D_ℓ^op ⥤ Cat` at a 2-cell `h g ⟶ h' g'`. -/
def CatFunctor.square (X : CatFunctor.{v, u} Dl) {i j j' k : Ob} {g : Gen i j} {h : Gen j k} {g' : Gen i j'}
    {h' : Gen j' k} (a : (.cons g (.cons h .nil) : Path i k) ⟶ .cons g' (.cons h' .nil)) (x : X.C i) :
    (X.gen h).obj ((X.gen g).obj x) ⟶ (X.gen h').obj ((X.gen g').obj x) :=
  eqToHom (X.obj_two g h x).symm ≫ (X.act₂ a).app x ≫ eqToHom (X.obj_two g' h' x)

/-- The component at `x` of the value of `X : D_ℓ^op ⥤ Cat` at a 2-cell `1 ⟶ h g`. -/
def CatFunctor.loop (X : CatFunctor.{v, u} Dl) {i j : Ob} {g : Gen i j} {h : Gen j i}
    (a : (.nil : Path i i) ⟶ .cons g (.cons h .nil)) (x : X.C i) : x ⟶ (X.gen h).obj ((X.gen g).obj x) :=
  eqToHom (X.obj_nil x).symm ≫ (X.act₂ a).app x ≫ eqToHom (X.obj_two g h x)

/-- An object of the lax descent object of a lax co-coherence datum `X : D_ℓ^op ⥤ Cat`: an object `x` of `X(1)` with a
morphism `ξ : d x ⟶ c x` (an inserter), subject to the equation in `X(3)` and the equation in `X(1)` (two
equifiers). -/
structure Desc (X : CatFunctor.{v, u} Dl) where
  /-- The object of `X(1)`. -/
  obj : X.C .one
  /-- The inserted morphism. -/
  ξ : (X.gen .d).obj obj ⟶ (X.gen .c).obj obj
  assoc : (X.gen .p).map ξ ≫ X.square (PreCell.ρ .nil).mk obj ≫ (X.gen .r).map ξ ≫
    X.square (PreCell.lam .nil).mk obj = X.square (PreCell.κ .nil).mk obj ≫ (X.gen .q).map ξ
  unit : X.loop (PreCell.δ .nil).mk obj ≫ (X.gen .e).map ξ = X.loop (PreCell.γ .nil).mk obj

/-- A morphism of the lax descent object: a morphism of `X(1)` compatible with the inserted morphisms. -/
structure DescHom {X : CatFunctor.{v, u} Dl} (a b : Desc X) where
  /-- The underlying morphism. -/
  hom : a.obj ⟶ b.obj
  comm : (X.gen .d).map hom ≫ b.ξ = a.ξ ≫ (X.gen .c).map hom

/-- Two morphisms of the lax descent object with the same underlying morphism are equal. -/
def DescHom.ext {X : CatFunctor.{v, u} Dl} {a b : Desc X} {f g : DescHom a b} (e : f.hom = g.hom) : f = g := by
  cases f; cases g; cases e; rfl

/-- The lax descent object in `Cat` of a lax co-coherence datum `X : D_ℓ^op ⥤ Cat`. -/
instance (X : CatFunctor.{v, u} Dl) : Category.{v} (Desc X) where
  Hom := DescHom
  id a := ⟨𝟙 a.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp f := by apply DescHom.ext; exact Category.id_comp _
  comp_id f := by apply DescHom.ext; exact Category.comp_id _
  assoc f g h := by apply DescHom.ext; exact Category.assoc _ _ _

/-- The forgetful functor from the lax descent object of `X` to `X(1)`. -/
def descForget (X : CatFunctor.{v, u} Dl) : Desc X ⥤ X.C .one where
  obj d := d.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Components of heterogeneously equal natural transformations. -/
def appHEq {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {S T S' T' : A ⥤ B} {a : S ⟶ T}
    {b : S' ⟶ T'} (hS : S = S') (hT : T = T') (h : HEq a b) (x : A) : HEq (a.app x) (b.app x) := by
  cases hS; cases hT; cases h; rfl

section naturality
variable {D : TwoCat} {W : CatFunctor.{v₁, u₁} D} {X : CatFunctor.{v₂, u₂} D}

/-- Naturality of a 2-natural transformation on objects. -/
def TwoNat.obj_act (h : TwoNat W X) {i j : D.Ob} (f : D.Hom i j) (x : W.C i) :
    (h.fn j).obj ((W.act f).obj x) = (X.act f).obj ((h.fn i).obj x) := CategoryTheory.Functor.congr_obj (h.comm f) x

/-- Naturality of a 2-natural transformation on morphisms. -/
def TwoNat.map_act (h : TwoNat W X) {i j : D.Ob} (f : D.Hom i j) {x y : W.C i} (m : x ⟶ y) :
    (h.fn j).map ((W.act f).map m) =
      eqToHom (h.obj_act f x) ≫ (X.act f).map ((h.fn i).map m) ≫ eqToHom (h.obj_act f y).symm :=
  CategoryTheory.Functor.congr_hom (h.comm f) m

/-- Naturality of a 2-natural transformation with respect to 2-cells. -/
def TwoNat.map_act₂ (h : TwoNat W X) {i j : D.Ob} {f g : D.Hom i j} (a : f ⟶ g) (x : W.C i) :
    (h.fn j).map ((W.act₂ a).app x) =
      eqToHom (h.obj_act f x) ≫ (X.act₂ a).app ((h.fn i).obj x) ≫ eqToHom (h.obj_act g x).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (appHEq (h.comm f) (h.comm g) (h.comm₂ a) x)

/-- The compatibility of a modification with the actions. -/
def Modif.app_act {h k : TwoNat W X} (m : h ⟶ k) {i j : D.Ob} (f : D.Hom i j) (x : W.C i) :
    (m.nat j).app ((W.act f).obj x) =
      eqToHom (h.obj_act f x) ≫ (X.act f).map ((m.nat i).app x) ≫ eqToHom (k.obj_act f x).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (appHEq (h.comm f) (k.comm f) (m.comm f) x)
end naturality

/-- Composition with casts does not change a morphism. -/
def castHEq {A : Type u} [Category.{v} A] {x y x' y' : A} (p : x = x') (f : x' ⟶ y') (q : y' = y) :
    HEq (eqToHom p ≫ f ≫ eqToHom q) f := by
  cases p; cases q; simp

/-- The image of a morphism composed with casts. -/
def mapCastHEq {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (G : A ⥤ B) {x y x' y' : A}
    (p : x = x') (f : x' ⟶ y') (q : y' = y) : HEq (G.map (eqToHom p ≫ f ≫ eqToHom q)) (G.map f) := by
  cases p; cases q; simp

section evaluation
variable {V : CatFunctor.{v₁, u₁} Dl} {X : CatFunctor.{v₂, u₂} Dl} (h : TwoNat V X)

/-- Naturality on objects, for one generating arrow. -/
def TwoNat.obj_gen {i j : Ob} (g : Gen i j) (x : V.C i) :
    (X.gen g).obj ((h.fn i).obj x) = (h.fn j).obj ((V.gen g).obj x) :=
  (h.obj_act (.cons g .nil : Path i j) x).symm

/-- Naturality on objects, for two generating arrows. -/
def TwoNat.obj_gen₂ {i j k : Ob} (g : Gen i j) (g' : Gen j k) (x : V.C i) :
    (X.gen g').obj ((X.gen g).obj ((h.fn i).obj x)) = (h.fn k).obj ((V.gen g').obj ((V.gen g).obj x)) :=
  (congrArg (X.gen g').obj (h.obj_gen g x)).trans (h.obj_gen g' _)

/-- Naturality on morphisms, for one generating arrow. -/
def TwoNat.map_gen {i j : Ob} (g : Gen i j) {x y : V.C i} (m : x ⟶ y) {x' y' : X.C i} {m' : x' ⟶ y'}
    (hx : x' = (h.fn i).obj x) (hy : y' = (h.fn i).obj y) (hm : HEq m' ((h.fn i).map m)) :
    HEq ((X.gen g).map m') ((h.fn j).map ((V.gen g).map m)) := by
  cases hx; cases hy; cases hm
  exact ((conj_eqToHom_iff_heq' _ _ _ _).1 (h.map_act (.cons g .nil : Path i j) m)).symm

/-- Naturality with respect to the 2-cells `h g ⟶ h' g'`. -/
def TwoNat.map_square {i j j' k : Ob} {g : Gen i j} {l : Gen j k} {g' : Gen i j'} {l' : Gen j' k}
    (a : (.cons g (.cons l .nil) : Path i k) ⟶ .cons g' (.cons l' .nil)) (x : V.C i) :
    HEq (X.square a ((h.fn i).obj x)) ((h.fn k).map (V.square a x)) :=
  (castHEq _ _ _).trans (((conj_eqToHom_iff_heq' _ _ _ _).1 (h.map_act₂ a x)).symm.trans (mapCastHEq _ _ _ _).symm)

/-- Naturality with respect to the 2-cells `1 ⟶ h g`. -/
def TwoNat.map_loop {i j : Ob} {g : Gen i j} {l : Gen j i} (a : (.nil : Path i i) ⟶ .cons g (.cons l .nil))
    (x : V.C i) : HEq (X.loop a ((h.fn i).obj x)) ((h.fn i).map (V.loop a x)) :=
  (castHEq _ _ _).trans (((conj_eqToHom_iff_heq' _ _ _ _).1 (h.map_act₂ (D := Dl) a x)).symm.trans
    (mapCastHEq _ _ _ _).symm)

/-- The compatibility of a modification with a generating arrow. -/
def Modif.app_gen {h k : TwoNat V X} (m : h ⟶ k) {i j : Ob} (g : Gen i j) (x : V.C i) :
    HEq ((X.gen g).map ((m.nat i).app x)) ((m.nat j).app ((V.gen g).obj x)) :=
  ((conj_eqToHom_iff_heq' _ _ _ _).1 (m.app_act (D := Dl) (.cons g .nil : Path i j) x)).symm
end evaluation

/-- The action of a 2-natural transformation `h : V ⟶ X` on lax descent data, `x ↦ h(x)` and `ξ ↦ h(ξ)`. For a fixed
`w` in the lax descent object of `V` this is a functor from `{V, X} = [D_ℓ^op, Cat](V, X)` to the lax descent object
of `X`. -/
def evalAt {V : CatFunctor.{v₁, u₁} Dl} (w : Desc V) (X : CatFunctor.{v₂, u₂} Dl) : TwoNat V X ⥤ Desc X where
  obj h :=
    { obj := (h.fn .one).obj w.obj
      ξ := eqToHom (h.obj_gen .d w.obj) ≫ (h.fn .two).map w.ξ ≫ eqToHom (h.obj_gen .c w.obj).symm
      assoc := by
        have e : ∀ {k : Ob} (g : Gen .two k), HEq ((X.gen g).map (eqToHom (h.obj_gen .d w.obj) ≫
            (h.fn .two).map w.ξ ≫ eqToHom (h.obj_gen .c w.obj).symm)) ((h.fn k).map ((V.gen g).map w.ξ)) := fun g =>
          h.map_gen g w.ξ (h.obj_gen .d w.obj) (h.obj_gen .c w.obj) (castHEq _ _ _)
        have h1 := congrArg (h.fn .three).map w.assoc
        simp only [Functor.map_comp] at h1
        exact eq_of_heq ((heqComp (h.obj_gen₂ _ _ _) (h.obj_gen₂ _ _ _) (h.obj_gen₂ _ _ _) (e .p)
          (heqComp (h.obj_gen₂ _ _ _) (h.obj_gen₂ _ _ _) (h.obj_gen₂ _ _ _) (h.map_square _ _)
            (heqComp (h.obj_gen₂ _ _ _) (h.obj_gen₂ _ _ _) (h.obj_gen₂ _ _ _) (e .r) (h.map_square _ _)))).trans
          ((heq_of_eq h1).trans (heqComp (h.obj_gen₂ _ _ _) (h.obj_gen₂ _ _ _) (h.obj_gen₂ _ _ _) (h.map_square _ _)
            (e .q)).symm))
      unit := by
        have e : HEq ((X.gen .e).map (eqToHom (h.obj_gen .d w.obj) ≫
            (h.fn .two).map w.ξ ≫ eqToHom (h.obj_gen .c w.obj).symm)) ((h.fn .one).map ((V.gen .e).map w.ξ)) :=
          h.map_gen .e w.ξ (h.obj_gen .d w.obj) (h.obj_gen .c w.obj) (castHEq _ _ _)
        have h1 := congrArg (h.fn .one).map w.unit
        simp only [Functor.map_comp] at h1
        exact eq_of_heq ((heqComp rfl (h.obj_gen₂ _ _ _) (h.obj_gen₂ _ _ _) (h.map_loop _ _) e).trans
          ((heq_of_eq h1).trans (h.map_loop _ _).symm)) }
  map {h k} θ :=
    { hom := (θ.nat .one).app w.obj
      comm := eq_of_heq ((heqComp (h.obj_gen _ _) (k.obj_gen _ _) (k.obj_gen _ _) (θ.app_gen .d w.obj)
        (castHEq _ _ _)).trans ((heq_of_eq ((θ.nat .two).naturality w.ξ).symm).trans
          (heqComp (h.obj_gen _ _) (h.obj_gen _ _) (k.obj_gen _ _) (castHEq _ _ _) (θ.app_gen .c w.obj)).symm)) }
  map_id h := rfl
  map_comp f g := rfl

section monad
variable (F : CatFunctor.{v, u} BDelta)

/-- The value of `F : BΔ_a ⥤ Cat` at the 1-morphism `n`. -/
abbrev CatFunctor.pow (n : ℕ) : F.C () ⥤ F.C () := F.act (i := ()) (j := ()) n

/-- The value of `F : BΔ_a ⥤ Cat` at a 2-morphism. -/
abbrev CatFunctor.pow₂ {m n : ℕ} (f : Fin m →o Fin n) : F.pow m ⟶ F.pow n :=
  F.act₂ (i := ()) (j := ()) (f := m) (g := n) f

/-- `F` preserves the identity 1-morphism. -/
def CatFunctor.pow_zero : F.pow 0 = 𝟭 (F.C ()) := F.act_one ()

/-- `F` preserves composition of 1-morphisms. -/
def CatFunctor.pow_add (m n : ℕ) : F.pow (m + n) = F.pow n ⋙ F.pow m :=
  F.act_comp (i := ()) (j := ()) (k := ()) n m

/-- `F` preserves the identity 2-morphisms. -/
def CatFunctor.pow₂_id (n : ℕ) : F.pow₂ (oid n) = 𝟙 (F.pow n) := F.act₂_id (i := ()) (j := ()) n

/-- `F` preserves vertical composition of 2-morphisms. -/
def CatFunctor.pow₂_comp {m n k : ℕ} (f : Fin m →o Fin n) (g : Fin n →o Fin k) :
    F.pow₂ (g.comp f) = F.pow₂ f ≫ F.pow₂ g := F.act₂_comp (i := ()) (j := ()) (f := m) (g := n) (h := k) f g

/-- `F` at a 2-morphism whiskered by `n` from above. -/
def CatFunctor.pow₂_left {m m' : ℕ} (f : Fin m →o Fin m') (n : ℕ) (x : F.C ()) :
    (F.pow₂ (osum f (oid n))).app x =
      eqToHom (CategoryTheory.Functor.congr_obj (F.pow_add m n) x) ≫ (F.pow₂ f).app ((F.pow n).obj x) ≫
        eqToHom (CategoryTheory.Functor.congr_obj (F.pow_add m' n) x).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (appHEq (F.pow_add m n) (F.pow_add m' n)
    (F.act₂_whiskL (i := ()) (j := ()) (k := ()) n (g := m) (g' := m') f) x)

/-- `F` at a 2-morphism whiskered by `n` from below. -/
def CatFunctor.pow₂_right {m m' : ℕ} (f : Fin m →o Fin m') (n : ℕ) (x : F.C ()) :
    (F.pow₂ (osum (oid n) f)).app x =
      eqToHom (CategoryTheory.Functor.congr_obj (F.pow_add n m) x) ≫ (F.pow n).map ((F.pow₂ f).app x) ≫
        eqToHom (CategoryTheory.Functor.congr_obj (F.pow_add n m') x).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (appHEq (F.pow_add n m) (F.pow_add n m')
    (F.act₂_whiskR (i := ()) (j := ()) (k := ()) (f := m) (f' := m') f n) x)

/-- The unit `1 ⟶ T` of the monad classified by `F : BΔ_a ⥤ Cat`, where `T = F(1)`: the image of `0 ⟶ 1`. -/
def CatFunctor.η : 𝟭 (F.C ()) ⟶ F.pow 1 := eqToHom F.pow_zero.symm ≫ F.pow₂ (collapse 0)

/-- The multiplication `T T ⟶ T` of the monad classified by `F : BΔ_a ⥤ Cat`: the image of `2 ⟶ 1`. -/
def CatFunctor.μ : F.pow 1 ⋙ F.pow 1 ⟶ F.pow 1 := eqToHom (F.pow_add 1 1).symm ≫ F.pow₂ (collapse 2)

/-- The monad `T = F(1)` on `F(∗)` classified by a 2-functor `F : BΔ_a ⥤ Cat`. -/
def CatFunctor.monad : Monad (F.C ()) where
  toFunctor := F.pow 1
  η := F.η
  μ := F.μ
  assoc x := by
    have h1 := F.pow₂_right (collapse 2) 1 x
    have h2 := F.pow₂_left (collapse 2) 1 x
    have h3 := congrArg (fun t => t.app x) (F.pow₂_comp (osum (oid 1) (collapse 2)) (collapse 2))
    have h4 := congrArg (fun t => t.app x) (F.pow₂_comp (osum (collapse 2) (oid 1)) (collapse 2))
    have h5 : (collapse 2).comp (osum (oid 1) (collapse 2)) = (collapse 2).comp (osum (collapse 2) (oid 1)) := rfl
    rw [h5, h4] at h3
    simp only [CatFunctor.μ, NatTrans.comp_app, eqToHom_app, Functor.map_comp, eqToHom_map, Category.assoc] at h1 h2 h3 ⊢
    rw [h1, h2] at h3
    rw [← cancel_epi (eqToHom (show (F.pow (1 + (1 + 1))).obj x = (F.pow 1).obj ((F.pow 1).obj ((F.pow 1).obj x)) by
      rw [F.pow_add 1 (1 + 1), F.pow_add 1 1]; rfl))]
    simpa using h3.symm
  left_unit x := by
    have h2 := F.pow₂_left (collapse 0) 1 x
    have h4 := congrArg (fun t => t.app x) (F.pow₂_comp (osum (collapse 0) (oid 1)) (collapse 2))
    have h5 : (collapse 2).comp (osum (collapse 0) (oid 1)) = oid 1 := by
      ext i
      omega
    rw [h5, F.pow₂_id] at h4
    simp only [CatFunctor.μ, CatFunctor.η, NatTrans.comp_app, eqToHom_app, NatTrans.id_app, Category.assoc] at h2 h4 ⊢
    rw [h2] at h4
    change _ = 𝟙 ((F.pow 1).obj x)
    have h6 := h4.symm
    simp at h6 ⊢
    exact h6
  right_unit x := by
    have h2 := F.pow₂_right (collapse 0) 1 x
    have h4 := congrArg (fun t => t.app x) (F.pow₂_comp (osum (oid 1) (collapse 0)) (collapse 2))
    have h5 : (collapse 2).comp (osum (oid 1) (collapse 0)) = oid 1 := by
      ext i
      omega
    rw [h5, F.pow₂_id] at h4
    simp only [CatFunctor.μ, CatFunctor.η, NatTrans.comp_app, eqToHom_app, NatTrans.id_app, Functor.map_comp, eqToHom_map,
      Category.assoc] at h2 h4 ⊢
    rw [h2] at h4
    change _ = 𝟙 ((F.pow 1).obj x)
    have h6 := h4.symm
    simp at h6 ⊢
    exact h6
end monad

theorem main :
    ∃ (w : Desc lackWeight) (θ : TwoNat lackWeight (splitWeight.restrict Q)),
      (w.obj = lackOb .nil ∧ ∀ X : CatFunctor.{v, u} Dl, IsCatIso (evalAt w X)) ∧
      ((θ.fn .one).obj (lackOb .nil) = SplitOrd.mk 0 ∧
        IsLeftKanExtension.{0, 0, 0, 0, v, u} Q lackWeight splitWeight θ) ∧
      ∀ F : CatFunctor.{v, u} BDelta, ∃ Φ : Desc (F.restrict Q) ⥤ F.monad.Algebra,
        IsCatIso Φ ∧ Φ ⋙ F.monad.forget = descForget (F.restrict Q) := by sorry

end OMA.S_mo_372573_c2
