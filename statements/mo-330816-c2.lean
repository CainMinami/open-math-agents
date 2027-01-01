-- corrects: mo-330816
import Mathlib

/-!
MathOverflow 330816, pankajarm. We ask the title question, with countable
sets as clarified in the author's comment. The proposed steps A and B
are a route to the equivalence. We include the additional topological question C.
The disproof of the disjunction rules out each equivalence separately.

We use the finite-limit-preserving functor model of Pro(CountableSet)ᵒᵖ
= Ind(CountableSetᵒᵖ). Countable sets are essentially small and have
finite limits. Terminal objects, binary products and equalizers suffice.
Equivalence is spelled out as a fully faithful, essentially surjective
functor, with explicit inverse arrows witnessing object isomorphisms.
-/

namespace OMA.S_mo_330816_c2

structure Alg where
  carrier : Type
  [ba : BooleanAlgebra carrier]
  complete : ∀ {I : Type} [Countable I] (x : I → carrier),
    ∃ a, IsLUB (Set.range x) a

instance algBoolean (A : Alg) : BooleanAlgebra A.carrier := A.ba

structure Hom (A B : Alg) where
  val : A.carrier → B.carrier
  neg : ∀ x, val xᶜ = (val x)ᶜ
  lub : ∀ {I : Type} [Countable I] (x : I → A.carrier) (a),
    IsLUB (Set.range x) a → IsLUB (Set.range (val ∘ x)) (val a)

def Hom.id (A : Alg) : Hom A A := ⟨_root_.id, fun _ => rfl, fun _ _ h => h⟩

def Hom.comp {A B C : Alg} (f : Hom A B) (g : Hom B C) : Hom A C where
  val := g.val ∘ f.val
  neg x := by simp only [Function.comp_apply, f.neg, g.neg]
  lub x a h := g.lub _ _ (f.lub x a h)

structure Lex where
  obj : ∀ X : Type, [Countable X] → Type
  map : ∀ {X Y : Type} [Countable X] [Countable Y], (X → Y) → obj X → obj Y
  ident : ∀ {X : Type} [Countable X] (x : obj X), map id x = x
  comp : ∀ {X Y Z : Type} [Countable X] [Countable Y] [Countable Z]
    (f : X → Y) (g : Y → Z) (x : obj X), map (g ∘ f) x = map g (map f x)
  term : ∃! _ : obj Unit, True
  prod : ∀ {X Y : Type} [Countable X] [Countable Y],
    Function.Bijective (fun z : obj (X × Y) =>
      (map Prod.fst z, map Prod.snd z))
  equal : ∀ {X Y : Type} [Countable X] [Countable Y] (f g : X → Y),
    Function.Injective (map (Subtype.val : {x // f x = g x} → X)) ∧
    ∀ x : obj X, map f x = map g x →
      ∃ z : obj {x // f x = g x}, map Subtype.val z = x

structure NatMap (F G : Lex) where
  app : ∀ {X : Type} [Countable X], F.obj X → G.obj X
  natural : ∀ {X Y : Type} [Countable X] [Countable Y] (f : X → Y) (x : F.obj X),
    app (F.map f x) = G.map f (app x)

def NatMap.id (F : Lex) : NatMap F F := ⟨fun x => x, fun _ _ => rfl⟩

def NatMap.comp {F G H : Lex} (f : NatMap F G) (g : NatMap G H) : NatMap F H where
  app x := g.app (f.app x)
  natural h x := by rw [f.natural, g.natural]

def AlgebraEquivalence : Prop := ∃ (S : Lex → Alg)
    (T : ∀ {F G : Lex}, NatMap F G → Hom (S F) (S G)),
    (∀ F, T (NatMap.id F) = Hom.id (S F)) ∧
    (∀ {F G H} (f : NatMap F G) (g : NatMap G H),
      T (f.comp g) = (T f).comp (T g)) ∧
    (∀ F G, Function.Bijective (@T F G)) ∧
    ∀ A : Alg, ∃ (F : Lex) (i : Hom A (S F)) (j : Hom (S F) A),
      i.comp j = Hom.id A ∧ j.comp i = Hom.id (S F)

structure Space where
  carrier : Type
  [topology : TopologicalSpace carrier]
  regular : CompletelyRegularSpace carrier
  lindelof : LindelofSpace carrier
  intersections : ∀ (u : ℕ → Set carrier), (∀ n, IsOpen (u n)) → IsOpen (⋂ n, u n)

instance spaceTopology (X : Space) : TopologicalSpace X.carrier := X.topology

def SpaceEquivalence : Prop := ∃ (S : Lex → Space)
    (T : ∀ {F G : Lex}, NatMap F G → C((S G).carrier, (S F).carrier)),
    (∀ F, T (NatMap.id F) = ContinuousMap.id (S F).carrier) ∧
    (∀ {F G H} (f : NatMap F G) (g : NatMap G H),
      T (f.comp g) = (T f).comp (T g)) ∧
    (∀ F G, Function.Bijective (@T F G)) ∧
    ∀ X : Space, ∃ F, Nonempty (X.carrier ≃ₜ (S F).carrier)

theorem main : AlgebraEquivalence ∨ SpaceEquivalence := by sorry

end OMA.S_mo_330816_c2
