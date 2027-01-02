-- corrects: mo-509689
import Mathlib

/-!
# Does the category of lucid presheaves form a cocompletion under a class of colimits?
Source: https://mathoverflow.net/questions/509689, asked by varkor.

Following Freyd, a presheaf `P : Aᵒᵖ ⥤ Set` on a (possibly large) category `A` is petty if a
small coproduct of representable presheaves maps epimorphically onto it, and lucid if it is petty
and the equaliser of any two maps from a petty presheaf into `P` is again petty. Lack and Tendas
observe that the petty presheaves form the free cocompletion of `A` under small colimits and
(possibly large) cointersections of regular epimorphisms. The asker asks whether, in the same
way, the assignment sending a (possibly large) category `A` to its category of lucid presheaves
exhibits a free cocompletion under some class of colimits, meaning a class of weights; in the
comments the asker adds that no assumption is to be placed on `A`.

The earlier statement mo-509689 indexed its class of weights by a type in the universe of the
objects of `A`, so a size (power-set) diagonalisation refuted it whatever lucid presheaves are.

How `main` matches the question (it is the yes/no question stated positively):
* Sets are `Type v`. `A` ranges over all locally small categories whose objects form a class,
  `A : Type (v + 1)` with `Category.{v} A` ("possibly large"). `IsPetty` and `IsLucid` follow the
  question's definitions word for word, with Mathlib's coproduct `∐`, `Epi` and `equalizer` in
  the presheaf category `Aᵒᵖ ⥤ Type v`; the family `(A_i)` is indexed by a small type, as it must
  be for the coproduct to exist. In a presheaf category every epimorphism is regular, so `Epi` is
  the question's "(regular) epimorphism". `Lucid A` is the full subcategory of lucid presheaves.
* A weight is a pair `(D, W)` of a locally small, possibly large category `D` and a presheaf
  `W : Dᵒᵖ ⥤ Type v`. A class of weights `Φ` is an arbitrary predicate on weights, with no size
  bound on the class. The `W`-weighted colimit of `H : D ⥤ C` is the colimit of `H` composed with
  the projection from the category of elements of `W` (taken opposite, so that an element
  `x ∈ W(d)` gives a colimit injection out of `H d`); maps from it to `X` are exactly the natural
  transformations `W ⟶ C(H -, X)`, which is the usual (Set-enriched) weighted colimit.
* `IsFreeCocompletion Φ L` is the standard universal property: `C` has all `Φ`-weighted colimits,
  and for every locally small, possibly large category `D` with `Φ`-weighted colimits,
  precomposition with `L` is an equivalence between the category of `Φ`-cocontinuous functors
  `C ⥤ D` and the category of all functors `A ⥤ D` (the form used by Lack and Tendas for petty
  presheaves). Testing against more categories `D` would only make the property stronger.
* "The assignment exhibits a free cocompletion" is read as: one class `Φ` works for every `A`, and
  for each `A` the Yoneda embedding factors through `Lucid A` (as `L`, with `L ⋙ ι ≅ yoneda`) and
  `L` exhibits `Lucid A` as the free `Φ`-cocompletion of `A`.
* `main` asks this only for the categories `A` on which every representable presheaf is lucid.
  On any other `A` the Yoneda embedding does not land in `Lucid A`, so there is no unit
  `A ⥤ Lucid A` and the property fails for a trivial reason the asker did not mean. Such `A`
  exist: take two parallel arrows `f g : b ⟶ a` and, for every set `X`, an object `c_X` with one
  arrow `c_X ⟶ b` and one arrow `c_X ⟶ a` (the common composite); the equaliser of `A(-, f)` and
  `A(-, g)` is nonempty exactly at the objects `c_X`, so it is not petty and `A(-, a)` is not
  lucid. Lack and Tendas (Proposition 4.42(2)) likewise treat "`Lcd(A)` contains the
  representables" as a genuine condition. A yes answer to the question implies `main`, so a
  refutation of `main` answers the question no, also in the setting without any assumption on
  `A` that the asker wants.

Prior work: P. Freyd, "Several new concepts: lucid and concordant functors, pre-limits,
pre-completeness, the continuous and concordant completions of categories", LNM 99 (1969),
https://doi.org/10.1007/BFb0081964 (the definitions; his Theorem 1.12, as quoted by B. Chorny and
G. Leoncini, "On the enriched approximate completeness", https://arxiv.org/abs/2610.33543, says
that `A` is approximately complete if and only if the representable presheaves are lucid and the
lucid presheaves are closed under small limits). S. Lack and G. Tendas, "Virtual concepts in the
theory of accessible categories", https://arxiv.org/abs/2205.11056: Remark 4.39 (petty presheaves
as a free cocompletion) and Proposition 4.42, whose condition (2), "`Lcd(A)` is complete and
contains the representables", is shown there by Freyd's theorem to be equivalent to `A` being
pre-complete (approximately complete). J. Rosický, "Cartesian closed exact completions" (1999): lucid presheaves are the small ones when
`A` is approximately complete (cited on the page by austin laine). N. Arkor and D. McDermott,
"Presheaves and cocompletions in formal category theory", Example 9.29,
https://arxiv.org/abs/2604.22370 (petty presheaves as a large free cocompletion). Comments on the
page by Zhen Lin and austin laine. None of these settles the question.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_509689_c2

universe v

/-- A presheaf `P` on `A` is *petty* (Freyd) if there are a small family `(Z i)_{i : I}` of
objects of `A` and an epimorphism `∐ᵢ A(-, Z i) ⟶ P` in the presheaf category. -/
def IsPetty {A : Type (v + 1)} [Category.{v} A] (P : Aᵒᵖ ⥤ Type v) : Prop :=
  ∃ (I : Type v) (Z : I → A) (π : (∐ fun i => yoneda.obj (Z i)) ⟶ P), Epi π

/-- A presheaf `P` is *lucid* (Freyd) if it is petty and, for every petty presheaf `Q` and all
natural transformations `φ ψ : Q ⟶ P`, the equaliser of `φ` and `ψ` is petty. -/
def IsLucid {A : Type (v + 1)} [Category.{v} A] (P : Aᵒᵖ ⥤ Type v) : Prop :=
  IsPetty P ∧ ∀ (Q : Aᵒᵖ ⥤ Type v) (φ ψ : Q ⟶ P), IsPetty Q → IsPetty (equalizer φ ψ)

/-- The category of lucid presheaves on `A`: the full subcategory of `Aᵒᵖ ⥤ Type v` on the
lucid presheaves. -/
abbrev Lucid (A : Type (v + 1)) [Category.{v} A] :=
  ObjectProperty.FullSubcategory (IsLucid (A := A))

/-- A weight: a locally small, possibly large category `Shape` with a presheaf `weight` on it. -/
structure Weight : Type (v + 2) where
  /-- The indexing category of the weight. -/
  Shape : Type (v + 1)
  /-- Its (locally small) category structure. -/
  [cat : Category.{v} Shape]
  /-- The weight itself, a presheaf on `Shape`. -/
  weight : Shapeᵒᵖ ⥤ Type v

/-- The category structure on the indexing category of a weight. -/
instance (W : Weight.{v}) : Category.{v} W.Shape := W.cat

/-- The diagram whose colimit is the `W`-weighted colimit of `H`: `H` composed with the
projection from the opposite of the category of elements of the presheaf `W.weight`. -/
abbrev weightedDiagram (W : Weight.{v}) {C : Type*} [Category* C] (H : W.Shape ⥤ C) :
    W.weight.Elementsᵒᵖ ⥤ C :=
  (CategoryOfElements.π W.weight).leftOp ⋙ H

/-- `C` has all colimits weighted by weights in the class `Φ`. -/
def HasWeightedColimits (Φ : Weight.{v} → Prop) (C : Type*) [Category* C] : Prop :=
  ∀ W, Φ W → ∀ H : W.Shape ⥤ C, HasColimit (weightedDiagram W H)

/-- `F` preserves all colimits weighted by weights in the class `Φ`. -/
def PreservesWeightedColimits (Φ : Weight.{v} → Prop) {C : Type*} [Category* C]
    {D : Type*} [Category* D] (F : C ⥤ D) : Prop :=
  ∀ W, Φ W → ∀ H : W.Shape ⥤ C, PreservesColimit (weightedDiagram W H) F

/-- `L : A ⥤ C` exhibits `C` as the free cocompletion of `A` under `Φ`-weighted colimits: `C` has
`Φ`-weighted colimits, and for every locally small, possibly large category `D` with
`Φ`-weighted colimits, precomposition with `L` is an equivalence from the category of
`Φ`-cocontinuous functors `C ⥤ D` to the category of all functors `A ⥤ D`. -/
def IsFreeCocompletion (Φ : Weight.{v} → Prop) {A : Type (v + 1)} [Category.{v} A]
    {C : Type*} [Category* C] (L : A ⥤ C) : Prop :=
  HasWeightedColimits Φ C ∧
  ∀ (D : Type (v + 1)) [Category.{v} D], HasWeightedColimits Φ D →
    (ObjectProperty.ι (fun F : C ⥤ D => PreservesWeightedColimits Φ F) ⋙
      (Functor.whiskeringLeft A C D).obj L).IsEquivalence

/-- There is a class `Φ` of weights such that, for every (possibly large) locally small category
`A` on which every representable presheaf is lucid, the Yoneda embedding factors through the
lucid presheaves and exhibits `Lucid A` as the free cocompletion of `A` under `Φ`-weighted
colimits. -/
theorem main : ∃ Φ : Weight.{v} → Prop, ∀ (A : Type (v + 1)) [Category.{v} A],
    (∀ a : A, IsLucid (yoneda.obj a)) →
    ∃ L : A ⥤ Lucid A, Nonempty (L ⋙ ObjectProperty.ι _ ≅ yoneda) ∧
      IsFreeCocompletion Φ L := by
  sorry

end OMA.S_mo_509689_c2
