-- corrects: mo-385627
import Mathlib

/-!
# Sheafification in an arbitrary category
Source: https://mathoverflow.net/questions/385627, asked by jy z.
Let `F` be a presheaf on a topological space `X` with values in a category `C` that has limits and
colimits, so that sheaves and stalks `F_x` make sense. The asker notes that
`∏F : U ↦ ∏_{x ∈ U} F_x` is a sheaf, and expects that, as for sheaves of sets, the sheafification
of `F` should be a subsheaf of `∏F`. The question that closes the post asks whether it is possible
to construct the sheafification by this procedure, that is, as a subsheaf of `∏F`, for such a `C`.
The post also wonders, in passing, whether some further condition on `C` is needed.

The earlier statement mo-385627 replaced the question by a claim about complete lattices in which
the sheaf is recovered from the family of stalks alone, without the presheaf `F`.

How `main` matches the question. `main` is the claim that the procedure always works:
for every category `C` with limits and colimits, every space `X`, every presheaf `F` and every
sheafification `η : F ⟶ S` of `F`, the sheaf `S` is a subsheaf of `∏F`, i.e. there is a
monomorphism `S ⟶ ∏F`.
* `prodStalks F` is `∏F`, with Mathlib's stalks `TopCat.Presheaf.stalk` (colimits over the open
  neighbourhoods) and the restriction maps that forget the points outside the smaller open set.
* `IsSheafification η` is the universal property of the sheafification: every morphism from `F` to
  a sheaf factors uniquely through `η`. `main` quantifies over all sheafifications, so it asks
  nothing where none exists; sheafifications are unique up to isomorphism, so "some
  sheafification embeds in `∏F`" and "every sheafification embeds in `∏F`" are the same claim.
* A subsheaf of `∏F` is a subobject of `∏F`, i.e. a monomorphism into it. Because `C` has limits,
  sheaves are closed under pullbacks of presheaves, so a morphism between sheaves is a
  monomorphism of sheaves exactly when it is one of presheaves; the monomorphism is stated in the
  presheaf category. The monomorphism is not required to be compatible with the canonical maps
  `F ⟶ S` and `F ⟶ ∏F`; this only makes `main` weaker, so a refutation of `main` also refutes
  the compatible version.
* "An arbitrary category with limits and colimits" is read as a locally small category: objects in
  `Type 1` and morphisms in `Type 0`, as for sets or abelian groups, over spaces in `Type 0`, with
  all limits and colimits indexed by `Type 0`. (A category with all small limits whose objects and
  morphisms both lie in `Type 0` is a preorder, by Freyd's theorem, so the large setting is the
  meaningful one.)
* The aside about further conditions on `C` asks for sufficient conditions and is not a single
  proposition; it is not part of `main`. If `main` is false, then limits and colimits alone are not
  enough and some further condition is indeed needed.
Prior work: none found on this exact question; the MathOverflow post has no answers or comments.
For categories of algebraic structures the sheafification exists and has the same underlying sheaf
of sets as the sheafification of sets (Stacks Project, Tag 0086,
https://stacks.math.columbia.edu/tag/0086). Sheaves with values in the opposite of abelian groups
are cosheaves of abelian groups (G. Bredon, Cosheaves and homology, Pacific J. Math. 25 (1968);
J. Curry, Sheaves, Cosheaves and Applications, arXiv:1303.3255).
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_385627_c2

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

/-- The product-of-stalks presheaf `∏F : U ↦ ∏_{x ∈ U} F_x` of a presheaf `F` on `X` with values in
`C`. The restriction along `V ⊆ U` is the projection onto the factors indexed by the points of
`V`. -/
noncomputable def prodStalks {C : Type 1} [Category.{0} C] [HasLimits C] [HasColimits C]
    {X : TopCat.{0}} (F : X.Presheaf C) : X.Presheaf C where
  obj U := ∏ᶜ fun x : U.unop => F.stalk (x : X)
  map {U V} i := Pi.lift fun x : V.unop =>
    Pi.π (fun x : U.unop => F.stalk (x : X)) ⟨x.1, i.unop.le x.2⟩
  map_id U := by ext; simp
  map_comp i j := by ext; simp

/-- `η : F ⟶ S` exhibits the sheaf `S` as a sheafification of the presheaf `F`: every morphism from
`F` to a sheaf `G` factors uniquely through `η` by a morphism of sheaves `S ⟶ G`. -/
def IsSheafification {C : Type 1} [Category.{0} C] {X : TopCat.{0}} {F : X.Presheaf C}
    {S : TopCat.Sheaf C X} (η : F ⟶ S.presheaf) : Prop :=
  ∀ (G : TopCat.Sheaf C X) (f : F ⟶ G.presheaf), ∃! g : S ⟶ G, η ≫ g.hom = f

/-- The sheafification of a presheaf with values in a category with limits and colimits is always a
subsheaf of the product-of-stalks sheaf: for every such `C`, every space `X`, every presheaf `F`
and every sheafification `η : F ⟶ S`, there is a monomorphism `S ⟶ ∏F`. -/
theorem main : ∀ (C : Type 1) [Category.{0} C] [HasLimits C] [HasColimits C] (X : TopCat.{0})
    (F : X.Presheaf C) (S : TopCat.Sheaf C X) (η : F ⟶ S.presheaf),
    IsSheafification η → ∃ m : S.presheaf ⟶ prodStalks F, Mono m := by
  sorry

end OMA.S_mo_385627_c2
