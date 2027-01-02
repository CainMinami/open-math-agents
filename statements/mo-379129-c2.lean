-- corrects: mo-379129
import Mathlib

/-!
Do gerbes induce surjections on etale fundamental groups?, https://mathoverflow.net/questions/379129
Credit: @pankajarm
Partial answer: the case of stacks over a point with the trivial topology, i.e. groupoids, where a gerbe is a functor
`F : X ⥤ Y` that is essentially surjective and full. A finite covering of `X` is modelled as a functor from `X` to finite
sets, pullback along `F` is composition with `F`. Proved: pullback of finite coverings is fully faithful; a covering `W`
of `Y` is connected iff its pullback to `X` is; and a covering `V` of `X` is a pullback from `Y` iff every automorphism
`k` with `F k = 1` acts trivially on `V`. The first two are the covering-space form of "surjective on fundamental groups".
Algebraic stacks, the étale topology and étale fundamental groups themselves are not covered.
-/

namespace OMA.S_mo_379129_c2

open CategoryTheory

/-- A finite covering of a groupoid is connected when its total space is nonempty and any two of its points are
joined by a morphism of the base that carries one to the other. -/
def ConnectedCover {X : Type} [Category.{0} X] (V : X ⥤ FintypeCat.{0}) : Prop :=
  (∃ x, Nonempty (V.obj x)) ∧
    ∀ (x x' : X) (a : V.obj x) (a' : V.obj x'), ∃ g : x ⟶ x', V.map g a = a'

theorem main :
    ∀ (X Y : Type) [Groupoid.{0} X] [Groupoid.{0} Y] (F : X ⥤ Y), F.EssSurj → F.Full →
      (((Functor.whiskeringLeft X Y FintypeCat.{0}).obj F).Full ∧
        ((Functor.whiskeringLeft X Y FintypeCat.{0}).obj F).Faithful) ∧
      (∀ W : Y ⥤ FintypeCat.{0}, ConnectedCover (F ⋙ W) ↔ ConnectedCover W) ∧
      (∀ V : X ⥤ FintypeCat.{0}, (∃ W : Y ⥤ FintypeCat.{0}, Nonempty (F ⋙ W ≅ V)) ↔
        ∀ (x : X) (k : x ⟶ x), F.map k = 𝟙 (F.obj x) → V.map k = 𝟙 (V.obj x)) := by
  sorry

end OMA.S_mo_379129_c2
