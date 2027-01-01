-- corrects: mo-173562
import Mathlib

/-!
MathOverflow 173562, Sheaves, colimits and closure.

A local extension criterion for witnesses. Around each point of a witnessed
section x, there is a smaller open W on which every witness over any subopen
extends to a witness over W for the same x. No uniqueness or density condition
is imposed. For example, take a relation given by membership of x in an
arbitrary subsheaf of X, with y unrestricted in a flabby Y. This includes
proper dense open subterminals of the terminal X, hence relations which
are not double-negation closed.
-/
namespace OMA.S_mo_173562_c2
open CategoryTheory Limits TopologicalSpace Opposite

theorem main : ∀ (T : TopCat.{0}) (A X Y : TopCat.Sheaf (Type 0) T)
    (φ : A ⟶ X ⨯ Y) [Mono φ],
    let f := φ ≫ prod.fst
    (∀ (U : Opens T) (a : A.obj.obj (op U)) (p : T), p ∈ U →
      ∃ (W : Opens T) (h : W ≤ U), p ∈ W ∧
        ∀ (V : Opens T) (k : V ≤ W) (b : A.obj.obj (op V)),
          f.hom.app (op V) b =
            X.obj.map (homOfLE (k.trans h)).op (f.hom.app (op U) a) →
          ∃ c : A.obj.obj (op W),
            f.hom.app (op W) c = X.obj.map (homOfLE h).op (f.hom.app (op U) a) ∧
            A.obj.map (homOfLE k).op c = b) →
    TopCat.Presheaf.IsSheaf (Subfunctor.range f.hom).toFunctor := by sorry

end OMA.S_mo_173562_c2
