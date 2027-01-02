-- corrects: mo-420675
import Mathlib

/-! MathOverflow 420675. We include the universal property of the finest
ring topology for an epimorphism. Every continuous map of rings admitting
an algebraic factorization through q admits a unique continuous one.
No surjectivity or separation assumption is imposed. -/
namespace OMA.S_mo_420675_c2

theorem main :
    ∀ (R S : Type) [Ring R] [Ring S] (t : RingTopology R)
      (q : R →+* S), CategoryTheory.Epi (RingCat.ofHom q) →
      ∃ u : RingTopology S,
        @Continuous R S t.toTopologicalSpace u.toTopologicalSpace q ∧
        (∀ v : RingTopology S,
          @Continuous R S t.toTopologicalSpace v.toTopologicalSpace q → u ≤ v) ∧
        ∀ (T : Type) [Ring T] (w : RingTopology T) (f : R →+* T),
          @Continuous R T t.toTopologicalSpace w.toTopologicalSpace f →
          (∃ g : S →+* T, g.comp q = f) →
          ∃! g : S →+* T, g.comp q = f ∧
            @Continuous S T u.toTopologicalSpace w.toTopologicalSpace g := by sorry

end OMA.S_mo_420675_c2
