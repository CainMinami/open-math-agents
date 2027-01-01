-- corrects: mo-477765
import Mathlib

/-!
https://mathoverflow.net/questions/477765

A criterion on (G,A) alone. Take one generator for each A-orbit of maximal
cyclic subgroups. Every independent choice of A-images of these generators
must generate G. The set R may also contain redundant representatives.
-/
namespace OMA.S_mo_477765_c2

def MaxCyclicGen {G : Type} [Group G] (x : G) : Prop :=
  ∀ y : G, Subgroup.zpowers x ≤ Subgroup.zpowers y →
    Subgroup.zpowers y ≤ Subgroup.zpowers x

theorem main : ∀ (G : Type) [Group G] [Finite G] (A : Subgroup (MulAut G)),
    (∀ H : Subgroup G, (∀ x : G, ∃ a : A, a.val x ∈ H) → H = ⊤) ↔
    (∀ R : Set G, (∀ r ∈ R, MaxCyclicGen r) →
      (∀ x : G, MaxCyclicGen x → ∃ r ∈ R, ∃ a : A,
        Subgroup.zpowers (a.val x) = Subgroup.zpowers r) →
      ∀ f : R → A, Subgroup.closure (Set.range fun r : R => (f r).val r.val) = ⊤) := by
  sorry

end OMA.S_mo_477765_c2
