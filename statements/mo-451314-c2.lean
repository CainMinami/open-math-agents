-- corrects: mo-451314
import Mathlib

/-!
# Countable joins and meets in arbitrary complete lattices

MathOverflow 451314, https://mathoverflow.net/questions/451314

An order-theoretic characterization is that every countably upward directed
subset has a greatest element and every countably downward directed subset
has a least element. The bound condition includes the empty subfamily,
so it forces the directed subset to be nonempty. In the question's property
we include countable sets too, since each can serve as its own witness.
-/

open Set

namespace OMA.S_mo_451314_c2

theorem main :
    ∀ (L : Type) [CompleteLattice L],
      (∀ S : Set L,
        (∃ C ⊆ S, C.Countable ∧ sSup C = sSup S) ∧
        (∃ D ⊆ S, D.Countable ∧ sInf D = sInf S)) ↔
      (∀ A : Set L, (∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, b ≤ a) →
        ∃ a, IsGreatest A a) ∧
      (∀ A : Set L, (∀ B ⊆ A, B.Countable → ∃ a ∈ A, ∀ b ∈ B, a ≤ b) →
        ∃ a, IsLeast A a) := by
  sorry

end OMA.S_mo_451314_c2
