-- corrects: mo-308678
import Mathlib

namespace OMA.S_mo_308678_c2

open Subgroup

/-!
A general lower bound for the normalizer asked for in MathOverflow 308678.
The factor d is the order of the group of automorphisms induced by conjugation.
-/
theorem main : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    ¬ IsMulCommutative G →
    ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), p ∣ Nat.card G →
    IsMulCommutative P →
    ∃ d : ℕ, 2 ≤ d ∧ ¬ p ∣ d ∧
      Nat.card (normalizer (P : Set G)) = d * Nat.card (centralizer (P : Set G)) ∧
      d * Nat.card P ≤ Nat.card (normalizer (P : Set G)) ∧
      (Nat.card P = p → d ∣ p - 1) := by sorry

end OMA.S_mo_308678_c2
