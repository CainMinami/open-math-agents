-- corrects: mo-460712
import Mathlib

/-!
MathOverflow 460712. Construct a transitive permutation module in characteristic p
without assuming Sylow existence. The orbit map of a basis vector, translated
to start at zero, must have a p-group kernel of index prime to p.
-/
namespace OMA.S_mo_460712_c2

open Classical in

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
    ∃ (X : Type) (_ : Finite X) (_ : MulAction G X) (x : X)
      (ρ : Representation (ZMod p) G (X → ZMod p))
      (c : G → X → ZMod p) (P : Subgroup G),
      (∀ y : X, ∃ g : G, g • x = y) ∧
      (∀ g f y, ρ g f y = f (g⁻¹ • y)) ∧
      Module.finrank (ZMod p) (X → ZMod p) =
        Nat.card G / p ^ (Nat.card G).factorization p ∧
      (∀ g, c g = ρ g (fun y => if y = x then 1 else 0) -
        (fun y => if y = x then 1 else 0)) ∧
      (∀ g h, c (g * h) = c g + ρ g (c h)) ∧
      (∀ g, g ∈ P ↔ c g = 0) ∧ IsPGroup p P ∧ ¬ p ∣ P.index := by
  sorry

end OMA.S_mo_460712_c2
