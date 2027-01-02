-- corrects: mo-289791
import Mathlib

/-!
A set-family where in each coloring, at least one set is single-colored, https://mathoverflow.net/questions/289791
Credit: @pankajarm
Partial answer: bounds 2^(k-1) ≤ s(k) ≤ C(2k-1,k) for the least size s(k) of a k-uniform family with no
proper 2-colouring (Property B). (a) all k-subsets of a (2k-1)-set force a monochromatic set (Arnaud Mortier's
pigeonhole comment); (b) no k-uniform family on fewer than 2k-1 points forces one (Mortier); (c) every forcing
k-uniform family on any finite ground set has at least 2^(k-1) sets (Erdős' counting bound).
The exact value of s(k) for k ≥ 3 is not covered.
-/

namespace OMA.S_mo_289791_c2

/-- `A` is monochromatic under the 2-colouring `c`. -/
def Mono {α : Type} (c : α → Bool) (A : Finset α) : Prop := ∃ b, ∀ x ∈ A, c x = b

/-- every 2-colouring makes some member of `F` monochromatic. -/
def Forces {α : Type} (F : Finset (Finset α)) : Prop := ∀ c : α → Bool, ∃ A ∈ F, Mono c A

theorem main : ∀ k : ℕ, 1 ≤ k →
    Forces ((Finset.univ : Finset (Fin (2 * k - 1))).powersetCard k) ∧
    (∀ n : ℕ, n < 2 * k - 1 → ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → ¬ Forces F) ∧
    (∀ n : ℕ, ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → Forces F → 2 ^ (k - 1) ≤ F.card) := by
  sorry

end OMA.S_mo_289791_c2
