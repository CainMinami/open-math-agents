-- corrects: mo-31174
import Mathlib

/-!
# All associative operations on the natural numbers
Source https://mathoverflow.net/questions/31174 (Elemer E Rosinger)

We classify labelled operations by partitions of nonempty words. Each block
contains exactly one letter, and prefixing or suffixing a letter respects
the partition. These tests involve only words and no unknown multiplication.
Read the product from the block of the two-letter word. The partition is
unique, even on longer words. We represent a nonempty word by head and tail.
The growth clause rules out any universal eventual upper bound on squares.
-/

namespace OMA.S_mo_31174_c2

abbrev Word := ℕ × List ℕ

def partitions := { R : Setoid Word //
  (∀ w, ∃! n : ℕ, R.r w (n, [])) ∧
  (∀ x y, R.r x y → ∀ a : ℕ, R.r (a, x.1 :: x.2) (a, y.1 :: y.2)) ∧
  (∀ x y, R.r x y → ∀ a : ℕ, R.r (x.1, x.2 ++ [a]) (y.1, y.2 ++ [a])) }

theorem main :
    (∃ e : partitions ≃ {f : ℕ → ℕ → ℕ // Std.Associative f},
      ∀ (P : partitions) (a b : ℕ), P.val.r (a, [b]) ((e P).val a b, [])) ∧
    (∀ g : ℕ → ℕ, ∃ f : ℕ → ℕ → ℕ, Std.Associative f ∧
      ∀ N : ℕ, ∃ n ≥ N, g n < f n n) := by sorry

end OMA.S_mo_31174_c2
