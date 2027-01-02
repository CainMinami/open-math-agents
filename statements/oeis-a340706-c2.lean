-- corrects: oeis-a340706
import Mathlib.Init

/-!
Adjacent perfect powers through 128, https://oeis.org/A340706
Credit: @pankajarm
Partial answer for Hugo Pfoertner's sequence. We classify all consecutive
perfect-power pairs ending at most at 128 whose endpoints both have some
exponent greater than two. Squares also count as intervening powers. The
result gives precisely the gaps 5, 17 and 3 in this range and leaves the
asymptotic lower-bound question open.
-/

namespace OMA.S_oeis_a340706_c2

def power (k x : Nat) : Prop := ∃ a b : Nat, 2 ≤ a ∧ k ≤ b ∧ x = a^b

def adjacent (x y : Nat) : Prop :=
  x < y ∧ power 3 x ∧ power 3 y ∧ ∀ z, power 2 z → ¬ (x < z ∧ z < y)

theorem main : ∀ x y : Nat, y ≤ 128 →
    (adjacent x y ↔ (x = 27 ∧ y = 32) ∨ (x = 64 ∧ y = 81) ∨
      (x = 125 ∧ y = 128)) := by sorry

end OMA.S_oeis_a340706_c2
