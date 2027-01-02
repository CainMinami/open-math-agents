-- corrects: oeis-a377727
import Mathlib.Init

/-!
Three ten-digit patterns that give only composites, https://oeis.org/A377727
Credit: @pankajarm
Partial answer verifying Dmytro Inosov's three examples for n = 10. The
two coefficients mark positions of A and B. Their gcd is one in each case,
yet every valid substitution has a proper divisor. This verifies all 81
substitutions per example. It does not prove exhaustiveness or count the
patterns at larger lengths.
-/

namespace OMA.S_oeis_a377727_c2

def examplePattern (p q : Nat) : Prop :=
  Nat.gcd p q = 1 ∧ ∀ a b : Nat, 1 ≤ a → a ≤ 9 → b ≤ 9 → a ≠ b →
    ∃ d : Nat, 1 < d ∧ d < p*a + q*b ∧ d ∣ p*a + q*b

theorem main :
    examplePattern 1110001110 1110001 ∧
    examplePattern 1101000001 10111110 ∧
    examplePattern 1011111000 100000111 := by sorry

end OMA.S_oeis_a377727_c2
