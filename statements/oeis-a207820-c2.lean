-- corrects: oeis-a207820
import Mathlib

/-!
OEIS A207820 (https://oeis.org/A207820), with A = A025584.
The offset is 1 and the first three terms are 2. In particular (6,9)
contains no member of A since 7 follows the prime 5. We correct the
printed lower bound 3 to 4, the first index after these exceptions.
-/

namespace OMA.S_oeis_a207820_c2

def inA (p : ℕ) : Prop := p.Prime ∧ ¬ (p - 2).Prime

/-- x and y are consecutive members of A, with an empty scaled open interval. -/
def qualifies (n x : ℕ) : Prop :=
  inA x ∧ ∃ y : ℕ, x < y ∧ inA y ∧
    (∀ z : ℕ, x < z → z < y → ¬ inA z) ∧
    (∀ q : ℕ, x * n < q → q < y * n → ¬ inA q)

theorem main : ∀ n : ℕ, 4 ≤ n →
    ∃ p : ℕ, IsLeast {x | qualifies n x} p ∧ p.Prime ∧ (p + 4).Prime := by
  sorry

end OMA.S_oeis_a207820_c2
