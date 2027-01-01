-- corrects: mo-117005
import Mathlib

/-!
MathOverflow 117005, https://mathoverflow.net/questions/117005
The asker excluded 1 as a base in a follow-up comment. We state the
stronger constructive answer of joro. For every prescribed third exponent
there are representations with all three bases arbitrarily large.
The first two exponents are 2 and the signs are minus and plus.
-/
namespace OMA.S_mo_117005_c2

theorem main : ∀ (a : ℤ) (p : ℕ), 2 ≤ p → ∀ B : ℕ,
    ∃ x y z : ℤ, (B : ℤ) + 1 < x ∧ (B : ℤ) + 1 < y ∧ (B : ℤ) + 1 < z ∧
      a = x ^ 2 - y ^ 2 + z ^ p := by sorry

end OMA.S_mo_117005_c2
