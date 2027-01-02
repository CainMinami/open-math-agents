-- corrects: oeis-a193138
import Mathlib

namespace OMA.S_oeis_a193138_c2

/-!
OEIS A193138. A satin of step r has points y = r x modulo n.
Quarter-turn symmetry requires r² = -1, so r is automatically a unit.
Reflection identifies r and -r, distinct for n ≥ 3.
-/
noncomputable def squareSatins (n : ℕ) : ℕ :=
  Nat.card {r : ZMod n // r ^ 2 = -1} / 2

noncomputable def primitiveSums (n : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // 0 < p.1 ∧ p.1 < p.2 ∧
    p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) ∧ IsCoprime p.1 p.2}

theorem main : ∀ n : ℕ, 3 ≤ n → squareSatins n = primitiveSums n := by sorry

end OMA.S_oeis_a193138_c2
