-- corrects: mo-453373
import Mathlib

namespace OMA.S_mo_453373_c2

def residue (a p q n : ℕ) : ℕ := (a ^ n % p) % q

/-- The integer with digits f(n), ..., f(n+k-1) in base b, most significant first. -/
def block (b : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => b * block b f n k + f (n + k)

/-- Reduce the denominator of the purely repeating base-(q+1) fraction.
The spare digit q ensures that distinct blocks never represent the same residue. -/
def denominator (a p q : ℕ) : ℕ :=
  let m := (q + 1) ^ (p - 1) - 1
  m / Nat.gcd m (block (q + 1) (residue a p q) 0 (p - 1))

noncomputable def period (a p q : ℕ) : ℕ :=
  orderOf (↑(q + 1) : ZMod (denominator a p q))

/-- One gcd and a multiplicative order determine the least positive period and
all shifts, with no tests on candidate shifts. For a multiple of p the tail
is constant, but the exceptional zeroth term rules out positive periods. -/
theorem main :
    ∀ a p q : ℕ, p.Prime → q.Prime →
      (a % p ≠ 0 → 0 < period a p q ∧
        ∀ r : ℕ, (∀ n : ℕ, residue a p q (n + r) = residue a p q n) ↔
          period a p q ∣ r) ∧
      (a % p = 0 → residue a p q 0 = 1 ∧ ∀ n : ℕ, residue a p q (n + 1) = 0) := by
  sorry

end OMA.S_mo_453373_c2
