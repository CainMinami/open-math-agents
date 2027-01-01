-- corrects: oeis-a090597
import Mathlib

/-!
OEIS A090597. We use David Scambler's Jacobsthal formula for the
two-component rational link counts and A005418(n-2) for the total.
All counts below are indexed by the crossing number, starting at 3.
-/
namespace OMA.S_oeis_a090597_c2

def J : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => J (n + 1) + 2 * J n

def links (n : ℕ) : ℤ :=
  (J (n - 3) + J (if n % 2 = 0 then n / 2 else (n - 3) / 2)) / 2

def total (n : ℕ) : ℤ := (2 ^ (n - 3) + 2 ^ ((n - 2) / 2)) / 2

def knots (n : ℕ) : ℤ := total n - links n

/-- Modified Jacobsthal sequence with zeros at odd indices. -/
def d (n : ℕ) : ℤ := if n % 2 = 0 then J ((n - 4) / 2) else 0

theorem main :
    (∀ n : ℕ, 4 ≤ n → links n = knots (n - 1) + d n) ∧
    (∀ n : ℕ, 10 ≤ n →
      links n = -links (n - 1) + 5 * (links (n - 2) + links (n - 3))
        - 2 * (links (n - 4) + links (n - 5)) - 8 * (links (n - 6) + links (n - 7))) := by
  sorry

end OMA.S_oeis_a090597_c2
