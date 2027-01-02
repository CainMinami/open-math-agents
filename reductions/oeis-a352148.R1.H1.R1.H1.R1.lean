import OMAReductions.R_oeis_a352148_R1_H1_R1
import Mathlib

/-!
# Triangular suffixes of the unshifted even cores in A352148

Source: https://oeis.org/A352148
The parent reduction by @MBimrose treats one nonzero digit. Here we test
every proper decimal suffix, allowing arbitrary digits above the cut.

If both N and its last k digits S are triangular, their odd discriminant
roots x and y satisfy 5^k ∣ (x+y)(x-y). The common part of these two
factors at 5 divides y. Squaring the resulting bound gives a test on N
and S alone. For example, S = 0, 1 or 6 forces 25^k ≤ 4*(8*N+1).
The bound also applies to suffixes with many nonzero digits.

The remaining question is about decimal 0/1 masks passing every such
test. The residue conditions on the root restrict it to even indices
that have no trailing zero. The mask conversion uses A352148.mask_of_allowed.
-/

namespace OMA.R_oeis_a352148_R1_H1_R1_H1_R1

/-- Necessary size bound whenever a proper decimal suffix is triangular. -/
def H1 : Prop :=
  ∀ n k : ℕ, 10 ^ k ≤ n → IsSquare (8 * n + 1) →
    IsSquare (8 * (n % 10 ^ k) + 1) →
    25 ^ k ≤ 4 * (8 * n + 1) * Nat.gcd (25 ^ k) (8 * (n % 10 ^ k) + 1)

/-- The remaining masks must pass the size test at every triangular suffix. -/
def H2 : Prop :=
  ∀ d m x : ℕ, 1 ≤ d → d ≤ 9 →
    (∀ a ∈ Nat.digits 10 m, a = 0 ∨ a = 1) →
    2191 < x → x % 4 = 1 → x % 5 ≠ 1 →
    (∀ k : ℕ, 10 ^ k ≤ d * m → IsSquare (8 * (d * m % 10 ^ k) + 1) →
      25 ^ k ≤ 4 * (8 * (d * m) + 1) * Nat.gcd (25 ^ k) (8 * (d * m % 10 ^ k) + 1)) →
    x ^ 2 ≠ 8 * (d * m) + 1

theorem main : H1 → H2 → OMA.R_oeis_a352148_R1_H1_R1.H1 := by
  rintro cut masks u unit large ⟨d, hd, digits⟩
  have hlt := OMA.R_oeis_a352148_R1_H1_R1.lt_ten_of_mask digits (by omega)
  obtain ⟨m, hm, mask⟩ := A352148.mask_of_allowed digits
  have hx : (4 * u + 1) ^ 2 = 8 * (d * m) + 1 := by rw [← hm]; ring
  have square : IsSquare (8 * (d * m) + 1) :=
    ⟨4 * u + 1, by rw [← hx, pow_two]⟩
  exact masks d m (4 * u + 1) (by omega) (by omega) mask (by omega)
    (by omega) (by omega) (fun k hk => cut (d * m) k hk square) hx

end OMA.R_oeis_a352148_R1_H1_R1_H1_R1
