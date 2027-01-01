import OMAReductions.R_oeis_a400802_R1_H2_R1_H2_R1
/-!
Count the eligible exponents before choosing orbit representatives.
For n at least three all doubling orbits of eligible exponents have
size n. Indeed a short period i would confine the image of the
difference map to the roots of X^(2^i)-X. Its fibers have size at most
two. Applying this observation also to the complementary period rules
out every proper period.
-/

namespace OMA.R_oeis_a400802_R1_H2_R1_H2_R1_H1_R1
open OMA.S_oeis_a400802

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → a n * n =
    Set.ncard {d : ℕ | 1 ≤ d ∧ d ≤ 2^n-2 ∧ IsAPN n d}

def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n ≤ 311 → Odd n → ¬ 5 ∣ n →
    Set.ncard {d : ℕ | 1 ≤ d ∧ d ≤ 2^n-2 ∧ IsAPN n d} =
    (2 * Nat.totient n + 3) * n

theorem main : H1 → H2 → OMA.R_oeis_a400802_R1_H2_R1_H2_R1.H1 := by
  intro count total n lo hi odd five
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n)
    ((count n (by omega)).trans (total n lo hi odd five))

end OMA.R_oeis_a400802_R1_H2_R1_H2_R1_H1_R1

