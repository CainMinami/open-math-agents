-- corrects: oeis-a005867
import Mathlib

/-!
# A005867: generating functions of the rough numbers (Irwin's conjecture)

Source: https://oeis.org/A005867, comment of Benedict W. J. Irwin, Mar 18 2016:
"The g.f. for the prime(n+1)-rough numbers (A000027, A005408, A007310, ...) is
x*P(x)/(1-x-x^a(n)+x^(a(n)+1)), where P(x) is an order a(n) polynomial with symmetric
coefficients (i.e., c(0)=c(n), c(1)=c(n-1), ...)."

Correction. The previous edition included n = 0. There the rough numbers are all the
positive integers, a(0) = 1, and the numerator is the constant 1, which is not a symmetric
polynomial of order 1. That listed boundary case is false, and it alone refuted the
previous edition. This edition states the conjecture for every n >= 1, that is from the
odd numbers (A005408) on. Nothing else is changed.

Here a(n) is the product of p - 1 over the first n primes, and the prime(n+1)-rough numbers
are the positive integers coprime to the product of the first n primes, in increasing order.
Their g.f. starts with x; that factor is cancelled on both sides, so the k-th coefficient
below is the rough number with zero-based index k. The denominator is
1 - x - x^a + x^(a+1), and the identity is stated after multiplying by it. "Order a(n)"
is read as degree exactly a(n), and the symmetry is c(i) = c(a(n) - i) for 0 <= i <= a(n).
-/

namespace OMA.S_oeis_a005867_c2

/-- The product of the first n primes. -/
noncomputable def primePrefix (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A005867(n), the product of p - 1 over the first n primes. -/
noncomputable def period (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, (Nat.nth Nat.Prime i - 1)

/-- The g.f. of the prime(n+1)-rough numbers, divided by X. -/
noncomputable def roughSeries (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => (Nat.nth (fun m => 0 < m ∧ m.Coprime (primePrefix n)) k : ℤ)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ P : Polynomial ℤ,
      P.natDegree = period n ∧
      (∀ i ≤ period n, P.coeff i = P.coeff (period n - i)) ∧
      (1 - PowerSeries.X - PowerSeries.X ^ period n + PowerSeries.X ^ (period n + 1)) *
        roughSeries n = (P : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a005867_c2
