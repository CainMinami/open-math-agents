-- corrects: oeis-a386368
import Mathlib

/-!
# A386368: Mathar's order-3 recurrence, for n >= 4

Source: https://oeis.org/A386368

A386368 (offset 0): a(n) = Sum_{k=0..n-1} binomial(6*k,k) * binomial(6*n-6*k-2,n-k-1);
data 0, 1, 16, 246, 3736, 56421, 849432, 12763878, ...

Conjecture (R. J. Mathar, Jul 30 2025): a(n) is D-finite with a recurrence of order 3 whose
polynomial coefficients are printed in the entry; they are copied unchanged below.

Correction. The entry gives no range. The earlier edition `oeis-a386368` read the recurrence for
every n >= 3, where all of a(n-3), ..., a(n) are terms, and states that this reading is false: it
fails at n = 3, the only case that uses a(0) = 0. This edition states the recurrence for every
n >= 4, which is what the data support (checked numerically for 4 <= n < 70).

Formalization: the definition of `a` is that of the earlier edition (natural numbers; for k <= n-1
the subtractions are exact). The recurrence is stated over ℤ, and `n - 1`, `n - 2`, `n - 3` are exact
since n >= 4.
-/

namespace OMA.S_oeis_a386368_c2

/-- A386368: `a(n) = ∑_{k=0}^{n-1} C(6k,k) C(6n-6k-2, n-k-1)`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (6 * k).choose k * (6 * n - 6 * k - 2).choose (n - k - 1)

/-- Mathar's recurrence for A386368, for every n >= 4. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    48828125 * ( (n : ℤ) - 1) * (5 * (n : ℤ) - 4) * (5 * (n : ℤ) - 3) * (432862082629612805 * (n : ℤ) -
      769306661967834399) * (5 * (n : ℤ) - 2) * (5 * (n : ℤ) - 1) * (a n : ℤ) + 1125000 *
      (-405245406115816219575000 * (n : ℤ) ^ 6 + 2613180799468910510392500 * (n : ℤ) ^ 5 -
      7667164406968651479521250 * (n : ℤ) ^ 4 + 13834502135358262506660375 * (n : ℤ) ^ 3 -
      16251583347734702117341345 * (n : ℤ) ^ 2 + 11251247074043948959380314 * (n : ℤ) -
      3395699069351241765495720) * (a (n - 1) : ℤ) + 33592320 * (142281690918326440537500 * (n : ℤ)
      ^ 6 - 1266424338521609272012500 * (n : ℤ) ^ 5 + 5236041263583271687953750 * (n : ℤ) ^ 4 -
      12786608152035075786775875 * (n : ℤ) ^ 3 + 18838556229131595646260055 * (n : ℤ) ^ 2 -
      15323925851720394901667853 * (n : ℤ) + 5240681406952416812161236) * (a (n - 2) : ℤ) -
      53444359913472 * (6 * (n : ℤ) - 17) * (395547729523405 * (n : ℤ) - 538181211711288) * (6 * (n
      : ℤ) - 13) * (3 * (n : ℤ) - 7) * (2 * (n : ℤ) - 5) * (3 * (n : ℤ) - 8) * (a (n - 3) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a386368_c2
