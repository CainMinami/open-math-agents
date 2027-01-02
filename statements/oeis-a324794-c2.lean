-- corrects: oeis-a324794
import Mathlib

/-!
# OEIS A324794: the least shift from which the partition Jensen polynomials are hyperbolic

Source: https://oeis.org/A324794, name: "Conjectured value of N(2^n), defined by property that the
Jensen polynomial J^{2^n,m}_p(X) is hyperbolic for m >= N(2^n)." Data, for n = 0, ..., 5: 1, 25,
206, 1269, 6917, 35627. The entry takes the values from Table 1 (Section 1) of
arXiv:1902.07321.

**What was wrong.** The sequence was defined as the list of its six terms, and the theorem said that
it is equal to that list, so it was true by `rfl`. Neither the partition function nor the Jensen
polynomials appeared.

**What changed.** The Jensen polynomials of the partition function are defined, and the theorem says
that the six listed numbers are the true values of N(2^n).

Notes.
* J^{d,m}_p(X) is the sum over j = 0, ..., d of binomial(d, j) p(m + j) X^j, where p(k) is the
  number of the partitions of k. It is hyperbolic if all its complex roots are real.
* N(d) is the least N such that J^{d,m}_p is hyperbolic for every m ≥ N, as in the source and in
  arXiv:1904.12727, which proves that N(d) exists for every d, with the bound N(d) ≤ (3d)^{24d}
  (50d)^{3d^2}.
* The values for n = 0, 1, 2 (d = 1, 2, 4) are proved: N(2) = 25 is the log-concavity of p from 25
  on, and N(4) = 206 is in arXiv:1904.12727. The open part is d = 8, 16, 32.
* N(1) = 1 is the value of the source for shifts m ≥ 1. The polynomial of degree 1 with m = 0 is 1 +
  X, which is also hyperbolic, so the shifts are taken from 1 on, as in the source (Table 1 is for
  positive integers).
* Numerical check with exact Sturm sequences: for d = 8, 16, 32 the polynomial of shift N(d) − 1 is
  not hyperbolic, and those of shifts N(d) to N(d) + 1499, N(d) + 299 and N(d) + 39 are. The paper
  reports a check up to m = 50000.
-/

namespace OMA.S_oeis_a324794_c2

open Polynomial

/-- The partition function: the number of the partitions of k. -/
noncomputable def p (k : ℕ) : ℕ := Fintype.card (Nat.Partition k)

/-- The Jensen polynomial of degree d and shift m of the partition function. -/
noncomputable def jensen (d m : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (d + 1), C ((d.choose j * p (m + j) : ℕ) : ℂ) * X ^ j

/-- All the complex roots of P are real. -/
def IsHyperbolic (P : ℂ[X]) : Prop := ∀ z : ℂ, P.eval z = 0 → z.im = 0

/-- The listed values of N(2^n), for n = 0, ..., 5. -/
def listed : Fin 6 → ℕ := ![1, 25, 206, 1269, 6917, 35627]

/-- **Conjectured values of N(2^n).** For n = 0, ..., 5, the listed number is the least positive N
such that the Jensen polynomial of degree 2^n and shift m is hyperbolic for every m ≥ N. -/
theorem main : ∀ n : Fin 6,
    IsLeast {N : ℕ | 1 ≤ N ∧ ∀ m, N ≤ m → IsHyperbolic (jensen (2 ^ (n : ℕ)) m)} (listed n) := by
  sorry

end OMA.S_oeis_a324794_c2
