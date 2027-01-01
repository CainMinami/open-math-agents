-- corrects: oeis-a181142
import Mathlib

/-!
# A181142: Mathar's recurrence for the permutation count (completing edition)

Source: https://oeis.org/A181142
Credit: @pankajarm

Entry name (Arin Chaudhuri): "Number of permutations of {1,2,...,2n}, say x(1),x(2), ... , x(2n),
such that x(i) + x(i+1) is not equal to 2n-1 for all i, 1<=i<=2n-1." Formula: a(n) =
Sum_{k=0}^{n-1} binomial(n-1,k) (-2)^k (2n-k)!. Conjecture (R. J. Mathar, Jan 27 2022): D-finite
with recurrence (-n+1)*a(n) + 2*(2*n-1)*(n^2-n-1)*a(n-1) + 4*n^2*(n-2)*a(n-2) = 0. The site text asks
for a proof for n >= 3, where a(n) is the number of these permutations.

Parent: `oeis-a181142` on main, statement by @ivillar, Lean proof by @yongukpark. It takes the
entry's formula as the definition of a(n) and does not define the permutations. This edition adds
the permutations of the entry's name.

This edition. A permutation x(1), ..., x(2n) of {1, ..., 2n} is written as its list
[x(1), ..., x(2n)] (one-line notation): `Perms n` is the set of lists that are rearrangements of
[1, 2, ..., 2n]. `A n` counts those lists in which no two adjacent entries add up to 2n - 1.
`main` states
1. the parent's theorem (the recurrence for the formula `a`, n >= 3), kept word for word;
2. `A n = a n` for every n >= 1 (the offset): the count of the entry's name equals the formula;
3. the recurrence for the count `A`, for every n >= 2. At n = 2 the term a(n-2) = A 0 has the
   coefficient 0, so the recurrence holds there for any value of A 0; with the offset 1, n >= 3 is
   the range where all its terms are entries of the sequence.

Scope: the whole site question for the count of the entry's name.

Earlier work: the parent (above); the formula is the entry's (Arin Chaudhuri); the recurrence is
Mathar's conjecture.
-/

namespace OMA.S_oeis_a181142_c2

/-- A181142 through the formula of the entry: a(n) = Sum_{k=0}^{n-1} binomial(n-1,k) (-2)^k (2n-k)!. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, ((n - 1).choose k : ℤ) * (-2) ^ k * ((2 * n - k).factorial : ℤ)

/-- The permutations x(1), ..., x(2n) of {1, ..., 2n}, as the lists [x(1), ..., x(2n)]. -/
def Perms (n : ℕ) : Finset (List ℕ) := (List.range' 1 (2 * n)).permutations.toFinset

/-- A181142 as named: the permutations of {1, ..., 2n} with x(i) + x(i+1) ≠ 2n - 1 for all
1 ≤ i ≤ 2n - 1, that is, no two adjacent entries add up to 2n - 1. -/
def A (n : ℕ) : ℕ :=
  ((Perms n).filter (fun x => x.IsChain (fun u v => u + v ≠ 2 * n - 1))).card

theorem main :
    (∀ n : ℕ, 3 ≤ n →
      (-(n : ℤ) + 1) * a n + 2 * (2 * (n : ℤ) - 1) * ((n : ℤ) ^ 2 - (n : ℤ) - 1) * a (n - 1) +
        4 * (n : ℤ) ^ 2 * ((n : ℤ) - 2) * a (n - 2) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → (A n : ℤ) = a n) ∧
    (∀ n : ℕ, 2 ≤ n →
      (-(n : ℤ) + 1) * (A n : ℤ) + 2 * (2 * (n : ℤ) - 1) * ((n : ℤ) ^ 2 - (n : ℤ) - 1) * (A (n - 1) : ℤ) +
        4 * (n : ℤ) ^ 2 * ((n : ℤ) - 2) * (A (n - 2) : ℤ) = 0) := by
  sorry

end OMA.S_oeis_a181142_c2
