-- corrects: oeis-a229244
import Mathlib

/-!
# A229244: Mathar's recurrence for the permutation count (completing edition)

Source: https://oeis.org/A229244
Credit: @pankajarm

Entry name: "Number of n-permutations such that at least one cycle has size ceiling(n/2)."
Conjecture (R. J. Mathar, May 23 2014):
(n+1)*a(n) + (-3*n+1)*a(n-1) - (n-2)*(n^2-2*n-1)*a(n-2) + (n-2)*(n-3)^2*a(n-3) = 0.
The site text asks for this recurrence for the number of permutations of {1, ..., n} having at
least one cycle of length exactly ceiling(n/2), for all n in its range of validity.

Parent: `oeis-a229244` on main (statement credited to @ivillar; its proof on main follows
#132263). It takes the entry's closed forms as the definition of a(n) and proves the recurrence
for them; the count of permutations, the clause of the entry's name, is not in the parent.

This edition. `A n` is the count itself: the permutations of `Fin n` whose cycle lengths (the
parts of `Equiv.Perm.partition`, which lists the lengths of all cycles, fixed points included as
cycles of length 1) contain `(n + 1) / 2`, that is ceiling(n/2). `main` states
1. the parent's theorem (Mathar's recurrence for the closed forms `a`, kept word for word),
2. `A n = a n` for every n (both are 0 at n = 0),
3. Mathar's recurrence for the count `A`, for every n ≥ 4,
4. the recurrence fails at n = 3 (there the coefficient of a(0) is 0 and the left side is 2), so
   its range of validity is exactly n ≥ 4.

Scope: the whole site question (the recurrence for the count, with its exact range).

Earlier work: the parent statement and its proof (above). The closed forms are in the entry. The
count of permutations with no cycle of length m is classical (n! times the partial sum of
(-1)^k/(m^k k!) over k ≤ n/m); our own edition oeis-a029577-c2 (the case m = 10) has the Lean
argument that is generalized here to every m ≥ 2.
-/

namespace OMA.S_oeis_a229244_c2

open Finset

/-- A229244 through the closed forms of the entry (the parent's definition, word for word). -/
def a (n : ℕ) : ℚ :=
  if n % 2 = 1 then (Nat.choose n (n / 2 + 1) : ℚ) * ((n / 2).factorial : ℚ) ^ 2
  else (Nat.choose n (n / 2) : ℚ) * ((n / 2 - 1).factorial : ℚ) *
      (((n / 2).factorial : ℚ) - ((n / 2 - 1).factorial : ℚ)) +
    (n.factorial : ℚ) / (2 * ((n / 2 : ℕ) : ℚ) ^ 2)

/-- A229244 as named in the entry: the number of permutations of an `n`-set having at least one
cycle of length `ceiling(n/2) = (n + 1) / 2` (fixed points count as cycles of length 1). -/
def A (n : ℕ) : ℕ :=
  #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ => (n + 1) / 2 ∈ σ.partition.parts)

/-- The parent's theorem, the count equals the closed forms, Mathar's recurrence for the count
for n ≥ 4, and its failure at n = 3. -/
theorem main :
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) + 1) * a n + (-3 * (n : ℚ) + 1) * a (n - 1) -
        ((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 2 * (n : ℚ) - 1) * a (n - 2) +
        ((n : ℚ) - 2) * ((n : ℚ) - 3) ^ 2 * a (n - 3) = 0) ∧
    (∀ n : ℕ, (A n : ℚ) = a n) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) + 1) * A n + (-3 * (n : ℚ) + 1) * A (n - 1) -
        ((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 2 * (n : ℚ) - 1) * A (n - 2) +
        ((n : ℚ) - 2) * ((n : ℚ) - 3) ^ 2 * A (n - 3) = 0) ∧
    ((3 + 1 : ℚ) * A 3 + (-3 * 3 + 1) * A 2 - (3 - 2) * (3 ^ 2 - 2 * 3 - 1) * A 1 +
        (3 - 2) * (3 - 3) ^ 2 * A 0 ≠ 0) := by
  sorry

end OMA.S_oeis_a229244_c2
