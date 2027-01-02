-- corrects: oeis-a335139
import Mathlib

/-!
Primes nearest to half a prime, https://oeis.org/A335139

Question: "a(n) = (prime(n + 1) +- k) / 2 where k is the smallest possible odd number such that a(n) is prime and
a(n + 1) >= a(n)." With the signed k's 1, 1, -1, -1, 1, -3, 3, -1, ... the entry says: "I conjecture that the partial
sums of the k's sequence change sign infinitely often and that their absolute value is less than the square root
of n."

Partial answer, with a counterexample to the bound read for all n. `main` proves, for the partial sums S(n):
1. with the rule of the entry's PARI program (take the prime nearest to prime(n+1)/2, the larger one in a tie) the
   condition a(n+1) >= a(n) holds automatically;
2. S(389) = -167, so |S(389)| > 8 sqrt(389): the bound fails not only at the first terms (S(1) = 1, S(2) = 2) but by
   a factor above 8;
3. if the bound did hold for all n from some N on, then for every n > N there would be a prime r with
   |2r - prime(n+1)| < 2 sqrt(n), that is, a prime within sqrt(n) of prime(n+1)/2.
Open: whether the bound can hold for all large n (numerically it fails for most n up to 10^6, which is not proved
here), and whether the partial sums change sign infinitely often.
The parent asserted the bound for every n > 0, which already fails at n = 1.
We did not check whether these facts are in the literature.
Credit: @pankajarm
-/

namespace OMA.S_oeis_a335139_c2

/-- `q n` is prime(n+1) in the indexing of the entry: q 1 = 3, q 2 = 5, ... -/
noncomputable def q (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- The least odd `j` such that `(q n + j)/2` or `(q n - j)/2` is prime. -/
noncomputable def absK (n : ℕ) : ℕ :=
  sInf {j | Odd j ∧ (((q n + j) / 2).Prime ∨ ((q n - j) / 2).Prime)}

open Classical in
/-- The signed offset; the plus sign is preferred, as in the entry's program. -/
noncomputable def k (n : ℕ) : ℤ :=
  if ((q n + absK n) / 2).Prime then (absK n : ℤ) else -(absK n : ℤ)

/-- A335139(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℤ := (q n + k n) / 2

/-- Partial sums of the signed offsets. -/
noncomputable def S (n : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 n, k i

theorem main :
    (∀ n, 1 ≤ n → (∃ r : ℕ, r.Prime ∧ a n = r) ∧ 2 * a n = q n + k n ∧ a n ≤ a (n + 1)) ∧
    (S 389 = -167 ∧ 8 * Real.sqrt 389 < |(S 389 : ℝ)|) ∧
    (∀ N, (∀ n ≥ N, |(S n : ℝ)| < Real.sqrt n) →
      ∀ n > N, ∃ r : ℕ, r.Prime ∧ |2 * (r : ℝ) - q n| < 2 * Real.sqrt n) := by sorry

end OMA.S_oeis_a335139_c2
