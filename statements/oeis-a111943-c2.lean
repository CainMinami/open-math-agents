-- corrects: oeis-a111943
import Mathlib

/-!
# A111943 : Firoozbakht's conjecture bounds the Cramer-Shanks-Granville ratio (weaker constant)

Source: https://oeis.org/A111943
Credit: @pankajarm

## The entry
Name: 'Prime p with prime gap q - p of n-th record Cramer-Shanks-Granville ratio, where q is smallest prime larger than p and
C-S-G ratio is (q-p)/(log p)^2.'
Comment: 'Shanks conjectures that the ratio will never reach 1. Granville conjectures the opposite: that the ratio will
exceed or come arbitrarily close to 2/e^gamma = 1.1229....'
Comment, Alexei Kourbatov, Jan 28 2016: 'Firoozbakht's conjecture implies that the ratio is below 1-1/log(p) for all primes
p>=11; see Th.1 of arXiv:1506.03042.'

## What is stated
This is a PARTIAL result towards Kourbatov's comment, with a weaker constant and only for large p: if Firoozbakht's
conjecture is true, then there is a bound P such that the ratio (q-p)/(log p)^2 is less than 3/2 for every prime p ≥ P, where
q is the smallest prime larger than p. Firoozbakht's conjecture says that the k-th prime p_k satisfies
p_{k+1}^(1/(k+1)) < p_k^(1/k) for all k ≥ 1; it is open, and it appears here as an explicit hypothesis, as in the comment.
Not covered: the bound 1 - 1/log(p) of the comment and its range p ≥ 11; any bound without the hypothesis; the conjectures
of Shanks and of Granville, both open; and the record values listed in the entry.

## How it is settled
With k the number of primes up to p, the hypothesis gives log(q/p) < log(p)/k. Chebyshev's lower bound
k ≥ (p log 2 - log(p+1))/log p, which is in Mathlib, turns this into q - p < (1/log 2 + o(1)) (log p)^2, and 1/log 2 is less
than 3/2. Kourbatov reaches his constant by the same route with a much sharper lower bound for k.

## Earlier work
The parent statement is that the first entry of a copied table is 23. Review issue 116501 by ThomasRbr, confirmed by K0-3A,
jswiergo and vmancier. The result here is weaker than Kourbatov's published theorem, as the comment quotes it.
-/

namespace OMA.S_oeis_a111943_c2

/-- Firoozbakht's conjecture: the k-th root of the k-th prime is strictly decreasing. In Lean the primes are numbered from 0, so
the k-th prime is nth Prime (k - 1). -/
def Firoozbakht : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (Nat.nth Nat.Prime k : ℝ) ^ (1 / ((k : ℝ) + 1)) < (Nat.nth Nat.Prime (k - 1) : ℝ) ^ (1 / (k : ℝ))

/-- q is the smallest prime larger than p. -/
def IsNextPrime (p q : ℕ) : Prop := IsLeast {r : ℕ | r.Prime ∧ p < r} q

/-- The Cramer-Shanks-Granville ratio of the gap from p to q. -/
noncomputable def ratio (p q : ℕ) : ℝ := ((q : ℝ) - p) / Real.log p ^ 2

theorem main :
    Firoozbakht → ∃ P : ℕ, ∀ p q : ℕ, P ≤ p → p.Prime → IsNextPrime p q → ratio p q < 3 / 2 := by
  sorry

end OMA.S_oeis_a111943_c2
