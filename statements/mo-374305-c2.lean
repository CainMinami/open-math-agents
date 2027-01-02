-- corrects: mo-374305
import Mathlib

/-!
# Diagonal prime power and a factorial sieve
Source: Vincent Granville, MathOverflow 374305
https://mathoverflow.net/questions/374305

"Is my methodology sound?"  "Are there any better sequences?"

The post asks whether the booster and its probability interpretation are sound,
and whether there are better sequences. We test uniform use of the displayed
fixed-row formula, and compare actual prime counts at equal numbers of tests.

On the diagonal x = floor(sqrt k) both coordinates grow. The formula gives
at least two, so cannot approximate a probability along this diagonal. Yet the diagonal avoids every fixed prime divisor
eventually and passes the divergent reciprocal-log test. In fact the latter
test holds up to and including x = k!, the post's (k!)² + 1 example.

For the constructive answer use all reduced residues instead of just +1.
In the slice k! < m ≤ (k+1)! test m exactly when coprime to k!.
The finite filter checks all earlier factorials too, which divide k!.
The increasing sequence retains every prime. If the sieve makes t tests
through N, every candidate in the first t tests of the fixed row b! x + 1
(with x starting at 0 or 1) is at most b! * t + 1. Eventually the sieve finds more than any prescribed multiple
of the number of *all* primes through that bound. This includes ordinary
integer sampling (b = 1). Only primality tests are counted, not sieve cost.

This does not extrapolate a fixed-modulus asymptotic or assert any particular
prime frequency for (k!)² + 1.
-/

namespace OMA.S_mo_374305_c2

open Filter Finset

def row (k x : ℕ) : ℕ := k.factorial * x + 1

noncomputable def power (k x : ℕ) : ℝ :=
  (k.factorial : ℝ) / k.factorial.totient / Real.log x

def candidates (N : ℕ) : Finset ℕ :=
  (Icc 2 N).filter fun m => ∀ k ∈ range m, k.factorial < m → k.factorial.Coprime m

theorem main :
    (∀ k : ℕ, 4 ≤ k → 2 ≤ power k k.sqrt) ∧
    (∀ p : ℕ, p.Prime → ∀ k ≥ p, ¬ p ∣ row k k.sqrt) ∧
    (∀ x : ℕ → ℕ, (∀ k ≥ 4, 1 ≤ x k ∧ x k ≤ k.factorial) →
      ¬ Summable (fun k => 1 / Real.log (row k (x k) : ℝ))) ∧
    (∀ N, (candidates N).filter Nat.Prime = N.primesLE) ∧
    (∀ b A : ℕ, ∀ᶠ N in atTop,
      A * Nat.primeCounting (row b (candidates N).card) <
        ((candidates N).filter Nat.Prime).card) := by sorry

end OMA.S_mo_374305_c2
