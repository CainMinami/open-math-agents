-- corrects: oeis-a195415
import Mathlib

/-!
# OEIS A195415, Peter Bala's conjecture for odd primes
https://oeis.org/A195415

The numerator is the n-th derivative at zero of ∑ k ≥ 1, tanh(k x)^k.
Indeed with t = tanh x, u = (1+t)/(1-t) = exp(2x), applying (t d/dt)^n
to ∑ k ≥ 1, t^k = (u-1)/2 weights each term by k^n, accounting for
the argument dilation. In u coordinates t d/dt = (u²-1)/2 d/du.
On u^j this gives j(u^(j+1)-u^(j-1))/2. Pairing its n-fold action
with the n-th derivative at zero of exp(2jx), namely 2^n j^n, cancels
all n factors of 2. The initial constant drops out for positive n.
Thus the difference recursion below computes twice the numerator.
-/

namespace OMA.S_oeis_a195415_c2

def step (f : ℤ → ℤ) (j : ℤ) : ℤ := j * (f (j+1) - f (j-1))

def IsTerm (n : ℕ) (a : ℤ) : Prop :=
  (step^[n] (fun j => j^n)) 1 = 2 * 4^(n-1) * a

theorem main : ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 1 ≤ n →
    ∃ a b : ℤ, IsTerm n a ∧ IsTerm (n + (p - 1)) b ∧
      a % (p : ℤ) = b % (p : ℤ) := by sorry

end OMA.S_oeis_a195415_c2
