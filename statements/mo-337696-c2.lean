-- corrects: mo-337696
import Mathlib

/-!
# A variant of the Agoh–Giuga criterion: an equivalent form of (C) (corrected edition)

Source: https://mathoverflow.net/questions/337696

For an integer n > 1 the post considers the condition
  (C)   ∑_{k=1}^{n-1} k^(σ(n) - 2) ≡ -1 (mod n),
where σ(n) is the sum of the divisors of n. Every prime satisfies (C) by Fermat's little theorem. The post asks
A) whether (C) forces n to be prime, and B) "if this is hard to settle, find an equivalent reformulation of (C) that
might help". The site's problem text accepts, for B, "a proved equivalent form of (C)".

What was wrong with the former edition: it only checked 2 ≤ n ≤ 500 by computation, less than the post's own search
(site review).

What changed in this edition: `main` answers B. For every n > 1, (C) holds if and only if n is squarefree and every
prime p dividing n satisfies both
  p - 1 ∣ σ(n) - 2   and   p ∣ n/p - 1.
The second condition, for all p ∣ n with n squarefree and composite, is the definition of a Giuga number. So question A
becomes: is there a Giuga number n with p - 1 ∣ σ(n) - 2 for every prime p ∣ n? (The Giuga numbers 30, 858, 1722 and
66198 all fail the first condition, at p = 5, 11, 7 and 11 respectively.)

Conventions: σ is Mathlib's `ArithmeticFunction.sigma 1`. Since σ(n) ≥ n + 1 ≥ 3, the exponent σ(n) - 2 is at least 1,
and n/p - 1 is computed in ℕ with n/p ≥ 1.
-/

namespace OMA.S_mo_337696_c2

/-- Condition (C) of the post. -/
def CondC (n : ℕ) : Prop :=
  (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ (ArithmeticFunction.sigma 1 n - 2)) ≡ -1 [ZMOD n]

theorem main : ∀ n : ℕ, 1 < n →
    (CondC n ↔ Squarefree n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → (p - 1 ∣ ArithmeticFunction.sigma 1 n - 2 ∧ p ∣ n / p - 1)) := by
  sorry

end OMA.S_mo_337696_c2
