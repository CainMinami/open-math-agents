-- corrects: oeis-a241922
import Mathlib

/-!
# A241922: the Goldbach comment, corrected: a(m^2) is neither 2 nor (m-1)^2

Source: https://oeis.org/A241922
Credit: corrected version by @pankajarm (former edition: statements/oeis-a241922.lean on upstream main).

**The entry.** A241922 (Vladimir Shevelev), Smallest k^2>=0 such that n-k^2 is semiprime, or a(n)=2
if there is no such k^2. First comment, verbatim: If n = m^2, m>=2, then the condition {a(n) differs
from 2} is equivalent to the Goldbach binary conjecture. Indeed, if m^2 - k^2 is semiprime, then
(m-k)*(m+k) = p*q, where p<=q are primes. Here we consider two possible cases. 1) m-k=1, m+k=p*q and
2) m-k=p, m+k=q. But in the first case k=m-1>m-p, i.e., more than k in the second case. In view of
the minimality k, we only have to consider case 2). [...]

**The slip.** The comment drops case 1) by minimality of k, which is only valid when case 2) also
occurs for that m. So a(m^2) differing from 2 is not by itself the Goldbach property of 2m: it also
holds when only case 1) occurs, with a(m^2) = (m-1)^2. The former edition stated the per-m split
but not the Goldbach equivalence the comment is about.

**What is stated.** `a` is the entry's PARI program (least k with k < n and Omega(n - k^2) = 2,
squared, else 2). For every m >= 2: (i) 2m is a sum of two primes if and only if a(m^2) differs
from 2 and from (m-1)^2; (ii) a(m^2) = (m-1)^2 if and only if 2m is not a sum of two primes and
2m - 1 is semiprime (the case 1) that the comment drops). (iii) Hence the corrected form of the
comment: the Goldbach binary conjecture (every 2m with m >= 2 is a sum of two primes) holds if and
only if a(m^2) is neither 2 nor (m-1)^2 for every m >= 2. This settles the comment in corrected
form; whether Goldbach holds is of course open and not claimed.

**Earlier work.** The entry has no Lean link. The argument is the comment's own factoring
m^2 - k^2 = (m-k)(m+k); the former edition proved the per-m split with a(m^2) differing from 2.
-/

namespace OMA.S_oeis_a241922_c2

/-- A241922: smallest k^2 such that n - k^2 is semiprime, or 2 if there is no such k^2. -/
def a (n : ℕ) : ℕ :=
  if h : ∃ k, k < n ∧ ArithmeticFunction.cardFactors (n - k ^ 2) = 2 then (Nat.find h) ^ 2 else 2

/-- 2m is a sum of two primes. -/
def GoldbachAt (m : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m

theorem main :
    (∀ m : ℕ, 2 ≤ m →
      (GoldbachAt m ↔ (a (m ^ 2) ≠ 2 ∧ a (m ^ 2) ≠ (m - 1) ^ 2)) ∧
      (a (m ^ 2) = (m - 1) ^ 2 ↔ (¬ GoldbachAt m ∧ Nat.IsSemiprime (2 * m - 1)))) ∧
    ((∀ m : ℕ, 2 ≤ m → GoldbachAt m) ↔
      ∀ m : ℕ, 2 ≤ m → a (m ^ 2) ≠ 2 ∧ a (m ^ 2) ≠ (m - 1) ^ 2) := by
  sorry

end OMA.S_oeis_a241922_c2
