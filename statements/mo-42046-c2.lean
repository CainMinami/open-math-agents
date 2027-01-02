-- corrects: mo-42046
import Mathlib

/-!
Efficiently getting bits of N!?, https://mathoverflow.net/questions/42046
Credit: @pankajarm
This is a partial answer: it settles the lowest digits of N! in every prime base p (the easy end, as
noted in Gene Kopp's answer). Writing s_p(N) for the sum of the base-p digits of N and
v = (N - s_p(N))/(p - 1) (Legendre's formula), the base-p digits of N! in positions i < v are all 0
and the digit in position v is nonzero. The digit in position i is N! / p^i % p. Middle digits and
the complexity question are not covered.
-/

namespace OMA.S_mo_42046_c2

theorem main : ∀ p n : ℕ, p.Prime →
    (∀ i < (n - (Nat.digits p n).sum) / (p - 1), n.factorial / p ^ i % p = 0) ∧
    n.factorial / p ^ ((n - (Nat.digits p n).sum) / (p - 1)) % p ≠ 0 := by sorry

end OMA.S_mo_42046_c2
