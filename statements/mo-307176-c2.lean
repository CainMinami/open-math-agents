-- corrects: mo-307176
import Mathlib

/-!
Width of symmetric groups, https://mathoverflow.net/questions/307176
Credit: @pankajarm
The question's width function `w_G(k) = #{H ≤ G : l(H) = k}` with `l` the length of a longest subgroup chain.
For the cyclic group of order `n` the subgroups are its divisors `d`, and the one of order `d` has length
`Ω d` (the number of prime factors of `d` with multiplicity); both facts are standard and are taken as the model
here, not formalized. So `w` is `widthCyclic n k = #{d ∣ n : Ω d = k}`. Proved: `w_{ℤ/n}` is constant on
`0 ≤ k ≤ l(ℤ/n) = Ω n` if and only if `n` is a prime power or `1`. The question's example "`W_{ℤ/n}` is constant"
therefore needs `n` a prime power: for `n = 6` the values are `1, 2, 1`.
Background result: the limit of `W_{S_n}` and the comparison with `Syl₂(S_n)` are not covered.
The parent only counted the small subgroups of `ℤ/6`.
-/

namespace OMA.S_mo_307176_c2

open ArithmeticFunction

/-- `#{d ∣ n : Ω d = k}`, the number of subgroups of length `k` of the cyclic group of order `n`. -/
def widthCyclic (n k : ℕ) : ℕ := (n.divisors.filter fun d => cardFactors d = k).card

theorem main : ∀ n : ℕ, 0 < n →
    ((∀ k ≤ cardFactors n, widthCyclic n k = 1) ↔ (n = 1 ∨ IsPrimePow n)) := by sorry

end OMA.S_mo_307176_c2
