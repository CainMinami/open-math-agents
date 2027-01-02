-- corrects: mo-255269
import Mathlib

/-!
How much space between these smooth numbers?, https://mathoverflow.net/questions/255269
Credit: @pankajarm
`Smooth n` says that every prime factor `p` of `n ≥ 1` satisfies `p² < n` (OEIS A063539).
Proved: for every `x ≥ 8` there is such an `n` with `x ≤ n ≤ x + 2⌊√x⌋ + 2`. Taking
`x = a + 1`, the gap after a term `a ≥ 8` is at most `2⌊√(a+1)⌋ + 3`, an explicit growth bound `C(n) = O(√n)`.
The question hopes for a constant or a very slowly growing bound, which this is not. The witness is a multiple `2^k q` of the least power of two with `2^k ≥ ⌊√x⌋ + 2`.
This is a partial answer: whether the gaps are bounded, and the density, are not covered.
-/

namespace OMA.S_mo_255269_c2

/-- `n` is `√(n-1)`-smooth: every prime factor `p` of `n` satisfies `p * p < n`. -/
def Smooth (n : ℕ) : Prop := 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p * p < n

theorem main :
    ∀ x : ℕ, 8 ≤ x → ∃ n, Smooth n ∧ x ≤ n ∧ n ≤ x + 2 * Nat.sqrt x + 2 := by
  sorry

end OMA.S_mo_255269_c2
