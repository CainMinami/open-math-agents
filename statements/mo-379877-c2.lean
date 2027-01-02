-- corrects: mo-379877
import Mathlib

/-!
# The algebraic structure of the root set with prime coefficients

Source: https://mathoverflow.net/questions/379877 (asked by Milin)

The question: the set
`𝒫 = { x ∈ ℂ : ∑_{i=1}^n a_i x^i = 0, a_i ∈ ±ℙ ∪ {0}, n a positive integer }`
(ℙ the primes) is the analogue of the set of algebraic numbers with coefficients restricted to
`±` primes or zero; does `𝒫` have a good algebraic structure?

Credit: corrected statement: @TataSatyaPratheek. The question has no answer on MathOverflow.

What was corrected (review issue #382612, supplementing #381538): the previous edition
`mo-379877` only certified that every ratio `p / q` of two primes lies in `𝒫` and said nothing
about its structure. Here `𝒫` is defined (`InP`, with a nonzero polynomial: the zero polynomial
would put every number in `𝒫`), the previous `main` is kept as the first conjunct, and two
conjuncts state that `𝒫` is closed neither under multiplication nor under addition. `InP` allows
a constant term; this does not change the set (for `x ≠ 0` multiply by `X`; `0` is a root of
`2 X`). `allowed` is unchanged.
-/

namespace OMA.S_mo_379877_c2

def allowed (a : ℤ) : Prop := a = 0 ∨ ∃ p : ℕ, p.Prime ∧ (a = p ∨ a = -(p : ℤ))

/-- `z` lies in the set `𝒫` of the question: it is a root of a nonzero integer polynomial
whose coefficients are `0` or `±` a prime. -/
def InP (z : ℂ) : Prop :=
  ∃ f : Polynomial ℤ, f ≠ 0 ∧ (∀ i, allowed (f.coeff i)) ∧ Polynomial.aeval z f = 0

/-- Every ratio of two primes lies in `𝒫`, and `𝒫` is closed neither under products nor under
sums. -/
theorem main : (∀ p q : ℕ, p.Prime → q.Prime → ∃ a b : ℤ,
    allowed a ∧ allowed b ∧ b ≠ 0 ∧
    (a : ℂ) * ((p : ℂ) / q) + (b : ℂ) * ((p : ℂ) / q) ^ 2 = 0) ∧
    (∃ x y : ℂ, InP x ∧ InP y ∧ ¬ InP (x * y)) ∧
    (∃ x y : ℂ, InP x ∧ InP y ∧ ¬ InP (x + y)) := by sorry

end OMA.S_mo_379877_c2
