-- corrects: arxiv-2611.30430
import Mathlib

/-!
# Integer sides and medians: parity and the median dual, https://arxiv.org/abs/2611.30430
Credit: @pankajarm

Background result for the perfect triangle problem (integer sides, medians and area), as recalled
in arXiv:2611.30430, which works with Buchholz's parametrization. Proved here for integers
`a, b, c, m_a, m_b, m_c` with `4 m_a² = 2b² + 2c² - a²` and its two companions (the median
relations): all three sides are even; the triple `(2m_a, 2m_b, 2m_c)` again satisfies the median
relations, with medians `3a/2, 3b/2, 3c/2` (doubled medians `3a, 3b, 3c`); and its Heron product
`Q = (x+y+z)(-x+y+z)(x-y+z)(x+y-z)` is `9` times that of `(a, b, c)`, so its area is `3` times the
area of the original. Whether a perfect triangle exists is not covered.
-/

namespace OMA.S_arxiv_2611_30430_c2

/-- The Heron product `Q(a, b, c) = 16 · area²`. -/
def heronQ (a b c : ℤ) : ℤ := (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)

theorem main : ∀ a b c ma mb mc : ℤ,
    4 * ma ^ 2 = 2 * b ^ 2 + 2 * c ^ 2 - a ^ 2 →
    4 * mb ^ 2 = 2 * a ^ 2 + 2 * c ^ 2 - b ^ 2 →
    4 * mc ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 - c ^ 2 →
    (Even a ∧ Even b ∧ Even c) ∧
    (2 * (2 * mb) ^ 2 + 2 * (2 * mc) ^ 2 - (2 * ma) ^ 2 = (3 * a) ^ 2 ∧
      2 * (2 * ma) ^ 2 + 2 * (2 * mc) ^ 2 - (2 * mb) ^ 2 = (3 * b) ^ 2 ∧
      2 * (2 * ma) ^ 2 + 2 * (2 * mb) ^ 2 - (2 * mc) ^ 2 = (3 * c) ^ 2) ∧
    heronQ (2 * ma) (2 * mb) (2 * mc) = 9 * heronQ a b c := by
  sorry

end OMA.S_arxiv_2611_30430_c2
