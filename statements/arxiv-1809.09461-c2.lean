-- corrects: arxiv-1809.09461
import Mathlib

/-!
# The real roots of the iterates of the PCF quadratic x ↦ x² - 2

Source: https://arxiv.org/abs/1809.09461 (Markov Processes and Some PCF Quadratic Polynomials)
Credit: @pankajarm, and the source author Vefa Goksel

The paper conjectures that for every post-critically finite quadratic f in ℤ[x] the Markov-process
group M_n(f) contains a copy of the Galois group of the n-th iterate f^n over ℚ(i); certain conjugates
of x² - 2 are the case its construction leaves out. This is a background result on that case only:
for f(x) = x² - 2 and every n, the real roots of f^n are exactly the numbers 2 cos((2k+1)π/2^(n+1)),
k an integer, because f^n(2 cos θ) = 2 cos(2^n θ) and no point with |x| > 2 reaches 0. Galois groups,
the groups M_n(f) and the conjecture itself are not covered.
-/

namespace OMA.S_arxiv_1809_09461_c2

/-- The post-critically finite quadratic x ↦ x² - 2, over the reals. -/
def f (x : ℝ) : ℝ := x ^ 2 - 2

theorem main :
    ∀ (n : ℕ) (x : ℝ), (f^[n]) x = 0 ↔
      ∃ k : ℤ, x = 2 * Real.cos ((2 * k + 1) * Real.pi / 2 ^ (n + 1)) := by
  sorry

end OMA.S_arxiv_1809_09461_c2
