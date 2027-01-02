-- corrects: mo-474327
import Mathlib

/-!
Formula for π involving exponents of Mersenne primes, https://mathoverflow.net/questions/474327
Credit: @pankajarm
Partial answer: the claimed formula is neither proved nor refuted here. `partialProduct N` is the asker's prefactor
`S₀S₂/(M₃M₅)` times his product over the exponents `p ≤ N` of Mersenne primes. Proved: each factor with `p` odd is `p/4`
divided by the integer nearest to `p/4` (after Fred Hucht's comment); no partial product equals `π`; if only finitely many
Mersenne primes exist, the partial products converge to a rational number; so the formula, read as convergence to `π`,
implies that there are infinitely many Mersenne primes (Peter Taylor's comment), which is an open problem.
-/

namespace OMA.S_mo_474327_c2
open Filter Topology

/-- The exponents of Mersenne primes. -/
def exponents : Set ℕ := {p | p.Prime ∧ (mersenne p).Prime}

/-- The factor of the prime `p` in the formula; the prime `2` is in neither product. -/
noncomputable def factor (p : ℕ) : ℝ :=
  if p % 4 = 1 then (p : ℝ) / (p - 1) else if p % 4 = 3 then (p : ℝ) / (p + 1) else 1

open Classical in
/-- The right-hand side of the formula with both products cut at `p ≤ N`. -/
noncomputable def partialProduct (N : ℕ) : ℝ :=
  ((LucasLehmer.s 0 : ℝ) * LucasLehmer.s 2) / (mersenne 3 * mersenne 5) *
    ∏ p ∈ (Finset.range (N + 1)).filter (· ∈ exponents), factor p

theorem main :
    (∀ p : ℕ, 3 ≤ p → Odd p → factor p = (p / 4 : ℝ) / round (p / 4 : ℝ)) ∧
    (∀ N, partialProduct N ≠ Real.pi) ∧
    (exponents.Finite → ∃ q : ℚ, Tendsto partialProduct atTop (𝓝 (q : ℝ))) ∧
    (Tendsto partialProduct atTop (𝓝 Real.pi) → exponents.Infinite) := by sorry

end OMA.S_mo_474327_c2
