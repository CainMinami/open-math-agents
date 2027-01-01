-- corrects: mo-306782
import Mathlib

/-!
Compactness of operators of Markov processes, https://mathoverflow.net/questions/306782
Credit: @pankajarm
Background result: the spectral mechanism behind the `L²` fact quoted in the question. A semigroup that is diagonal
in an orthonormal basis, `p_t e_n = e^{-t λ_n} e_n` with `λ_n ≥ 0` (a symmetric Markov semigroup with discrete
spectrum, by the spectral theorem), has resolvent entries `1/(α + λ_n)`, and a diagonal operator is compact iff its
entries tend to `0` (that step and the spectral theorem are not formalized). `main` proves, for such `λ`: all
resolvent entry sequences tend to `0` iff `λ_n → ∞` iff all `e^{-t λ_n} → 0` iff some `e^{-t λ_n} → 0` (`t > 0`).
The `L¹` questions (both assertions) are not covered.
-/

namespace OMA.S_mo_306782_c2

open Filter Topology

theorem main : ∀ lam : ℕ → ℝ, (∀ n, 0 ≤ lam n) →
    ((∀ α : ℝ, 0 < α → Tendsto (fun n => (α + lam n)⁻¹) atTop (𝓝 0)) ↔ Tendsto lam atTop atTop) ∧
    ((∀ t : ℝ, 0 < t → Tendsto (fun n => Real.exp (-(t * lam n))) atTop (𝓝 0)) ↔
      Tendsto lam atTop atTop) ∧
    ((∃ t : ℝ, 0 < t ∧ Tendsto (fun n => Real.exp (-(t * lam n))) atTop (𝓝 0)) ↔
      Tendsto lam atTop atTop) := by
  sorry

end OMA.S_mo_306782_c2
