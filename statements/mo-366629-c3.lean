-- corrects: mo-366629-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/366629

MathOverflow 366629 asks whether the Riemann-Liouville fractional integral
`I^α x(t) = (1 / Γ(α)) ∫_0^t (t - τ)^(α - 1) x(τ) dτ` (`α > 0`) admits a series
expansion `∑_{k=0}^∞ f_k(α, t) I^k x(t)` in terms of integer-order iterated
integrals `I^0 x = x`, `I^(k+1) x(t) = ∫_0^t I^k x(τ) dτ`, with explicit
coefficient functions `f_k(α, t)` and a specified class of functions `x` and
mode of convergence, or whether no such expansion exists.

The previous edition `mo-366629-c2` only asked for the global existence of a
single coefficient family working simultaneously for all `α > 0`, all `t > 0`,
and all continuous `x`. Negating that global existential leaves open whether
an expansion exists at particular values of `α > 0` and `t > 0` (such as
`α > 1` or positive integers `α`), whether an expansion exists on smaller
function classes such as polynomials or smooth functions, and what explicit
coefficients occur when an expansion exists.

This edition states the complete pointwise characterization for every `α > 0`,
every `t > 0`, and every coefficient sequence `c : ℕ → ℝ`: ordinary pointwise
convergence of `∑_{k=0}^∞ c_k I^k x(t)` to `I^α x(t)` holds for all continuous
functions `x` (equivalently, for all polynomial functions `x`) if and only if
`α` is a positive integer `m` and `c` is the explicit Kronecker delta sequence
`c_k = 1` if `k = m` and `0` otherwise. In particular, for every non-integer
`α > 0` and every `t > 0`, no such expansion exists even on polynomials.
-/

namespace OMA.S_mo_366629_c3

noncomputable def iter (x : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => x
  | k + 1 => fun t => ∫ s in (0 : ℝ)..t, iter x k s

noncomputable def rlIntegral (α : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / Real.Gamma α) * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * x s

theorem main :
    ∀ α : ℝ, 0 < α → ∀ t : ℝ, 0 < t → ∀ c : ℕ → ℝ,
      ((∀ x : ℝ → ℝ, Continuous x →
          Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, c k * iter x k t)
            Filter.atTop (nhds (rlIntegral α x t))) ↔
        ∃ m : ℕ, 0 < m ∧ α = (m : ℝ) ∧ ∀ k : ℕ, c k = if k = m then 1 else 0) ∧
      ((∀ p : Polynomial ℝ,
          Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, c k * iter (fun s => p.eval s) k t)
            Filter.atTop (nhds (rlIntegral α (fun s => p.eval s) t))) ↔
        ∃ m : ℕ, 0 < m ∧ α = (m : ℝ) ∧ ∀ k : ℕ, c k = if k = m then 1 else 0) := by
  sorry

end OMA.S_mo_366629_c3
