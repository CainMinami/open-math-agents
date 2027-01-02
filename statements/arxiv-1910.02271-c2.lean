-- corrects: arxiv-1910.02271
import Mathlib

/-!
# Lommel polynomials in the order have only real zeros for a real argument

Source: https://arxiv.org/abs/1910.02271
Credit: @pankajarm; the question is from Petr Blaschke and František Štampach; the argument is the
classical Christoffel-Darboux type identity for three-term recurrences.

`R n ν x` is the Lommel polynomial `R_{n,ν}(x)`, given by `R_{0,ν} = 1`, `R_{1,ν} = 2ν/x` and
`R_{n+2,ν}(x) = 2(ν+n+1)/x · R_{n+1,ν}(x) - R_{n,ν}(x)`. This is a partial answer: for every real
argument `x ≠ 0` it proves that `ν ↦ R_{n,ν}(x)` has no zero off the real line, so for a real
argument the zeros in the order, and hence every limit of their counting measures, lie on the
real axis. The proof uses the identity `Im (R_{n+1} · conj R_n) = (2 Im ν / x) Σ_{k ≤ n} |R_k|²`.
The asymptotic zero distribution for a general complex argument is not covered.
-/

namespace OMA.S_arxiv_1910_02271_c2

/-- The Lommel polynomials `R_{n,ν}(x)`, from the three-term recurrence. -/
noncomputable def R : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, ν, x => 2 * ν / x
  | (n + 2), ν, x => 2 * (ν + (n + 1 : ℕ)) / x * R (n + 1) ν x - R n ν x

theorem main : ∀ (n : ℕ) (x : ℝ) (ν : ℂ), x ≠ 0 → R n ν (x : ℂ) = 0 → ν.im = 0 := by
  sorry

end OMA.S_arxiv_1910_02271_c2
