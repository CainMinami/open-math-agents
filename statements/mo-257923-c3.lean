-- corrects: mo-257923-c2
import Mathlib

/-!
The Dirichlet-series question at https://mathoverflow.net/questions/257923
asks for the series of the partial sums in terms of the input series.

In mo-257923-c2 the difference of successive coefficients characterizes the
partial sums. Here the output series itself is given by a formula using only
the input values on a real tail and the separately supplied constant term.
Starting with the input function, recover each coefficient as the limit
of the current remainder times the corresponding power. Subtract that
coefficient's Dirichlet term before taking the next limit.

The theorem also gives a common half-plane of absolute convergence and
the shift identity `g(s) - ∑_{n ≥ 1} b_n / (n+1)^s = a₀ + G(s)`.
-/

namespace OMA.S_mo_257923_c3

open Filter

noncomputable def partialCoeff (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a k

noncomputable def remainder (G : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => G
  | n + 1 => fun x =>
      remainder G n x -
        limUnder atTop (fun y : ℝ => ((n : ℂ) + 1) ^ (y : ℂ) * remainder G n y) /
          ((n : ℂ) + 1) ^ (x : ℂ)

noncomputable def recover (c : ℂ) (G : ℝ → ℂ) : ℕ → ℂ
  | 0 => c
  | n + 1 => limUnder atTop (fun x : ℝ => ((n : ℂ) + 1) ^ (x : ℂ) * remainder G n x)

theorem main : ∀ (a : ℕ → ℂ) (G : ℝ → ℂ),
    (G =ᶠ[atTop] fun x => LSeries a (x : ℂ)) →
    ∀ σ : ℝ, LSeriesSummable a (σ : ℂ) →
    ∀ s : ℂ, max σ 0 + 1 < s.re →
      LSeriesSummable (partialCoeff a) s ∧
      LSeries (partialCoeff a) s = LSeries (partialCoeff (recover (a 0) G)) s ∧
      (Summable fun n : ℕ => partialCoeff a (n + 1) / ((n : ℂ) + 2) ^ s) ∧
      LSeries (partialCoeff a) s -
        (∑' n : ℕ, partialCoeff a (n + 1) / ((n : ℂ) + 2) ^ s) =
        a 0 + LSeries a s := by sorry

end OMA.S_mo_257923_c3
