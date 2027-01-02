-- corrects: mo-326022
import Mathlib

/-!
# Explicit inverse character for the binomial coproduct in the Gaussian sector

Source: https://mathoverflow.net/questions/326022
(Algebraic normalisation of regularity structures: can there be an explicit expression of g?,
referring to Bruned, Hairer, and Zambotti, arXiv:1610.08468).
Credit: @Kay0k1, @yhay81

Correction over `mo-326022`: the parent statement only checked a hardcoded four-variable
linear system through degree 4. This corrected edition states the general all-degree
theorem in the single-symbol polynomial Gaussian sector for every `n : ℕ`.

For a centered Gaussian of variance `C : ℝ`, the moments `gaussMoment C n` satisfy
`m 0 = 1`, `m 1 = 0`, and `m (n + 2) = (n + 1) * C * m n`. Under the binomial convolution
`binomConv f h n = ∑ k ≤ n, (n.choose k) * f k * h (n - k)`, `main` states that for every
`C : ℝ`:
1. there is a unique sequence `g : ℕ → ℝ` with `g 0 = 1` and
   `binomConv g (gaussMoment C) n = 0` for all `n ≥ 1`;
2. this unique inverse character is given explicitly by `g n = gaussMoment (-C) n`;
3. the resulting Wick-renormalized polynomials
   `wickPoly (gaussMoment (-C)) n x = ∑ k ≤ n, (n.choose k) * gaussMoment (-C) k * x ^ (n - k)`
   satisfy the probabilist Hermite three-term recurrence for all `n : ℕ` and `x : ℝ`.

Not covered: the general decorated-tree Hopf algebra and twisted antipode recursion of
Bruned-Hairer-Zambotti beyond the single-symbol polynomial Gaussian sector.
-/

namespace OMA.S_mo_326022_c2

/-- Moments of a centered Gaussian random variable with variance `C`. -/
def gaussMoment (C : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1 : ℕ) : ℝ) * C * gaussMoment C n

/-- Binomial convolution of two sequences `f, h : ℕ → ℝ`. -/
def binomConv (f h : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * f k * h (n - k)

/-- Wick-renormalized polynomial associated with a character sequence `g : ℕ → ℝ`. -/
def wickPoly (g : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * g k * x ^ (n - k)

theorem main :
    ∀ C : ℝ,
      (∃! g : ℕ → ℝ, g 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → binomConv g (gaussMoment C) n = 0) ∧
      (gaussMoment (-C) 0 = 1 ∧
        ∀ n : ℕ, 1 ≤ n → binomConv (gaussMoment (-C)) (gaussMoment C) n = 0) ∧
      (∀ (n : ℕ) (x : ℝ),
        wickPoly (gaussMoment (-C)) (n + 2) x =
          x * wickPoly (gaussMoment (-C)) (n + 1) x -
            ((n + 1 : ℕ) : ℝ) * C * wickPoly (gaussMoment (-C)) n x) := by
  sorry

end OMA.S_mo_326022_c2
