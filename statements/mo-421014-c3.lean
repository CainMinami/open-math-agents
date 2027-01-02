-- corrects: mo-421014-c2
import Mathlib

/-!
# Divisor sum functions at zero: modularity, convolutions, and Lambert-series asymptotics

Source: https://mathoverflow.net/questions/421014

MathOverflow 421014 asks why, in work on convolution sums of divisor functions (going back to
Ramanujan's 1916 paper 'On Certain Arithmetical Functions'), authors define
`σ_k(0) := ζ(-k) / 2`, and which property or identity singles out this value.

The previous edition `mo-421014-c2` established the Eisenstein-series Fourier expansion yielding
constant term `ζ(-k) / 2` for odd `k ≥ 1`, but did not state the modularity or quasimodularity
uniqueness of the constant term, did not formalize the convolution-sum product rule or Ramanujan
convolution identities, and did not address `k = 0` or positive even `k`.

This edition reuses the odd-index Eisenstein Fourier expansion from `mo-421014-c2` and gives a
complete characterization of `σ_k(0) = ζ(-k) / 2` across all `k : ℕ`:
1. For all odd `k ≥ 1`, `c = ζ(-k) / 2` yields `(ζ(-k) / 2) * E_{k+1}` (or `(ζ(-1) / 2) * E₂`
   for `k = 1`), and is the unique constant making the generating `q`-series weight-`(k+1)` modular
   for `SL(2, ℤ)` (for odd `k ≥ 3`) or weight-`2` quasimodular under `S : z ↦ -1/z` (for `k = 1`).
2. For all `a, b : ℕ`, the product of two extended divisor-sum `q`-series is the `q`-series of
   their full convolution sum including index `0`. For odd `a, b ≥ 3`, this convolution generating
   function is weight-`(a+b+2)` modular for `SL(2, ℤ)` if and only if both constant terms equal
   `ζ(-a) / 2` and `ζ(-b) / 2`. Moreover, the pure convolution identities
   `∑_{m=0}^n σ₃(m) σ₃(n - m) = λ σ₇(n)` and `∑_{m=0}^n σ₃(m) σ₅(n - m) = λ σ₉(n)` hold for all
   `n : ℕ` if and only if each `σ_k(0) = ζ(-k) / 2` (with `λ = 1/120` and `λ = 11/5040`).
3. For every `k : ℕ` (including `k = 0`, positive even `k`, and odd `k ≥ 1`), `c = ζ(-k) / 2` is
   the unique constant cancelling the `O(1)` term in the `t → 0⁺` asymptotic expansion of the
   Lambert series `c + ∑_{n ≥ 1} σ_k(n) e^{-nt}` (giving `-1/4` at `k = 0` and `0` at positive
   even `k`).
-/

namespace OMA.S_mo_421014_c3

open Complex UpperHalfPlane EisensteinSeries ModularForm Filter Topology
open scoped Real ArithmeticFunction.sigma MatrixGroups ModularForm

/-- The divisor sum function `σ_k` extended to `0` by an arbitrary constant `c : ℂ`. -/
noncomputable def extSigma (k : ℕ) (c : ℂ) : ℕ → ℂ
  | 0 => c
  | n + 1 => (σ k (n + 1) : ℂ)

/-- The generating `q`-series `c + ∑_{n ≥ 1} σ_k(n) q^n` on the upper half-plane,
where `q = exp (2 π i z)`. -/
noncomputable def sigmaSeries (k : ℕ) (c : ℂ) (z : ℍ) : ℂ :=
  ∑' n : ℕ, extSigma k c n * exp (2 * π * Complex.I * z) ^ n

/-- The full convolution sum `∑_{m=0}^n extSigma a c_a m * extSigma b c_b (n - m)`. -/
noncomputable def sigmaConv (a b : ℕ) (c_a c_b : ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), extSigma a c_a m * extSigma b c_b (n - m)

theorem main :
    (∀ k : ℕ, Odd k → ∀ z : ℍ,
      sigmaSeries k (riemannZeta (-(k : ℂ)) / 2) z =
        riemannZeta (-(k : ℂ)) / 2 * (if h : 3 ≤ k + 1 then E h z else E2 z))
    ∧ (∀ k : ℕ, Odd k → 3 ≤ k + 1 → ∀ c : ℂ,
      (∀ g : SL(2, ℤ), ∀ z : ℍ, (sigmaSeries k c ∣[(k + 1 : ℤ)] g) z = sigmaSeries k c z) ↔
        c = riemannZeta (-(k : ℂ)) / 2)
    ∧ (∀ c : ℂ,
      (∃ A : ℂ, ∀ z : ℍ,
        sigmaSeries 1 c (ModularGroup.S • z) =
          (z : ℂ) ^ 2 * sigmaSeries 1 c z + A * (z : ℂ)) ↔
        c = riemannZeta (-1) / 2)
    ∧ (∀ a b : ℕ, ∀ c_a c_b : ℂ, ∀ z : ℍ,
      sigmaSeries a c_a z * sigmaSeries b c_b z =
        ∑' n : ℕ, sigmaConv a b c_a c_b n * exp (2 * π * Complex.I * z) ^ n)
    ∧ (∀ a b : ℕ, Odd a → Odd b → 3 ≤ a + 1 → 3 ≤ b + 1 → ∀ c_a c_b : ℂ,
      (∀ g : SL(2, ℤ), ∀ z : ℍ,
        ((fun w : ℍ => ∑' n : ℕ, sigmaConv a b c_a c_b n * exp (2 * π * Complex.I * w) ^ n)
          ∣[((a + b + 2 : ℕ) : ℤ)] g) z =
          ∑' n : ℕ, sigmaConv a b c_a c_b n * exp (2 * π * Complex.I * z) ^ n) ↔
        c_a = riemannZeta (-(a : ℂ)) / 2 ∧ c_b = riemannZeta (-(b : ℂ)) / 2)
    ∧ (∀ c3 c7 lam : ℂ,
      (∀ n : ℕ, sigmaConv 3 3 c3 c3 n = lam * extSigma 7 c7 n) ↔
        c3 = riemannZeta (-3) / 2 ∧ c7 = riemannZeta (-7) / 2 ∧ lam = 1 / 120)
    ∧ (∀ c3 c5 c9 lam : ℂ,
      (∀ n : ℕ, sigmaConv 3 5 c3 c5 n = lam * extSigma 9 c9 n) ↔
        c3 = riemannZeta (-3) / 2 ∧ c5 = riemannZeta (-5) / 2 ∧
        c9 = riemannZeta (-9) / 2 ∧ lam = 11 / 5040)
    ∧ (∀ c : ℂ,
      Tendsto
        (fun t : ℝ =>
          (∑' n : ℕ, extSigma 0 c n * Complex.exp (-((n : ℂ) * t))) -
            (((Real.eulerMascheroniConstant - Real.log t) / t : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
        c = riemannZeta 0 / 2)
    ∧ (∀ k : ℕ, 1 ≤ k → ∀ c : ℂ,
      Tendsto
        (fun t : ℝ =>
          (∑' n : ℕ, extSigma k c n * Complex.exp (-((n : ℂ) * t))) -
            ((Nat.factorial k : ℂ) * riemannZeta ((k : ℂ) + 1) / (t : ℂ) ^ (k + 1) +
              riemannZeta (1 - (k : ℂ)) / (t : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
        c = riemannZeta (-(k : ℂ)) / 2)
    ∧ (riemannZeta 0 / 2 = -1 / 4 ∧
        ∀ m : ℕ, riemannZeta (-((2 * (m + 1) : ℕ) : ℂ)) / 2 = 0) := by sorry

end OMA.S_mo_421014_c3
