-- corrects: mo-259278-c2
import Mathlib

/-!
An explicit series representation for the analytic tetration with complex height,
https://mathoverflow.net/questions/259278

This statement resolves the shortcomings of `mo-259278-c2`, which only proved a conditional form
of Conjecture 1 (assuming locally uniform convergence of the series on a disc `|w| < q^s`) and
omitted Conjectures 2, 3, and 4.

The definitions `base`, `tower`, `qfac`, `qbinW`, and `qbin` are adapted from `mo-259278-c2`,
where `base q = exp(q / exp q)` bijectively parameterizes `1 < a < exp(1/e)` for `0 < q < 1`
with infinite power tower `exp q` (so `q = ln(^∞ a)`).

Here we state all four conjectures unconditionally:
1. Conjecture 1: for `0 < q < 1`, the `q`-binomial series converges (both in `HasSum` and locally
   uniformly via its partial sums) on the half-plane `Re(z) > -2` to an analytic function `T`
   interpolating `T(m) = tower q m` for `m : ℕ`, vanishing at `-1`, and satisfying the tetration
   functional equation `T(z + 1) = a^(T(z))`.
2. Conjecture 2: `T` is periodic with purely imaginary period `τ = 2πi / ln q` and extends
   analytically to the slit plane `ℂ \ ⋃_{n ∈ ℤ} ((-∞, -2] + nτ)` satisfying `T(z + 1) = a^(T(z))`,
   with `‖T(z)‖ → ∞` at every singularity `m + nτ` (`m, n ∈ ℤ`, `m ≤ -2`).
3. Conjecture 3: on the real ray `(-2, ∞)`, `T` is real-valued and its derivative is completely
   monotone.
4. Conjecture 4: `x ↦ (T x).re` is the unique smooth (in particular, analytic) function on
   `(-2, ∞)` that vanishes at `-1`, satisfies `f(x + 1) = a^(f(x))`, and has completely monotone
   derivative on `(-2, ∞)`.
-/

namespace OMA.S_mo_259278_c3

open Filter Topology

/-- The base `a = exp(q / exp q)`, whose infinite power tower is `exp q`. -/
noncomputable def base (q : ℝ) : ℝ := Real.exp (q / Real.exp q)

/-- The integer power tower `^0 a = 1`, `^(n+1) a = a^(^n a)`. -/
noncomputable def tower (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => base q ^ tower q n

/-- The finite `q`-Pochhammer symbol `(q; q)_n`. -/
noncomputable def qfac (q : ℝ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (1 - (q : ℂ) ^ (i + 1))

/-- The `q`-binomial coefficient `[z, n]_q` expressed in the variable `w = q^z`. -/
noncomputable def qbinW (q : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  (∏ i ∈ Finset.range n, (1 - w / (q : ℂ) ^ i)) / qfac q n

/-- The `q`-binomial coefficient `[n, k]_q` for natural numbers `k ≤ n`. -/
noncomputable def qbin (q : ℝ) (n k : ℕ) : ℂ :=
  qfac q n / (qfac q k * qfac q (n - k))

/-- The `n`-th term of the asker's series for `t(z)`. -/
noncomputable def seriesTerm (q : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1) ^ (n - k) * (q : ℂ) ^ ((n - k).choose 2) *
      qbinW q ((q : ℂ) ^ z) n * qbin q n k * (tower q k : ℂ)

/-- The `N`-th partial sum of the asker's series for `t(z)`. -/
noncomputable def partialSum (q : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, seriesTerm q z n

/-- The purely imaginary period `τ = 2πi / ln q`. -/
noncomputable def period (q : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I) / (Real.log q : ℂ)

/-- The complex plane slit along the horizontal rays `x + nτ` (`n ∈ ℤ`, `x ≤ -2`). -/
def slitPlane (q : ℝ) : Set ℂ :=
  {z : ℂ | ¬ ∃ (n : ℤ) (x : ℝ), x ≤ -2 ∧ z = (x : ℂ) + (n : ℂ) * period q}

/-- Complete monotonicity of a smooth real function on a set `s`: `(-1)^j h^(j)(x) ≥ 0`. -/
def CompletelyMonotoneOn (h : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ ⊤ h s ∧ ∀ j : ℕ, ∀ x ∈ s, 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j h x

theorem main :
    (∀ a : ℝ, 1 < a → a < Real.exp (Real.exp (-1)) →
      ∃! q : ℝ, 0 < q ∧ q < 1 ∧ base q = a) ∧
    ∀ q : ℝ, 0 < q → q < 1 →
      Tendsto (tower q) atTop (𝓝 (Real.exp q)) ∧
      ∃ T : ℂ → ℂ,
        (∀ z : ℂ, -2 < z.re → HasSum (seriesTerm q z) (T z)) ∧
        TendstoLocallyUniformlyOn (partialSum q) T atTop {z : ℂ | -2 < z.re} ∧
        DifferentiableOn ℂ T {z : ℂ | -2 < z.re} ∧
        (∀ m : ℕ, T (m : ℂ) = (tower q m : ℂ)) ∧
        T (-1 : ℂ) = 0 ∧
        DifferentiableOn ℂ T (slitPlane q) ∧
        (∀ z ∈ slitPlane q, T (z + period q) = T z) ∧
        (∀ z ∈ slitPlane q, T (z + 1) = (base q : ℂ) ^ T z) ∧
        (∀ m n : ℤ, m ≤ -2 →
          Tendsto (fun z => ‖T z‖) (𝓝[slitPlane q] ((m : ℂ) + (n : ℂ) * period q)) atTop) ∧
        (∀ x : ℝ, -2 < x → (T (x : ℂ)).im = 0) ∧
        CompletelyMonotoneOn (deriv (fun x : ℝ => (T (x : ℂ)).re)) (Set.Ioi (-2)) ∧
        (∀ f : ℝ → ℝ,
          ContDiffOn ℝ ⊤ f (Set.Ioi (-2)) →
          f (-1) = 0 →
          (∀ x : ℝ, -2 < x → f (x + 1) = base q ^ f x) →
          CompletelyMonotoneOn (deriv f) (Set.Ioi (-2)) →
          ∀ x : ℝ, -2 < x → f x = (T (x : ℂ)).re) := by sorry

end OMA.S_mo_259278_c3
