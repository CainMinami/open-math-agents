-- corrects: oeis-a205494-c2
import Mathlib

/-!
# OEIS A205494: column and row 4 of A205497, ratio limit, and spectral radius

Source: https://oeis.org/A205494 and https://oeis.org/A205497

OEIS A205494 defines a sequence `a(n)` (offset 0, starting 1, 26, 334, 2951, 20641, ...) by the
rational generating function `gfNum / gfDen` of numerator degree 28 and denominator degree 35:

  gfNum(x) = 1 + 4*x - 31*x^2 - 67*x^3 + 348*x^4 + 418*x^5 - 1893*x^6 - 1084*x^7
             + 4326*x^8 + 4295*x^9 - 7680*x^10 - 9172*x^11 + 9104*x^12 + 11627*x^13
             - 5483*x^14 - 10773*x^15 + 1108*x^16 + 7255*x^17 + 315*x^18 - 3085*x^19
             - 228*x^20 + 669*x^21 + 102*x^22 - 23*x^23 - 45*x^24 - 16*x^25
             + 11*x^26 + 2*x^27 - x^28,
  gfDen(x) = (1 - x)^5 * (1 - x - x^2)^4 * (1 - 2*x - x^2 + x^3)^3
             * (1 - 2*x - 3*x^2 + x^3 + x^4)^2
             * (1 - 3*x - 3*x^2 + 4*x^3 + x^4 - x^5).

It states two conjectures:
1. `a(n) = M_{n,4} = M_{4,n}` for all `n >= 0`, where `M` is the rectangular array of OEIS A205497
   (obtained by omitting the first two ones of the zig-zag Eulerian triangle `T(n, k)`, so
   `M(r, c) = T(r + c + 2, c)`).
2. With `w = 2 * cos(pi / 11)`, `lim_{n -> infinity} a(n+1) / a(n) = w^4 - 3*w^2 + 1`, and this
   value equals the spectral radius of the 5 x 5 unit-primitive matrix `A_{11,4}` whose `(i, j)`
   entry is `1` if `i + j >= 4` and `0` otherwise.

How this edition improves on `oeis-a205494-c2`:
- `oeis-a205494-c2` defines `a n` directly as `T (n + 6) 4` (= `M n 4`), making the first equality
  `a n = M n 4` of Conjecture 1 hold by reflexivity, and proves the ratio limit only for `M n 4`
  without connecting it to the independently defined generating function of A205494. It also omits
  the claim in Conjecture 2 that `w^4 - 3*w^2 + 1` is the spectral radius of `A_{11,4}`.
- This edition keeps the definitions `IsUpDown`, `bigReturns`, `T`, and `M` from `oeis-a205494-c2`,
  defines `a : ℕ → ℤ` independently as the `n`-th coefficient of the OEIS A205494 rational
  generating function `gfNum / gfDen` in `PowerSeries ℤ`, defines `A11_4`, and states both
  conjectures in full: `a n = M n 4`, `M n 4 = M 4 n`, the ratio limit for `a`, and the equality
  between `w^4 - 3*w^2 + 1` and `spectralRadius ℂ A11_4`.
-/

namespace OMA.S_oeis_a205494_c3

/-- The word `σ 0, σ 1, ...` is up-down: it rises at even positions and falls at odd positions. -/
abbrev IsUpDown {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (Even i.val → σ i < σ j) ∧ (Odd i.val → σ j < σ i)

/-- Number of big returns: letters `j` such that `j` appears more than one place to the right of
`j + 1`. -/
def bigReturns {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.2.val = p.1.val + 1 ∧ (σ.symm p.2).val + 1 < (σ.symm p.1).val).card

/-- The zig-zag Eulerian number `T(n, k)` (A205497): up-down permutations of length `n` with
exactly `k` big returns. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsUpDown σ ∧ bigReturns σ = k).card

/-- The array `M` of A205497: `M r c` is the entry in row `r` and column `c`, on antidiagonal
`r + c`, which is row `r + c + 2` of the triangle: `M(r, c) = T(r + c + 2, c)`. -/
def M (r c : ℕ) : ℕ := T (r + c + 2) c

/-- Numerator polynomial of the OEIS A205494 generating function. -/
noncomputable def gfNum : PowerSeries ℤ :=
  let x : PowerSeries ℤ := PowerSeries.X
  1 + 4 * x - 31 * x ^ 2 - 67 * x ^ 3 + 348 * x ^ 4 + 418 * x ^ 5
    - 1893 * x ^ 6 - 1084 * x ^ 7 + 4326 * x ^ 8 + 4295 * x ^ 9
    - 7680 * x ^ 10 - 9172 * x ^ 11 + 9104 * x ^ 12 + 11627 * x ^ 13
    - 5483 * x ^ 14 - 10773 * x ^ 15 + 1108 * x ^ 16 + 7255 * x ^ 17
    + 315 * x ^ 18 - 3085 * x ^ 19 - 228 * x ^ 20 + 669 * x ^ 21
    + 102 * x ^ 22 - 23 * x ^ 23 - 45 * x ^ 24 - 16 * x ^ 25
    + 11 * x ^ 26 + 2 * x ^ 27 - x ^ 28

/-- Denominator polynomial of the OEIS A205494 generating function. -/
noncomputable def gfDen : PowerSeries ℤ :=
  let x : PowerSeries ℤ := PowerSeries.X
  (1 - x) ^ 5 * (1 - x - x ^ 2) ^ 4 * (1 - 2 * x - x ^ 2 + x ^ 3) ^ 3 *
    (1 - 2 * x - 3 * x ^ 2 + x ^ 3 + x ^ 4) ^ 2 *
    (1 - 3 * x - 3 * x ^ 2 + 4 * x ^ 3 + x ^ 4 - x ^ 5)

/-- The generating function `gfNum / gfDen` of OEIS A205494 in `PowerSeries ℤ`
(since `gfDen` has constant coefficient `1`, multiplying by `invOfUnit gfDen 1` divides by
`gfDen`). -/
noncomputable def gf : PowerSeries ℤ :=
  gfNum * PowerSeries.invOfUnit gfDen 1

/-- The sequence `a(n)` of OEIS A205494 (offset 0), defined as the `n`-th coefficient of its
rational generating function `gfNum / gfDen`. -/
noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff n gf

/-- The 5 x 5 unit-primitive matrix `A_{11,4}` of OEIS A205494. -/
def A11_4 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of
    ![![0, 0, 0, 0, 1],
      ![0, 0, 0, 1, 1],
      ![0, 0, 1, 1, 1],
      ![0, 1, 1, 1, 1],
      ![1, 1, 1, 1, 1]]

/-- Conjecture 1 of A205494 (`a(n) = M(n, 4) = M(4, n)` for all `n`) and Conjecture 2
(`a(n+1)/a(n) → w^4 - 3w^2 + 1` with `w = 2 cos(π/11)`, equal to the spectral radius of
`A_{11,4}`). -/
theorem main :
    (∀ n : ℕ, a n = (M n 4 : ℤ) ∧ M n 4 = M 4 n) ∧
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
        (nhds ((2 * Real.cos (Real.pi / 11)) ^ 4 - 3 * (2 * Real.cos (Real.pi / 11)) ^ 2 + 1)) ∧
      spectralRadius ℂ A11_4 =
        ENNReal.ofReal
          ((2 * Real.cos (Real.pi / 11)) ^ 4 - 3 * (2 * Real.cos (Real.pi / 11)) ^ 2 + 1) := by
  sorry

end OMA.S_oeis_a205494_c3
