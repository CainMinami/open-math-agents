-- corrects: oeis-a144503
import Mathlib

/-!
# An exponential integral for the gift exchange sequence A144503 (from A144502)

Source: https://oeis.org/A144503 and https://oeis.org/A144502
(David Applegate and N. J. A. Sloane, A144502 and A144503, Dec 2008; G. C. Greubel,
recurrence Oct 09 2023; Velin Yanev, integral conjecture Jan 18 2026.)

Parent issue: The parent statement `statements/oeis-a144503.lean` (PR #40544, flagged 2026-12-15;
`Credit: @VestigeClub`) defines `giftExchange` directly by G. C. Greubel's 2023 recurrence
`a(n) = 2(n - 1) a(n - 1) + a(n - 2) - 2(n - 2)` with `a(0) = 1, a(1) = 2`, without defining the
gift-exchange array A144502 or proving that its antidiagonal sums satisfy Greubel's recurrence.

What is stated here (in `theorem main`):
1. Parent statement verbatim: for all `n : ℕ`,
   `(giftExchange n : ℝ) = 1 + ∫ x in Set.Ioi (0 : ℝ), (Chebyshev.U ℝ ((n : ℤ) - 1)).eval (x + 1) / Real.exp x`.
2. Exact link from the A144502 array `giftArray` (defined by its recurrence `B(0, r) = 1`,
   `B(p + 1, 0) = B(p, 1)`, `B(p + 1, r + 1) = B(p, r + 2) + (r + 1) * B(p + 1, r)`):
   - row e.g.f. differential recurrence `rowEGF 0 = PowerSeries.exp ℚ` and
     `rowEGF (p + 1) * (1 - PowerSeries.X) = PowerSeries.derivative ℚ (rowEGF p)` for all `p : ℕ`;
   - antidiagonal sums `a144503 n = ∑ k ∈ range (n + 1), giftArray (n - k) k` satisfy Greubel's
     recurrence: `(a144503 n : ℤ) = giftExchange n` for all `n : ℕ`;
   - Velin Yanev's 2026 integral formula directly for `a144503 n` for all `n : ℕ`.

Conventions: `Chebyshev.U ℝ (-1) = 0`, matching `a144503 0 = 1`. The integral is Lebesgue
integration over `(0, ∞)`.
Not covered: the combinatorial interpretation of A144502 as gift-exchange scenarios or
Kotesovec's asymptotic formula.

Credit: @VestigeClub, @yhay81
-/

namespace OMA.S_oeis_a144503_c2

/-- Greubel's recurrence characterizing A144503. -/
def giftExchange : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | k + 2 => 2 * ((k : ℤ) + 1) * giftExchange (k + 1) + giftExchange k - 2 * (k : ℤ)

/-- The gift-exchange square array `A(p, r)` of OEIS A144502:
`A(0, r) = 1`, `A(p + 1, 0) = A(p, 1)`, `A(p + 1, r + 1) = A(p, r + 2) + (r + 1) * A(p + 1, r)`. -/
def giftArray : ℕ → ℕ → ℕ
  | 0, _ => 1
  | p + 1, 0 => giftArray p 1
  | p + 1, r + 1 => giftArray p (r + 2) + (r + 1) * giftArray (p + 1) r

/-- OEIS A144503: sum of the `n`-th antidiagonal of A144502. -/
def a144503 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), giftArray (n - k) k

/-- Row exponential generating function `A_p(x) = ∑_r A(p, r) x^r / r!`. -/
noncomputable def rowEGF (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun r => (giftArray p r : ℚ) / (r.factorial : ℚ)

theorem main :
    (∀ n : ℕ, (giftExchange n : ℝ) =
      1 + ∫ x in Set.Ioi (0 : ℝ),
        (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (x + 1) / Real.exp x) ∧
    (rowEGF 0 = PowerSeries.exp ℚ) ∧
    (∀ p : ℕ, rowEGF (p + 1) * (1 - PowerSeries.X) = PowerSeries.derivative ℚ (rowEGF p)) ∧
    (∀ n : ℕ, (a144503 n : ℤ) = giftExchange n) ∧
    (∀ n : ℕ, (a144503 n : ℝ) =
      1 + ∫ x in Set.Ioi (0 : ℝ),
        (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (x + 1) / Real.exp x) := by
  sorry

end OMA.S_oeis_a144503_c2
