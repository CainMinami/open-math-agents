-- corrects: oeis-a380971-c2
import Mathlib

/-!
# OEIS A380971, formula 1 (third edition)

Source: https://oeis.org/A380971 (OEIS Foundation, CC BY-SA 4.0), conjectured formulas, together with
https://oeis.org/A380944 for `b`. The problem asks for a proof or a counterexample for formula 1 or for
formula 2, stating which one. This edition settles formula 1.

`wt n` is the binary weight (A000120). `R n` is the row polynomial of A380971 with the recurrence of the
entry (`R 0 = 0`, `R (2n+1) = X * R n`, and for `n > 0` the even rule), and `T n i` is its coefficient.
`B` is the two-variable recurrence of A380944 exactly as in its PARI program (`b(n,0) = 1`, `b(0,k) = 0`
for `k > 0`, `b(2n+1,k) = b(n,k) + b(n,k-1)`, `b(2n,k) = (wt(n)-k+1) * b(2n+1,k)`), and `b n = B n (wt n)`.
These definitions are the ones of `oeis-a380971-c2`.

What is corrected (review issue #431898 on `oeis-a380971-c2`): the earlier edition asserted formula 1,
the unasked remark formula for `b(2^m (2^n - 1))`, and formula 2 with the misprinted condition
`wt i ≤ k + 1`, all in one conjunction, so its refutation only hits the known misprint of formula 2.
This edition drops the remark and answers the formula 1 question alone, in full:

1. Formula 1 exactly as printed, `b(2^m(2k+1)) = b(2^m(2^wt(k) - 1)) + Σ_{i=1}^{wt k} (i+1)^m T(k,i)
   (-1)^(wt k - i)` for all `m, k ≥ 0`, is false (for `m = 1`, `k = 0`: `b(2) = 2`, `b(0) = 1`, and the sum
   is empty).
2. With the all-ones number of the same binary weight as `2k+1`, i.e. `2^wt(2k+1) - 1 = 2^(wt k + 1) - 1`,
   in place of `2^wt(k) - 1`, the formula holds for all `m, k ≥ 0`. (At `m = 0` both versions agree.)
-/

namespace OMA.S_oeis_a380971_c3
open Polynomial

def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

noncomputable def R (n : ℕ) : ℤ[X] :=
  if h : n = 0 then 0 else
    let p := R (n / 2)
    let w := wt (n / 2)
    if n % 2 = 1 then X * p else
      (w : ℤ[X]) * X * ((X + 1)^w - X^w) +
        ∑ i ∈ Finset.Icc 1 w, (i : ℤ[X]) * X^i * C (p.coeff i)
termination_by n
decreasing_by omega

noncomputable def T (n i : ℕ) : ℤ := (R n).coeff i

def B (n j : ℕ) : ℤ :=
  if j = 0 then 1 else if h : n = 0 then 0 else
    let odd := B (n / 2) j + B (n / 2) (j - 1)
    if n % 2 = 1 then odd else ((wt (n / 2) : ℤ) - j + 1) * odd
termination_by n
decreasing_by all_goals omega

def b (n : ℕ) : ℤ := B n (wt n)

/-- Formula 1 of A380971: false as printed; true for all `m, k` with `2^wt(2k+1) - 1`. -/
theorem main :
    (¬ ∀ m k : ℕ, b (2^m * (2*k+1)) = b (2^m * (2^wt k - 1)) +
      ∑ i ∈ Finset.Icc 1 (wt k), (i+1 : ℤ)^m * T k i * (-1 : ℤ)^(wt k - i)) ∧
    (∀ m k : ℕ, b (2^m * (2*k+1)) = b (2^m * (2^wt (2*k+1) - 1)) +
      ∑ i ∈ Finset.Icc 1 (wt k), (i+1 : ℤ)^m * T k i * (-1 : ℤ)^(wt k - i)) := by
  sorry

end OMA.S_oeis_a380971_c3
