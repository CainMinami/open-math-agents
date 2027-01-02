-- corrects: mo-259278
import Mathlib

/-!
An explicit series representation for the analytic tetration with complex height,
https://mathoverflow.net/questions/259278
Credit: @pankajarm

Conjecture 1 is reduced to its convergence claim. The asker's series is written with its literal coefficients; its
partial sums are polynomials in w = q^z. Proved for 0 < q < 1 and a = exp(q / exp q): the partial sums interpolate
the integer power tower at heights 0, 1, 2, ...; and if they converge locally uniformly on a disc |w| < q^s (that
is, for Re z > s, s any real number), then the sum t is analytic for Re z > s, satisfies t(z+1) = a^t(z) there,
equals the power tower at natural heights m > s, and is the only function analytic in q^z on that disc with these values
at all large natural heights.
This is a partial answer: that the series does converge (for instance with s = -2) is a hypothesis and is not proved,
and Conjectures 2, 3 and 4 stay open here. The idea of comparing t(z+1) with a^t(z) on the natural numbers is from
the answer of user78249; here the identity theorem in the variable q^z is used.
-/

namespace OMA.S_mo_259278_c2

open Filter Topology

/-- The base `a`, whose infinite power tower is `exp q`. -/
noncomputable def base (q : ℝ) : ℝ := Real.exp (q / Real.exp q)

/-- The integer power tower `1, a, a^a, ...`. -/
noncomputable def tower (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => base q ^ tower q n

/-- `(q;q)_n`. -/
noncomputable def qfac (q : ℝ) (n : ℕ) : ℂ := ∏ i ∈ Finset.range n, (1 - (q : ℂ) ^ (i + 1))

/-- The q-binomial coefficient `[z, n]_q`, as a polynomial in `w = q^z`. -/
noncomputable def qbinW (q : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  (∏ i ∈ Finset.range n, (1 - w / (q : ℂ) ^ i)) / qfac q n

/-- The q-binomial coefficient `[n, k]_q` for natural `k ≤ n`. -/
noncomputable def qbin (q : ℝ) (n k : ℕ) : ℂ := qfac q n / (qfac q k * qfac q (n - k))

/-- The sum of the first `N` terms of the asker's series, in the variable `w = q^z`. -/
noncomputable def partialSum (q : ℝ) (N : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
    (-1) ^ (n - k) * (q : ℂ) ^ ((n - k).choose 2) * qbinW q w n * qbin q n k * (tower q k : ℂ)

theorem main : ∀ q : ℝ, 0 < q → q < 1 →
    (∀ N m : ℕ, m < N → partialSum q N ((q : ℂ) ^ (m : ℂ)) = (tower q m : ℂ)) ∧
    ∀ (s : ℝ) (G : ℂ → ℂ),
      TendstoLocallyUniformlyOn (partialSum q) G atTop (Metric.ball 0 (q ^ s)) →
      DifferentiableOn ℂ (fun z : ℂ => G ((q : ℂ) ^ z)) {z | s < z.re} ∧
      (∀ z : ℂ, s < z.re → G ((q : ℂ) ^ (z + 1)) = (base q : ℂ) ^ G ((q : ℂ) ^ z)) ∧
      (∀ m : ℕ, s < m → G ((q : ℂ) ^ (m : ℂ)) = (tower q m : ℂ)) ∧
      (∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 (q ^ s)) →
        (∀ᶠ m : ℕ in atTop, F ((q : ℂ) ^ (m : ℂ)) = (tower q m : ℂ)) →
        ∀ z : ℂ, s < z.re → F ((q : ℂ) ^ z) = G ((q : ℂ) ^ z)) := by sorry

end OMA.S_mo_259278_c2
