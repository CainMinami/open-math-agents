-- corrects: mo-199108-c2
import Mathlib

/-!
# Explicit lower bound on the tails of the hypergeometric distribution

Source: https://mathoverflow.net/questions/199108

`mo-199108-c2` fixes the degenerate bag parameters of `mo-199108`, but states only an
existential `∃ f : ℕ → ℕ → ℕ → ℝ → ℝ, ...`, which is satisfied tautologically by
`f n N M t = min (upper n N M t) (lower n N M t)` without providing an explicit
closed-form lower bound comparable to Hoeffding's upper bound `exp (-2 * t ^ 2 * n)`.

This edition fixes that omission by defining an explicit, closed-form elementary
function `lowerBound` directly from `(n, N, M, t)` via the variance proxy
`varProxy n N M = n * (N - n) * M * (N - M) / N ^ 3` (with no reference to `mass`,
`upper`, or `lower`) and asserting that `lowerBound` satisfies all three conditions of
the source question: it lower-bounds both tails for every valid nonempty draw
`0 < n ≤ N`, `0 ≤ M ≤ N`, `t > 0`, and for every nondegenerate bag `0 < n < N`,
`0 < M < N` it approaches `1 / 2` arbitrarily closely under simultaneous scaling
`(k * n, k * N, k * M)` at suitable `t > 0`.

The definitions of `mass`, `upper`, and `lower` are reused from `mo-199108-c2`.
-/

namespace OMA.S_mo_199108_c3

noncomputable def mass (n N M i : ℕ) : ℝ :=
  ((M.choose i : ℝ) * ((N - M).choose (n - i) : ℝ)) / (N.choose n : ℝ)

noncomputable def upper (n N M : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    if (i : ℝ) / n ≥ (M : ℝ) / N + t then mass n N M i else 0

noncomputable def lower (n N M : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    if (i : ℝ) / n ≤ (M : ℝ) / N - t then mass n N M i else 0

noncomputable def varProxy (n N M : ℕ) : ℝ :=
  ((n : ℝ) * ((N : ℝ) - n) * (M : ℝ) * ((N : ℝ) - M)) / (N : ℝ) ^ 3

noncomputable def lowerBound (n N M : ℕ) (t : ℝ) : ℝ :=
  let v := varProxy n N M
  if v ≤ 0 then 0
  else max 0 ((1 / 2 : ℝ) - 18 / Real.sqrt (Real.sqrt v) - 10 * (n : ℝ) * t / Real.sqrt v)

theorem main :
    (∀ n N M, 0 < n → n ≤ N → M ≤ N → ∀ t, 0 < t →
      lowerBound n N M t ≤ upper n N M t ∧ lowerBound n N M t ≤ lower n N M t) ∧
    (∀ n N M, 0 < n → n < N → 0 < M → M < N → ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ, 0 < k ∧ ∃ t : ℝ, 0 < t ∧
        (1 / 2 : ℝ) - ε < lowerBound (k * n) (k * N) (k * M) t) := by sorry

end OMA.S_mo_199108_c3
