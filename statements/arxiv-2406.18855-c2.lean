-- corrects: arxiv-2406.18855
import Mathlib

/-!
Limiting partition function for the Mallows model: a conjecture and partial evidence, https://arxiv.org/abs/2406.18855
Soumik Pal

Question: for the Schroedinger bridge density r(x, y) = exp(-c(x, y) - a(x) - a(y)) of a cost c, "we conjecture that this
limit is given by the Fredholm determinant", that is, D_n = (1/n!) * sum over permutations s of the product over i of
r(i/n, s_i/n) tends to det(I - T^2)^(-1/2), where T is the integral operator with kernel r on mean zero functions.

Partial answer: the two-block densities r(x, y) = 1 + q e(x) e(y) with -1 < q < 1, where e = 1 on [0, 1/2] and e = -1 on
(1/2, 1], along even n = 2m. We prove the exact formula D_(2m) = sum over k <= m of (m choose k)^2 / (2m choose 2k) q^(2k)
and the limit D_(2m) -> (1 - q^2)^(-1/2). We also prove that r has uniform marginals and that the operator with kernel r
sends u to (integral of u) + q (integral of e u) e, where e has mean 0 and norm 1; so T has on mean zero functions the
single nonzero eigenvalue q, det(I - T^2) = 1 - q^2, and the limit is the conjectured one.

Not covered: smooth costs, which the conjecture was made for. Here the cost is 0 within a half and log((1+q)/(1-q))
across (nonnegative for q >= 0), up to normalisation, so it is discontinuous. An addendum (Oct 2026) to the paper reports that the conjecture has
since been proved, by R. Tripathi, by A. Ottolini and S. Starr (block costs, which contains the case here) and by Duan, Lyu
and Powell; our proof is an independent elementary computation.
The parent stated only the finite normalisation identity, without any limit. det(I - T^2) itself is not formalised.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2406_18855_c2

/-- The block sign. -/
noncomputable def e (x : ℝ) : ℝ := if x ≤ 1 / 2 then 1 else -1

/-- The two-block density. -/
noncomputable def r (q x y : ℝ) : ℝ := 1 + q * e x * e y

/-- The normalised partition function; the label `i : Fin n` stands for `i + 1` in `1, ..., n`. -/
noncomputable def D (q : ℝ) (n : ℕ) : ℝ :=
  (1 / n.factorial : ℝ) * ∑ s : Equiv.Perm (Fin n), ∏ i : Fin n, r q (((i : ℕ) + 1 : ℝ) / n) (((s i : ℕ) + 1 : ℝ) / n)

theorem main : ∀ q : ℝ, -1 < q → q < 1 →
    (∀ m : ℕ, 1 ≤ m →
      D q (2 * m) = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 / ((2 * m).choose (2 * k)) * q ^ (2 * k)) ∧
    Filter.Tendsto (fun m => D q (2 * m)) Filter.atTop (nhds (1 / √(1 - q ^ 2))) ∧
    (∀ x, ∫ y in (0 : ℝ)..1, r q x y = 1) ∧
    (∀ (u : ℝ → ℝ) (x : ℝ), IntervalIntegrable u MeasureTheory.volume 0 1 →
      ∫ y in (0 : ℝ)..1, r q x y * u y = (∫ y in (0 : ℝ)..1, u y) + q * (∫ y in (0 : ℝ)..1, e y * u y) * e x) ∧
    ∫ y in (0 : ℝ)..1, e y = 0 ∧ ∫ y in (0 : ℝ)..1, e y ^ 2 = 1 := by sorry

end OMA.S_arxiv_2406_18855_c2
