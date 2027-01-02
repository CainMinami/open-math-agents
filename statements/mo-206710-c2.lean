-- corrects: mo-206710
import Mathlib

/-!
# Concentration for a Gaussian matrix: the vector X v, and the Gram matrix Xᵀ X around n I

Source: https://mathoverflow.net/questions/206710
Credit: @pankajarm

The question (MathOverflow 206710, asked by kloop, no answer on the page) is split into two
parts. `X` is an `n × m` real matrix, `m > n`, whose entries are independent Gaussians of mean 0
and variance 1.
* Part 1: for `v ∈ ℝ^m` with `‖v‖₂ ≤ ε`, is there a bound `p(‖X v‖₂ ≥ δ) ≤ f(δ, ε, m, n)`?
* Part 2, in the asker's words: Same matrix X. E[Xᵀ X] = n I (though its rank is going to be
  smaller than m, because n < m). Is there a statement such as
  p(‖Xᵀ X - n I‖ ≥ δ) ≤ g(δ, m, n)? (concentration of Xᵀ X around I.) For now, it doesn't matter
  which matrix norm it would be with.

Scope: main states both parts.
* First conjunct (Part 2, new here), with the operator norm. Write `A = Xᵀ X - n I`, so
  `(A w)_k = ∑ l, (∑ i, X i k * X i l - [k = l] n) * w l`. The event `‖A‖ ≥ δ` is written as
  `∃ w ≠ 0, δ ‖w‖₂ ≤ ‖A w‖₂` (in finite dimension this is the operator-norm event, since the
  supremum is attained).
  - (a) When `n < m` (the asker's setting) there is no concentration around `n I` below the
    level `n`: for every outcome `ω` some `w ≠ 0` has `n ‖w‖₂ ≤ ‖A w‖₂`, so
    `P(‖Xᵀ X - n I‖ ≥ δ) = 1` for every `δ ≤ n`. This is the asker's own rank remark made
    exact: a vector `w` in the kernel of `X` has `A w = -n w`. It is also what Ofer Zeitouni's
    comment points to (the bottom eigenvalue of the Wishart matrix `Xᵀ X` is `0`).
  - (b) A tail bound `g` as asked, for every shape `n, m` and every real `δ`:
    `P(‖Xᵀ X - n I‖ ≥ δ) ≤ 2^(n m / 2) · exp(-(δ - n) / 4)`.
  The bound in (b) is not sharp. It goes through `‖Xᵀ X‖ ≤ ∑ X i j ^ 2` and a Chernoff bound
  for this chi-square variable with `n m` degrees of freedom, so it only bites for `δ` of order
  `n m`, while the top eigenvalue of `Xᵀ X` is of order `(√n + √m)²`. The sharp Wishart
  bounds of the literature that the comment cites are not stated here.
* Second conjunct (Part 1): the earlier edition's claim, word for word.
Nothing else is claimed.

Earlier edition. The edition mo-206710 of lefttosolve2/open-math-agents (statement by
@pankajarm, pull request 131406; the proof on main says it was first proved in pull request
207822 of @faddat, with its current argument from pull request 181856 of @pankajarm, and it
credits Ofer Zeitouni's comment) states Part 1 only, with the bound
`2 n exp(-δ² / (2 n ε²))`, and leaves out Part 2. Community review issue 223896 (CydeWeys,
confirmed by jswiergo and mradon1337) lists it as known and notes that Part 2 is left out. This
edition keeps that claim word for word as its second conjunct; only the first conjunct, Part 2,
is new.

Earlier work. I searched the issues and pull requests of lefttosolve2/open-math-agents for
mo-206710 (131406, 131433, 181856, 207822, 359861, several batch pull requests, all Part 1 only,
and the review issue 223896, whose comments have no Lean for Part 2), the commit receipts for
mo-206710-c2 (none), the pad, PythonProgrammer77's research lists, the public-repos index, all
remote branches of the project, and public Lean code for Wishart and chi-square tail bounds
(general libraries; none states or proves this question's Part 2).

Conventions, as in the earlier edition: Euclidean norms are written out as square roots of sums
of squares; probabilities are `P.real` of events; `(X v)_i = ∑ j, X i j * v j`; every entry has
law `gaussianReal 0 1` and the family of all `n * m` entries is independent.
-/

namespace OMA.S_mo_206710_c2

open MeasureTheory ProbabilityTheory

theorem main :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n m : ℕ) (X : Fin n → Fin m → Ω → ℝ),
      (∀ i j, P.map (X i j) = gaussianReal 0 1) →
      iIndepFun (fun p : Fin n × Fin m => X p.1 p.2) P →
      (n < m →
        (∀ ω, ∃ w : Fin m → ℝ, w ≠ 0 ∧
          (n : ℝ) * Real.sqrt (∑ k, w k ^ 2) ≤
            Real.sqrt (∑ k, (∑ l, (∑ i, X i k ω * X i l ω -
              if k = l then (n : ℝ) else 0) * w l) ^ 2)) ∧
        ∀ δ : ℝ, δ ≤ n →
          P.real {ω | ∃ w : Fin m → ℝ, w ≠ 0 ∧
            δ * Real.sqrt (∑ k, w k ^ 2) ≤
              Real.sqrt (∑ k, (∑ l, (∑ i, X i k ω * X i l ω -
                if k = l then (n : ℝ) else 0) * w l) ^ 2)} = 1) ∧
      ∀ δ : ℝ,
        P.real {ω | ∃ w : Fin m → ℝ, w ≠ 0 ∧
          δ * Real.sqrt (∑ k, w k ^ 2) ≤
            Real.sqrt (∑ k, (∑ l, (∑ i, X i k ω * X i l ω -
              if k = l then (n : ℝ) else 0) * w l) ^ 2)} ≤
          2 ^ ((n * m : ℝ) / 2) * Real.exp (-((δ - n) / 4))) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n m : ℕ) (X : Fin n → Fin m → Ω → ℝ),
    (∀ i j, P.map (X i j) = gaussianReal 0 1) →
    iIndepFun (fun p : Fin n × Fin m => X p.1 p.2) P →
    ∀ (v : Fin m → ℝ) (ε δ : ℝ), 0 < ε → 0 < δ →
      Real.sqrt (∑ j, v j ^ 2) ≤ ε →
      P.real {ω | δ ≤ Real.sqrt (∑ i, (∑ j, X i j ω * v j) ^ 2)} ≤
        2 * n * Real.exp (-δ ^ 2 / (2 * n * ε ^ 2))) := by sorry

end OMA.S_mo_206710_c2
