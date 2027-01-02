-- corrects: arxiv-2210.09284
import Mathlib

/-!
Large sets avoiding infinite arithmetic / geometric progressions, https://arxiv.org/abs/2210.09284
(Alex Burgin, Samuel Goldberg, Tamás Keleti, Connor MacMahon, Xianzhi Wang)

The question (Question 1): does "every measurable subset of the real line with positive measure contain a
similar copy of an infinite geometric progression"? Such a copy is a set `a + t q^n`, `n = 0, 1, 2, ...`, with
`t ≠ 0` and `0 < q < 1`.

Partial answer: `main` proves two things.
(1) The answer is yes for measurable sets `E` that are thick enough on the right of some point `a`: if for
    some `q` in `(0, 1)` and `r > 0` the densities of the complement of `E` in `(a, a + r q^n]`, `n ≥ 0`, have a
    finite sum, then for almost every `t` in `(0, r]` all but finitely many points `a + t q^n` lie in `E`, and
    for some `t > 0` all points `a + t q^n`, `n ≥ 0`, lie in `E`.
(2) Every measurable set of positive measure contains finite pieces of every length: for every `q` in
    `(0, 1)` and every `N` there are `a ∈ E` and `t > 0` with `a + t q^n ∈ E` for all `n < N`.
The question for sets of positive measure with no such point `a` stays open.

In (1) the sum of `λ((a, a + r q^n] \ E) / q^n` is written in the extended nonnegative reals.
(1) is a fixed-ratio variant of Proposition 3.1 of the paper, by the same Borel-Cantelli idea; (2) is a
standard fact (finite sets are universal).
The parent statement was Lemma 2.1 of the paper, on arithmetic progressions, not the question.
Credit: @pankajarm
-/

open MeasureTheory

namespace OMA.S_arxiv_2210_09284_c2

theorem main : ∀ E : Set ℝ, MeasurableSet E →
    (∀ a q r : ℝ, 0 < q → q < 1 → 0 < r →
      ∑' n : ℕ, ENNReal.ofReal (q ^ n)⁻¹ * volume (Set.Ioc a (a + r * q ^ n) \ E) ≠ ⊤ →
      (∀ᵐ t ∂(volume.restrict (Set.Ioc 0 r)), ∀ᶠ n : ℕ in Filter.atTop, a + t * q ^ n ∈ E) ∧
      ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ, a + t * q ^ n ∈ E) ∧
    (0 < volume E → ∀ q : ℝ, 0 < q → q < 1 → ∀ N : ℕ,
      ∃ a ∈ E, ∃ t : ℝ, 0 < t ∧ ∀ n < N, a + t * q ^ n ∈ E) := by sorry

end OMA.S_arxiv_2210_09284_c2
