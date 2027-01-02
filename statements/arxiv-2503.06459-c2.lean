-- corrects: arxiv-2503.06459
import Mathlib

/-!
Deterministically approximating the volume of a Kostka polytope, https://arxiv.org/abs/2503.06459
Hariharan Narayanan, Piyush Srivastava
Question (abstract): deterministic polynomial-time approximation of the volume of the Kostka polytope `GT(λ, μ)` of Gelfand-Tsetlin
patterns with top row `λ` and row sums given by `μ`.
Partial answer, the smallest non-trivial size `n = 3`: an exact closed formula. Here `GT(λ, μ)` is a segment, parametrised by the entry
`a = x₂₁`; `main` proves for real `λ₁ ≥ λ₂ ≥ λ₃` and real `μ` with the same sum that (1) `a` determines the pattern, and the set
of values of `a` has length `max 0 (min (λ₁ - λ₂) (λ₂ - λ₃) (λ₁ - max μ) (min μ - λ₃))`; (2) this length is the same for all
permutations of `μ`; (3) it is positive iff `λ₁ > λ₂ > λ₃` and `λ₃ < μᵢ < λ₁` for all `i`.
Still open here: every `n ≥ 4`; the paper treats all `n` with an approximation factor `exp(O(n log n))`, for integral data.
`GT3 l m` is the set of triples `(x₁₁, x₂₁, x₂₂)`; the length is Lebesgue measure on the line, one normalisation of the volume.
The parent stated only a side lemma on `log (1 - exp (-z))`. The case `n = 3` is elementary; we did not check whether it is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2503_06459_c2

open MeasureTheory

/-- Gelfand-Tsetlin patterns with top row `l` (three entries), and bottom rows `a, b` and `x`, with
bottom `k` rows summing up as prescribed by `m`. -/
def GT3 (l m : Fin 3 → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ≤ l 0 ∧ l 1 ≤ p.2.1 ∧ p.2.2 ≤ l 1 ∧ l 2 ≤ p.2.2 ∧ p.1 ≤ p.2.1 ∧ p.2.2 ≤ p.1 ∧
    p.1 = m 0 ∧ p.2.1 + p.2.2 = m 0 + m 1}

/-- Length of `GT3 l m` measured in the coordinate `a = x₂₁`. -/
noncomputable def vol (l m : Fin 3 → ℝ) : ENNReal := volume ((fun p : ℝ × ℝ × ℝ => p.2.1) '' GT3 l m)

theorem main : ∀ l m : Fin 3 → ℝ, l 1 ≤ l 0 → l 2 ≤ l 1 → ∑ i, m i = ∑ i, l i →
    Set.InjOn (fun p : ℝ × ℝ × ℝ => p.2.1) (GT3 l m) ∧
    vol l m = ENNReal.ofReal (min (min (l 0 - l 1) (l 1 - l 2))
      (min (l 0 - max (m 0) (max (m 1) (m 2))) (min (m 0) (min (m 1) (m 2)) - l 2))) ∧
    (∀ σ : Equiv.Perm (Fin 3), vol l (m ∘ σ) = vol l m) ∧
    (0 < vol l m ↔ l 2 < l 1 ∧ l 1 < l 0 ∧ ∀ i, l 2 < m i ∧ m i < l 0) := by sorry

end OMA.S_arxiv_2503_06459_c2
