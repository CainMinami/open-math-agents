-- corrects: arxiv-2306.01537
import Mathlib

/-!
The radius of a self-repelling star polymer, https://arxiv.org/abs/2306.01537 (Carl Mueller, Eyal Neuman)
Credit: @pankajarm

Question: the abstract points to the "well-known conjecture that for a single self-avoiding random walk in two
dimensions, the end-to-end distance up to time T is roughly T^{3/4}", e.g. `E_T |ω(T)|² = T^{3/2 + o(1)}` for the uniform
measure on `T`-step self-avoiding walks on `ℤ²`.

Partial answer (bounds only). `main` proves, for every `T`, that the set of these walks is finite and nonempty and that
`2 √(T+1) - 2 ≤ E_T |ω(T)|² ≤ T²`. Consequently, if `E_T |ω(T)|² = T^{2ν + o(1)}` for some `ν`, then `1/4 ≤ ν ≤ 1`.
The conjecture says that such a `ν` exists and equals `3/4`; neither the existence nor the value is proved.
The upper bound is trivial (a walk of `T` unit steps). The lower bound is the content: reflect the part of the walk after
its last visit to an extreme level of a coordinate, and count preimages by the level; then use that `T+1` distinct
sites need a box of at least that area.
This is not the best known bound: as we recall, without having checked the reference, N. Madras ("A lower bound for the
end-to-end distance of self-avoiding walk") obtains a lower bound of larger order, `T^{2/3}`, for the same quantity.

Modelling: a walk is an injective map `Fin (T+1) → ℤ × ℤ` from the origin with steps of `ℓ¹`-length 1; `meanSq T` is
the average of the squared Euclidean norm of the endpoint over all such walks.
The parent stated Lemma 2.1 of the paper, a Chernoff bound for the binomial distribution, which is not the question.
-/

namespace OMA.S_arxiv_2306_01537_c2

/-- `T`-step self-avoiding walks on `ℤ²` from the origin: unit steps, no site visited twice. -/
def SAW (T : ℕ) : Set (Fin (T + 1) → ℤ × ℤ) :=
  {ω | ω 0 = 0 ∧
    (∀ i : Fin T, |(ω i.castSucc).1 - (ω i.succ).1| + |(ω i.castSucc).2 - (ω i.succ).2| = 1) ∧
    Function.Injective ω}

/-- Mean-square end-to-end distance `E_T |ω(T)|²` under the uniform measure on `SAW T`. -/
noncomputable def meanSq (T : ℕ) : ℝ :=
  (∑ᶠ ω ∈ SAW T, (((ω (Fin.last T)).1 : ℝ) ^ 2 + ((ω (Fin.last T)).2 : ℝ) ^ 2)) / (SAW T).ncard

open Filter Topology in
theorem main :
    (∀ T : ℕ, (SAW T).Finite ∧ (SAW T).Nonempty ∧
      2 * Real.sqrt (T + 1) - 2 ≤ meanSq T ∧ meanSq T ≤ (T : ℝ) ^ 2) ∧
    (∀ ν : ℝ, Tendsto (fun T : ℕ => Real.log (meanSq T) / Real.log T) atTop (𝓝 (2 * ν)) →
      1 / 4 ≤ ν ∧ ν ≤ 1) := by sorry

end OMA.S_arxiv_2306_01537_c2
