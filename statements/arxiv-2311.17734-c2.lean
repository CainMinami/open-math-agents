-- corrects: arxiv-2311.17734
import Mathlib

/-!
Uniacute Spherical Codes, https://arxiv.org/abs/2311.17734, Saba Lepsveridze, Aleksandre Saatashvili, Yufei Zhao
The question (Problem 1.1): for `L ⊆ [-1, -β] ∪ {α}` with `0 < α, β < 1`, determine the growth rate `lim N_L(d) / d` of the
largest size `N_L(d)` of a set of unit vectors in `ℝ^d` whose pairwise inner products lie in `L`.
Partial answer, for all `0 < α, β < 1`: (1) `L = {α}`: every such code in `ℝ^d` has at most `d` vectors, and for `d ≥ 1` size `d`
is attained; (2) `L = [-1, -β]`: a code of size `n` satisfies `(n - 1) β ≤ 1`, whatever `d` is; (3) `L = [-1, -β] ∪ {α}` with
`β ≤ α`: for every `m` there is a code of size `2m` in `ℝ^(m+2)`, so `liminf N_L(d) / d ≥ 2`.
These are elementary bounds. The exact rates, the upper bound `2p` with `p = ⌊α/β⌋ + 1` and the question when it is tight, which
the paper answers, are not proved here. A code of size `n` is a family of `n` vectors; as `1 ∉ L` they are distinct.
The parent statement only treated the single set `L = {1/3, -1/3}`.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2311_17734_c2

/-- `v` is a spherical `L`-code of size `n` in `ℝ^d`. -/
def IsCode (L : Set ℝ) {d n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ ∀ i j, i ≠ j → inner ℝ (v i) (v j) ∈ L

theorem main : ∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 →
    ((∀ (d n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)), IsCode {α} v → n ≤ d) ∧
      ∀ d : ℕ, 1 ≤ d → ∃ v : Fin d → EuclideanSpace ℝ (Fin d), IsCode {α} v) ∧
    (∀ (d n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)), IsCode (Set.Icc (-1) (-β)) v → ((n : ℝ) - 1) * β ≤ 1) ∧
    (β ≤ α → ∀ m : ℕ, ∃ v : Fin (2 * m) → EuclideanSpace ℝ (Fin (m + 2)), IsCode (Set.Icc (-1) (-β) ∪ {α}) v) := by sorry

end OMA.S_arxiv_2311_17734_c2
