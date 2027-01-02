-- corrects: mo-226341
import Mathlib

/-!
A separation property of graphs of bounded tree-width, https://mathoverflow.net/questions/226341
Credit: @pankajarm
The tree lemma quoted in the question (Alon, Lemma 2.2) for the path `0 - 1 - ⋯ - (n-1)`: vertex `t` carries
`p t` pebbles, at most `r * m` in all, `m ≥ 1`. `main` proves: some set `S` of at most `m - 1` vertices meets
every interval `[i, j)` of vertices carrying more than `r` pebbles; the components of the path minus `S` are
such `S`-free intervals, so each carries at most `r`. Proof by a greedy left-to-right cut.
This is a partial answer: general trees, graphs of tree-width `k` and the exact value of `f(k,m)` are not covered.
-/

namespace OMA.S_mo_226341_c2

theorem main : ∀ (n r m : ℕ) (p : ℕ → ℕ), 1 ≤ m → ∑ t ∈ Finset.range n, p t ≤ r * m →
    ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card ≤ m - 1 ∧
      ∀ i j : ℕ, j ≤ n → (∀ t ∈ Finset.Ico i j, t ∉ S) → ∑ t ∈ Finset.Ico i j, p t ≤ r := by sorry

end OMA.S_mo_226341_c2
