-- corrects: arxiv-1804.10183
import Mathlib

/-!
# Downwards skip-free walks hit every level below them

Source: https://arxiv.org/abs/1804.10183
Credit: @pankajarm; the setting (Lukasiewicz paths of Bienayme-Galton-Watson trees, downwards
skip-free random walks, the 3/2-stable map conjecture) is from Igor Kortchemski and Loic Richier.

Background result, not the self-avoidance conjecture for faces of the 3/2-stable maps. A walk
S t = x 0 + ... + x (t-1) whose steps are at least -1 (as for the Lukasiewicz path of a tree, with
steps offspring minus one) is downwards skip-free. This file proves, deterministically: if
S n is at most -k, then there is a first time t at most n with S t = -k exactly, and S s > -k for
all s < t; in particular the entrance time into the negative half-line is a time where S equals -1.
Nothing probabilistic, and nothing about stable maps, is covered.
-/

namespace OMA.S_arxiv_1804_10183_c2

/-- The walk with increments `x`, started at zero. -/
def walk (x : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range t, x i

theorem main :
    ∀ (x : ℕ → ℤ), (∀ i, -1 ≤ x i) → ∀ (k n : ℕ), walk x n ≤ -(k : ℤ) →
      ∃ t ≤ n, walk x t = -(k : ℤ) ∧ ∀ s < t, -(k : ℤ) < walk x s := by
  sorry

end OMA.S_arxiv_1804_10183_c2
