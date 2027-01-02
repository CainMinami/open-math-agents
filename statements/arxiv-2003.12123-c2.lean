-- corrects: arxiv-2003.12123
import Mathlib

/-!
# P-Knuth moves swap the two local P-descent patterns

Source: https://arxiv.org/abs/2003.12123
Credit: @pankajarm; Dongkwan Kim and Pavlo Pylyavskyy, Definition 4.1 and Lemma 4.4(1) of the paper.

Background result, the local D graph axiom behind the conjectures. The three letters of a word at
positions `i-1, i, i+1` are a triple `(x, y, z)`; its P-descent pattern at `{i-1, i}` is
`(y ≺_P x, z ≺_P y)`. For any strict order `≺_P` on the letters for which the usual order is a
linearization, every P-Knuth move of Definition 4.1 (all four situations, both directions) changes
this pattern from `(true, false)` to `(false, true)` or back. Schur positivity of P-Knuth classes and
the column-reading expansion are not covered.
-/

namespace OMA.S_arxiv_2003_12123_c2

/-- `a ∼_P b`: incomparable for the strict order `lt`. -/
def Inc (lt : ℕ → ℕ → Prop) (a b : ℕ) : Prop := ¬ lt a b ∧ ¬ lt b a

/-- The unordered pair `{u, v}` is `{p, q}`. -/
def Pair (u v p q : ℕ × ℕ × ℕ) : Prop := (u = p ∧ v = q) ∨ (u = q ∧ v = p)

/-- A P-Knuth move (Definition 4.1) between the letter triples `u` and `v` at positions
`i-1, i, i+1`, for letters `a < b < c` with `a ←_P c`. -/
def Move (lt : ℕ → ℕ → Prop) (u v : ℕ × ℕ × ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧ lt a c ∧
    ((Inc lt a b ∧ Inc lt b c ∧ Pair u v (b, c, a) (c, a, b)) ∨
     (lt a b ∧ Inc lt b c ∧ (Pair u v (b, c, a) (b, a, c) ∨ Pair u v (c, b, a) (c, a, b))) ∨
     (Inc lt a b ∧ lt b c ∧ (Pair u v (b, c, a) (c, b, a) ∨ Pair u v (a, c, b) (c, a, b))) ∨
     (lt a b ∧ lt b c ∧ (Pair u v (b, c, a) (b, a, c) ∨ Pair u v (a, c, b) (c, a, b))))

theorem main : ∀ lt : ℕ → ℕ → Prop, (∀ x y, lt x y → x < y) →
    ∀ x y z x' y' z' : ℕ, Move lt (x, y, z) (x', y', z') →
      (lt y x ∧ ¬ lt z y ∧ ¬ lt y' x' ∧ lt z' y') ∨
      (¬ lt y x ∧ lt z y ∧ lt y' x' ∧ ¬ lt z' y') := by
  sorry

end OMA.S_arxiv_2003_12123_c2
