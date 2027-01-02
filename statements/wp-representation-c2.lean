-- corrects: wp-representation
import Mathlib

/-!
# Do ⌊n/2⌋ copies of each letter represent every word-representable graph?

Source: Wikipedia, "Word-representable graph", section "Open problems": "Are there any graphs on n
vertices whose representation requires more than floor(n/2) copies of each letter?" The same
question is in S. Kitaev, arXiv:1705.05924, Section 9.

**What was wrong.** The earlier statement asked for one such graph on any number of vertices. Two
vertices without an edge need two copies (the word 0011), and ⌊2/2⌋ = 1, so the question was
answered by a case that it does not mean. Every graph on 2 or 3 vertices that is not complete does
the same.

**What changed.** The graphs have at least 4 vertices, so that ⌊n/2⌋ ≥ 2. The source does not print
this condition. The statement now says that no such graph exists, the direction that is conjectured.

Notes.
* Two letters x ≠ y alternate in a word if, after all other letters are deleted, no two consecutive
  letters are equal. A word represents G if every vertex occurs and x, y are adjacent exactly when
  they alternate. G is word-representable if such a word exists; then there is one in which every
  letter occurs equally often.
* Direction: O. Akgün, I. Gent, S. Kitaev and H. Zantema, J. Integer Seq. 22 (2019), Conjecture 7,
  say that a certain graph on 2n + 1 vertices, which needs n copies, has the highest number among
  all graphs on 2n + 1 vertices. Adding a vertex gives the same bound for an even number of
  vertices. A disproof would be a graph as in the question.
* Their computation finds no graph that needs more than 4 copies among those with at most 9
  vertices, and 3 copies are first needed for 6 vertices.
* Status: a preprint of December 2026 (doi:10.5281/zenodo.25112034) proves ⌊(7n + 2)/12⌋ copies
  for n ≥ 4 and leaves the question for ⌊n/2⌋ open. A written proof of ⌊n/2⌋ for every n ≥ 4 was
  also put on the web in December 2026. Its author says that it has had no independent review and
  no check in Lean, so the question is claimed, not settled.
-/

namespace OMA.S_wp_representation_c2

/-- `x` and `y` alternate in `w`: among the letters `x` and `y` of `w`, no two consecutive ones
are equal. -/
def Alternate {n : ℕ} (w : List (Fin n)) (x y : Fin n) : Prop :=
  (w.filter (fun z => z = x ∨ z = y)).IsChain (· ≠ ·)

/-- `w` represents `G` with exactly `k` copies of each letter. -/
def KRepresents {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (w : List (Fin n)) : Prop :=
  (∀ v, w.count v = k) ∧ ∀ x y, x ≠ y → (G.Adj x y ↔ Alternate w x y)

/-- Every word-representable graph on `n ≥ 4` vertices is represented by a word with the same
number `k ≤ ⌊n/2⌋` of copies of each letter. -/
theorem main :
    ∀ n : ℕ, 4 ≤ n → ∀ G : SimpleGraph (Fin n),
      (∃ k : ℕ, 1 ≤ k ∧ ∃ w : List (Fin n), KRepresents G k w) →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ n / 2 ∧ ∃ w : List (Fin n), KRepresents G k w := by
  sorry

end OMA.S_wp_representation_c2
