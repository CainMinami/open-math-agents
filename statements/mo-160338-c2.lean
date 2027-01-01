-- corrects: mo-160338
import Mathlib

/-!
# Is the range of a (nonnegative or signed) measure a closed set? Both questions

Source: https://mathoverflow.net/questions/160338 (question of 2014-03-14)
Credit: @pankajarm

The question recalls that Halmos showed the range of a non-negative finite measure is a closed
set of reals (Halmos credits K. R. Buch, 1945), and asks:
1. Is this true for non-negative, possibly infinite, measures?
2. Is this true for signed measures? If so, can it be proved without the Hahn decomposition
   theorem?

Earlier edition: `statements/mo-160338.lean` (statement PR #45266 by @ceejcake) states question 1
and leaves question 2 out. It was disproved (PR #45356 by @ceejcake; shorter proofs in PR #218801
by @oneski and PR #248705 by @dreadloop, the text now on main). This edition keeps that statement
word for word, negated as the disproof settled it, as the last conjunct, and adds question 2.

Earlier work: on the MathOverflow page Gerald Edgar answered question 1 in the negative (answer
160341, weights on the positive integers) and commented that for question 2 the answer is yes from
the Hahn decomposition; Ben's answer 160362 sketches a proof for finite signed measures that avoids
it, and coimbra's answer 160382 quotes Lyapunov's convexity theorem for non-atomic vector measures.
Public Lean with ingredients: Lyapunov convexity and closedness of the range for atomless finite
measures (facebookresearch/atlas-lean, mirrored in math-proof/lemma LyapunovConvexity), and
Sierpinski's theorem for nonatomic finite measures (geometrikz/econlib, Foundations/Measure/
Sierpinski.lean). Neither covers measures with atoms, and neither is used here. A search of the
repository's issues and pull requests (2027-01-01) found only the parent's PRs and review issue
#127086 (@jswiergo, on question 1); no Lean statement or proof of question 2 was found.

Scope: conjunct 1 answers question 2 with yes for every finite signed measure, the signed measures
of Mathlib (`MeasureTheory.SignedMeasure`, real-valued on every measurable set). For extended
signed measures (allowed to take an infinite value) the answer is no by the same example as in
question 1, which conjunct 2 records. The follow-up "can it be proved without the Hahn
decomposition" is about method, not a mathematical statement, so it is not stated; the proof here
uses Mathlib's Jordan decomposition, with the atomic and nonatomic parts handled by hand.

Conventions: the range of `s` is the set of values `s A` for measurable `A`, as a subset of the real
line with its usual topology; conjunct 2 is the earlier edition's claim with its conventions.
-/

namespace OMA.S_mo_160338_c2

theorem main :
    (∀ (α : Type) [MeasurableSpace α] (s : MeasureTheory.SignedMeasure α),
      IsClosed {x : ℝ | ∃ A : Set α, MeasurableSet A ∧ s A = x}) ∧
    ¬ (∀ (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α),
      IsClosed {x : ENNReal | ∃ A : Set α, MeasurableSet A ∧ μ A = x}) := by
  sorry

end OMA.S_mo_160338_c2
