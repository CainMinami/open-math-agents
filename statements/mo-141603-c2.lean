-- corrects: mo-141603
import Mathlib

/-!
elementary proof for existence of point with minimal period 2 for entire function,
https://mathoverflow.net/questions/141603
Credit: @pankajarm
This is a partial answer, without Nevanlinna theory. For entire `f : ℂ → ℂ` it proves:
(1) Fatou's theorem: if `f` is not of the form `a z + b`, then `f ∘ f` has a fixed point;
(2) if `f` has no fixed point and is not a translation, then `f` has a point of minimal period 2.
So the asked statement is settled for transcendental entire functions without fixed points; the case of a transcendental
`f` with fixed points is not covered by (2). The argument is Fatou's reduction to Picard's little theorem, which Adam
Epstein's comment asks about; the proof file also derives Picard's theorem from a Bloch-Landau covering lemma.
-/

namespace OMA.S_mo_141603_c2

theorem main :
    (∀ f : ℂ → ℂ, Differentiable ℂ f → (¬ ∃ a b : ℂ, ∀ z, f z = a * z + b) →
      ∃ z, f (f z) = z) ∧
    (∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ z, f z ≠ z) → (¬ ∃ b : ℂ, ∀ z, f z = z + b) →
      ∃ z, Function.minimalPeriod f z = 2) := by sorry

end OMA.S_mo_141603_c2
