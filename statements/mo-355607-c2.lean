-- corrects: mo-355607
import Mathlib

/-!
For the two minimizations of maxima in MathOverflow 355607, separate
concavity and stationary attainment suffice. The one-sided concavity
and uniqueness proposed in answer 355632 do not suffice, even for a
smooth payoff on the whole plane with every inner maximum attained.
-/
namespace OMA.S_mo_355607_c2

def Opt (f : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ x, ∃ y, ∀ z, f x z ≤ f x y) ∧
  (∀ y, f a y ≤ f a b) ∧ (∀ x, ∃ y, f a b ≤ f x y)

def Critical (f : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  HasDerivAt (fun x => f x b) 0 a ∧ HasDerivAt (f a) 0 b

theorem main :
    (∀ (f : ℝ → ℝ → ℝ) (a b c d : ℝ),
      (∀ x, ConcaveOn ℝ Set.univ (f x)) →
      (∀ y, ConcaveOn ℝ Set.univ (fun x => f x y)) →
      Opt f a b → Opt (Function.swap f) d c →
      Critical f a b → Critical f c d → f a b = f c d) ∧
    (∃ (f : ℝ → ℝ → ℝ) (a b c d : ℝ),
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ => f p.1 p.2) ∧
      (∀ x, ConcaveOn ℝ Set.univ (f x)) ∧
      (∀ y, ∃! x, HasDerivAt (f x) 0 y) ∧
      Opt f a b ∧ Opt (Function.swap f) d c ∧
      Critical f a b ∧ Critical f c d ∧ f a b < f c d) := by sorry

end OMA.S_mo_355607_c2
