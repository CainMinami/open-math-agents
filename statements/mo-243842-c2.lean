-- corrects: mo-243842
import Mathlib

/-!
# Reversing the arrows — dual theorems

https://mathoverflow.net/questions/243842

Two further examples answering the false-dual alternative of the question.
In sets every epimorphism splits, but some monomorphism does not split.
In abelian groups ℤ is a generator but is not a cogenerator.

We spell out epi and mono by cancellation, and generator and cogenerator
by separation of parallel arrows. In each pair the second clause negates
the result of reversing every arrow and the order of composition in the first.
-/

namespace OMA.S_mo_243842_c2

theorem main :
    ((∀ (X Y : Type) (f : X → Y),
        (∀ (Z : Type) (g h : Y → Z), g ∘ f = h ∘ f → g = h) →
        ∃ s : Y → X, f ∘ s = id) ∧
      ¬ (∀ (X Y : Type) (f : Y → X),
        (∀ (Z : Type) (g h : Z → Y), f ∘ g = f ∘ h → g = h) →
        ∃ s : X → Y, s ∘ f = id)) ∧
    ((∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (g h : A →+ B),
        (∀ u : ℤ →+ A, g.comp u = h.comp u) → g = h) ∧
      ¬ (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (g h : B →+ A),
        (∀ u : A →+ ℤ, u.comp g = u.comp h) → g = h)) := by sorry

end OMA.S_mo_243842_c2
