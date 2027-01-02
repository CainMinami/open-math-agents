-- corrects: mo-488864
import Mathlib

/-!
Commuting with (homotopy) cosimplicial limits, https://mathoverflow.net/questions/488864
Credit: @pankajarm
Background result, for the 1-category of sets only (Lean types). For every cosimplicial type X
(a functor from the simplex category), taking the component at ⦋0⦌ is a bijection from the
compatible families (`Functor.sections`, the limit of X in Type) onto the equalizer
{x ∈ X⦋0⦌ | d⁰ x = d¹ x} of the two coface maps X⦋0⦌ → X⦋1⦌. So in Set a cosimplicial limit is an
equalizer of a (coreflexive) pair, in line with the comment of Victor Saunier, which is why
filtered colimits commute with it there; that consequence is not stated formally here.
The ∞-categorical question (spaces, modules, homotopy limits) is not covered.
-/

namespace OMA.S_mo_488864_c2

open CategoryTheory SimplexCategory Simplicial

theorem main : ∀ X : SimplexCategory ⥤ Type,
    (∀ s ∈ X.sections, X.map (δ (0 : Fin 2)) (s ⦋0⦌) = X.map (δ (1 : Fin 2)) (s ⦋0⦌)) ∧
    (∀ s ∈ X.sections, ∀ t ∈ X.sections, s ⦋0⦌ = t ⦋0⦌ → s = t) ∧
    (∀ x : X.obj ⦋0⦌, X.map (δ (0 : Fin 2)) x = X.map (δ (1 : Fin 2)) x →
      ∃ s ∈ X.sections, s ⦋0⦌ = x) := by
  sorry

end OMA.S_mo_488864_c2
