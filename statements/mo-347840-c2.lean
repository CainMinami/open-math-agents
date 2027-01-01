-- corrects: mo-347840
import Mathlib

/-!
# When is the exponential of a map proper?

Tim Campion, https://mathoverflow.net/questions/347840

We give a sufficient class for the compact-open exponentials of locally compact
Hausdorff spaces. Every quotient map works, even without a continuous section
or compact fibers. The first conjunct ensures that this class contains a
noninjective map between the nondiscrete Euclidean plane and line.
Properness means compact preimages of compact sets, as specified by the author.
-/

namespace OMA.S_mo_347840_c2

theorem main :
    (∃ f : C(ℝ × ℝ, ℝ), Topology.IsQuotientMap f ∧ ¬ Function.Injective f) ∧
    (∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
      [LocallyCompactSpace A] [T2Space A] [LocallyCompactSpace B] [T2Space B]
      (f : C(A, B)), Topology.IsQuotientMap f →
      ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (K : Set C(A, X)), IsCompact K →
          IsCompact ((fun g : C(B, X) => g.comp f) ⁻¹' K)) := by
  sorry

end OMA.S_mo_347840_c2
