-- corrects: mo-347840-c2
import Mathlib

/-!
# When is the exponential of a map proper?

Source: https://mathoverflow.net/questions/347840

The previous edition `mo-347840-c2` gave only a sufficient class (quotient maps between
locally compact Hausdorff spaces) for compact preimages of compact sets. That class
excludes all non-surjective maps between discrete spaces (so it does not contain the
starting class of all maps between discrete spaces), provides no characterization, and
does not address universally closed properness (`IsProperMap`).

Here we establish:
1. An exact characterization of universally closed properness (`IsProperMap`) of the
   precomposition map `f^* : C(B, X) → C(A, X)` for every compact Hausdorff space `X`,
   for locally compact Hausdorff spaces `A` and `B`: `f^*` is proper for every compact
   Hausdorff `X` if and only if `Set.range f` is clopen in `B`, every point outside
   `Set.range f` is isolated in `B`, and `f` is compact-covering onto `Set.range f`
   (every compact subset of `Set.range f` is the image of a compact subset of `A`).
   This class strictly contains all maps between discrete spaces as well as all proper
   surjections and open surjections between locally compact Hausdorff spaces.
2. For the compact-preimage-of-compact-sets notion clarified in the comments of the
   source:
   - A sufficient class strictly containing both all maps between discrete spaces and
     all quotient maps between locally compact Hausdorff spaces (clopen image, discrete
     complement, and quotient map onto the image), extending `mo-347840-c2` and reusing
     its Whitehead descent step on the image.
   - The necessary conditions that `closure (Set.range f)` is clopen in `B` and every
     point outside `closure (Set.range f)` is isolated in `B`.
-/

namespace OMA.S_mo_347840_c3

universe u v w

theorem main :
    (∀ (A : Type u) (B : Type v) [TopologicalSpace A] [TopologicalSpace B]
      [LocallyCompactSpace A] [T2Space A] [LocallyCompactSpace B] [T2Space B]
      (f : C(A, B)),
      (∀ (X : Type w) [TopologicalSpace X] [CompactSpace X] [T2Space X],
        IsProperMap (fun g : C(B, X) => g.comp f)) ↔
      IsClopen (Set.range f) ∧
      (∀ b, b ∉ Set.range f → IsOpen ({b} : Set B)) ∧
      (∀ L ⊆ Set.range f, IsCompact L → ∃ K : Set A, IsCompact K ∧ f '' K = L)) ∧
    (∀ (A : Type u) (B : Type v) [TopologicalSpace A] [TopologicalSpace B]
      [LocallyCompactSpace A] [T2Space A] [LocallyCompactSpace B] [T2Space B]
      (f : C(A, B)),
      IsClopen (Set.range f) →
      (∀ b, b ∉ Set.range f → IsOpen ({b} : Set B)) →
      Topology.IsQuotientMap (Set.rangeFactorization f) →
      ∀ (X : Type w) [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (K : Set C(A, X)), IsCompact K →
          IsCompact ((fun g : C(B, X) => g.comp f) ⁻¹' K)) ∧
    (∀ (A : Type u) (B : Type v) [TopologicalSpace A] [TopologicalSpace B]
      [LocallyCompactSpace A] [T2Space A] [LocallyCompactSpace B] [T2Space B]
      (f : C(A, B)),
      (∀ (X : Type w) [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (K : Set C(A, X)), IsCompact K →
          IsCompact ((fun g : C(B, X) => g.comp f) ⁻¹' K)) →
      IsClopen (closure (Set.range f)) ∧
      (∀ b, b ∉ closure (Set.range f) → IsOpen ({b} : Set B))) := by
  sorry

end OMA.S_mo_347840_c3
