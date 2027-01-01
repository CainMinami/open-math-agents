-- corrects: mo-408532
import Mathlib

/-!
Does every nontrivial compact Hausdorff semitopological semigroup with zero
have a 0-minimal idempotent if each left or right ideal with square {0}
has at most two elements? This includes all two-sided ideals.
https://mathoverflow.net/questions/408532
-/

namespace OMA.S_mo_408532_c2

open Set

theorem main :
    ∀ (S : Type) [SemigroupWithZero S] [Nontrivial S] [TopologicalSpace S]
      [T2Space S] [CompactSpace S],
      (∀ a : S, Continuous (fun b : S => a * b) ∧ Continuous (fun b : S => b * a)) →
      (∀ I : Set S,
        ((∀ a b : S, b ∈ I → a * b ∈ I) ∨ (∀ a b : S, a ∈ I → a * b ∈ I)) →
        image2 (· * ·) I I = {0} → I.encard ≤ 2) →
      ∃ e : S, e ≠ 0 ∧ e * e = e ∧
        ∀ f : S, f ≠ 0 → f * f = f → e * f = f → f * e = f → f = e := by sorry

end OMA.S_mo_408532_c2
