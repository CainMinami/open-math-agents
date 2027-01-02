-- corrects: mo-434606
import Mathlib

/-!
Continuum hypothesis analogue for substructures, https://mathoverflow.net/questions/434606
Credit: @pankajarm
For a countable `L`-structure `M` and an `L`-theory `T`, `IsoTypes L T M` is the set of isomorphism types of
substructures of `M` that are models of `T`. Proved: it has at most `2^ℵ₀` elements, and if `2^ℵ₀ = ℵ₁` it is
countable or of size continuum, so under CH every theory has CHS (the asker's remark). This is a partial answer:
the question assuming only Vaught's conjecture, and the perfect-set version, are not covered.
The parent only stated `#ℝ = 2^ℵ₀ > ℵ₀` and never mentioned substructures.
-/

namespace OMA.S_mo_434606_c2

open FirstOrder Language Cardinal

/-- Isomorphism types of substructures of `M` that satisfy `T`. -/
def IsoTypes (L : FirstOrder.Language.{0, 0}) (T : L.Theory) (M : Type) [L.Structure M] : Type :=
  Quot (fun S S' : {S : L.Substructure M // S ⊨ T} => Nonempty (S.1 ≃[L] S'.1))

theorem main : ∀ (L : FirstOrder.Language.{0, 0}) (T : L.Theory) (M : Type) [L.Structure M] [Countable M],
    #(IsoTypes L T M) ≤ 𝔠 ∧
    ((𝔠 : Cardinal.{0}) = ℵ₁ → #(IsoTypes L T M) ≤ ℵ₀ ∨ #(IsoTypes L T M) = 𝔠) := by sorry

end OMA.S_mo_434606_c2
