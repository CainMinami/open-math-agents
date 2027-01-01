-- corrects: mo-437709
import Mathlib

/-!
For every union-closed family of at least eight nonempty sets, at least
193/288 of the unordered pairs intersect. Counting both orientations doubles
both counts. This gives a uniform improvement over 2/3 for large families
in MathOverflow question 437709.
-/
namespace OMA.S_mo_437709_c2
open Classical in

theorem main : ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∅ ∉ F → 8 ≤ F.card →
    193 * F.offDiag.card ≤
      288 * (F.offDiag.filter (fun p => (p.1 ∩ p.2).Nonempty)).card := by
  sorry

end OMA.S_mo_437709_c2
