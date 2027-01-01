-- corrects: mo-44926
import Mathlib

/-!
https://mathoverflow.net/questions/44926

The printed normalization forces d = n for nonempty row sets. The second
conjunct answers the author's algorithmic question: can the process ever
stop early? With n unimodular entries per row the squared row norm is n.
-/

open scoped Matrix
namespace OMA.S_mo_44926_c2

theorem main :
    (∀ (n d : ℕ) (F : Matrix (Fin d) (Fin n) ℂ), 0 < d →
      (∀ i j, ‖F i j‖ = 1) → F * Fᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) →
      d = n) ∧
    (∃ (n d : ℕ) (F : Matrix (Fin d) (Fin n) ℂ), 5 < n ∧ 0 < d ∧ d < n ∧
      (∀ i j, ‖F i j‖ = 1) ∧ F * Fᴴ = (n : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      ¬ ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧ F.mulVec (star x) = 0) := by
  sorry

end OMA.S_mo_44926_c2
