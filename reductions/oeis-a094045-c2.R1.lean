import OMAStatements.S_oeis_a094045_c2
import Mathlib

/-!
# Reduction R1 for oeis-a094045-c2

Credit: @svengeboers

Separates the elementary exclusion of `2` and `5` from `Set.range a` (`H1`) from the
existence and surjectivity of `a` onto `{x > 0 | x ≠ 2 ∧ x ≠ 5}` (`H2`).
-/

namespace OMA.R_oeis_a094045_c2_R1

open OMA.S_oeis_a094045_c2

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 → (∀ n, IsLeast {x | Eligible a n x} (a (n + 1))) →
    2 ∉ Set.range a ∧ 5 ∉ Set.range a

def H2 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧ (∀ n, IsLeast {x | Eligible a n x} (a (n + 1))) ∧
    ∀ x : ℕ, 0 < x → x ≠ 2 → x ≠ 5 → x ∈ Set.range a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094045_c2.main := by
  intro h1 h2
  rcases h2 with ⟨a, h0, hmin, hsurj⟩
  have ⟨h2not, h5not⟩ := h1 a h0 hmin
  refine ⟨a, h0, hmin, fun x hx => ?_⟩
  constructor
  · intro hmem
    exact ⟨fun h => h2not (h ▸ hmem), fun h => h5not (h ▸ hmem)⟩
  · rintro ⟨hx2, hx5⟩
    exact hsurj x hx hx2 hx5

end OMA.R_oeis_a094045_c2_R1
