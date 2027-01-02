import OMAStatements.S_mo_156344

-- Reduction mo-156344.R1 of Blocking light with mirrored convex objects
-- Credit: @adavidzh

namespace OMA.R_mo_156344_R1
open OMA.S_mo_156344
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (mirror : Fin n → Set Plane), (∀ i, IsCompact (mirror i) ∧ Convex ℝ (mirror i) ∧
        (interior (mirror i)).Nonempty ∧ HasSmoothBoundary (mirror i) ∧
        0 ∉ mirror i) ∧
      (∀ i j, i ≠ j → Disjoint (mirror i) (mirror j)) ∧
      ∀ v : Plane, ‖v‖ = 1 → IsTrapped mirror v

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (mirror : Fin n → Set Plane), (∀ i, IsCompact (mirror i) ∧ Convex ℝ (mirror i) ∧
        (interior (mirror i)).Nonempty ∧ HasSmoothBoundary (mirror i) ∧
        0 ∉ mirror i) ∧
      (∀ i j, i ≠ j → Disjoint (mirror i) (mirror j)) ∧
      ∀ v : Plane, ‖v‖ = 1 → IsTrapped mirror v

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_156344.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_156344_R1
