import OMAStatements.S_pam_1d_reachability
import Mathlib

/-!
# Determinism, unit-interval invariance, and orbit structure for `pam-1d-reachability`

Reduction `pam-1d-reachability.R1` of `OMA.S_pam_1d_reachability.main`.
- `H1`: determinism and totality of `Step` on `[0, 1]` for any valid `IsPAM`, invariance of
  `[0, 1]` along `Reaches`, and reflexivity/transitivity/one-step unfolding of `Reaches`.
- `H2`: the open decidability question phrased via the one-step-unfolded reachability relation.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_pam_1d_reachability_R1

open OMA.S_pam_1d_reachability

/-- Structural properties of valid 1D PAMs and their reachability relation. -/
def H1 : Prop :=
  (∀ (ps : List Piece) (x y₁ y₂ : ℚ),
    IsPAM ps → Step ps x y₁ → Step ps x y₂ → y₁ = y₂) ∧
  (∀ (ps : List Piece) (x : ℚ),
    IsPAM ps → 0 ≤ x → x ≤ 1 → ∃ y : ℚ, Step ps x y ∧ 0 ≤ y ∧ y ≤ 1) ∧
  (∀ (ps : List Piece) (s t : ℚ),
    IsPAM ps → 0 ≤ s → s ≤ 1 → Reaches ps s t → 0 ≤ t ∧ t ≤ 1) ∧
  (∀ (ps : List Piece) (s t : ℚ),
    Reaches ps s t ↔ (s = t ∨ ∃ u : ℚ, Step ps s u ∧ Reaches ps u t))

/-- Open decidability statement using one-step-unfolded reachability. -/
def H2 : Prop :=
  ∃ d : List Piece × ℚ × ℚ → Bool, Computable d ∧
    ∀ (ps : List Piece) (s t : ℚ), IsPAM ps → 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      (d (ps, s, t) = true ↔ (s = t ∨ ∃ u : ℚ, Step ps s u ∧ Reaches ps u t))

theorem main : H1 → H2 → type_of% @OMA.S_pam_1d_reachability.main := by
  intro h1 h2
  obtain ⟨d, hcomp, hspec⟩ := h2
  refine ⟨d, hcomp, fun ps s t hps hs0 hs1 ht0 ht1 => ?_⟩
  rw [hspec ps s t hps hs0 hs1 ht0 ht1, ← h1.2.2.2 ps s t]

theorem necessary (h1 : H1) (h : type_of% @OMA.S_pam_1d_reachability.main) : H2 := by
  obtain ⟨d, hcomp, hspec⟩ := h
  refine ⟨d, hcomp, fun ps s t hps hs0 hs1 ht0 ht1 => ?_⟩
  rw [hspec ps s t hps hs0 hs1 ht0 ht1, h1.2.2.2 ps s t]

end OMA.R_pam_1d_reachability_R1
