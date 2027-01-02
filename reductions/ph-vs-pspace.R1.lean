import OMAStatements.S_ph_vs_pspace
import Mathlib

/-!
# Encoding laws, polynomial bounds, and hierarchy inclusions for `ph-vs-pspace`

Reduction `ph-vs-pspace.R1` of `OMA.S_ph_vs_pspace.main`.
- `H1`: injectivity and exact length formula for `encodePair`, polynomial growth bound
  `p.eval n ≤ c * (n + 1) ^ k`, inclusion `InP L → InPH L`, and the level-by-level unpacking
  `InPH L ↔ ∃ k, InSigmaP k L`.
- `H2`: the open `PH ⊊ PSPACE` separation explicitly recording `¬ InP L` and
  `∀ k, ¬ InSigmaP k L`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_ph_vs_pspace_R1

open OMA.S_ph_vs_pspace

/-- Structural properties of `encodePair`, polynomial growth, and `P ⊆ PH`. -/
def H1 : Prop :=
  (∀ x₁ w₁ x₂ w₂ : List Bool, encodePair x₁ w₁ = encodePair x₂ w₂ → x₁ = x₂ ∧ w₁ = w₂) ∧
  (∀ x w : List Bool, (encodePair x w).length = 2 * x.length + 2 + w.length) ∧
  (∀ p : Polynomial ℕ, ∃ c k : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n + 1) ^ k) ∧
  (∀ L : List Bool → Prop, InP L → InPH L)

/-- Open `PH ⊊ PSPACE` separation stated level-by-level and excluding `P`. -/
def H2 : Prop :=
  ∃ L : List Bool → Prop, InPSPACE L ∧ ¬ InP L ∧ ∀ k : ℕ, ¬ InSigmaP k L

theorem main : H1 → H2 → type_of% @OMA.S_ph_vs_pspace.main := by
  intro _ h2
  obtain ⟨L, hps, _, hall⟩ := h2
  exact ⟨L, hps, fun ⟨k, hk⟩ => hall k hk⟩

theorem necessary (h1 : H1) (h : type_of% @OMA.S_ph_vs_pspace.main) : H2 := by
  obtain ⟨L, hps, hnph⟩ := h
  exact ⟨L, hps, fun hp => hnph (h1.2.2.2 L hp), fun k hk => hnph ⟨k, hk⟩⟩

end OMA.R_ph_vs_pspace_R1
