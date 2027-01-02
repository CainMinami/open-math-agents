import OMAStatements.S_fixed_angle_chain_flat_state_connected

-- Reduction fixed-angle-chain-flat-state-connected.R3 of Can every fixed-angle chain move between any two of its flat shapes?
-- Credit: @TheBeems
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_fixed_angle_chain_flat_state_connected_R3

open OMA.S_fixed_angle_chain_flat_state_connected

/-- A flat state can reach a state arbitrarily close to it whose unit edge
directions all have the same positive elevation relative to a plane. The
linear height is rescaled to give rise `l e` along edge `e`. A proposed
lift increases the elevation and adjusts the horizontal directions to
preserve the joint angles. The path must preserve self-avoidance. -/
def H1 : Prop :=
  ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), (∀ e, 0 < l e) →
    (∀ i, i + 1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    ∀ v, v ∈ configurations l a → IsFlat v →
      ∀ ε : ℝ, 0 < ε → ∃ w ∈ configurations l a,
        (∀ i, dist (w i) (v i) < ε) ∧
        (∃ f : E3 →ₗ[ℝ] ℝ, ∀ e : Fin m, f (w e.succ) - f (w e.castSucc) = l e) ∧
        JoinedIn (configurations l a) v w

/-- One positive radius per chain suffices for connecting equal-elevation
states near flat states. The two height functionals may be different.
The intervening motion lies in the full configuration space, so it can
vary elevations or change the signs of the projected turns. -/
def H2 : Prop :=
  ∀ (m : ℕ) (l : Fin m → ℝ) (a : ℕ → ℝ), (∀ e, 0 < l e) →
    (∀ i, i + 1 < m → 0 < a i ∧ a i ≤ Real.pi) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ v w, v ∈ configurations l a → w ∈ configurations l a →
      (∃ f : E3 →ₗ[ℝ] ℝ, ∀ e : Fin m, f (v e.succ) - f (v e.castSucc) = l e) →
      (∃ f : E3 →ₗ[ℝ] ℝ, ∀ e : Fin m, f (w e.succ) - f (w e.castSucc) = l e) →
      (∃ u ∈ configurations l a, IsFlat u ∧ ∀ i, dist (v i) (u i) < δ) →
      (∃ u ∈ configurations l a, IsFlat u ∧ ∀ i, dist (w i) (u i) < δ) →
      JoinedIn (configurations l a) v w

theorem main : H1 → H2 → type_of% @OMA.S_fixed_angle_chain_flat_state_connected.main := by
  intro h₁ h₂ m l a hl ha v w hv hw fv fw
  obtain ⟨δ, hδ, connect⟩ := h₂ m l a hl ha
  obtain ⟨v', hv', dv, mv, pv⟩ := h₁ m l a hl ha v hv fv δ hδ
  obtain ⟨w', hw', dw, mw, pw⟩ := h₁ m l a hl ha w hw fw δ hδ
  have middle := connect v' w' hv' hw' mv mw ⟨v, hv, fv, dv⟩ ⟨w, hw, fw, dw⟩
  exact pv.trans (middle.trans pw.symm)

end OMA.R_fixed_angle_chain_flat_state_connected_R3
