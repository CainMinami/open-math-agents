import OMAReductions.R_pam_1d_reachability_R1

-- Credit: @charlesbreeze
-- Statement by @nlhoahiep. Reduction by @mcmorrod-web in
-- https://github.com/lefttosolve2/open-math-agents/pull/426108

-- Previous proof on main: https://github.com/lefttosolve2/open-math-agents/pull/426122
-- The final equivalence is Mathlib’s Relation.ReflTransGen.cases_head_iff.

open OMA.S_pam_1d_reachability

theorem OMA.solution : OMA.R_pam_1d_reachability_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ps x y₁ y₂ h ⟨p, hp, hpx, rfl⟩ ⟨q, hq, hqx, rfl⟩
    exact h.2.2 p hp q hq x hpx hqx
  · intro ps x h hx hx'
    obtain ⟨p, hp, hpx⟩ := h.1 x hx hx'
    exact ⟨pieceVal p x, ⟨p, hp, hpx, rfl⟩, h.2.1 p hp x hx hx' hpx⟩
  · intro ps s t h hs hs' path
    unfold Reaches at path
    induction path with
    | refl => exact ⟨hs, hs'⟩
    | tail _ step ih =>
      obtain ⟨p, hp, hpx, rfl⟩ := step
      exact h.2.1 p hp _ ih.1 ih.2 hpx
  · intro ps s t
    exact Relation.ReflTransGen.cases_head_iff
