import OMAReductions.R_pam_1d_reachability_R1
import Mathlib

open OMA.S_pam_1d_reachability
open OMA.R_pam_1d_reachability_R1

theorem OMA.solution : OMA.R_pam_1d_reachability_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ps x y₁ y₂ hps ⟨p, hp, hxp, hy₁⟩ ⟨q, hq, hxq, hy₂⟩
    rw [hy₁, hy₂]
    exact hps.2.2 p hp q hq x hxp hxq
  · intro ps x hps hx0 hx1
    obtain ⟨p, hp, hxp⟩ := hps.1 x hx0 hx1
    obtain ⟨hy0, hy1⟩ := hps.2.1 p hp x hx0 hx1 hxp
    exact ⟨pieceVal p x, ⟨p, hp, hxp, rfl⟩, hy0, hy1⟩
  · intro ps s t hps hs0 hs1 hreach
    induction hreach with
    | refl => exact ⟨hs0, hs1⟩
    | tail _ hstep ih =>
      obtain ⟨p, hp, hxp, rfl⟩ := hstep
      exact hps.2.1 p hp _ ih.1 ih.2 hxp
  · intro ps s t
    constructor
    · intro h
      cases h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inl rfl
      | head hstep _ _ => exact Or.inr ⟨_, hstep, by assumption⟩
    · rintro (rfl | ⟨u, hstep, hrest⟩)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head hstep hrest
