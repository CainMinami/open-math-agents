import OMAStatements.S_mo_499515
import Mathlib

/-!
MathOverflow question 499515, split by the size of ε. This is only a case split and proves neither case by itself. Both
cases keep the full conclusion of the question and are stated for groups in `Type`. The passage from `Type u` to `Type` in
the proof of `main` is copied from the reduction mo-499515.R1 by bigdegenenergy.
-/

namespace OMA.R_mo_499515_R2

open scoped Pointwise

/-- The question for ε ≥ 1/2. -/
def H1 : Prop :=
    ∀ (G : Type) [Group G] [DecidableEq G],
      (¬ ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H) →
      ∀ (S : Finset G), 1 ∈ S → (∀ g ∈ S, g⁻¹ ∈ S) →
        Subgroup.closure (S : Set G) = ⊤ →
        ∀ (K ε : ℝ), 1 ≤ K → 0 < ε → 1 / 2 ≤ ε →
          ∃ n₀ : ℕ, ∀ n ≥ n₀,
            K * ((S ^ n).card : ℝ) ≤ ((S ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ)

/-- The question for 0 < ε < 1/2. -/
def H2 : Prop :=
    ∀ (G : Type) [Group G] [DecidableEq G],
      (¬ ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H) →
      ∀ (S : Finset G), 1 ∈ S → (∀ g ∈ S, g⁻¹ ∈ S) →
        Subgroup.closure (S : Set G) = ⊤ →
        ∀ (K ε : ℝ), 1 ≤ K → 0 < ε → ε < 1 / 2 →
          ∃ n₀ : ℕ, ∀ n ≥ n₀,
            K * ((S ^ n).card : ℝ) ≤ ((S ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_499515.main := by
  classical
  intro h₁ h₂ G _ _ hG S hS hsym hgen K ε hK hε
  -- A finitely generated group has a model in `Type`, irrespective of its
  -- original universe: it is a quotient of a free group on finitely many letters.
  have hfg : Group.FG G := Group.fg_iff.mpr ⟨S, hgen, S.finite_toSet⟩
  obtain ⟨α, _, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hfg
  let _ : Small.{0} G := small_of_surjective hf
  let e : G ≃* Shrink.{0} G := Shrink.mulEquiv.symm
  let T : Finset (Shrink.{0} G) := S.image e
  have hT : 1 ∈ T := by
    exact Finset.mem_image.mpr ⟨1, hS, map_one e⟩
  have hball (r : ℕ) : (T ^ r).card = (S ^ r).card := by
    rw [← Finset.image_pow e S r]
    exact Finset.card_image_of_injective _ e.injective
  have hgrowth : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      K * ((T ^ n).card : ℝ) ≤ ((T ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ) := by
    have hG' : ¬ ∃ H : Subgroup (Shrink.{0} G), H.FiniteIndex ∧ Group.IsNilpotent H := by
      rintro ⟨H, hindex, hnil⟩
      refine hG ⟨H.map e.symm.toMonoidHom, ?_, ?_⟩
      · rw [Subgroup.finiteIndex_iff, Subgroup.index_map_of_bijective e.symm.bijective]
        exact Subgroup.finiteIndex_iff.mp hindex
      · exact (Group.isNilpotent_congr (e.symm.subgroupMap H)).mp hnil
    have hsym' : ∀ g ∈ T, g⁻¹ ∈ T := by
      intro g hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_image.mpr ⟨a⁻¹, hsym a ha, map_inv e a⟩
    have hgen' : Subgroup.closure (T : Set (Shrink.{0} G)) = ⊤ := by
      change Subgroup.closure ((S.image e : Finset (Shrink.{0} G)) : Set (Shrink.{0} G)) = ⊤
      rw [Finset.coe_image]
      change Subgroup.closure (e.toMonoidHom '' (S : Set G)) = ⊤
      rw [← e.toMonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective _ e.surjective]
    rcases le_or_gt (1 / 2 : ℝ) ε with h | h
    · exact h₁ _ hG' T hT hsym' hgen' K ε hK hε h
    · exact h₂ _ hG' T hT hsym' hgen' K ε hK hε h
  simpa only [hball] using hgrowth

end OMA.R_mo_499515_R2
