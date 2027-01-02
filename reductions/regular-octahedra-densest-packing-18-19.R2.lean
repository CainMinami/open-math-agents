import OMAStatements.S_regular_octahedra_densest_packing_18_19

-- Reduction regular-octahedra-densest-packing-18-19.R2 of Is 18/19 the greatest density of packed regular octahedra?
-- Credit: @TheBeems

namespace OMA.R_regular_octahedra_densest_packing_18_19_R2

open OMA.S_regular_octahedra_densest_packing_18_19 MeasureTheory
open scoped ENNReal

/-- A finite packing inside a translated axis-parallel cube of side `L`
covers at most `18/19` of the cube volume `L^3`. -/
def H1 : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (u : E3) (G : Set (E3 ≃ᵢ E3)),
    G.Finite → IsPacking G →
    (∀ f ∈ G, ∀ x ∈ f '' octahedron, ∀ i : Fin 3, u i ≤ x i ∧ x i ≤ u i + L) →
    volume (⋃ f ∈ G, f '' octahedron) ≤ ENNReal.ofReal ((18 / 19 : ℝ) * L ^ 3)

/-- A density threshold strictly below the global density is witnessed at
arbitrarily large scales `L` by finite subpackings. The threshold is measured
against `L^3`, while the containing cube can have side `L + 4`. This fixed
slack allows an extension by one octahedron diameter on each side. -/
def H2 : Prop :=
  ∀ (F : Set (E3 ≃ᵢ E3)), IsPacking F → ∀ (c : ℝ), 0 ≤ c →
    ENNReal.ofReal c < density (⋃ f ∈ F, f '' octahedron) → ∀ M : ℝ,
    ∃ L : ℝ, 0 < L ∧ M ≤ L ∧ ∃ (u : E3) (G : Set (E3 ≃ᵢ E3)),
      G ⊆ F ∧ G.Finite ∧
      (∀ f ∈ G, ∀ x ∈ f '' octahedron, ∀ i : Fin 3,
        u i ≤ x i ∧ x i ≤ u i + (L + 4)) ∧
      ENNReal.ofReal (c * L ^ 3) < volume (⋃ f ∈ G, f '' octahedron)

theorem main : H1 → H2 → type_of% @OMA.S_regular_octahedra_densest_packing_18_19.main := by
  intro h₁ h₂ F hF
  by_contra h
  obtain ⟨C, hC, hD⟩ := exists_between (lt_of_not_ge h)
  let c := C.toReal
  have hc : ENNReal.ofReal c = C := ENNReal.ofReal_toReal (ne_top_of_lt hD)
  have hcr : (18 / 19 : ℝ) < c := by
    by_contra! hle
    have hle' := ENNReal.ofReal_le_ofReal hle
    rw [hc] at hle'
    exact (not_le_of_gt hC) hle'
  let M := max (1 : ℝ) (124 / (c - 18 / 19))
  obtain ⟨L, hL, hM, u, G, hsub, hfinite, hbox, hvol⟩ :=
    h₂ F hF c ENNReal.toReal_nonneg (hc.symm ▸ hD) M
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hM
  have hLq : 124 / (c - 18 / 19) ≤ L := (le_max_right _ _).trans hM
  have hmargin : 124 ≤ (c - 18 / 19) * L := by
    simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr hcr)).mp hLq
  have hLsq : L ≤ L ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL1) hL.le]
  have hOneSq : 1 ≤ L ^ 2 := hL1.trans hLsq
  have hpoly : (L + 4) ^ 3 ≤ L ^ 3 + 124 * L ^ 2 := by
    nlinarith only [hLsq, hOneSq]
  have hscaled := mul_le_mul_of_nonneg_right hmargin (sq_nonneg L)
  have hbound : (18 / 19 : ℝ) * (L + 4) ^ 3 ≤ c * L ^ 3 := by
    calc
      _ ≤ (18 / 19 : ℝ) * (L ^ 3 + 124 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hpoly (by norm_num)
      _ ≤ (18 / 19 : ℝ) * L ^ 3 + 124 * L ^ 2 := by nlinarith only [sq_nonneg L]
      _ ≤ _ := by nlinarith only [hscaled]
  have hG : IsPacking G := fun f hf g hg hfg => hF f (hsub hf) g (hsub hg) hfg
  have hupper := h₁ (L + 4) (by linarith) u G hfinite hG hbox
  exact (not_lt_of_ge (hupper.trans (ENNReal.ofReal_le_ofReal hbound))) hvol

end OMA.R_regular_octahedra_densest_packing_18_19_R2
