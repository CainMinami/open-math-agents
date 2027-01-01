import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H3.R1.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H3.R1.H2
-- Credit: @vince-gonzalez

/-!
# The stress tensor from local conservation and an approximate charge

The step asks for a stress tensor whose Ward identity holds exactly for every window around every
configuration of fields. This split asks for a local equation and for approximate charges.

H1 (open): there is a hierarchy with a symmetric stress tensor in its fields of dimension 4, with the unit
field and the trace of the problem, such that
* its divergence vanishes at each point away from the other fields;
* in each nonempty open set of configurations, and for each ε > 0, there are one configuration and one
  window for which the flux through the edge of the window is the derivative of the correlation up to ε.

H2: this gives the Ward identity for all windows and all configurations, with the integrability.
By local conservation the flux does not depend on the window. The flux through a fixed window is continuous
in the configuration, and so is the derivative of the correlation. So errors that are small on a dense
set are zero.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory

/-- There is a hierarchy with a locally conserved stress tensor whose charge is approximately right on a
dense set of configurations. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      ∃ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4) (traceMean : ℂ),
        (∀ a b, stress a b = stress b a) ∧
        (∀ f : YangMills.TestFunction,
          T.theory.fields.field (T.toLabel 4 unit) f = (∫ x : Spacetime, f x) • LinearMap.id) ∧
        (∑ a : Axis, stress a a) = T.centeredTrace + traceMean • unit ∧
        ∀ (phase : Option T.Character) (n : ℕ) (fields : Fin (n + 1) → T.Tag) (b : Axis),
          (∀ x ∈ WilsonFamily.separated (n + 1), ∀ y : Spacetime, (∀ i, y ≠ x i) →
            ∑ a, Maxwell.partialD a (stressCorrelation T phase stress fields x a b) y = 0) ∧
          ∀ U : Set (Points (n + 1)), IsOpen U → U.Nonempty → ∀ ε : ℝ, 0 < ε →
            ∃ x ∈ U, x ∈ WilsonFamily.separated (n + 1) ∧ ∃ χ, TranslationWindow x χ ∧
              ‖-(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y) -
                fderiv ℝ (T.correlation phase fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))‖ < ε

/-- Local conservation and approximate charges give the Ward identity. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed →
    ∀ (stress : Axis → Axis → T.Field 4) (phase : Option T.Character) (n : ℕ)
      (fields : Fin (n + 1) → T.Tag) (b : Axis),
      (∀ x ∈ WilsonFamily.separated (n + 1), ∀ y : Spacetime, (∀ i, y ≠ x i) →
        ∑ a, Maxwell.partialD a (stressCorrelation T phase stress fields x a b) y = 0) →
      (∀ U : Set (Points (n + 1)), IsOpen U → U.Nonempty → ∀ ε : ℝ, 0 < ε →
        ∃ x ∈ U, x ∈ WilsonFamily.separated (n + 1) ∧ ∃ χ, TranslationWindow x χ ∧
          ‖-(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y) -
            fderiv ℝ (T.correlation phase fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))‖ < ε) →
      ∀ x ∈ WilsonFamily.separated (n + 1), ∀ χ : Spacetime → ℝ, TranslationWindow x χ →
        (∀ a : Axis, Integrable (fun y : Spacetime =>
          ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y)) ∧
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y) =
          fderiv ℝ (T.correlation phase fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 g hn hs hT
  obtain ⟨C, hr, o, ho, T, hp, hc, s, e, m, hS, he, ht, hw⟩ := h1 g hn hs hT
  exact ⟨C, hr, o, ho, T, hp, hc, s, e, m, hS, he, ht, fun p n f x hx χ hχ b =>
    h2 g C T hp.reconstruction s p n f b (hw p n f b).1 (hw p n f b).2 x hx χ hχ⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1_H2_R1
