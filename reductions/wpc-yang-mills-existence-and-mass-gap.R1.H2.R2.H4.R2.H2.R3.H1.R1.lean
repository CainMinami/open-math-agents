import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1
-- Credit: @vince-gonzalez

/-!
# Translations do not change labels

The step asks for a stress tensor whose labels are not changed by translations and whose component
(time, 0) has small steps in time. This split removes the condition on the labels.

H1 (open): the same stress tensor and the same small steps, with no condition on the labels.

H2: in every reconstructed hierarchy with the operator product expansion and the growth bound, no label at
all is changed by translations. Translations act on labels by polynomials. The expansion at one small
distance, whose bounds do not depend on the place, bounds the two-point function of any field far out in
space by the one-point functions of the fields of dimension zero. If a label moved with degree n, a boost of
it would have a two-point function of degree 2n far out, with the two-point function of a nonzero fixed label
as leading term, and that is positive. So 2n is at most the degree for the fields of dimension zero. Applied
to those fields themselves this gives degree zero, and then degree zero for every label.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory

/-- One component of a stress tensor has small steps in time at infinitely many times. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∃ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4) (traceMean : ℂ),
      ((∀ a b, stress a b = stress b a) ∧
       (∀ f : YangMills.TestFunction,
         T.theory.fields.field (T.toLabel 4 unit) f = (∫ x : Spacetime, f x) • LinearMap.id) ∧
       (∑ a : Axis, stress a a) = T.centeredTrace + traceMean • unit ∧
       ∀ (phase : Option T.Character) (n : ℕ) (fields : Fin (n + 1) → T.Tag)
         (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
         ∀ (χ : Spacetime → ℝ), TranslationWindow x χ → ∀ b : Axis,
           (∀ a : Axis, Integrable (fun y : Spacetime =>
             ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y)) ∧
           -(∑ a : Axis, ∫ y : Spacetime,
             ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T phase stress fields x a b y) =
           fderiv ℝ (T.correlation phase fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))) ∧
      ∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress timeAxis 0)) ∧
        let f := fun t : ℝ => T.correlation (some T.selected) ![c, ⟨4, stress timeAxis 0⟩]
          (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
        ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in Filter.atTop, ‖f n - f (n + 1)‖ ≤ Real.exp (-(κ * n))

/-- Translations do not change labels. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed → T.OperatorProductExpansion →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∀ (y : Spacetime) (l : T.labels.carrier),
      T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) l = l

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3.H1 := by
  intro h1 h2 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨s, e, m, hS, hd⟩ := h1 g C o T hn hs hr ho hp hc hw hG
  exact ⟨s, e, m, hS, fun y a b => h2 g C T hp.reconstruction hp.ope hG y _, hd⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1
