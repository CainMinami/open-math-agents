import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R3 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1
-- Credit: @vince-gonzalez

/-!
# One mass which pairs of a stress component never reach

The step asks for a stress tensor whose labels are not changed by translations and whose component
(time, 0) has small steps in time. This split asks only about pairs of that component.

H1 (open): there is a stress tensor with the Ward identity and one mass M, with a ball around the
energy-momentum (0, M), which no product of two smeared copies of the component (time, 0), each turned or
boosted in any way, reaches from the vacuum. This is a statement on one four-point function. Nothing is
asked about other fields, longer products, or small energies.

H2: in every reconstructed hierarchy with the operator product expansion and the growth bound, translations
fix the labels, and if pairs of copies of a field miss such a ball, the two-point function of this field
with its adjoint has small steps. If the field reached an energy-momentum q with energy below M / 2, boosts
along the axes would move q to one axis without raising its energy, and then to energy M / 2. The half turn
which reverses that axis gives a second copy, and the two energy-momenta add up to (0, M). Energies of a
product with a far translate add, by locality and by averages over far translates, so the ball would be
reached.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R3

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory

/-- Pairs of one component of a stress tensor miss a ball around one mass at rest. -/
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
      ∃ M : ℝ, 0 < M ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (a b : T.theory.poincare.Symmetry) (f h : YangMills.TestFunction),
        HasCompactSupport (f : Spacetime → ℂ) → HasCompactSupport (h : Spacetime → ℂ) →
        T.theory.energyMomentum.projection (Metric.ball (EuclideanSpace.single timeAxis M) ε)
          (T.theory.fields.field (T.theory.poincare.onLabels a (T.toLabel 4 (stress timeAxis 0))) f
            (T.theory.fields.field (T.theory.poincare.onLabels b (T.toLabel 4 (stress timeAxis 0))) h T.theory.fields.vacuum)).1 = 0

/-- Translations fix the labels, and a mass missed by pairs of a field gives it small steps. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed → T.OperatorProductExpansion →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    (∀ (y : Spacetime) (l : T.labels.carrier),
      T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) l = l) ∧
    ∀ S c : T.Tag, T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel S.1 S.2) →
      (∃ M : ℝ, 0 < M ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (a b : T.theory.poincare.Symmetry) (f h : YangMills.TestFunction),
        HasCompactSupport (f : Spacetime → ℂ) → HasCompactSupport (h : Spacetime → ℂ) →
        T.theory.energyMomentum.projection (Metric.ball (EuclideanSpace.single timeAxis M) ε)
          (T.theory.fields.field (T.theory.poincare.onLabels a (T.toLabel S.1 S.2)) f
            (T.theory.fields.field (T.theory.poincare.onLabels b (T.toLabel S.1 S.2)) h T.theory.fields.vacuum)).1 = 0) →
      let f := fun t : ℝ => T.correlation (some T.selected) ![c, S]
        (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
      ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in Filter.atTop, ‖f n - f (n + 1)‖ ≤ Real.exp (-(κ * n))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3.H1 := by
  intro h1 h2 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨s, e, m, hS, hd⟩ := h1 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨hl, h3⟩ := h2 g C T hp.reconstruction hp.ope hG
  obtain ⟨c, hc'⟩ := hp.reconstruction.covers (T.theory.adjointLabel (T.toLabel 4 (s timeAxis 0)))
  exact ⟨s, e, m, hS, fun y a b => hl y _, c, hc', h3 ⟨4, s timeAxis 0⟩ c hc' hd⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R3
