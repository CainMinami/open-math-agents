import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2
-- Credit: @vince-gonzalez

/-!
# The mass gap from one two-point function

The step asks for one gap for all fields of dimension 4. This split asks only about one two-point
function: that of the momentum density, the component (time, 0) of a stress tensor, on the time axis, one
step at a time, at infinitely many times.

H1 (open): some stress tensor of the hierarchy, with the symmetry, the unit, the trace and the Ward
identity of the problem, is not changed as a label by translations, and there are a rate and infinitely many
whole times n at which the two-point function of its component (time, 0) with the adjoint changes by at
most exp(-rate * n) from n to n + 1.

H2: this gives a mass gap on the whole Hilbert space. By positivity the component has no energy in a band
above zero, so its correlations decay in all directions. The other components of the column need no decay:
far out in space their correlations are analytic in time on the scale of the distance, so high time
differences of the flux through a large sphere vanish in the limit. With later copies of the time window the
flux becomes the charge at late times, which decays. So the component gives the charge that generates
translations along the axis 0, and its gap gives the mass gap.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3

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
      (∀ (y : Spacetime) (a b : Axis),
        T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) (T.toLabel 4 (stress a b)) =
          T.toLabel 4 (stress a b)) ∧
      ∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress timeAxis 0)) ∧
        let f := fun t : ℝ => T.correlation (some T.selected) ![c, ⟨4, stress timeAxis 0⟩]
          (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
        ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in Filter.atTop, ‖f n - f (n + 1)‖ ≤ Real.exp (-(κ * n))

/-- This two-point function gives the mass gap. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∀ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4),
      (∀ f : YangMills.TestFunction,
        T.theory.fields.field (T.toLabel 4 unit) f = (∫ x : Spacetime, f x) • LinearMap.id) →
      (∀ (n : ℕ) (fields : Fin (n + 1) → T.Tag) (x : Points (n + 1)),
         x ∈ WilsonFamily.separated (n + 1) →
         ∀ (χ : Spacetime → ℝ), TranslationWindow x χ → ∀ b : Axis,
           (∀ a : Axis, Integrable (fun y : Spacetime => ((Maxwell.partialD a χ y : ℝ) : ℂ) *
             stressCorrelation T (some T.selected) stress fields x a b y)) ∧
           -(∑ a : Axis, ∫ y : Spacetime, ((Maxwell.partialD a χ y : ℝ) : ℂ) *
             stressCorrelation T (some T.selected) stress fields x a b y) =
           fderiv ℝ (T.correlation (some T.selected) fields) x
             (PiLp.single 2 0 (EuclideanSpace.single b 1))) →
      (∀ (y : Spacetime) (a b : Axis),
        T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) (T.toLabel 4 (stress a b)) =
          T.toLabel 4 (stress a b)) →
      (∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress timeAxis 0)) ∧
        let f := fun t : ℝ => T.correlation (some T.selected) ![c, ⟨4, stress timeAxis 0⟩]
          (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
        ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in Filter.atTop, ‖f n - f (n + 1)‖ ≤ Real.exp (-(κ * n))) →
      ∃ k : ℕ, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2.H2 := by
  intro h1 h2 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨s, e, m, hS, hf, hd⟩ := h1 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨k, hk⟩ := h2 g C T hp.reconstruction hG s e hS.2.1
    (fun n f x hx χ hχ b => hS.2.2.2 (some T.selected) n f x hx χ hχ b) hf hd
  exact ⟨k, fun v f => by rw [hk]; rfl⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3
