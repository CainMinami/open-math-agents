import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1_H1_R1_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R1.H1.R1.H1.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R1.H1.R1.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
# One step in time, at infinitely many times

The step asks that the two-point functions of the stress tensor on the time axis approach constants at an
exponential rate at every time at least one. This split asks much less of them.

H1 (open): some stress tensor of the hierarchy, with the symmetry, the unit, the trace and the Ward
identity of the problem, is not changed as a label by translations, and for each component there are a
rate and infinitely many whole times n at which the values at n and at n + 1 differ by at most
exp(-rate * n). There is no constant in front, no limit is subtracted, and nothing is asked between these
times. The rate may depend on the component.

H2: this gives the decay at every time, with one rate. By positivity the two-point function of a field
with its adjoint on the time axis is a mixture of decaying exponentials, so its steps are log-convex.
A quotient of two steps that is too large at one time stays too large, against the bound at late times.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory

/-- Some stress tensor has two-point functions with small steps at infinitely many whole times. -/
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
      ∀ a b : Axis, ∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress a b)) ∧
        let f := fun t : ℝ => T.correlation (some T.selected) ![c, ⟨4, stress a b⟩]
          (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
        ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in Filter.atTop, ‖f n - f (n + 1)‖ ≤ Real.exp (-(κ * n))

/-- Small steps at infinitely many times give decay at every time. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∀ stress : Axis → Axis → T.Field 4,
      (∀ (y : Spacetime) (a b : Axis),
        T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) (T.toLabel 4 (stress a b)) =
          T.toLabel 4 (stress a b)) →
      (∀ a b : Axis, ∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress a b)) ∧
        let f := fun t : ℝ => T.correlation (some T.selected) ![c, ⟨4, stress a b⟩]
          (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
        ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in Filter.atTop, ‖f n - f (n + 1)‖ ≤ Real.exp (-(κ * n))) →
      ∃ κ : ℝ, 0 < κ ∧ ∀ a b : Axis, ∃ c : T.Tag,
        T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel 4 (stress a b)) ∧
        ∃ (m : ℂ) (B : ℝ), ∀ τ : ℝ, 1 ≤ τ →
          ‖T.correlation (some T.selected) ![c, ⟨4, stress a b⟩]
              (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis τ]) - m‖ ≤ B * Real.exp (-(κ * τ))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨s, e, m, hS, hf, hd⟩ := h1 g C o T hn hs hr ho hp hc hw hG
  exact ⟨s, e, m, hS, hf, h2 g C T hp.reconstruction hG s hf hd⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R1_H1_R1_H1_R1_H1_R1
