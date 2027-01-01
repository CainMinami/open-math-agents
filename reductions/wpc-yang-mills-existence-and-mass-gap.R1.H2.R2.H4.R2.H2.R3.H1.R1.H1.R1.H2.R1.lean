import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R1.H1.R1.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R1.H1.R1.H2
-- Credit: @vince-gonzalez

/-!
# Lattice decay at single sites

The step asks that smeared lattice two-point means of the component (time, 0) of the stress tensor have small steps
in time. This split removes the smearing.

H1 (open): at infinitely many whole times n, on infinitely many boxes and for infinitely many meshes in each, the
two-point moment of the lattice insertions changes by at most exp(-k n) when the second site moves by one unit of
time. This is asked only for a first site near 0 and a second site near time n. It is a statement about one finite
Wilson lattice at a time: no limit, no test function and no smearing occur in the bound.

H2: this gives the smeared form. Take a smooth bump and the same bump moved by one unit of time. One unit is a whole
number of sites, so the difference of the two means is a mean of the steps at single sites, as soon as the box is
long enough that nothing wraps around. The number of pairs of sites in the ball times the height of the bump is
bounded by a constant that does not depend on the radius, the time, the mesh or the box. Half of the rate pays for it.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1_H1_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory Filter

/-- Small steps in time of the lattice two-point moments at single sites. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∀ (stress : Axis → Axis → T.Field 4) (unit : T.Field 4) (traceMean : ℂ),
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
           fderiv ℝ (T.correlation phase fields) x (PiLp.single 2 0 (EuclideanSpace.single b 1))) →
      ∀ c S : T.Tag, S = ⟨4, stress timeAxis 0⟩ → T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel S.1 S.2) →
      ∃ v : Fin 2 → C.Token, T.project ∘ v = ![c, S] ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧
        ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ x y : Site (C.period (order k) * C.denominator N),
          ‖C.place N (order k) x‖ < r → ‖C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)‖ < r →
          ‖C.finiteMoment N (order k) v ![x, y] - C.finiteMoment N (order k) v ![x, y + Pi.single timeAxis
            ((C.denominator N).val : ZMod (C.period (order k) * C.denominator N).val)]‖ ≤ Real.exp (-(κ * n))

/-- Small steps at single sites give small steps of smeared means. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ), StrictMono order → ∀ v : Fin 2 → C.Token,
      (∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧
        ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ x y : Site (C.period (order k) * C.denominator N),
          ‖C.place N (order k) x‖ < r → ‖C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)‖ < r →
          ‖C.finiteMoment N (order k) v ![x, y] - C.finiteMoment N (order k) v ![x, y + Pi.single timeAxis
            ((C.denominator N).val : ZMod (C.period (order k) * C.denominator N).val)]‖ ≤ Real.exp (-(κ * n))) →
      ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 < r →
        ∃ f h : WilsonFamily.SeparatedTest 2,
          (∀ x, ∃ s : ℝ, 0 ≤ s ∧ f x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ h x = s) ∧ ∫ x, f x = 1 ∧ ∫ x, h x = 1 ∧
          tsupport f ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) r ∧
          tsupport h ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) r ∧
          ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
            ‖C.smear N (order k) v f - C.smear N (order k) v h‖ ≤ Real.exp (-(κ * n))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 g C o T hn hs hr ho hp hc hw s e m hS c S hS' hc'
  obtain ⟨v, hv, h⟩ := h1 g C o T hn hs hr ho hp hc hw s e m hS c S hS' hc'
  exact ⟨v, hv, h2 g C o ho v h⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1_H1_R1_H2_R1
