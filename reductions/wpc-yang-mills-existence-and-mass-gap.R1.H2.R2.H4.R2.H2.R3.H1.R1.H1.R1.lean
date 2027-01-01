import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
# The decay from Wilson lattice means

The step asks for a stress tensor whose component (time, 0) has small steps in time, in the selected vacuum.
The lattice means converge only to the average over all vacua. This split separates the two questions.

H1 (open): for some stress tensor, the other vacua do not cancel the selected one. Each step of the two-point
function in the selected vacuum is at most a constant times the same step of the average. With one vacuum the
constant is 1.

H2 (open): a statement on finite Wilson lattices with the running coupling. For infinitely many times n, some
smeared lattice two-point means of the component (time, 0), concentrated as close as one likes at times n and
n + 1, differ by at most exp(-k n), on infinitely many boxes and for infinitely many meshes in each.

H3: these two give the small steps in the selected vacuum. The bounds on the lattice means pass to the limits
in the mesh and in the box, then the tests shrink to points, where the average is continuous, and the
constant of H1 is absorbed by half of the rate.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory Filter

/-- The other vacua do not cancel the selected one. -/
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
      ∀ c S : T.Tag, S = ⟨4, stress timeAxis 0⟩ → T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel S.1 S.2) →
      let F := fun (s : Option T.Character) (t : ℝ) => T.correlation s ![c, S]
        (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
      ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → ‖F (some T.selected) n - F (some T.selected) (n + 1)‖ ≤ A * ‖F none n - F none (n + 1)‖

/-- The lattice means of one stress component have small steps. -/
def H2 : Prop :=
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
      ∃ v : Fin 2 → C.Token, T.project ∘ v = ![c, S] ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 < r →
        ∃ f h : WilsonFamily.SeparatedTest 2,
          (∀ x, ∃ s : ℝ, 0 ≤ s ∧ f x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ h x = s) ∧ ∫ x, f x = 1 ∧ ∫ x, h x = 1 ∧
          tsupport f ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) r ∧
          tsupport h ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) r ∧
          ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
            ‖C.smear N (order k) v f - C.smear N (order k) v h‖ ≤ Real.exp (-(κ * n))

/-- Small steps of the lattice means pass to the selected vacuum. -/
def H3 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C), T.Properties order → ∀ c S : T.Tag,
    let F := fun (s : Option T.Character) (t : ℝ) => T.correlation s ![c, S]
      (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
    (∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → ‖F (some T.selected) n - F (some T.selected) (n + 1)‖ ≤ A * ‖F none n - F none (n + 1)‖) →
    (∃ v : Fin 2 → C.Token, T.project ∘ v = ![c, S] ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 < r →
        ∃ f h : WilsonFamily.SeparatedTest 2,
          (∀ x, ∃ s : ℝ, 0 ≤ s ∧ f x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ h x = s) ∧ ∫ x, f x = 1 ∧ ∫ x, h x = 1 ∧
          tsupport f ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) r ∧
          tsupport h ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) r ∧
          ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
            ‖C.smear N (order k) v f - C.smear N (order k) v h‖ ≤ Real.exp (-(κ * n))) →
    ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ‖F (some T.selected) n - F (some T.selected) (n + 1)‖ ≤ Real.exp (-(κ * n))

theorem main : H1 → H2 → H3 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1.H1 := by
  intro h1 h2 h3 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨s, e, m, hS, hA⟩ := h1 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨c, hc'⟩ := hp.reconstruction.covers (T.theory.adjointLabel (T.toLabel 4 (s timeAxis 0)))
  exact ⟨s, e, m, hS, c, hc', h3 g C o T hp c _ (hA c _ rfl hc') (h2 g C o T hn hs hr ho hp hc hw s e m hS c _ rfl hc')⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1_H1_R1
