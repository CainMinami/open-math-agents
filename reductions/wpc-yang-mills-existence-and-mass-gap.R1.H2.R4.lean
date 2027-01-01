import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R4 of step wpc-yang-mills-existence-and-mass-gap.R1.H2
-- Credit: @vince-gonzalez

/-!
# The mass gap from one two-point function on finite Wilson lattices

The step asks for a Wilson family and a hierarchy with a mass gap. This split asks for a hierarchy in which the
gap is replaced by a statement on finite lattices, about two-point functions only.

H1 (open): for every simple gauge group there are a Wilson family and a hierarchy with the properties of the
problem, the field content, the stress tensor and tempered continuations, such that for every field S of
dimension 4 and its adjoint: each step in time of the two-point function in the selected vacuum is at most a
constant times the same step of the average over the vacua (with one vacuum the constant is 1); and for
infinitely many whole times n, smeared lattice two-point means, as concentrated as one likes at times n and
n + 1, differ by at most exp(-k n), on infinitely many boxes and for infinitely many meshes in each. No gap is
asked. The hierarchy is chosen here, so the lattice has to be tied to the selected vacuum.

H2: every such hierarchy has a mass gap and a state of finite positive energy. The bounds pass to the limits and
then to the selected vacuum, where only the component (time, 0) of the
stress tensor is used. The product expansion fixes the labels under translations. Small steps at infinitely
many times leave this component no energy near zero, by positivity. Its charge generates translations, so all
products of fields decay in space at one rate, and by boosts they have one gap. Without a state of finite positive
energy the trace of the stress tensor would vanish, against its short-distance behaviour.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R4

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory Filter

/-- A hierarchy whose lattice means of fields of dimension 4 have small steps in time. -/
def H1 : Prop := ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple → ∃ C : WilsonFamily g, WilsonRegularity C ∧
  ∃ order : ℕ → ℕ, StrictMono order ∧ ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
    HasTranslationStressTensor T ∧
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
    ∀ c S : T.Tag, S.1 = 4 → T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel S.1 S.2) →
    let F := fun (s : Option T.Character) (t : ℝ) => T.correlation s ![c, S]
      (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
    (∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → ‖F (some T.selected) n - F (some T.selected) (n + 1)‖ ≤ A * ‖F none n - F none (n + 1)‖) ∧
    (∃ v : Fin 2 → C.Token, T.project ∘ v = ![c, S] ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 < r →
        ∃ f h : WilsonFamily.SeparatedTest 2,
          (∀ x, ∃ s : ℝ, 0 ≤ s ∧ f x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ h x = s) ∧ ∫ x, f x = 1 ∧ ∫ x, h x = 1 ∧
          tsupport f ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) r ∧
          tsupport h ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) r ∧
          ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
            ‖C.smear N (order k) v f - C.smear N (order k) v h‖ ≤ Real.exp (-(κ * n)))

/-- Such a hierarchy has a mass gap and a state of finite positive energy. -/
def H2 : Prop := ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C), T.Properties order →
    HasTranslationStressTensor T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    (∀ c S : T.Tag, S.1 = 4 → T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel S.1 S.2) →
    let F := fun (s : Option T.Character) (t : ℝ) => T.correlation s ![c, S]
      (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
    (∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → ‖F (some T.selected) n - F (some T.selected) (n + 1)‖ ≤ A * ‖F none n - F none (n + 1)‖) ∧
    (∃ v : Fin 2 → C.Token, T.project ∘ v = ![c, S] ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 < r →
        ∃ f h : WilsonFamily.SeparatedTest 2,
          (∀ x, ∃ s : ℝ, 0 ≤ s ∧ f x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ h x = s) ∧ ∫ x, f x = 1 ∧ ∫ x, h x = 1 ∧
          tsupport f ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) r ∧
          tsupport h ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) r ∧
          ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
            ‖C.smear N (order k) v f - C.smear N (order k) v h‖ ≤ Real.exp (-(κ * n)))) →
    ∃ k m : ℕ,
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H2 := by
  intro h1 h2 g hn hs
  obtain ⟨C, hr, o, ho, T, hp, hc, hw, hG, hL⟩ := h1 g hn hs
  exact ⟨C, hr, o, ho, T, hp, hc, hw, h2 g C o T hp hw hG hL⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R4
