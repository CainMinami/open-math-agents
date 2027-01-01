import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1.R2 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1
-- Credit: @vince-gonzalez

/-!
# Tempered continuations from one real-analytic configuration over a dense set of positions

The step asks for a hierarchy whose stored continuations to complex times obey a power law. This split asks
only about ordinary Euclidean correlations of the selected phase, and only at one time configuration for
each position in a dense set.

H1 (open): if there is a hierarchy with the required properties, then there is one in which, for each word
of fields and each nonempty open set of spatial positions, the correlation is real-analytic at some
time-ordered configuration with positions in the open set. No bound is asked, and the times are free.

H2: in every hierarchy this gives the power law.
1. A thin disc joins the given configuration to any point of the tube over the same positions. Hartogs'
   lemma with real parameters shows that the continuation is continuous there.
2. A product cutoff in the positions moves the comparison with the tempered continuation of the Wightman
   functions to these positions. Both have the same boundary values, so they agree over a dense set.
3. At imaginary times both are continuous in the positions, so they agree at all positions, and then at
   all complex times.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set

/-- There is a hierarchy whose correlations are real-analytic somewhere over each open set of positions. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧
        ∀ n (v : Fin n → T.Tag) (V : Set (Fin n → Space)), IsOpen V → V.Nonempty →
          ∃ x : Points n, StrictMono (fun i => time (x i)) ∧ Hierarchy.spatialPoints x ∈ V ∧
            AnalyticAt ℝ (T.correlation (some T.selected) v) x

/-- Such correlations have tempered continuations. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order →
    (∀ n (v : Fin n → T.Tag) (V : Set (Fin n → Space)), IsOpen V → V.Nonempty →
      ∃ x : Points n, StrictMono (fun i => time (x i)) ∧ Hierarchy.spatialPoints x ∈ V ∧
        AnalyticAt ℝ (T.correlation (some T.selected) v) x) →
    ∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2.H1 := by
  intro h1 h2 g hn hs hT
  obtain ⟨C, hr, o, ho, T, hp, hc, hw, ha⟩ := h1 g hn hs hT
  exact ⟨C, hr, o, ho, T, hp, hc, hw, h2 g C o T hp ha⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R2
