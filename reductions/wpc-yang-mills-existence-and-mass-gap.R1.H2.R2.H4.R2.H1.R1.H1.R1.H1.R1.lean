import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1.R1.H1.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1.R1.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
# Integrable continuations from real-analytic correlations at large times

The step asks for a hierarchy whose stored continuations to complex times are locally integrable in the
times and the positions together. This split asks nothing about complex times. It asks that the ordinary
Euclidean correlations of the selected phase are real-analytic functions of the points, and only at
configurations whose time gaps are large.

H1 (open): if there is a hierarchy with the required properties, then there is one in which, for each
word of fields, there is a number R such that the correlation is real-analytic at every time-ordered
configuration whose times are at least R apart. R may depend on the word in any way.

H2: in every hierarchy this makes the stored continuations continuous on the ordered tube times the
space of positions, so they are locally integrable. A disc around a far Euclidean configuration reaches
any given point of the tube. Near its centre the continuation is analytic in all variables, and for each
position it is holomorphic in the whole disc. Hartogs' lemma, with the inequality of Remez for real
parameters, gives Taylor bounds that are uniform in the position.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1_H1_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory

/-- There is a hierarchy whose correlations are real-analytic when the times are far apart. -/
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
        ∀ n (v : Fin n → T.Tag), ∃ R : ℝ, ∀ x : Points n, StrictMono (fun i => time (x i)) →
          (∀ i j, i < j → R ≤ time (x j) - time (x i)) →
          AnalyticAt ℝ (T.correlation (some T.selected) v) x

/-- Such correlations have locally integrable continuations. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    T.Properties order →
    (∀ n (v : Fin n → T.Tag), ∃ R : ℝ, ∀ x : Points n, StrictMono (fun i => time (x i)) →
          (∀ i j, i < j → R ≤ time (x j) - time (x i)) →
          AnalyticAt ℝ (T.correlation (some T.selected) v) x) →
    ∀ n (v : Fin n → T.Tag),
          LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => T.continuation v p.1 p.2)
            (Hierarchy.orderedTube n ×ˢ univ)

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 g hn hs hT
  obtain ⟨C, hr, o, ho, T, hp, hc, hw, ha⟩ := h1 g hn hs hT
  exact ⟨C, hr, o, ho, T, hp, hc, hw, h2 g C o T hp ha⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1_H1_R1_H1_R1
