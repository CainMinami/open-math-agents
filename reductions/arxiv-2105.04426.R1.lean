import OMAStatements.S_arxiv_2105_04426

-- Reduction arxiv-2105.04426.R1 of Exponential growth in the rational homology of free loop spaces and in torsion homotopy groups
-- Credit: @adavidzh

namespace OMA.R_arxiv_2105_04426_R1
open OMA.S_arxiv_2105_04426
open Topology Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] [RelCWComplex.Finite (Set.univ : Set X)] [SimplyConnectedSpace X] (x : X), Nonempty X → IsRationallyHyperbolic X x →
        ∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r → IsZModPowHyperbolic X x p r

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] [RelCWComplex.Finite (Set.univ : Set X)] [SimplyConnectedSpace X] (x : X), ¬ Nonempty X → IsRationallyHyperbolic X x →
        ∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r → IsZModPowHyperbolic X x p r

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2105_04426.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X _inst1 _inst2 _inst3 _inst4 _inst5 x
  by_cases hc : Nonempty X
  · exact @h1 X _inst1 _inst2 _inst3 _inst4 _inst5 x hc
  · exact @h2 X _inst1 _inst2 _inst3 _inst4 _inst5 x hc

end OMA.R_arxiv_2105_04426_R1
