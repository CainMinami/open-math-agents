import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R2 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1
-- Credit: @vince-gonzalez

/-!
# One hole in the energy-momentum spectrum gives the decay

The step asks for a stress tensor whose labels are not changed by translations and whose component
(time, 0) has small steps in time. This split asks only for one missing energy-momentum.

H1 (open): there is one energy-momentum p inside the forward cone and one ball around p which no state
reaches. Nothing is asked near zero, and nothing about any field.

H2: in every reconstructed hierarchy with the operator product expansion and the growth bound, such a hole
gives labels fixed by translations and, with one rate, small steps for the two-point function of every field
with its adjoint. Energies add: if two products of smeared fields reach q and q', then the products of one
with far translates of the other reach q + q', by locality and because averages over far translates see only
the vacuum. If some field reached arbitrarily small energies, its turned copies would reach (0, 4E) with E
small, and multiples of that fill the time axis. A boost moves p to the time axis, so p would be reached.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills Set MeasureTheory

/-- Some ball around a point inside the forward cone carries no energy-momentum. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∃ p : Spacetime, ‖spatial p‖ < p timeAxis ∧ ∃ ε : ℝ, 0 < ε ∧
      T.theory.energyMomentum.projection (Metric.ball p ε) = 0

/-- Such a hole fixes the labels and gives small steps to every two-point function. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed → T.OperatorProductExpansion →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    (∃ p : Spacetime, ‖spatial p‖ < p timeAxis ∧ ∃ ε : ℝ, 0 < ε ∧
      T.theory.energyMomentum.projection (Metric.ball p ε) = 0) →
    (∀ (y : Spacetime) (l : T.labels.carrier),
      T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) l = l) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ S c : T.Tag, T.toLabel c.1 c.2 = T.theory.adjointLabel (T.toLabel S.1 S.2) →
      let f := fun t : ℝ => T.correlation (some T.selected) ![c, S]
        (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis t])
      ∃ᶠ n : ℕ in Filter.atTop, ‖f n - f (n + 1)‖ ≤ Real.exp (-(κ * n))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3.H1 := by
  intro h1 h2 g C o T hn hs hr ho hp hc hw hG
  obtain ⟨hl, κ, hκ, hd⟩ := h2 g C T hp.reconstruction hp.ope hG (h1 g C o T hn hs hr ho hp hc hw hG)
  obtain ⟨s, e, m, hS⟩ := hw
  obtain ⟨c, hc'⟩ := hp.reconstruction.covers (T.theory.adjointLabel (T.toLabel 4 (s timeAxis 0)))
  exact ⟨s, e, m, hS, fun y a b => hl y _, c, hc', κ, hκ, hd ⟨4, s timeAxis 0⟩ c hc'⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R2
