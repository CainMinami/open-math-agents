-- corrects: mo-222905
import Mathlib

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_222905_c2

/-!
https://mathoverflow.net/questions/222905

Condition on any finite graph realization, including sparse graphs. Edge weights
may be dependent. The positive geometric law is specified by its one-step
memoryless identity against test functions vanishing at zero.

Assign integer budgets to a reference path. Every detour must add at least
as many edges as the total budget it bypasses. Unit budgets always work on
a minimum-hop path. Bridges can have arbitrarily large budgets. For a single
edge with shortest bypass of length L the bound is (1-p)^L / p.
-/

noncomputable section
open Classical

def paths {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) :
    Finset (Finset (Sym2 V)) :=
  Finset.univ.filter fun S => ∃ w : G.Walk x y, w.IsPath ∧ w.edges.toFinset = S

def geometric {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (W : Ω → ℕ)
    (p : ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ (∀ ω, 1 ≤ W ω) ∧ Integrable (fun ω => (W ω : ℝ)) μ ∧
    ∀ f : ℕ → ℝ, f 0 = 0 → Integrable (fun ω => f (W ω)) μ →
      (∫ ω, f (W ω - 1) ∂μ) = (1 - p) * ∫ ω, f (W ω) ∂μ

theorem main : ∀ (V Ω : Type) [Fintype V] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V) (x y : V)
    (W : Sym2 V → Ω → ℕ) (p : Sym2 V → ℝ),
    (∀ e ∈ G.edgeSet, geometric μ (W e) (p e)) →
    ∀ (P : Finset (Sym2 V)) (hP : P ∈ paths G x y) (k : Sym2 V → ℕ),
    (∀ Q ∈ paths G x y, (∑ e ∈ P \ Q, k e) ≤ (Q \ P).card) →
    let h : (paths G x y).Nonempty := ⟨P, hP⟩
    let d₁ := ∫ ω, (paths G x y).inf' h (fun Q => ∑ e ∈ Q, (W e ω : ℝ)) ∂μ
    let d₂ := (paths G x y).inf' h (fun Q => ∑ e ∈ Q, 1 / p e)
    0 ≤ d₂ - d₁ ∧ d₂ - d₁ ≤ ∑ e ∈ P, (1 - p e) ^ (k e) / p e := by sorry

end
end OMA.S_mo_222905_c2
