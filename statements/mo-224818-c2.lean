-- corrects: mo-224818
import Mathlib

/-!
MathOverflow 224818. We quantify locality by the maximum number of coordinates
replaced in one step, allowing the block to depend on the outcome. The original
question does not prescribe a bound. We give the unrestricted answer, a local
construction using exchangeability for statistics odd under a coordinate swap,
and the sharp worst-case obstruction for the proposed sum statistic.
-/

namespace OMA.S_mo_224818_c2

open MeasureTheory

abbrev Vec (n : ℕ) := Fin n → ℝ

def Exchangeable {n : ℕ} (μ : Measure (Vec n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), μ.map (fun x i => x (σ i)) = μ

def LocalStep {n : ℕ} (k : ℕ) (z : Vec n × Vec n) : Prop :=
  ∃ B : Finset (Fin n), B.card ≤ k ∧ ∀ i ∉ B, z.1 i = z.2 i

/-- Regression is tested against every event of the original vector. -/
def HasPair {n : ℕ} (μ : Measure (Vec n)) (g : Vec n → ℝ) (k : ℕ) : Prop :=
  ∃ (ρ : Measure (Vec n × Vec n)) (r : ℝ), 0 < r ∧ r < 1 ∧
    ρ.map Prod.fst = μ ∧ ρ.map Prod.swap = ρ ∧
    (∀ᵐ z ∂ρ, LocalStep k z) ∧
    ∀ s : Set (Vec n), MeasurableSet s →
      (∫ z, s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2 ∂ρ) =
        (1 - r) * ∫ x in s, g x ∂μ

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ (μ : Measure (Vec n)) [IsProbabilityMeasure μ] (g : Vec n → ℝ),
      Exchangeable μ → Measurable g → Integrable g μ →
      (HasPair μ g n ↔ (∫ x, g x ∂μ) = 0) ∧
      (∀ i j : Fin n, (∀ x : Vec n, g (fun l => x (Equiv.swap i j l)) = -g x) →
        HasPair μ g 2)) ∧
    (∃ μ : Measure (Vec n), IsProbabilityMeasure μ ∧ Exchangeable μ ∧
      Integrable (fun x => ∑ i, x i) μ ∧ (∫ x, ∑ i, x i ∂μ) = 0 ∧
      ∀ k < n, ¬ HasPair μ (fun x => ∑ i, x i) k) := by sorry

end OMA.S_mo_224818_c2
