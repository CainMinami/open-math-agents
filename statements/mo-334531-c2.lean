-- corrects: mo-334531
import Mathlib
/-! # Homeomorphism between local Lp spaces on metric spaces and Euclidean space
https://mathoverflow.net/questions/334531 -/
namespace OMA.S_mo_334531_c2
open MeasureTheory Set
open scoped ENNReal
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Local {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X) (p : ℝ) (f : X → Y) : Prop :=
  Measurable f ∧ ∀ C : Set X, IsCompact C → (∫⁻ x in C, edist (f x) (f o) ^ p ∂μ) < ⊤
abbrev Rep {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X) (p : ℝ) := {f : X → Y // Local μ o p f}
def rel {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X) (p : ℝ) : Setoid (Rep (Y := Y) μ o p) where
  r f g := f.val =ᵐ[μ] g.val
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩
abbrev Space {X Y : Type} [MeasurableSpace X] [TopologicalSpace X] [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X) (p : ℝ) := Quotient (rel (Y := Y) μ o p)
noncomputable def cost {X Y : Type} [MeasurableSpace X] [MetricSpace Y] (μ : Measure X) (K : ℕ → Set X) (p : ℝ) (f g : X → Y) : ℝ≥0∞ :=
  ∑' i : ℕ, (1/2 : ℝ≥0∞)^(i+1) * min 1 ((∫⁻ x in K i, edist (f x) (g x) ^ p ∂μ) ^ (1/p))

/-! Use the bounded local terms suggested in review. The cost depends only on
a.e. classes. We use its balls for the quotient topology and the equivalent
epsilon formulation for density. No completeness assertion about this metric
is part of either question. -/
abbrev localTopology {X Y : Type} [MeasurableSpace X] [TopologicalSpace X]
    [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X) (K : ℕ → Set X)
    (p : ℝ) : TopologicalSpace (Space (Y := Y) μ o p) :=
  TopologicalSpace.generateFrom {s | ∃ f : Rep (Y := Y) μ o p, ∃ ε : ℝ≥0∞, 0 < ε ∧
    s = {z | cost μ K p f.val z.out.val < ε}}

def Transport {X Y : Type} [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] {D n : ℕ} (μ : Measure X) (o : X)
    (K : ℕ → Set X) (p : ℝ) (a : X ≃ₜ E D) (b : E n ≃ₜ Y) : Prop :=
  letI := localTopology (Y := Y) μ o K p
  letI := localTopology (Y := E n) (μ.map a) 0 (fun i => a '' K i) p
  ∃ H : Space (Y := Y) μ o p ≃ₜ Space (Y := E n) (μ.map a) 0 p,
    ∀ f : Rep (Y := Y) μ o p, ∃ h : Local (μ.map a) 0 p (b.symm ∘ f.val ∘ a.symm),
      H (Quotient.mk _ f) = Quotient.mk _ ⟨_, h⟩

def Approximation {X Y : Type} [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] (μ : Measure X) (o : X)
    (K : ℕ → Set X) (p : ℝ) : Prop :=
  ∀ f : Rep (Y := Y) μ o p, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ g : Rep (Y := Y) μ o p, Continuous g.val ∧ cost μ K p f.val g.val < ε

/-! The disjunction asks whether either question has a universally affirmative
answer. Its negation requires counterexamples to BOTH questions. -/
def QuestionOne : Prop := ∀ (X Y : Type) [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y] (D n : ℕ), 0 < D → 0 < n → ∀ (o : X) (v : Y) (a : X ≃ₜ E D) (b : E n ≃ₜ Y), a o = 0 → b 0 = v → ∀ (μ : Measure X) [SigmaFinite μ] (K : ℕ → Set X), (∀ i, IsCompact (K i)) → (⋃ i, K i) = univ → ∀ p : ℝ, 1 ≤ p →
  Transport μ o K p a b

def QuestionTwo : Prop := ∀ (X Y : Type) [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y] (D n : ℕ), 0 < D → 0 < n → ∀ (o : X) (v : Y) (a : X ≃ₜ E D) (b : E n ≃ₜ Y), a o = 0 → b 0 = v → ∀ (μ : Measure X) [SigmaFinite μ] (K : ℕ → Set X), (∀ i, IsCompact (K i)) → (⋃ i, K i) = univ → ∀ p : ℝ, 1 ≤ p →
  Approximation (Y := Y) μ o K p

theorem main : QuestionOne ∨ QuestionTwo := by sorry
end OMA.S_mo_334531_c2
