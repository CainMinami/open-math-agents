-- corrects: mo-481471
import Mathlib

/-!
https://mathoverflow.net/questions/481471

A counterexample with deterministic continuous integrands bounded by one.
At level n we use (n+1)² equal intervals in [0,1], arbitrary signs, and
a common smoothing width 1/(k+1). The parameter space is countable discrete.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.S_mo_481471_c2

noncomputable section

def Param := ℕ × ℕ × Finset ℕ

instance : TopologicalSpace Param := ⊥
instance : DiscreteTopology Param := ⟨rfl⟩

def grid (n i : ℕ) : ℝ≥0 := i / ((n : ℝ≥0) + 1)^2

def width (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- A cutoff equal to one up to x, then descending linearly to zero. -/
def cut (k : ℕ) (x t : ℝ≥0) : ℝ :=
  min 1 (max 0 (1 + ((x : ℝ) - t) / width k))

def signedSum (a : Param) (g : ℝ≥0 → ℝ) : ℝ :=
  ∑ i ∈ Finset.range ((a.1 + 1)^2),
    (if i ∈ a.2.2 then (1 : ℝ) else -1) *
    (g (grid a.1 (i+1)) - g (grid a.1 i))

def integrand (a : Param) (t : ℝ≥0) {Ω : Type} (_ : Ω) : ℝ :=
  signedSum a (fun x => cut a.2.1 x t)

def stop (_ : Param) {Ω : Type} (_ : Ω) : ℝ≥0 := 2

/-- For a continuous path b, integration by parts gives
∫₀² cut(k,x,t) db(t) = ∫₀¹ b(x + width(k) u) du - b(0)
for 0 ≤ x ≤ 1. Indeed the cutoff vanishes at 2 and its negative
differential is uniform probability on [x,x+width(k)].
These deterministic finite-variation integrands give the Itô integral
by the same formula. The b(0) terms cancel in every difference. -/
def terminal {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (a : Param) (ω : Ω) : ℝ :=
  signedSum a (fun x => ∫ u : ℝ in (0 : ℝ)..1,
    B (x + (width a.2.1 * u).toNNReal) ω)

theorem main :
    ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ) (F : Filtration ℝ≥0 m), IsBrownianReal B P →
      (∀ a : Param, IsStoppingTime F (fun ω : Ω => (stop a ω : WithTop ℝ≥0))) ∧
      (∀ a : Param, Adapted F (fun t (ω : Ω) => integrand a t ω)) ∧
      (∀ a (ω : Ω), stop a ω ≤ 2) ∧
      (∀ ω : Ω, Continuous (fun a : Param => stop a ω)) ∧
      (∀ ω : Ω, Continuous (fun p : Param × ℝ≥0 => integrand p.1 p.2 ω)) ∧
      (∀ a t (ω : Ω), |integrand a t ω| ≤ 1) ∧
      (∫⁻ ω, ⨆ a : Param, ENNReal.ofReal |terminal B a ω| ∂P) = ⊤ := by
  sorry

end
end OMA.S_mo_481471_c2
