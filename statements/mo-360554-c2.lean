-- corrects: mo-360554
import Mathlib
open MeasureTheory
open scoped NNReal

/-!
Poisson counting process subinterval distribution
Source: https://mathoverflow.net/questions/360554

READING CHOICES:
- Model the finite-horizon homogeneous Poisson process by K having Poisson(rate times T)
  and conditional on K, K independent uniform arrival times in the interval [0,T].
- An arrival exactly at the left endpoint does not belong to (t,t+tau];
  an arrival at the right endpoint does. Thus the count agrees with N(t+tau)-N(t).
- Window start t ranges over all real times satisfying 0 <= t and t+tau <= T.
- n is any natural number, including zero; T and tau are strictly positive.
-/

namespace OMA.S_mo_360554_c2

abbrev Config : Type := (k : ℕ) × (Fin k → ℝ)

noncomputable def timeLaw (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal T⁻¹) • (volume.restrict (Set.Icc 0 T))

noncomputable def sampleLaw (T : ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => timeLaw T)

def window (T τ : ℝ) (n k : ℕ) (x : Fin k → ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t + τ ≤ T ∧
    (Finset.univ.filter (fun i : Fin k => t < x i ∧ x i ≤ t + τ)).card = n

def scanEvent (T τ : ℝ) (n : ℕ) : Set Config :=
  {ω | window T τ n ω.1 ω.2}

noncomputable def weight (r : ℝ≥0) (T : ℝ) (k : ℕ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(r : ℝ) * T) * ((r : ℝ) * T) ^ k / ((Nat.factorial k : ℕ) : ℝ))

noncomputable def scanMeasure (r : ℝ≥0) (T : ℝ) : Measure Config :=
  Measure.sum (fun k : ℕ => (weight r T k) •
    (sampleLaw T k).map (fun x : Fin k → ℝ => (⟨k, x⟩ : Config)))

/-! Each arrival gives two possible changes of the moving count.
The integral below uses only finite comparisons at each leaf. -/
abbrev Index (k : ℕ) := Option (Fin k × Bool)

def start {k : ℕ} (τ : ℝ) (x : Fin k → ℝ) : Index k → ℝ
  | none => 0
  | some (i, false) => x i
  | some (i, true) => x i - τ

def hits (T τ : ℝ) (n k : ℕ) : Set (Fin k → ℝ) :=
  ⋃ j : Index k, {x | 0 ≤ start τ x j ∧ start τ x j + τ ≤ T ∧
    (Finset.univ.filter (fun i => start τ x j < x i ∧ x i ≤ start τ x j + τ)).card = n}

noncomputable def insertTime (k : ℕ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm

noncomputable def integrateTimes (T : ℝ) :
    (k : ℕ) → ((Fin k → ℝ) → ENNReal) → ENNReal
  | 0, f => f (fun _ => 0)
  | k+1, f => ∫⁻ u, integrateTimes T k (fun x => f (insertTime k (u,x))) ∂timeLaw T

theorem main :
    ∀ (r : ℝ≥0) (T τ : ℝ) (n : ℕ), 0 < T → 0 < τ →
    scanMeasure r T (scanEvent T τ n) =
      ∑' k : ℕ, weight r T k * integrateTimes T k
        ((hits T τ n k).indicator (fun _ => 1)) := by sorry

end OMA.S_mo_360554_c2
