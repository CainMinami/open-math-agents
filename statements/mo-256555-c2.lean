-- corrects: mo-256555
import Mathlib

/-!
# A distribution-independent recipe for real product spaces

MathOverflow 256555, yhay81. For every Borel probability law on the real line,
in particular every full-support sub-Gaussian law, use finite intersections of
rational coordinate cuts. The same enumeration works for every law. Only box
probabilities are needed for the triangular array and basis functions. For
coefficients use the same finite recursion on box integrals of the input.
Zero pivots contribute zero by real division and are omitted from the basis.
The Hilbert basis gives uniqueness in L², including for laws with atoms.
-/

namespace OMA.S_mo_256555_c2
open MeasureTheory
noncomputable section

abbrev Cuts (n : ℕ) := Finset (Fin n × ℚ)

def box {n : ℕ} (s : Cuts n) : Set (Fin n → ℝ) :=
  {x | ∀ p ∈ s, x p.1 < (p.2 : ℝ)}

def boxes {n : ℕ} (e : ℕ → Cuts n) (k : ℕ) : Set (Fin n → ℝ) := box (e k)

def law (π : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => π)

def table (P : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  P k j - ∑ i : Finset.Iio k,
    (table P i k / table P i i) * table P i j
termination_by k
decreasing_by all_goals exact Finset.mem_Iio.mp i.2

def residual {E : Type} [AddCommGroup E] [Module ℝ E]
    (P : ℕ → ℕ → ℝ) (v : ℕ → E) (k : ℕ) : E :=
  v k - ∑ i : Finset.Iio k, (table P i k / table P i i) • residual P v i
termination_by k
decreasing_by exact Finset.mem_Iio.mp i.2

def transform {E : Type} [AddCommGroup E] [Module ℝ E]
    (P : ℕ → ℕ → ℝ) (v : ℕ → E) (k : ℕ) : E :=
  (Real.sqrt (table P k k))⁻¹ • residual P v k

def step {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (e : ℕ → Cuts n) (k : ℕ) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (s := boxes e k) (by
    unfold boxes box
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply p.1) measurable_const)
    (measure_ne_top μ _) (1 : ℝ)

theorem main :
    ∀ n : ℕ, (∃ e : ℕ → Cuts n, Function.Surjective e) ∧
    ∀ e : ℕ → Cuts n, Function.Surjective e →
    ∀ (π : Measure ℝ) [IsProbabilityMeasure π],
    let μ := law π n
    letI : IsProbabilityMeasure μ := by unfold μ law; infer_instance
    let P := fun k j => μ.real (boxes e k ∩ boxes e j)
    let I := {k : ℕ // 0 < table P k k}
    ∃ b : HilbertBasis I ℝ (Lp ℝ 2 μ),
      (∀ i : I, b i = transform P (step μ e) i.val) ∧
      ∀ f : Lp ℝ 2 μ,
        let c := fun i : I => transform P (fun k => ∫ x in boxes e k, f x ∂μ) i.val
        (∀ i, b.repr f i = c i) ∧ HasSum (fun i => c i • b i) f := by
  sorry

end
end OMA.S_mo_256555_c2
