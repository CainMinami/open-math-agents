-- corrects: mo-356564
import Mathlib

/-!
MathOverflow 356564, including the indicator case allowed in the edit.
For a batch of sets use the vector of membership bits as the finite label L,
and take a coordinate projection for each query a. More generally g = p · (a ∘ L).
Only the occupied labels need be retained. Tables are independent of a.

A single proposal k at the given x can be shared across the whole table.
Each entry uses an expectation under its sampling law and a correction on
its blind set (zero for a strictly positive proposal). These are population
quantities. Exact selection assumes exact preprocessing and comparisons,
without an accuracy claim for empirical estimates. Scores use 0/0 = 0
and positive/0 = ∞, including ties at infinity.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OMA.S_mo_356564_c2

variable {E T : Type} [MeasurableSpace E]

def cell (L : E → T) (t : T) (w : E → ℝ≥0∞) : E → ℝ≥0∞ :=
  {y | L y = t}.indicator w

def entry (μ : Measure E) (q w : E → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y, w y / q y ∂μ.withDensity q) +
    ∫⁻ y, {z | q z = 0}.indicator w y ∂μ

def sigma (μ : Measure E) (p g r : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((g y - p y / (∫ z, p z ∂μ) * (∫ z, g z ∂μ)) ^ 2) *
    (ENNReal.ofReal (r y))⁻¹ ∂μ

def cost [Fintype T] (c : ℝ) (A B : T → ℝ≥0∞) (a : T → ℝ) : ℝ≥0∞ :=
  let m := (∑ t, ENNReal.ofReal (a t) * A t).toReal
  ∑ t, ENNReal.ofReal ((a t - m / c) ^ 2) * B t

def pick {I : Finset ℕ} (h : I.Nonempty) (s : ↥I → ℝ≥0∞) : ↥I :=
  have hu : (Finset.univ : Finset ↥I).Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩
  (Finset.univ.filter fun i => s i = Finset.univ.inf' hu s).min' (by
    obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_inf' hu s
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, e.symm⟩⟩)

theorem main : ∀ (I : Finset ℕ) (hI : I.Nonempty)
    (E : Type) [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (p : E → ℝ) (hp : Measurable p) (hp0 : ∀ y, 0 < p y)
    (hpi : Integrable p μ) (hc : 0 < ∫ y, p y ∂μ)
    (r : (↥I × E) × E → ℝ) (hr : Measurable r) (hr0 : ∀ z, 0 ≤ r z)
    (hn : ∀ i x, (∫ y, r ((i,x),y) ∂μ) = 1)
    (x : E) (k : ↥I) (T : Type) [Fintype T] (L : E → T)
    (hL : ∀ t, MeasurableSet {y | L y = t}),
    let q := fun y => ENNReal.ofReal (r ((k,x),y))
    let A := fun t => entry μ q (cell L t (fun y => ENNReal.ofReal (p y)))
    let B := fun (i : ↥I) t => entry μ q (cell L t (fun y =>
      ENNReal.ofReal (p y ^ 2) * (ENNReal.ofReal (r ((i,x),y)))⁻¹))
    IsProbabilityMeasure (μ.withDensity q) ∧
    ∀ a : T → ℝ, (∀ t, 0 ≤ a t) →
      let g := fun y => p y * a (L y)
      let s := fun i => cost (∫ y, p y ∂μ) A (B i) a
      let σ := fun i => sigma μ p g (fun y => r ((i,x),y))
      let j := pick hI s
      (∀ i, s i = σ i) ∧ (∀ i, σ j ≤ σ i) ∧ (∀ i, σ i = σ j → j ≤ i) := by
  sorry

end OMA.S_mo_356564_c2
