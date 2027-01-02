-- corrects: mo-172463
import Mathlib

/-!
Trace class norms of special integral operators, https://mathoverflow.net/questions/172463
Credit: @pankajarm
This is a partial answer: for every purely atomic finite measure the trace norms tend to 0.
Let μ be a finite Borel measure on ℝ (compact support is not needed) and K_a the integral operator on L²(μ) with kernel
a(x-y)/(|x-y|²+a²), a > 0.
(1) The trace norm of K_a is at most μ(ℝ), for every a > 0. (The proof uses u/(1+u²) = ∫_0^∞ e^{-t} sin(tu) dt; the
representation with the factor t printed in the question is not the right one.)
(2) If μ is carried by a countable set, then the trace norm of K_a tends to 0 as a ↓ 0.
The trace norm is given by its variational formula, the supremum of ∑_i |⟨f_i, K_a e_i⟩| over finite orthonormal systems
(e_i), (f_i) in L²(μ). Measures with a continuous component, so also the converse of (2), are not covered.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace OMA.S_mo_172463_c2

/-- The kernel `k_a(x, y)`. -/
noncomputable def kernel (a x y : ℝ) : ℝ := a * (x - y) / (|x - y| ^ 2 + a ^ 2)

/-- The integral operator `K_a` applied to `f`. -/
noncomputable def K (μ : Measure ℝ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, (kernel a x y : ℂ) * f y ∂μ

/-- The trace norm of `K_a` on `L²(μ)`: supremum of `∑ |⟨f_i, K_a e_i⟩|` over finite orthonormal systems. -/
noncomputable def traceNorm (μ : Measure ℝ) (a : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → Lp ℂ 2 μ) (f : Fin n → Lp ℂ 2 μ) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    ENNReal.ofReal (∑ i, ‖∫ x, conj (f i x) * K μ a (e i) x ∂μ‖)

theorem main : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
    (∀ a : ℝ, 0 < a → traceNorm μ a ≤ μ Set.univ) ∧
    ((∃ C : Set ℝ, C.Countable ∧ μ Cᶜ = 0) →
      Tendsto (fun a => traceNorm μ a) (𝓝[>] 0) (𝓝 0)) := by sorry

end OMA.S_mo_172463_c2
