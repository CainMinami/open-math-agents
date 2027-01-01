-- corrects: mo-229786
import Mathlib

/-!
# Supremum of a martingale
https://mathoverflow.net/questions/229786

We answer the range question for an arbitrary complete window ending at n.
Gaussianity is marginal for each of its ten increments. Their means vanish
by the martingale property. No independence or conditional law is assumed.
For any positive common variance bound V, the range tail is sandwiched
between each absolute Gaussian increment tail and a Gaussian exponential
bound depending only on the window length and V.
-/

namespace OMA.S_mo_229786_c2

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def windowRange {Ω : Type} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  let s := Finset.Icc (n - 10) n
  have h : s.Nonempty := Finset.nonempty_Icc.mpr (Nat.sub_le n 10)
  s.sup' h (fun i => X i ω) - s.inf' h (fun i => X i ω)

theorem main :
    ∀ {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
      (𝓕 : Filtration ℕ m) (X : ℕ → Ω → ℝ), Martingale X 𝓕 μ →
    ∀ (n : ℕ), 10 ≤ n →
    ∀ (a : ℕ → ℝ) (v : ℕ → ℝ≥0) (V : ℝ), 0 < V →
      (∀ i ∈ Finset.Ico (n - 10) n,
        μ.map (fun ω => X (i + 1) ω - X i ω) = gaussianReal (a i) (v i) ∧ (v i : ℝ) ≤ V) →
    ∀ (r : ℝ), 0 ≤ r →
      (∀ i ∈ Finset.Ico (n - 10) n,
        (gaussianReal 0 (v i)).real {x | r ≤ |x|} ≤ μ.real {ω | r ≤ windowRange X n ω}) ∧
      μ.real {ω | r ≤ windowRange X n ω} ≤ 2 * Real.exp (-(r ^ 2) / (200 * V)) := by
  sorry

end OMA.S_mo_229786_c2
