-- corrects: mo-237257
import Mathlib

/-!
https://mathoverflow.net/questions/237257

We ask for convergence of all finite-dimensional distributions to those of a
single real process on ℝ. This necessary condition for functional convergence
in the local uniform topology already fails. The CDF is written as the
expectation of the same threshold indicator used in the empirical CDF.
-/

namespace OMA.S_mo_237257_c2

open MeasureTheory ProbabilityTheory Filter

noncomputable def hit (u x : ℝ) : ℝ := if x ≤ u then 1 else 0

noncomputable def localProcess {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (b a : ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  let u := b + t * (n : ℝ) ^ (-a)
  (n : ℝ) ^ ((1 + a) / 2) *
    ((∑ i ∈ Finset.range n, hit u (X i ω)) / (n : ℝ) -
      ∫ w, hit u (X 0 w) ∂P)

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) → (∀ i, MemLp (X i) 2 P) →
    iIndepFun X P → (∀ i, IdentDistrib (X i) (X 0) P P) →
    ∀ b a : ℝ, 0 < b → 0 < a → a < 1 →
    ∃ Ω' : Type, ∃ _ : MeasurableSpace Ω', ∃ Q : Measure Ω', ∃ _ : IsProbabilityMeasure Q,
    ∃ Z : ℝ → Ω' → ℝ, (∀ t, Measurable (Z t)) ∧
      ∀ (k : ℕ) (t : Fin k → ℝ),
        TendstoInDistribution (fun n ω j => localProcess P X b a n (t j) ω)
          atTop (fun w j => Z (t j) w) (fun _ => P) Q := by sorry

end OMA.S_mo_237257_c2
