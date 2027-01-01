-- corrects: mo-281008
import Mathlib

/-!
# Sampling without replacement: a multiplicative upper tail

Source: https://mathoverflow.net/questions/281008
See reviews #198551 and #293642. The previous unrestricted version
allowed arbitrarily large relative deviations. Here we ask for the
quadratic Chernoff bound over the whole standard range 0 < ε ≤ 1.
A sample is uniform among all n-element subsets of the m indices.
-/

namespace OMA.S_mo_281008_c2

noncomputable def sampleMean (m n : ℕ) (x : Fin m → ℝ) : ℝ :=
  (n:ℝ) / (m:ℝ) * (∑ i, x i)

noncomputable def sampleTail (m n : ℕ) (x : Fin m → ℝ) (ε : ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin m)).powersetCard n).filter
    (fun S => (1+ε) * sampleMean m n x ≤ S.sum x)).card /
       ((m.choose n) : ℝ)

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ) (x : Fin m → ℝ),
  0 < n → n ≤ m → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    sampleTail m n x ε ≤ Real.exp (-c * ε^2 * sampleMean m n x) := by
  sorry
end OMA.S_mo_281008_c2
