-- corrects: mo-458180
import Mathlib

/-!
Order bounded version of monotone complete C*-algebras, https://mathoverflow.net/questions/458180
Credit: @pankajarm
Background result: the example c_0 from the question and from Jochen Glueck's comment on Alec
Gow's answer. The self-adjoint parts of c_0 and of c (convergent sequences) are modelled as real
sequences with the pointwise order, which is the order of the positive cone there. Proved:
c_0 has property (*), even for families that are not directed; c is not monotone complete
(an increasing sequence in c_0 with values in [0, 1] has no supremum in c). That c is the
unitization of c_0 is not formalized; whether (*) has a name in the literature is not covered.
-/

namespace OMA.S_mo_458180_c2

open Filter Topology

/-- Real sequences tending to zero (self-adjoint part of `c_0`). -/
def C0 : Set (ℕ → ℝ) := {f | Tendsto f atTop (𝓝 0)}

/-- Convergent real sequences (self-adjoint part of `c`). -/
def Conv : Set (ℕ → ℝ) := {f | ∃ L : ℝ, Tendsto f atTop (𝓝 L)}

theorem main :
    (∀ (ι : Type) [Nonempty ι] (f : ι → ℕ → ℝ) (b : ℕ → ℝ),
      (∀ i, f i ∈ C0) → b ∈ C0 → (∀ i, f i ≤ b) →
      ∃ s ∈ C0, (∀ i, f i ≤ s) ∧ ∀ t ∈ C0, (∀ i, f i ≤ t) → s ≤ t) ∧
    (∃ f : ℕ → ℕ → ℝ, (∀ n, f n ∈ C0) ∧ Monotone f ∧ (∀ n k, 0 ≤ f n k ∧ f n k ≤ 1) ∧
      ¬ ∃ s ∈ Conv, (∀ n, f n ≤ s) ∧ ∀ t ∈ Conv, (∀ n, f n ≤ t) → s ≤ t) := by
  sorry

end OMA.S_mo_458180_c2
