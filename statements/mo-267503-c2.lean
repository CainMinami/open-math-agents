-- corrects: mo-267503
import Mathlib

namespace OMA.S_mo_267503_c2

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

/-- Graph of the real multiplication operator on its maximal domain in ℓ².
Membership of x in the domain means that such an image w exists in H. -/
def MultGraph (V : ℕ → ℝ) (x w : H) : Prop :=
  ∀ n, w n = (V n : ℂ) * x n

/-- Does self-adjointness alone ensure domain-preserving classical evolution
for every unbounded real multiplication potential and continuous control?
We ask on the discrete space ℕ and allow the equation to hold only at
interior times. No relative bound is assumed in this question. -/
theorem main :
    ∀ (H₀ : H →ₗ.[ℂ] H), IsSelfAdjoint H₀ →
    ∀ (V : ℕ → ℝ), (∀ C : ℝ, ∃ x w : H, MultGraph V x w ∧ C * ‖x‖ < ‖w‖) →
    ∀ (T : ℝ), 0 < T → ∀ (u : ℝ → ℝ), ContinuousOn u (Set.Icc 0 T) →
    ∀ y₀ : H, y₀ ∈ H₀.domain →
    ∃ y : ℝ → H, ContinuousOn y (Set.Icc 0 T) ∧ y 0 = y₀ ∧
      (∀ t ∈ Set.Icc 0 T, y t ∈ H₀.domain) ∧
      ∀ t ∈ Set.Ioo 0 T, ∃ (h : y t ∈ H₀.domain) (w d : H),
        MultGraph V (y t) w ∧ HasDerivAt y d t ∧
        Complex.I • d = H₀ ⟨y t, h⟩ + (u t : ℂ) • w := by
  sorry

end OMA.S_mo_267503_c2
