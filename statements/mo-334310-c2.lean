-- corrects: mo-334310
import Mathlib

/-!
A quantitative answer to the small doubling and analysis questions in MO 334310.
The difference set contains a translate of A. Its covering parameter can grow
with the size of A. The fourth moment uses ordinary Lebesgue integration on ℝ.
-/
namespace OMA.S_mo_334310_c2
open scoped Pointwise
open Filter Topology

noncomputable def wave (A : Finset ℝ) (t : ℝ) : ℂ :=
  ∑ a ∈ A, Complex.exp ((t * a : ℝ) * Complex.I)

theorem main :
    (∀ (A : Finset ℝ) (ε : ℝ), A.Nonempty →
      ((A + A).card : ℝ) ≤ (A.card : ℝ) ^ (1 + ε) →
      (ε = 0 → A.card = 1) ∧
      ((A - A).card : ℝ) ≤ ((A.card : ℝ) ^ ε) ^ 2 * A.card ∧
      IsApproximateAddSubgroup (((A.card : ℝ) ^ ε) ^ 5) (↑(A - A) : Set ℝ) ∧
      Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖wave A t‖ ^ 4) / T)
        atTop (𝓝 (Finset.addEnergy A A : ℝ)) ∧
      (A.card : ℝ) ^ 4 ≤ (A.card : ℝ) ^ (1 + ε) * Finset.addEnergy A A) ∧
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ A : Finset ℝ, N < A.card ∧
      ((A + A).card : ℝ) ≤ (A.card : ℝ) ^ (1 + ε) ∧
      ∀ K : ℝ, ¬ IsApproximateAddSubgroup K (A : Set ℝ)) := by sorry

end OMA.S_mo_334310_c2
