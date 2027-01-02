-- corrects: mo-61999
import Mathlib

/-! Local stability by linearization, following https://mathoverflow.net/a/62011.
At a fixed origin the derivative hypothesis says S x - T x = o(‖x‖).
A is the complexification of T, specified by its action on real vectors. -/
namespace OMA.S_mo_61999_c2
open Filter Topology
abbrev E (n : ℕ) := Fin n → ℝ
abbrev CSpace (n : ℕ) := Fin n → ℂ
def embed {n : ℕ} (x : E n) : CSpace n := fun i => (x i : ℂ)

theorem main : ∀ (n : ℕ) (S : E n → E n) (T : E n →L[ℝ] E n)
    (A : CSpace n →L[ℂ] CSpace n),
    S 0 = 0 → HasFDerivAt S T 0 →
    (∀ x, A (embed x) = embed (T x)) →
    (∀ z ∈ spectrum ℂ A, ‖z‖ < 1) →
    ∃ (N : ℕ) (δ ε : ℝ), 0 < N ∧ 0 < δ ∧ 0 < ε ∧
      ∀ x, ‖x‖ < δ →
        ‖S^[N] x‖ ≤ (1 - ε) * ‖x‖ ∧
        Tendsto (fun k : ℕ => S^[k] x) atTop (𝓝 0) := by sorry

end OMA.S_mo_61999_c2
