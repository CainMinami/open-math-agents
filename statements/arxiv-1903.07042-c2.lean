-- corrects: arxiv-1903.07042
import Mathlib

/-!
Numerical methods to compute a minimal realization of a port-Hamiltonian system,
https://arxiv.org/abs/1903.07042 (K. Cherifi, V. Mehrmann, K. Hariche)

Question: "find a direct construction of a port-Hamiltonian (pH) model from time-domain
input-output data" (the paper gives only indirect numerical methods).

Partial answer (construction for one class of data): if the measured SISO impulse response is
h(t) = ∑ᵢ cᵢ e^{-aᵢ t} with all aᵢ ≥ 0 and cᵢ ≥ 0, the explicit model `phModel a c`
(J = 0, R = diag a, Q = I, port vector G = (√cᵢ)) is port-Hamiltonian (J skew, R ⪰ 0, Q ≻ 0)
and its impulse response Gᵀ Q exp(t (J - R) Q) G equals h(t) for every real t.
A pH model x' = (J - R) Q x + G u, y = Gᵀ Q x is modelled by the quadruple (J, R, Q, G).
Not covered: general data (other impulse responses, MIMO, feedthrough, noisy samples), and the
identification of aᵢ, cᵢ from samples. This is a standard diagonal (relaxation) realization;
we did not check whether it is in the literature in this form.
Parent stated only the Schur-complement reduction of Section 2, a routine identity.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1903_07042_c2

open Matrix

/-- The port-Hamiltonian conditions on (J, R, Q): J skew-symmetric, R positive semidefinite,
Q positive definite. -/
def IsPH {n : ℕ} (J R Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Jᵀ = -J ∧ R.PosSemidef ∧ Q.PosDef

/-- Impulse response `Gᵀ Q exp(t (J - R) Q) G` of the SISO pH model
`x' = (J - R) Q x + G u`, `y = Gᵀ Q x`. -/
noncomputable def impulseResponse {n : ℕ} (J R Q : Matrix (Fin n) (Fin n) ℝ) (G : Fin n → ℝ)
    (t : ℝ) : ℝ :=
  (G ᵥ* Q) ⬝ᵥ (NormedSpace.exp (t • ((J - R) * Q)) *ᵥ G)

/-- The constructed model: J = 0, R = diag a, Q = I, G = (√cᵢ). -/
noncomputable def phModel {n : ℕ} (a c : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) :=
  (0, diagonal a, 1, fun i => Real.sqrt (c i))

theorem main : ∀ (n : ℕ) (a c : Fin n → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ c i) →
    IsPH (phModel a c).1 (phModel a c).2.1 (phModel a c).2.2.1 ∧
    ∀ t : ℝ, impulseResponse (phModel a c).1 (phModel a c).2.1 (phModel a c).2.2.1
      (phModel a c).2.2.2 t = ∑ i, c i * Real.exp (-(a i) * t) := by
  sorry

end OMA.S_arxiv_1903_07042_c2
