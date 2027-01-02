import OMAReductions.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Credit: @bigdegenenergy

namespace OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1

open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
open BigOperators
open scoped ComplexConjugate

/-- Every local-unitary image of a normalized computational-basis Schmidt state
has strictly positive stabilizer purity because the identity Pauli string has expectation 1. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → 0 < r → r ≤ 2 ^ n →
    ∀ (μ : Fin r → ℝ), (∑ i, (μ i) ^ 2) = 1 →
    ∀ (W Z : LocalMatrix n), IsLocalUnitary W → IsLocalUnitary Z →
    0 < stabilizerPurity (localAction W Z (cbState (nA := n) (nB := n) μ))

/-- Fourth-moment Cauchy-Schwarz pairing bounds the purity of any pair (W, Z)
by the average of the conjugate-paired single-register purities (W, conj W) and (Z, conj Z). -/
def H2 : Prop :=
  ∀ (n r : ℕ), r ≤ 2 ^ n →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) →
    ∀ (W Z : LocalMatrix n),
    2 * stabilizerPurity (localAction W Z (cbState (nA := n) (nB := n) μ)) ≤
      stabilizerPurity (localAction W (fun a b => conj (W a b)) (cbState (nA := n) (nB := n) μ)) +
      stabilizerPurity (localAction Z (fun a b => conj (Z a b)) (cbState (nA := n) (nB := n) μ))

/-- Single-register conjugate-paired purity optimality.
This open step is clearly easier than R2.H1 because Real.log and stabilizerEntropy
are eliminated completely, and the two independent local unitaries W and Z are reduced
to a single unitary W paired with conj W (making the bipartite matrix Hermitian PSD). -/
def H3 : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → 0 < r → r ≤ 2 ^ n →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) → Antitone μ →
    (∑ i, (μ i) ^ 2) = 1 →
    ∀ (W : LocalMatrix n), IsLocalUnitary W →
    stabilizerPurity (localAction W (fun a b => conj (W a b)) (cbState (nA := n) (nB := n) μ)) ≤
      stabilizerPurity (cbState (nA := n) (nB := n) μ)

theorem main : H1 → H2 → H3 →
    OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2.H1 := by
  intro hpos hpair hsingle n r hn hr hrn μ hμpos hμanti hμnorm W Z hW hZ
  have hW_le := hsingle n r hn hr hrn μ hμpos hμanti hμnorm W hW
  have hZ_le := hsingle n r hn hr hrn μ hμpos hμanti hμnorm Z hZ
  have h2 := (hpair n r hrn μ hμpos W Z).trans (add_le_add hW_le hZ_le)
  have hpurity : stabilizerPurity (localAction W Z (cbState (nA := n) (nB := n) μ)) ≤
      stabilizerPurity (cbState (nA := n) (nB := n) μ) := by
    linarith
  have hpsi_pos : 0 < stabilizerPurity (localAction W Z (cbState (nA := n) (nB := n) μ)) :=
    hpos n r hn hr hrn μ hμnorm W Z hW hZ
  have hlog : Real.log (stabilizerPurity (localAction W Z (cbState (nA := n) (nB := n) μ))) ≤
      Real.log (stabilizerPurity (cbState (nA := n) (nB := n) μ)) :=
    Real.log_le_log hpsi_pos hpurity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp only [stabilizerEntropy]
  exact div_le_div_of_nonneg_right (neg_le_neg hlog) hlog2.le

end OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1
