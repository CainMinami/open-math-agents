-- corrects: morse-cluster-ground-state
import Mathlib

/-!
# Global minimum of the 38-point Morse cluster at range parameter 6

Source: https://arxiv.org/abs/cond-mat/9709201
Credit: @IamSteveV

The question: is the putative global minimum listed in the Cambridge Cluster Database (structure
38E, energy about `-157.477108`) the global minimum, or is there a configuration of lower energy?

What changed: the original statement took the rounded table value `-157.477108` as the exact
infimum. The table gives six decimals; a local minimisation gives `-157.477108108...` for the best
known structure, which is below that value. `main` now says that the infimum agrees with the table
to its printed accuracy, that is, up to half a unit of the sixth decimal.

A configuration of energy below `-157.4771085` refutes `main` and beats the table. In the other
direction `main` contains the lower bound `-157.4771085` for every configuration.
-/

namespace OMA.S_morse_cluster_ground_state_c2

/-- The Morse cluster energy, in reduced units, at range parameter `ρ₀ = 6`, for `38` distinct
points in `ℝ³`. -/
noncomputable def morseEnergy (x : Fin 38 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (Real.exp (2 * 6 * (1 - dist (x i) (x j))) - 2 * Real.exp (6 * (1 - dist (x i) (x j))))

/-- The putative global minimum listed in the Cambridge Cluster Database (structure `38E`) is
the true global minimum of the `38`-point Morse cluster energy at `ρ₀ = 6`: the greatest lower
bound `E` of the energy over all configurations of `38` distinct points is `-157.477108`, up to the
rounding of the table. -/
theorem main : ∃ E : ℝ, IsGLB
    {e : ℝ | ∃ x : Fin 38 → EuclideanSpace ℝ (Fin 3), Function.Injective x ∧ e = morseEnergy x}
    E ∧ |E - (-157.477108)| ≤ 0.0000005 := by
  sorry

end OMA.S_morse_cluster_ground_state_c2
