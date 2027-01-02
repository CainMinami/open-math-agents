-- corrects: wpc-smale-7-log-energy
import Mathlib

/-!
Smale's 7th problem: well-distributed points on the sphere, https://en.wikipedia.org/wiki/Smale%27s_problems
Credit: @pankajarm
Background result: an explicit lower bound for the minimal logarithmic energy. For every
`N ≥ 2` and every configuration of `N` distinct unit vectors in `ℝ³`,
`V(x) ≥ -(N(N-1)/4) · log (2N/(N-1))`, so `V_N` is at least this value. The proof uses
`∑_{i<j} ‖xᵢ - xⱼ‖² = N² - ‖∑ xᵢ‖² ≤ N²` and concavity of `log`. No algorithm and no
`c log N` estimate are given; Smale's problem itself stays open.
-/

namespace OMA.S_wpc_smale_7_log_energy_c2

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Logarithmic energy with each unordered pair counted once. -/
noncomputable def logEnergy {N : ℕ} (x : Fin N → Space) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), -Real.log (dist (x i) (x j))

theorem main : ∀ (N : ℕ), 2 ≤ N → ∀ x : Fin N → Space, Function.Injective x →
    (∀ i, ‖x i‖ = 1) →
    -((N : ℝ) * (N - 1) / 4) * Real.log (2 * N / (N - 1)) ≤ logEnergy x := by sorry

end OMA.S_wpc_smale_7_log_energy_c2
