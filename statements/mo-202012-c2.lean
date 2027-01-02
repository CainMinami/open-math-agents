-- corrects: mo-202012
import Mathlib

/-!
Constants for Rosser's Sieve, https://mathoverflow.net/questions/202012
Credit: @pankajarm
This is a partial answer to the question on the optimal K for g(p) = 1/p: it proves the lower
bound. If ∏_{w ≤ p < z} (1 - 1/p)⁻¹ < (log z / log w)(1 + K / log w) holds for all real
2 ≤ w < z, then K ≥ log p / (p - 1) for every prime p (let w = p and z ↓ p), in particular
K ≥ log 2. That some K works, the optimal value of K, and the constants in Q(s) are not covered.
-/

namespace OMA.S_mo_202012_c2

/-- `∏_{w ≤ p < z, p prime} (1 - 1/p)⁻¹` for real `w, z`. -/
noncomputable def sieveProd (w z : ℝ) : ℝ :=
  ∏ q ∈ (Finset.range ⌈z⌉₊).filter (fun q : ℕ => q.Prime ∧ w ≤ (q : ℝ) ∧ (q : ℝ) < z),
    (1 - 1 / (q : ℝ))⁻¹

theorem main :
    ∀ K : ℝ,
      (∀ w z : ℝ, 2 ≤ w → w < z →
        sieveProd w z < Real.log z / Real.log w * (1 + K / Real.log w)) →
      (∀ p : ℕ, p.Prime → Real.log p / ((p : ℝ) - 1) ≤ K) ∧ Real.log 2 ≤ K := by
  sorry

end OMA.S_mo_202012_c2
