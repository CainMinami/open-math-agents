-- corrects: mo-319168
import Mathlib

/-!
# Sequential binomials (symmetric binary bucket tries)
MathOverflow 319168, marcusbuffett. Each of the n items takes an independent
fair bit at each split. The two descendant trees evolve independently.
-/

namespace OMA.S_mo_319168_c2
open Filter Topology

/-- Probability of left size i and right size n-i, for i ≤ n. -/
noncomputable def mass (n i : ℕ) : ℝ := (n.choose i : ℝ) / 2 ^ n

/-- Joint probability of termination by depth d (root at zero) with
all terminal labels in A. A child of size zero counts as a leaf. -/
noncomputable def law (k : ℕ) (A : Set ℕ) : ℕ → ℕ → ℝ
  | 0, n => by classical exact if n ≤ k ∧ n ∈ A then 1 else 0
  | d+1, n => by
    classical
    exact if n ≤ k then (if n ∈ A then 1 else 0) else
      ∑ i ∈ Finset.range (n+1), mass n i * (law k A d i * law k A d (n-i))

/-- Almost sure termination, a capacity lower bound and a collision upper
bound for height. Along any depth schedule making the collision term
vanish, termination occurs with high probability and each possible
label occurs with high probability. -/
theorem main : ∀ k : ℕ, 0 < k →
    (∀ n, Tendsto (fun d => law k Set.univ d n) atTop (𝓝 1)) ∧
    (∀ n d, k * 2 ^ d < n → law k Set.univ d n = 0) ∧
    (∀ n d, 1 - law k Set.univ d n ≤
      (n.choose (k+1) : ℝ) / (2 ^ k) ^ d) ∧
    (∀ D : ℕ → ℕ, Tendsto (fun n => (n.choose (k+1) : ℝ) / (2 ^ k) ^ D n)
      atTop (𝓝 0) → Tendsto (fun n => law k Set.univ (D n) n) atTop (𝓝 1)) ∧
    (∀ j ≤ k, ∀ D : ℕ → ℕ,
      Tendsto (fun n => law k {j}ᶜ (D n) n) atTop (𝓝 0)) ∧
    (∀ j ≤ k, Tendsto (fun n =>
      law k Set.univ (3 * (Nat.log 2 n + 1)) n -
      law k {j}ᶜ (3 * (Nat.log 2 n + 1)) n) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_319168_c2
