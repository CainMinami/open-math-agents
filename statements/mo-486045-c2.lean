-- corrects: mo-486045
import Mathlib

/-!
https://mathoverflow.net/questions/486045

For the specified C = {(n)}, does the limit exist for each choice of supports?
The candidate limit may depend on all the data. A negative answer means that
in this generality there need not be a limiting probability to determine.

Every field automorphism of ℂ fixes ℚ, and every automorphism of the splitting
field extends to ℂ. Thus an n-cycle is witnessed by an orbit of n distinct
complex roots. A polynomial with fewer distinct roots omits this cycle.
-/
namespace OMA.S_mo_486045_c2
noncomputable section
open Filter
open scoped Topology

def hasFullCycle {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∃ (σ : ℂ ≃+* ℂ) (z : Fin n → ℂ), Function.Injective z ∧
    (∀ j, z j ^ n + ∑ i : Fin n, (a i : ℂ) * z j ^ i.val = 0) ∧
    ∀ j : Fin n, σ (z j) = z ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def family {n : ℕ} (S : Fin n → Set ℤ) (H : ℕ) : Finset (Fin n → ℤ) := by
  classical
  exact Fintype.piFinset fun i =>
    (Finset.Icc (-(H : ℤ)) H).filter (· ∈ S i)

def ratio {n : ℕ} (S : Fin n → Set ℤ) (H : ℕ) : ℝ := by
  classical
  let F := family S H
  exact ((F.filter (fun a => ¬ hasFullCycle a)).card : ℝ) / F.card

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ S : Fin n → Set ℤ, (∀ i, (S i).Nonempty) →
    ∃ L : ℝ, Tendsto (ratio S) atTop (𝓝 L) := by sorry

end
end OMA.S_mo_486045_c2
