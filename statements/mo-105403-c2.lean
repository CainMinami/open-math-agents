-- corrects: mo-105403
import Mathlib

namespace OMA.S_mo_105403_c2
open Finset Filter Topology
noncomputable section

abbrev Buffers (n k : ℕ) := {q : Fin n → ℕ // ∑ i, q i = k}

instance buffersFinite (n k : ℕ) : Fintype (Buffers n k) := by
  let f : Buffers n k → (Fin n → Fin (k+1)) := fun q i =>
    ⟨q.val i, Nat.lt_succ_of_le (le_trans
      (single_le_sum (f := q.val) (fun _ _ => Nat.zero_le _) (mem_univ i) :
        q.val i ≤ ∑ j, q.val j) q.property.le)⟩
  exact Fintype.ofInjective f (by
    intro a b h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

variable {n k : ℕ}

/-- Independent initial placements, grouped by occupancy. -/
def initial (k : ℕ) (π : Fin n → ℝ) (q : Buffers n k) : ℝ := by
  classical
  exact ∑ f : Fin k → Fin n,
    if (fun j => ∑ i, if f i = j then 1 else 0) = q.val then ∏ i, π (f i) else 0

/-- Empty sites discard their independent routing draws. -/
def update (q : Buffers n k) (f : Fin n → Fin n) (j : Fin n) : ℕ :=
  (q.val j - 1) + ∑ i, if f i = j then min (q.val i) 1 else 0

def kernel (P : Fin n → Fin n → ℝ) (q r : Buffers n k) : ℝ := by
  classical
  exact ∑ f : Fin n → Fin n, if update q f = r.val then ∏ i, P i (f i) else 0

def advance (P : Fin n → Fin n → ℝ) (μ : Buffers n k → ℝ) (r : Buffers n k) : ℝ :=
  ∑ q, μ q * kernel P q r

def law (P : Fin n → Fin n → ℝ) (π : Fin n → ℝ) (k t : ℕ) :=
  (advance P)^[t] (initial k π)

def isLaw {α : Type} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- P encodes the graph by its support. The long-run joint law is uniquely
selected by the balance equations and a linear constraint from the initial law.
Averaging allows periodic and reducible chains. -/
theorem main :
    ∀ (n k : ℕ) (P : Fin n → Fin n → ℝ) (π : Fin n → ℝ),
    (∀ i, isLaw (P i)) → isLaw π → (∀ j, ∑ i, π i * P i j = π j) →
    (∀ q : Buffers n k, isLaw (kernel P q)) ∧
    (∀ t, isLaw (law P π k t)) ∧
    ∃ ρ : Buffers n k → ℝ, isLaw ρ ∧ advance P ρ = ρ ∧
      (∀ ν, advance P ν = ν → (ν = ρ ↔ ∃ w, initial k π - ν = w - advance P w)) ∧
      ∀ q, Tendsto (fun N : ℕ => (∑ t ∈ range N, law P π k t q) / (N : ℝ))
        atTop (𝓝 (ρ q)) := by sorry

end
end OMA.S_mo_105403_c2
