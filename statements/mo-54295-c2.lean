-- corrects: mo-54295
import Mathlib

open scoped Kronecker Matrix
open Filter Topology

namespace OMA.S_mo_54295_c2

noncomputable def step {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :=
  X * Y * Xᵀ + Xᵀ * Y * X

/-! Each round uses two matrix-free products. Normalizing the iterates of
I + A² avoids sign oscillation. The exceptional starts lie in a proper
hyperplane. For a tie between ±r, use A w + r w if nonzero,
otherwise w. The radius itself is recovered from the unit limit. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ X : Matrix (Fin n) (Fin n) ℝ,
    let A := X ⊗ₖ X + Xᵀ ⊗ₖ Xᵀ
    ∃ L : ((Fin n × Fin n) → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧
      ∀ Y : Matrix (Fin n) (Fin n) ℝ, L Y.vec ≠ 0 →
        let u := fun k : ℕ => (((fun Z => Z + step X (step X Z))^[k]) Y).vec
        ∃ W : Matrix (Fin n) (Fin n) ℝ,
          Tendsto (fun k => ‖u k‖⁻¹ • u k) atTop (𝓝 W.vec) ∧
          ‖W.vec‖ = 1 ∧
          let v := (step X W).vec
          let r := Real.sqrt ‖(step X (step X W)).vec‖
          (∀ μ ∈ spectrum ℝ A, |μ| ≤ r) ∧
          ((v + r • W.vec ≠ 0 ∧ A *ᵥ (v + r • W.vec) = r • (v + r • W.vec)) ∨
           (W.vec ≠ 0 ∧ A *ᵥ W.vec = (-r) • W.vec)) := by sorry

end OMA.S_mo_54295_c2
