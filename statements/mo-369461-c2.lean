-- corrects: mo-369461
import Mathlib

/-! # Endpoint constraints for parameter-dependent paths
https://mathoverflow.net/questions/369461

Even a scalar constant-velocity ODE with reachable target zero can have no
optimal parameter. For the general method, assume continuous dependence at
the final time and compact sublevels of the nonnegative objective. The cost
may already include evaluation of the trajectory. No description of the
endpoint fiber or prior knowledge of reachability is required.
-/
namespace OMA.S_mo_369461_c2
open Filter Topology

noncomputable def penalty {E : Type} {n : ℕ} (path : Set.Icc (0 : ℝ) 1 → E → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (cost : E → ℝ) (k : ℕ) (e : E) : ℝ :=
  cost e + (k : ℝ) * ‖path ⟨1, zero_le_one, le_rfl⟩ e - b‖ ^ 2

theorem main :
    (∃ (y : ℝ → ℝ → ℝ) (cost : ℝ → ℝ),
      (∀ e, y 0 e = 0 ∧ ∀ t, HasDerivAt (fun s => y s e) (min e 0) t) ∧
      Continuous (y 1) ∧ Continuous cost ∧ (∀ e, 0 ≤ cost e) ∧
      (∃ e, y 1 e = 0) ∧ (∃ e, y 1 e ≠ 0) ∧
      ¬ ∃ x, y 1 x = 0 ∧ IsMinOn cost {e | y 1 e = 0} x) ∧
    (∀ {E : Type} [MetricSpace E] [Nonempty E] {n : ℕ}
      (path : Set.Icc (0 : ℝ) 1 → E → EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)) (cost : E → ℝ),
      (∀ e, path ⟨0, le_rfl, zero_le_one⟩ e = 0) →
      Continuous (path ⟨1, zero_le_one, le_rfl⟩) →
      Continuous cost → (∀ e, 0 ≤ cost e) →
      (∀ r, IsCompact {e | cost e ≤ r}) →
      let P := penalty path b cost
      let endpt := path ⟨1, zero_le_one, le_rfl⟩
      (∃ q : ℕ → E, ∀ k, IsMinOn (P k) Set.univ (q k)) ∧
      ∀ q : ℕ → E, (∀ k, IsMinOn (P k) Set.univ (q k)) →
        ((¬ ∃ e, endpt e = b) ∧ Tendsto (fun k => P k (q k)) atTop atTop) ∨
        (∃ x, endpt x = b ∧ IsMinOn cost {e | endpt e = b} x ∧
          (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (q ∘ φ) atTop (𝓝 x)) ∧
          Tendsto (endpt ∘ q) atTop (𝓝 b) ∧
          Tendsto (fun k => P k (q k)) atTop (𝓝 (cost x)))) := by sorry
end OMA.S_mo_369461_c2
