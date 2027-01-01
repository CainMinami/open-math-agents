-- corrects: mo-325574
import Mathlib

/-!
Uniform stability as a lifting problem (MathOverflow 325574).
The maps on the sequence group are coordinatewise before projection.
This characterizes the lifting problem for the maps arising from families
of functions, without assuming arbitrary homomorphisms have that form.
-/
namespace OMA.S_mo_325574_c2
open Filter
open scoped Topology

def UniformlyStable (Γ : Type) (G : ℕ → Type) [Group Γ] [∀ n, Group (G n)]
    [∀ n, MetricSpace (G n)] : Prop :=
  ∀ f : ∀ n, Γ → G n,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y,
      dist (f n (x * y)) (f n x * f n y) < ε) →
    ∃ g : ∀ n, Γ →* G n, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ x, dist (g n x) (f n x) < ε

theorem main :
    ∀ (Γ : Type) (G : ℕ → Type) [Group Γ] [∀ n, Group (G n)]
      [∀ n, MetricSpace (G n)],
      (∀ n (a x y : G n), dist (a * x) (a * y) = dist x y) →
      (∀ n (a x y : G n), dist (x * a) (y * a) = dist x y) →
      ∃ N : Subgroup (∀ n, G n), ∃ _ : N.Normal,
        (∀ u : ∀ n, G n, u ∈ N ↔
          Tendsto (fun n => dist (u n) 1) atTop (𝓝 0)) ∧
        (UniformlyStable Γ G ↔
          ∀ F : (ℕ → Γ) →* ((∀ n, G n) ⧸ N),
            (∃ f : ∀ n, Γ → G n, ∀ x : ℕ → Γ,
              F x = QuotientGroup.mk' N (fun n => f n (x n))) →
            ∃ L : (ℕ → Γ) →* (∀ n, G n),
              (∀ n (x y : ℕ → Γ), x n = y n → L x n = L y n) ∧
              (QuotientGroup.mk' N).comp L = F) := by sorry

end OMA.S_mo_325574_c2
