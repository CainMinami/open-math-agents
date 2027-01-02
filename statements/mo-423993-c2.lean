-- corrects: mo-423993
import Mathlib

/-!
Laplace equation in a domain with a hole, https://mathoverflow.net/questions/423993
Credit: @pankajarm
This is a partial answer: it settles uniqueness and stability, and shows that existence depends on the boundary.
(1) Let Ω be any bounded open subset of R^n, n ≥ 1, whose boundary is the union of two sets Γ₁, Γ₂ (no regularity or
topological assumption). If u, v are harmonic in Ω and continuous on its closure and |u - v| ≤ ε on Γ₁ and on Γ₂, then
|u - v| ≤ ε on the closure; so there is at most one solution with u = g₁ on Γ₁ and u = g₂ on Γ₂.
(2) For the punctured unit disc, Γ₁ = {0} and Γ₂ = unit circle, the problem with constant data a on Γ₁ and b on Γ₂ has
a solution continuous up to the boundary if and only if a = b (Zaremba's classical example).
Existence for regular boundaries and general elliptic operators are not covered.
-/

namespace OMA.S_mo_423993_c2

open InnerProductSpace

/-- `u` is a classical solution: harmonic in `Ω`, continuous on the closure, equal to `g₁` on `Γ₁`, `g₂` on `Γ₂`. -/
def Solves {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω Γ₁ Γ₂ : Set E) (g₁ g₂ u : E → ℝ) : Prop :=
  HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ (∀ x ∈ Γ₁, u x = g₁ x) ∧ (∀ x ∈ Γ₂, u x = g₂ x)

theorem main :
    (∀ (n : ℕ) (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin n))), 1 ≤ n → IsOpen Ω →
      Bornology.IsBounded Ω → frontier Ω = Γ₁ ∪ Γ₂ →
      (∀ (g₁ g₂ h₁ h₂ u v : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ),
        Solves Ω Γ₁ Γ₂ g₁ g₂ u → Solves Ω Γ₁ Γ₂ h₁ h₂ v →
        (∀ x ∈ Γ₁, |g₁ x - h₁ x| ≤ ε) → (∀ x ∈ Γ₂, |g₂ x - h₂ x| ≤ ε) →
        ∀ x ∈ closure Ω, |u x - v x| ≤ ε) ∧
      (∀ g₁ g₂ u v : EuclideanSpace ℝ (Fin n) → ℝ,
        Solves Ω Γ₁ Γ₂ g₁ g₂ u → Solves Ω Γ₁ Γ₂ g₁ g₂ v → Set.EqOn u v (closure Ω))) ∧
    (frontier (Metric.ball (0 : ℂ) 1 \ {0}) = {0} ∪ Metric.sphere 0 1 ∧
      ∀ a b : ℝ, (∃ u : ℂ → ℝ, Solves (Metric.ball (0 : ℂ) 1 \ {0}) {0} (Metric.sphere 0 1)
        (fun _ => a) (fun _ => b) u) ↔ a = b) := by sorry

end OMA.S_mo_423993_c2
