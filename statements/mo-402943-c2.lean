-- corrects: mo-402943
import Mathlib

/-! https://mathoverflow.net/questions/402943

We interpret the ambiguous data as the full initial trace u(0,x) = u₀(x)
on three-space, and the first denominators in (a),(b) as spatial x₁
derivatives as in (c). We answer the general uniqueness question negatively
by exhibiting smooth nonconstant data with two global smooth evolutions.
-/

namespace OMA.S_mo_402943_c2

abbrev V := Fin 3 → ℝ
abbrev Field := ℝ × V → V

noncomputable def D (i : Fin 3) (f : ℝ × V → ℝ) (z : ℝ × V) : ℝ :=
  deriv (fun h : ℝ => f (z.1, z.2 + Pi.single i h)) 0

def Sol (μ : ℝ) (u₀ : V → V) (u : Field) : Prop :=
  ContDiff ℝ ⊤ u ∧ (∀ x : V, u (0, x) = u₀ x) ∧ ∀ z : ℝ × V,
  (deriv (fun t => ∑ i, (u (t, z.2) i)^2) z.1 =
    μ * ∑ i, u z i * D i (D i (fun y => u y i)) z) ∧
  (0 = ∑ i, D i (fun y => u y i) z) ∧
  (0 = u z 0 * (u z 1 * D 2 (fun y => u y 2) z - u z 2 * D 1 (fun y => u y 1) z) +
       u z 1 * (u z 0 * D 2 (fun y => u y 2) z - u z 2 * D 0 (fun y => u y 0) z) +
       u z 2 * (u z 0 * D 1 (fun y => u y 1) z - u z 1 * D 0 (fun y => u y 0) z))

theorem main : ∀ μ : ℝ, ∃ u₀ : V → V, ContDiff ℝ ⊤ u₀ ∧
    (∃ x y, u₀ x ≠ u₀ y) ∧ ∃ u w : Field, Sol μ u₀ u ∧ Sol μ u₀ w ∧ u ≠ w := by
  sorry

end OMA.S_mo_402943_c2
