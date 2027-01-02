-- corrects: mo-402181
import Mathlib

/-!
MathOverflow 402181 https://mathoverflow.net/questions/402181

For arbitrary quadratic predictors, residuals and feature gradients form a
closed autonomous system. The tangent kernel evolves with them. The equations
are pointwise, hence apply on any solution interval and for every initial weight.
The gradient flow condition tests the actual MSE along every straight line.
-/
namespace OMA.S_mo_402181_c2
open scoped RealInnerProductSpace
noncomputable section
abbrev Weight (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n m : ℕ} {X : Type}

def model (H : X → Weight n →L[ℝ] Weight n) (b : X → Weight n)
    (c : X → ℝ) (x : X) (u : Weight n) : ℝ :=
  ⟪H x u, u⟫ / 2 + ⟪b x, u⟫ + c x

def mse (x : Fin m → X) (y : Fin m → ℝ) (f : X → Weight n → ℝ)
    (u : Weight n) : ℝ :=
  (∑ i, (f (x i) u - y i)^2) / m

def velocity (r : Fin m → ℝ) (g : Fin m → Weight n) : Weight n :=
  (-2 / (m : ℝ)) • ∑ j, r j • g j

theorem main : ∀ (n m : ℕ) (_ : 0 < m) (X : Type)
    (x : Fin m → X) (y : Fin m → ℝ)
    (H : X → Weight n →L[ℝ] Weight n) (b : X → Weight n) (c : X → ℝ),
    (∀ z u v, ⟪H z u, v⟫ = ⟪u, H z v⟫) →
    ∀ (w : ℝ → Weight n) (t : ℝ) (v : Weight n), HasDerivAt w v t →
    (∀ d : Weight n, HasDerivAt
      (fun a : ℝ => mse x y (model H b c) (w t + a • d)) ⟪-v, d⟫ 0) →
    let r := fun s i => model H b c (x i) (w s) - y i
    let g := fun s i => H (x i) (w s) + b (x i)
    let K := fun s i j => ⟪g s i, g s j⟫
    let V := velocity (r t) (g t)
    v = V ∧
    (∀ i, HasDerivAt (fun s => r s i)
      ((-2 / (m : ℝ)) * ∑ j, K t i j * r t j) t) ∧
    (∀ i, HasDerivAt (fun s => g s i) (H (x i) V) t) ∧
    (∀ i j, HasDerivAt (fun s => K s i j)
      (⟪H (x i) V, g t j⟫ + ⟪g t i, H (x j) V⟫) t) := by sorry

end
end OMA.S_mo_402181_c2
