-- corrects: mo-92098
import Mathlib

/-!
Radial part for O(n) invariant differential operators acting on symmetric matrices, https://mathoverflow.net/questions/92098
Credit: @pankajarm
Partial answer: part (b) for n = 2, for the operator the asker means, det(d/dx_ij) on functions of a symmetric matrix.
A symmetric 2x2 matrix has coordinates x, y (diagonal) and z (off-diagonal), and d/dx_12 = d/dx_21 = (1/2) d/dz as in Turnbull's
identity, so the operator is d_x d_y - (1/4) d_z^2. For f of class C^2 and invariant under conjugation by O(2), put
g(a,b) = f(diag(a,b)). At diag(a,b) with a ≠ b it is proved that
(1) det(d/dx_ij) f = g_ab - (1/2) (g_a - g_b)/(a - b);
(2) the Laplacian d_x^2 + d_y^2 + (1/2) d_z^2 of f equals g_aa + g_bb + (g_a - g_b)/(a - b);
(3) Cayley's identity det(d/dx_ij) det^k = k (k + 1/2) det^(k-1) holds at every symmetric 2x2 matrix, for k ≥ 1.
Left open here: n ≥ 3, general invariant operators (parts (a) and (c)), and the points with a = b in (1) and (2).
-/

namespace OMA.S_mo_92098_c2

/-- The symmetric matrix with diagonal entries x, y and off-diagonal entry z. -/
def sym (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x, z; z, y]

/-- f, a function of the symmetric matrix sym x y z, is invariant under M ↦ R M Rᵀ, R in O(2). -/
def IsInvariant (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ R ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∀ x y z x' y' z' : ℝ,
    R * sym x y z * R.transpose = sym x' y' z' → f x' y' z' = f x y z

/-- det(d/dx_ij) = d_x d_y - ((1/2) d_z)^2. -/
noncomputable def detOp (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => f s t z) y) x - 1 / 4 * deriv (deriv (fun t => f x y t)) z

/-- The Laplacian of the trace form: d_x^2 + d_y^2 + 2 ((1/2) d_z)^2. -/
noncomputable def lapOp (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  deriv (deriv (fun s => f s y z)) x + deriv (deriv (fun s => f x s z)) y
    + 1 / 2 * deriv (deriv (fun t => f x y t)) z

theorem main :
    (∀ f : ℝ → ℝ → ℝ → ℝ, ContDiff ℝ 2 (fun v : ℝ × ℝ × ℝ => f v.1 v.2.1 v.2.2) → IsInvariant f →
      ∀ g : ℝ → ℝ → ℝ, (∀ a b, g a b = f a b 0) → ∀ a b : ℝ, a ≠ b →
        detOp f a b 0 = deriv (fun s => deriv (fun t => g s t) b) a
          - 1 / 2 * ((deriv (fun s => g s b) a - deriv (fun t => g a t) b) / (a - b)) ∧
        lapOp f a b 0 = deriv (deriv (fun s => g s b)) a + deriv (deriv (fun t => g a t)) b
          + (deriv (fun s => g s b) a - deriv (fun t => g a t) b) / (a - b)) ∧
    (∀ k : ℕ, 1 ≤ k → IsInvariant (fun x y z => (sym x y z).det ^ k) ∧
      ∀ x y z : ℝ, detOp (fun x y z => (sym x y z).det ^ k) x y z =
        k * (k + 1 / 2) * (sym x y z).det ^ (k - 1)) := by sorry

end OMA.S_mo_92098_c2
