-- corrects: mo-368780-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/368780

This statement supersedes `mo-368780-c2` by establishing global convergence of the
alternating method, its exact convergence rate in every parameter regime, and a
necessary and sufficient condition for its limit to minimize the objective.
The earlier edition `mo-368780-c2` only showed that global convergence to the
infimum fails (via a stationary non-optimal point) without analyzing whether
runs converge or at what rate.

For the optimization problem
  `min_{A, B} ‖I - Aᵀ X B‖_F² + λ ‖B‖_F²`  subject to  `‖A‖_F² ≤ ρ`
with `λ > 0`, `ρ > 0`, `X ∈ ℝ^{p × q}` (`p > 0`), `A ∈ ℝ^{p × r}`, `B ∈ ℝ^{q × r}`,
each iteration computes:
- Step 1 (`∂φ/∂B = 0`): `B_k = (Xᵀ A_k A_kᵀ X + λ I)⁻¹ Xᵀ A_k`.
- Step 2 (`∂φ/∂A = 0` with projection onto `‖A‖_F² ≤ ρ`):
  `A_raw = (X B_k B_kᵀ Xᵀ)⁻¹ X B_k`, scaled by `d_k ≥ 1` so `‖A_{k+1}‖_F² ≤ ρ`
  with `d_k = 1` or `‖A_{k+1}‖_F² = ρ`.
  (The source omits the transpose on the trailing `X` in Step 2; `X B Bᵀ Xᵀ` is
  the exact normal matrix of `∂φ/∂A = 0` and coincides with `X B Bᵀ X` whenever
  `X` is symmetric.)

For every well-defined run:
1. `X Xᵀ` is invertible with `t = tr((X Xᵀ)⁻¹) > 0`, and `(A_k, B_k)` converges
   to a fixed point `(A_*, B_*)` on the sphere `‖A_*‖_F² = ρ`, with objective
   values converging to `φ(A_*, B_*)`.
2. Setting `rate = |ρ - λ t| / (ρ + λ t) ∈ [0, 1)`:
   - If `ρ ≠ λ t` (`0 < rate < 1`), convergence is Q-linear with rate `rate`:
     `‖A_k - A_*‖_F² ≤ C rate^(2k)`, `‖B_k - B_*‖_F² ≤ C rate^(2k)`, and
     `|φ(A_k, B_k) - φ(A_*, B_*)| ≤ C rate^k`; moreover, for every run that does
     not reach `A_*` in finitely many steps, the exact asymptotic squared-norm
     ratios satisfy `‖A_{k+1} - A_*‖_F² / ‖A_k - A_*‖_F² → rate²` and
     `‖B_{k+1} - B_*‖_F² / ‖B_k - B_*‖_F² → rate²`.
   - If `ρ = λ t` (`rate = 0`), convergence is Q-quadratic:
     `‖A_{k+1} - A_*‖_F² ≤ C ‖A_k - A_*‖_F⁴` and
     `‖B_{k+1} - B_*‖_F² ≤ C ‖B_k - B_*‖_F⁴` for all `k`.
3. The limit `(A_*, B_*)` is a global minimizer of `φ` subject to `‖A‖_F² ≤ ρ`
   if and only if `X Xᵀ` is a scalar multiple of the identity matrix.
-/
namespace OMA.S_mo_368780_c3
open Matrix Filter
noncomputable section

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def sq {m n : ℕ} (A : Mat m n) : ℝ := ∑ i, ∑ j, A i j ^ 2

def cost {p q r : ℕ} (X : Mat p q) (lam : ℝ) (A : Mat p r) (B : Mat q r) : ℝ :=
  sq (1 - Aᵀ * X * B) + lam * sq B

def step {p q r : ℕ} (X : Mat p q) (lam rho : ℝ)
    (A : Mat p r) (B : Mat q r) (C : Mat p r) : Prop :=
  let G := Xᵀ * A * Aᵀ * X + lam • (1 : Mat q q)
  let H := X * B * Bᵀ * Xᵀ
  ∃ (U : Mat q q) (V : Mat p p), U * G = 1 ∧ G * U = 1 ∧ B = U * Xᵀ * A ∧
    V * H = 1 ∧ H * V = 1 ∧
    ∃ d : ℝ, 1 ≤ d ∧ V * X * B = d • C ∧ sq C ≤ rho ∧ (d = 1 ∨ sq C = rho)

theorem main : ∀ (p q r : ℕ) (_ : 0 < p) (X : Mat p q) (lam rho : ℝ),
    0 < lam → 0 < rho → ∀ (A : ℕ → Mat p r) (B : ℕ → Mat q r), sq (A 0) ≤ rho →
    (∀ k, step X lam rho (A k) (B k) (A (k + 1))) →
    ∃ (M_inv : Mat p p), M_inv * (X * Xᵀ) = 1 ∧ (X * Xᵀ) * M_inv = 1 ∧
      let t := Matrix.trace M_inv
      let rate := |rho - lam * t| / (rho + lam * t)
      0 < t ∧ 0 ≤ rate ∧ rate < 1 ∧
      ∃ (A_star : Mat p r) (B_star : Mat q r),
        sq A_star = rho ∧
        step X lam rho A_star B_star A_star ∧
        Tendsto (fun k => sq (A k - A_star)) atTop (nhds 0) ∧
        Tendsto (fun k => sq (B k - B_star)) atTop (nhds 0) ∧
        Tendsto (fun k => cost X lam (A k) (B k)) atTop (nhds (cost X lam A_star B_star)) ∧
        (rho ≠ lam * t →
          (∃ C : ℝ, 0 < C ∧ ∀ k,
            sq (A k - A_star) ≤ C * rate ^ (2 * k) ∧
            sq (B k - B_star) ≤ C * rate ^ (2 * k) ∧
            |cost X lam (A k) (B k) - cost X lam A_star B_star| ≤ C * rate ^ k) ∧
          ((∀ k, A k ≠ A_star) →
            Tendsto (fun k => sq (A (k + 1) - A_star) / sq (A k - A_star)) atTop (nhds (rate ^ 2)) ∧
            Tendsto (fun k => sq (B (k + 1) - B_star) / sq (B k - B_star)) atTop (nhds (rate ^ 2)))) ∧
        (rho = lam * t →
          ∃ C : ℝ, 0 < C ∧ ∀ k,
            sq (A (k + 1) - A_star) ≤ C * sq (A k - A_star) ^ 2 ∧
            sq (B (k + 1) - B_star) ≤ C * sq (B k - B_star) ^ 2) ∧
        ((∀ (P : Mat p r) (Q : Mat q r), sq P ≤ rho →
            cost X lam A_star B_star ≤ cost X lam P Q) ↔
          ∃ c : ℝ, X * Xᵀ = c • (1 : Mat p p)) := by
  sorry

end
end OMA.S_mo_368780_c3
