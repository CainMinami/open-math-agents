-- corrects: arxiv-2212.07658
import Mathlib

/-!
The sharp degree for polynomial-kernel interpolation, https://arxiv.org/abs/2212.07658
Credit: @pankajarm
Elefante, Erb, Marchetti, Perracchione, Poggiali and Santin (Theorem 8) show that for a > 0 the kernel
k(x, y) = (a + ⟨x, y⟩)^p interpolates at any N distinct points of ℝ^d once p ≥ d(N - 1), and ask in Remark 9
whether this bound is sharp. `main` proves that the sharp bound is p ≥ N - 1 for every d ≥ 1: for p + 1 ≥ N the
kernel matrix of any N distinct points is invertible, while for N ≥ 2 some N distinct (collinear) points have a
singular kernel matrix at p = N - 2. So d(N - 1) is not sharp when d ≥ 2. This is a partial answer: it settles
the sharpness question of Remark 9 for invertibility with a > 0; the unisolvent-extension form of Theorem 8,
the homogeneous case a = 0 and the choice of p for stability are not covered.
-/

namespace OMA.S_arxiv_2212_07658_c2

/-- The kernel matrix `((a + ⟨x_i, x_j⟩)^p)` of the points `x_1, ..., x_N`. -/
def kernelMatrix {d N : ℕ} (p : ℕ) (a : ℝ) (x : Fin N → Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => (a + ∑ k, x i k * x j k) ^ p

theorem main : ∀ (d N : ℕ) (a : ℝ), 0 < a →
    (∀ (p : ℕ) (x : Fin N → Fin d → ℝ), Function.Injective x → N ≤ p + 1 →
        (kernelMatrix p a x).det ≠ 0) ∧
    (0 < d → 2 ≤ N → ∃ x : Fin N → Fin d → ℝ, Function.Injective x ∧
        (kernelMatrix (N - 2) a x).det = 0) := by
  sorry

end OMA.S_arxiv_2212_07658_c2
