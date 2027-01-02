-- corrects: arxiv-1810.03358
import Mathlib

/-!
Algorithms for local optimization of OPLS energy for large protein structures
(P. Yakovlev, A. Anikin, O. Bolshakova, A. Gasnikov, A. Gornov, T. Ermak), https://arxiv.org/abs/1810.03358
Credit: @pankajarm

A convergence guarantee for the local problem from a good starting point, in any dimension (3N coordinates for
N atoms). If the energy `E` has an `L`-Lipschitz gradient, is bounded below by `Einf`, and satisfies the
Polyak-Lojasiewicz inequality `2 μ (E x - Einf) ≤ ‖∇E x‖²` on the sublevel set of the starting point `x₀`,
then plain gradient descent with step `1 / L`: (1) has `E - Einf` falling at least by the factor `1 - μ / L` per
step; (2) has iterates converging to a point `x⋆` with `E x⋆ = Einf`, at distance at most
`√(2 (E x₀ - Einf) / L) · r^t / (1 - r)` after `t` steps, where `r = √(1 - μ / L)`.
This is a background result (standard, after Polyak 1963). It does not check the hypotheses for the OPLS force
field, and it does not compare the methods of the paper.
-/

namespace OMA.S_arxiv_1810_03358_c2

/-- Gradient descent with step `1 / L` from `x₀`. -/
noncomputable def gd {m : ℕ} (E : EuclideanSpace ℝ (Fin m) → ℝ) (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => x₀
  | t + 1 => gd E L x₀ t - L⁻¹ • gradient E (gd E L x₀ t)

theorem main :
    ∀ (m : ℕ) (E : EuclideanSpace ℝ (Fin m) → ℝ) (L μ Einf : ℝ) (x₀ : EuclideanSpace ℝ (Fin m)),
      0 < μ → μ ≤ L → Differentiable ℝ E →
      (∀ x y, ‖gradient E x - gradient E y‖ ≤ L * ‖x - y‖) → (∀ x, Einf ≤ E x) →
      (∀ x, E x ≤ E x₀ → 2 * μ * (E x - Einf) ≤ ‖gradient E x‖ ^ 2) →
      (∀ t, E (gd E L x₀ t) - Einf ≤ (1 - μ / L) ^ t * (E x₀ - Einf)) ∧
      ∃ xs, Filter.Tendsto (gd E L x₀) Filter.atTop (nhds xs) ∧ E xs = Einf ∧
        ∀ t, ‖gd E L x₀ t - xs‖ ≤
          √(2 * (E x₀ - Einf) / L) * √(1 - μ / L) ^ t / (1 - √(1 - μ / L)) := by sorry

end OMA.S_arxiv_1810_03358_c2
