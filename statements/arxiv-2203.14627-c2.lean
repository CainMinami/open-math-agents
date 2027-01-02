-- corrects: arxiv-2203.14627
import Mathlib

/-!
Composite Anderson acceleration method with dynamic window-sizes and optimized damping (K. Chen, C. Vuik),
https://arxiv.org/abs/2203.14627

Question: "The behavior and potential of the non-stationary version of Anderson acceleration methods remain an open
question."

Partial answer: convergence of the paper's two composite methods for affine contractions g(x) = M x + b on ℝ^d,
‖M‖ ≤ κ < 1, with f(x) = g(x) - x. The windows and the weights may be chosen arbitrarily at every step. `main` says:
1. the explicit damping factor of Algorithm 5 minimizes the residual ‖f(p + β(q - p))‖ over all real β;
2. additive composition (Algorithm 6, AA(m_k) + AAoptD(n_k) with weights 1 - w_k, w_k in [0,1]; w = 0 or 1 gives each
   method alone): ‖f(x_k)‖ ≤ κ^k ‖f(x_0)‖, and the iterates converge to the unique fixed point x* with
   ‖x_k - x*‖ ≤ κ^k ‖f(x_0)‖ / (1 - κ);
3. multiplicative composition (Algorithms 4 and 7, `J` inner steps, each inner loop again any additive composite):
   ‖f(x_k)‖ ≤ κ^((J+1) k) ‖f(x_0)‖.
So changing windows never destroys the Picard rate in the affine case. Not covered: nonlinear g (the paper's Theorems
1-3 are local results for it, with a boundedness assumption on the coefficients that is not needed here), and any proof
that non-stationary methods are faster than stationary ones. For a fixed window and no damping, 2 is due to Toth and
Kelley; the argument is the same. We did not check whether the version for varying windows is in the literature.
The parent only rewrote the constrained least-squares problem as an unconstrained one.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2203_14627_c2

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `p = Σ α_i x_{k-i}` and `q = Σ α_i g(x_{k-i})`, `0 ≤ i ≤ min(m,k)`, for a solution `α` of the least-squares problem
of Anderson acceleration with window `m` at step `k` of the history `x`. -/
def IsAverage {d : ℕ} (g : E d → E d) (x : ℕ → E d) (k m : ℕ) (p q : E d) : Prop :=
  ∃ α : ℕ → ℝ, ∑ i ∈ Finset.range (min m k + 1), α i = 1 ∧
    (∀ γ : ℕ → ℝ, ∑ i ∈ Finset.range (min m k + 1), γ i = 1 →
      ‖∑ i ∈ Finset.range (min m k + 1), α i • (g (x (k - i)) - x (k - i))‖ ≤
        ‖∑ i ∈ Finset.range (min m k + 1), γ i • (g (x (k - i)) - x (k - i))‖) ∧
    p = ∑ i ∈ Finset.range (min m k + 1), α i • x (k - i) ∧
    q = ∑ i ∈ Finset.range (min m k + 1), α i • g (x (k - i))

/-- The damping factor of Algorithm 5: `⟨r_p - r_q, r_p⟩ / ‖r_p - r_q‖²`, `r_p = p - g(p)`, `r_q = q - g(q)`. -/
noncomputable def optDamping {d : ℕ} (g : E d → E d) (p q : E d) : ℝ :=
  inner ℝ ((p - g p) - (q - g q)) (p - g p) / ‖(p - g p) - (q - g q)‖ ^ 2

/-- `x` is produced by the additive composition of AA with windows `m k` and AAoptD with windows `n k`, weights
`1 - w k` and `w k`. -/
def IsAdditive {d : ℕ} (g : E d → E d) (m n : ℕ → ℕ) (w : ℕ → ℝ) (x : ℕ → E d) : Prop :=
  ∀ k, ∃ p q p' q', IsAverage g x k (m k) p q ∧ IsAverage g x k (n k) p' q' ∧
    x (k + 1) = (1 - w k) • q + w k • (p' + optDamping g p' q' • (q' - p'))

theorem main : ∀ (d : ℕ) (M : E d →L[ℝ] E d) (b : E d) (κ : ℝ), ‖M‖ ≤ κ → κ < 1 →
    let g : E d → E d := fun x => M x + b
    (∀ (x : ℕ → E d) (k m : ℕ) (p q : E d), IsAverage g x k m p q → ∀ β : ℝ,
      ‖g (p + optDamping g p q • (q - p)) - (p + optDamping g p q • (q - p))‖ ≤
        ‖g (p + β • (q - p)) - (p + β • (q - p))‖) ∧
    (∃! z, g z = z) ∧
    (∀ (m n : ℕ → ℕ) (w : ℕ → ℝ) (x : ℕ → E d), (∀ k, 0 ≤ w k ∧ w k ≤ 1) → IsAdditive g m n w x →
      ∀ k, ‖g (x k) - x k‖ ≤ κ ^ k * ‖g (x 0) - x 0‖ ∧
        ∀ z, g z = z → ‖x k - z‖ ≤ κ ^ k * ‖g (x 0) - x 0‖ / (1 - κ)) ∧
    (∀ (J : ℕ) (l : ℕ → ℕ) (m n : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ) (x : ℕ → E d) (y : ℕ → ℕ → E d),
      (∀ k j, 0 ≤ w k j ∧ w k j ≤ 1) →
      (∀ k, (∃ p, IsAverage g x k (l k) p (y k 0)) ∧ IsAdditive g (m k) (n k) (w k) (y k) ∧ x (k + 1) = y k J) →
      ∀ k, ‖g (x k) - x k‖ ≤ κ ^ ((J + 1) * k) * ‖g (x 0) - x 0‖) := by sorry

end OMA.S_arxiv_2203_14627_c2
