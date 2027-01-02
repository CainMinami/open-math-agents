-- corrects: mo-321989
import Mathlib

/-!
Solution to a nonlinear PDE, https://mathoverflow.net/questions/321989
Credit: @pankajarm
Partial answer: uniqueness and properties of solutions of `4 f_t f_xx = 1`; existence, which the question asks for, is
left open. A solution here is continuous on `[0,T] × [-1,1]` and has `f_t`, `f_x`, `f_xx` inside. We prove a comparison principle for
solutions concave in `x`. For the data `f(T,x) = 0`, `f(t,±1) = T - t` we prove: `f_t < 0` and `f_xx < 0` inside;
`T - t < f ≤ a(T-t) + (1-x²)/(8a)` inside for every `a ≥ 1`; `f_t` is unbounded below near `t = T` (so no solution has bounded `f_t`;
the comments by Ben McKay and the asker raise this blow-up); there is at most one solution; it is even in `x`, and for
`0 < t < T` its maximum over `x` is attained only at `x = 0`.
-/

namespace OMA.S_mo_321989_c2

open Set

/-- `f(t,x)` is continuous on `[0,T] × [-1,1]` and is a classical solution of `4 f_t f_xx = 1` on `(0,T) × (-1,1)`. -/
def Solves (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 T ×ˢ Icc (-1) 1) ∧
    ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (-1 : ℝ) 1,
      DifferentiableAt ℝ (fun s => f s x) t ∧ DifferentiableAt ℝ (f t) x ∧ DifferentiableAt ℝ (deriv (f t)) x ∧
        4 * deriv (fun s => f s x) t * deriv (deriv (f t)) x = 1

/-- The data of the question: `f(T,x) = 0` and `f(t,±1) = T - t`. -/
def HasData (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (-1 : ℝ) 1, f T x = 0) ∧ ∀ t ∈ Icc 0 T, f t 1 = T - t ∧ f t (-1) = T - t

theorem main : ∀ T : ℝ, 0 < T →
    (∀ f g : ℝ → ℝ → ℝ, Solves T f → Solves T g →
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (-1 : ℝ) 1, deriv (deriv (f t)) x < 0 ∧ deriv (deriv (g t)) x < 0) →
      (∀ x ∈ Icc (-1 : ℝ) 1, f T x ≤ g T x) →
      (∀ t ∈ Icc 0 T, f t 1 ≤ g t 1 ∧ f t (-1) ≤ g t (-1)) →
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-1 : ℝ) 1, f t x ≤ g t x) ∧
    (∀ f : ℝ → ℝ → ℝ, Solves T f → HasData T f →
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (-1 : ℝ) 1,
        deriv (fun s => f s x) t < 0 ∧ deriv (deriv (f t)) x < 0 ∧
        T - t < f t x ∧ (∀ a : ℝ, 1 ≤ a → f t x ≤ a * (T - t) + (1 - x ^ 2) / (8 * a)) ∧
        (x ≠ 0 → f t x < f t 0)) ∧
      (∀ L : ℝ, ∀ t₀ ∈ Ioo 0 T, ∃ t ∈ Ioo t₀ T, ∃ x ∈ Ioo (-1 : ℝ) 1, deriv (fun s => f s x) t < L) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-1 : ℝ) 1, f t (-x) = f t x) ∧
      (∀ g : ℝ → ℝ → ℝ, Solves T g → HasData T g → ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-1 : ℝ) 1, g t x = f t x)) := by sorry

end OMA.S_mo_321989_c2
