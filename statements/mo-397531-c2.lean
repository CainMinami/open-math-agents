-- corrects: mo-397531
import Mathlib

/-!
MathOverflow 397531 asks about the consequences of updating position with fresh
momentum. We compare a family of direct Nyström schemes at one force evaluation
per step. The parameter θ interpolates between forward Euler on the reduced
system and the heavy-ball update. The time step h corresponds to η in the post.

We give a finite-time error bound and compare asymptotic stability in the
oscillatory regime of a quadratic loss. Optimality here concerns the per-step
energy multiplier within this family, with no universal cost model assumed.
-/
namespace OMA.S_mo_397531_c2

open Set Filter

def step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E → E) (θ h t : ℝ) (z : E × E) : E × E :=
  let a := f t z.1 z.2
  (z.1 + h • z.2 + (θ*h^2) • a, z.2 + h • a)

def orbit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E → E) (θ h : ℝ) (z : E × E) : ℕ → E × E
  | 0 => z
  | n+1 => step f θ h (n*h) (orbit f θ h z n)

def error {E : Type} [NormedAddCommGroup E] (z w : E × E) : ℝ :=
  ‖z.1 - w.1‖ + ‖z.2 - w.2‖

def energy (k α h θ : ℝ) (z : ℝ × ℝ) : ℝ :=
  k*z.1^2 + (α-θ*h*k)*z.1*z.2 + (1-θ*h*α)*z.2^2

def factor (k α h θ : ℝ) := 1-h*α+(1-θ)*h^2*k

def damped (k α : ℝ) (_t x v : ℝ) := -k*x-α*v

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ℝ → E → E → E) (x v a : ℝ → E) (T L M θ h : ℝ),
      0 ≤ L → 0 ≤ M → θ ∈ Icc 0 1 → 0 < h → h ≤ 1 →
      (∀ t ∈ Icc 0 T, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧
        a t = f t (x t) (v t) ∧ ‖a t‖ ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc t T,
        ‖v s - v t‖ ≤ M*(s-t) ∧ ‖a s - a t‖ ≤ M*(s-t)) →
      (∀ t ∈ Icc 0 T, ∀ u w y b : E,
        ‖f t u w - f t y b‖ ≤ L*(‖u-y‖ + ‖w-b‖)) →
      ∀ n : ℕ, n*h ≤ T →
        error (orbit f θ h (x 0,v 0) n) (x (n*h),v (n*h)) ≤
          3*M*h*Real.exp ((1+2*L)*T)) ∧
    (∀ k α h θ : ℝ, 0 < k → 0 < α → 0 < h → θ ∈ Icc 0 1 →
      (α-θ*h*k)^2 < 4*k*(1-θ*h*α) →
      factor k α h 1 ≤ factor k α h θ ∧
      (∀ z : ℝ × ℝ, z ≠ 0 → 0 < energy k α h θ z) ∧
      ∀ z : ℝ × ℝ, ∀ n : ℕ,
        energy k α h θ (orbit (damped k α) θ h z n) =
          factor k α h θ ^ n * energy k α h θ z) ∧
    (∀ k α h : ℝ, 0 < k → 0 < α → 0 < h → α < h*k →
      α^2 < 4*k → (α-h*k)^2 < 4*k*(1-h*α) →
      ∀ z : ℝ × ℝ, z ≠ 0 →
        Tendsto (fun n => energy k α h 0 (orbit (damped k α) 0 h z n)) atTop atTop ∧
        Tendsto (fun n => energy k α h 1 (orbit (damped k α) 1 h z n)) atTop (nhds 0)) := by sorry

end OMA.S_mo_397531_c2
