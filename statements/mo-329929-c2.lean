-- corrects: mo-329929
import Mathlib

/-!
A variant to the Stokes system and Navier-Stokes equation, https://mathoverflow.net/questions/329929
Credit: @pankajarm
Partial answer: the energy (`L²`) level for `v_t + c(x) ∇p = Δv + f`, `∇·v = g`, `v = 0` on the boundary, on the unit square,
with `c > 0` of class `C¹`, and classical solutions (`v` is `C²` and `p` is `C¹` up to the boundary). (1) If `g = 0`, then
`‖v(t)‖² ≤ C (‖v(0)‖² + ∫₀ᵀ ‖f(s)‖² ds)` for `0 ≤ t ≤ T`, in `L²` norms, with `C` depending only on `c` and `T`.
(2) For any `g`, the velocity `v` and the pressure gradient `∇p` are determined by `c, f, g` and `v(0)`.
The `W_p^{2,1}` estimates asked about, existence of solutions, smooth domains and dimension three are left open here.
-/

namespace OMA.S_mo_329929_c2

open Set

/-- Partial derivatives of a function of `(t, x, y)`. -/
noncomputable def Dt (F : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ := deriv (fun s => F s x y) t
noncomputable def Dx (F : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ := deriv (fun s => F t s y) x
noncomputable def Dy (F : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ := deriv (fun s => F t x s) y

/-- `F` is of class `C^n` in `(t, x, y)` jointly. -/
def Smooth (n : ℕ) (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ n fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2

/-- `v = (u, w)` and `p` solve the system with force `(f₁, f₂)` and divergence `g` for `0 ≤ t ≤ T` on the closed unit square,
and `v` vanishes on its boundary. -/
structure IsSolution (c : ℝ → ℝ → ℝ) (T : ℝ) (f₁ f₂ g u w p : ℝ → ℝ → ℝ → ℝ) : Prop where
  smooth : Smooth 2 u ∧ Smooth 2 w ∧ Smooth 1 p
  eq₁ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    Dt u t x y + c x y * Dx p t x y = Dx (Dx u) t x y + Dy (Dy u) t x y + f₁ t x y
  eq₂ : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    Dt w t x y + c x y * Dy p t x y = Dx (Dx w) t x y + Dy (Dy w) t x y + f₂ t x y
  div : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, Dx u t x y + Dy w t x y = g t x y
  boundary : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 → u t x y = 0 ∧ w t x y = 0

/-- The squared `L²` norm over the unit square of the vector field `(a, b)` at time `t`. -/
noncomputable def normSq (a b : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (a t x y ^ 2 + b t x y ^ 2)

theorem main : ∀ c : ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun z : ℝ × ℝ => c z.1 z.2) → (∀ x y, 0 < c x y) →
    ∀ T : ℝ, 0 < T →
    (∃ C : ℝ, ∀ f₁ f₂ u w p : ℝ → ℝ → ℝ → ℝ, Smooth 0 f₁ → Smooth 0 f₂ →
      IsSolution c T f₁ f₂ (fun _ _ _ => 0) u w p → ∀ t ∈ Icc 0 T,
        normSq u w t ≤ C * (normSq u w 0 + ∫ s in (0 : ℝ)..T, normSq f₁ f₂ s)) ∧
    (∀ f₁ f₂ g u w p u' w' p' : ℝ → ℝ → ℝ → ℝ,
      IsSolution c T f₁ f₂ g u w p → IsSolution c T f₁ f₂ g u' w' p' →
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, u 0 x y = u' 0 x y ∧ w 0 x y = w' 0 x y) →
      ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        u t x y = u' t x y ∧ w t x y = w' t x y ∧
        Dx p t x y = Dx p' t x y ∧ Dy p t x y = Dy p' t x y) := by sorry

end OMA.S_mo_329929_c2
