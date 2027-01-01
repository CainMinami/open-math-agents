-- corrects: mo-235369
import Mathlib

/-!
# A matrix Christoffel–Darboux formula for the shifted Hermite sum

Source: https://mathoverflow.net/questions/235369 (Julian, including Edit 2).

We give a closed expression using matrix polynomials. In dimension n+2 let T be
the upper shift with y in its top left corner, and put
v = (0, x, (x² - 1/2)/2, x³/3, (x⁴ - 3/4)/4, ...).
Write B_j for the first coordinate of H_j(T)v. Then the numerator is the
two-by-two determinant with rows (B_{n+1}, B_n) and (H_{n+1}(y), H_n(y)).
Only adjacent Hermite degrees occur on the right. The matrix size grows with n.

The entries of v give the monomial primitives with their Gaussian means removed.
This fixes the integration constant in Edit 2. The first row of T implements
the divided difference without scalar division by x-y, including on the diagonal.
-/

namespace OMA.S_mo_235369_c2

open Polynomial
noncomputable section

/-- Physicists' Hermite polynomials. -/
def H : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 2 * X
  | k + 2 => C 2 * (X * H (k + 1)) - C (2 * ((k : ℝ) + 1)) * H k

/-- Moments of the probability density exp(-t²)/√π. -/
def moment (j : ℕ) : ℝ :=
  if j % 2 = 0 then ((j - 1).doubleFactorial : ℝ) / 2 ^ (j / 2) else 0

/-- Coordinates of the vector of centered primitives, indexed from zero. -/
def coord (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (x ^ (j + 1) - moment (j + 1)) / ((j : ℝ) + 1)

/-- The matrix with T₀₀ = y, Tᵢ,ᵢ₊₁ = 1, all other entries zero. -/
def T (n : ℕ) (y : ℝ) : Module.End ℝ (Fin (n + 2) → ℝ) where
  toFun v i := (if i.val = 0 then y * v 0 else 0) +
    if h : i.val + 1 < n + 2 then v ⟨i.val + 1, h⟩ else 0
  map_add' u v := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' a v := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-- First coordinate of a polynomial in T applied to the explicit vector v. -/
def B (n : ℕ) (x y : ℝ) (p : ℝ[X]) : ℝ :=
  (aeval (T n y) p) (fun i => coord x i.val) 0

/-- A closed matrix expression for the original F_n with shifted factorial. -/
theorem main :
    ∀ (n : ℕ) (x y : ℝ),
      ∑ k ∈ Finset.range (n + 1), (H (k + 1)).eval x * (H k).eval y /
        (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) =
      (B n x y (H (n + 1)) * (H n).eval y - B n x y (H n) * (H (n + 1)).eval y) /
        (2 ^ (n + 1) * (n.factorial : ℝ)) := by
  sorry

end
end OMA.S_mo_235369_c2
