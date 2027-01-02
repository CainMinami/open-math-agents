-- corrects: mo-232888
import Mathlib

/-!
MathOverflow 232888 asks about freezing either factor of u u_x in
(1 - ∂xx) u_t + u_x + u u_x = 0. No particular stencil is specified.
We use implicit midpoint in time and centered differences in space,
without attributing this choice to the cited paper.

At one node a grid function is represented by its left, central and right
values. R is the nonlinear residual multiplied by 2 h² k. L freezes
the value U and slope S in the first variation. The exact expansion
identifies the quadratic remainder. At a constant state S = 0, freezing
the value gives precisely the variation. Freezing only the slope instead
uses L 0 S, dropping the U contribution.

For phase x + i y on the unit circle, mode gives the three neighboring
Fourier values normalized at the center. The two tests concern one-step
nonamplification. Growth for negative S need not imply failure of a
finite-time bound. Finally two distinct periodic outputs from identical
constant data rule out unconditional uniqueness and perturbation control
over all nonlinear roots. This does not assert instability of a particular
local root selection.
-/

namespace OMA.S_mo_232888_c2
noncomputable section

abbrev Grid := Fin 3 → ℂ

def mid (p q : Grid) : Grid := fun j => (p j + q j) / 2

def dx (h : ℝ) (v : Grid) : ℂ := (v 2 - v 0) / (2 * h)

def mass (h : ℝ) (v : Grid) : ℂ :=
  2 * ((h^2 + 2 : ℂ) * v 1 - v 0 - v 2)

def R (h k : ℝ) (p q : Grid) : ℂ :=
  mass h (q - p) + k * (h : ℂ) * (1 + mid p q 1) * (mid p q 2 - mid p q 0)

def L (h k : ℝ) (U S : ℂ) (p q : Grid) : ℂ :=
  mass h (q - p) + k * (h : ℂ) * ((1 + U) * (mid p q 2 - mid p q 0) +
    2 * h * S * mid p q 1)

def mode (x y : ℝ) (a : ℂ) : Grid :=
  ![(x - y * Complex.I) * a, a, (x + y * Complex.I) * a]

def step (h k : ℝ) (p q : Grid) : Prop :=
  ∀ j : Fin 3, R h k (fun i => p (i + j)) (fun i => q (i + j)) = 0

theorem main : ∀ h k : ℝ, 0 < h → 0 < k →
    (∀ (p q v w : Grid) (t : ℂ),
      R h k (p + t • v) (q + t • w) =
        R h k p q + t * L h k (mid p q 1) (dx h (mid p q)) v w +
        t^2 * k * h * mid v w 1 * (mid v w 2 - mid v w 0)) ∧
    (∀ x y : ℝ, x^2 + y^2 = 1 →
      (∀ U : ℝ, ∃! g : ℂ, L h k U 0 (mode x y 1) (mode x y g) = 0) ∧
      (∀ (U : ℝ) (g : ℂ), L h k U 0 (mode x y 1) (mode x y g) = 0 → ‖g‖ = 1) ∧
      (∀ S : ℝ, 0 ≤ S → ∃! g : ℂ, L h k 0 S (mode x y 1) (mode x y g) = 0) ∧
      (∀ (S : ℝ) (g : ℂ), L h k 0 S (mode x y 1) (mode x y g) = 0 →
        (‖g‖ ≤ 1 ↔ 0 ≤ S))) ∧
    (∀ S : ℝ, S < 0 → ∃ g : ℂ, L h k 0 S (mode 0 1 1) (mode 0 1 g) = 0 ∧ 1 < ‖g‖) ∧
    (let p : Grid := fun _ => -1
     step h k p p ∧ ∃ q : Grid, q ≠ p ∧ step h k p q ∧ ∀ i, (q i).im = 0) := by sorry

end
end OMA.S_mo_232888_c2
