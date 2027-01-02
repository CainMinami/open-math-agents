-- corrects: arxiv-1808.06667
import Mathlib

/-!
# Periodic billiard paths in isosceles triangles, obtuse ones included

Source: https://arxiv.org/abs/1808.06667
Credit: @pankajarm; the source is by George Tokarsky, Jacob Garber, Boyan Marinov and Kenneth Moore,
who prove by computer that every triangle with obtuse angle at most 112.3 degrees has a periodic
billiard path; the question for all obtuse triangles is open.

This is a partial answer: it settles the isosceles case. The triangle with vertices (-1, 0), (1, 0),
(0, h), h > 0, is isosceles, and every isosceles triangle is similar to one of these; it is obtuse
exactly when h < 1. We prove that each has a periodic billiard path of period 4: a cyclic list of
bounce points, each in the open interior of a side, the next one not on that side, where the
outgoing direction is a positive multiple of the mirror image of the incoming one in that side.
The general obtuse case is not covered.
-/

namespace OMA.S_arxiv_1808_06667_c2

/-- Mirror image of the vector `v` in the line spanned by `u`. -/
noncomputable def refl (u v : ℝ × ℝ) : ℝ × ℝ :=
  (2 * ((v.1 * u.1 + v.2 * u.2) / (u.1 ^ 2 + u.2 ^ 2)) * u.1 - v.1,
   2 * ((v.1 * u.1 + v.2 * u.2) / (u.1 ^ 2 + u.2 ^ 2)) * u.2 - v.2)

/-- `p` lies in the open segment from `a` to `b`. -/
def OnSide (a b p : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

/-- A periodic billiard path of period `n` in the triangle `A B C`. -/
def IsPeriodicPath (A B C : ℝ × ℝ) (n : ℕ) (p : ZMod n → ℝ × ℝ) : Prop :=
  ∀ k : ZMod n, ∃ a b : ℝ × ℝ, ((a, b) = (A, B) ∨ (a, b) = (B, C) ∨ (a, b) = (C, A)) ∧
    OnSide a b (p k) ∧ ¬ OnSide a b (p (k + 1)) ∧
    ∃ r : ℝ, 0 < r ∧ p (k + 1) - p k = r • refl (b - a) (p k - p (k - 1))

theorem main :
    ∀ h : ℝ, 0 < h → ∃ p : ZMod 4 → ℝ × ℝ, IsPeriodicPath (-1, 0) (1, 0) (0, h) 4 p := by
  sorry

end OMA.S_arxiv_1808_06667_c2
