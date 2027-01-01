-- corrects: mo-376318
import Mathlib

/-!
A lattice picture for Lambert's proof.  Source https://mathoverflow.net/questions/376318
Following the suggestion of David Speyer in the comments, draw the lines from O through the
convergents. Keep the *unreduced* integer vectors, so the picture also proves irrationality.

Example a = b = 1. The slash marks trace the line at angle 1 radian.

    6  ·     ·     ·     ·    /·
    5  ·     ·     ·     ·/    ·
    4  ·     ·     ·  /  ·     ·
    3  ·     ·     B     ·     ·     B = (2,3)
    2  ·     · /   ·     ·     ·
    1  ·   / A     ·     ·     ·     A = (1,1)
    0  O     ·     ·     ·     ·
       0     1     2     3     4

Continue with (9,14), (61,95), ... . For any positive a,b draw a strip of width 2ε
around the line at angle a/b. Eventually the strip contains both ends of two successive
vectors, yet the parallelogram they span has area a^(2n+1). If a nonzero lattice vector W
lay on the line, every lattice point off the line would be at least 1/|W| away, since the
parallelogram with W has integer area. The two ends would have to lie on the line together.
At π/4 the diagonal contains (1,1), so π/4 cannot be rational.
-/

namespace OMA.S_mo_376318_c2

open Filter Real
open scoped Topology

/-- Homogeneous coordinates (denominator, numerator). One step takes slope t to
a / ((2k+1)b - a t). This works through poles without dividing by zero. -/
def step (a b k : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (((2 : ℤ) * k + 1) * b * p.1 - a * p.2, a * p.1)

/-- First n steps composed with the outermost one on the left.
Applied to (1,0) this truncates a/(b - a²/(3b - a²/(5b - ...))). -/
def fraction (a b : ℕ) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | n + 1, p => fraction a b n (step a b n p)

/-- Signed area of the parallelogram spanned by two lattice vectors. -/
def area (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - p.2 * q.1

/-- Signed perpendicular distance from p to the line through O at angle θ,
computed against its unit normal (sin θ, -cos θ). -/
noncomputable def offset (θ : ℝ) (p : ℤ × ℤ) : ℝ :=
  p.1 * sin θ - p.2 * cos θ

/-- A lattice construction of Lambert's convergents, the shrinking-strip obstruction
to a rational direction, and its application to the diagonal. -/
theorem main :
    (∀ a b : ℕ, 0 < a → 0 < b →
      let θ := (a : ℝ) / b
      let P := fun n => fraction a b n (1, 0)
      (∀ n, area (P n) (P (n + 1)) = (a : ℤ) ^ (2 * n + 1)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |offset θ (P n)| < ε) ∧
      (∀ w : ℤ × ℤ, w ≠ (0, 0) → offset θ w ≠ 0) ∧
      (∀ᶠ n in atTop, (P n).1 ≠ 0) ∧
      Tendsto (fun n => ((P n).2 : ℝ) / (P n).1) atTop (𝓝 (tan θ)) ∧
      Irrational (tan θ)) ∧
    Irrational π := by sorry

end OMA.S_mo_376318_c2
