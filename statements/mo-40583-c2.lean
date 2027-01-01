-- corrects: mo-40583
import Mathlib

/-!
# A partition problem
https://mathoverflow.net/questions/40583

We give a finite arithmetic criterion for question 1 and a recurrence for
question 2. The criterion uses a weighted directed graph on a rectangular
box. A step removes k copies of a cell, with weight 1/m at remaining size m.
At size zero the walk stays put. Thus the test needs only rational matrix
powers of explicitly specified dimensions, with no solution counts as input.
-/

namespace OMA.S_mo_40583_c2

abbrev Cell (d : ℕ) := {p : Fin (d+1) × Fin (d+1) // p.1.val + p.2.val ≤ d}

def Sol (d n x y : ℕ) : Set (Cell d → ℕ) :=
  {a | ∑ c, c.val.1.val * a c = x ∧ ∑ c, c.val.2.val * a c = y ∧ ∑ c, a c = n}

noncomputable def omega (d n x y : ℕ) : ℕ := (Sol d n x y).ncard

abbrev Box (n x y : ℕ) := Fin (n+1) × Fin (x+1) × Fin (y+1)

def edge (d : ℕ) {n x y : ℕ} (u v : Box n x y) : ℚ :=
  if u.1.val = 0 then (if u = v then 1 else 0)
  else (∑ c : Cell d, ∑ r ∈ Finset.range u.1.val,
    if v.1.val + (r+1) = u.1.val ∧
       v.2.1.val + c.val.1.val * (r+1) = u.2.1.val ∧
       v.2.2.val + c.val.2.val * (r+1) = u.2.2.val then (1 : ℚ) else 0) / u.1.val

def test (d n x y : ℕ) : ℚ :=
  ((Matrix.of (edge d) : Matrix (Box n x y) (Box n x y) ℚ) ^ n)
    (Fin.last n, Fin.last x, Fin.last y) (0, 0, 0)

/-- Sum over smaller sizes, discarding steps that overshoot either coordinate. -/
noncomputable def lower (d n x y : ℕ) : ℕ :=
  ∑ c : Cell d, ∑ r ∈ Finset.range n,
    if c.val.1.val * (r+1) ≤ x ∧ c.val.2.val * (r+1) ≤ y then
      omega d (n-(r+1)) (x-c.val.1.val*(r+1)) (y-c.val.2.val*(r+1)) else 0

theorem main : ∀ d n x y : ℕ,
    (omega d n x y = omega n d x y ↔ test d n x y = test n d x y) ∧
    (n*d * omega d n x y + n * lower n d x y =
      n*d * omega n d x y + d * lower d n x y) ∧
    n * omega d n x y = lower d n x y ∧
    omega d 0 x y = (if x = 0 ∧ y = 0 then 1 else 0) := by sorry

end OMA.S_mo_40583_c2
