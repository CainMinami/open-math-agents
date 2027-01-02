-- corrects: mo-434028
import Mathlib

/-!
Colouring Gaussian integers according to a numeral system based on powers of -1+i,
https://mathoverflow.net/questions/434028
Credit: @pankajarm
The digit algorithm is modelled by `digit z = (Re z + Im z) mod 2` and `step z = (z - digit z)/(-1+i)` (written out
in coordinates; the first conjunct checks `z = (-1+i)·step z + digit z`). `Reaches z u` says the algorithm started
at `z ≠ 0` stops at the unit `u`. `main` proves that every nonzero `z` reaches exactly one unit, so the colouring is
well defined, and that feature 1 holds exactly, with no colour permutation: `(-1+i)z` has the same colour as `z`.
This is a partial answer: features 2 (infinite components) and 3 (order-3 symmetry) are not covered.
-/

namespace OMA.S_mo_434028_c2

/-- The base `-1+i`. -/
def b : GaussianInt := ⟨-1, 1⟩

/-- The four units `1, -1, i, -i`. -/
def units : Set GaussianInt := {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}

/-- The digit `t = Re z + Im z mod 2`. -/
def digit (z : GaussianInt) : ℤ := (z.re + z.im) % 2

/-- `(z - t)/(-1+i)` in coordinates: `(x + iy)(-1-i)/2 = ((-x+y) + i(-x-y))/2` with `x = Re z - t`. -/
def step (z : GaussianInt) : GaussianInt :=
  ⟨(-(z.re - digit z) + z.im) / 2, (-(z.re - digit z) - z.im) / 2⟩

/-- The algorithm started at `z` stops at the unit `u`. -/
inductive Reaches : GaussianInt → GaussianInt → Prop
  | stop (u : GaussianInt) : u ∈ units → Reaches u u
  | next (z u : GaussianInt) : z ∉ units → z ≠ 0 → Reaches (step z) u → Reaches z u

theorem main :
    (∀ z : GaussianInt, z = b * step z + (digit z : GaussianInt)) ∧
    (∀ z u : GaussianInt, Reaches z u → u ∈ units) ∧
    (∀ z : GaussianInt, z ≠ 0 → ∃! u : GaussianInt, Reaches z u) ∧
    (∀ z u : GaussianInt, Reaches (b * z) u ↔ Reaches z u) := by sorry

end OMA.S_mo_434028_c2
