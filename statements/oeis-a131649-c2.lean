-- corrects: oeis-a131649
import Mathlib

/-!
A131649 (https://oeis.org/A131649). The offset is 3 and the entry's
Mathematica programs run through cycle orders 3, 5, 7, ... .
We interpret distinctness up to cycle automorphisms, with the two colors
distinguished. This gives 4 classes for the triangle and 8 for the pentagon.
The entry does not specify any additional restriction on improper colorings.
-/

namespace OMA.S_oeis_a131649_c2

open PowerSeries

/-- Edge i joins i to i+1 in the cycle of order m. Improper means that
some two consecutive edges have the same color, including across the wrap. -/
def Improper {m : ℕ} (c : ZMod m → Bool) : Prop :=
  ∃ i : ZMod m, c i = c (i + 1)

/-- All images under the symmetries of the cycle. On edge indices the
rotations act by i ↦ t+i and the reflections by i ↦ t-i. -/
def orbit {m : ℕ} (c : ZMod m → Bool) : Set (ZMod m → Bool) :=
  Set.range (fun g : ZMod m × Bool => fun i => c (if g.2 then g.1 - i else g.1 + i))

/-- Count the distinct orbits of improper edge colorings at index n ≥ 3. -/
noncomputable def a (n : ℕ) : ℤ :=
  Nat.card (Set.range (fun c : {c : ZMod (2 * (n - 3) + 3) → Bool // Improper c} =>
    orbit c.val))

/-- Both conjectures, with the generating function starting at the offset
and its denominator cleared. -/
theorem main :
    (PowerSeries.mk (fun k => a (k + 3)) * (X - 1) ^ 3 =
      (4 * (X - 1) ^ 3 + 2 * X * ((X - 2) ^ 2 * X - 4) : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 4 < n → a n = 3 * (n : ℤ) ^ 2 - 17 * n + 26) := by sorry

end OMA.S_oeis_a131649_c2
