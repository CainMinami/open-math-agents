-- corrects: mo-272637
import Mathlib

/-!
Lattice Sieving in Number Field Sieve, https://mathoverflow.net/questions/272637
Credit: @pankajarm
Zimmy's two confusions about Pollard's lattice sieve, for the special-q lattice `L(q) = {(a,b) : a ≡ m b mod q}`,
q ≠ 0, with its standard (in general not reduced) basis `V₁ = (q,0)`, `V₂ = (m,1)`: `c V₁ + d V₂` always lies in
`L(q)` and every point of `L(q)` comes from exactly one `(c,d)`, so lying in the rectangle `-C ≤ c ≤ C`, `1 ≤ d ≤ D`
is a test on the coordinates read off from `(a,b)`; and no such rectangle covers `L(q)`: infinitely many points of
`L(q)` with coprime coordinates are missed.
Partial answer: smoothness is not modelled, so how many smooth pairs a given rectangle loses is not covered; the
question uses a lattice-reduced basis, for which the rectangle is a different set, and that case is not covered.
-/

namespace OMA.S_mo_272637_c2

/-- The special-`q` lattice of the number field sieve: pairs with `a ≡ m b` mod `q`. -/
def specialQ (q m : ℤ) : Set (ℤ × ℤ) := {p | q ∣ p.1 - m * p.2}

/-- The point `c V₁ + d V₂` for the basis `V₁ = (q, 0)`, `V₂ = (m, 1)` of `L(q)`. -/
def point (q m c d : ℤ) : ℤ × ℤ := (c * q + d * m, d)

/-- Pollard's sieve rectangle: `-C ≤ c ≤ C` and `1 ≤ d ≤ D`. -/
def array (q m C D : ℤ) : Set (ℤ × ℤ) :=
  {p | ∃ c d : ℤ, -C ≤ c ∧ c ≤ C ∧ 1 ≤ d ∧ d ≤ D ∧ point q m c d = p}

theorem main : ∀ q m : ℤ, q ≠ 0 →
    (∀ c d : ℤ, point q m c d ∈ specialQ q m) ∧
    (∀ p ∈ specialQ q m, ∃! cd : ℤ × ℤ, point q m cd.1 cd.2 = p) ∧
    (∀ C D : ℤ, ∀ p : ℤ × ℤ, p ∈ array q m C D ↔
      (p ∈ specialQ q m ∧ -C ≤ (p.1 - m * p.2) / q ∧ (p.1 - m * p.2) / q ≤ C ∧
        1 ≤ p.2 ∧ p.2 ≤ D)) ∧
    (∀ C D : ℤ,
      {p : ℤ × ℤ | p ∈ specialQ q m ∧ p ∉ array q m C D ∧ IsCoprime p.1 p.2}.Infinite) := by
  sorry

end OMA.S_mo_272637_c2
