import OMAStatements.S_oeis_a366190

-- Reduction oeis-a366190.R1 of A366190: Minimal lengths of prime knots formed by orthogonal unit line segments of the cubic lattice.
-- Credit: @adavidzh

namespace OMA.R_oeis_a366190_R1
open OMA.S_oeis_a366190
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 40 ≤ n → Even n →
    ∃ v : Fin n → LatticePoint,
      LatticePolygon v ∧ IsPrimeKnot (latticeCurve v) ∧
      ∀ (m : ℕ) (w : Fin m → LatticePoint),
        LatticePolygon w → AmbientIsotopic (latticeCurve v) (latticeCurve w) → n ≤ m

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 40 ≤ n → Even n →
    ∃ v : Fin n → LatticePoint,
      LatticePolygon v ∧ IsPrimeKnot (latticeCurve v) ∧
      ∀ (m : ℕ) (w : Fin m → LatticePoint),
        LatticePolygon w → AmbientIsotopic (latticeCurve v) (latticeCurve w) → n ≤ m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a366190.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a366190_R1
