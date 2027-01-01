-- corrects: mo-427079
import Mathlib

/-!
MathOverflow 427079. The proposed gluing uses multiplication by u = f₂/f₁
as a coordinate ring automorphism. On the actual principal open intersection
this is a unit, but multiplication by it cannot even be a unital endomorphism.
We allow arbitrary integral weights, in particular pᵢ - nj - a + 1.
The two weight-one equations already imply the two coprimality conditions.
The four indices are ordered as numerator, denominator for each chart.
-/

namespace OMA.S_mo_427079_c2

open MvPolynomial

abbrev Coord (N : ℕ) := Fin N × Fin N

noncomputable def overlap {N : ℕ} (i : Fin 4 ↪ Coord N) : MvPolynomial (Coord N) ℂ :=
  X (i 0) * X (i 1) * X (i 2) * X (i 3)

abbrev Sections {N : ℕ} (i : Fin 4 ↪ Coord N) := Localization.Away (overlap i)

noncomputable def x {N : ℕ} (i : Fin 4 ↪ Coord N) (j : Fin 4) : Sections i :=
  algebraMap (MvPolynomial (Coord N) ℂ) (Sections i) (X (i j))

theorem main : ∀ (N : ℕ) (i : Fin 4 ↪ Coord N) (w : Coord N → ℤ)
    (a b c d : ℕ),
    a * w (i 0) - b * w (i 1) = 1 →
    c * w (i 2) - d * w (i 3) = 1 →
    ∃ u : Sections i, IsUnit u ∧
      u * (x i 3 ^ d * x i 0 ^ a) = x i 2 ^ c * x i 1 ^ b ∧
      ¬ ∃ φ : Sections i →+* Sections i, ∀ r, φ r = u * r := by sorry

end OMA.S_mo_427079_c2
