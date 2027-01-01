-- corrects: mo-507083
import Mathlib

/-! Source: https://mathoverflow.net/questions/507083 -/

namespace OMA.S_mo_507083_c2

open MvPolynomial

/-- The four strip normals of an octagon give a degree-four example.
At scale t = 6 the strip intersection is explicitly a sum of four segments.
On each supporting hyperplane the restriction factors as prescribed by
the all-positive symmetric sign matrix. The ambient quartic does not
factor into four real homogeneous linear forms. -/
theorem main :
    let x : MvPolynomial (Fin 3) ℝ := X 0
    let y : MvPolynomial (Fin 3) ℝ := X 1
    let t : MvPolynomial (Fin 3) ℝ := X 2
    let L : Fin 4 → MvPolynomial (Fin 3) ℝ :=
      ![C 3 * x, C 3 * y, C 2 * (x + y), C 2 * (x - y)]
    ∃ F : MvPolynomial (Fin 3) ℝ,
      F.IsHomogeneous 4 ∧ F.totalDegree = 4 ∧
      ((∀ a b : ℝ, (∀ i, |eval ![a, b, 0] (L i)| ≤ 6) ↔
        ∃ u v p q : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ |p| ≤ 1/2 ∧ |q| ≤ 1/2 ∧
          a = u + p + q ∧ b = v + p - q)) ∧
      (∀ a b : ℝ, eval ![a, b, 0] F = 2 * ∏ j, eval ![a, b, 0] (L j)) ∧
      (∀ z : Fin 3 → ℝ, ∀ i,
        (eval z (L i + t) = 0 → eval z F = ∏ j, eval z (L j - t)) ∧
        (eval z (L i - t) = 0 → eval z F = ∏ j, eval z (L j + t))) ∧
      ¬ ∃ (c : ℝ) (a b d : Fin 4 → ℝ),
        F = C c * ∏ i, (C (a i) * x + C (b i) * y + C (d i) * t) := by sorry

end OMA.S_mo_507083_c2
