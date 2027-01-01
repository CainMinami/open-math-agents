-- corrects: mo-508977
import Mathlib

/-!
For the matrix in https://mathoverflow.net/questions/508977, no selection
of unchanged projected roots can form an icosidodecahedron, even allowing
arbitrary translation, rotation and scale, since its vertices are cospherical.
The separate angle calculation uses the cyclic face sizes 3,5,3,5.
It makes no claim about terminology in the literature.
-/

namespace OMA.S_mo_508977_c2

abbrev Point := ℝ × ℝ × ℝ

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def col : Fin 5 → Point :=
  ![(1, phi, 0), (phi, 0, 1), (0, 1, phi), (-1, phi, 1), (phi, -1, 0)]

def opposites (x : Point) : List Point := [x, -x]

/-- Images of ±eᵢ ±eⱼ. Each unordered index pair occurs once with
each relative sign. The outer sign is supplied by opposites. -/
noncomputable def projectedD5 : List Point :=
  (opposites (col 0 + col 1) ++ opposites (col 0 - col 1) ++ opposites (col 0 + col 3)) ++
  (opposites (col 0 + col 2) ++ opposites (col 0 - col 2) ++ opposites (col 0 - col 3)) ++
  (opposites (col 0 + col 4) ++ opposites (col 1 + col 2)) ++
  (opposites (col 0 - col 4) ++ opposites (col 1 - col 2)) ++
  (opposites (col 1 + col 3) ++ opposites (col 1 - col 3)) ++
  (opposites (col 1 + col 4) ++ opposites (col 1 - col 4)) ++
  (opposites (col 2 + col 3) ++ opposites (col 2 - col 3)) ++
  (opposites (col 2 + col 4) ++ opposites (col 2 - col 4)) ++
  (opposites (col 3 + col 4) ++ opposites (col 3 - col 4))

noncomputable def radiusSq (x : Point) : ℝ := x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2

noncomputable def angle (n : ℝ) : ℝ := (n - 2) * 180 / n

theorem main :
    (∀ (V : Finset Point), V.card = 30 → (∀ x ∈ V, x ∈ projectedD5) →
      ¬ ∃ (c : Point) (r : ℝ), ∀ x ∈ V, radiusSq (x - c) = r ^ 2) ∧
    (let wedge := angle 3 + angle 5
     let deficit := 360 - 2 * wedge
     wedge = 168 ∧ deficit = 24 ∧ wedge / deficit = 7) := by
  sorry

end OMA.S_mo_508977_c2
