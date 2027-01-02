-- corrects: mo-302016
import Mathlib

/-!
Piotr Hajlasz, https://mathoverflow.net/questions/302016

Both round spheres have radius one. The author specifies at least C² in
https://mathoverflow.net/questions/302016/302022#comment752343_302022.
We use the five real coordinates of a C²
map defined near the source sphere in ambient three-space. This description
is equivalent to intrinsic C² regularity since a sphere map can be extended
by radial projection near the sphere. Its differential on tangent vectors
is computed along ambient lines. Equality of squared lengths for every
tangent vector gives an isometric immersion. On a compact source, failure
of an immersion to be an embedding is equivalent to noninjectivity.
-/

namespace OMA.S_mo_302016_c2

abbrev E := ℝ × ℝ × ℝ

def unit (p : E) : Prop := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1

noncomputable def D (f : E → ℝ) (p v : E) : ℝ :=
  deriv (fun s : ℝ => f (p.1 + s * v.1, p.2.1 + s * v.2.1, p.2.2 + s * v.2.2)) 0

theorem main :
    ∃ f g h i j : E → ℝ,
      (∀ p, unit p →
        ContDiffAt ℝ 2 f p ∧ ContDiffAt ℝ 2 g p ∧ ContDiffAt ℝ 2 h p ∧
        ContDiffAt ℝ 2 i p ∧ ContDiffAt ℝ 2 j p ∧
        f p ^ 2 + g p ^ 2 + h p ^ 2 + i p ^ 2 + j p ^ 2 = 1 ∧
        ∀ v : E, p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0 →
          D f p v ^ 2 + D g p v ^ 2 + D h p v ^ 2 + D i p v ^ 2 + D j p v ^ 2 =
            v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) ∧
      ∃ p q, unit p ∧ unit q ∧ p ≠ q ∧
        f p = f q ∧ g p = g q ∧ h p = h q ∧ i p = i q ∧ j p = j q := by sorry

end OMA.S_mo_302016_c2
