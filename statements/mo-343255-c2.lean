-- corrects: mo-343255
import Mathlib

/-!
Continuous map on the simplex (applicable to fair division), https://mathoverflow.net/questions/343255
Credit: @pankajarm

`D(n)` is `stdSimplex ℝ (Fin n)`. Consider continuous `g : D(n) → D(n)` that fix every vertex, are not onto, and commute with
the exchange of the coordinates `i` and `j` on `F_i ∪ F_j` (the points with `x i = 0` or `x j = 0`). The question, read
literally, says that there is no such `g`. Proved: such a `g` exists exactly when `n ≥ 3`, and for `n ≥ 3` there is even one
that commutes with all permutations of the coordinates on the whole simplex. That "not onto" alone is too weak is Gael
Meigniez's remark; the map used is the explicit `g x = (x + t e)/(1 + n t)`, `e = (1, …, 1)`, `t = ∑ᵢ ∏_{j ≠ i} x j`.
This is a partial answer: this `g` fixes the barycenter, and the stronger version of the question, where the
barycenter is not in the image (Lev Soukhanov's answer), is not covered.
-/

namespace OMA.S_mo_343255_c2

/-- `g` is continuous, fixes the vertices and is not onto. -/
def Good {n : ℕ} (g : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n)) : Prop :=
  Continuous g ∧ (∀ (i : Fin n) (x : stdSimplex ℝ (Fin n)), x.1 = Pi.single i 1 → g x = x) ∧
    ¬ Function.Surjective g

/-- `g` commutes with the exchange of `i` and `j` on `F_i ∪ F_j`, for all `i`, `j`. -/
def FaceSymmetric {n : ℕ} (g : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n)) : Prop :=
  ∀ (i j : Fin n) (x y : stdSimplex ℝ (Fin n)), (x.1 i = 0 ∨ x.1 j = 0) →
    y.1 = x.1 ∘ Equiv.swap i j → (g y).1 = (g x).1 ∘ Equiv.swap i j

/-- `g` commutes with all permutations of the coordinates. -/
def FullySymmetric {n : ℕ} (g : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n)) : Prop :=
  ∀ (s : Equiv.Perm (Fin n)) (x y : stdSimplex ℝ (Fin n)), y.1 = x.1 ∘ s → (g y).1 = (g x).1 ∘ s

theorem main :
    (∀ n : ℕ, (∃ g : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n), Good g ∧ FaceSymmetric g) ↔ 3 ≤ n) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ g : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n), Good g ∧ FullySymmetric g) := by sorry

end OMA.S_mo_343255_c2
