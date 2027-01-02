-- corrects: mo-324359
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.RingTheory.Ideal.Defs

/-!
Blocksum induces a unital H-space structure on the space of Fredholm operators, https://mathoverflow.net/questions/324359
Credit: @pankajarm
The earlier statement concerns index additivity. The question asks for a global homotopy.
In a real operator algebra use a parametrix modulo a two-sided ideal for Fredholmness.
With u the first summand inclusion and p its projection, block sum with the identity
preserves Fredholmness. On all ideal perturbations of the identity we give a straight-line
homotopy fixing the identity, with a joint continuity estimate for any norm making the
corner map contractive. This includes the finite-rank ideal. We do not construct a
homotopy on the full Fredholm space or formalize the analytic Fredholm criterion.
-/

namespace OMA.S_mo_324359_c2

variable {R : Type} [Ring R]

def Fred (I : Ideal R) (A : R) : Prop :=
  ∃ B : R, A * B - 1 ∈ I ∧ B * A - 1 ∈ I

def block (u p A : R) : R := 1 + u * (A - 1) * p

noncomputable def path [Algebra ℝ R] (u p A : R) (t : ℝ) : R :=
  A + t • (block u p A - A)

theorem main :
    ∀ (R : Type) [Ring R] [Algebra ℝ R] (I : Ideal R) [I.IsTwoSided] (u p : R),
    p * u = 1 →
    (∀ A : R, Fred I A → Fred I (block u p A)) ∧
    (∀ A : R, path u p A 0 = A ∧ path u p A 1 = block u p A) ∧
    (∀ t, path u p 1 t = 1) ∧
    (∀ A : R, A - 1 ∈ I → ∀ t, path u p A t - 1 ∈ I ∧ Fred I (path u p A t)) ∧
    ∀ N : R → ℝ, (∀ x y, N (x + y) ≤ N x + N y) →
      (∀ (t : ℝ) x, N (t • x) = |t| * N x) →
      (∀ x, N (u * x * p) ≤ N x) →
      ∀ (A B : R) (t s : ℝ), 0 ≤ t → t ≤ 1 →
        N (path u p A t - path u p B s) ≤
          N (A - B) + |t - s| * N (block u p B - B) := by sorry

end OMA.S_mo_324359_c2
