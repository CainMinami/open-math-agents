-- corrects: mo-339783
import Mathlib

/-!
Maximally nodal degree 6 Fano threefolds, https://mathoverflow.net/questions/339783
Credit: @pankajarm
`main` verifies the asker's lower bound in full for the asker's explicit threefold `X = V(F, G)` in `P^5`: the singular
points of `X` are exactly the multiples of the listed `0/1` vectors, every one of them is an ordinary double point, and
there are exactly 34 of them in `P^5`. This is a partial answer: whether some other `(2,3)` complete intersection has
more than 34 nodes, and the rationality question, are not covered.
Singular means that all `2 × 2` minors of the Jacobian matrix of `(F, G)` vanish. Ordinary double point is the usual
Hessian test: the Jacobian has rank exactly 1, and the Hessian of the combination `l F + m G` whose gradient vanishes at
`x`, restricted to the common kernel of `dF` and `dG`, has only the line through `x` as its radical.
-/

namespace OMA.S_mo_339783_c2

open MvPolynomial

/-- `s = x₀ + x₁ + x₂ - x₃ - x₄ - x₅`. -/
noncomputable def s : MvPolynomial (Fin 6) ℂ := X 0 + X 1 + X 2 - X 3 - X 4 - X 5

/-- The quadric. -/
noncomputable def F : MvPolynomial (Fin 6) ℂ :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - X 3 ^ 2 - X 4 ^ 2 - X 5 ^ 2 - s ^ 2

/-- The cubic. -/
noncomputable def G : MvPolynomial (Fin 6) ℂ :=
  X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 - X 3 ^ 3 - X 4 ^ 3 - X 5 ^ 3 - s ^ 3

/-- The differential of `P` at `x`, applied to `v`. -/
noncomputable def diff (P : MvPolynomial (Fin 6) ℂ) (x v : Fin 6 → ℂ) : ℂ :=
  ∑ i, eval x (pderiv i P) * v i

/-- The Hessian form of `P` at `x`. -/
noncomputable def hess (P : MvPolynomial (Fin 6) ℂ) (x v w : Fin 6 → ℂ) : ℂ :=
  ∑ i, ∑ j, eval x (pderiv i (pderiv j P)) * v i * w j

/-- `x` represents a singular point of `X = V(F, G)`. -/
def IsSing (x : Fin 6 → ℂ) : Prop :=
  x ≠ 0 ∧ eval x F = 0 ∧ eval x G = 0 ∧ ∀ i j,
    eval x (pderiv i F) * eval x (pderiv j G) - eval x (pderiv j F) * eval x (pderiv i G) = 0

/-- The singular point `x` is an ordinary double point of `X`. -/
def IsNode (x : Fin 6 → ℂ) : Prop :=
  (∃ v, diff F x v ≠ 0 ∨ diff G x v ≠ 0) ∧
  ∃ l m : ℂ, (l ≠ 0 ∨ m ≠ 0) ∧ (∀ v, l * diff F x v + m * diff G x v = 0) ∧
    ∀ v, diff F x v = 0 → diff G x v = 0 →
      (∀ w, diff F x w = 0 → diff G x w = 0 → l * hess F x v w + m * hess G x v w = 0) →
      ∃ c : ℂ, v = c • x

/-- The `0/1` vector with coordinate `1` where `b` is true. -/
def pt (b : Fin 6 → Bool) : Fin 6 → ℂ := fun i => if b i then 1 else 0

/-- The asker's list: nonzero `0/1` vectors in which the number of `1`'s among the first three coordinates equals, or is
one more than, the number among the last three. -/
def Listed (b : Fin 6 → Bool) : Prop :=
  (∃ i, b i = true) ∧
    ((b 0).toNat + (b 1).toNat + (b 2).toNat = (b 3).toNat + (b 4).toNat + (b 5).toNat ∨
      (b 0).toNat + (b 1).toNat + (b 2).toNat = (b 3).toNat + (b 4).toNat + (b 5).toNat + 1)

theorem main :
    (∀ x, IsSing x ↔ ∃ b, ∃ c : ℂ, Listed b ∧ c ≠ 0 ∧ x = c • pt b) ∧
    (∀ x, IsSing x → IsNode x) ∧
    Nat.card {P : Projectivization ℂ (Fin 6 → ℂ) // IsSing P.rep} = 34 := by sorry

end OMA.S_mo_339783_c2
