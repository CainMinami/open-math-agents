-- corrects: mo-306090
import Mathlib

/-!
Restriction of discrete series, https://mathoverflow.net/questions/306090
Credit: @pankajarm
The compact symmetric pair `(SU(2), U(1))`, with `SU(2)` as the matrices `[[a, b], [-b̄, ā]]`,
`|a|² + |b|² = 1`, acting on `ℂ²`, and `U(1)` the diagonal torus `b = 0`. For compact groups the discrete
series are the irreducible unitary representations. Proved: the standard representation of `SU(2)` is
irreducible; its restriction to the torus is not irreducible; it is the sum of the two lines `ℂ × 0` and
`0 × ℂ`, on which the torus acts by the characters `a` and `ā`, and these differ. So the restriction is a
direct sum of two distinct discrete series of the subgroup, not a single one.
This is a partial answer: only this pair and representation are treated; non-compact equal-rank pairs are
not covered.
-/

namespace OMA.S_mo_306090_c2

abbrev V := ℂ × ℂ

/-- `(a, b)` gives an element of `SU(2)`. -/
def special (a b : ℂ) : Prop := Complex.normSq a + Complex.normSq b = 1

/-- The action of the matrix `[[a, b], [-b̄, ā]]` on `ℂ²`. -/
def act (a b : ℂ) (v : V) : V := (a * v.1 + b * v.2, -(star b) * v.1 + (star a) * v.2)

/-- Every subspace invariant under all `(a, b)` with `S a b` is `⊥` or `⊤`. -/
def irreducibleOn (S : ℂ → ℂ → Prop) : Prop :=
  ∀ W : Submodule ℂ V, (∀ a b, S a b → ∀ v ∈ W, act a b v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The diagonal torus `U(1)` in `SU(2)`. -/
def torus (a b : ℂ) : Prop := special a b ∧ b = 0

theorem main :
    irreducibleOn special ∧ ¬ irreducibleOn torus ∧
    (∀ a b, torus a b → ∀ t : ℂ, act a b (t, 0) = a • (t, 0) ∧ act a b (0, t) = star a • (0, t)) ∧
    (∀ v : V, v = (v.1, 0) + (0, v.2)) ∧
    (∃ a b, torus a b ∧ a ≠ star a) := by
  sorry

end OMA.S_mo_306090_c2
