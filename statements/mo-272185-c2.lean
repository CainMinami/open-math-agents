-- corrects: mo-272185
import Mathlib

/-!
MathOverflow 272185. We index the two-qubit basis by pairs.
The bound separates the first local component from its orthogonal complement.
It can be strictly stronger than a global unitary bound: for traceless A,
X = A ⊗ I and Y = I ⊗ A give bound zero although a swap exchanges them.
-/
namespace OMA.S_mo_272185_c2

open Matrix
open scoped Kronecker

abbrev Q := Fin 2
abbrev M := Matrix Q Q ℂ
abbrev H := Matrix (Q × Q) (Q × Q) ℂ
abbrev SU := specialUnitaryGroup Q ℂ

def su4 (X : H) : Prop := Xᴴ = -X ∧ X.trace = 0

noncomputable def component (X : H) : H :=
  (Matrix.of fun i j : Q => (X (i,0) (j,0) + X (i,1) (j,1)) / 2) ⊗ₖ (1 : M)

noncomputable def hs (X : H) : ℝ := ‖(WithLp.toLp 2 X.vec : EuclideanSpace ℂ _)‖

noncomputable def bound (X Y : H) : ℝ :=
  hs (component X) * hs (component Y) +
  hs (X - component X) * hs (Y - component Y)

noncomputable def overlap (X Y : H) (p : SU × SU) : ℂ :=
  let W := p.1.val ⊗ₖ p.2.val
  trace (Xᴴ * (Wᴴ * Y * W))

theorem main : ∀ X Y : H, su4 X → su4 Y →
    (∃ p : SU × SU, (∀ q, (overlap X Y q).re ≤ (overlap X Y p).re) ∧
      (overlap X Y p).re ≤ bound X Y) ∧
    (∃ p : SU × SU, (∀ q, ‖overlap X Y q‖ ^ 2 ≤ ‖overlap X Y p‖ ^ 2) ∧
      ‖overlap X Y p‖ ^ 2 ≤ bound X Y ^ 2) := by sorry

end OMA.S_mo_272185_c2
