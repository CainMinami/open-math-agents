-- corrects: mo-202163
import Mathlib

namespace OMA.S_mo_202163_c2

noncomputable section
variable (k : Type) [Field k]

/-- The single defining relation yx = xy + 1, with x indexed by false. -/
def rel (a b : FreeAlgebra k Bool) : Prop :=
  a = FreeAlgebra.ι k true * FreeAlgebra.ι k false ∧
  b = FreeAlgebra.ι k false * FreeAlgebra.ι k true + 1

abbrev Weyl := RingQuot (rel k)
def x : Weyl k := RingQuot.mkAlgHom k (rel k) (FreeAlgebra.ι k false)
def y : Weyl k := RingQuot.mkAlgHom k (rel k) (FreeAlgebra.ι k true)

open LinearMap

/-- A fixed finite test on the two generators for nilpotence of the inner derivation. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (_ : Odd p) (K : Type) [Field K] [CharP K p]
    (q : Weyl K),
    IsNilpotent (mulLeft K q - mulRight K q : Module.End K (Weyl K)) ↔
      Commute (q ^ (p ^ 2)) (x K) ∧ Commute (q ^ (p ^ 2)) (y K) := by sorry

end
end OMA.S_mo_202163_c2
