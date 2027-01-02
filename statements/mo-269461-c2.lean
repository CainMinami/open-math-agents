-- corrects: mo-269461
import Mathlib

namespace OMA.S_mo_269461_c2
open AlgebraicGeometry CategoryTheory MvPolynomial
noncomputable local instance standardGrading (σ k : Type) [Field k] :
    GradedAlgebra (homogeneousSubmodule σ k) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := k)

/-! 射影空间取标准分次多项式环的 Proj。结构态射由常数多项式给出。
有限型用 LocallyOfFiniteType 与 QuasiCompact 表示。 -/
noncomputable def projectiveSpaceMap (k : Type) [Field k] (n : ℕ) :
    Proj (homogeneousSubmodule (Fin (n+1)) k) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
    ({ toFun := fun x => ⟨C x, isHomogeneous_C _ x⟩
       map_one' := Subtype.ext (map_one C)
       map_zero' := Subtype.ext (map_zero C)
       map_add' := fun x y => Subtype.ext (map_add C x y)
       map_mul' := fun x y => Subtype.ext (map_mul C x y) } :
      k →+* ↥(homogeneousSubmodule (Fin (n+1)) k 0)))

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k]
    (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p],
    (∃ (n : ℕ) (i : X ⟶ Proj (homogeneousSubmodule (Fin (n+1)) k)),
      IsClosedImmersion i ∧ i ≫ projectiveSpaceMap k n = p) →
    ∃ (Y : Scheme.{0}) (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X),
      IsAffine Y ∧ IsIntegral Y ∧ IsSeparated q ∧ LocallyOfFiniteType q ∧
      QuasiCompact q ∧ f ≫ p = q ∧ Surjective f := by sorry

end OMA.S_mo_269461_c2
