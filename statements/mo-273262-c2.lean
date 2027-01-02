-- corrects: mo-273262
import Mathlib

/-!
# 幺半群代数的对称性与有限表示型
https://mathoverflow.net/questions/273262

采用有限维代数表示论中对称代数的定义。由标准基可知幺半群必须有限。
在此条件下，对称性只需检验乘法表。有限表示型可以用一份候选不可分解模
清单和由它给出的维数上界来检验，允许清单有重复。
给定清单后只涉及有限多个维数，在有限域上各维数的矩阵也可穷举。
-/

namespace OMA.S_mo_273262_c2

open Module

variable (K A : Type) [Field K] [Ring A] [Algebra K A]

/-- 有限维左模，域上的作用与代数作用相容。 -/
structure FD where
  V : Type
  [group : AddCommGroup V]
  [space : Module K V]
  [act : Module A V]
  [tower : IsScalarTower K A V]
  [fd : FiniteDimensional K V]

instance FD.addGroup {k a : Type} [Field k] [Ring a] [Algebra k a] (X : FD k a) :
    AddCommGroup X.V := X.group
instance FD.vectorSpace {k a : Type} [Field k] [Ring a] [Algebra k a] (X : FD k a) :
    Module k X.V := X.space
instance FD.leftModule {k a : Type} [Field k] [Ring a] [Algebra k a] (X : FD k a) :
    Module a X.V := X.act
instance FD.scalarTower {k a : Type} [Field k] [Ring a] [Algebra k a] (X : FD k a) :
    IsScalarTower k a X.V := X.tower
instance FD.finiteDim {k a : Type} [Field k] [Ring a] [Algebra k a] (X : FD k a) :
    FiniteDimensional k X.V := X.fd

/-- 非零且没有非平凡直和分解。 -/
def Indecomp (X : FD K A) : Prop :=
  Nontrivial X.V ∧ ∀ U W : Submodule A X.V, IsCompl U W → U = ⊥ ∨ W = ⊥

/-- 有限多个同构类覆盖所有有限维不可分解左模。 -/
def RepFinite : Prop :=
  ∃ (r : ℕ) (T : Fin r → FD K A), (∀ i, Indecomp K A (T i)) ∧
    ∀ X : FD K A, Indecomp K A X → ∃ i, Nonempty (X.V ≃ₗ[A] (T i).V)

/-- 对称代数的标准双线性型定义。 -/
def SymmetricAlgebraOver : Prop :=
  FiniteDimensional K A ∧ ∃ B : LinearMap.BilinForm K A, B.Nondegenerate ∧
    (∀ x y, B x y = B y x) ∧ (∀ x y z, B (x * y) z = B x (y * z))

variable (M : Type) [Monoid M] [Fintype M] [DecidableEq M]

/-- 乘法表上的循环权函数给出可逆矩阵。 -/
def TableTest : Prop :=
  ∃ w : M → K, (∀ x y, w (x * y) = w (y * x)) ∧
    (Matrix.of (fun x y : M => w (x * y))).det ≠ 0

/-- 每份候选清单有其自身的检验上界。 -/
def BoundedTest : Prop :=
  ∃ (r : ℕ) (T : Fin r → FD K (MonoidAlgebra K M)),
    (∀ i, Indecomp K (MonoidAlgebra K M) (T i)) ∧
    ∀ X : FD K (MonoidAlgebra K M), Indecomp K (MonoidAlgebra K M) X →
      finrank K X.V ≤ Fintype.card M * (1 + ∑ i, finrank K (T i).V ^ 2) →
      ∃ i, Nonempty (X.V ≃ₗ[MonoidAlgebra K M] (T i).V)

theorem main : ∀ (k m : Type) [Field k] [Monoid m],
    (SymmetricAlgebraOver k (MonoidAlgebra k m) ∧ RepFinite k (MonoidAlgebra k m)) ↔
    ∃ (_fm : Fintype m) (_dm : DecidableEq m), TableTest k m ∧ BoundedTest k m := by sorry

end OMA.S_mo_273262_c2
