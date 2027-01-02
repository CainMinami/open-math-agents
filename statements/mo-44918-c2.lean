-- corrects: mo-44918
import Mathlib

/-!
# 有限自由代数塔中的范数传递性

原题 https://mathoverflow.net/questions/44918 要求证明中不选取基。
这里同时给出证明所用的无基恒等式。对经过任意有限自由模 M 分解的扰动 v ∘ u，
先限制标量取行列式，与交换两个因子的次序后在 B 上取行列式再取范数，结果相同。
取 M = A，u 为恒等映射，v 为乘以 a 的映射减去恒等映射，便得到原题。
-/

namespace OMA.S_mo_44918_c2

theorem main : ∀ (C B A : Type) [CommRing C] [CommRing B] [CommRing A]
    [Algebra C B] [Algebra B A] [Algebra C A] [IsScalarTower C B A]
    [Module.Free C B] [Module.Finite C B] [Module.Free B A] [Module.Finite B A],
    (∀ (M : Type) [AddCommGroup M] [Module B M] [Module.Free B M] [Module.Finite B M]
      (u : A →ₗ[B] M) (v : M →ₗ[B] A),
      ((LinearMap.id + v.comp u).restrictScalars C).det =
        Algebra.norm C (LinearMap.det (LinearMap.id + u.comp v))) ∧
    (∀ a : A, Algebra.norm C a = Algebra.norm C (Algebra.norm B a)) := by
  sorry

end OMA.S_mo_44918_c2
