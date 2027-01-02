-- corrects: mo-132154
import Mathlib

/-!
# 为什么在有限维情形下用对偶空间上的双线性形式定义张量积？

原题 https://mathoverflow.net/questions/132154 已知两种模型同构。
这里给出采用这种定义的一个具体理由，结合原帖中 Vladimir Dotsenko
关于教学顺序和 Peter Michor 关于泛性质的评论。

只学过有限维线性代数的学生可以直接用对偶基取值和有限求和构造张量积。
对任意双线性映射，下面的公式给出唯一的线性延拓，故任意选基都得到同一映射。
取目标为形式空间本身、双线性映射为纯张量，就得到从取值表重建张量的公式。

这使得讲授张量积时可以推迟引入无限维空间。作为比较，从所有向量对生成的
自由空间也满射到这个模型，而自由空间及其关系子空间恰在向量对有无限多个时
都是无限维的。这个理由说明两条讲授路线用到哪些空间。学生的主观偏好和
教材作者的历史动机不能由线性代数定理判定。
-/

open Module

namespace OMA.S_mo_132154_c2

variable (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

abbrev Forms := Dual K V →ₗ[K] Dual K W →ₗ[K] K

noncomputable def pureForm : V →ₗ[K] W →ₗ[K] Forms K V W where
  toFun v :=
    { toFun := fun w => (Dual.eval K V v).smulRight (Dual.eval K W w)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp [mul_assoc]

noncomputable def fromPairs : ((V × W) →₀ K) →ₗ[K] Forms K V W :=
  Finsupp.linearCombination K fun p => pureForm K V W p.1 p.2

variable {K V W} {ι κ U : Type} [Fintype ι] [Fintype κ] [AddCommGroup U] [Module K U]

noncomputable def extendByValues (b : Basis ι K V) (c : Basis κ K W)
    (f : V →ₗ[K] W →ₗ[K] U) : Forms K V W →ₗ[K] U where
  toFun T := ∑ i, ∑ j, T (b.coord i) (c.coord j) • f (b i) (c j)
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, smul_smul]

theorem main :
    ∀ (K V W : Type) [Field K]
      [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      FiniteDimensional K (Forms K V W) ∧
      (∀ (ι κ : Type) [Fintype ι] [Fintype κ] (b : Basis ι K V) (c : Basis κ K W)
        (U : Type) [AddCommGroup U] [Module K U] (f : V →ₗ[K] W →ₗ[K] U),
        (∀ v w, extendByValues b c f (pureForm K V W v w) = f v w) ∧
        ∀ L : Forms K V W →ₗ[K] U, (∀ v w, L (pureForm K V W v w) = f v w) →
          L = extendByValues b c f) ∧
      Function.Surjective (fromPairs K V W) ∧
      (FiniteDimensional K ((V × W) →₀ K) ↔ Finite (V × W)) ∧
      (FiniteDimensional K (LinearMap.ker (fromPairs K V W)) ↔ Finite (V × W)) := by
  sorry

end OMA.S_mo_132154_c2
