-- corrects: mo-130830
import Mathlib

/-!
# 五项 Clebsch–Gordan 分解中的平方数问题

原题 https://mathoverflow.net/questions/130830 问任意 Lie 群的有限维复不可约
表示在张量平方恰分解为四个非平凡不可约分量和一个平凡分量时的维数乘积。
原题没有连通性或单性限制。这里使用实 Lie 群及连续复表示。

选取基后，张量积空间即矩阵空间，纯张量 x ⊗ y 对应外积 x yᵀ。
纯张量张成整个空间，因此只需在这些张量上要求线性同构满足等变性。
-/

namespace OMA.S_mo_130830_c2

open scoped Manifold ContDiff

abbrev V (n : ℕ) := Fin n → ℂ

/-- 有限维连续复不可约表示，按不变子空间定义不可约性。 -/
def Irrep {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}
    (R : Representation ℂ G (V n)) : Prop :=
  0 < n ∧ (∀ x, Continuous fun g => R g x) ∧
  ∀ W : Submodule ℂ (V n), (∀ g x, x ∈ W → R g x ∈ W) → W = ⊥ ∨ W = ⊤

def NontrivialIrrep {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}
    (R : Representation ℂ G (V n)) : Prop :=
  Irrep R ∧ ∃ g x, R g x ≠ x

/-- 从张量平方到直和的等变线性同构，首坐标为平凡表示。 -/
def Splits {G : Type} [Group G] {n a b c d : ℕ}
    (R : Representation ℂ G (V n)) (A : Representation ℂ G (V a))
    (B : Representation ℂ G (V b)) (C : Representation ℂ G (V c))
    (D : Representation ℂ G (V d)) : Prop :=
  ∃ T : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] (ℂ × V a × V b × V c × V d),
    ∀ (g : G) (x y : V n),
      let z := T (Matrix.vecMulVec x y)
      T (Matrix.vecMulVec (R g x) (R g y)) =
        (z.1, A g z.2.1, B g z.2.2.1, C g z.2.2.2.1, D g z.2.2.2.2)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      (n a b c d : ℕ) (R : Representation ℂ G (V n))
      (A : Representation ℂ G (V a)) (B : Representation ℂ G (V b))
      (C : Representation ℂ G (V c)) (D : Representation ℂ G (V d)),
      Irrep R → NontrivialIrrep A → NontrivialIrrep B → NontrivialIrrep C →
      NontrivialIrrep D → Splits R A B C D →
      ∃ k : ℕ, 3 * (n + 2) * n * a * b * c * d = k ^ 2 := by sorry

end OMA.S_mo_130830_c2
