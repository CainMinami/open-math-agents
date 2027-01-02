-- corrects: mo-262682
import Mathlib

/-!
原题 https://mathoverflow.net/questions/262682 追问两个初等递降问题中的上同调群
及其如何检测有理点。这里用各自的二次分裂域计算 torsor 的下降障碍。

设 σ 生成二阶群，f 的核为系数群。非空纤维上的一个提升 x 给出
σ(x)/x。换提升只改变一个余边界。因而可以通过研究有理点来计算这个类，
也可以由类的消失判定有理点存在性。下文的 H¹ 使用循环群的显式复形。

具体地，取 √2 为提升得到余循环值 −1；取 (p,1) 为提升得到 (p⁻¹,p)。
这里计算的是这两个 torsor 自身的有理点障碍，未断言它们是有局部点
而无整体点的例子，也不涉及一般簇上的两种 adelic 障碍的等价定理。
-/

namespace OMA.S_mo_262682_c2

noncomputable section

structure Descent (A B : Type) [CommGroup A] [CommGroup B] where
  f : A →* B
  sigma : A →* A
  inv : Function.Involutive sigma
  stable : ∀ a, f a = 1 → f (sigma a) = 1

namespace Descent

variable {A B : Type} [CommGroup A] [CommGroup B] (D : Descent A B)

/-- 归一化 1-余循环由其在生成元上的值 z 决定，满足 z σ(z) = 1。 -/
def cycles : Subgroup A :=
  D.f.ker ⊓ ((MonoidHom.id A) * D.sigma).ker

def change : A →* A := D.sigma / MonoidHom.id A

/-- 只允许用核中的元素改变提升。 -/
def boundaries : Subgroup D.cycles :=
  (D.f.ker.map D.change).comap D.cycles.subtype

abbrev HOne := D.cycles ⧸ D.boundaries

/-- 由一个在分裂域上的点计算其纤维的 H¹ 类。 -/
def delta (x : A) (h : D.f (D.sigma x) = D.f x) : D.HOne :=
  QuotientGroup.mk (⟨D.sigma x / x, by
    change D.f (D.sigma x / x) = 1 ∧ D.sigma x / x * D.sigma (D.sigma x / x) = 1
    rw [map_div, h, map_div, D.inv x]
    simp⟩ : D.cycles)

end Descent

abbrev K := QuadraticAlgebra ℚ 2 0
abbrev L := QuadraticAlgebra ℚ (-1) 0

/-- ℚ(√2) 上的平方映射，核为 μ₂。 -/
def kummer : Descent Kˣ Kˣ where
  f := powMonoidHom 2
  sigma := { toFun := star, map_one' := star_one _, map_mul' := fun x y => by
               rw [star_mul, mul_comm] }
  inv := star_star
  stable := by
    intro a ha
    change a ^ 2 = 1 at ha
    change star a ^ 2 = 1
    rw [← star_pow, ha, star_one]

/-- 范数映射在 ℚ(i) 上分裂为乘法，Galois 生成元共轭并交换两因子。
核为范数一环面在分裂域上的点 (u,u⁻¹)。 -/
def normDescent : Descent (Lˣ × Lˣ) Lˣ where
  f := { toFun := fun x => x.1 * x.2
         map_one' := one_mul _
         map_mul' := fun x y => by simp only [Prod.fst_mul, Prod.snd_mul]; ac_rfl }
  sigma := { toFun := fun x => (star x.2, star x.1)
             map_one' := by simp
             map_mul' := fun x y => by simp [star_mul, mul_comm] }
  inv := by intro x; change (star (star x.1), star (star x.2)) = x; simp
  stable := by
    intro a ha
    change a.1 * a.2 = 1 at ha
    change star a.2 * star a.1 = 1
    rw [← star_mul, ha, star_one]

/-- 一般下降判据、√2 的非平凡 Kummer 类，以及两平方范数类的计算。
最后一项给出从有理点到整点的递降步骤，分母严格减小。 -/
theorem main :
    (∀ (A B : Type) [CommGroup A] [CommGroup B] (D : Descent A B)
        (x : A) (h : D.f (D.sigma x) = D.f x),
      (∀ (y : A) (hy : D.f (D.sigma y) = D.f y), D.f y = D.f x →
        D.delta y hy = D.delta x h) ∧
      (D.delta x h = 1 ↔ ∃ y, D.f y = D.f x ∧ D.sigma y = y)) ∧
    (∃ x : Kˣ, (kummer.f x : K) = 2 ∧
      ∃ h : kummer.f (kummer.sigma x) = kummer.f x,
        (kummer.delta x h = 1 ↔ ∃ q : ℚ, q ^ 2 = 2) ∧ kummer.delta x h ≠ 1) ∧
    (∀ p : ℕ, 0 < p →
      ∃ x : Lˣ × Lˣ, (normDescent.f x : L) = p ∧
      ∃ h : normDescent.f (normDescent.sigma x) = normDescent.f x,
        (normDescent.delta x h = 1 ↔ ∃ a b : ℚ, a ^ 2 + b ^ 2 = p) ∧
        (normDescent.delta x h = 1 ↔ ∃ a b : ℤ, a ^ 2 + b ^ 2 = p) ∧
        (p.Prime → (normDescent.delta x h = 1 ↔ p = 2 ∨ p % 4 = 1))) ∧
    (∀ (p d a b : ℤ), 0 < d → a ^ 2 + b ^ 2 = p * d ^ 2 →
      (∃ m n : ℤ, a = d * m ∧ b = d * n ∧ m ^ 2 + n ^ 2 = p) ∨
      ∃ k r s : ℤ, 0 < k ∧ k < d ∧ r ^ 2 + s ^ 2 = p * k ^ 2) := by sorry

end

end OMA.S_mo_262682_c2
