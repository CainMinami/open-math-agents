-- corrects: mo-282120
import Mathlib

/-!
# 二步幂零群的同构分类

https://mathoverflow.net/questions/282120

以中心 C、中心商 A 和规范化二余循环 f 为参数。要求 f 的反对称化
具有平凡的根，从而 C 是整个中心。分类取到两个阿贝尔群的坐标变换
及截面变换（余边界）为止。这里给出完整的同构判据，轨道本身可能
很复杂。两问均允许无限群，幂零类取至多二。
-/

namespace OMA.S_mo_282120_c2

def ClassTwo (G : Type) [Group G] : Prop :=
  ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center G

def Divisible (G : Type) [Group G] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : G, ∃ y : G, y ^ n = x

def ExponentDivides (G : Type) [Group G] (n : ℕ) : Prop :=
  ∀ x : G, x ^ n = 1

structure Datum where
  A : Type
  C : Type
  [base : CommGroup A]
  [fiber : CommGroup C]
  f : A → A → C
  left : ∀ a, f 1 a = 1
  right : ∀ a, f a 1 = 1
  cocycle : ∀ a b c, f a b * f (a * b) c = f b c * f a (b * c)
  radical : ∀ a, (∀ b, f a b = f b a) → a = 1

instance (D : Datum) : CommGroup D.A := D.base
instance (D : Datum) : CommGroup D.C := D.fiber

structure Model (D : Datum) where
  a : D.A
  c : D.C

instance (D : Datum) : Group (Model D) where
  one := ⟨1, 1⟩
  mul x y := ⟨x.a * y.a, x.c * y.c * D.f x.a y.a⟩
  inv x := ⟨x.a⁻¹, (x.c * D.f x.a⁻¹ x.a)⁻¹⟩
  one_mul x := by
    change Model.mk (1 * x.a) (1 * x.c * D.f 1 x.a) = x
    simp [D.left]
  mul_one x := by
    change Model.mk (x.a * 1) (x.c * 1 * D.f x.a 1) = x
    simp [D.right]
  inv_mul_cancel x := by
    change Model.mk (x.a⁻¹ * x.a) ((x.c * D.f x.a⁻¹ x.a)⁻¹ * x.c * D.f x.a⁻¹ x.a) =
      Model.mk (D := D) 1 1
    rw [mul_assoc, inv_mul_cancel, inv_mul_cancel]
  mul_assoc x y z := by
    change Model.mk (x.a * y.a * z.a)
      (x.c * y.c * D.f x.a y.a * z.c * D.f (x.a * y.a) z.a) =
      Model.mk (D := D) (x.a * (y.a * z.a))
        (x.c * (y.c * z.c * D.f y.a z.a) * D.f x.a (y.a * z.a))
    rw [mul_assoc x.a]
    congr 1
    rw [mul_right_comm (x.c * y.c), mul_assoc (x.c * y.c * z.c), D.cocycle]
    ac_rfl

def SameOrbit (D E : Datum) : Prop :=
  ∃ (u : D.A ≃* E.A) (v : D.C ≃* E.C) (t : D.A → E.C), t 1 = 1 ∧
    ∀ a b, v (D.f a b) * t (a * b) = t a * t b * E.f (u a) (u b)

def DivisibleData (D : Datum) : Prop :=
  Divisible D.A ∧ (∀ n : ℕ, 0 < n → ∀ a : D.A, a ^ n = 1 → a = 1) ∧ Divisible D.C

/-- 沿循环子群计算截面提升的 n 次幂在中心坐标中的修正项。 -/
def correction (D : Datum) (a : D.A) : ℕ → D.C
  | 0 => 1
  | n + 1 => correction D a n * D.f (a ^ n) a

def BoundedData (D : Datum) (n : ℕ) : Prop :=
  ExponentDivides D.A n ∧ ExponentDivides D.C n ∧ ∀ a, correction D a n = 1

theorem main :
    (∀ G : Type, ∀ [Group G], ClassTwo G ∧ Divisible G ↔
      ∃ D : Datum, DivisibleData D ∧ Nonempty (G ≃* Model D)) ∧
    (∀ G : Type, ∀ [Group G], ∀ n : ℕ, 0 < n →
      (ClassTwo G ∧ ExponentDivides G n ↔
        ∃ D : Datum, BoundedData D n ∧ Nonempty (G ≃* Model D))) ∧
    (∀ D E : Datum, Nonempty (Model D ≃* Model E) ↔ SameOrbit D E) := by sorry

end OMA.S_mo_282120_c2
