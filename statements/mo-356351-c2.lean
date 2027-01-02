-- corrects: mo-356351
import Mathlib

/-!
# Siegel 特征与范数为一的代表
https://mathoverflow.net/questions/356351

对原帖最后的推论给出一族反例。取 K = ℚ(i)，d_K = -4，g = 1，t = -4，
p 为任意奇素数，f = p* = (-1)^((p-1)/2) p。两个判别式是 p* 和 -4p*。
最大整环 ℤ[i] 是主理想整环，(z) 的绝对范数为 z.norm。
-/

namespace OMA.S_mo_356351_c2

/-- 导子为 p 的整环 ℤ + pℤ[i] 的成员条件。 -/
def inOrder (p : ℕ) (z : GaussianInt) : Prop := (z.im : ZMod p) = 0

/-- 与导子互素的最大整环整理想。用生成元的范数检测互素性。 -/
def ideals (p : ℕ) [Fact p.Prime] : Submonoid (Ideal GaussianInt) where
  carrier := {I | ∃ z : GaussianInt, I = Ideal.span {z} ∧ (z.norm : ZMod p) ≠ 0}
  one_mem' := ⟨1, by simp [Ideal.one_eq_top], by simp⟩
  mul_mem' := by
    rintro I J ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨x * y, Ideal.span_singleton_mul_span_singleton x y,
      by rw [Zsqrtd.norm_mul, Int.cast_mul]; exact mul_ne_zero hx hy⟩

/-- D_p/P_p 的整理想表示。把有生成元模 p 同余于有理整数的主理想置为单位元。
下文证明商中每个元素都可逆，因而不需要再添加分母。 -/
def ringRel (p : ℕ) [Fact p.Prime] : Con (ideals p) :=
  conGen fun I J => J = 1 ∧ ∃ z : GaussianInt, I.val = Ideal.span {z} ∧ inOrder p z

/-- 用互反律的剩余类形式写 Kronecker 符号。(p*/n) = (n/p)，
(-4p*/n) = χ₄(n)(n/p)。依次取正判别式 G 和负判别式 T 中非零的值。 -/
def siegel (p : ℕ) [Fact p.Prime] (n : ℤ) : ℤ :=
  let a := legendreSym p n
  let b := ZMod.χ₄ n * a
  let G := if p % 4 = 1 then a else b
  let T := if p % 4 = 1 then b else a
  if G ≠ 0 then G else T

/-- 用包含于最大整环的格表示分式理想。乘 p 清分母，乘积包含关系和
单位元的两项分解见证可逆性。 -/
def lattice (p : ℕ) (M : AddSubgroup GaussianInt) : Prop :=
  (∀ a x, inOrder p a → x ∈ M → a * x ∈ M) ∧
  (∀ x ∈ M, inOrder p (p * x))

def invertibleLattice (p : ℕ) (M : AddSubgroup GaussianInt) : Prop :=
  lattice p M ∧ ∃ N : AddSubgroup GaussianInt, lattice p N ∧
    (∀ x ∈ M, ∀ y ∈ N, inOrder p (x * y)) ∧
    ∃ x ∈ M, ∃ y ∈ N, ∃ u ∈ M, ∃ v ∈ N, x * y + u * v = 1

/-- M 与 I 在导子整环中的收缩相差一个非零倍数。两格在 ℤ[i] 中的指数
之比就是相对范数，故指数相等表示范数为一。 -/
def normOneRep (p : ℕ) (I : Ideal GaussianInt) (M : AddSubgroup GaussianInt) : Prop :=
  invertibleLattice p M ∧ M.index = p ∧
  ∃ z : GaussianInt, z ≠ 0 ∧
    (fun x => z * x) '' (M : Set GaussianInt) = {y | y ∈ I ∧ inOrder p y}

/-- 每类均有范数一的可逆分式理想，然而 Siegel 的特征取到 -1。
权重可用代表格中任一范数与 p 互素的元素计算。对非主类的这些代表，
每个能清分母的有理整数都被 p 整除。 -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    (∃ O : AddSubgroup GaussianInt, (∀ z, z ∈ O ↔ inOrder p z) ∧ O.index = p) ∧
    ∃ χ : (ringRel p).Quotient →* ℤ,
      (∀ I : ideals p, ∀ z : GaussianInt, I.val = Ideal.span {z} →
        χ ((ringRel p).mk' I) = siegel p z.norm) ∧
      (∀ C, IsUnit C ∧ (χ C = 1 ∨ χ C = -1) ∧
        ∃ I : ideals p, (ringRel p).mk' I = C ∧
        ∃ M : AddSubgroup GaussianInt, normOneRep p I.val M ∧
          (∃ x ∈ M, (x.norm : ZMod p) ≠ 0) ∧
          (∀ x ∈ M, (x.norm : ZMod p) ≠ 0 → χ C = legendreSym p x.norm) ∧
          (C ≠ 1 → ∀ d : ℤ, (∀ x ∈ M, inOrder p (d * x)) → (p : ℤ) ∣ d)) ∧
      (∃ C, χ C = -1) := by
  sorry

end OMA.S_mo_356351_c2
