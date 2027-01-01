-- corrects: mo-325212
import Mathlib

/-!
# 对称群中心特征标的移位对称多项式性

原题 https://mathoverflow.net/questions/325212 （Gabriel）。
按 Eskin–Okounkov 定义 2.7 和命题 2.9 补上环境群中的共轭类大小。
https://arxiv.org/abs/math/0006171
次数界对所有行数统一成立，并且在一个变量时已达到非固定点数。

长度列 r 列出全部非平凡循环，允许空列和重复。其和为 s，在 S_m 中另有
m-s 个不动点。以下用 Rattan–Śniady 广义 Frobenius 公式
（定理 5，式 (13) 及引理 6，https://arxiv.org/abs/math/0610540）给出
χ^λ(C)/χ^λ(1) 的数值定义。它只在实际行数处取值，不涉及待求的多项式族。

令 x_i = λ_i - i（行号从 1 开始），t = 1/z。单个长为 a 的循环贡献
∏_{0 ≤ j < a} H(z-j)，其中 H(z-j)/z 等于
(1+(k-j)t) ∏_i (1-t/(1-(x_i+j)t))。
对 i < j，另有二元因子
1 + ab/((z_j-z_i+a)(z_j-z_i-b))，其中 a = r_i，b = r_j。
从最后一个变量开始依次取 z_i⁻¹ 的系数。将两个分母按 z_j 的降幂展开，
第 u、v 项的乘积含 (z_i-a)^u (z_i+b)^v z_j^(-u-v-2)。
若其中取 z_i^e，则 g = u+v-e ≥ 0。下面把这个展开写成有限和。
-/

namespace OMA.S_mo_325212_c2

open MvPolynomial

def rowLength {m : ℕ} (shape : Nat.Partition m) (i : ℕ) : ℕ :=
  ((shape.parts.sort (· ≥ ·))[i]?).getD 0

noncomputable def shifted {m : ℕ} (shape : Nat.Partition m) (k : ℕ) (i : Fin k) : ℂ :=
  (rowLength shape i : ℂ) - ((i.val : ℂ) + 1)

noncomputable def restrictShifted {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℂ) :
    MvPolynomial (Fin k) ℂ :=
  bind₁ (Fin.lastCases (C (-((k : ℂ) + 1))) X) p

noncomputable section

variable {R : Type} [CommRing R] {k l : ℕ}

/-- 1 - t/(1-yt) 展开于 t = 0。 -/
def rowFactor (y : R) : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 1 else -(y ^ (n - 1))

def hSeries (x : Fin k → R) (j : ℕ) : PowerSeries R :=
  (1 + PowerSeries.C ((k : R) - j) * PowerSeries.X) *
    ∏ i, rowFactor (x i + j)

def cycleSeries (x : Fin k → R) (a : ℕ) : PowerSeries R :=
  ∏ j ∈ Finset.range a, hSeries x j

/-- none 取常数项，some (e,g) 取 z_i^e z_j^(-e-g-2)。
截断 D = ∑ (r_i+1) 足够。确实，任一后缀中，跨入的负幂阶数之和至多为
该后缀的 ∑ (r_i+1)，因为后缀内部每个非常数项还消耗 g+2 阶，
各单循环级数也只消耗非负阶数。每条边都跨入某个后缀。 -/
abbrev Term (D : ℕ) := Option (Fin (D+1) × Fin (D+1))

def gain {D : ℕ} : Term D → ℕ
  | none => 0
  | some (e, _) => e.val

def loss {D : ℕ} : Term D → ℕ
  | none => 0
  | some (e, g) => e.val + g.val + 2

/-- 两个几何级数相乘后，取早先变量的 e 次项。 -/
def interaction {D : ℕ} (a b : ℕ) : Term D → ℂ
  | none => 1
  | some (e, g) =>
    let q := e.val + g.val
    (a : ℂ) * b * ∑ u ∈ Finset.range (q+1),
      Polynomial.coeff ((Polynomial.X - Polynomial.C (a : ℂ)) ^ u *
        (Polynomial.X + Polynomial.C (b : ℂ)) ^ (q-u)) e.val

def budget (r : Fin l → ℕ) : ℕ := ∑ i, (r i + 1)

abbrev Choices (r : Fin l → ℕ) := Fin l → Fin l → Term (budget r)

def outgoing (r : Fin l → ℕ) (w : Choices r) (i : Fin l) : ℕ := ∑ j, gain (w i j)

def incoming (r : Fin l → ℕ) (w : Choices r) (i : Fin l) : ℕ := ∑ j, loss (w j i)

/-- 只对严格上三角的下标对展开，负的级数下标不贡献。 -/
def valid (r : Fin l → ℕ) (w : Choices r) : Prop :=
  (∀ i j, j ≤ i → w i j = none) ∧
  ∀ i, incoming r w i ≤ r i + 1 + outgoing r w i

def orderAt (r : Fin l → ℕ) (w : Choices r) (i : Fin l) : ℕ :=
  r i + 1 + outgoing r w i - incoming r w i

def weight (r : Fin l → ℕ) (w : Choices r) : ℂ :=
  ∏ i, ∏ j, interaction (r i) (r j) (w i j)

/-- 广义 Frobenius 公式右边的迭代系数。 -/
def residue (r : Fin l → ℕ) (x : Fin k → ℂ) : ℂ := by
  classical
  exact ∑ w : Choices r, if valid r w then
    weight r w * ∏ i, PowerSeries.coeff (orderAt r w i) (cycleSeries x (r i)) else 0

def signedLengths (r : Fin l → ℕ) : ℂ := ∏ i, - (r i : ℂ)

/-- S_m 中 χ^λ(C)/χ^λ(1)。公式 (13) 的 Σ 还含下降阶乘，故须除去。 -/
def characterRatio {m : ℕ} (shape : Nat.Partition m) (r : Fin l → ℕ) : ℂ :=
  residue r (shifted shape shape.parts.card) / signedLengths r /
    (m.descFactorial (∑ i, r i) : ℂ)

/-- 非平凡循环的中心化子因子 ∏_a a^(m_a) m_a!。 -/
def zFactor (r : Fin l → ℕ) : ℕ :=
  (∏ i, r i) * ∏ a ∈ Finset.univ.image r, (Finset.univ.filter fun i => r i = a).card.factorial

/-- 环境群 S_m 的共轭类大小 m! / ((m-s)! z_r)。 -/
def classSize (m : ℕ) (r : Fin l → ℕ) : ℂ :=
  (m.descFactorial (∑ i, r i) : ℂ) / (zFactor r : ℂ)

end

theorem main :
    ∀ (l : ℕ) (r : Fin l → ℕ), (∀ i, 2 ≤ r i) →
      ∃ p : (k : ℕ) → MvPolynomial (Fin k) ℂ,
        (∀ k, (p k).totalDegree ≤ ∑ i, r i) ∧
        ((p 1).totalDegree = ∑ i, r i) ∧
        (∀ (k : ℕ) (τ : Equiv.Perm (Fin k)), rename τ (p k) = p k) ∧
        (∀ k, restrictShifted (p (k + 1)) = p k) ∧
        ∀ (m : ℕ), (∑ i, r i) ≤ m → ∀ (shape : Nat.Partition m) (k : ℕ),
          shape.parts.card ≤ k →
          eval (shifted shape k) (p k) = classSize m r * characterRatio shape r := by
  sorry

end OMA.S_mo_325212_c2
