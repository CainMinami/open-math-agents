-- corrects: mo-365106
import Mathlib

/-!
原题 https://mathoverflow.net/questions/365106

给定域 K 和变量数 n，以下用有限大小的多元 Hankel 矩阵刻画全部可实现偏序。
对含 d 个元素的偏序 P，只需考虑 n ≤ d 和总次数小于 d 的系数表 f，
其余项补零。矩阵的 (a,b) 项为 f(a+b)。对每个 a，取行指标为 a+b
的所有行张成的空间，其中 b 遍历多重指标。比较这些空间的包含关系，
去掉零空间并合并相等的空间，所得偏序须与 P 同构。

允许一般的可容许理想。商中非零单项式可能线性相关，也可能生成相同的主理想。
判据不要求它们组成基。若不指定变量数，可对 n 取存在量词。
-/

namespace OMA.S_mo_365106_c2

open MvPolynomial

abbrev Multi (n : ℕ) := Fin n →₀ ℕ
abbrev Poly (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

variable {n : ℕ} {K : Type} [Field K]

/-- 若 𝔪 为变量生成的理想，则要求某个 𝔪^N ⊆ I 且 I ⊆ 𝔪²。 -/
def Admissible (I : Ideal (Poly K n)) : Prop :=
  (∃ N : ℕ, ∀ a : Multi n, N ≤ a.degree → monomial a (1 : K) ∈ I) ∧
  ∀ p ∈ I, ∀ a : Multi n, a.degree < 2 → coeff a p = 0

/-- 有限维交换代数上，线性泛函 t 诱导的乘积配对 (x,y) ↦ t(xy) 非退化。 -/
def Frobenius (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  FiniteDimensional K A ∧ ∃ t : A →ₗ[K] K, ∀ x : A, (∀ y : A, t (x * y) = 0) → x = 0

noncomputable def principal (I : Ideal (Poly K n)) (a : Multi n) : Ideal (Poly K n ⧸ I) :=
  Ideal.span {Ideal.Quotient.mk I (monomial a (1 : K))}

/-- 取值域中的所有非零元素，保留原有偏序。 -/
def Presents {D B : Type} [PartialOrder B] [OrderBot B] (P : Type) [PartialOrder P]
    (v : D → B) : Prop :=
  Nonempty (P ≃o {b : B // b ∈ Set.range v ∧ b ≠ ⊥})

def Occurs (K : Type) [Field K] (n : ℕ) (P : Type) [PartialOrder P] : Prop :=
  ∃ I : Ideal (Poly K n), Admissible I ∧ IsLocalRing (Poly K n ⧸ I) ∧
    Frobenius K (Poly K n ⧸ I) ∧ Presents P (principal I)

noncomputable def row (f : Multi n → K) (a b : Multi n) : K := f (a + b)

noncomputable def blockSpace (f : Multi n → K) (a : Multi n) :
    Submodule K (Multi n → K) :=
  Submodule.span K (Set.range fun b => row f (a + b))

/-- 每个行关系中，常数项和一次项对应的行的系数都为零。
等价地，这些行模去高次行张成的空间后仍线性无关。 -/
def Separates (f : Multi n → K) : Prop :=
  ∀ c : Multi n →₀ K, Finsupp.linearCombination K (row f) c = 0 →
    ∀ a : Multi n, a.degree < 2 → c a = 0

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (P : Type) [PartialOrder P],
    Occurs K n P ↔ n ≤ Nat.card P ∧ ∃ f : Multi n → K,
      (∀ a : Multi n, Nat.card P ≤ a.degree → f a = 0) ∧
      Separates f ∧ Presents P (blockSpace f) := by sorry

end OMA.S_mo_365106_c2
