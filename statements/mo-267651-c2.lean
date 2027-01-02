-- corrects: mo-267651
import Mathlib

/-!
# Polynomial mapping primes to primes
https://mathoverflow.net/questions/267651

原题要求避开 Dirichlet 素数定理。这里同时陈述所用的弱分布原理及对任意
满足该原理的素数子集的分类。允许有稀少的剩余类，只要求它们不能生成整个
单位群。证明中允许非平凡 L 函数在 1 处有零点。
-/

namespace OMA.S_mo_267651_c2

/-- 每个模数下，若有仅含有限多个 S 中元素的可逆剩余类，则所有这类
剩余类都在同一个非平凡特征的核内。 -/
def SparseClasses (S : Set ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m],
    (∃ a : ZMod m, IsUnit a ∧ {p ∈ S | (p : ZMod m) = a}.Finite) →
    ∃ χ : DirichletCharacter ℂ m, χ ≠ 1 ∧
      ∀ a : ZMod m, IsUnit a → {p ∈ S | (p : ZMod m) = a}.Finite → χ a = 1

/-- 非常数整系数多项式把每个正素数映到正素数，则为恒等多项式。
第二部分给出弱分布原理及其对无限素数子集的推广。 -/
theorem main :
    (∀ P : Polynomial ℤ, 0 < P.natDegree →
      (∀ p : ℕ, p.Prime → ∃ q : ℕ, q.Prime ∧ P.eval (p : ℤ) = (q : ℤ)) →
      P = Polynomial.X) ∧
    SparseClasses {p : ℕ | p.Prime} ∧
    ∀ S : Set ℕ, S ⊆ {p : ℕ | p.Prime} → S.Infinite → SparseClasses S →
      ∀ P : Polynomial ℤ, 0 < P.natDegree →
        (∀ p ∈ S, ∃ q : ℕ, q.Prime ∧ P.eval (p : ℤ) = (q : ℤ)) →
        P = Polynomial.X := by
  sorry

end OMA.S_mo_267651_c2
