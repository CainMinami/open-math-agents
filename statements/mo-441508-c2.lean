-- corrects: mo-441508
import Mathlib

/-!
# How dense is the set of rational points of a variety?
https://mathoverflow.net/questions/441508

设 V 和 C 的坐标环分别为 A 和 B。假设曲线 C 有无穷多个 K 点，
且 C × 𝔸ⁿ 的某个非空主开集有到 V 的支配态射。则任意真闭子簇
（由非零理想 I 定义）都漏掉 V 的某个 K 点。

这允许来自仿射空间的支配有理映射（取 C 为仿射直线，必要时添加
一个哑变量），也允许 C 是有无穷多个有理点的正亏格曲线。
例如可取 V = C，n = 0。条件只对参数曲线提出点数要求。

第二部分处理转移问题。对大小沿超滤子趋于无穷的有限域族，超积是
无限结构。对固定的两个环语言公式（允许系数参数随域变化），
超积中存在满足 V 且不满足 W 的点，当且仅当该断言在超滤子意义下
几乎处处成立。有限组多项式方程是这种公式的特例。
-/

namespace OMA.S_mo_441508_c2

open FirstOrder Filter

theorem main :
    (∀ {K : Type} [Field K] [Infinite K]
       {A B : Type} [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
       [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
       [Ring.KrullDimLE 1 B] [Infinite (B →ₐ[K] K)]
       {n : ℕ} (d : MvPolynomial (Fin n) B), d ≠ 0 →
       ∀ φ : A →ₐ[K] Localization.Away d, Function.Injective φ →
       ∀ I : Ideal A, I ≠ ⊥ → ∃ x : A →ₐ[K] K, ¬ ∀ a ∈ I, x a = 0) ∧
    (∀ {ι : Type} (u : Ultrafilter ι) (F : ι → Type) [∀ i, Field (F i)]
       [∀ i, Fintype (F i)], (∀ m : ℕ, ∀ᶠ i in u, m ≤ Fintype.card (F i)) →
       letI : ∀ i, Language.ring.Structure (F i) :=
         fun i => (FirstOrder.Ring.compatibleRingOfRing (F i)).toStructure
       Infinite ((u : Filter ι).Product F) ∧
       ∀ {r n : ℕ} (V W : Language.ring.Formula (Fin r ⊕ Fin n))
         (c : Fin r → ∀ i, F i),
         (∃ x : Fin n → (u : Filter ι).Product F,
           V.Realize (Sum.elim (fun j => (c j : (u : Filter ι).Product F)) x) ∧
           ¬ W.Realize (Sum.elim (fun j => (c j : (u : Filter ι).Product F)) x)) ↔
         ∀ᶠ i in u, ∃ x : Fin n → F i,
           V.Realize (Sum.elim (fun j => c j i) x) ∧
           ¬ W.Realize (Sum.elim (fun j => c j i) x)) := by sorry

end OMA.S_mo_441508_c2
