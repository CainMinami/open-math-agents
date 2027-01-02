-- corrects: mo-430232
import Mathlib

/-!
# Kleene 定理在幺半群生成问题中的应用

https://mathoverflow.net/questions/430232 问的是有没有纯数学应用，并特别提到幺半群的生成。
这里给出一个肯定答案。先陈述有限字母表上 NFA 与正则表达式的等价性，再将它用于
McKnight 定理。幺半群有限生成当且仅当它的每个可识别子集都是有理子集。

可识别子集写成有限幺半群中任意子集在同态下的原像。有理子集直接由幺半群中的
有限集、并、集合乘积及生成子幺半群定义。证明把原像拉回到生成元上的词，
将识别它的自动机转成正则表达式，再把表达式的运算解释回原幺半群。

参考 J. D. McKnight, Jr., Kleene quotient theorems (1964).
-/

namespace OMA.S_mo_430232_c2

/-- 幺半群中由有限集经有限次有理运算得到的子集。 -/
inductive RationalSet {M : Type} [Monoid M] : Set M → Prop where
  | finite {S : Set M} : S.Finite → RationalSet S
  | union {S T : Set M} : RationalSet S → RationalSet T → RationalSet (S ∪ T)
  | product {S T : Set M} : RationalSet S → RationalSet T →
      RationalSet (Set.image2 (· * ·) S T)
  | star {S : Set M} : RationalSet S → RationalSet (Submonoid.closure S : Set M)

theorem main :
    (∀ (α : Type) [Finite α] (L : Language α),
      (∃ (Q : Type) (_ : Finite Q) (A : NFA α Q), A.accepts = L) ↔
      ∃ r : RegularExpression α, r.matches' = L) ∧
    (∀ (M : Type) [Monoid M], Monoid.FG M ↔
      ∀ (F : Type) [Monoid F] [Finite F] (φ : M →* F) (T : Set F),
        RationalSet (φ ⁻¹' T)) := by
  sorry

end OMA.S_mo_430232_c2
