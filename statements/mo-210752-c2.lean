-- corrects: mo-210752
import Mathlib

/-!
MathOverflow 210752, https://mathoverflow.net/questions/210752

Hirschhorn《Model Categories and Their Localizations》定理 19.8.4(2)
中能否去掉 Reedy 纤维性？以下给出否定答案的具体形式。取 Kan–Quillen
模型范畴的单纯集及其标准单纯标架。两个端的权重分别为标准单形和
切片范畴的神经，参见 Hirschhorn《The diagonal of a multicosimplicial
object》定义 8.1 及定理 9.2 的比较式。这里的 holim 是书中的
Bousfield–Kan 公式，未预先对图表作纤维替换。

零次匹配对象是终对象，故零次对象不满足 Kan 条件就已违反 Reedy
纤维性。反例中的两个端连连通分支集都不同，且不存在弱等价的锯齿链。
-/

namespace OMA.S_mo_210752_c2

open CategoryTheory MonoidalCategory Simplicial

/-- 单纯富集的自然变换空间。其 q 单形是 W × const Δ[q] ⟶ X。 -/
def mappingSpace (W X : CosimplicialObject SSet.{0}) : SSet.{0} :=
  (SSet.stdSimplex ⋙ Functor.const SimplexCategory ⋙ tensorLeft W).op ⋙ yoneda.obj X

/-- 标准标架的全对象。 -/
def tot (X : CosimplicialObject SSet.{0}) : SSet.{0} :=
  mappingSpace SSet.stdSimplex X

/-- 在 [n] 处取 N(Δ/[n])，由后复合给出余单纯结构。 -/
def bkWeight : CosimplicialObject SSet.{0} :=
  Over.mapFunctor SimplexCategory ⋙ nerveFunctor

/-- 以切片范畴神经为权重的同伦极限。 -/
def holim (X : CosimplicialObject SSet.{0}) : SSet.{0} :=
  mappingSpace bkWeight X

/-- Kan–Quillen 弱等价的映射空间判据。对每个 Kan 复形 Z，
预合成在同伦类 [B,Z] → [A,Z] 上诱导双射。 -/
def kanQuillenWE {A B : SSet.{0}} (f : A ⟶ B) : Prop :=
  ∀ Z : SSet.{0}, SSet.KanComplex Z →
    Function.Bijective (SSet.mapπ₀ ((MonoidalClosed.pre f).app Z))

/-- 允许任意有限次正向或反向的弱等价。 -/
def weaklyEquivalent : SSet.{0} → SSet.{0} → Prop :=
  Relation.EqvGen (fun A B => ∃ f : A ⟶ B, kanQuillenWE f)

theorem main : ∃ X : CosimplicialObject SSet.{0},
    ¬ SSet.KanComplex (X.obj ⦋0⦌) ∧
    IsEmpty (tot X).π₀ ∧ Nonempty (holim X).π₀ ∧
    ¬ weaklyEquivalent (tot X) (holim X) := by sorry

end OMA.S_mo_210752_c2
