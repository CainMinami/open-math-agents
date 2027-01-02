-- corrects: mo-294006
import Mathlib

/-!
MathOverflow 294006, https://mathoverflow.net/questions/294006

这里用包含映射的同伦纤维定义相对第二同伦群。纤维中的基点环路对应于 M 中
一条边落在 X、其余三条边恒为基点的方形。群运算来自纤维的基本群。

充要条件只涉及映入 X 的连续映射和普通基本群。对 π₁(X,x) 中任意两个在 M
中变为平凡的元素，可找到同一个带基点空间 Y 及带基点映射 f : Y → X，
使得 π₁(Y) 交换、f 复合包含后零伦，且这两个元素都在 f 诱导的同态的像中。
Y 和 f 可随这两个元素而变。特别地，若包含映射零伦，则 π₁(X,x) 交换
既充分又必要。
-/

namespace OMA.S_mo_294006_c2

open scoped unitInterval

variable {M : Type} [TopologicalSpace M] (X : Set M) (x : X)

def inclusion : C(X, M) := ⟨Subtype.val, continuous_subtype_val⟩

abbrev Fiber :=
  {z : X × C(I, M) // z.2 0 = z.1.val ∧ z.2 1 = x.val}

def base : Fiber X x := ⟨(x, ContinuousMap.const I x.val), rfl, rfl⟩

abbrev RelativePiTwo := FundamentalGroup (Fiber X x) (base X x)

def PairCondition : Prop :=
  ∀ a b : FundamentalGroup X x,
    FundamentalGroup.map (inclusion X) x a = 1 →
    FundamentalGroup.map (inclusion X) x b = 1 →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (y : Y) (f : C(Y, X)) (e : f y = x),
      (∀ u v : FundamentalGroup Y y, u * v = v * u) ∧
      (∃ m : M, ((inclusion X).comp f).Homotopic (ContinuousMap.const Y m)) ∧
      a ∈ (FundamentalGroup.mapOfEq f e).range ∧
      b ∈ (FundamentalGroup.mapOfEq f e).range

theorem main : ∀ (M : Type) [TopologicalSpace M] (X : Set M) (x : X),
    ((∀ a b : RelativePiTwo X x, a * b = b * a) ↔ PairCondition X x) ∧
    ((∃ m : M, (inclusion X).Homotopic (ContinuousMap.const X m)) →
      ((∀ a b : RelativePiTwo X x, a * b = b * a) ↔
        ∀ a b : FundamentalGroup X x, a * b = b * a)) := by
  sorry

end OMA.S_mo_294006_c2
