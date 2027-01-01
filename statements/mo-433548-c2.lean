-- corrects: mo-433548
import Mathlib

namespace OMA.S_mo_433548_c2

/-!
把「自然」理解为仅由有序域结构决定，因而至少必须在每个保序域自同构下不变。

将第一个顶点（外切时为切点）旋转到 (1,0)。用上半圆上的 (x,y) 表示
单位圆上的 (x²-y²,2xy)。这给出圆的一周，x 从 1 严格递减至 -1，两端是同一个点。
在欧氏域中，由非负平方根即可反解半角坐标。相邻半角向量的行列式的两倍
就是弦长。外切时相邻切点的弧必须小于半周，即内积为正，弦长除以内积
即相邻两条切线从切点到交点的两段长度之和。各步相加恰得多边形周长。
-/

inductive Chain {F : Type} [Field F] [LinearOrder F] (outer : Bool) :
    ℕ → F → F → F → Prop where
  | start : Chain outer 0 1 0 0
  | step {n : ℕ} {x y p u v : F} (prev : Chain outer n x y p)
      (unit : u ^ 2 + v ^ 2 = 1) (upper : 0 ≤ v) (next : u < x)
      (bounded : outer = true → 0 < x * u + y * v) :
      Chain outer (n + 1) u v
        (p + if outer then 2 * (x * v - y * u) / (x * u + y * v)
             else 2 * (x * v - y * u))

def PiGap {F : Type} [Field F] [LinearOrder F] (z : F) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ p : F,
    (Chain false n (-1) 0 p → p < z) ∧ (Chain true n (-1) 0 p → z < p)

/-- 存在非阿基米德欧氏域，候选周长非空，但同一个保序域自同构移动所有候选值。
因此即使只要求自同构不变性，也不存在普遍适用的域内周长选择。 -/
theorem main :
    ∃ (F : Type) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F),
      (∀ x : F, 0 < x → ∃ y : F, y ^ 2 = x) ∧
      ¬ Archimedean F ∧ (∃ z : F, PiGap z) ∧
      ∃ σ : F ≃+*o F, ∀ z : F, PiGap z → σ z ≠ z := by sorry

end OMA.S_mo_433548_c2
