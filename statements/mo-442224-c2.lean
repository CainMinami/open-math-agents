-- corrects: mo-442224
import Mathlib

/-!
# Pólya 不等式的直接证明与两函数推广

来源为 Sergei 在 MathOverflow 的提问 https://mathoverflow.net/questions/442224
（CC BY-SA 4.0）。原帖指出书中已有证明，并要求寻找基于经典不等式的直接证法。

这里将直接证法具体化为一次逐点 Young 不等式和一次微积分基本定理。
要求找出只依赖当前位置的权重 L 和斜率阈值 M。对任意两个坐标函数，
阈值须精确刻画 Young 上界何时不超过端点表达式的导数，并允许每条从
原点出发的非负射线。原题的每条非线性凸图像都必须满足同一个判据。
-/

namespace OMA.S_mo_442224_c2

open Set MeasureTheory

/-- 沿速度 (v,w) 对 y √(x²+y²) 求导。 -/
noncomputable def rate (x y v w : ℝ) : ℝ :=
  w * Real.sqrt (x^2 + y^2) + y * ((x*v + y*w) / Real.sqrt (x^2 + y^2))

/-- 找出一种权重及其精确适用范围。右侧为 Young 估计去分母后的比较。 -/
def YoungRule (L M : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 ≤ y →
    0 < L x y ∧ 0 ≤ M x y ∧ M x y * x ≤ y ∧
    ∀ v w : ℝ, 0 ≤ v → 0 ≤ w →
      (M x y * v ≤ w ↔
        (L x y * w)^2 + y^2 * (v^2 + w^2) ≤ L x y * w * rate x y v w)

/-- 逐点给出 Young 不等式的两步比较和消去权重后的界，再验证可积性与端点求值。
在权重乘速度为零处仍须给出未乘权重的界。 -/
def Direct (L : ℝ → ℝ → ℝ) (a : ℝ) (x y v w : ℝ → ℝ) : Prop :=
  let g := fun t => y t * Real.sqrt ((v t)^2 + (w t)^2)
  let d := fun t => rate (x t) (y t) (v t) (w t)
  (∀ t ∈ Ioo 0 a,
    let u := L (x t) (y t) * w t
    HasDerivAt (fun s => y s * Real.sqrt ((x s)^2 + (y s)^2)) (d t) t ∧
    0 ≤ u ∧ 2 * u * g t ≤ u^2 + (g t)^2 ∧
    u^2 + (g t)^2 ≤ u * d t ∧ 2 * g t ≤ d t) ∧
  IntervalIntegrable g volume 0 a ∧ IntervalIntegrable d volume 0 a ∧
  (∫ t in (0:ℝ)..a, d t) = y a * Real.sqrt ((x a)^2 + (y a)^2)

theorem main :
    ∃ L M : ℝ → ℝ → ℝ, YoungRule L M ∧
    (∀ (a b : ℝ) (f p q : ℝ → ℝ), 0 < a → 0 < b →
      f 0 = 0 → f a = b → ContinuousOn f (Icc 0 a) →
      (∀ t ∈ Icc 0 a, 0 ≤ f t) →
      (¬ ∃ c : ℝ, ∀ t ∈ Icc 0 a, f t = c * t) →
      (∀ t ∈ Ioo 0 a, HasDerivAt f (p t) t ∧ HasDerivAt p (q t) t ∧ 0 ≤ q t) →
      (∀ t ∈ Ioo 0 a, M t (f t) ≤ p t) ∧
      Direct L a id f (fun _ => 1) p ∧
      2 * (∫ t in (0:ℝ)..a, f t * Real.sqrt (1 + (p t)^2)) ≤ b * Real.sqrt (a^2 + b^2)) ∧
    (∀ (a : ℝ) (x y v w : ℝ → ℝ), 0 < a → x 0 = 0 → y 0 = 0 →
      ContinuousOn x (Icc 0 a) → ContinuousOn y (Icc 0 a) →
      (∀ t ∈ Ioo 0 a, HasDerivAt x (v t) t ∧ HasDerivAt y (w t) t ∧
        0 < x t ∧ 0 ≤ y t ∧ 0 ≤ v t ∧ M (x t) (y t) * v t ≤ w t) →
      Direct L a x y v w ∧
      2 * (∫ t in (0:ℝ)..a, y t * Real.sqrt ((v t)^2 + (w t)^2)) ≤
        y a * Real.sqrt ((x a)^2 + (y a)^2)) := by
  sorry

end OMA.S_mo_442224_c2
