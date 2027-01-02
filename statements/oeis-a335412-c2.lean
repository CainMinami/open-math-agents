-- corrects: oeis-a335412
import Mathlib

/-!
# OEIS A335412　等边三角形三个内角各作 n 等分后的边数

原题 https://oeis.org/A335412 。这里以重心坐标直接计算每组线段上的分割点。
原陈述用待证递推定义数列的问题见 open-math-agents 第 188744 号评审。
正弦比的记号沿用本仓库 A387471 的陈述（@DomTheDeveloper，Apache-2.0）。

设 m = n - 1，在 A 从 AC 向 AB 量角，在 B、C 处按循环顺序量角。
对内点 P = [x : y : z]，y/z 是面积比 [ACP]/[ABP]。
由于 AC = AB，该比值为 sin(∠CAP) / sin(∠PAB)。
故三组分角线的方程依次为 y/z = rᵢ、z/x = rⱼ、x/y = rₖ。
在 z = 1 的坐标图中，以下两个点集分别给出 A 组与 B、C 组的交点。
-/

namespace OMA.S_oeis_a335412_c2

/-- 第 i + 1 条分角线上的重心坐标比，i 从 0 到 m - 1。 -/
noncomputable def ratio (m i : ℕ) : ℝ :=
  let x : ℝ := ((i : ℝ) + 1) * Real.pi / (3 * ((m : ℝ) + 1))
  Real.sin x / Real.sin (Real.pi / 3 - x)

/-- 边 BC 上的内部分割点 [0 : rᵢ : 1]，以第二坐标表示。 -/
noncomputable def sideCuts (m : ℕ) : Set ℝ :=
  Set.range (fun i : Fin m => ratio m i)

/-- A 组和 B 组的内部交点，记录坐标 (x/z, y/z)。 -/
noncomputable def cutsAB (m : ℕ) : Set (ℝ × ℝ) :=
  Set.range (fun p : Fin m × Fin m => ((ratio m p.2)⁻¹, ratio m p.1))

/-- A 组和 C 组的内部交点，采用相同坐标。 -/
noncomputable def cutsAC (m : ℕ) : Set (ℝ × ℝ) :=
  Set.range (fun p : Fin m × Fin m => (ratio m p.1 * ratio m p.2, ratio m p.1))

/-- 每条线段贡献一条初始边，每个不同的内部切点再增加一条边。
A 组各线段内部互不相交，故可合并计算切点，并集使三线共点在 A 组只计一次。
将 BC 和 A 组的边数相加，再按三重旋转对称性乘以三。序列从 1 开始。 -/
noncomputable def a : ℕ → ℤ
  | 0 => 0
  | m + 1 => 3 * (1 + ((sideCuts m).ncard : ℤ) + m + (cutsAB m ∪ cutsAC m).ncard)

open PowerSeries

/-- Colin Barker 的递推猜想和普通生成函数猜想，后者已乘去常数项为 1 的分母。 -/
theorem main :
    (∀ n : ℕ, 13 < n →
      a n = a (n - 1) + a (n - 2) - a (n - 3) + a (n - 10) -
        a (n - 11) - a (n - 12) + a (n - 13)) ∧
    PowerSeries.mk a *
      ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) *
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
      3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 +
        14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 +
        11 * X ^ 11 - 6 * X ^ 12) := by sorry

end OMA.S_oeis_a335412_c2
