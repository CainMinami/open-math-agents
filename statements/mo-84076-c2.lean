-- corrects: mo-84076
import Mathlib

/-!
# 奇数个变量的实三次超曲面的 Euler 特征数

原题 https://mathoverflow.net/questions/84076 及其更新要求能手算的三次族。
这里对题中的整个族计算半代数 Euler 特征数，并给出其绝对值的指数下界。

采用紧支撑 Euler 特征数的逐坐标胞腔定义（Euler 积分的 Fubini 公式）。
实线上用有限个点切分，每个点权重为 1，每个开区间包括无界区间权重为 -1。
切点集按包含关系趋于 atTop，要求在所有充分细的切分上函数在各胞腔内恒定，
且带权和为给定值。b 取最左区间的样本，x + ε 取切点 x 右邻区间的样本。
高维时先对首坐标的每条纤维积分，再对余下坐标积分。此定义不含三次族的信息。

对半代数集，这一约定等同于按胞腔维数交错求和，参见 Curry、Ghrist 和
Robinson 的 Euler Calculus with Applications to Signals and Sensing
（https://arxiv.org/abs/1202.0275，式 (4.4) 及定理 4.5）。
本题的零集处处正则，维数 2m 为偶数，故由 Poincaré 对偶，紧支撑与普通
Euler 特征数相等。下述命题使用胞腔定义，并直接断言正则性及积分值的存在唯一性。
-/

namespace OMA.S_mo_84076_c2

open Filter Topology

/-- 构造函数在实线上的 Euler 积分。 -/
def HasLineIntegral (f : ℝ → ℤ) (z : ℤ) : Prop :=
  ∀ᶠ s : Finset ℝ in atTop,
    (∀ x y : ℝ, (∀ a ∈ s, (x ≤ a ↔ y ≤ a) ∧ (a ≤ x ↔ a ≤ y)) → f x = f y) ∧
    ∀ᶠ b : ℝ in atBot, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∑ x ∈ s, (f x - f (x + ε))) - f b = z

/-- 在实坐标空间上逐次作 Euler 积分。零维空间只有一个点。 -/
def HasEulerIntegral : (n : ℕ) → ((Fin n → ℝ) → ℤ) → ℤ → Prop
  | 0, f, z => f 0 = z
  | n + 1, f, z => ∃ g : (Fin n → ℝ) → ℤ,
      (∀ y, HasLineIntegral (fun t => f (Fin.cons t y)) (g y)) ∧ HasEulerIntegral n g z

/-- 半代数集的紧支撑 Euler 特征数，即其示性函数的 Euler 积分。 -/
def HasEulerChar {n : ℕ} (V : Set (Fin n → ℝ)) (z : ℤ) : Prop :=
  HasEulerIntegral n (V.indicator (fun _ => 1)) z

/-- 题中给定的三次超曲面。 -/
def cubic (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∑ i, (x i ^ 3 - x i) = 0}

theorem main : ∀ m : ℕ,
    (∀ x ∈ cubic (2 * m + 1), ∃ i, 3 * x i ^ 2 - 1 ≠ 0) ∧
    (∀ z : ℤ, HasEulerChar (cubic (2 * m + 1)) z ↔
      z = 1 + 2 * (-1 : ℤ) ^ m * ((2 * m).choose m : ℤ)) ∧
    (∀ z : ℤ, HasEulerChar (cubic (2 * m + 1)) z → (2 : ℤ) ^ m ≤ |z|) := by
  sorry

end OMA.S_mo_84076_c2
