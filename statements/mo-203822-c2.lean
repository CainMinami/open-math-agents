-- corrects: mo-203822
import Mathlib

namespace OMA.S_mo_203822_c2

open Filter
open scoped Topology

noncomputable section

/-- 高斯积分定义的互补误差函数。 -/
def erfc (z : ℝ) : ℝ :=
  1 - (2 / Real.sqrt Real.pi) * ∫ y in (0 : ℝ)..z, Real.exp (-(y ^ 2))

def scale (p R : ℝ) : ℝ := Real.sqrt (2 * (R * p - 1))

def Solves (p R B σ : ℝ) : Prop :=
  σ ≠ 0 ∧ σ ^ 2 = ∫ x in (0 : ℝ)..1,
    ((1/2 : ℝ) * erfc ((x+B)/(scale p R * σ)) +
     (1/2 : ℝ) * erfc ((x-B)/(scale p R * σ))) ^ (p-1) * x

/-- 令 t = 1 / |σ|，d = sign(σ) / scale，n = p - 1。
把缩放后的积分上限 t 和位移 b 分开，便于分别比较。 -/
def kernel (n d x b : ℝ) : ℝ :=
  ((1/2 : ℝ) * erfc (d * (x+b)) + (1/2 : ℝ) * erfc (d * (x-b))) ^ n

def J (n d t b : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, kernel n d x b * x

/-- 首次达到阈值的倒数，空集时取 0，表示该符号下无根。 -/
def magnitude (n d B : ℝ) : ℝ :=
  (sInf {t : ℝ | 0 ≤ t ∧ 1 ≤ J n d t (|B| * t)})⁻¹

/-- 用有理端点构造的区间筛法。若两个对角上的积分界排除了 1，
则删去整个开区间。只需在有理网格上取样。 -/
def survives (n d B t : ℝ) : Prop :=
  ∀ l r : ℚ, 0 ≤ (l : ℝ) → (l : ℝ) < t → t < (r : ℝ) →
    J n d l (|B| * r) ≤ 1 ∧ 1 ≤ J n d r (|B| * l)

/-- MathOverflow 203822。对每个符号 s，给出最大模根、存在判据及全部根。
B ≠ 0 时两种符号都有根。B = 0 时，存在性等价于某个有限上限的 J 超过 1。
当 n*d ≥ 0（特别是 p ≥ 1 的正根）或 B = 0 时，每个这样的符号至多有一个根。
B 趋于 0 时该符号下所有根的模趋于 B = 0 的解的模，若无解则趋于 0。
固定 R > 0，p 趋于无穷时，B ≠ 0 的正根趋于 0，B = 0 时最终无正根。
所有负根均趋于负无穷。
原题见 https://mathoverflow.net/questions/203822 。 -/
theorem main :
    (∀ p R : ℝ, 1 < R*p → ∀ s : ℝ, s = 1 ∨ s = -1 →
      let n := p - 1
      let d := s / scale p R
      (∀ B : ℝ,
        (0 < magnitude n d B ↔ B ≠ 0 ∨ ∃ T : ℝ, 0 < T ∧ 1 < J n d T 0) ∧
        (n*d ≤ 0 → 1/2 ≤ magnitude n d B) ∧
        (0 < magnitude n d B → Solves p R B (s * magnitude n d B)) ∧
        (∀ m : ℝ, 0 < m →
          (Solves p R B (s*m) ↔
            m ≤ magnitude n d B ∧
            (if 0 ≤ n*d ∨ B = 0 then m = magnitude n d B
             else survives n d B m⁻¹)))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℝ in 𝓝 0, ∀ m : ℝ, 0 < m →
        Solves p R B (s*m) → |m - magnitude n d 0| < ε)) ∧
    (∀ R B : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ p : ℝ in atTop, 1 < R*p ∧
        ((∃ m : ℝ, 0 < m ∧ Solves p R B m) ↔ B ≠ 0) ∧
        ∀ m : ℝ, 0 < m →
          (Solves p R B m → m < ε) ∧ (Solves p R B (-m) → ε⁻¹ < m)) := by
  sorry

end

end OMA.S_mo_203822_c2
