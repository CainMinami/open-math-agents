-- corrects: mo-422025
import Mathlib

/-!
# Counting overlaps of random intervals of measure
原题见 https://mathoverflow.net/questions/422025 。原式在零点附近取常数的协方差
会迫使过程在每个短区间上均方恒定。这里保留 r ≥ ε 的对数核，在 [0, ε] 上允许
任意可实现的连续正则化。例如取 log(δ/ε) + 1 - r/ε，所得径向核凸且递减，
可以表示为三角核的非负混合。

用指数换测度恒等式刻画连续路径上的中心平稳高斯场。对任意 t 和 q，以
exp(q X(t) - q² R(0)/2) 加权等价于将整条路径平移 q R(|t-·|)。
对有限个时刻迭代此恒等式便得到联合高斯矩母函数。径向协方差蕴含的
时间反演不变性也显式写出。路径在实线上定义，端点只用到非负时间。

下式 k = ℓ - 1，两个端点共用右端时刻 t。固定正则化后，上界对 a 和 n
同时一致。证明中的 mass 是方差归一化的辅助积分。
-/

open MeasureTheory
open scoped ENNReal
namespace OMA.S_mo_422025_c2

abbrev Path := C(ℝ, ℝ)

noncomputable scoped instance pathSpace : MeasurableSpace Path := borel Path
scoped instance pathBorel : BorelSpace Path := ⟨rfl⟩

noncomputable def weight (v q : ℝ) (x : Path) (s : ℝ) : ℝ :=
  Real.exp (q * x s - q ^ 2 * v / 2)

noncomputable def mass (v q : ℝ) (x : Path) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, weight v q x s

noncomputable def shift (R : C(ℝ, ℝ)) (t q : ℝ) (x : Path) : Path :=
  ⟨fun s => x s + q * R |t - s|, by fun_prop⟩

noncomputable def reflect (t : ℝ) (x : Path) : Path :=
  ⟨fun s => x (t - s), by fun_prop⟩

def StationaryGaussian (P : Measure Path) (R : C(ℝ, ℝ)) : Prop :=
  (∀ (t q : ℝ) (F : Path → ℝ≥0∞), Measurable F →
    (∫⁻ x, F (shift R t q x) ∂P) =
      ∫⁻ x, ENNReal.ofReal (weight (R 0) q x t) * F x ∂P) ∧
  (∀ (t : ℝ) (F : Path → ℝ≥0∞), Measurable F →
    (∫⁻ x, F x ∂P) = ∫⁻ x, F (reflect t x) ∂P)

noncomputable def endpoint (ε : ℝ) (R : C(ℝ, ℝ)) (x : Path) (t u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, Real.exp (x s - Real.log (1 / ε) / 2) * Real.exp (R |t - s|)

theorem main : ∀ (ε δ : ℝ), 0 < ε → ε < δ →
    ∀ (R : C(ℝ, ℝ)), (∀ r : ℝ, ε ≤ r → R r = Real.log (δ / min r δ)) →
    (∀ r : ℝ, 0 ≤ r → R r ≤ R 0) →
    ∀ (P : Measure Path) [IsProbabilityMeasure P], StationaryGaussian P R →
    ∀ (a : ℝ), 0 ≤ a → ∀ (n : ℕ), 1 ≤ n →
    let h : ℝ := 1 / 2 ^ n
    (∑' k : ℕ, P {x |
      let t := (k + 1 : ℕ) * h
      endpoint ε R x t (k * h) < a ∧ a < endpoint ε R x t t}) ≤
      ENNReal.ofReal (1 + Real.exp (2 * R 0)) := by
  sorry

end OMA.S_mo_422025_c2
