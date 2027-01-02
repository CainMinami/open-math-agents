-- corrects: mo-317221
import Mathlib

/-!
# 对称随机游走首次上穿的平均超越量

https://mathoverflow.net/questions/317221

在典范独立同分布路径空间上，坐标从 0 编号。按原题取单侧严格上穿，
先证明上穿几乎必然发生。公式只用步长分布和剩余距离，每轮求一次
一维积分。最后的不等式给出任意截断阶数的误差上界，t 可以自由选取。
-/

namespace OMA.S_mo_317221_c2

open MeasureTheory Filter
open scoped Topology
noncomputable section

abbrev paths (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => ν)

def walk (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, w i

def tau (L : ℝ) (w : ℕ → ℝ) : ℕ := sInf {n | L < walk w n}

def approx (ν : Measure ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, y => ∫ x, if y < x then x - y else approx ν n (y - x) ∂ν

theorem main : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    ν.map (fun x => -x) = ν →
    (∀ᵐ x ∂ν, x ∈ Set.Icc (-1 : ℝ) 1) →
    ν {0} ≠ 1 →
    ∀ L : ℝ, 1 ≤ L →
    (∀ᵐ w ∂paths ν, L < walk w (tau L w)) ∧
    Integrable (fun w => walk w (tau L w)) (paths ν) ∧
    let h := (∫ w, walk w (tau L w) ∂paths ν) - L
    Tendsto (fun n => approx ν n L) atTop (𝓝 h) ∧
    ∀ (n : ℕ) (t : ℝ), 0 < t →
      0 ≤ h - approx ν n L ∧
      h - approx ν n L ≤ 1 - Real.exp (-(L + 1) * t) +
        ((∫ x, Real.exp (x * t) ∂ν)⁻¹) ^ n := by
  sorry

end
end OMA.S_mo_317221_c2
