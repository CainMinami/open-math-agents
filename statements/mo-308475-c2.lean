-- corrects: mo-308475
import Mathlib

/-!
# 半空间上均匀抽样与象限包极点数

原题 https://mathoverflow.net/questions/308475

取维数 D = d + 2。按 Har-Peled, On the Expected Complexity of Random Convex Hulls,
定义 4.3，样本点暴露当且仅当以它为顶点的某个开正交象限不含其他样本点。
在正有限体积的窗口内，独立均匀样本几乎处处没有坐标并列。
由交换性与期望的线性性，n + 1 个点的期望暴露点数等于
(n + 1) 乘以第一个点相对其余 n 个点暴露的概率。

整个半空间上没有归一化的均匀体积概率。即便尝试用递增的紧窗口
穷尽同一半空间，也无法唯一确定期望及其增长阶。固定样本量后先取窗口极限，
第一种穷尽给出的极限随样本量次线性增长，第二种给出的极限等于样本量。
精确分界是 2^D 个点。至多这么多点时，每个点都有空象限，任一
正有限体积窗口都给出相同期望。超过分界时，第一种穷尽下的期望
在每个固定样本量都与样本量保持正距离。
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OMA.S_mo_308475_c2

abbrev Point (d : ℕ) := Fin (d + 2) → ℝ

def halfSpace (d : ℕ) : Set (Point d) := {x | 0 ≤ x 0}

def exposed (d n : ℕ) : Set (Point d × (Fin n → Point d)) :=
  {z | ∃ s : Fin (d + 2) → Bool, ∀ i : Fin n,
    ¬ ∀ j, if s j then z.1 j < z.2 i j else z.2 i j < z.1 j}

def exposedAt {d n : ℕ} (i : Fin (n+1)) : Set (Fin (n+1) → Point d) :=
  {x | (x i, fun j => x (i.succAbove j)) ∈ exposed d n}

noncomputable def extremeCount {d n : ℕ} (x : Fin (n+1) → Point d) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => x ∈ exposedAt i).card

noncomputable def expected {d : ℕ} (W : Set (Point d)) (n : ℕ) : ℝ :=
  ∫ x : Fin (n+1) → Point d, (extremeCount x : ℝ)
    ∂Measure.pi (fun _ => cond volume W)

def exhausts {d : ℕ} (W : ℕ → Set (Point d)) : Prop :=
  Monotone W ∧ (⋃ k, W k) = halfSpace d ∧
    ∀ k, IsCompact (W k) ∧ 0 < volume (W k) ∧ volume (W k) < ∞

theorem main :
    ∀ d : ℕ, (∀ c : ℝ≥0∞, ¬ IsProbabilityMeasure (c • volume.restrict (halfSpace d))) ∧
      (∀ n : ℕ, n < 2^(d+2) → ∀ W : Set (Point d), 0 < volume W → volume W < ∞ →
        expected W n = (n + 1 : ℝ)) ∧
      ∃ (A B : ℕ → Set (Point d)) (L : ℕ → ℝ), exhausts A ∧ exhausts B ∧
        (∀ n, Tendsto (fun k => expected (A k) n) atTop (𝓝 (L n))) ∧
        (∀ n, 2^(d+2) ≤ n → L n < n + 1) ∧
        Tendsto (fun n => L n / (n + 1)) atTop (𝓝 0) ∧
        (∀ n : ℕ, Tendsto (fun k => expected (B k) n) atTop (𝓝 (n + 1 : ℝ))) := by
  sorry

end OMA.S_mo_308475_c2
