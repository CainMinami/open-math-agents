-- corrects: mo-338869
import Mathlib

/-!
# Real matrices with complex eigenvalues of bounded modulus

原题见 https://mathoverflow.net/questions/338869

按作者补充说明和 Ofer Zeitouni 的回答，取实 Ginibre 矩阵，所有元素独立，
服从 N(0, 1/n)。任取与矩阵独立的球面方向，像落在单位球外的概率趋于 1/2。
方向按归一化球面面积抽取时，这个概率就是被扩张的球面面积占比的期望。

对逐次独立抽取的矩阵，给出长乘积的欧氏算子范数期望上界、
ε 和 δ 概率估计以及几乎必然收敛。收缩率界中的常数 c 与维数无关。

原题最初的严格谱条件需要单独处理，因为实 Ginibre 矩阵可能有实特征值。
最后一项给出任意大维数的 i.i.d. 反例。两种矩阵的特征根都非实且模小于 1，
每个单位方向至少有一半的概率被扩张，乘积的算子范数几乎必然趋于无穷。
-/

namespace OMA.S_mo_338869_c2

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace ENNReal

abbrev Idx (n : ℕ) := ↥(Finset.range n)
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Idx n)
abbrev Rows (n : ℕ) := Idx n → Vec n

/-- 每行独立抽取一个标准高斯向量，行内各坐标也相互独立。 -/
noncomputable abbrev gin (n : ℕ) : Measure (Rows n) :=
  Measure.pi fun _ : Idx n => stdGaussian (Vec n)

/-- 第 i 行为 Gᵢ / √n 的实矩阵，视为欧氏空间上的算子。 -/
noncomputable def scaled (n : ℕ) (G : Rows n) : Vec n →L[ℝ] Vec n :=
  (Real.sqrt n)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j => G i j)

/-- 按抽取顺序依次左乘，空乘积为恒等算子。 -/
noncomputable def product {ι : Type} [Fintype ι] {α : Type}
    (A : α → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (ω : ℕ → α) :
    ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι
  | 0 => 1
  | k + 1 => A (ω k) * product A ω k

abbrev Block (m : ℕ) := Bool × Bool × Fin (m + 1)

noncomputable abbrev coins : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure

theorem main :
    (∀ σ : (n : ℕ) → Measure (Vec n),
      (∀ n, IsProbabilityMeasure (σ n)) →
      (∀ n, 0 < n → ∀ᵐ x ∂σ n, ‖x‖ = 1) →
      Tendsto (fun n => ((σ n).prod (gin n)).real
        {p | 1 < ‖scaled n p.2 p.1‖}) atTop (𝓝 (1 / 2 : ℝ))) ∧
    (∃ r : ℕ → ℝ≥0∞,
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (r n).toReal ≤ 1 - c / n) ∧
      ∀ n : ℕ, 0 < n →
        let P := Measure.infinitePi fun _ : ℕ => gin n
        r n < 1 ∧
        (∀ k : ℕ, (∫⁻ ω, ‖product (scaled n) ω k‖ₑ ∂P) ≤ n * r n ^ k) ∧
        (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ k in atTop,
          P.real {ω | ε ≤ ‖product (scaled n) ω k‖} < δ) ∧
        (∀ᵐ ω ∂P, Tendsto (fun k => ‖product (scaled n) ω k‖) atTop (𝓝 0))) ∧
    (∀ m : ℕ, ∃ A : Bool → Matrix (Block m) (Block m) ℝ,
      A false ≠ A true ∧
      (∀ b z, Polynomial.eval z ((A b).map (algebraMap ℝ ℂ)).charpoly = 0 →
        z.im ≠ 0 ∧ ‖z‖ < 1) ∧
      (∀ x : EuclideanSpace ℝ (Block m), ‖x‖ = 1 →
        1/2 ≤ (PMF.uniformOfFintype Bool).toMeasure.real
          {b | 1 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A b) x‖}) ∧
      ∀ᵐ ω ∂coins, Tendsto (fun k =>
        ‖product (fun b => Matrix.toEuclideanCLM (𝕜 := ℝ) (A b)) ω k‖) atTop atTop) := by
  sorry

end OMA.S_mo_338869_c2
