-- corrects: mo-356682
import Mathlib

/-!
# 稀疏观测下的 Padé–Laplace 估计
原题 https://mathoverflow.net/questions/356682

原题未指定噪声律。采用逐点绝对误差界，以给定数据下最大增长率的
最坏绝对误差衡量数据利用效率。分析直接以非负求积权重估计 Laplace
变换的做法，不假定能观测未来的尾积分。以 s-z 为变换变量，quad 取
∑ w(t)y(t)exp(-(s-z)t) 的第 j 个 Taylor 系数。pade 在部分分式形式下
匹配前 2n 项，即 [n-1/n] 条件，每个 a/(s-z-k) 来自 a exp(kt)。
只把正留数、互异实极点且在收敛域内展开的解解释为群体模型。

短窗口 sT ≤ 1 且加权平均时刻大于 T/2 时（例如正权样本集中在后半段），
一阶极点非正，更高阶无法取得上述分解。直接拟合所有相容模型的最大
速率范围，取上下确界中点，在已知速率上界时达到条件 minimax，
并在上述窗口严格改进一阶估计。无先验上界时，即使只允许两个群体，
任意有限采样和任意正误差下也不存在统一有限误差保证。
-/

namespace OMA.S_mo_356682_c2
noncomputable section

def quad (D : Finset ℝ) (w y : ℝ → ℝ) (s : ℝ) (j : ℕ) : ℝ :=
  ∑ t ∈ D, w t * y t * Real.exp (-s*t) * t^j / j.factorial

def pade (m : ℕ → ℝ) (s : ℝ) {n : ℕ} (a k : Fin n → ℝ) : Prop :=
  Function.Injective k ∧ (∀ i, 0 < a i ∧ k i < s) ∧
  ∀ j < 2*n, m j = ∑ i, a i / (s-k i)^(j+1)

def rates (D : Finset ℝ) (y : ℝ → ℝ) (ε : ℝ) (N : ℕ) : Set ℝ :=
  {K | ∃ n ≤ N, ∃ a k : Fin n → ℝ, Function.Injective k ∧
    (∀ i, 0 < a i ∧ 0 < k i ∧ k i ≤ K) ∧ (∃ i, k i = K) ∧
    ∀ t ∈ D, |(∑ i, a i * Real.exp (k i*t)) - y t| ≤ ε}

def riskBound (S : Set ℝ) (x r : ℝ) : Prop := ∀ K ∈ S, |K-x| ≤ r

theorem main :
    (∀ (D : Finset ℝ) (ε : ℝ), 0 < ε →
      1 ∈ rates D Real.exp ε 1 ∧ ∀ x r : ℝ, ¬ riskBound (rates D Real.exp ε 2) x r) ∧
    ∀ (D : Finset ℝ) (w y : ℝ → ℝ) (ε B s T : ℝ) (N : ℕ),
      0 ≤ ε → B < s → 0 < T → s*T ≤ 1 →
      (∀ t ∈ D, 0 ≤ t ∧ t ≤ T ∧ 0 ≤ w t ∧ 0 ≤ y t) →
      let S := rates D y ε N ∩ Set.Iic B
      let m := quad D w y s
      let c := (sSup S + sInf S)/2
      let d := (sSup S - sInf S)/2
      S.Nonempty →
      (∀ x r : ℝ, riskBound S x r ↔ d + |x-c| ≤ r) ∧ riskBound S c d ∧
      (0 < m 0 → T*m 0 < 2*m 1 →
        let p := s - m 0 / m 1
        p ≤ 0 ∧ (∃ a : Fin 1 → ℝ, pade m s a (fun _ => p)) ∧
        (∀ (n : ℕ) (a k : Fin n → ℝ), 0 < n → pade m s a k →
          n = 1 ∧ ∀ i, k i = p) ∧ ¬ riskBound S p d) := by sorry

end
end OMA.S_mo_356682_c2
