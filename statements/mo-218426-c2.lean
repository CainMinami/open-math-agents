-- corrects: mo-218426
import Mathlib

/-!
[原题](https://mathoverflow.net/questions/218426) 的第 1 问涉及文献用语。
这是用条件最大似然拟合条件密度，属于 distributional regression。
Rigby 与 Stasinopoulos 的 Generalized additive models for location, scale and shape
(2005, doi 10.1111/j.1467-9876.2005.00510.x) 讨论多个分布参数的回归与拟合。
Bishop 的 Mixture Density Networks (1994) 讨论神经网络输出混合分布参数。

下面依次处理第 2 至 4 问。线性参数搜索以稠密序列的前缀为候选集，
在观测密度连续且为正的可行点上给出任意精度保证，无需假定最优解存在。
高斯模型采用原题对数所要求的正尺度。若一个样本可被尺度超平面单独分离，
且均值拟合该样本，则其余响应任意时负对数似然仍无下界。
最后对固定分量构造连续混合权重，允许输入重复及分量密度取零。
乘积似然也覆盖所有候选似然均为零的情形。结论针对训练集，不保证泛化。
-/
namespace OMA.S_mo_218426_c2
noncomputable section
open MeasureTheory

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Coeff (m k : ℕ) := Fin k → Vec m

def Density (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ z, 0 ≤ f z) ∧ (∫ z, f z) = 1

def pred {m k : ℕ} (A : Coeff m k) (u : Vec m) : Vec k :=
  fun j => A j ⬝ᵥ u

def loss {m : ℕ} (μ σ u : Vec m) (z : ℝ) : ℝ :=
  ((z - μ ⬝ᵥ u) / (σ ⬝ᵥ u)) ^ 2 / 2 + Real.log (σ ⬝ᵥ u)

def mix {m N : ℕ} (f : Fin N → ℝ → ℝ) (p : Vec m → Vec N) (u : Vec m) (z : ℝ) :=
  ∑ j, p u j * f j z

theorem main :
    (∀ (m n k : ℕ) (x : Fin n → Vec m) (y : Fin n → ℝ)
        (f : Vec k → ℝ → ℝ), (∀ t, Density (f t)) →
      ∀ d : ℕ → Coeff m k, DenseRange d →
      let val := fun (A : Coeff m k) (i : Fin n) => f (pred A (x i)) (y i)
      let score := fun A => ∑ i, Real.log (val A i)
      ∀ A, (∀ i, ContinuousAt (fun B => val B i) A ∧ 0 < val A i) →
      ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L, ∃ r ≤ l,
        (∀ i, 0 < val (d r) i) ∧ score A - ε < score (d r) ∧
        ∀ s ≤ l, (∀ i, 0 < val (d s) i) → score (d s) ≤ score (d r)) ∧
    (∀ (m n : ℕ) (x : Fin (n+1) → Vec m) (y : Fin (n+1) → ℝ)
        (μ a b : Vec m), μ ⬝ᵥ x 0 = y 0 → a ⬝ᵥ x 0 = 0 →
        (∀ i : Fin n, 0 < a ⬝ᵥ x i.succ) → (∀ i, 0 < b ⬝ᵥ x i) →
        ∀ C : ℝ, ∃ σ : Vec m, (∀ i, 0 < σ ⬝ᵥ x i) ∧
          (∑ i, loss μ σ (x i) (y i)) < C) ∧
    (∀ (m n N : ℕ) [NeZero N] (x : Fin n → Vec m) (y : Fin n → ℝ)
        (f : Fin N → ℝ → ℝ), (∀ j, Density (f j)) →
      ∃ p : Vec m → Vec N, Continuous p ∧ (∀ u, p u ∈ stdSimplex ℝ (Fin N)) ∧
        (∀ u, Density (mix f p u)) ∧
        ∀ q : Vec m → Vec N, (∀ u, q u ∈ stdSimplex ℝ (Fin N)) →
          (∏ i, mix f q (x i) (y i)) ≤ ∏ i, mix f p (x i) (y i)) := by sorry

end
end OMA.S_mo_218426_c2
