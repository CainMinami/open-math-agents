-- corrects: arxiv-2311.13071
import Mathlib

/-!
# Martin Albert Gbúr 的猜想 4.2（第 11 页）
https://arxiv.org/pdf/2311.13071

原文猜想讨论 X = V B 的 Stratonovich 签名。这里采用第 1.1 节的二进网格折线
逼近，并用式 (2) 的上极限定义尾量。固定维数和张量范数组后，所有可逆矩阵
共用同一个确定性常数 κ。零测例外集可依赖 V，时间端点则同时量化。

取 V = I 就得到原文定理 1.1 中确定 κ 的标准布朗运动尾量公式。这里显式保留
该常数在投射 ℓ¹ 范数下的已知范围 κ ≥ (d − 1)/2，见 Boedihardjo 与 Geng
https://arxiv.org/pdf/1609.08111 的定理 1.1（取 p = 1）。该下界属于此处对
布朗运动常数的规格，Lean 中没有重新证明这个外部结果。
-/

namespace OMA.S_arxiv_2311_13071_c2

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

abbrev Word (d n : ℕ) := Fin n → Fin d
abbrev Tensor (d n : ℕ) := Word d n → ℝ
abbrev Norms (d : ℕ) := (n : ℕ) → Tensor d n → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ}

/-- 按张量积的两个连续指标块分解一个词。 -/
def splitWord (d m n : ℕ) : Word d (m+n) ≃ Word d m × Word d n :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl (Fin d))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def Admissible (N : Norms d) : Prop :=
  (∀ n x, 0 ≤ N n x) ∧
  (∀ n x, N n x = 0 ↔ x = 0) ∧
  (∀ n x y, N n (x + y) ≤ N n x + N n y) ∧
  (∀ n (a : ℝ) x, N n (a • x) = |a| * N n x) ∧
  (∀ m n (x : Tensor d m) (y : Tensor d n),
    N (m+n) (fun w => x (splitWord d m n w).1 * y (splitWord d m n w).2)
      ≤ N m x * N n y) ∧
  (∀ n (σ : Equiv.Perm (Fin n)) x, N n (fun w => x (w ∘ σ)) = N n x) ∧
  (∀ i : Fin d, N 1 (fun w => if w 0 = i then 1 else 0) = 1)

def l1 (d : ℕ) : Norms d := fun _ x => ∑ w, |x w|

/-- 各坐标、尺度、区间分别使用独立标准正态随机变量。 -/
abbrev Sample (d : ℕ) := (Fin d × ℕ × ℕ) → ℝ

def law (d : ℕ) : Measure (Sample d) :=
  Measure.infinitePi (fun _ : Fin d × ℕ × ℕ => gaussianReal 0 1)

/-- 逐个单位区间作 Lévy–Ciesielski 构造，保留到网格间距 2^(-m)。
第零层给出各单位区间的增量。长度为 2^(-r) 的区间上，独立的中点修正项
标准差为 2^(-r/2)/2。更细层的修正在旧网格上消失，因此各层对应同一个
标准 d 维布朗运动的二进网格线性插值。 -/
def polygon (ω : Sample d) (m : ℕ) (t : ℝ) (i : Fin d) : ℝ :=
  (∑ k ∈ Finset.range ⌊t⌋₊, ω (i, 0, k)) + (t - ⌊t⌋₊) * ω (i, 0, ⌊t⌋₊) +
    ∑ r ∈ Finset.range m,
      let u := (2 : ℝ)^r * t
      let v := u - (⌊u⌋₊ : ℝ)
      min v (1 - v) / Real.sqrt (2^r) * ω (i, r+1, ⌊u⌋₊)

/-- 把网格端点截到 [s,t]，完全落在 s 之前的线段增量为零。 -/
def step (ω : Sample d) (m : ℕ) (s t : ℝ) (k : ℕ) : Fin d → ℝ :=
  let time := fun j : ℕ => max s (min t ((j : ℝ) / 2^m))
  polygon ω m (time (k+1)) - polygon ω m (time k)

/-- 折线的单纯形迭代积分。按时间非降顺序将 n 个字母分配到各线段，
对相应坐标增量的乘积除以各段字母个数的阶乘之积，然后求和。 -/
def level (V : Mat d) (ω : Sample d) (s t : ℝ) (n m : ℕ) : Tensor d n :=
  let K := ⌈(2 : ℝ)^m * t⌉₊
  fun w => ∑ f ∈ (Finset.univ : Finset (Fin n → Fin K)).filter Monotone,
    (∏ j, V.mulVec (step ω m s t (f j).val) (w j)) /
      ∏ k : Fin K, (((Finset.univ.filter fun j => f j = k).card.factorial : ℕ) : ℝ)

/-- 式 (2) 中的归一化项。上极限只涉及充分大的正整数 n。 -/
def term (N : Norms d) (S : (n : ℕ) → Tensor d n) (n : ℕ) : ℝ :=
  (Real.Gamma (n / (2 : ℝ) + 1) * N n (S n)) ^ ((2 : ℝ) / n)

/-- 通过最终上界和无穷多次达到的严格下界刻画有限上极限。 -/
def HasTail (a : ℕ → ℝ) (L : ℝ) : Prop :=
  (∀ b > L, ∀ᶠ n in atTop, a n < b) ∧ (∀ b < L, ∃ᶠ n in atTop, b < a n)

/-- 几乎处处对所有时间区间同时成立。要求折线签名逐阶收敛，
以其极限给出 Stratonovich 迭代积分。 -/
def TailLaw (N : Norms d) (κ : ℝ) (V : Mat d) : Prop :=
  ∀ᵐ ω ∂law d, ∀ s t : ℝ, 0 ≤ s → s < t →
    ∃ S : (n : ℕ) → Tensor d n,
      (∀ n, Tendsto (level V ω s t n) atTop (𝓝 (S n))) ∧
      HasTail (term N S) (|V.det| * κ * (t - s))

theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ N : Norms d, Admissible N →
      ∃ κ : ℝ, (N = l1 d → ((d : ℝ) - 1) / 2 ≤ κ) ∧
        ∀ V : Mat d, V.det ≠ 0 → TailLaw N κ V := by
  sorry

end
end OMA.S_arxiv_2311_13071_c2
