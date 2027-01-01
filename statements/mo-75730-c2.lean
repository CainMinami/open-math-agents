-- corrects: mo-75730
import Mathlib

/-!
# 不同中心的两个椭球交集的最小体积外包
原题 https://mathoverflow.net/questions/75730

在任意有限维欧氏空间中，用因子 W 表示二次型矩阵 WᵀW。
任意半正定矩阵都可这样分解，允许 W 奇异，因此包含无限柱体。
输出采用 ‖A x + b‖ ≤ 1 的形式。若 det A ≠ 0，中心为 -A⁻¹b，
形状矩阵为 AᵀA。这一参数化遍历所有正定椭球。

先用线性方程求叠置映射 x ↦ (W x, V x) 的左逆 L。无解当且仅当
非空交集无界。有解时用 L 算出半径上界 R，在球内取有限 δ 网。
例如在球内取步长 δ/(n+1) 的格点，逐坐标向零取整即得所需覆盖。
只保留可能靠近交集的网点，并给输出约束预留 ‖A‖δ 的余量。
每轮在稠密参数序列的有限前缀中最大化 |det A|，可用有理坐标
枚举。把零参数放在首位，确保每一轮都有通过检验的候选。
无需事先列出交集中的点。每轮检验是有限的，最优性是极限结论。
若有界交集无内点，同一搜索的体积趋于零，但不存在最小正定外包。
-/

namespace OMA.S_mo_75730_c2

open Filter MeasureTheory Metric
open scoped Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Op (n : ℕ) := Space n →L[ℝ] Space n
abbrev Param (n : ℕ) := Op n × Space n

variable {n : ℕ}

noncomputable def radius (W V : Op n) (c d : Space n)
    (L : (Space n × Space n) →L[ℝ] Space n) : ℝ :=
  1 + ‖L‖ * max (1 + ‖W c‖) (1 + ‖V d‖)

def cylinder (W : Op n) (c : Space n) : Set (Space n) :=
  {x | ‖W (x - c)‖ ≤ 1}

def region (p : Param n) : Set (Space n) :=
  {x | ‖p.1 x + p.2‖ ≤ 1}

noncomputable def score (p : Param n) : ℝ := |p.1.det|

def encloses (K : Set (Space n)) (p : Param n) : Prop :=
  0 < score p ∧ K ⊆ region p

noncomputable def mesh (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

def setup (K : Set (Space n)) (R : ℝ) (G : ℕ → Finset (Space n))
    (u : ℕ → Param n) : Prop :=
  0 < R ∧ K ⊆ closedBall 0 R ∧ DenseRange u ∧ u 0 = 0 ∧
  ∀ m, (∀ y ∈ G m, y ∈ closedBall 0 R) ∧
    ∀ x ∈ closedBall (0 : Space n) R, ∃ y ∈ G m, dist x y ≤ mesh m

def passes (W V : Op n) (c d : Space n) (G : ℕ → Finset (Space n))
    (m : ℕ) (p : Param n) : Prop :=
  ∀ y ∈ G m, ‖W (y - c)‖ ≤ 1 + ‖W‖ * mesh m →
    ‖V (y - d)‖ ≤ 1 + ‖V‖ * mesh m →
    ‖p.1 y + p.2‖ + ‖p.1‖ * mesh m ≤ 1

def winner (W V : Op n) (c d : Space n) (G : ℕ → Finset (Space n))
    (u : ℕ → Param n) (m : ℕ) (p : Param n) : Prop :=
  (∃ i ≤ m, u i = p) ∧ passes W V c d G m p ∧
    ∀ i ≤ m, passes W V c d G m (u i) → score (u i) ≤ score p

theorem main :
    ∀ (n : ℕ) (W V : Op n) (c d : Space n), c ≠ d →
    (interior (cylinder W c)).Nonempty → (interior (cylinder V d)).Nonempty →
    let K := cylinder W c ∩ cylinder V d
    K.Nonempty →
    (Bornology.IsBounded K ↔ ∃ L : (Space n × Space n) →L[ℝ] Space n,
      Function.LeftInverse L (W.prod V)) ∧
    (∀ L : (Space n × Space n) →L[ℝ] Space n, Function.LeftInverse L (W.prod V) →
      ∃ G u, setup K (radius W V c d L) G u) ∧
    (¬ Bornology.IsBounded K → ¬ ∃ p, encloses K p) ∧
    (Bornology.IsBounded K →
      (∃ p, encloses K p) ∧
      (¬ (interior K).Nonempty → ∀ p, encloses K p →
        ∃ q, encloses K q ∧ volume (region q) < volume (region p)) ∧
      ∀ R G u, setup K R G u →
        (∀ m, ∃ p, winner W V c d G u m p) ∧
        ∀ a : ℕ → Param n, (∀ m, winner W V c d G u m (a m)) →
          (∀ m, K ⊆ region (a m)) ∧
          (∀ᶠ m in atTop, encloses K (a m)) ∧
          (¬ (interior K).Nonempty →
            Tendsto (fun m => volume (region (a m))) atTop (𝓝 0)) ∧
          ((interior K).Nonempty →
            ∃ p, encloses K p ∧
              (∀ q, encloses K q → volume (region p) ≤ volume (region q)) ∧
              (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 p)) ∧
              Tendsto (fun m => volume (region (a m))) atTop (𝓝 (volume (region p))))) := by sorry

end OMA.S_mo_75730_c2
