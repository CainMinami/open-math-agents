-- corrects: mo-351359
import Mathlib

/-!
# 总统选举博弈的纯策略均衡分类

原题 https://mathoverflow.net/questions/351359 （Chain Markov）。

对每个议题数 m 和候选人数 n，用有理网格生成一族闭集。均衡恰是立方体中
避开所有这些闭集的配置。分类一侧只用离散选举、集合运算和闭包，无需对
连续选民积分或在连续策略空间中求最优反应。它是可数极限刻画，未声称是
有限步判定算法。

在第 q 级把每个轴等分为 q+1 段。候选人可选所有端点，选民各占一个小方格，
以其左下角为代表。S、T 分别指定变动前后并列第一的候选人集合。固定 r
给不同位置之间以及第一名与落选者之间留出正间隔。令精度 p 趋于无穷，
只让并列者之间的误差趋于零。这样能区分真正的重合与无限逼近，也能检出
只能靠精确平票才有利的偏离。

另外给出一人、两人的显式分类，以及任意正维、至少三人时的结构限制。
若除某人外的所有对手都在同址，此人必须独自当选。因此全员同址不可能是均衡。
-/

namespace OMA.S_mo_351359_c2

open MeasureTheory Set
noncomputable section

abbrev Point (m : ℕ) := Fin m → ℝ
abbrev Profile (m n : ℕ) := Fin n → Point m

def compass (m : ℕ) : Set (Point m) := Icc (fun _ => -1) (fun _ => 1)

def legal (m n : ℕ) : Set (Profile m n) := {a | ∀ i, a i ∈ compass m}

variable {m n : ℕ}

def sqDist (x y : Point m) : ℝ := ∑ t, (x t - y t) ^ 2

open Classical in
def pref (a : Profile m n) (x : Point m) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ j, sqDist x (a i) ≤ sqDist x (a j)

/-- 在非空集合中均匀抽取一人时 i 被抽中的概率。 -/
def lottery (s : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ s then 1 / (s.card : ℝ) else 0

def share (a : Profile m n) (i : Fin n) : ℝ :=
  (∫ x in compass m, lottery (pref a x) i) / 2 ^ m

open Classical in
def leaders (v : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ j, v j ≤ v i

def payoff (a : Profile m n) (i : Fin n) : ℝ := lottery (leaders (share a)) i

def IsNash (a : Profile m n) : Prop :=
  a ∈ legal m n ∧ ∀ i, ∀ b ∈ compass m, payoff (Function.update a i b) i ≤ payoff a i

def tol (p : ℕ) : ℝ := 1 / ((p : ℝ) + 1)

def width (q : ℕ) : ℝ := 2 * tol q

def node (q j : ℕ) : ℝ := (j : ℝ) * width q - 1

def site (q : ℕ) {d : ℕ} (u : Fin m → Fin d) : Point m := fun t => node q (u t).val

/-- 每个小方格的体积乘以代表选民的投票权重，最后按总体积归一化。 -/
def tally (q : ℕ) (c : Profile m n) (i : Fin n) : ℝ :=
  (∑ u : Fin m → Fin (q + 1), width q ^ m * lottery (pref c (site q u)) i) / 2 ^ m

/-- dist 在函数空间中为最大坐标差。这里仅用它控制分离度，选票仍按欧氏距离投出。 -/
def spaced (r : ℕ) (c : Profile m n) : Prop :=
  ∀ i j, c i = c j ∨ tol r ≤ dist (c i) (c j)

def band (s : Finset (Fin n)) (r p : ℕ) (v : Fin n → ℝ) : Prop :=
  s.Nonempty ∧ ∀ i ∈ s, ∀ j,
    (j ∈ s → v j ≤ v i + tol p) ∧ (j ∉ s → v j + tol r ≤ v i)

/-- 固定所有下标后，这是一个有限有理点集。 -/
def centers (m : ℕ) (k : Fin n) (s t : Finset (Fin n)) (r p q : ℕ) : Set (Profile m n) :=
  {c | ∃ (u : Fin n → Fin m → Fin (q + 2)) (w : Fin m → Fin (q + 2)),
    c = (fun i => site q (u i)) ∧
    let d := Function.update c k (site q w)
    lottery s k < lottery t k ∧
    spaced r c ∧ spaced r d ∧ band s r p (tally q c) ∧ band t r p (tally q d)}

def forbidden (m : ℕ) (k : Fin n) (s t : Finset (Fin n)) (r : ℕ) : Set (Profile m n) :=
  ⋂ p : ℕ, closure (⋃ q ≥ p, centers m k s t r p q)

def classified (m n : ℕ) : Set (Profile m n) :=
  legal m n ∩ ⋂ k : Fin n, ⋂ s : Finset (Fin n), ⋂ t : Finset (Fin n),
    ⋂ r : ℕ, (forbidden m k s t r)ᶜ

theorem main :
    (∀ m n : ℕ, {a : Profile m n | IsNash a} = classified m n ∧
      IsGδ {a : Profile m n | IsNash a}) ∧
    (∀ (m : ℕ) (a : Profile m 1), IsNash a ↔ a ∈ legal m 1) ∧
    (∀ (m : ℕ) (a : Profile m 2), IsNash a ↔ a 0 = 0 ∧ a 1 = 0) ∧
    (∀ (m n : ℕ), 0 < m → 3 ≤ n → ∀ (a : Profile m n), IsNash a →
      ∀ (k : Fin n) (x : Point m), (∀ j, j ≠ k → a j = x) → payoff a k = 1) ∧
    (∀ (m n : ℕ), 0 < m → 3 ≤ n → ∀ x : Point m, ¬ IsNash (fun _ : Fin n => x)) := by
  sorry

end
end OMA.S_mo_351359_c2
