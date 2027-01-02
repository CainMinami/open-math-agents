-- corrects: arxiv-2101.01100
import Mathlib

/-!
# Wasserstein 重心最优值的计算复杂度

Altschuler 与 Boix-Adserà，https://arxiv.org/abs/2101.01100，式 (1.1) 和定理 1.1。
给定 k 个有理离散分布，每个有至多 n 个原子（允许补零），维度为 d，
坐标和质量的位长上界为 B。问等权二次 Wasserstein 重心的最优值能否在
poly(k,d,n,B) 时间内精确计算。这里 d 随输入增长。

用无权 Max-Cut 的最优值不在多项式时间内可计算来表述 P ≠ NP 的等价假设。
无权 Max-Cut 的判定版是 NP 完全的（Garey, Johnson, Stockmeyer, 1976，
Some simplified NP-complete graph problems），最优值与判定版可用比较和二分互求。
这里证明从重心算法到 Max-Cut 算法的归约，不在此重新证明该经典 NP 完全性结果。
图用定向关联矩阵表示，允许平行边，边的方向不影响割。每个顶点对应一个分布，
在该行和它的相反向量上各放一半质量。对有 k 个顶点和 d 条边的图，证明重心
最优值恰为 2d/k − 4 MaxCut(G)/k²。归约只用到 n = B = 2 的情形。

计算模型是确定性有限控制多栈机。固定的逐字母展开装入二进制栈，每步查看各栈顶，
弹出并写入由状态和栈顶决定的有限串。停机时用固定的有理算术表达式读取二进制栈和
输入的前两个尺寸。装入与读出均只需多项式时间，读出表达式的大小与输入无关。
这个模型能用两个栈模拟纸带，反向模拟只需多项式开销。下述时间界计数栈机转移。
-/

namespace OMA.S_arxiv_2101_01100_c2

open MeasureTheory
open scoped ENNReal

inductive Expr (w : ℕ) where
  | const (c : ℚ)
  | rows
  | cols
  | reg (i : Fin w)
  | sub (a b : Expr w)
  | mul (a b : Expr w)
  | div (a b : Expr w)

def Expr.eval {w : ℕ} (k d : ℕ) (z : Fin w → List Bool) : Expr w → ℚ
  | .const c => c
  | .rows => k
  | .cols => d
  | .reg i => ((z i).foldr (fun b a => b.toNat + 2 * a) (0 : ℕ) : ℕ)
  | .sub a b => a.eval k d z - b.eval k d z
  | .mul a b => a.eval k d z * b.eval k d z
  | .div a b => a.eval k d z / b.eval k d z

structure Machine (A : Type) where
  w : ℕ
  states : ℕ
  start : Fin states
  load : Fin w → A → List Bool
  step : Fin states → (Fin w → Option Bool) → Option (Fin states × (Fin w → List Bool))
  out : Expr w

def Machine.run {A : Type} (M : Machine A) (word : List A) (t : ℕ) :
    Fin M.states × (Fin M.w → List Bool) :=
  let advance := fun (s : Fin M.states × (Fin M.w → List Bool)) =>
    (M.step s.1 (fun i => (s.2 i).head?)).elim s
      (fun qb => (qb.1, fun i => qb.2 i ++ (s.2 i).tail))
  advance^[t] (M.start, fun i => word.flatMap (M.load i))

def Machine.returns {A : Type} (M : Machine A) (k d : ℕ) (word : List A) (t : ℕ)
    (v : ℝ) : Prop :=
  let s := M.run word t
  M.step s.1 (fun i => (s.2 i).head?) = none ∧ (M.out.eval k d s.2 : ℝ) = v

/-- 关联表的每个单元格表示出端、入端或非端点。 -/
inductive Letter where
  | tick | endRows | endCols | row | src | dst | blank

structure Graph (k d : ℕ) where
  u : Fin d → Fin k
  v : Fin d → Fin k
  ne : ∀ e, u e ≠ v e

def Graph.cell {k d : ℕ} (G : Graph k d) (i : Fin k) (e : Fin d) : Letter :=
  if i = G.u e then .src else if i = G.v e then .dst else .blank

def Graph.code {k d : ℕ} (G : Graph k d) : List Letter :=
  List.replicate k .tick ++ [.endRows] ++ List.replicate d .tick ++ [.endCols] ++
    (List.finRange k).flatMap (fun i => .row :: (List.finRange d).map (G.cell i))

def Graph.cut {k d : ℕ} (G : Graph k d) (s : Fin k → Bool) : ℕ :=
  ∑ e : Fin d, if s (G.u e) = s (G.v e) then 0 else 1

def Graph.opt {k d : ℕ} (G : Graph k d) : ℕ :=
  Finset.univ.sup G.cut

def MaxCutInP : Prop :=
  ∃ (M : Machine Letter) (p : Polynomial ℕ), ∀ (k d : ℕ), 0 < k → 0 < d →
    ∀ G : Graph k d, ∃ t ≤ p.eval (k + d), M.returns k d G.code t G.opt

/-- 第 i 个分布的第 j 个原子的质量和坐标。重心问题的外权重均为 1/k。 -/
structure Data (k d n : ℕ) where
  mass : Fin k → Fin n → ℚ
  x : Fin k → Fin n → Fin d → ℚ
  nonneg : ∀ i j, 0 ≤ mass i j
  total : ∀ i, ∑ j, mass i j = 1

def fits (B : ℕ) (q : ℚ) : Prop :=
  q.num.natAbs < 2 ^ B ∧ q.den < 2 ^ B

def Data.bounded {k d n : ℕ} (D : Data k d n) (B : ℕ) : Prop :=
  (∀ i j, fits B (D.mass i j)) ∧ ∀ i j e, fits B (D.x i j e)

def unary (m : ℕ) : List Bool := List.replicate m true ++ [false]

def binary (m : ℕ) : List Bool := unary m.bits.length ++ m.bits

def ratCode (q : ℚ) : List Bool :=
  decide (q < 0) :: (binary q.num.natAbs ++ binary q.den)

/-- 三个尺寸用一元编码。每行先给出质量，再按坐标顺序列出各原子的坐标值。 -/
def Data.code {k d n : ℕ} (D : Data k d n) : List Bool :=
  unary k ++ unary d ++ unary n ++ (List.finRange k).flatMap (fun i =>
    (List.finRange n).flatMap (fun j => ratCode (D.mass i j)) ++
    (List.finRange d).flatMap (fun e =>
      (List.finRange n).flatMap (fun j => ratCode (D.x i j e))))

abbrev Point (d : ℕ) := Fin d → ℝ

def sqDist {d : ℕ} (x y : Point d) : ℝ := ∑ e, (x e - y e) ^ 2

/-- 对每个 i，π i j 是耦合在第 j 个输入原子上的切片。所有切片之和为同一个
任意 Borel 概率测度 ν。对这些耦合与 ν 一起取下确界，得到 ∑ᵢ W₂²(μᵢ,ν)
的下确界。候选重心没有支撑限制。 -/
def Data.costs {k d n : ℕ} (D : Data k d n) : Set ℝ≥0∞ :=
  {c | ∃ (ν : Measure (Point d)) (π : Fin k → Fin n → Measure (Point d)),
    ν Set.univ = 1 ∧
    (∀ i j, π i j Set.univ = ENNReal.ofReal (D.mass i j : ℝ)) ∧
    (∀ i, ∑ j, π i j = ν) ∧
    c = ∑ i, ∑ j, ∫⁻ y, ENNReal.ofReal (sqDist (fun e => D.x i j e) y) ∂(π i j)}

noncomputable def Data.value {k d n : ℕ} (D : Data k d n) : ℝ :=
  (sInf D.costs).toReal / (k : ℝ)

def BarycenterInP : Prop :=
  ∃ (M : Machine Bool) (p : Polynomial ℕ), ∀ (k d n B : ℕ), 0 < k → 0 < d → 0 < n →
    ∀ D : Data k d n, D.bounded B →
      ∃ t ≤ p.eval (k + d + n + B), M.returns k d D.code t D.value

theorem main : ¬ MaxCutInP → ¬ BarycenterInP := by sorry

end OMA.S_arxiv_2101_01100_c2
