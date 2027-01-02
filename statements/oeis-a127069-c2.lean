-- corrects: oeis-a127069
import Mathlib

/-!
# A127069 — Pauli 图的线数

来源 https://oeis.org/A127069 ，Colin Barker 于 2019 年 5 月 28 日提出的三个猜想。
线数采用 Planat 和 Saniga 的 Pauli graph and finite projective lines/geometries
（https://arxiv.org/pdf/quant-ph/0703154 第 11 页，式 (10)、(11) 及表 5）的约定。

表中 L 是伪几何的线数参数。部分几何中每条线含 s+1 个点，每对相邻点恰在一条线上，
所以 L 是有序邻接对总数除以 (s+1)s。这里直接用 Pauli 图的最大团大小取线长，
并在定理中证明它等于式 (11) 在 q=2 时的 s+1，同时验证图具有式 (10) 的强正则参数。
还证明除法整除，且任意这样的直线分解都有恰好 L 条线。
伪几何参数本身不要求存在这种分解，L 也不计数所有极大团。
序列从 n=2 开始，生成函数在整数形式幂级数环中以交叉相乘的形式表述。
-/

namespace OMA.S_oeis_a127069_c2

open Finset

/-- 忽略整体相位的 n 比特 Pauli 字，两个分量分别记录 X 和 Z 的指数。 -/
abbrev Word (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- 标准辛形式。两字交换当且仅当配对为零。 -/
def pairing {n : ℕ} (x y : Word n) : ZMod 2 :=
  ∑ i, (x.1 i * y.2 i - x.2 i * y.1 i)

/-- 去掉恒等算符。 -/
def points (n : ℕ) : Finset (Word n) := univ.erase 0

/-- Pauli 图的全部有序邻接对。 -/
def arcs (n : ℕ) : Finset (Word n × Word n) :=
  ((points n) ×ˢ (points n)).filter fun p => p.1 ≠ p.2 ∧ pairing p.1 p.2 = 0

/-- 顶点 x 的邻域。 -/
def neighbors {n : ℕ} (x : Word n) : Finset (Word n) :=
  (points n).filter fun y => x ≠ y ∧ pairing x y = 0

/-- 最大的两两交换非恒等 Pauli 字集合的大小。 -/
noncomputable def width (n : ℕ) : ℕ := by
  classical
  exact ((points n).powerset.filter fun C => ∀ x ∈ C, ∀ y ∈ C, pairing x y = 0).sup card

/-- 表 5 的 L，由图自身的有序边数和团数确定。 -/
noncomputable def a (n : ℕ) : ℕ := (arcs n).card / (width n * (width n - 1))

/-- 每条线都是最大团，所有线的有序异点对恰好分割图的有序边。 -/
def IsLineSystem {n : ℕ} (L : Finset (Finset (Word n))) : Prop :=
  (∀ C ∈ L, C ⊆ points n ∧ C.card = width n) ∧
  (L : Set (Finset (Word n))).PairwiseDisjoint Finset.offDiag ∧
  L.biUnion Finset.offDiag = arcs n

/-- 式 (10) 的顶点数、度数、两类公共邻点数及线数参数。 -/
def HasParameters (n s t α : ℕ) : Prop :=
  (points n).card * α = (s + 1) * (s * t + α) ∧
  (∀ x ∈ points n, (neighbors x).card = s * (t + 1)) ∧
  (∀ x ∈ points n, ∀ y ∈ points n, x ≠ y →
    (neighbors x ∩ neighbors y).card =
      if (x, y) ∈ arcs n then s - 1 + t * (α - 1) else α * (t + 1)) ∧
  a n * α = (t + 1) * (s * t + α)

theorem main :
    (∀ n : ℕ, 1 < n →
      HasParameters n (2 * (2 ^ (n - 1) - 1)) (2 ^ (n - 1)) (2 ^ (n - 1) - 1) ∧
      width n = 2 ^ n - 1 ∧
      (arcs n).card = a n * (width n * (width n - 1)) ∧
      ∀ L : Finset (Finset (Word n)), IsLineSystem L → L.card = a n) ∧
    (PowerSeries.mk (fun n => if 2 ≤ n then (a n : ℤ) else 0) *
        ((1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X)) =
      3 * PowerSeries.X ^ 2 * (5 - 20 * PowerSeries.X + 16 * PowerSeries.X ^ 2)) ∧
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)) ∧
    (∀ n : ℕ, 1 < n → a n = (2 + 3 * 2 ^ n + 4 ^ n) / 2) := by
  sorry

end OMA.S_oeis_a127069_c2
