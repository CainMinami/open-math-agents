-- corrects: mo-35445
import Mathlib

/-!
MathOverflow 35445，J. M.，https://mathoverflow.net/questions/35445
已给出实正交 Hessenberg 分解，目标为平移后矩阵的谱半径。
计算只读取 H。预处理已完成，迹平移计入成本。

采用精确算术模型。固定维数后整个计算为直线程序，无收敛测试，
不求特征值，也不展开特征多项式。表格按下标共享，中间结果只算一次。
标量四则运算、模、正整数次方根、比较各计单位成本。方阵乘法按
d^(12/5) 加权，依据 Le Gall, Powers of Tensors and Fast Matrix Multiplication
(2014), https://arxiv.org/abs/1401.7714 中 ω < 2.373 的上界。
Lean 证明这一加权模型下的总成本和有限误差界，未在此重证乘法指数定理。
不主张浮点舍入稳定性或小维度的实际速度优势。

取 s = 2⌊√n⌋+2 和 m = 4096s。将 H' 的 m 次幂记作 B。
把 B¹,…,Bˢ 的条目排成行，把 I,Bˢ,…,B^((s-1)s) 转置后的条目排成列。
一次矩形乘法同时得到 tr(Bᵏ), 1 ≤ k ≤ s²。对每项模取 mk 次根并取最大。
-/

namespace OMA.S_mo_35445_c2

noncomputable section

abbrev RealMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def upperHessenberg {R : Type} [Zero R] {n : ℕ} (H : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j.val + 1 < i.val → H i j = 0

def center {n : ℕ} (H : RealMat n) : Mat n :=
  Complex.ofRealHom.mapMatrix (H - (H.trace / (n : ℝ)) • (1 : RealMat n))

def width (n : ℕ) : ℕ := 2 * Nat.sqrt n + 2

structure Computation (α : Type) where
  value : α
  work : ℝ

def squareCost (d : ℕ) : ℝ := (d : ℝ) ^ (12 / 5 : ℝ)

def multiply {d : ℕ} (A B : Mat d) : Computation (Mat d) :=
  ⟨A * B, squareCost d⟩

/-- 固定次数的平方。 -/
def squares {n : ℕ} (X : Mat n) : ℕ → Computation (Mat n)
  | 0 => ⟨X, 0⟩
  | j + 1 =>
    let a := squares X j
    let b := multiply a.value a.value
    ⟨b.value, a.work + b.work⟩

/-- 保存从零次到指定次数的全部幂。只访问已填入的下标。 -/
def table {n : ℕ} (X : Mat n) : ℕ → Computation (ℕ → Mat n)
  | 0 => ⟨fun _ => 1, 0⟩
  | j + 1 =>
    let a := table X j
    let b := multiply (a.value j) X
    ⟨fun i => if i ≤ j then a.value i else b.value, a.work + b.work⟩

/-- 按行展开矩阵，在尾部补零。 -/
def packed {n d : ℕ} (X : Mat n) (t : Fin d) : ℂ :=
  if h : t.val < n * n then
    let p : Fin n × Fin n := finProdFinEquiv.symm ⟨t.val, h⟩
    X p.1 p.2
  else 0

def blockProduct {n : ℕ} (s : ℕ) (baby giant : ℕ → Mat n) (b : Fin (s^3)) :
    Computation (Mat s) :=
  let L : Mat s := Matrix.of fun i u => packed (baby (i.val + 1)) (finProdFinEquiv (b, u))
  let R : Mat s := Matrix.of fun u j => packed (giant j.val).transpose (finProdFinEquiv (b, u))
  multiply L R

/-- 内维为 n² ≤ s⁴，补零后分成 s³ 个宽度为 s 的块。
每块计一次 s 阶方阵乘法和 s² 次累加。 -/
def batch {n : ℕ} (s : ℕ) (baby giant : ℕ → Mat n) :
    Computation (Matrix (Fin s) (Fin s) ℂ) :=
  let blocks := blockProduct s baby giant
  ⟨∑ b, (blocks b).value, ∑ b, ((blocks b).work + (s : ℝ)^2)⟩

def powerIndex {s : ℕ} (p : Fin s × Fin s) : ℕ :=
  4096 * s * (p.1.val + s * p.2.val + 1)

def finish {s : ℕ} (hs : 0 < s) (T : Matrix (Fin s) (Fin s) ℂ) : ℝ :=
  (Finset.univ : Finset (Fin s × Fin s)).sup'
    ⟨(⟨0, hs⟩, ⟨0, hs⟩), Finset.mem_univ _⟩ fun p =>
      ‖T p.1 p.2‖ ^ (1 / (powerIndex p : ℝ))

/-- 对迹平移和最后的标量处理分别预留 4n² 和 10s² 次运算。 -/
def estimate {n : ℕ} (H : RealMat n) : Computation ℝ :=
  let s := width n
  let a := squares (center H) 12
  let b := table a.value s
  let c := table (b.value s) s
  let d := table (c.value s) s
  let t := batch s c.value d.value
  ⟨finish (by unfold s width; omega) t.value,
    4 * (n : ℝ)^2 + a.work + b.work + c.work + d.work + t.work + 10 * (s : ℝ)^2⟩

/-- 运算量为 O(n^2.9)。同时给出原矩阵和 Hessenberg 矩阵中心化后的谱半径，
包括半径为零及多个特征值同模的情形，保证相对误差至多 0.001。 -/
theorem main : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ A Q H : RealMat n, Q.transpose * Q = 1 → A = Q * H * Q.transpose →
      upperHessenberg H →
      upperHessenberg (center H) ∧ (center H).trace = 0 ∧
      n^2 ≤ (width n)^4 ∧
      (estimate H).work ≤ C * (n : ℝ) ^ (29 / 10 : ℝ) ∧
      ∃ r : ℝ, IsGreatest (norm '' spectrum ℂ (center H)) r ∧
        IsGreatest (norm '' spectrum ℂ (center A)) r ∧
        |(estimate H).value - r| ≤ r / 1000 := by sorry

end
end OMA.S_mo_35445_c2
