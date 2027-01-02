-- corrects: mo-250671
import Mathlib

/-!
# 随机整数多项式判别式的 2-adic 赋值

固定次数 n ≥ 2，令系数上界 B 趋于无穷。每个有限赋值 k 的极限概率
可由模 2^(k+1) 的完整剩余系计算，尾概率则只需模 2^k。

对于偶数 k = r n(n−1)，仅计入首项系数为奇数的样本就能得到显式下界。
当 n ≥ 4 时，这列单点概率与 2^(-k) 的比值趋于无穷大。
尾概率与 2^(-k) 的比值在所有整数阈值上也趋于无穷大。

原题 https://mathoverflow.net/questions/250671
-/

namespace OMA.S_mo_250671_c2

open Polynomial Filter
open scoped Topology

noncomputable section

def poly {n : ℕ} (a : Fin (n + 1) → ℕ) : ℤ[X] :=
  ∑ i, C (a i : ℤ) * X ^ (i : ℕ)

def box (n B : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  Fintype.piFinset fun _ => Finset.Ioc 0 B

/-- 精确的有限赋值。判别式为零的样本不计入任何有限赋值。 -/
def exactOrder (k : ℕ) (d : ℤ) : Prop :=
  (2 : ℤ) ^ k ∣ d ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ d

def population {n : ℕ} (P : (Fin (n+1) → ℕ) → Prop) (B : ℕ) : ℕ := by
  classical
  exact ((box n B).filter P).card

/-- 包括首项在内的 n+1 个系数均独立均匀取自 1 到 B。 -/
def frequency (n k B : ℕ) : ℝ :=
  (population (n := n) (fun a => exactOrder k (poly a).discr) B : ℝ) / (B : ℝ) ^ (n+1)

/-- 首项系数为奇数且赋值恰为 k 的联合频率，分母仍为全体样本数。 -/
def oddLeadFrequency (n k B : ℕ) : ℝ :=
  (population (n := n) (fun a =>
    Odd (a (Fin.last n)) ∧ exactOrder k (poly a).discr) B : ℝ) / (B : ℝ) ^ (n+1)

def mass (n k : ℕ) : ℝ := frequency n k (2 ^ (k+1))

/-- 尾概率采用零的赋值为无穷大的约定。 -/
def tailFrequency (n k B : ℕ) : ℝ :=
  (population (n := n) (fun a => (2 : ℤ)^k ∣ (poly a).discr) B : ℝ) / (B : ℝ) ^ (n+1)

def tailMass (n k : ℕ) : ℝ := tailFrequency n k (2 ^ k)

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ k : ℕ, Tendsto (frequency n k) atTop (𝓝 (mass n k))) ∧
    (∀ k : ℕ, Tendsto (tailFrequency n k) atTop (𝓝 (tailMass n k))) ∧
    (∀ r : ℕ, ∃ p : ℝ,
      Tendsto (oddLeadFrequency n (r * (n * (n-1)))) atTop (𝓝 p) ∧
      1 / (2 : ℝ) ^ (n + 1 + r * (n * (n+1) / 2)) ≤ p ∧
      p ≤ mass n (r * (n * (n-1)))) ∧
    (4 ≤ n → Tendsto (fun r : ℕ =>
      (2 : ℝ) ^ (r * (n * (n-1))) * mass n (r * (n * (n-1)))) atTop atTop) ∧
    (4 ≤ n → Tendsto (fun k : ℕ => (2 : ℝ)^k * tailMass n k) atTop atTop) := by sorry

end
end OMA.S_mo_250671_c2
