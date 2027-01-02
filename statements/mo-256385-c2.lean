-- corrects: mo-256385
import Mathlib

/-!
Samrat Mukhopadhyay, MathOverflow 256385 (CC BY-SA 3.0).
https://mathoverflow.net/questions/256385

原题未限定上界能使用哪些数据。这里保留 A、全部行权和原估计已用的
两个 Gram 谱端点。对每个候选误差 b 给出有限的系数判据，取 b = 0
即判定原界是否取等。再用同一判据构造任意精度的显式上界。
判据和二分过程都不需要求加权矩阵的特征值。

取等当且仅当存在相应的 Gram 极值特征向量 v，使 Av 仅在对应极值权重的行上非零。
任一这样的谱端点的特征向量也直接给出一个无需二分的上界。

最后处理只有一行权为 1 的例子。至少两列时给出随 ε 缩小的误差界，
一列时给出精确误差。非对角指存在行列编号不同的非零元。
-/

namespace OMA.S_mo_256385_c2
open Matrix
noncomputable section

abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {m n : ℕ}

def gram (A : Rect m n) := Aᵀ * A
def weighted (A : Rect m n) (d : Fin m → ℝ) := Aᵀ * diagonal d * A
def low (M : Rect n n) := sInf (spectrum ℝ M)
def high (M : Rect n n) := sSup (spectrum ℝ M)
def offDiag (A : Rect m n) := ∃ i j, i.val ≠ j.val ∧ A i j ≠ 0
def minWeight (d : Fin m → ℝ) := sInf (Set.range d)
def maxWeight (d : Fin m → ℝ) := sSup (Set.range d)

def lowerGap (A : Rect m n) (d : Fin m → ℝ) :=
  |low (weighted A d) - minWeight d * low (gram A)|
def upperGap (A : Rect m n) (d : Fin m → ℝ) :=
  |high (weighted A d) - maxWeight d * high (gram A)|

def aligned (A : Rect m n) (d : Fin m → ℝ) (t w : ℝ) :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ gram A *ᵥ v = t • v ∧ ∀ i, d i ≠ w → (A *ᵥ v) i = 0

def rowError (A : Rect m n) (d : Fin m → ℝ) (w : ℝ) (v : Fin n → ℝ) :=
  ∑ i, |d i - w| * (A *ᵥ v) i ^ 2

def coeffTest (M : Rect n n) : Prop :=
  M.charpoly.coeff 0 ≤ 0 ∨ ∃ k ∈ M.charpoly.support, M.charpoly.coeff k < 0

def lowerTest (A : Rect m n) (d : Fin m → ℝ) (b : ℝ) :=
  coeffTest ((minWeight d * low (gram A) + b) • (1 : Rect n n) - weighted A d)
def upperTest (A : Rect m n) (d : Fin m → ℝ) (b : ℝ) :=
  coeffTest (weighted A d - (maxWeight d * high (gram A) - b) • (1 : Rect n n))

open scoped Classical in
def bisect (test : ℝ → Prop) (l r : ℝ) : ℕ → ℝ
  | 0 => r
  | k + 1 =>
    let t := (l + r) / 2
    if test t then bisect test l t k else bisect test t r k

def spike (r : Fin m) (ε : ℝ) (i : Fin m) := if i = r then 1 else ε

theorem main :
    (∀ {m n : ℕ} [NeZero m] [NeZero n] (A : Rect m n) (d : Fin m → ℝ),
      offDiag A → (gram A).PosDef → (∀ i, 0 < d i ∧ d i ≤ 1) →
      diagonal d ≠ (1 : Rect m m) →
      (lowerGap A d = 0 ↔ aligned A d (low (gram A)) (minWeight d)) ∧
      (upperGap A d = 0 ↔ aligned A d (high (gram A)) (maxWeight d)) ∧
      (∀ v : Fin n → ℝ, v ≠ 0 →
        (gram A *ᵥ v = low (gram A) • v →
          lowerGap A d ≤ rowError A d (minWeight d) v / (v ⬝ᵥ v)) ∧
        (gram A *ᵥ v = high (gram A) • v →
          upperGap A d ≤ rowError A d (maxWeight d) v / (v ⬝ᵥ v))) ∧
      (∀ b : ℝ, (lowerGap A d ≤ b ↔ lowerTest A d b) ∧
                 (upperGap A d ≤ b ↔ upperTest A d b)) ∧
      (∀ k : ℕ,
        let L := (maxWeight d - minWeight d) * low (gram A)
        let H := (maxWeight d - minWeight d) * high (gram A)
        bisect (lowerTest A d) 0 L k ∈ Set.Icc (lowerGap A d) (lowerGap A d + L / 2^k) ∧
        bisect (upperTest A d) 0 H k ∈ Set.Icc (upperGap A d) (upperGap A d + H / 2^k))) ∧
    (∀ {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (A : Rect m n) (r : Fin m) (ε : ℝ),
      offDiag A → (gram A).PosDef → 0 < ε → ε < 1 →
      (2 ≤ n → lowerGap A (spike r ε) ≤ ε * (high (gram A) - low (gram A))) ∧
      (n = 1 → lowerGap A (spike r ε) = (1 - ε) * A r 0 ^ 2)) := by
  sorry

end
end OMA.S_mo_256385_c2
