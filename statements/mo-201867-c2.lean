-- corrects: mo-201867
import Mathlib

/-!
原题 https://mathoverflow.net/questions/201867 要求仅从 D 求出最优 Toeplitz 矩阵。
采用任意实数上的 Type-2 计算模型。输入为有理矩阵序列，第 m 项逐项误差
至多 1/(m+1)。算法没有实数相等性判定器，也不接收 Q。

给定输出精度 p，依次将越来越长的输入前缀交给可计算程序，要求最终得到
有理矩阵。同一输入序列的所有成功输出都必须在相应精度内逼近同一个精确
最优解 T。表示同一 D 的不同序列可以选取不同最优解。前缀长度 L 也可作为
模拟 oracle 机器的步数上限，时间或输入不足时程序可返回 none。
-/

namespace OMA.S_mo_201867_c2

open Matrix

def Toeplitz {n k : ℕ} (T : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∀ i j i' j', (i.val : ℤ) - j.val = (i'.val : ℤ) - j'.val →
    T i j = T i' j'

def Orthogonal {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) : Prop := Qᵀ * Q = 1

def loss {n k : ℕ} (D T : Matrix (Fin n) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∑ i, ∑ j, (T i j - (D * Q) i j)^2

def Optimal {n k : ℕ} (D T : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Toeplitz T ∧ ∃ Q, Orthogonal Q ∧
    ∀ U V, Toeplitz U → Orthogonal V → loss D T Q ≤ loss D U V

abbrev RatCode := ℕ × ℕ × ℕ
abbrev Block (n k : ℕ) := Fin n → Fin k → RatCode

noncomputable def value (q : RatCode) : ℝ :=
  ((q.1 : ℝ) - q.2.1) / ((q.2.2 : ℝ) + 1)

noncomputable def err (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

def Approx {n k : ℕ} (m : ℕ) (B : Block n k)
    (D : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∀ i j, |value (B i j) - D i j| ≤ err m

def inputPrefix {n k : ℕ} (s : ℕ → Block n k) (L : ℕ) : List (Block n k) :=
  List.ofFn (fun i : Fin L => s i.val)

def Solves (n k : ℕ) (A : ℕ × List (Block n k) → Option (Block n k)) : Prop :=
  ∀ (D : Matrix (Fin n) (Fin k) ℝ) (s : ℕ → Block n k),
    (∀ m, Approx m (s m) D) →
    ∃ T, Optimal D T ∧ ∀ p,
      (∃ L B, A (p, inputPrefix s L) = some B) ∧
      ∀ L B, A (p, inputPrefix s L) = some B → Approx p B T

/-- 允许程序依赖于维度。能否计算使平方 Frobenius 损失在 T 和 Q 上
联合最小的 T？ -/
theorem main :
    ∀ (n k : ℕ), k < n →
      ∃ A : ℕ × List (Block n k) → Option (Block n k), Computable A ∧ Solves n k A := by sorry

end OMA.S_mo_201867_c2
