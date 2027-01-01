-- corrects: mo-378238
import Mathlib

/-!
MathOverflow 378238. 取 t = z^a，所有序列以 n 表示 t^(n+1) 的系数。
B 的常数项为 1，L 与对数的常数项为 0。原帖 L 的求和从正整数开始。
由 B' = B (log B)' 逐项解出对数系数。主公式把 L 写成对这些系数的
加权卷积，另给出只以对数系数为输入的递推式。
-/
namespace OMA.S_mo_378238_c2

def b (k a n : ℕ) : ℚ :=
  let m := a * (n + 1)
  ((k * m + 1).choose m : ℚ) / (↑(k * m) + 1)

def L (k a n : ℕ) : ℚ :=
  let m := a * (n + 1)
  ((k * m).choose m : ℚ) / ↑(k * m)

def logCoeff (B : ℕ → ℚ) (n : ℕ) : ℚ :=
  B n - (∑ i : Fin n, ((i.val : ℚ) + 1) * logCoeff B i.val *
    B (n - 1 - i.val)) / (n + 1 : ℚ)
termination_by n

def weight (k a n : ℕ) : ℚ :=
  let m : ℚ := a * (n + 1 : ℚ)
  (k * m + 1 - m) / (k * m)

def fromLog (k a : ℕ) (g : ℕ → ℚ) (n : ℕ) : ℚ :=
  weight k a n * (g n + (∑ i : Fin n, ((i.val : ℚ) + 1) * g i.val *
    (fromLog k a g (n - 1 - i.val) / weight k a (n - 1 - i.val))) / (n + 1 : ℚ))
termination_by n
decreasing_by omega

theorem main : ∀ k a : ℕ, 0 < k → 0 < a →
    let g := logCoeff (b k a)
    (∀ n, L k a n = weight k a n * (g n +
      (∑ i : Fin n, ((i.val : ℚ) + 1) * g i.val * b k a (n - 1 - i.val)) /
        (n + 1 : ℚ))) ∧
    L k a = fromLog k a g ∧
    (1 < a → L k a 0 < g 0) := by sorry

end OMA.S_mo_378238_c2
