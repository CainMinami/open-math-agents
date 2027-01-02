-- corrects: oeis-a284936
import Mathlib

/-!
# A284936 与 A284937 的互补等价性及逐项偏差公式

原题见 Clark Kimberling 的 https://oeis.org/A284936 和 https://oeis.org/A284937 。
两列分别记录 https://oeis.org/A284935 中 0 和 1 的位置，位置及序号均从 1 起算。
OEIS Foundation, CC BY-SA 4.0。原版 Lean 形式化由 @jleguina 提交。

社区评审指出，原版忠实表达了猜想，但其界与已解决的 A284937 等价。
本版把这两个界视作同一结果，先对任意两种数字都无限出现的二进制词证明等价性。
最后一项是本版的加强结论，给出两个偏差的精确值。对前 3^k 项，将 0 按
0 ↦ 021、1 ↦ 100、2 ↦ 212 替换 k 次便得到零位置的偏差词。
交换其中的 1 和 2 就得到一位置的偏差词。此加强结论并非 OEIS 原猜想的措辞。
-/

namespace OMA.S_oeis_a284936_c2

/-- false 表示 0，true 表示 1。 -/
def sigma : Bool → List Bool
  | false => [false, true]
  | true => [true, true, false, false]

def iter : ℕ → List Bool
  | 0 => [false]
  | k + 1 => (iter k).flatMap sigma

/-- 流下标 i 对应 OEIS 第 i+1 位。第 i 次迭代已覆盖这一位。 -/
def A284935 (i : ℕ) : Bool := (iter i).getD i false

/-- 在流 x 中第 n 次出现 b 的位置，n ≥ 1。 -/
noncomputable def pos (x : ℕ → Bool) (b : Bool) (n : ℕ) : ℕ :=
  Nat.nth (fun i => x i = b) (n - 1) + 1

noncomputable def zeroError (x : ℕ → Bool) (n : ℕ) : ℤ :=
  (pos x false n : ℤ) - 2 * n + 1

noncomputable def oneError (x : ℕ → Bool) (n : ℕ) : ℤ :=
  2 * (n : ℤ) - pos x true n

def zeroBound (x : ℕ → Bool) : Prop :=
  ∀ n : ℕ, 1 ≤ n → zeroError x n ∈ ({0, 1, 2} : Set ℤ)

def oneBound (x : ℕ → Bool) : Prop :=
  ∀ n : ℕ, 1 ≤ n → oneError x n ∈ ({0, 1, 2} : Set ℤ)

def tau (d : ℤ) : List ℤ :=
  if d = 0 then [0, 2, 1] else if d = 1 then [1, 0, 0] else [2, 1, 2]

def deviations : ℕ → List ℤ
  | 0 => [0]
  | k + 1 => (deviations k).flatMap tau

theorem main :
    (∀ x : ℕ → Bool, (Set.ofPred (fun i => x i = false)).Infinite →
      (Set.ofPred (fun i => x i = true)).Infinite → (zeroBound x ↔ oneBound x)) ∧
    zeroBound A284935 ∧ oneBound A284935 ∧
    ∀ k n : ℕ, 1 ≤ n → n ≤ 3 ^ k →
      (deviations k)[n - 1]? = some (zeroError A284935 n) ∧
      oneError A284935 n =
        (if zeroError A284935 n = 0 then 0 else 3 - zeroError A284935 n) := by
  sorry

end OMA.S_oeis_a284936_c2
