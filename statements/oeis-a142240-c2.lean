-- corrects: oeis-a142240
import Mathlib

/-!
# OEIS A142240 的对角线与 Pascal 三角形的各层

原题 https://oeis.org/A142240 从前三个三角形的行和推测存在任意多层。
这里采用 https://oeis.org/A142458 中 N. J. A. Sloane 给出的统一递推来明确“层”的含义。
行列从 0 开始，参数 m = 0, 1, 2 分别给出 Pascal 三角形 A007318、
Eulerian 三角形 A008292 和 B 型 Eulerian 三角形 A060187。
m = 3, 4 给出 A142458 和 A142459，对应原题预测的两组行和。
原题第五组的差按其递推和数表取 4。

每层用相邻两项的加权递推刻画。另行要求其行和从 1 开始，
相邻行和之比依次为 A142240 对角线上的数，且不同层的行和序列互异。
-/

namespace OMA.S_oeis_a142240_c2

/-- A142240 的第 r 行第 k 项，使用范围为 k ≤ r。 -/
def entry (r k : ℕ) : ℕ :=
  if r = 0 then 1 else 2 + k * (r - k)

/-- 固定第 m 列向下读。第 0 列跳过顶点 1，所有倍率序列都从 2 开始。 -/
def diagonal (m n : ℕ) : ℕ :=
  if m = 0 then entry (n + 1) 0 else entry (m + n) m

/-- 两边为 1，行外补零，内部按参数 m 的 Pascal–Eulerian 递推生成。 -/
def IsLevel (m : ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  (∀ n, T n 0 = 1 ∧ T n n = 1) ∧
  (∀ n k, n < k → T n k = 0) ∧
  ∀ n k, k < n →
    T (n + 1) (k + 1) =
      (m * (n - k) + 1) * T n k + (m * (k + 1) + 1) * T n (k + 1)

def rowSum (T : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), T n k

theorem main :
    ∃ T : ℕ → ℕ → ℕ → ℕ,
      Function.Injective (fun m => rowSum (T m)) ∧
      ∀ m, IsLevel m (T m) ∧ rowSum (T m) 0 = 1 ∧
        ∀ n, 0 < rowSum (T m) n ∧
          rowSum (T m) (n + 1) = diagonal m n * rowSum (T m) n ∧
          diagonal m (n + 1) = diagonal m n + m := by sorry

end OMA.S_oeis_a142240_c2
