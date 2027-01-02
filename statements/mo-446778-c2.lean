-- corrects: mo-446778
import Mathlib

/-!
MathOverflow 446778, Method 1 and questions IV.1–2
https://mathoverflow.net/questions/446778

任意正整数 p 和实数 r。取 |α| > |r| 的分支，令 c = (α+r)²/α，C = c^p。
当 α > 0 时，c 正是原帖中的 (√α + r/√α)²。两序列各自在其幂级数
收敛半径内求值。结论同时给出两个加权级数的收敛性及其和的变换公式。

第二部分说明仅有上述收敛条件还不够。取 Catalan 数、p = r = B = 1、
A = 0 和另一分支 α = 1/2，此时 C = 9/2，D = -4/3，右边的总乘数
为 (-9)(1 - 4/3) = 3。两边分别收敛到 3/2 和 3。
-/

namespace OMA.S_mo_446778_c2

/-- Method 1 的二项变换。pn > m 时二项系数按零处理。 -/
noncomputable def transform (p : ℕ) (r : ℝ) (s : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), if p * n ≤ m then
    (-r) ^ (m - p * n) * (Nat.choose (m + p * n) (m - p * n) : ℝ) * s n
  else 0

/-- 普通生成函数在收敛圆内部的求值条件。 -/
def Inside (s : ℕ → ℝ) (x : ℝ) : Prop :=
  ‖x‖ₑ < (FormalMultilinearSeries.ofScalars ℝ s).radius

theorem main :
    (∀ (p : ℕ) (r α A B : ℝ) (s : ℕ → ℝ), 0 < p → |r| < |α| →
    let c := (α + r) ^ 2 / α
    let C := c ^ p
    let D := r * (A / p - 2 * B) / (α + r)
    let t := transform p r s
    Inside s (1 / C) → Inside t (1 / α) →
    ∃ L R : ℝ,
      HasSum (fun n : ℕ => s n * (A * n + B) / C ^ n) L ∧
      HasSum (fun m : ℕ => t m * (A / p * m + B + D) / α ^ m) R ∧
      L = c / (α - r) * R) ∧
    (let s := fun n => (catalan n : ℝ)
     let t := transform 1 1 s
     Inside s (2 / 9) ∧ Inside t 2 ∧
     HasSum (fun n => s n * (2 / 9) ^ n) (3 / 2) ∧
     HasSum (fun m => 3 * (t m * 2 ^ m)) 3) := by
  sorry

end OMA.S_mo_446778_c2
