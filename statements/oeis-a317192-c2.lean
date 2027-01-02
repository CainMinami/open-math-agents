-- corrects: oeis-a317192
import Mathlib

namespace OMA.S_oeis_a317192_c2

/-!
用从零开始的行号 i 表示 OEIS 的 n = i+1。x 是 A140100，d 是 A140102，
另一坐标为 x+d。先选最小未用正坐标，再选使另一坐标未用的最小未用正差。
-/
def free (a b : ℕ → ℕ) (i v : ℕ) : Prop :=
  0 < v ∧ ∀ j < i, v ≠ a j ∧ v ≠ b j

def greedy (x d : ℕ → ℕ) : Prop :=
  ∀ i, IsLeast {v | free x (x+d) i v} (x i) ∧
    IsLeast {v | free d (x+x+d) i v ∧ free x (x+d) i (x i + v)} (d i)

def count (w : ℕ → Fin 3) (c : Fin 3) : ℕ → ℕ
  | 0 => 0
  | i+1 => count w c i + if w i = c then 1 else 0

def pos (w : ℕ → Fin 3) (i : ℕ) := i + count w 0 i + count w 1 i

/-- A080843 是替换 0 ↦ 01，1 ↦ 02，2 ↦ 0 的不动点。pos 为各块起点。 -/
def trib (w : ℕ → Fin 3) : Prop :=
  ∀ i, w (pos w i) = 0 ∧ (w i = 0 → w (pos w i + 1) = 1) ∧
    (w i = 1 → w (pos w i + 1) = 2)

/-- A276796 与 A276797 分别计数前 k 个字母中的 0 和 1。
原条目第一式在 n=1 已失效，正确下标为 k=n-1。 -/
theorem main : ∀ (x d : ℕ → ℕ) (w : ℕ → Fin 3), greedy x d → trib w →
    let a := fun i => (x i : ℤ) - d i
    let b := fun i => (count w 0 i : ℤ) - count w 1 i
    a 0 ≠ b 1 ∧ ∀ i, a i = b i ∧
      a (i+1) - a i = (if w i = 0 then 1 else if w i = 1 then -1 else 0) := by sorry

end OMA.S_oeis_a317192_c2
