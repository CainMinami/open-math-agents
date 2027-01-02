-- corrects: mo-10752
import Mathlib

/-!
# 广义 de Bruijn 环面的精确计数
https://mathoverflow.net/questions/10752

固定行列坐标，平移后若数组不同则分别计数。窗口可多次绕回。
把输入窗口逐个编号后重新排列，要求每个格子上所有覆盖它的窗口
都与从该格子出发的窗口左上角一致。每种图案的编号可独立置换。
-/

namespace OMA.S_mo_10752_c2

abbrev Pos (r c : ℕ) := Fin r × Fin c
abbrev Grid (r c q : ℕ) := Pos r c → Fin q
abbrev Block (h w q : ℕ) := Fin h → Fin w → Fin q

variable {r c q : ℕ} [NeZero r] [NeZero c]

def shift (p : Pos r c) (i j : ℕ) : Pos r c :=
  (p.1 + Fin.ofNat r i, p.2 + Fin.ofNat c j)

def window (h w : ℕ) (a : Grid r c q) (p : Pos r c) : Block h w q :=
  fun i j => a (shift p i.val j.val)

def mult {h w : ℕ} (a : Grid r c q) (t : Block h w q) : ℕ :=
  Fintype.card {p // window h w a p = t}

def fits (h w : ℕ) [NeZero h] [NeZero w] (a : Grid r c q)
    (σ : Equiv.Perm (Pos r c)) : Prop :=
  ∀ p (i : Fin h) (j : Fin w),
    window h w a (σ p) i j =
      window h w a (σ (shift p i.val j.val)) 0 0

open scoped Classical in
theorem main :
    ∀ (r c q h w : ℕ) [NeZero r] [NeZero c] [NeZero q]
    [NeZero h] [NeZero w] (a : Grid r c q),
    Fintype.card {b : Grid r c q // b ≠ a ∧
      ∀ t : Block h w q, mult b t = mult a t} =
    Fintype.card {σ : Equiv.Perm (Pos r c) // fits h w a σ} /
      (∏ t : Block h w q, (mult a t).factorial) - 1 := by sorry

end OMA.S_mo_10752_c2
