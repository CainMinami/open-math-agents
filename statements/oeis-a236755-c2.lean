-- corrects: oeis-a236755
import Mathlib

/-!
OEIS A236755, Kival Ngaokrajang, https://oeis.org/A236755
按 A236535 的构造，列表按访问顺序记录各标签所在的单位格点。
以首中心左端为起点，对应原程序 pat = -1 的有符号半径递推。
每次沿同一转向旋转 π，允许零半径。偶数个中心时每圈相位相同。
除原猜想外，同时验证原程序在 100 圈后的分类阈值。
-/

namespace OMA.S_oeis_a236755_c2
noncomputable section

def arc (c : ℕ) (x t : ℝ) : ℝ × ℝ :=
  (c + (x - c) * Real.cos t, (x - c) * Real.sin t)

def walk (cs : List ℕ) (x : ℝ) : ℝ :=
  cs.foldl (fun y c => (arc c y Real.pi).1) x

def lap (cs : List ℕ) (k : ℕ) : ℝ :=
  (walk cs)^[k] ((cs.headD 0 : ℝ) - 1)

def curve (cs : List ℕ) (k : ℕ) (i : Fin cs.length) (t : ℝ) : ℝ × ℝ :=
  arc cs[i] (walk (cs.take i.val) (lap cs k)) t

/-- 每个位置的半圆高度最终都超过任意给定界。 -/
def Expanded (cs : List ℕ) : Prop :=
  ∀ i : Fin cs.length, ∀ B : ℝ, ∃ K : ℕ, ∀ k ≥ K,
    B < |(curve cs k i (Real.pi / 2)).2|

def Loop (cs : List ℕ) : Prop :=
  ∀ k : ℕ, ∀ i : Fin cs.length, ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
    curve cs (k+1) i t = curve cs k i t

def programTest (cs : List ℕ) : Prop :=
  10 * (cs.length : ℝ) < |lap cs 100 - cs.headD 0|

noncomputable def expandedCount (n : ℕ) : ℕ := by
  classical
  exact ((List.range n).permutations.filter (fun cs => decide (Expanded cs))).length

theorem main :
    (∀ n : ℕ, n % 4 = 2 →
      (∀ cs : List ℕ, cs.Perm (List.range n) → Expanded cs) ∧
      expandedCount n = n.factorial) ∧
    (∀ n : ℕ, 0 < n → n % 4 = 0 →
      (∃ cs : List ℕ, cs.Perm (List.range n) ∧ Loop cs ∧ ¬ Expanded cs) ∧
      (∃ cs : List ℕ, cs.Perm (List.range n) ∧ Expanded cs)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 9 → n % 2 = 0 →
      ∀ cs : List ℕ, cs.Perm (List.range n) → (programTest cs ↔ Expanded cs)) := by sorry

end
end OMA.S_oeis_a236755_c2
