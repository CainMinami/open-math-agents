-- corrects: mo-442690
import Mathlib

/-!
# 格点同步增长的最大点数
原题 https://mathoverflow.net/questions/442690

每个旧点恰选一个格邻点，允许重复或选到旧点。对任意正维数和任意步数，
给出有限转移矩阵表达式。只需考虑坐标绝对值不超过总步数的盒子。
每个可达终态给和式贡献一个幂，底数大于状态总数，故整数对数提取最高指数。
这个一般公式的矩阵很大。对原题单列的二维问题，进一步给出所有步数的
显式分段多项式（Farley–Hedetniemi 猜想的二维情形，由 Ko 和 Peck 分别证明）。
-/

namespace OMA.S_mo_442690_c2

abbrev Point (d : ℕ) := Fin d → ℤ

def Adj {d : ℕ} (p q : Point d) : Prop :=
  ∑ j, |q j - p j| = (1 : ℤ)

def Move {d : ℕ} (S T : Finset (Point d)) : Prop :=
  ∃ f : Point d → Point d, (∀ p ∈ S, Adj p (f p)) ∧ T = S ∪ S.image f

inductive Reach {d : ℕ} : ℕ → Finset (Point d) → Prop
  | zero : Reach 0 {0}
  | step {i : ℕ} {S T : Finset (Point d)} :
      Reach i S → Move S T → Reach (i + 1) T

noncomputable def box (d t : ℕ) : Finset (Point d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(t : ℤ)) (t : ℤ)

abbrev State (d t : ℕ) := ↥(box d t).powerset

open Classical in
noncomputable def transfer (d t : ℕ) : Matrix (State d t) (State d t) ℕ :=
  Matrix.of fun A B => if Move A.val B.val then 1 else 0

noncomputable def count (d t : ℕ) : ℕ :=
  let b := Fintype.card (State d t) + 1
  let M := transfer d t ^ t
  Nat.log b (∑ B : State d t,
    if 0 < ∑ A : State d t, (if A.val = {0} then M A B else 0)
    then b ^ B.val.card else 0)

def planar (t : ℕ) : ℕ :=
  if t < 2 then 2 ^ t else 2 * t ^ 2 + 8 - 6 * t

theorem main :
    (∀ d : ℕ, 0 < d → ∀ t : ℕ,
      IsGreatest {k : ℕ | ∃ S : Finset (Point d), Reach t S ∧ S.card = k} (count d t)) ∧
    (∀ t : ℕ, IsGreatest {k : ℕ | ∃ S : Finset (Point 2), Reach t S ∧ S.card = k}
      (planar t)) := by sorry

end OMA.S_mo_442690_c2
