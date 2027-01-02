-- corrects: oeis-a174655
import Mathlib

/-!
# A174655 的部分和公式与普通生成函数

https://oeis.org/A174655 对 https://oeis.org/A049486 从下标 1 起求和。
每边有 n 个格点，即 n - 1 个单位区间。单点格沿用 OEIS 的首项约定，
唯一的零步路径计作 1。从第二项起取可实现的最大边数。
第 0 个部分和是空和。两个等式均已清除分母。

格点定义改编自 Left to Solve 的 statements/oeis-a049486.lean（@stoyanov-x），
保留 statements/oeis-a174655.lean（@jaredwilder）的两个目标。
Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
-/
namespace OMA.S_oeis_a174655_c2

abbrev Point (n : ℕ) := Fin n × Fin n

/-- 格点沿水平或竖直方向相距一个单位。 -/
def Adjacent {n : ℕ} (p q : Point n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

/-- 按经过顺序记录无向边。 -/
def edgeList {n : ℕ} : List (Point n) → List (Sym2 (Point n))
  | [] => []
  | [_] => []
  | p :: q :: rest => s(p, q) :: edgeList (q :: rest)

/-- 相邻两项必须是相邻格点。 -/
def Edgewise {n : ℕ} : List (Point n) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => Adjacent p q ∧ Edgewise (q :: rest)

/-- 允许重访格点，同一条无向边只能走一次。 -/
def IsTrail {n : ℕ} (vs : List (Point n)) : Prop :=
  Edgewise vs ∧ (edgeList vs).Nodup

/-- 所有可实现的路径长度，按经过的边数计。 -/
def lengths (n : ℕ) : Set ℕ :=
  {m | ∃ vs : List (Point n), IsTrail vs ∧ m = vs.length - 1}

noncomputable def b (n : ℕ) : ℤ :=
  if n = 1 then 1 else (sSup (lengths n) : ℕ)

noncomputable def a (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, b (i+1)

open PowerSeries in
theorem main :
  (∀ n : ℕ, 1 < n →
    12*a n = 3*(-9+(-1 : ℤ)^n)+34*(n:ℤ)-12*(n:ℤ)^2+8*(n:ℤ)^3) ∧
  ((X-1)^4*(X+1) * mk a : ℤ⟦X⟧) = X*(X^5-X^4+3*X^3+2*X^2+2*X+1) := by
  sorry
end OMA.S_oeis_a174655_c2
