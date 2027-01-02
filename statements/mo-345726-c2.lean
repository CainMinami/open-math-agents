-- corrects: mo-345726
import Mathlib

/-!
# 实二次域中大小适中的基本单位
原题 https://mathoverflow.net/questions/345726 （Stanley Yao Xiao）。

给出对每个上界 X 成立的精确计数公式。右端所需的 Pell 计数均遍历有界整数对，
无需寻找最小解。取域判别式 d 时，整数环的元素写作 (a + b√d)/2，
其中 a ≡ db (mod 2)，这个同余已由范数方程保证。两种范数均计入。

对 d ≥ 8，记 Bₖ 为满足 1 < x 且 xᵏ < d² 的全部单位的总数。
所求计数为 B₁ − 2B₂ − B₃ + E，其中 E 仅计形如 a² + 4 的判别式，
并且 E ≤ ⌊√X⌋。小判别式 5 仍包含在左侧原始问题的定义里。
-/

namespace OMA.S_mo_345726_c2

open Finset

def Fundamental (d : ℕ) : Prop :=
  1 < d ∧ ((d % 4 = 1 ∧ Squarefree d) ∨
    ∃ m : ℕ, d = 4 * m ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ Squarefree m)

def NormOneOrNeg (d : ℕ) (a b : ℤ) : Prop :=
  a ^ 2 - (d : ℤ) * b ^ 2 = 4 ∨ a ^ 2 - (d : ℤ) * b ^ 2 = -4

noncomputable def value (d : ℕ) (a b : ℤ) : ℝ :=
  ((a : ℝ) + b * Real.sqrt d) / 2

def PositiveUnit (d : ℕ) (x : ℝ) : Prop :=
  1 < x ∧ ∃ a b : ℤ, NormOneOrNeg d a b ∧ x = value d a b

def Moderate (d : ℕ) : Prop :=
  ∃ ε : ℝ, IsLeast {x | PositiveUnit d x} ε ∧ (d : ℝ) < ε ∧ ε < (d : ℝ) ^ 2

open Classical in
noncomputable def count (X : ℕ) : ℕ :=
  ((Icc 2 X).filter fun d => Fundamental d ∧ Moderate d).card

open Classical in
noncomputable def pellValues (d : ℕ) : Finset ℝ :=
  let box := Icc (1 : ℤ) (2 * (d : ℤ) ^ 2)
  ((box ×ˢ box).filter fun p => NormOneOrNeg d p.1 p.2).image
    (fun p => value d p.1 p.2)

open Classical in
noncomputable def pellCount (X k : ℕ) : ℕ :=
  ∑ d ∈ (Icc 8 X).filter Fundamental,
    ((pellValues d).filter fun x => 1 < x ∧ x ^ k < (d : ℝ) ^ 2).card

open Classical in
noncomputable def correction (X : ℕ) : ℕ :=
  (((Icc 8 X).filter Fundamental).filter fun d => ∃ a : ℕ, d = a ^ 2 + 4).card

theorem main : ∀ X : ℕ,
    count X + 2 * pellCount X 2 + pellCount X 3 = pellCount X 1 + correction X ∧
    correction X ≤ Nat.sqrt X := by sorry

end OMA.S_mo_345726_c2
