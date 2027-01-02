-- corrects: mo-324503
import Mathlib

/-!
# 三类平面分拆枚举式的组合分解

原题 https://mathoverflow.net/questions/324503 给出三个乘积，要求解释其分解。
对任意边长，将乘积按第三坐标展开，每个格点的权只依赖坐标和。
前两个区域分别取交换后两坐标和任意置换坐标时的轨道代表。
定理同时要求三个展开式、剩余格点到第三个区域的保坐标和双射、
任意按坐标和赋权时的分解，以及原题的等式。双射作用于枚举式的格点，
不声称直接配对平面分拆本身。
-/

namespace OMA.S_mo_324503_c2

open Finset

def SPP (n : ℕ) : ℚ :=
  ∏ i ∈ Icc 1 n, ∏ j ∈ Icc 1 n,
    ((i : ℚ) + j + n - 1) / ((i : ℚ) + j + j - 2)

def TSPP (n : ℕ) : ℚ :=
  ∏ i ∈ Icc 1 n, ∏ j ∈ Icc i n,
    ((i : ℚ) + j + n - 1) / ((i : ℚ) + j + j - 2)

def TSSCPP2 (n : ℕ) : ℚ :=
  ∏ i ∈ Icc 1 n, ∏ j ∈ Icc i n,
    ((i : ℚ) + j + n - 1) / ((i : ℚ) + j + i - 1)

def boxCells (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 n ×ˢ (Icc 1 n ×ˢ Icc 1 n)

def symCells (n : ℕ) := (boxCells n).filter fun p => p.2.1 ≤ p.2.2

def totalCells (n : ℕ) := (symCells n).filter fun p => p.1 ≤ p.2.1

def compCells (n : ℕ) :=
  (boxCells n).filter fun p => p.1 ≤ p.2.1 ∧ p.1 < p.2.2

def level (p : ℕ × ℕ × ℕ) : ℕ := p.1 + p.2.1 + p.2.2

def cellWeight (s : ℕ) : ℚ := ((s : ℚ) - 1) / ((s : ℚ) - 2)

def weighted (A : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℚ) : ℚ :=
  ∏ p ∈ A, w (level p)

theorem main : ∀ n : ℕ,
    SPP n = TSPP n * TSSCPP2 n ∧
    SPP n = weighted (symCells n) cellWeight ∧
    TSPP n = weighted (totalCells n) cellWeight ∧
    TSSCPP2 n = weighted (compCells n) cellWeight ∧
    (∃ f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ,
      Set.BijOn f ↑(symCells n \ totalCells n) ↑(compCells n) ∧
      ∀ p ∈ symCells n \ totalCells n, level (f p) = level p) ∧
    ∀ w : ℕ → ℚ, weighted (symCells n) w =
      weighted (totalCells n) w * weighted (compCells n) w := by sorry

end OMA.S_mo_324503_c2
