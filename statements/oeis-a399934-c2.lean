-- corrects: oeis-a399934
import Mathlib

/-!
# OEIS A399934 · 正六边形连片的最大凸包面积

https://oeis.org/A399934
S. Kurz 在 2008 年提出上界。这里同时断言最大值可达，并在 3 整除 n 时将上界降低 1/6。
按 P. Gaur《The maximum area of the convex hull of a polyhex》（arXiv:2609.30310）
使用三角格的轴坐标。euclid 把两条坐标轴映到等长且夹角为 60° 的格基，行列式为 1。
区域取所有格胞的并，面积在欧氏坐标下用 Lebesgue 测度计算。
-/

/-
Model adapted from https://github.com/pragyaangaur/Polyhex-Hull (Defs and Euclidean).
MIT License

Copyright (c) 2026 Pragyaan Gaur

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace OMA.S_oeis_a399934_c2

open Set MeasureTheory
open scoped Pointwise

/-- A cell of the hexagonal tiling, in axial coordinates. -/
abbrev Cell := ℤ × ℤ

/-- The six unit steps of the triangular lattice. -/
def units : Finset Cell := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

/-- Two cells are adjacent when they share an edge. -/
def hexGraph : SimpleGraph Cell where
  Adj x y := y - x ∈ units
  symm := ⟨fun x y (h : y - x ∈ units) => by
    rw [← neg_sub]
    simp only [units, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with h | h | h | h | h | h <;> rw [h] <;> decide⟩
  loopless := ⟨fun x (h : x - x ∈ units) => by
    simp only [sub_self, units, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h
    norm_num at h⟩

/-- Real embedding of a lattice point. -/
def toPlane (c : Cell) : ℝ × ℝ := ((c.1 : ℝ), (c.2 : ℝ))

/-- The six vertices of the central cell. -/
def hexVertices : Set (ℝ × ℝ) :=
  {(1/3, 1/3), (-1/3, 2/3), (-2/3, 1/3), (-1/3, -1/3), (1/3, -2/3), (2/3, -1/3)}

/-- The central cell, a hexagon of area one. -/
def hexagon : Set (ℝ × ℝ) := convexHull ℝ hexVertices

/-- The union of the cells of a polyhex. -/
def region (S : Finset Cell) : Set (ℝ × ℝ) := ⋃ c ∈ S, (toPlane c +ᵥ hexagon)

/-- A finite set of cells is a polyhex when it is nonempty and edge-connected. -/
def IsPolyhex (S : Finset Cell) : Prop :=
  S.Nonempty ∧ (hexGraph.induce (S : Set Cell)).Connected

noncomputable def κ : ℝ := Real.sqrt (2 / Real.sqrt 3)

/-- From axial to Euclidean coordinates, scaled so that one cell has area one. -/
noncomputable def euclid : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (κ * (p.1 + p.2 / 2), κ * (Real.sqrt 3 / 2 * p.2))
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

/-- 所有恰有 n 个格胞的连片所能实现的凸包面积。 -/
def areas (n : ℕ) : Set ENNReal :=
  {A | ∃ S : Finset Cell, IsPolyhex S ∧ S.card = n ∧
      volume (convexHull ℝ (euclid '' region S)) = A}

theorem main :
    volume (euclid '' hexagon) = 1 ∧
    ∀ n : ℕ, 1 ≤ n → IsGreatest (areas n)
      (ENNReal.ofReal (((⌊(n : ℝ) ^ 2 + 14 / 3 * n + 1⌋ : ℝ) -
        (if 3 ∣ n then 1 else 0)) / 6)) := by sorry

end OMA.S_oeis_a399934_c2
