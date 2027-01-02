-- corrects: oeis-a289233
import Mathlib

/-!
OEIS A289233. 取夹角为 60° 的两个单位基向量，边上各有 n 个点的
三角点阵为 x + y < n。每个基本菱形沿短对角线分成两个单位三角形。
布尔值指定取哪一半。把所选三角形的顶点依次列出，要求没有重复点。
-/

namespace OMA.S_oeis_a289233_c2

abbrev Point := ℕ × ℕ
abbrev Tile := ℕ × ℕ × Bool

def vertices (t : Tile) : List Point :=
  let (x, y, flip) := t
  [if flip then (x+1, y+1) else (x, y), (x+1, y), (x, y+1)]

def covered (ts : List Tile) : List Point := ts.flatMap vertices

def packing (n : ℕ) (ts : List Tile) : Prop :=
  (covered ts).Nodup ∧ ∀ p ∈ covered ts, p.1 + p.2 < n

theorem main : ∀ n : ℕ, IsGreatest {k : ℕ | ∃ ts : List Tile, packing n ts ∧ ts.length = k}
    ((n * (n + 1) - ((n + 3) % 12) / 6) / 6) := by sorry

end OMA.S_oeis_a289233_c2
