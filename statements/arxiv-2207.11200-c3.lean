-- corrects: arxiv-2207.11200-c2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The leftmost diagonal of the Circuit Array

Evans and Hendel, https://arxiv.org/pdf/2207.11200, (8.1), §14 and Tables 3–4.

We use the actual unit triangular grid of §8. Its coordinates in the
preceding edition are i = d-1, k = r-d, h = m-r for diagonal d, row r
and m remaining rows. Each inverse step increases their sum by one.

The previous theorem addressed §13. Here L is the left edge of (8.1),
A the product (14.1) and P the radical (14.2). We determine the limiting
ratios, distinguishing comparability from asymptotic equivalence. All
six difference and ratio columns are eventually strictly decreasing.
Offsets n+1, n+2 and n+3 cover the full indicated tails including n = 0.

The limit for L/P was derived via generating functions by Cameron-Lyons
at https://github.com/lefttosolve2/open-math-agents/issues/426398#issuecomment-8273729203.
-/

namespace OMA.S_arxiv_2207_11200_c3

open Real Filter Topology

/- Grid definitions by kent234535, adapted from
  https://github.com/lefttosolve2/open-math-agents/blob/1b7041881dedf12b949fe6241af56235a6dc9a91/statements/arxiv-2207.11200-c2.lean#L19-L51 -/
structure Triangle where
  left : ℚ
  right : ℚ
  base : ℚ

/-- 三角形变换成星形后，通向顶点、左下角和右下角的三臂。 -/
def topArm (t : Triangle) : ℚ := t.left * t.right / (t.left + t.right + t.base)
def leftArm (t : Triangle) : ℚ := t.left * t.base / (t.left + t.right + t.base)
def rightArm (t : Triangle) : ℚ := t.right * t.base / (t.left + t.right + t.base)

/-- 与边界距离为零时只有两臂。否则第三臂 z 与所求边相对。 -/
def link (dist : ℕ) (x y z : ℚ) : ℚ :=
  if dist = 0 then x + y else x + y + x * y / z

abbrev Grid := ℕ → ℕ → ℕ → Triangle

/-- 新正三角形的三个顶点为原网格中上、左下、右下三个正三角形的中心。
三条边分别利用原网格中与这三个三角形相邻的左方、右方和下方三角形。 -/
def contract (g : Grid) (i k h : ℕ) : Triangle :=
  let t := g i k (h+1)
  let l := g i (k+1) h
  let r := g (i+1) k h
  ⟨link i (leftArm t) (topArm l) (rightArm (g (i-1) (k+1) (h+1))),
   link k (rightArm t) (topArm r) (leftArm (g (i+1) (k-1) (h+1))),
   link h (rightArm l) (leftArm r) (topArm (g (i+1) (k+1) (h-1)))⟩

def grid : ℕ → Grid
  | 0 => fun _ _ _ => ⟨1, 1, 1⟩
  | s+1 => contract (grid s)

/-- 式 (8.1) 的 T^s_{2s-1,1,L}。从 4s 行开始，约化 s 次后还剩 3s 行。 -/
def leftDiagonal (s : ℕ) : ℚ := (grid s 0 (2*s-2) (s+1)).left

noncomputable def edge (s : ℕ) : ℝ := leftDiagonal s

noncomputable def approxA (s : ℕ) : ℝ :=
  2 / 3 * ∏ i ∈ Finset.range (s-1), (2*(i:ℝ)+2) / (2*i+3)

noncomputable def approxP (s : ℕ) : ℝ := √(π / (9 * s))

noncomputable def ratioLimit : ℝ := 2 * √3 / π

theorem main :
    Tendsto (fun s => edge s / approxP s) atTop (𝓝 ratioLimit) ∧
    Tendsto (fun s => edge s / approxA s) atTop (𝓝 ratioLimit) ∧
    Tendsto (fun s => approxA s / approxP s) atTop (𝓝 1) ∧
    1 < ratioLimit ∧
    (∀ n : ℕ, ratioLimit * (1 - 1 / (6 * (n : ℝ) + 6)) ≤ edge (n+2) / approxA (n+2) ∧
      edge (n+2) / approxA (n+2) ≤ ratioLimit * (1 + 1 / (2 * (n : ℝ) + 2))) ∧
    edge 2 / approxA 2 < edge 3 / approxA 3 ∧
    edge 3 - approxA 3 < edge 2 - approxA 2 ∧
    (∀ n : ℕ, edge (n+4) / approxA (n+4) < edge (n+3) / approxA (n+3) ∧
      edge (n+4) - approxA (n+4) < edge (n+3) - approxA (n+3)) ∧
    (∀ n : ℕ, edge (n+3) / approxP (n+3) < edge (n+2) / approxP (n+2) ∧
      edge (n+3) - approxP (n+3) < edge (n+2) - approxP (n+2)) ∧
    (∀ n : ℕ, approxA (n+2) / approxP (n+2) < approxA (n+1) / approxP (n+1) ∧
      approxA (n+2) - approxP (n+2) < approxA (n+1) - approxP (n+1)) := by
  sorry

end OMA.S_arxiv_2207_11200_c3
