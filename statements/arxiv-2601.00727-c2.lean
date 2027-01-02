-- corrects: arxiv-2601.00727
import Mathlib

/-!
# Paperfolding polygons do not meet themselves for unfolding angles from 96.241° on

Source: Reimund Albers, Zongyi Guo, Huaiyi Guo, *Avoiding Intersections of Dragon Curves*,
arXiv:2601.00727v1 (Fractals 34 (2026) 2650009), last section, Conjecture: "If intersections [...]
are avoided in the gap between P_{4,7} and P_{4,11} then intersections are avoided for all
paperfolding polygons. By Lemma 11, this is satisfied when the unfolding angle α ≥ 96,241°."
Abstract: "a conjecture that reduces the boundary for the unfolding angle to 96.241°".

**What was wrong.** The earlier statement had the range 98.195° ≤ α ≤ 108°. That is Theorem 1 of
the paper, which is proved there.

**What changed.** The lower bound is now 96.241°, the conjectured one, and the upper bound is 180°
(the source writes only α ≥ 96.241°). The definitions are the same, with comments added.

Notes.
* `vertices α n` is the n-th paperfolding polygon: start from the segment [0,1]; at each step
  replace every segment by two equal ones that meet at angle α, with the new vertex alternately on
  the right and on the left.
* "No intersection" means: two consecutive segments share only their common end point, and any other
  two are disjoint. A mere contact counts as an intersection.
* New here are the angles in [96.241°, 98.195°). From 98.195° to 108° it is Theorem 1, and above
  99.3438° the source quotes an earlier proof (Akiyama, Kamiya, Wen, 2024).
* Below 95.126° there are intersections from step 10 on. A later paper of the same authors,
  arXiv:2607.28031 (2026), finds intersections up to 95.828°, in step 18. It does not reach 96.241°.
* Checked by computer up to step 13: crossings at 94°, 95°, 95.1° (from step 10) and 95.2° (from
  step 12), none at 96.241°, 97°, 98.2°, 108°, 120°, 150°, 175°.
* A second test up to step 20 (floating point) found no crossing at 96°, 96.241°, 97° and 99°.
-/

namespace OMA.S_arxiv_2601_00727_c2

/-- The new vertex over the `k`-th segment `[a,b]`, seen from it at angle `α`: on the right for
even `k`, on the left for odd `k`. -/
noncomputable def apex (α : ℝ) (k : ℕ) (a b : ℂ) : ℂ :=
  let h := Real.tan ((Real.pi - α) / 2) / 2
  let signedHeight := if Even k then -h else h
  a + (b - a) * ((1 : ℂ) / 2 + (signedHeight : ℂ) * Complex.I)

/-- The vertices of the `n`-th paperfolding polygon with unfolding angle `α`, in order. -/
noncomputable def vertices (α : ℝ) : ℕ → List ℂ
  | 0 => [0, 1]
  | n + 1 =>
      let P := vertices α n
      ((P.zip (P.drop 1)).zipIdx).flatMap
        (fun (edge, k) => [edge.1, apex α k edge.1 edge.2]) ++ [1]

/-- Consecutive segments meet only in their common end point; other segments do not meet. -/
def AvoidsIntersections (P : List ℂ) : Prop :=
  let edges := P.zip (P.drop 1)
  ∀ i j : Fin edges.length, i < j →
    let e := edges.get i
    let f := edges.get j
    segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 =
      if i.val + 1 = j.val then {e.2} else ∅

/-- The conjecture of arXiv:2601.00727: no intersections for `96.241° ≤ α ≤ 180°`. -/
theorem main :
    ∀ (α : ℝ) (n : ℕ),
      (96241 : ℝ) / 1000 * Real.pi / 180 ≤ α → α ≤ Real.pi →
      AvoidsIntersections (vertices α n) := by
  sorry

end OMA.S_arxiv_2601_00727_c2
