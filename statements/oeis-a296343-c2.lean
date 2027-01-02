-- corrects: oeis-a296343
import Mathlib

/-!
# OEIS A296343 与 A296346

采用 A274820 的六角螺旋。在轴坐标 (x,y) 下，向东一步为 (1,0)，
向东北一步为 (0,1)，三族直线分别固定 x、y、x+y。
半径 r > 0 的一圈从 (r,1-r) 开始，逆时针依次通过
(r,0), (0,r), (-r,r), (-r,0), (0,-r)，在 (r,-r) 结束。
这等价于 Rémy Sigrist 的 PARI 程序，其中平面坐标为 (2x+y,y)。

https://oeis.org/A274820/a274820.gp.txt
https://oeis.org/A296343
https://oeis.org/A296346
-/

namespace OMA.S_oeis_a296343_c2

def radius (p : ℤ × ℤ) : ℕ :=
  max (max p.1.natAbs p.2.natAbs) (p.1 + p.2).natAbs

/-- 圈内序号为 1 到 6r，中心的序号为 0。 -/
def offset (p : ℤ × ℤ) : ℕ :=
  let r : ℤ := radius p
  if (p.1 = r ∧ -r < p.2) ∨ p.1 + p.2 = r then (r + p.2).toNat
  else if p.2 = r then (2*r - p.1).toNat
  else if p.1 = -r then (4*r - p.2).toNat
  else (5*r + p.1).toNat

def earlier (p q : ℤ × ℤ) : Prop :=
  radius p < radius q ∨ (radius p = radius q ∧ offset p < offset q)

def aligned (p q : ℤ × ℤ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + p.2 = q.1 + q.2

noncomputable def prior (q : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical
  let r : ℤ := radius q
  let side := Finset.Icc (-r) r
  exact (side ×ˢ side).filter (fun p => earlier p q ∧ aligned p q)

noncomputable def leastMissing (s : Finset ℕ) : ℕ :=
  Nat.find (show ∃ n : ℕ, n ∉ s from
    ⟨s.sup id + 1, fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)⟩)

/-- A274820 在每个格子中填入三条直线上先前尚未用过的最小自然数。 -/
noncomputable def label (q : ℤ × ℤ) : ℕ :=
  leastMissing ((prior q).attach.image fun p => label p.val)
termination_by (radius q, offset q)
decreasing_by
  classical
  have h := p.property
  unfold prior at h
  rcases (Finset.mem_filter.mp h).2.1 with hlt | ⟨he, hlt⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [he]
    exact Prod.Lex.right _ hlt

/-- 非负半轴读出 A296343，非正半轴读出 A296346，公共的中心只计一次。 -/
noncomputable def horizontal (x : ℤ) : ℕ := label (x, 0)

theorem main : Function.Bijective horizontal := by sorry

end OMA.S_oeis_a296343_c2
