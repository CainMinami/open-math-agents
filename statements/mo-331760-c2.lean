-- corrects: mo-331760
import Mathlib

namespace OMA.S_mo_331760_c2

/-! MathOverflow 331760. We test the polynomial-style implication for arbitrary
pairwise nonsimilar labeled inputs. Even the following three-step programs
suffice to refute it. Draw AB, draw the circle through B centered at a
specified input vertex, and take the last intersection in the direction A to B.
Only genuine secants count. This does not rule out specially designed tests. -/

abbrev Point := ℝ × ℝ

structure Triangle where
  a : Point
  b : Point
  c : Point
  noncollinear : (b.1 - a.1) * (c.2 - a.2) ≠ (b.2 - a.2) * (c.1 - a.1)

def sqDist (p q : Point) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

def Similar (T U : Triangle) : Prop :=
  ∃ s : ℝ, 0 < s ∧ sqDist T.a T.b = s * sqDist U.a U.b ∧
    sqDist T.a T.c = s * sqDist U.a U.c ∧ sqDist T.b T.c = s * sqDist U.b U.c

inductive Center where
  | first
  | third

def linePoint (T : Triangle) (t : ℝ) : Point :=
  (T.a.1 + t * (T.b.1 - T.a.1), T.a.2 + t * (T.b.2 - T.a.2))

def hits (d : Center) (T : Triangle) : Set ℝ :=
  let o := match d with
    | .first => T.a
    | .third => T.c
  {t | sqDist (linePoint T t) o = sqDist T.b o}

def Output (d : Center) (T : Triangle) (p : Point) : Prop :=
  ∃ t : ℝ, IsGreatest (hits d T) t ∧ (∃ u ∈ hits d T, u < t) ∧ p = linePoint T t

theorem main :
    ¬ ∃ m : ℕ, ∀ (d e : Center) (F : Fin m → Triangle),
      (∀ i j, i ≠ j → ¬ Similar (F i) (F j)) →
      (∀ i, ∃ p, Output d (F i) p ∧ Output e (F i) p) →
      ∀ (T : Triangle) (p q : Point), Output d T p → Output e T q → p = q := by
  sorry

end OMA.S_mo_331760_c2
