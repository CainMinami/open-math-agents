-- corrects: mo-324214
import Mathlib.Init

/-!
Three-point extension of homogeneous order two, https://mathoverflow.net/questions/324214
Credit: @pankajarm
Background for Justthisguy's Sobolev extension question. On the rational
plane, arbitrary data on three noncollinear points admit a single extension
operator linear in the data, with all mixed second differences zero.
This is the algebraic affine interpolation case. No analytic estimate or
extension on arbitrary sets is claimed.
-/

namespace OMA.S_mo_324214_c2

abbrev Point := Rat × Rat

def area (a b c : Point) : Rat :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def shift (p h : Point) : Point := (p.1+h.1, p.2+h.2)

theorem main : ∀ a b c : Point, area a b c ≠ 0 →
    ∃ T : Rat → Rat → Rat → Point → Rat,
      (∀ u v w, T u v w a = u ∧ T u v w b = v ∧ T u v w c = w) ∧
      (∀ r u v w i j k p, T (r*u+i) (r*v+j) (r*w+k) p =
        r*T u v w p + T i j k p) ∧
      ∀ u v w p h k, T u v w (shift (shift p h) k) + T u v w p =
        T u v w (shift p h) + T u v w (shift p k) := by sorry

end OMA.S_mo_324214_c2
