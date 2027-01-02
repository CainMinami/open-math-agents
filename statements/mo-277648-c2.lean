-- corrects: mo-277648
import Mathlib.Init

/-!
Iterated cross products, https://mathoverflow.net/questions/277648
Credit: @pankajarm
Partial answer on triples in three dimensions. For rational coordinates we
compute two consecutive cyclic cross-product steps with arbitrary rational
scale factors s and t. The result is the original triple multiplied by
t s² times its determinant. Thus an independent triple returns up to a common
factor when the scales are nonzero. We do not compute Euclidean normalizers
or treat arbitrary initial sets.
-/

namespace OMA.S_mo_277648_c2

abbrev V := Rat × Rat × Rat
abbrev T := V × V × V

def cross (a b : V) : V :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

def det (a b c : V) : Rat :=
  a.1 * (cross b c).1 + a.2.1 * (cross b c).2.1 + a.2.2 * (cross b c).2.2

def scale (s : Rat) (v : V) : V := (s * v.1, s * v.2.1, s * v.2.2)

def step (s : Rat) (p : T) : T :=
  (scale s (cross p.2.1 p.2.2), scale s (cross p.2.2 p.1), scale s (cross p.1 p.2.1))

theorem main : ∀ (a b c : V) (s t : Rat),
    let k := t * (s * s) * det a b c
    step t (step s (a, b, c)) = (scale k a, scale k b, scale k c) := by sorry

end OMA.S_mo_277648_c2
