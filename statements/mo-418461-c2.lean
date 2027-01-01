-- corrects: mo-418461
import Mathlib

/-!
MathOverflow 418461. Does the rank-one condition preserve the expected
dimension of the intersection with the nilpotent cone over ℂ?

We use the affine dimension criterion by coordinate projections. Dimension
d means that d coordinate functions can be chosen algebraically independent
on the set, and no more. Indeed on each irreducible component a transcendence
basis can be extracted from the coordinate generators, and for a finite union
a product of relations on the components gives a relation on the union.
The nilpotent cone has codimension n in gl_n.
-/
namespace OMA.S_mo_418461_c2

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def slice (n : ℕ) (x y : Mat n) : Set (Mat n) :=
  {a | x * (a - y) = (a - y) * x ∧ IsNilpotent a}

def hasDimension (n : ℕ) (s : Set (Mat n)) (d : ℕ) : Prop :=
  IsGreatest {k : ℕ | ∃ c : Fin k → Fin n × Fin n,
    ∀ p : MvPolynomial (Fin k) ℂ,
      (∀ a ∈ s, MvPolynomial.eval (fun i => a (c i).1 (c i).2) p = 0) → p = 0} d

theorem main :
    ∀ (n : ℕ) (x y : Mat n), IsNilpotent x → (x * y - y * x + 1).rank = 1 →
      hasDimension n (slice n x y) (Module.finrank ℂ (Subalgebra.centralizer ℂ ({x} : Set (Mat n))) - n) := by
  sorry

end OMA.S_mo_418461_c2
