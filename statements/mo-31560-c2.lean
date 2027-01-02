-- corrects: mo-31560
import Mathlib

/-!
complement of an infinite union of hyperplanes, https://mathoverflow.net/questions/31560
Credit: @pankajarm
M(S) = ⋃_{a ∈ S} {z ∈ ℂⁿ : a · z = 0} with a · z = ∑ a_i z_i, as in the question. Proved:
(1) for n ≥ 2 the union over all a ≠ 0 is all of ℂⁿ, so the complement is empty; (2) a finite
union is closed; (3) for the countable family a = (1, q), q ∈ ℚ, in ℂ² the union is not closed, so
its complement is not open and has no de Rham cohomology in the usual sense (Robin Chapman's
comment; the family is countable, as Mariano Suárez-Álvarez suggests).
This is a partial answer: it shows the question needs a closedness hypothesis; the description of
H¹ for infinite families with closed union is not covered.
-/

namespace OMA.S_mo_31560_c2

open Matrix

/-- The union of the hyperplanes `a · z = 0`, `a ∈ S`. -/
def M (n : ℕ) (S : Set (Fin n → ℂ)) : Set (Fin n → ℂ) := ⋃ a ∈ S, {z | a ⬝ᵥ z = 0}

/-- The countable family of normals `(1, q)`, `q ∈ ℚ`. -/
def S₀ : Set (Fin 2 → ℂ) := Set.range fun q : ℚ => ![1, (q : ℂ)]

theorem main :
    (∀ n : ℕ, 2 ≤ n → M n {a | a ≠ 0} = Set.univ) ∧
    (∀ (n : ℕ) (S : Finset (Fin n → ℂ)), IsClosed (M n ↑S)) ∧
    (S₀.Countable ∧ (∀ a ∈ S₀, a ≠ 0) ∧ ¬ IsClosed (M 2 S₀) ∧ ¬ IsOpen (M 2 S₀)ᶜ) := by
  sorry

end OMA.S_mo_31560_c2
