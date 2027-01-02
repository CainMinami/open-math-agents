-- corrects: mo-369117
import Mathlib

/-!
Matrix groups with two generators, https://mathoverflow.net/questions/369117
Credit: @pankajarm
For the class of two unipotent generators `u a = [[1, a], [0, 1]]`, `u b = [[1, b], [0, 1]]` in `SL₂(ℝ)` (the class
of darkl's comment, where `a = 1, b = √2`): the group `⟨u a, u b⟩` is discrete, in the sense that the identity is
isolated (some `ε > 0` bounds an entry of `g - 1` for every `g ≠ 1` in it), iff `a` and `b` are linearly dependent
over `ℤ`. Partial answer: criteria for general pairs (e.g. elliptic, hyperbolic, Jørgensen-type) and the
closure in the non-discrete case are not covered.
-/

namespace OMA.S_mo_369117_c2

/-- The upper unitriangular matrix with top right entry `t`. -/
def u (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem main : ∀ a b : ℝ,
    (∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ Subgroup.closure ({u a, u b} : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ)),
      g ≠ 1 → ∃ i j : Fin 2,
        ε ≤ |(g : Matrix (Fin 2) (Fin 2) ℝ) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j|) ↔
    ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ (p : ℝ) * a = q * b := by
  sorry

end OMA.S_mo_369117_c2
