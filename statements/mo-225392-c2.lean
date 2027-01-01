-- corrects: mo-225392
import Mathlib

/-!
A counterexample to https://mathoverflow.net/questions/225392.
We use the split group SL₂ over ℚ, given on rings by its determinant equation.
Its two coordinate flags give opposite parabolics. In this rank-one example
the entire Levi is split, so the algebraic M factor is trivial.
-/
namespace OMA.S_mo_225392_c2
open Matrix
noncomputable section

abbrev Adeles := NumberField.AdeleRing ℤ ℚ
abbrev G (R : Type) [CommRing R] := SpecialLinearGroup (Fin 2) R

/-- Geometric reductivity criterion for the smooth connected group SL₂.
In determinant one and dimension two, unipotence means trace two.
We exclude even abstract normal subgroups consisting of unipotents. -/
def NoNormalUnipotents (K : Type) [Field K] : Prop :=
  ∀ H : Subgroup (G K), H.Normal →
    (∀ g ∈ H, g.val 0 0 + g.val 1 1 = 2) → H = ⊥

variable (R : Type) [CommRing R]

/-- The parabolic stabilizing the direct summand R eᵢ. The other coordinate
of the i-th column must vanish. This flag description works over rings. -/
def P (i : Fin 2) : Subgroup (G R) where
  carrier := {g | g.val (1-i) i = 0}
  one_mem' := by fin_cases i <;> simp
  mul_mem' := by
    intro g h hg hh
    change g.val (1-i) i = 0 at hg
    change h.val (1-i) i = 0 at hh
    change (g.val * h.val) (1-i) i = 0
    fin_cases i <;> norm_num [Fin.reduceSub, Matrix.mul_apply, Fin.sum_univ_two] at * <;>
      simp_all
  inv_mem' := by
    intro g hg
    change g.val (1-i) i = 0 at hg
    change g.val.adjugate (1-i) i = 0
    fin_cases i <;> norm_num [Fin.reduceSub, Matrix.adjugate_fin_two] at * <;> assumption

/-- The Levi stabilizes both lines of the chosen splitting. -/
def A (i : Fin 2) : Subgroup (G R) := P R i ⊓ P R (1-i)

/-- Kernel of the action on the two graded lines of the flag. -/
def N (i : Fin 2) : Set (G R) :=
  {g | g ∈ P R i ∧ g.val 0 0 = 1 ∧ g.val 1 1 = 1}

/-- The standard split torus parametrized by the multiplicative group. -/
def diagUnit (u : Rˣ) : G R :=
  ⟨!![(u : R), 0; 0, (↑(u⁻¹) : R)], by simp [det_fin_two]⟩

open scoped Pointwise in
def Langlands (i : Fin 2) : Prop :=
  (A R i : Set (G R)) = Set.range (diagUnit R) ∧
  (P R i : Set (G R)) = ({1} : Set (G R)) * (A R i : Set (G R)) * N R i

/-- Lie(Aᵢ) as tangent matrices: 1 + εX is an Aᵢ-point over the dual numbers. -/
def splitLie (i : Fin 2) : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {X | ∃ g ∈ A (DualNumber ℝ) i,
    ∀ j k, g.val j k = (if j = k then 1 else 0) + (TrivSqZeroExt.inr (X j k) : DualNumber ℝ)}

/-- Opposite flags in a reductive group give a negative answer over the adeles. -/
theorem main :
    NoNormalUnipotents (AlgebraicClosure ℚ) ∧
    (∀ i, Langlands Adeles i) ∧
    splitLie 0 = splitLie 1 ∧
    P Adeles 0 ≠ P Adeles 1 := by sorry

end
end OMA.S_mo_225392_c2
