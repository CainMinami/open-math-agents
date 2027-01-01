import OMAStatements.S_mo_309658_c2
import Mathlib.Init

open OMA.S_mo_309658_c2

variable {d : Nat} {K : Type} [Lean.Grind.Field K]

private def stepMap (i : Fin d × Fin d) (x y z : Mat d K) : Mat d K :=
  fun j => z j + z i * (x i)⁻¹ * (y j - x j)

private theorem linStep (i : Fin d × Fin d) (x y : Mat d K) :
    Linear (stepMap i x y) := by
  intro a b u v
  funext j
  unfold stepMap
  grind

private theorem moves (i : Fin d × Fin d) (x y : Mat d K) (hx : x i ≠ 0) :
    stepMap i x y x = y := by
  funext j
  unfold stepMap
  rw [Lean.Grind.Field.mul_inv_cancel hx]
  grind

private theorem undoStep (i : Fin d × Fin d) (x y : Mat d K)
    (hx : x i ≠ 0) (hy : y i ≠ 0) (z : Mat d K) :
    stepMap i y x (stepMap i x y z) = z := by
  have he : stepMap i x y z i = z i * (x i)⁻¹ * y i := by
    have := Lean.Grind.Field.mul_inv_cancel hx
    unfold stepMap
    grind
  funext j
  change stepMap i x y z j + stepMap i x y z i * (y i)⁻¹ * (x j - y j) = z j
  rw [he, Lean.Grind.Semiring.mul_assoc _ (y i), Lean.Grind.Field.mul_inv_cancel hy]
  unfold stepMap
  grind

private theorem linComp (S T : Mat d K → Mat d K) (hS : Linear S) (hT : Linear T) :
    Linear (S ∘ T) := by
  intro a b u v
  change S (T _) = _
  rw [hT, hS]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_309658_c2.main := by
  rintro d K inst x y ⟨i,hi⟩ ⟨j,hj⟩
  let e : Mat d K := fun _ => 1
  have h (k) : e k ≠ 0 := fun h => Lean.Grind.Field.zero_ne_one h.symm
  refine ⟨stepMap j e y ∘ stepMap i x e, stepMap i e x ∘ stepMap j y e,
    linComp _ _ (linStep _ _ _) (linStep _ _ _), linComp _ _ (linStep _ _ _) (linStep _ _ _), ?_, ?_, ?_⟩
  · intro z
    simp only [Function.comp_apply, undoStep j e y (h j) hj, undoStep i x e hi (h i)]
  · intro z
    simp only [Function.comp_apply, undoStep i e x (h i) hi, undoStep j y e hj (h j)]
  · simp only [Function.comp_apply, moves i x e hi, moves j e y (h j)]
