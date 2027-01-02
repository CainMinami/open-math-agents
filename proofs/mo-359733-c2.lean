import OMAStatements.S_mo_359733_c2

open OMA.S_mo_359733_c2

namespace UpperExample

private theorem cohopf (R : Type) [Ring R] [Finite R] : AllFGCoHopfian R := by
  intro M _ _ _ f hf
  have : Finite M := Module.finite_of_finite R
  exact Finite.surjective_of_injective hf

private theorem strong (R : Type) [Ring R] [Finite R] : StronglyPiRegular R := by
  intro a
  obtain ⟨i, j, h, e⟩ : ∃ i j : ℕ, i < j ∧ a ^ (i + 1) = a ^ (j + 1) := by
    obtain ⟨x, y, hxy, eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ (k + 1))
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, eq⟩
    · exact ⟨y, x, hgt, eq.symm⟩
  refine ⟨i + 1, by omega, a ^ (j - i - 1), ?_⟩
  rw [← pow_add, show i + 1 + 1 + (j - i - 1) = j + 1 by omega]
  exact e

abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 2)

def upper : Subring Mat where
  carrier := {a | a 1 0 = 0}
  zero_mem' := rfl
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a 1 0 + b 1 0 = 0
    rw [show a 1 0 = 0 from ha, show b 1 0 = 0 from hb, add_zero]
  neg_mem' := by
    intro a ha
    change -a 1 0 = 0
    rw [show a 1 0 = 0 from ha, neg_zero]
  mul_mem' := by
    intro a b ha hb
    change (a * b) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, show a 1 0 = 0 from ha, show b 1 0 = 0 from hb]

private theorem center_regular : VonNeumannRegular (Subring.center upper) := by
  intro z
  let p : upper := ⟨!![1, 0; 0, 0], rfl⟩
  have hc := congrArg (fun t : upper => t.val 0 1) (Subring.mem_center_iff.mp z.property p)
  change ((!![1, 0; 0, 0] : Mat) * z.val.val) 0 1 =
    (z.val.val * (!![1, 0; 0, 0] : Mat)) 0 1 at hc
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hc
  have hl : z.val.val 1 0 = 0 := z.val.property
  have sq : ∀ x : ZMod 2, x * x = x := by decide
  refine ⟨1, ?_⟩
  rw [mul_one]
  apply Subtype.ext
  apply Subtype.ext
  change z.val.val = z.val.val * z.val.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hl, sq]

private theorem not_regular : ¬ VonNeumannRegular upper := by
  let u : upper := ⟨!![0, 1; 0, 0], rfl⟩
  intro h
  obtain ⟨b, hb⟩ := h u
  have hl : b.val 1 0 = 0 := b.property
  have e := congrArg (fun t : upper => t.val 0 1) hb
  change (1 : ZMod 2) = ((!![0, 1; 0, 0] : Mat) * b.val * (!![0, 1; 0, 0] : Mat)) 0 1 at e
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
  simp [hl] at e

end UpperExample

open UpperExample in
theorem OMA.solution : type_of% @OMA.S_mo_359733_c2.main := by
  have : Finite (↥upper)ᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective
  exact ⟨↥upper, inferInstance, cohopf _, cohopf _, fun _ => strong _,
    center_regular, not_regular⟩
