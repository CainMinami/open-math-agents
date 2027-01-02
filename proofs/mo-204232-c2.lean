import OMAStatements.S_mo_204232_c2
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_204232_c2

private lemma class_eq {K : Type} [Field K] (A B : Tensor K) :
    homologous A B ↔ A.2.2 = B.2.2 := by
  constructor
  · rintro ⟨u, v, w, z, rfl⟩
    rfl
  · intro h
    refine ⟨A.1.1 - B.1.1, A.1.2 - B.1.2, 0, A.2.1 - B.2.1, ?_⟩
    simp [add_sub_cancel, h, Prod.ext_iff]

theorem OMA.solution : type_of% @OMA.S_mo_204232_c2.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨((0,0),(0,0)), ((1,0),(0,0)), (class_eq _ _).mpr rfl, ?_, 1, 0, ?_⟩
    · intro s t
      simp [sharp]
    · simp [sharp]
  · intro A B
    have key : A.2.2 = B.2.2 ↔ (fun t : K => t * A.2.2) = (fun t : K => t * B.2.2) := by
      constructor
      · intro h
        simp [h]
      · intro h
        simpa using congrFun h 1
    unfold onSharp onFlat sharp flat
    simp only [class_eq, zero_mul, zero_add]
    exact ⟨key, key⟩
  · intro A h
    refine ⟨A.2.2⁻¹, ?_⟩
    intro x
    simp only [onSharp, onFlat, sharp, flat, zero_mul, zero_add]
    rw [mul_comm A.2.2⁻¹ x, mul_comm A.2.2⁻¹ (x * A.2.2)]
    simp [mul_assoc, inv_mul_cancel₀ h, mul_inv_cancel₀ h]
