import OMAStatements.S_mo_118634_c2

open OMA.S_mo_118634_c2

theorem OMA.solution : type_of% @OMA.S_mo_118634_c2.main := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz hn
    have hi : Function.Injective (Matrix.vandermonde z).mulVec :=
      Matrix.mulVec_injective_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hz)
    have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
      (Matrix.mulVec_injective_iff_isUnit.mp hi)
    constructor
    · intro a b hab
      apply hi
      funext i
      exact (div_left_inj' (pow_ne_zero 2 (hn i))).mp (congrFun hab i)
    · intro b
      obtain ⟨a, ha⟩ := hs (fun i => b i * z i ^ 2)
      refine ⟨a, ?_⟩
      funext i
      exact (div_eq_iff (pow_ne_zero 2 (hn i))).mpr (congrFun ha i)
  · intro r h a z hz
    cases r <;> cases h <;>
      norm_num [wave, phase, transport, sgn, Fin.sum_univ_succ, Fin.rev] <;>
      field_simp <;> ring!
  · intro r h s t a
    funext j
    cases r <;> cases h <;> cases s <;> cases t <;> fin_cases j <;>
      norm_num [transport, sgn, Fin.rev]
  · intro r h
    unfold ringTrace
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    simp [transport, Pi.single_apply]
  · decide
  · decide
