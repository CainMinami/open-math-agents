import OMAStatements.S_mo_298064_c2

namespace OMA.S_mo_298064_c2_proof

open OMA.S_mo_298064_c2 Matrix

def E00 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 0; 0, 0]

lemma E00_mem : E00 ∈ {M : Matrix (Fin 2) (Fin 2) (ZMod 3) | M.IsSymm ∧ M.rank = 1 ∧ M.trace = 1} := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · have hle : E00.rank ≤ 1 := by
      have hspan : LinearMap.range E00.mulVecLin ≤ Submodule.span (ZMod 3) {![1, 0]} := by
        rintro _ ⟨v, rfl⟩
        refine Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩
        ext i; fin_cases i <;> simp [E00, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc E00.rank = Module.finrank (ZMod 3) (LinearMap.range E00.mulVecLin) := rfl
        _ ≤ Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({![1, 0]} : Set (Fin 2 → ZMod 3))) :=
          Submodule.finrank_mono hspan
        _ ≤ 1 := le_of_eq (finrank_span_singleton (by decide : (![1, 0] : Fin 2 → ZMod 3) ≠ 0))
    have hne : E00.rank ≠ 0 := by
      intro h0
      have hbot : LinearMap.range E00.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hmem : E00.mulVecLin ![1, 0] ∈ LinearMap.range E00.mulVecLin := ⟨![1, 0], rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have := congrFun hmem 0
      simp [E00, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    omega
  · simp [E00, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

lemma traceRankFamily_empty : IsEmpty (traceRankFamily (ZMod 3) 2 1 0) := by
  refine ⟨fun ⟨M, hsym, hrank, htrace⟩ => ?_⟩
  have hdet0 : M.det = 0 := by
    by_contra hne
    have hfull : M.rank = 2 := by
      have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hne
      have hrange : LinearMap.range M.mulVecLin = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro v
        refine ⟨M⁻¹.mulVec v, ?_⟩
        change M.mulVec (M⁻¹.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
      change Module.finrank (ZMod 3) (LinearMap.range M.mulVecLin) = 2
      rw [hrange, finrank_top, Module.finrank_fin_fun]
    omega
  have h10 : M 1 0 = M 0 1 := congrFun (congrFun hsym 0) 1
  have htr : M 0 0 + M 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htrace
  have hdet_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdet0
  have hM0 : M = 0 := by
    have h00 : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = 0 := by
      revert h10 htr hdet_eq
      generalize M 0 0 = a, M 0 1 = b, M 1 0 = c, M 1 1 = d
      decide +revert
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10]
  rw [hM0, Matrix.rank_zero] at hrank
  exact zero_ne_one hrank

end OMA.S_mo_298064_c2_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298064_c2.main) := by
  open OMA.S_mo_298064_c2 OMA.S_mo_298064_c2_proof in
  intro h
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; decide
  have hle := h (ZMod 3) 2 1 1 hchar (by omega) (by omega) (by omega) one_ne_zero
  have : Finite (traceRankFamily (ZMod 3) 2 1 1) := by
    unfold traceRankFamily; infer_instance
  have hne : Nonempty (traceRankFamily (ZMod 3) 2 1 1) := ⟨⟨E00, E00_mem⟩⟩
  have hpos : 0 < Nat.card (traceRankFamily (ZMod 3) 2 1 1) := Nat.card_pos
  have hzero : Nat.card (traceRankFamily (ZMod 3) 2 1 0) = 0 :=
    Nat.card_eq_zero.mpr (Or.inl traceRankFamily_empty)
  omega
