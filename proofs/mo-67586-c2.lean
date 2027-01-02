import OMAStatements.S_mo_67586_c2

namespace OMA.P_mo_67586_c2

open OMA.S_mo_67586_c2
open scoped Classical

private abbrev SL23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

private lemma card_SL23 : Nat.card SL23 = 24 := by
  rw [Nat.card_eq_fintype_card]
  have heq : Fintype.card SL23 =
      (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) => M.det = 1)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun g => ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩⟩
        invFun := fun g => ⟨g.1, (Finset.mem_filter.mp g.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq]
  decide

private lemma closure_eq_top : Subgroup.closure ({A, B} : Set SL23) = ⊤ := by
  let H := Subgroup.closure ({A, B} : Set SL23)
  have hA : A ∈ H := Subgroup.subset_closure (by simp)
  have hB : B ∈ H := Subgroup.subset_closure (by simp)
  -- 13 explicit words in `A` and `B`, all lying in `H`
  let L : List SL23 :=
    [1, A, A ^ 2, B, B ^ 2, A * B, B * A, A * B * A, A ^ 2 * B, B * A ^ 2,
     A * B ^ 2, B ^ 2 * A, (A * B) ^ 2]
  have hLmem : ∀ g ∈ L, g ∈ H := by
    intro g hg
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact hA
    · exact H.pow_mem hA 2
    · exact hB
    · exact H.pow_mem hB 2
    · exact H.mul_mem hA hB
    · exact H.mul_mem hB hA
    · exact H.mul_mem (H.mul_mem hA hB) hA
    · exact H.mul_mem (H.pow_mem hA 2) hB
    · exact H.mul_mem hB (H.pow_mem hA 2)
    · exact H.mul_mem hA (H.pow_mem hB 2)
    · exact H.mul_mem (H.pow_mem hB 2) hA
    · exact H.pow_mem (H.mul_mem hA hB) 2
  have hLnd : L.Nodup := by decide
  have hcard_ge : 13 ≤ Nat.card H := by
    have hsub : L.toFinset.card ≤ Fintype.card H := by
      calc
        L.toFinset.card ≤ (Finset.univ.filter (· ∈ H)).card := by
          refine Finset.card_le_card fun g hg => ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLmem g (List.mem_toFinset.mp hg)⟩
        _ = Fintype.card H := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
              invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
    rw [List.toFinset_card_of_nodup hLnd] at hsub
    rw [Nat.card_eq_fintype_card]
    simpa [L] using hsub
  have hdvd : Nat.card H ∣ 24 := by
    rw [← card_SL23]
    exact Subgroup.card_subgroup_dvd_card H
  have hcard_eq : Nat.card H = 24 := by
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    exact hk.symm
  exact Subgroup.eq_top_of_card_eq H (by rw [hcard_eq, card_SL23])

end OMA.P_mo_67586_c2

theorem OMA.solution : type_of% @OMA.S_mo_67586_c2.main := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    OMA.P_mo_67586_c2.closure_eq_top, OMA.P_mo_67586_c2.card_SL23⟩
