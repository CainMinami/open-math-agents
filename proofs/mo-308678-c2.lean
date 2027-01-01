import OMAStatements.S_mo_308678_c2

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_308678_c2.main := by
  intro G _ _ _ hG p hp P hd hP
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  have hPC : P.toSubgroup ≤ C := P.toSubgroup.le_centralizer
  have hCN : C ≤ N := centralizer_le_normalizer _
  have hcard : C.relIndex N * Nat.card C = Nat.card N := by
    simpa only [relIndex_bot_left, Nat.mul_comm] using
      (relIndex_mul_relIndex ⊥ C N (show (⊥ : Subgroup G) ≤ C from bot_le) hCN)
  have hdiv : C.relIndex N ∣ P.toSubgroup.index :=
    (relIndex_dvd_of_le_left N hPC).trans (relIndex_dvd_index_of_le P.le_normalizer)
  refine ⟨C.relIndex N, ?_, fun h => P.not_dvd_index (h.trans hdiv), hcard.symm,
    ?_, ?_⟩
  · have hzero : C.relIndex N ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hcard
      exact Nat.card_pos.ne' hcard.symm
    suffices C.relIndex N ≠ 1 by omega
    intro he
    have hn : N ≤ C := relIndex_eq_one.mp he
    let f := MonoidHom.transferSylow P hn
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker inferInstance with hk | hk
    · apply hG
      refine isMulCommutative_iff.mpr fun a b => (f.ker_eq_bot_iff.mp hk) ?_
      rw [map_mul, map_mul]
      exact isMulCommutative_iff.mp hP _ _
    · have ht : ¬ p ∣ Nat.card f.ker := MonoidHom.not_dvd_card_ker_transferSylow P hn
      rw [hk, card_top] at ht
      exact ht hd
  · rw [← hcard]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hPC))
  · intro h
    let _ : IsCyclic P := isCyclic_of_prime_card h
    have key := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rw [normalizerMonoidHom_ker, ← index, ← relIndex, IsCyclic.card_mulAut, h,
      Nat.totient_prime hp.out] at key
    exact key
