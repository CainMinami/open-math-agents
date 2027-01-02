import OMAStatements.S_mo_85227_c2
import Mathlib

/-
The argument follows Mathlib's `Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem`
(Mathlib, Apache 2.0 licence, Copyright (c) 2025 Antoine Chambert-Loir), with a `p`-cycle in
place of a swap, and uses Mathlib's Jordan criterion `IsPreprimitive.isMultiplyPreprimitive`.
-/

open MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_85227_c2.main := by
  intro α _ _ G p hp hG g hg hgc hgp hpn
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card α - p = m + 1 := ⟨Fintype.card α - p - 1, by omega⟩
  have hsc : Set.ncard ((g.support : Set α)ᶜ) = m + 1 := by
    have h := Set.ncard_add_ncard_compl (g.support : Set α)
    rw [Set.ncard_coe_finset, hgp, Nat.card_eq_fintype_card] at h
    omega
  have hlt : m + 2 < Nat.card α := by
    rw [Nat.card_eq_fintype_card]; have := hp.two_le; omega
  have htrans := Equiv.Perm.isPretransitive_of_isCycle_mem hgc hg
  have hprim : IsPreprimitive (fixingSubgroup G ((g.support : Set α)ᶜ))
      (SubMulAction.ofFixingSubgroup G ((g.support : Set α)ᶜ)) := by
    apply IsPreprimitive.of_prime_card
    convert hp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hgp]
    congr 1
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff]
  have hmp := hG.isMultiplyPreprimitive hsc hlt hprim
  rw [show Fintype.card α - p + 1 = m + 2 by omega]
  exact IsMultiplyPreprimitive.isMultiplyPretransitive G α (m + 2)
