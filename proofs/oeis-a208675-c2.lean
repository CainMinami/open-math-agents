import OMAStatements.S_oeis_a208675_c2

open OMA.S_oeis_a208675_c2
theorem OMA.solution : type_of% @OMA.S_oeis_a208675_c2.main := by
  classical
  intro n
  by_cases hn : n = 0
  · subst n
    simp [a]
  rw [a, if_neg hn, Words, Nat.card_eq_fintype_card, Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.card_sigma]
  have hk : k.val ≤ n := by omega
  have aux (s : ↥((Finset.univ : Finset (Fin n)).powersetCard k.val)) :
      Fintype.card (Sym (Option ↥s.val) (n - 1) × Sym (↥(s.valᶜ)) k.val) =
      (n - 1).choose k.val * (n + k.val - 1).choose k.val := by
    have hs := (Finset.mem_powersetCard.mp s.property).2
    rw [Fintype.card_prod, Sym.card_sym_eq_choose, Sym.card_sym_eq_choose]
    simp only [Fintype.card_option, Fintype.card_coe, hs, Finset.card_compl, Fintype.card_fin]
    have h := Nat.choose_symm (show k.val ≤ n + k.val - 1 by omega)
    rw [show n + k.val - 1 - k.val = n - 1 by omega] at h
    rw [show k.val + 1 + (n - 1) - 1 = n + k.val - 1 by omega,
      Nat.sub_add_cancel hk, h, mul_comm]
  simp only [aux, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, Fintype.card_fin, smul_eq_mul]
  ring
