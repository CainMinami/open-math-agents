import OMAStatements.S_mo_496664_c2
open Finset OMA.S_mo_496664_c2

private theorem countChains (n : ℕ) : mass (chains n) = bernoulli n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [chains]
      simp [mass]
    have h := sum_bernoulli (n+1)
    rw [sum_range_succ, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one,
      if_neg (by omega : n+1 ≠ 1)] at h
    have recMass : mass (chains n) =
        ∑ k : Fin n, (n.choose k : ℚ) * (-(mass (chains k)) / ((↑(n-k.val) : ℚ)+1)) := by
      rw [chains, if_neg hn]
      unfold mass
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type]
      simp [Fintype.card_prod, ZMod.card, neg_div, div_mul_eq_div_div_swap, sum_div]
      let q := ∑ i : (chains k).Obj, ((chains k).sign i : ℚ) / Fintype.card ((chains k).Aut i) / ((n : ℚ) - k.val + 1)
      change (∑ _ : ↥(rest n k), q) = (n.choose k : ℚ) * q
      rw [sum_const, card_univ, Fintype.card_coe, rest, card_powersetCard, card_range, nsmul_eq_mul]
    rw [recMass]
    rw [← Fin.sum_univ_eq_sum_range] at h
    apply (mul_left_cancel₀ (by positivity : (↑n : ℚ)+1 ≠ 0))
    rw [mul_sum, ← neg_eq_of_add_eq_zero_left (add_comm _ _ |>.trans h), ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [ih k k.isLt]
    have e := Nat.choose_mul_succ_eq n k.val
    rw [show n+1-k.val = n-k.val+1 by omega] at e
    have eq : (n.choose k : ℚ) * (n+1 : ℚ) =
        ((n+1).choose k : ℚ) * ((↑(n-k.val) : ℚ)+1) := by exact_mod_cast e
    field_simp
    linear_combination -bernoulli k * eq

theorem OMA.solution : type_of% @OMA.S_mo_496664_c2.main := by
  simp only [countChains, sum_bernoulli, bernoulli_zero]
  simp
