import OMAStatements.S_mo_37582_c2

open Finset OMA.S_mo_37582_c2

private theorem expandWeights {d : ℕ} (s : Finset (Fin d)) (n k : ℕ) :
    PowerSeries.coeff n (weights k ^ s.card) =
      ∑ c ∈ piAntidiag s n, ∏ i ∈ s, (c i).factorial ^ k := by
  induction s using Finset.cons_induction generalizing n with
  | empty => cases n <;> simp [PowerSeries.coeff_one]
  | cons a s ha ih =>
    rw [card_cons, pow_succ', PowerSeries.coeff_mul, piAntidiag_cons, sum_disjiUnion]
    refine sum_congr rfl fun p _ => ?_
    rw [ih, mul_sum, sum_map]
    refine sum_congr rfl fun g hg => ?_
    have hga := not_imp_comm.1 ((mem_piAntidiag.mp hg).2 a) ha
    simp only [weights, PowerSeries.coeff_mk, addRightEmbedding_apply,
      prod_cons, Pi.add_apply, hga, zero_add, if_true]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    simp [ne_of_mem_of_not_mem hi ha]

theorem OMA.solution : type_of% @OMA.S_mo_37582_c2.main := by
  intro n d B k
  have h := expandWeights (univ : Finset (Fin d)) n k
  rw [card_univ, Fintype.card_fin] at h
  rw [tailSum, h, sum_mul, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (filter_subset (fun c : Fin d → ℕ => Nat.multinomial univ c < B) _))
  refine sum_le_sum fun c hc => ?_
  obtain ⟨hm, hb⟩ := mem_filter.mp hc
  have he := Nat.multinomial_spec univ c
  rw [(mem_piAntidiag.mp hm).1] at he
  rw [← he, mul_pow, prod_pow]
  calc
    _ = (Nat.multinomial univ c) ^ (k + 1) * (∏ i, (c i).factorial) ^ k := by
      rw [pow_succ]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show Nat.multinomial univ c ≤ B - 1 by omega) _)
