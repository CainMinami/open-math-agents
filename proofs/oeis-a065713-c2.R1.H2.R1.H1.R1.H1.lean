import OMAReductions.R_oeis_a065713_c2_R1_H2_R1_H1_R1

-- Word moment step of @thatoneguy006's reduction for @kumagi's even-exponent estimate.
-- The ten possible first digits contribute scores of sum zero and sum of squares sixty.
theorem OMA.solution : OMA.R_oeis_a065713_c2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a065713_c2_R1_H2_R1_H1_R1.H1
  intro w m
  have head_sum (t : ℝ) :
      ∑ d : Fin 10, (w d.val + t) ^ 2 = 60 + 10 * t ^ 2 := by
    norm_num [w, Fin.sum_univ_succ]
    ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 10)),
      Fintype.sum_prod_type_right]
    have score_cons (d : Fin 10) (v : Fin m → Fin 10) :
        (∑ j, w ((Fin.cons d v : Fin (m + 1) → Fin 10) j).val) =
          w d.val + ∑ j, w (v j).val := by
      rw [Fin.sum_univ_succ]
      simp
    simp only [Fin.consEquiv_apply, score_cons, head_sum]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
