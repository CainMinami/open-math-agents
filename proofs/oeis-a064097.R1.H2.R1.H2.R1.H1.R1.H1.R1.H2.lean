import OMAReductions.R_oeis_a064097_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Real

private def credit (L : List ℕ) : ℕ :=
  1732*L.count 2 + 1013*L.count 3 + 500*L.count 5 + 357*L.count 7 + 227*L.count 11

private lemma separate (q : ℕ) (L : List ℕ) :
    credit (q::L) = credit [q] + credit L := by
  simp only [credit,List.count_cons,List.count_nil]
  omega

private lemma atom {q : ℕ} (hq : q.Prime) :
    (credit [q] : ℝ) ≤ 2500*(log q - log ((q-1:ℕ):ℝ)) := by
  have hq2 := hq.two_le
  have hp : (0:ℝ) < q := by positivity
  have hp' : (0:ℝ) < ((q-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q-1)
  have h := log_le_sub_one_of_pos (div_pos hp' hp)
  rw [log_div hp'.ne' hp.ne'] at h
  by_cases h2 : q=2
  · subst q
    rw [show credit [2] = 1732 by decide]
    norm_num
    linarith only [Real.log_two_gt_d9]
  by_cases h3 : q=3
  · subst q
    rw [show credit [3] = 1013 by decide]
    norm_num
    linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]
  by_cases h5 : q=5
  · subst q
    rw [show credit [5] = 500 by decide]
    norm_num at h ⊢
    linarith
  by_cases h7 : q=7
  · subst q
    rw [show credit [7] = 357 by decide]
    norm_num at h ⊢
    linarith
  by_cases h11 : q=11
  · subst q
    rw [show credit [11] = 227 by decide]
    norm_num at h ⊢
    linarith
  have zero : credit [q] = 0 := by
    simp only [credit,List.count_cons,List.count_nil,beq_iff_eq]
    split_ifs
    omega
  rw [zero,Nat.cast_zero]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (log_le_log hp' (by exact_mod_cast (Nat.sub_le q 1))))

private lemma total (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q) :
    0 < L.prod ∧ 0 < (L.map (fun q => q-1)).prod ∧
    (credit L : ℝ) ≤ 2500*(log L.prod - log ((L.map (fun q => q-1)).prod : ℕ)) := by
  induction L with
  | nil => simp [credit]
  | cons q L ih =>
    have hq := hL q (List.mem_cons_self ..)
    obtain ⟨ha,hb,hc⟩ := ih (fun r h => hL r (List.mem_cons_of_mem _ h))
    have hq' : 0 < q-1 := Nat.sub_pos_of_lt hq.one_lt
    have hp := hq.pos
    simp only [List.prod_cons,List.map_cons]
    refine ⟨Nat.mul_pos hp ha, Nat.mul_pos hq' hb,?_⟩
    rw [separate,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    linarith only [hc,atom hq]

theorem OMA.solution : OMA.R_oeis_a064097_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro w hw L hL eq
  obtain ⟨_,hpos,h⟩ := total L hL
  rw [eq,Nat.cast_mul,log_mul (by positivity) (by positivity),add_sub_cancel_right] at h
  exact h
