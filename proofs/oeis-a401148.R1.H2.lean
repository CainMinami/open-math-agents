import OMAReductions.R_oeis_a401148_R1

-- Source: https://oeis.org/A401148
-- Credit: @eltociear (statement), @para1lel (reduction, PR #252992)
-- The forbidden residues and local factor below reproduce the private
-- definitions of oeis-a401148.R1. The small-prime argument follows its
-- forbidden_card lemma. For larger primes the image bound suffices.
-- Compare with a telescoping product over all integers, including composites.

open Filter

namespace A401148LowerBound

private noncomputable def residues (q d : ℕ) : Finset (ZMod q) := by
  classical
  exact Finset.univ.image fun i : Fin 4 => -((i.val : ZMod q) * (d : ZMod q))

private noncomputable def factor (q d : ℕ) : ℝ :=
  (1 - ((residues q d).card : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 4

private noncomputable def g (q : ℕ) : ℝ :=
  if 5 ≤ q then ((q : ℝ) - 4) * (q : ℝ) ^ 3 / ((q : ℝ) - 1) ^ 4 else 1

private lemma g_nonneg (q : ℕ) : 0 ≤ g q := by
  unfold g
  split_ifs with h
  · have hq : (5 : ℝ) ≤ q := by exact_mod_cast h
    have hh : 0 ≤ (q : ℝ) - 4 := by linarith
    positivity
  · exact zero_le_one

private lemma g_le_one (q : ℕ) : g q ≤ 1 := by
  unfold g
  split_ifs with h
  · have hq : (5 : ℝ) ≤ q := by exact_mod_cast h
    have hh : 0 < (q : ℝ) - 1 := by linarith
    apply (div_le_iff₀ (pow_pos hh 4)).mpr
    linarith only [sq_nonneg (q : ℝ), sq_nonneg (2 * (q : ℝ) - 1)]
  · exact le_rfl

private lemma g_le_factor {q d : ℕ} (hp : q.Prime) (hd : 6 ∣ d) :
    g q ≤ factor q d := by
  classical
  by_cases h : 5 ≤ q
  · have hq : (5 : ℝ) ≤ q := by exact_mod_cast h
    have h0 : 0 < (q : ℝ) := by linarith
    have h1 : 0 < (q : ℝ) - 1 := by linarith
    have hcard : (residues q d).card ≤ 4 := by
      unfold residues
      exact Finset.card_image_le.trans (by simp)
    have hc : ((residues q d).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    calc
      g q = (1 - 4 / (q : ℝ)) / (1 - 1 / (q : ℝ)) ^ 4 := by
        rw [g, if_pos h, show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / q by
          field_simp <;> ring]
        field_simp <;> ring
      _ ≤ factor q d := div_le_div_of_nonneg_right
        (sub_le_sub_left (div_le_div_of_nonneg_right hc h0.le) 1) (by positivity)
  · have h4 : q ≠ 4 := by rintro rfl; norm_num at hp
    have hs : q = 2 ∨ q = 3 := by have := hp.two_le; omega
    have hqd : q ∣ d := by
      rcases hs with rfl | rfl
      · exact (by decide : 2 ∣ 6).trans hd
      · exact (by decide : 3 ∣ 6).trans hd
    have hz : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).mpr hqd
    have hc : (residues q d).card = 1 := by
      simp [residues, hz, Finset.image_const Finset.univ_nonempty]
    rw [g, if_neg h, factor, hc]
    rcases hs with rfl | rfl <;> norm_num

private lemma telescope (D : ℕ) (hD : 4 ≤ D) :
    (∏ q ∈ Finset.Icc 2 D, g q) =
      (3 / 32 : ℝ) * (D : ℝ) ^ 3 / (((D : ℝ) - 1) * ((D : ℝ) - 2) * ((D : ℝ) - 3)) := by
  induction D, hD using Nat.le_induction with
  | base =>
    have e : (∏ q ∈ Finset.Icc 2 4, g q) = 1 := by
      apply Finset.prod_eq_one
      intro q hq
      have := (Finset.mem_Icc.mp hq).2
      rw [g, if_neg (show ¬ 5 ≤ q by omega)]
    rw [e]
    norm_num
  | succ D hD ih =>
    have hr : (4 : ℝ) ≤ D := by exact_mod_cast hD
    have h0 : 0 < (D : ℝ) := by linarith
    have h1 : 0 < (D : ℝ) - 1 := by linarith
    have h2 : 0 < (D : ℝ) - 2 := by linarith
    have h3 : 0 < (D : ℝ) - 3 := by linarith
    rw [Finset.prod_Icc_succ_top (show 2 ≤ D + 1 by omega), ih,
      g, if_pos (show 5 ≤ D + 1 by omega)]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    rw [show (D : ℝ) + 1 - 1 = D by ring,
        show (D : ℝ) + 1 - 2 = (D : ℝ) - 1 by ring,
        show (D : ℝ) + 1 - 3 = (D : ℝ) - 2 by ring]
    field_simp <;> ring

private lemma prod_bound {D d : ℕ} (hD : 4 ≤ D) (hd : 6 ∣ d) :
    (3 / 32 : ℝ) ≤ ∏ q ∈ (Finset.Icc 2 D).filter Nat.Prime, factor q d := by
  rw [Finset.prod_filter]
  calc
    (3 / 32 : ℝ) ≤ ∏ q ∈ Finset.Icc 2 D, g q := by
      rw [telescope D hD]
      have hr : (4 : ℝ) ≤ D := by exact_mod_cast hD
      have h : 0 < ((D : ℝ) - 1) * ((D : ℝ) - 2) * ((D : ℝ) - 3) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      apply (le_div_iff₀ h).mpr
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith only [hr, sq_nonneg ((D : ℝ) - 1)]
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun q _ => g_nonneg q)
      intro q _
      split_ifs with hp
      · exact g_le_factor hp hd
      · exact g_le_one q

end A401148LowerBound

open A401148LowerBound

theorem OMA.solution : OMA.R_oeis_a401148_R1.H2 := by
  refine ⟨3 / 32, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with D hD
  have h0 : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  change (3 / 32 : ℝ) ≤ (∑ t ∈ Finset.Ico D (2 * D),
    ((6 * t - 1 : ℕ) : ℝ) *
      ∏ q ∈ (Finset.Icc 2 D).filter Nat.Prime, factor q (6 * t)) / (D : ℝ) ^ 2
  apply (le_div_iff₀ (pow_pos h0 2)).mpr
  calc
    (3 / 32 : ℝ) * (D : ℝ) ^ 2 = ∑ _t ∈ Finset.Ico D (2 * D), (D : ℝ) * (3 / 32) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * D - D = D by omega]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t ht
      have := (Finset.mem_Ico.mp ht).1
      have h : (D : ℝ) ≤ ((6 * t - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show D ≤ 6 * t - 1 by omega)
      exact mul_le_mul h (prod_bound hD (dvd_mul_right 6 t)) (by norm_num) (by positivity)
