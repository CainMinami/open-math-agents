import OMAStatements.S_oeis_a069972_c2

open Finset PowerSeries OMA.S_oeis_a069972_c2
open scoped PowerSeries.WithPiTopology

private lemma geometric (t : ℕ) (ht : 0 < t) :
    ((1 - X ^ t : PowerSeries ℚ)⁻¹) =
      PowerSeries.mk (fun n => if t ∣ n then (1 : ℚ) else 0) := by
  let g := PowerSeries.mk (fun n => if t ∣ n then (1 : ℚ) else 0)
  have hg : g * (1 - X ^ t) = 1 := by
    rw [mul_sub, mul_one]
    ext n
    rw [map_sub, coeff_mul_X_pow', coeff_one]
    by_cases h : t ≤ n
    · simp [g, h, Nat.dvd_sub_iff_left h (dvd_refl t), show n ≠ 0 by omega]
    · by_cases hn : n = 0
      · simp [g, hn, ht.ne']
      · have hd : ¬ t ∣ n := fun e => h (Nat.le_of_dvd (by omega) e)
        simp [g, h, hn, hd]
  have hc : constantCoeff (1 - X ^ t : PowerSeries ℚ) ≠ 0 := by
    simp [ht.ne']
  change _ = g
  calc
    _ = (g * (1 - X ^ t)) * (1 - X ^ t)⁻¹ := by rw [hg, one_mul]
    _ = g := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ hc, mul_one]

private lemma twice (d : ℕ) : 2 * triangular d = d * (d + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self d))

private lemma divides (d n : ℕ) :
    triangular d ∣ n ↔ d ∣ 2 * n ∧ d + 1 ∣ 2 * n := by
  rw [← Nat.mul_dvd_mul_iff_left (show 0 < 2 by decide), twice]
  have hc : Nat.Coprime d (d + 1) := by simp [Nat.Coprime]
  exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
    fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

private lemma weight (d n : ℕ) (hd : 0 < d) :
    coeff n (term d) =
      if 0 < n ∧ (d ∣ 2 * n ∧ d + 1 ∣ 2 * n) then (d : ℚ) else 0 := by
  have ht : 0 < triangular d := by
    have h := twice d
    have : 0 < d * (d + 1) := by positivity
    omega
  rw [term, if_neg hd.ne', coeff_C_mul, geometric _ ht, coeff_mul_X_pow']
  simp only [← divides]
  by_cases h : triangular d ≤ n
  · simp [h, Nat.dvd_sub_iff_left h (dvd_refl _), show 0 < n by omega]
  · have hn : ¬ (0 < n ∧ triangular d ∣ n) :=
      fun e => h (Nat.le_of_dvd e.1 e.2)
    simp [h, hn]

theorem OMA.solution : type_of% @OMA.S_oeis_a069972_c2.main := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [coeff_mk]
  have he : (a n : ℚ) = ∑ d ∈ Icc 1 (2 * n), coeff n (term d) := by
    unfold a
    rw [Nat.cast_sum]
    refine sum_congr rfl ?_
    intro d hd
    obtain ⟨hl, hu⟩ := mem_Icc.mp hd
    rw [weight d n hl]
    simp [show 0 < n by omega]
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro d hd
  by_cases hz : d = 0
  · simp [term, hz]
  rw [weight d n (by omega), if_neg]
  intro h
  exact hd (mem_Icc.mpr ⟨by omega, Nat.le_of_dvd (by omega) h.2.1⟩)
