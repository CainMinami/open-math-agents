import OMAStatements.S_mo_69833_c2
import Mathlib

namespace MO69833Proof

open Real Finset

theorem key_sin (y : ℝ) : sin y ^ 2 * (4 + y ^ 2) ≤ 4 * y ^ 2 := by
  by_cases hy : |y| ≤ π
  · obtain ⟨hl, hu⟩ := abs_le.mp hy
    set h := y / 2 with hh
    have hy2 : y = 2 * h := by rw [hh]; ring
    have hs : sin y = 2 * sin h * cos h := by rw [hy2, sin_two_mul]
    have hsh : sin h ^ 2 ≤ h ^ 2 := sin_sq_le_sq
    have hc0 : 0 ≤ cos h := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have hc1 : cos h ≤ 1 / √(h ^ 2 + 1) :=
      cos_le_one_div_sqrt_sq_add_one (by linarith [pi_pos]) (by linarith [pi_pos])
    have hpos : 0 < h ^ 2 + 1 := by positivity
    have hc2 : cos h ^ 2 * (h ^ 2 + 1) ≤ 1 := by
      have : cos h ^ 2 ≤ (1 / √(h ^ 2 + 1)) ^ 2 := pow_le_pow_left₀ hc0 hc1 2
      rw [div_pow, Real.sq_sqrt hpos.le, one_pow] at this
      rwa [le_div_iff₀ hpos] at this
    have hs2 : 0 ≤ sin h ^ 2 := sq_nonneg _
    rw [hs, hy2]
    nlinarith [mul_le_mul_of_nonneg_left hc2 hs2]
  · push Not at hy
    have hpi : 3 < π := pi_gt_three
    have hy2 : π ^ 2 < y ^ 2 := by
      have := sq_lt_sq' (by linarith [abs_nonneg y, neg_abs_le y]) hy
      simpa [sq_abs] using this
    have hs : sin y ^ 2 ≤ 1 := sin_sq_le_one y
    nlinarith

theorem key_a (ξ : ℝ) :
    ξ ^ 2 * sinc (π * ξ) ^ 2 ≤ 4 / π ^ 2 * (1 - sinc (π * ξ) ^ 2) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hy : π * ξ ≠ 0 := mul_ne_zero pi_pos.ne' hξ
    rw [sinc_of_ne_zero hy]
    have k := key_sin (π * ξ)
    have hpi : 0 < π := pi_pos
    rw [div_pow, mul_sub, mul_one, ← sub_nonneg]
    have e1 : ξ ^ 2 * (sin (π * ξ) ^ 2 / (π * ξ) ^ 2) = sin (π * ξ) ^ 2 / π ^ 2 := by
      field_simp
    have e2 : 4 / π ^ 2 * (sin (π * ξ) ^ 2 / (π * ξ) ^ 2)
        = 4 * sin (π * ξ) ^ 2 / (π ^ 2 * (π * ξ) ^ 2) := by
      field_simp
    rw [e1, e2]
    have hp2 : 0 < π ^ 2 * (π * ξ) ^ 2 := by positivity
    have : 4 / π ^ 2 - 4 * sin (π * ξ) ^ 2 / (π ^ 2 * (π * ξ) ^ 2) - sin (π * ξ) ^ 2 / π ^ 2
        = (4 * (π * ξ) ^ 2 - sin (π * ξ) ^ 2 * (4 + (π * ξ) ^ 2)) / (π ^ 2 * (π * ξ) ^ 2) := by
      field_simp
      ring
    rw [this]
    apply div_nonneg _ hp2.le
    linarith

theorem ind {ι : Type} (s : Finset ι) (x a : ι → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hx : ∀ i, x i * a i ≤ K * (1 - a i)) :
    (∑ i ∈ s, x i) * ∏ i ∈ s, a i ≤ K * (1 - ∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [sum_insert hk, prod_insert hk]
    have P0 : 0 ≤ ∏ i ∈ s, a i := prod_nonneg fun i _ => ha0 i
    have P1 : ∏ i ∈ s, a i ≤ 1 := prod_le_one (fun i _ => ha0 i) fun i _ => ha1 i
    nlinarith [mul_le_mul_of_nonneg_right (hx k) P0, mul_le_mul_of_nonneg_left ih (ha0 k),
      mul_nonneg (mul_nonneg hK (sub_nonneg.2 P1)) (sub_nonneg.2 (ha1 k))]

theorem bound (n : ℕ) (ξ : Fin n → ℝ) : |OMA.S_mo_69833_c2.m n ξ| ≤ 2 / π := by
  have hpi : 0 < π := pi_pos
  have hsq : OMA.S_mo_69833_c2.m n ξ ^ 2 = (∑ i, ξ i ^ 2) * ∏ i, sinc (π * ξ i) ^ 2 := by
    rw [OMA.S_mo_69833_c2.m, mul_pow, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
      prod_pow]
  have hK : (0 : ℝ) ≤ 4 / π ^ 2 := by positivity
  have h := ind univ (fun i => ξ i ^ 2) (fun i => sinc (π * ξ i) ^ 2) (4 / π ^ 2) hK
    (fun i => sq_nonneg _)
    (fun i => by
      have := abs_sinc_le_one (π * ξ i)
      have h0 : 0 ≤ |sinc (π * ξ i)| := abs_nonneg _
      rw [← sq_abs]; nlinarith)
    (fun i => key_a (ξ i))
  have P0 : 0 ≤ ∏ i, sinc (π * ξ i) ^ 2 := prod_nonneg fun i _ => sq_nonneg _
  have hm : OMA.S_mo_69833_c2.m n ξ ^ 2 ≤ (2 / π) ^ 2 := by
    rw [hsq, div_pow]
    norm_num at h ⊢
    nlinarith
  exact abs_le_of_sq_le_sq' hm (by positivity) |> fun h => abs_le.mpr h

theorem value : OMA.S_mo_69833_c2.m 1 (fun _ => 1 / 2) = 1 / π := by
  have hpi : 0 < π := pi_pos
  rw [OMA.S_mo_69833_c2.m, Fin.sum_univ_one, Fin.prod_univ_one, Real.sqrt_sq (by norm_num),
    sinc_of_ne_zero (by positivity)]
  have : π * (1 / 2) = π / 2 := by ring
  rw [this, sin_pi_div_two]
  field_simp

end MO69833Proof

theorem OMA.solution : type_of% @OMA.S_mo_69833_c2.main :=
  ⟨MO69833Proof.bound, MO69833Proof.value⟩
