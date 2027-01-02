import OMAStatements.S_mo_362791
import Mathlib

namespace P362791
open Finset ArithmeticFunction Filter Topology OMA.S_mo_362791

lemma cnt (s B : ℕ) (hs : 0 < s) : ∑ a ∈ Ioc 0 B, (if s.Coprime a then 1 else 0 : ℝ) =
    ∑ d ∈ s.divisors, (moebius d : ℝ) * (B / d : ℕ) := by
  have h : ∀ a, (if s.Coprime a then 1 else 0 : ℝ) =
      ∑ d ∈ s.divisors, if d ∣ a then (moebius d : ℝ) else 0 := fun a => by
    have e : s.divisors.filter (· ∣ a) = (s.gcd a).divisors := by
      ext; simp [Nat.dvd_gcd_iff, hs.ne']
    simp_rw [← sum_filter, e, ← intCoe_apply, ← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta,
      one_apply]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => by
    rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

lemma row_bound (n s : ℕ) (hs : 0 < s) :
    |(rowCount n s : ℝ) - s.totient / ((n+1) * (n+2))| ≤ 2 * s.divisors.card := by
  have hAB : n * s / (n+1) ≤ (n+1) * s / (n+2) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.div_mul_le_self (n * s) (n+1)
    nlinarith
  have hr : rowCount n s = ((Ioc (n * s / (n+1)) ((n+1) * s / (n+2))).filter s.Coprime).card := by
    unfold rowCount numerators
    rw [filter_filter]
    congr 1
    ext a
    rw [mem_filter, mem_filter, mem_range, mem_Ioc,
      Nat.div_lt_iff_lt_mul (show 0 < n+1 by omega), Nat.le_div_iff_mul_le (show 0 < n+2 by omega)]
    unfold inBand
    rcases lt_or_ge a s with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h.le
      have e1 : n * (a+t) < a * (n+1) ↔ n * t < a := by ring_nf; omega
      have e2 : a * (n+2) ≤ (n+1) * (a+t) ↔ a ≤ (n+1) * t := by ring_nf; omega
      rw [e1, e2, Nat.add_sub_cancel_left]
      tauto
    · have : ¬ a * (n+2) ≤ (n+1) * s := by nlinarith
      simp [h.not_gt, this]
  have hφ : s.totient = ((Ioc 0 s).filter s.Coprime).card := by
    rw [← Nat.filter_coprime_Ico_eq_totient s 1, add_comm]
    rfl
  have h := sum_Ioc_consecutive (fun a => if s.Coprime a then (1:ℝ) else 0) (Nat.zero_le _) hAB
  rw [cnt _ _ hs, cnt _ _ hs] at h
  rw [hr, hφ, card_filter, card_filter]
  push_cast
  rw [eq_sub_of_add_eq' h, cnt _ _ hs, ← sum_sub_distrib, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 2 fun d hd => ?_).trans_eq
    (by simp [mul_comm]))
  have hd0 := Nat.pos_of_mem_divisors hd
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mem_divisors hd
  have e : ∀ a b : ℕ, a * (d*t) / b / d = a * t / b := fun a b => by
    rw [Nat.div_right_comm, mul_left_comm, Nat.mul_div_cancel_left _ hd0]
  rw [e, e, Nat.mul_div_cancel_left _ hd0, ← mul_sub, mul_div_assoc, ← mul_sub, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast abs_moebius_le_one)).trans ?_
  have f : ∀ a b : ℕ, ((a / b : ℕ) : ℝ) ≤ a / b ∧ (a:ℝ) / b < (a / b : ℕ) + 1 := fun a b => by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have f1 := f ((n+1)*t) (n+2)
  have f2 := f (n*t) (n+1)
  push_cast at f1 f2
  have k : (t:ℝ) / ((n+1) * (n+2)) = (n+1) * t / (n+2) - n * t / (n+1) := by field_simp; ring
  rw [k, abs_le]
  constructor <;> linarith [f1.1, f1.2, f2.1, f2.2]

lemma ioc_range (g : ℕ → ℕ) (j : ℕ) :
    ∑ d ∈ Ioc 0 (j+1), g d = g 1 + ∑ i ∈ range j, g (i+2) := by
  induction j <;> simp [sum_Ioc_succ_top, sum_range_succ, *, add_assoc]

lemma key (J N : ℕ) (h : J ≤ N) : 2 * ∑ d ∈ Ioc 0 N, d.totient * (J / d) = J * (J+1) := by
  rw [← sum_subset (Ioc_subset_Ioc_right h) fun d hd hn => by
    rw [Nat.div_eq_of_lt (by simp at hd hn; omega), mul_zero]]
  have e : ∑ m ∈ Ioc 0 J, m = ∑ d ∈ Ioc 0 J, d.totient * (J / d) :=
    (sum_congr rfl fun m _ => m.sum_totient.symm.trans
      (coe_mul_zeta_apply (f := ⟨_, Nat.totient_zero⟩)).symm).trans (sum_Ioc_mul_zeta_eq_sum _ J)
  rw [← e]
  clear e h
  induction J with
  | zero => rfl
  | succ J ih => rw [sum_Ioc_succ_top J.zero_le, mul_add, ih]; ring

lemma totC (J : ℕ) : J * J ≤ 4 * ∑ d ∈ Ioc 0 J, d.totient := by
  have h1 : ∑ d ∈ Ioc 0 J, d.totient * (J / d) ≤
      ∑ d ∈ Ioc 0 J, (d.totient + 2 * (d.totient * (J / 2 / d))) := sum_le_sum fun d _ =>
    (Nat.mul_le_mul_left _ (show J / d ≤ 2 * (J / d / 2) + 1 by omega)).trans_eq
      (by rw [Nat.div_right_comm]; ring)
  rw [sum_add_distrib, ← mul_sum] at h1
  have := key J J le_rfl
  have := key (J/2) J (Nat.div_le_self _ _)
  have := Nat.div_mul_le_self J 2
  nlinarith [Nat.mul_le_mul this this]

lemma cum_ge (m : ℕ) : m ≤ cumulative m := by
  simpa [cumulative] using card_nsmul_le_sum (range m) (fun i => (i+2).totient) 1
    fun i _ => Nat.totient_pos.2 (by omega)

lemma comp_tendsto : Tendsto completed atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (cumulative b)).mono fun _ hk =>
    Nat.le_findGreatest ((cum_ge b).trans hk) hk

lemma lim (n : ℕ) : Tendsto (fun k => (prefixCount n k : ℝ) / cumulative (completed k)) atTop
    (𝓝 (1 / ((n+1) * (n+2)))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hg := ((tendsto_inv_atTop_nhds_zero_nat.cesaro.comp (tendsto_add_atTop_nat 2)).const_mul
    32).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 16)
  rw [mul_zero, mul_zero, add_zero] at hg
  refine squeeze_zero_norm' ?_ (hg.comp comp_tendsto)
  filter_upwards [comp_tendsto.eventually_ge_atTop 2] with k hk
  obtain ⟨p, hp, hp2⟩ : ∃ p, prefixCount n k = (∑ i ∈ range (completed k), rowCount n (i+2)) + p ∧
      p ≤ completed k + 2 := ⟨_, rfl, (List.length_filter_le _ _).trans
    ((List.length_take_le' _ _).trans ((length_sort _).trans_le
      ((card_filter_le _ _).trans_eq (card_range _))))⟩
  have hl := totC (completed k + 1)
  rw [ioc_range, Nat.totient_one] at hl
  change _ ≤ 4 * (1 + cumulative (completed k)) at hl
  simp only [Function.comp_apply]
  generalize completed k = j at *
  have hR : |∑ i ∈ range j, (rowCount n (i+2) : ℝ) - cumulative j / ((n+1) * (n+2))| ≤
      2 * ∑ i ∈ range j, ((i+2).divisors.card : ℝ) := by
    rw [cumulative, Nat.cast_sum, sum_div, ← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => row_bound n (i+2) (by omega))
  have hD : ∑ i ∈ range j, ((i+2).divisors.card : ℝ) ≤ (j+1) * ∑ i ∈ range (j+2), (i:ℝ)⁻¹ := by
    have h := sum_Ioc_sigma0_eq_sum_div (j+1)
    rw [ioc_range] at h
    simp only [sigma_zero_apply] at h
    have := (Nat.cast_le (α := ℝ)).2 ((Nat.le_add_left _ _).trans_eq h)
    rw [Nat.cast_sum, Nat.cast_sum] at this
    refine this.trans ((sum_le_sum fun d _ => Nat.cast_div_le).trans ?_)
    rw [mul_sum]
    push_cast [div_eq_mul_inv]
    exact sum_le_sum_of_subset_of_nonneg (fun a => by simp; omega) fun _ _ _ => by positivity
  have hH : ∑ i ∈ range (j+2), (i:ℝ)⁻¹ =
      (j+2) * (((j+2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (j+2), (i:ℝ)⁻¹) := by
    push_cast; field_simp
  rw [hH] at hD
  have hu : 0 ≤ ((j+2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (j+2), (i:ℝ)⁻¹ := by positivity
  generalize ((j+2 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (j+2), (i:ℝ)⁻¹ = u at *
  have hj : (2:ℝ) ≤ j := by exact_mod_cast hk
  have hF : ((j:ℝ)+1)^2 ≤ 8 * cumulative j := by
    have : ((j:ℝ)+1) * (j+1) ≤ 4 * (1 + cumulative j) := by exact_mod_cast hl
    nlinarith
  rw [hp, Real.norm_eq_abs]
  push_cast
  generalize (cumulative j : ℝ) = F at *
  generalize ∑ i ∈ range j, (rowCount n (i+2) : ℝ) = S at *
  have hc : (0:ℝ) < (n+1) * (n+2) := by positivity
  generalize ((n:ℝ)+1) * (n+2) = c at *
  have hF0 : 0 < F := by nlinarith
  rw [show (S + p) / F - 1 / c = (S - F/c + p) / F by field_simp; ring, abs_div, abs_of_pos hF0,
    div_le_iff₀ hF0]
  have := (abs_add_le (S - F/c) p).trans_eq (by rw [Nat.abs_cast])
  have : (p:ℝ) ≤ j+2 := by exact_mod_cast hp2
  have e : (4*u + 2*(1/((j:ℝ)+1))) * ((j:ℝ)+1)^2 = 4*u*((j:ℝ)+1)^2 + 2*((j:ℝ)+1) := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hF (show 0 ≤ 4*u + 2*(1/((j:ℝ)+1)) by positivity),
    mul_nonneg hu (show (0:ℝ) ≤ j * (j+1) by positivity)]

end P362791

open P362791 OMA.S_mo_362791 in
theorem OMA.solution : type_of% @OMA.S_mo_362791.main := by
  intro n
  rw [show 2 / (((n:ℝ)+1) * (n+2)) =
    1 / (((n:ℝ)+1) * (n+2)) / (1 / ((((0:ℕ):ℝ)+1) * (((0:ℕ):ℝ)+2))) by field_simp; norm_num]
  refine ((lim n).div (lim 0) (by norm_num)).congr' ?_
  filter_upwards [comp_tendsto.eventually_ge_atTop 1] with k hk
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 (by have := cum_ge (completed k); omega)) _ _
