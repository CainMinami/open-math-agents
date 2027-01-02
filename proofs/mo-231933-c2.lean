import OMAStatements.S_mo_231933_c2
import Mathlib

namespace MO231933c2
open Filter Topology OMA.S_mo_231933_c2

lemma den_pos {m : ℕ} (hm : 2 ≤ m) : (0 : ℝ) < 4 * m * (m + 1) := by
  have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  positivity

lemma num_ne {m r s : ℕ} (h : InKac m r s) : ((m : ℤ) + 1) * r - m * s ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro h
  have : (m : ℤ) ∣ r := ⟨s - r, by linarith⟩
  have := Int.le_of_dvd (by omega) this
  omega

lemma nonneg {m r s : ℕ} (hm : 2 ≤ m) (h : InKac m r s) : 0 ≤ weight m r s := by
  refine div_nonneg ?_ (den_pos hm).le
  have h1 : (1 : ℤ) ≤ (((m : ℤ) + 1) * r - m * s) ^ 2 := by
    have := sq_pos_of_ne_zero (num_ne h)
    omega
  have : (1 : ℝ) ≤ (((m : ℝ) + 1) * r - m * s) ^ 2 := by exact_mod_cast h1
  linarith

lemma eq_iff {m r s r' s' : ℕ} (hm : 2 ≤ m) (h : InKac m r s) (h' : InKac m r' s') :
    weight m r s = weight m r' s' ↔
      (r' = r ∧ s' = s) ∨ (r' = m - r ∧ s' = m + 1 - s) := by
  have e : weight m r s = weight m r' s' ↔
      (((m : ℤ) + 1) * r - m * s) ^ 2 = (((m : ℤ) + 1) * r' - m * s') ^ 2 := by
    unfold weight
    rw [div_left_inj' (den_pos hm).ne', sub_left_inj]
    exact_mod_cast Iff.rfl
  rw [e, sq_eq_sq_iff_eq_or_eq_neg]
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  have hm0 : (m : ℤ) ≠ 0 := by omega
  refine or_congr ⟨fun h => ?_, ?_⟩ ⟨fun h => ?_, ?_⟩
  · have hd : (m : ℤ) ∣ r' - r := ⟨(s' - s) - (r' - r), by linarith⟩
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    have hr : (r' : ℤ) = r := by linarith
    rw [hr] at h
    have : (m : ℤ) * s' = m * s := by linarith
    have := mul_left_cancel₀ hm0 this
    omega
  · rintro ⟨rfl, rfl⟩; rfl
  · have hd : (m : ℤ) ∣ r' + r - m := ⟨(s' + s) - (r' + r) - 1, by linarith⟩
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    have hr : (r' : ℤ) = m - r := by linarith
    rw [hr] at h
    have : (m : ℤ) * s' = m * (m + 1 - s) := by linarith
    have := mul_left_cancel₀ hm0 this
    omega
  · rintro ⟨ha, hb⟩
    have ha' : (r' : ℤ) = m - r := by omega
    have hb' : (s' : ℤ) = m + 1 - s := by omega
    rw [ha', hb']; ring

lemma zero_iff {m r s : ℕ} (hm : 2 ≤ m) (h : InKac m r s) :
    weight m r s = 0 ↔ (r = 1 ∧ s = 1) ∨ (r = m - 1 ∧ s = m) := by
  have h11 : InKac m 1 1 := ⟨le_rfl, by omega, le_rfl, by omega⟩
  have h0 : weight m 1 1 = 0 := by simp [weight]
  rw [← h0, eq_comm, eq_iff hm h11 h, Nat.add_sub_cancel]

lemma lim_inv : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat

end MO231933c2

open Filter Topology OMA.S_mo_231933_c2 MO231933c2 in
theorem OMA.solution : type_of% @OMA.S_mo_231933_c2.main := by
  refine ⟨fun m r s hm h => nonneg hm h, fun m r s r' s' hm h h' => eq_iff hm h h',
    fun m r s hm h => zero_iff hm h, fun m hm => ?_, fun m hm => ⟨fun h => ?_, ?_⟩,
    fun r s => ?_, ?_⟩
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : (0 : ℝ) < (m : ℝ) * (m + 1) := by positivity
    unfold charge
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hp.ne']
    constructor
    · intro h
      have : (m : ℝ) = 2 := by nlinarith
      exact_mod_cast this
    · rintro rfl; norm_num
  · have h12 : InKac m 1 2 := ⟨le_rfl, by omega, by omega, hm⟩
    have := (zero_iff hm h12).1 (h 1 2 h12)
    omega
  · rintro rfl r s h
    rw [zero_iff le_rfl h]
    obtain ⟨h1, h2, h3, h4⟩ := h
    omega
  · have h1 : Tendsto (fun m : ℕ => (((r : ℝ) - s + r * (1 / (m : ℝ))) ^ 2 - (1 / (m : ℝ)) ^ 2) /
        (4 * (1 + 1 / (m : ℝ)))) atTop (𝓝 ((((r : ℝ) - s + r * 0) ^ 2 - 0 ^ 2) / (4 * (1 + 0)))) :=
      (((lim_inv.const_mul _).const_add _).pow 2 |>.sub (lim_inv.pow 2)).div
        ((lim_inv.const_add _).const_mul _) (by norm_num)
    have e : (((r : ℝ) - s + r * 0) ^ 2 - 0 ^ 2) / (4 * (1 + 0)) = (((r : ℝ) - s) / 2) ^ 2 := by ring
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    unfold weight
    field_simp
    ring
  · have h1 : Tendsto (fun m : ℕ => 1 - 6 * (1 / (m : ℝ) * (1 / ((m : ℝ) + 1)))) atTop
        (𝓝 (1 - 6 * (0 * 0))) :=
      ((lim_inv.mul tendsto_one_div_add_atTop_nhds_zero_nat).const_mul _).const_sub _
    norm_num at h1
    refine h1.congr fun m => ?_
    unfold charge
    rw [div_eq_mul_inv, mul_inv, mul_comm (m : ℝ)⁻¹]
