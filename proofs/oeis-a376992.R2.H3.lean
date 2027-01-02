import OMAReductions.R_oeis_a376992_R2
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_oeis_a376992_R2.H3 := by
  intro P windows b
  have pow : Tendsto (fun n : ℕ => (10:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have bounds (c : ℝ) (hc : 1 < c) (hc' : c < 10) :
      ∀ᶠ n : ℕ in atTop, 1 ≤ (b (n+1):ℝ) / 10^n ∧ (b (n+1):ℝ) / 10^n ≤ c := by
    filter_upwards [pow.eventually (windows c hc)] with n hn
    obtain ⟨p,hp,lo,hi⟩ := hn
    have pos : 0 < (10:ℝ)^n := by positivity
    have lower : 10^n < p := by exact_mod_cast lo
    have upper : p < 10^(n+1) := by
      have t : (p:ℝ) < (10:ℝ)^(n+1) := by
        rw [pow_succ']
        exact hi.trans_lt (mul_lt_mul_of_pos_right hc' pos)
      exact_mod_cast t
    have digit : (Nat.digits 10 p).length = n+1 := by
      rw [Nat.length_digits _ _ (by decide) (by omega),
        Nat.log_eq_of_pow_le_of_lt_pow lower.le upper]
    let S := {q : ℕ | P q ∧ (Nat.digits 10 q).length = n+1}
    have mem : p ∈ S := ⟨hp,digit⟩
    have ds : (Nat.digits 10 (b (n+1))).length = n+1 :=
      (Nat.sInf_mem (show S.Nonempty from ⟨p,mem⟩)).2
    have nz : b (n+1) ≠ 0 := by
      intro e
      simp [e] at ds
    have bd := Nat.base_pow_length_digits_le 10 _ (by decide) nz
    rw [ds,pow_succ'] at bd
    constructor
    · rw [le_div_iff₀ pos,one_mul]
      exact_mod_cast (show 10^n ≤ b (n+1) by omega)
    · rw [div_le_iff₀ pos]
      exact (Nat.cast_le.mpr (show b (n+1) ≤ p from Nat.sInf_le mem)).trans hi
  have h : Tendsto (fun n : ℕ => (b (n+1) : ℝ) / 10^n) atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨fun x hx => ?_,fun y hy => ?_⟩
    · filter_upwards [bounds 2 (by norm_num) (by norm_num)] with n hn
      exact hx.trans_le hn.1
    · obtain ⟨c,lc,uc⟩ := exists_between (lt_min hy (by norm_num : (1:ℝ)<10))
      filter_upwards [bounds c lc (lt_min_iff.mp uc).2] with n hn
      exact hn.2.trans_lt (lt_min_iff.mp uc).1
  have shift := (tendsto_add_atTop_iff_nat 1).mpr h
  have lim := (shift.div h (by norm_num)).mul_const 10
  rw [one_div,inv_one,one_mul] at lim
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply lim.congr'
  filter_upwards with n
  rw [Pi.div_apply,div_div_div_comm,pow_succ',mul_div_cancel_right₀ _ (by positivity : (10:ℝ)^n ≠ 0),
    div_mul_cancel₀ _ (by norm_num)]
