import OMAStatements.S_oeis_a111943_c2
import Mathlib

namespace PfA111943
open OMA.S_oeis_a111943_c2 Filter

theorem next_nth (p q : ℕ) (hp : p.Prime) (h : IsNextPrime p q) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p ∧ Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  have h1 := Nat.nth_count hp
  refine ⟨h1, le_antisymm ?_ ?_⟩
  · by_contra hlt
    push Not at hlt
    have := Nat.le_nth_of_lt_nth_succ hlt h.1.1
    rw [h1] at this
    exact absurd h.1.2 (not_lt.2 this)
  · refine h.2 ⟨Nat.prime_nth_prime _, ?_⟩
    have := (Nat.nth_lt_nth Nat.infinite_setOf_prime).2 (Nat.lt_succ_self (Nat.count Nat.Prime p))
    rwa [h1] at this

noncomputable def d (p : ℕ) : ℝ := Real.log p ^ 2 / (p * Real.log 2 - Real.log (p+1))

theorem lim : Tendsto (fun p : ℕ => (p:ℝ) * (d p + d p ^ 2) / Real.log p ^ 2) atTop (nhds (1 / Real.log 2)) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a1 : Tendsto (fun p : ℕ => Real.log (p+1) / (p:ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun p : ℕ => Real.log ((p+1:ℕ):ℝ) / ((p+1:ℕ):ℝ)) atTop (nhds 0) :=
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun p : ℕ => 1 + 1/(p:ℝ)) atTop (nhds (1+0)) := tendsto_one_div_atTop_nhds_zero_nat.const_add 1
    have := h1.mul h2
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    have : (0:ℝ) < p := by exact_mod_cast hp
    push_cast; field_simp
  have a2 : Tendsto (fun p : ℕ => Real.log p ^ 2 / (p:ℝ)) atTop (nhds 0) := by
    have := (isLittleO_log_rpow_rpow_atTop (r := 2) (s := 1) one_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    refine this.congr fun p => ?_
    simp [Function.comp]
  have a3 : Tendsto (fun p : ℕ => 1 / (Real.log 2 - Real.log (p+1) / (p:ℝ))) atTop (nhds (1/(Real.log 2 - 0))) :=
    tendsto_const_nhds.div (a1.const_sub _) (by simpa using l2.ne')
  rw [sub_zero] at a3
  have a4 := a3.mul ((a2.mul a3).const_add 1)
  rw [zero_mul, add_zero, mul_one] at a4
  refine a4.congr' ?_
  have a5 : ∀ᶠ p : ℕ in atTop, Real.log (p+1) / (p:ℝ) < Real.log 2 := a1.eventually_lt_const l2
  filter_upwards [a5, eventually_ge_atTop 2] with p h1 h2
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast h2
  have hp : (0:ℝ) < p := by linarith
  have hl : 0 < Real.log p := Real.log_pos (by linarith)
  have hE : (p:ℝ) * Real.log 2 - Real.log (p+1) = p * (Real.log 2 - Real.log (p+1) / (p:ℝ)) := by field_simp
  unfold d
  rw [hE]
  have : 0 < Real.log 2 - Real.log (p+1) / (p:ℝ) := by linarith
  generalize Real.log 2 - Real.log (p+1) / (p:ℝ) = E at *
  field_simp

theorem dlim : ∀ᶠ p : ℕ in atTop, d p ≤ 1 ∧ 0 < (p:ℝ) * Real.log 2 - Real.log (p+1) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := lim.eventually_lt_const (show 1/Real.log 2 < 1/Real.log 2 + 1 by linarith)
  have hsq : ∀ᶠ p : ℕ in atTop, Real.log p ^ 2 ≤ Real.log 2 / 2 * p := by
    have := (isLittleO_log_rpow_rpow_atTop (r := 2) (s := 1) one_pos).bound (c := Real.log 2/2) (by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this] with p hp
    simpa [abs_of_nonneg (sq_nonneg (Real.log (p:ℝ)))] using hp
  have h3 : ∀ᶠ p : ℕ in atTop, 2 ≤ Real.log p :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have h4 : ∀ᶠ p : ℕ in atTop, 2 * Real.log p ^ 2 ≤ Real.log 2 / 2 * p := by
    have := (isLittleO_log_rpow_rpow_atTop (r := 2) (s := 1) one_pos).bound (c := Real.log 2/4) (by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this] with p hp
    have : Real.log p ^ 2 ≤ Real.log 2 / 4 * p := by
      simpa [abs_of_nonneg (sq_nonneg (Real.log (p:ℝ)))] using hp
    linarith
  filter_upwards [h3, h4, eventually_ge_atTop 2] with p h3 h4 h2
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast h2
  have a2 : Real.log ((p:ℝ)+1) ≤ 2 * Real.log p := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    norm_num; nlinarith
  have a3 : Real.log p ^ 2 + Real.log ((p:ℝ)+1) ≤ p * Real.log 2 := by nlinarith
  have hpos : 0 < (p:ℝ) * Real.log 2 - Real.log (p+1) := by nlinarith
  exact ⟨by unfold d; rw [div_le_one hpos]; linarith, hpos⟩

theorem main' (F : Firoozbakht) :
    ∃ P : ℕ, ∀ p q : ℕ, P ≤ p → p.Prime → IsNextPrime p q → ratio p q < 3 / 2 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 1 / Real.log 2 < 3/2 := by
    rw [div_lt_iff₀ l2]; have := Real.log_two_gt_d9; linarith
  obtain ⟨P, hP⟩ := eventually_atTop.1 ((lim.eventually_lt_const hc).and dlim)
  refine ⟨P, fun p q hPp hp hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hP p hPp
  obtain ⟨e1, e2⟩ := next_nth p q hp hq
  set c := Nat.count Nat.Prime p with hcdef
  have f := F (c+1) (by omega)
  rw [Nat.add_sub_cancel, e1, e2] at f
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hq0 : (0:ℝ) < q := by have := hq.1.2; have : (p:ℝ) < q := by exact_mod_cast this
                             linarith
  have hL : 0 < Real.log p := Real.log_pos (by linarith)
  have f1 := Real.log_lt_log (Real.rpow_pos_of_pos hq0 _) f
  rw [Real.log_rpow hq0, Real.log_rpow hp0] at f1
  have hpi : (Nat.primeCounting p : ℝ) = c + 1 := by
    have : Nat.primeCounting p = c + 1 := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_succ, if_pos hp]
    exact_mod_cast this
  have f2 := Chebyshev.pi_ge p
  rw [hpi, div_le_iff₀ hL] at f2
  push_cast at f1
  have hc0 : (0:ℝ) < (c:ℝ) + 1 := by positivity
  have f3 : (Real.log q - Real.log p) * (c+1) < Real.log p := by
    have : (1 / ((c:ℝ)+1+1) * Real.log q) * ((c+1+1)*(c+1)) < (1/((c:ℝ)+1) * Real.log p) * ((c+1+1)*(c+1)) := by gcongr
    have a : (1 / ((c:ℝ)+1+1) * Real.log q) * ((c+1+1)*(c+1)) = Real.log q * (c+1) := by field_simp
    have b : (1/((c:ℝ)+1) * Real.log p) * ((c+1+1)*(c+1)) = Real.log p * (c+1+1) := by field_simp
    rw [a, b] at this; linarith
  have hqp : 0 < Real.log q - Real.log p := by
    have : (p:ℝ) < q := by exact_mod_cast hq.1.2
    have := Real.log_lt_log hp0 this; linarith
  have f4 : Real.log q - Real.log p < d p := by
    unfold d
    rw [lt_div_iff₀ h3]
    calc _ ≤ (Real.log q - Real.log p) * ((c+1) * Real.log p) := by gcongr
      _ = ((Real.log q - Real.log p) * (c+1)) * Real.log p := by ring
      _ < Real.log p * Real.log p := by gcongr
      _ = _ := by ring
  have hd0 : 0 < d p := hqp.trans f4
  have f5 : (q:ℝ) < p * (1 + d p + d p ^ 2) := by
    have g1 : (q:ℝ) = p * Real.exp (Real.log q - Real.log p) := by
      rw [Real.exp_sub, Real.exp_log hq0, Real.exp_log hp0]; field_simp
    have g2 : Real.exp (Real.log q - Real.log p) < Real.exp (d p) := Real.exp_lt_exp.2 f4
    have g3 : Real.exp (d p) ≤ 1 + d p + d p ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := d p) (by rw [abs_of_pos hd0]; exact h2)
      have := (abs_le.1 this).2; linarith
    rw [g1]; exact mul_lt_mul_of_pos_left (g2.trans_le g3) hp0
  unfold ratio
  refine lt_of_le_of_lt ?_ h1
  gcongr
  linarith

end PfA111943

theorem OMA.solution : type_of% @OMA.S_oeis_a111943_c2.main := PfA111943.main'
