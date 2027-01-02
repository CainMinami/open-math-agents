import OMAReductions.R_oeis_a302334_R2_H1_R1
import Mathlib
namespace Model302

open Real Set

private noncomputable def F (x : ℝ) := x * (log x + log (log x) - 3/4)
private noncomputable def D (x : ℝ) := log x + log (log x) + 1/4 + 1 / log x
private noncomputable def B (x : ℝ) := (1 + 1 / log x - 1 / (log x)^2) / x

private theorem logmin {x : ℝ} (h : 20 ≤ x) : 1 ≤ log x := by
  rw [le_log_iff_exp_le (by linarith : 0 < x)]
  linarith [exp_one_lt_d9]

private theorem dF {x : ℝ} (h : 20 ≤ x) : HasDerivAt F (D x) x := by
  have h1 : x ≠ 0 := by linarith
  have h2 : log x ≠ 0 := by linarith [logmin h]
  have hl := hasDerivAt_log h1
  unfold F D
  convert (hasDerivAt_id' x).mul ((hl.add (hl.log h2)).sub_const (3/4)) using 1
  all_goals first | rfl | (simp only [Pi.add_apply]; field_simp; ring)

private theorem dD {x : ℝ} (h : 20 ≤ x) : HasDerivAt D (B x) x := by
  have h1 : x ≠ 0 := by linarith
  have h2 : log x ≠ 0 := by linarith [logmin h]
  have hl := hasDerivAt_log h1
  unfold D B
  convert ((hl.add (hl.log h2)).add_const (1/4)).add ((hasDerivAt_const x (1:ℝ)).div hl h2) using 1
  all_goals first | rfl | (field_simp; ring)

private theorem unitDiff {x : ℝ} (h : 20 ≤ x) (f d : ℝ → ℝ)
    (df : ∀ u, 20 ≤ u → HasDerivAt f (d u) u) :
    ∃ c : ℝ, x < c ∧ c < x+1 ∧ d c = f (x+1) - f x := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f d (show x < x+1 by linarith)
    (fun u hu => (df u (h.trans hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => df u (h.trans hu.1.le))
  rw [add_sub_cancel_left,div_one] at he
  exact ⟨c,hc.1,hc.2,he⟩

private theorem bend {x : ℝ} (h : 20 ≤ x) : |F (x+2) - 2*F (x+1) + F x| ≤ 1/10 := by
  have hd (u : ℝ) (hu : 20 ≤ u) :
      HasDerivAt (fun t => F (t+1) - F t) (D (u+1) - D u) u := by
    have hm := (dF (show 20 ≤ u+1 by linarith)).comp u ((hasDerivAt_id' u).add_const 1)
    rw [mul_one] at hm
    exact hm.sub (dF hu)
  obtain ⟨c,hc,_,hc'⟩ := unitDiff h _ (fun t => D (t+1) - D t) hd
  obtain ⟨z,hz,_,hz'⟩ := unitDiff (h.trans hc.le) D B (fun _ => dD)
  have hz0 : 20 ≤ z := by linarith
  have hl := logmin hz0
  have hp : 0 < log z := by linarith
  have hu : 1 / log z ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hl
  have hv := one_div_le_one_div_of_le hp (show log z ≤ (log z)^2 by nlinarith)
  have hb : |B z| ≤ 1/10 := by
    have hx : 0 < z := by linarith
    rw [B,abs_le,le_div_iff₀ hx,div_le_iff₀ hx]
    constructor <;> linarith [show 0 ≤ 1 / (log z)^2 by positivity]
  change _ = F (x+1+1) - F (x+1) - (F (x+1) - F x) at hc'
  rw [show x+1+1 = x+2 by ring] at hc'
  rw [show F (x+2) - 2*F (x+1) + F x = B z by linarith]
  exact hb

private theorem bounds {x : ℝ} (hx : 20 ≤ x) (hy : x ≤ 21) :
    log x + log (log x) ∈ Icc (1:ℝ) 7 := by
  have hl := logmin hx
  have hh : log x ≤ 4 := by
    rw [log_le_iff_le_exp (by linarith : 0 < x)]
    rw [show (4:ℝ) = (4:ℕ)* (1:ℝ) by norm_num, exp_nat_mul]
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2)
      (show (5:ℝ)/2 ≤ exp 1 by linarith [exp_one_gt_d9]) 4
    linarith
  exact ⟨by linarith [log_nonneg hl],by linarith [log_le_sub_one_of_pos (by linarith : 0 < log x)]⟩

private theorem base : F 20 ∈ Icc (0:ℝ) 140 ∧ F 21 - F 20 ∈ Icc (0:ℝ) 8 := by
  refine ⟨?_,?_⟩
  · obtain ⟨h1,h2⟩ := bounds (x:=20) le_rfl (by norm_num)
    unfold F
    constructor <;> linarith
  · obtain ⟨c,hc,hc',he⟩ := unitDiff (x:=20) le_rfl F D (fun _ => dF)
    rw [show (20:ℝ)+1 = 21 by norm_num] at he
    rw [←he, D]
    obtain ⟨h1,h2⟩ := bounds hc.le (by linarith)
    have hl := logmin hc.le
    have hu : 1 / log c ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      rw [le_log_iff_exp_le (by linarith : 0 < c)]
      rw [show (2:ℝ) = (2:ℕ)* (1:ℝ) by norm_num, exp_nat_mul]
      nlinarith [exp_pos 1, exp_one_lt_d9]
    have hp : 0 < log c := by linarith
    constructor <;> linarith [show 0 < 1/log c by positivity]

end Model302

theorem OMA.solution : OMA.R_oeis_a302334_R2_H1_R1.H1 := by
  exact ⟨fun _ => Model302.bend, Model302.base⟩

