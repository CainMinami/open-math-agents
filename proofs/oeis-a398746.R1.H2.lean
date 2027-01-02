import OMAReductions.R_oeis_a398746_R1

-- Credit: @sashaMSU
/-! An exponential barrier for the finite-time ruin probabilities.
The harmonic profile is r^(b+1) with r = (sqrt 5 - 1)/2. Replacing
r by 3/4 gives a strict supersolution with contraction factor 91/96. -/
open Filter Topology
open private ruin in OMA.R_oeis_a398746_R1.H2

namespace Ruin

private noncomputable def r := (Real.sqrt 5 - 1) / 2

private lemma cubic : r^3 = Real.sqrt 5 - 2 := by
  unfold r
  linear_combination ((Real.sqrt 5 - 3) / 8) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

private lemma error (t b : ℕ) :
    0 ≤ r^(b+1) - ruin t b ∧
    r^(b+1) - ruin t b ≤ (91/96:ℝ)^t * (3/4:ℝ)^(b+1) := by
  induction t generalizing b with
  | zero =>
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have pos := Real.sqrt_nonneg 5
    have hr : 0 ≤ r := by unfold r; nlinarith
    rw [ruin, sub_zero, pow_zero, one_mul]
    exact ⟨by positivity, pow_le_pow_left₀ hr (by unfold r; nlinarith) _⟩
  | succ t ih =>
    let down := if b = 0 then (1:ℝ) else ruin t (b-1)
    have d : 0 ≤ r^b-down ∧ r^b-down ≤ (91/96:ℝ)^t * (3/4:ℝ)^b := by
      cases b with
      | zero => simp [down]; positivity
      | succ k => simpa [down] using ih k
    have harmonic : r^(b+1) = (r^(b+2+1) + r^b) / 2 := by
      rw [Nat.add_assoc, pow_add, pow_add, cubic]
      unfold r
      ring
    have e : r^(b+1) - ruin (t+1) b =
        ((r^(b+2+1) - ruin t (b+2)) + (r^b-down)) / 2 := by
      rw [harmonic, ruin]
      unfold down
      ring
    rw [e]
    obtain ⟨u,v⟩ := ih (b+2)
    refine ⟨by linarith [d.1], ?_⟩
    apply le_trans (div_le_div_of_nonneg_right (add_le_add v d.2) (by norm_num : (0:ℝ) ≤ 2))
    simp only [pow_succ]
    exact le_of_eq (by ring)

end Ruin

open Ruin

theorem OMA.solution : OMA.R_oeis_a398746_R1.H2 := by
  change Tendsto (fun t => ruin t 2) atTop (𝓝 (Real.sqrt 5 - 2))
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 91/96) (by norm_num)).mul_const ((3/4:ℝ)^3)
  rw [zero_mul] at small
  have lim : Tendsto (fun t => r^3 - ruin t 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun t => (error t 2).1) (fun t => (error t 2).2)
  have h : Tendsto (fun t => r^3 - (r^3 - ruin t 2)) atTop (𝓝 (r^3 - 0)) :=
    tendsto_const_nhds.sub lim
  simpa only [sub_sub_cancel, sub_zero, cubic] using h

