import OMAReductions.R_oeis_a355702_R2
import Mathlib

open Real Filter

theorem OMA.solution : OMA.R_oeis_a355702_R2.H3 := by
  intro d m hd
  let K := 8*(d:ℝ)*((m:ℝ)+1)
  have hK : 0 < K := by unfold K; positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have hl : ∀ᶠ N : ℕ in atTop, K*K+12*d ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hl,eventually_ge_atTop (2*d)] with N hn hp
  let t := N/d
  have ht : 2 ≤ t := (Nat.le_div_iff_mul_le hd).mpr hp
  have hN : 1 ≤ N := by omega
  have ht' : t ≤ N := Nat.div_le_self _ _
  have he : (N:ℝ) ≤ (d:ℝ)*t+d := by
    exact_mod_cast (show N ≤ d*t+d by
      have hu := Nat.mod_add_div N d
      have hv := Nat.mod_lt N hd
      unfold t
      omega)
  have ht₀ : 1 < (t:ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hN₀ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hπ := (div_le_iff₀ (log_pos ht₀)).mp (Chebyshev.pi_ge t)
  have hl₁ : log ((t:ℝ)+1) ≤ log N + 1 := by
    have ha : (t:ℝ) ≤ N := by exact_mod_cast ht'
    have h := log_le_log (show 0 < (t:ℝ)+1 by positivity)
      (show (t:ℝ)+1 ≤ 2*N by linarith)
    rw [log_mul (by norm_num) (by positivity)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl₂ := mul_le_mul_of_nonneg_left
    (log_le_log (show (0:ℝ) < t by positivity) (show (t:ℝ) ≤ N by exact_mod_cast ht'))
    (show (0:ℝ) ≤ t.primeCounting by positivity)
  have hl₃ := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
    (show (0:ℝ) ≤ t by positivity)
  have hq : (t:ℝ)/2 - log N - 1 ≤ (t.primeCounting:ℝ)*log N := by
    linarith
  have hq' := mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ 8*d by positivity)
  have hsmall : K*log N ≤ (N:ℝ) + K*K := by
    have h := log_le_sub_one_of_pos (show 0 < (N:ℝ)/K by positivity)
    rw [log_div (by positivity) hK.ne'] at h
    have h' := (le_div_iff₀ hK).mp (show log N - log K + 1 ≤ (N:ℝ)/K by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hK) hK.le]
  change (N:ℝ) ≤ 8*d*(((t.primeCounting:ℝ)-m)*log N)
  unfold K at hsmall hn
  linarith only [hn,he,hq',hsmall,hN₀]

