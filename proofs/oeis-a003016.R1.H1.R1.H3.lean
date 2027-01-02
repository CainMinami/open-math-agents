import OMAReductions.R_oeis_a003016_R1_H1_R1
import Mathlib

open Finset OMA.R_oeis_a003016_R1

private theorem logBoundD {x y k : ℝ} (hk : 0 < k) (hy : k ≤ y) (h : y ≤ x) :
    Real.log x - Real.log y ≤ (x-y)/k := by
  have hy0 := hk.trans_le hy
  have hx := hy0.trans_le h
  rw [← Real.log_div hx.ne' hy0.ne']
  calc
    _ ≤ x/y-1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = (x-y)/y := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr h) hk hy

private theorem logEstD : ∀ r k t m : ℕ, 0 < k → k ≤ m → 2*m ≤ t → t ≤ r →
    let e := ((r-t+(m-k):ℕ):ℝ) / k
    1/2 ≤ Real.log (r:ℝ) - Real.log (k:ℝ) ∧
    (Real.log (t:ℝ) - Real.log ((t:ℝ)-m)) -
      (Real.log (r:ℝ) - Real.log ((r:ℝ)-k)) ≤ e ∧
    (Real.log (r:ℝ) - Real.log (k:ℝ)) -
      (Real.log (t:ℝ) - Real.log (m:ℝ)) ≤ e := by
  intro r k t m hk hkm ht htr
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : (k:ℝ) ≤ m := by exact_mod_cast hkm
  have h2 : 2*(m:ℝ) ≤ t := by exact_mod_cast ht
  have h3 : (t:ℝ) ≤ r := by exact_mod_cast htr
  dsimp only
  rw [Nat.cast_add,Nat.cast_sub htr,Nat.cast_sub hkm]
  refine ⟨?_,?_,?_⟩
  · have hh := Real.log_le_log (show (0:ℝ) < 2*k by positivity)
      (show (2:ℝ)*k ≤ r by linarith)
    rw [Real.log_mul (by norm_num) hp.ne'] at hh
    linarith [Real.log_two_gt_d9]
  · have hh := logBoundD hp (show (k:ℝ) ≤ (t:ℝ)-(m:ℝ) by linarith)
      (show (t:ℝ)-m ≤ (r:ℝ)-k by linarith)
    have hh' := Real.log_le_log (show (0:ℝ) < t by linarith) h3
    rw [show (r:ℝ)-k-((t:ℝ)-m) = (r:ℝ)-t+((m:ℝ)-k) by ring] at hh
    linarith
  · rw [add_div]
    linarith [logBoundD hp (show (k:ℝ) ≤ t by linarith) h3,logBoundD hp le_rfl h1]

theorem OMA.solution : OMA.R_oeis_a003016_R1_H1_R1.H3 := logEstD
