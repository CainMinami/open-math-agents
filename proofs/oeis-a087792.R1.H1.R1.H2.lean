import OMAReductions.R_oeis_a087792_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a087792_R1_H1_R1.H2 := by
  intro f hf C hC h N
  by_cases hn : N = 0
  · have hz := h 0
    simpa [hn] using hz
  let t := Nat.sqrt N
  have hlow : t ^ 2 ≤ N := Nat.sqrt_le' N
  have hupp : N ≤ (t+1) ^ 2 := (Nat.lt_succ_sqrt' N).le
  have ha : (t:ℝ) ^ 2 ≤ N := by exact_mod_cast hlow
  have hb : (N:ℝ) ≤ ((t:ℝ)+1)^2 := by exact_mod_cast hupp
  have hm : (t:ℝ) ≤ Real.sqrt N := by
    simpa [Real.sqrt_sq (Nat.cast_nonneg t)] using Real.sqrt_le_sqrt ha
  have h1 : 1 ≤ Real.sqrt (N:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    simpa using Real.sqrt_le_sqrt hN
  have hf1 : (f (t^2) : ℝ) ≤ f N := by exact_mod_cast hf hlow
  have hf2 : (f N : ℝ) ≤ f ((t+1)^2) := by exact_mod_cast hf hupp
  have hl := (abs_le.mp (h t)).1
  have hu := (abs_le.mp (h (t+1))).2
  rw [Nat.cast_add, Nat.cast_one] at hu
  have hc1 := mul_le_mul_of_nonneg_left hm hC
  have hc2 := mul_le_mul_of_nonneg_left h1 hC
  apply abs_le.mpr
  constructor <;> linarith
