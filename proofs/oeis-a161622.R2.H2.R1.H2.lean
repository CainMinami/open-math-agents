import OMAReductions.R_oeis_a161622_R2_H2_R1
import Mathlib

open Finset Filter

private theorem sparse :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting ((n+2)^2) : ℝ) ≤ (n:ℝ)^2 / 2000 := by
  have grow : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10000, grow.eventually
    (eventually_ge_atTop (20000 * Real.log 4))] with n hn lg
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have base : 1 < (n:ℝ)+2 := by linarith
  have bd := Chebyshev.pi_le_log4_mul_div (x := ((n:ℝ)+2)^2) (by nlinarith)
  have fl : ⌊((n:ℝ)+2)^2⌋₊ = (n+2)^2 := by
    rw [show ((n:ℝ)+2)^2 = (((n+2)^2 : ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast]
  rw [fl, Real.sqrt_sq (by positivity)] at bd
  have ll : 20000 * Real.log 4 ≤ Real.log ((n:ℝ)+2) :=
    le_trans lg (Real.log_le_log (by linarith) (by linarith))
  have part : Real.log 4 * ((n:ℝ)+2)^2 / Real.log ((n:ℝ)+2) ≤ ((n:ℝ)+2)^2 / 20000 := by
    apply (div_le_iff₀ (Real.log_pos base)).mpr
    linarith only [mul_le_mul_of_nonneg_right ll (sq_nonneg ((n:ℝ)+2))]
  nlinarith

private theorem increment (i : ℕ) :
    Nat.primeCounting ((i+2)^2) - Nat.primeCounting (i^2) ≤ 4*i+4 := by
  change Nat.count Nat.Prime ((i+2)^2+1) - Nat.count Nat.Prime (i^2+1) ≤ 4*i+4
  rw [show (i+2)^2+1 = i^2+1 + (4*i+4) by ring, Nat.count_add]
  simpa using (Nat.count_le (p := fun k => Nat.Prime (i^2+1+k)) (n := 4*i+4))

theorem OMA.solution : OMA.R_oeis_a161622_R2_H2_R1.H2 := by
  let F := fun i : ℕ => (Nat.primeCounting (i^2) : ℝ)
  let D := fun i : ℕ => F (i+2) - F i
  have mono : Monotone F := by
    intro i j hij
    exact Nat.cast_le.mpr (Nat.monotone_primeCounting (by gcongr : i^2 ≤ j^2))
  have nn (i : ℕ) : 0 ≤ D i := sub_nonneg.mpr (mono (by omega : i ≤ i+2))
  have diff (i : ℕ) :
      ((Nat.primeCounting ((i+1)^2) - Nat.primeCounting (i^2) : ℕ) : ℝ) +
      ((Nat.primeCounting ((i+1+1)^2) - Nat.primeCounting ((i+1)^2) : ℕ) : ℝ) = D i := by
    have up (j : ℕ) := Nat.monotone_primeCounting (show j^2 ≤ (j+1)^2 by gcongr; omega)
    rw [Nat.cast_sub (up i), Nat.cast_sub (up (i+1))]
    change (F (i+1) - F i) + (F (i+2) - F (i+1)) = F (i+2) - F i
    ring
  unfold OMA.R_oeis_a161622_R2_H2_R1.H2
  filter_upwards [sparse, eventually_ge_atTop 1] with n hn pos
  simp_rw [diff]
  have full : ∑ i ∈ range (n+1), D i ≤ 2 * F (n+2) := by
    let G := fun j => F (j+1) + F j
    have telescope (i : ℕ) : D i = G (i+1) - G i := by
      change F (i+2) - F i = F (i+2) + F (i+1) - (F (i+1) + F i)
      ring
    simp_rw [telescope, sum_range_sub]
    have z : 0 ≤ G 0 := by unfold G F; positivity
    change F (n+2) + F (n+1) - G 0 ≤ _
    linarith [mono (by omega : n+1 ≤ n+2)]
  have mass : (∑ i ∈ range (n+1), D i ^ 2) ≤ 8 * (n:ℝ) * ∑ i ∈ range (n+1), D i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have le := mem_range_succ_iff.mp hi
    have l : D i ≤ 8 * (n:ℝ) := by
      have top : Nat.primeCounting ((i+2)^2) ≤ Nat.primeCounting (i^2) + 8*n := by
        have := increment i
        omega
      apply sub_le_iff_le_add.mpr
      rw [add_comm (8 * (n:ℝ)) (F i)]
      unfold F
      exact_mod_cast top
    rw [sq]
    exact mul_le_mul_of_nonneg_right l (nn i)
  have cap : F (n+2) ≤ (n:ℝ)^2 / 2000 := hn
  calc
    _ ≤ 84 * (8 * (n:ℝ) * (2 * ((n:ℝ)^2 / 2000))) := by
      apply mul_le_mul_of_nonneg_left (mass.trans _) (by norm_num)
      exact mul_le_mul_of_nonneg_left (full.trans (by gcongr)) (by positivity)
    _ ≤ _ := by linarith [show 0 ≤ (n:ℝ)^3 by positivity]
