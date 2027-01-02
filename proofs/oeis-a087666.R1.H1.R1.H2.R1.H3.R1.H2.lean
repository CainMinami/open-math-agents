import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Replace the large integer trajectory with bounded modular iteration. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro d n
  have he (i : ℕ) (hi : i < d) :
      (fun x : ℕ => x * (x / 3))^[i] n % 3 =
      (fun x : ℕ => x * (x / 3) % 3^d)^[i] n % 3 := by
    apply OMA.R_oeis_a087666_R1_H1_R1_H2_R1.gMod_iter_modEq
    · rw [← pow_succ]
      exact pow_dvd_pow _ hi
    · exact Nat.ModEq.rfl
  exact ⟨fun h i hi => by rw [← he i hi]; exact h i hi,
    fun h i hi => by rw [he i hi]; exact h i hi⟩
