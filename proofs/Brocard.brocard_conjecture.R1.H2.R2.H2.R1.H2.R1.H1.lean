import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R2_H2_R1_H2_R1
import Mathlib
-- Credit: @jmillertasirio

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro x lo hi odd
  have key : ∀ i < 166, ∃ d < 200,
      let x := 335 + 2 * i
      x * (x + 1) + d < (x + 1) ^ 2 ∧ (x * (x + 1) + d).Coprime (665).factorial := by
    decide +kernel
  obtain ⟨d, -, h, c⟩ := key ((x - 335) / 2) (by omega)
  rw [show 335 + 2 * ((x - 335) / 2) = x by omega] at h c
  have : 335 * 336 ≤ x * (x + 1) := Nat.mul_le_mul (by omega) (by omega)
  have m := (Nat.coprime_factorial_iff (by omega)).1 c
  have dv : ∀ q, 2 ≤ q → q ≤ 665 → ¬ q ∣ x * (x + 1) + d := fun q a b e => by
    have := Nat.minFac_le_of_dvd a e
    omega
  have := dv 2 le_rfl (by omega)
  have := dv 3 (by omega) (by omega)
  refine ⟨x * (x + 1) + d, ?_, h, by omega, fun q _ a b => dv q (by omega) (by omega)⟩
  have : d ≠ 0 := by
    rintro rfl
    exact dv x (by omega) (by omega) (Dvd.intro _ rfl)
  omega
