import OMAReductions.R_oeis_a204814_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a204814_R1_H1_R1.H1 := by
  intro n hn hq
  refine ⟨2, 2 * n - 2, by decide, by omega, by omega, ?_, ?_⟩
  · intro x hx2 _
    dsimp only
    have hd1 : Nat.primeCounting (2 - 1) - Nat.primeCounting ((2 - 1) / 2) = 0 := by decide
    rw [hd1]
    obtain ⟨r, hr, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 2) (by omega)
    have hrx : r ≤ x := hle.trans (Nat.mul_div_le x 2)
    have hc1 : Nat.count Nat.Prime (x / 2 + 1) ≤ Nat.count Nat.Prime r :=
      Nat.count_monotone Nat.Prime (by omega)
    have hc2 : Nat.count Nat.Prime r < Nat.count Nat.Prime (r + 1) := by
      rw [Nat.count_succ, if_pos hr]
      omega
    have hc3 : Nat.count Nat.Prime (r + 1) ≤ Nat.count Nat.Prime (x + 1) :=
      Nat.count_monotone Nat.Prime (by omega)
    have hlt : Nat.primeCounting (x / 2) < Nat.primeCounting x :=
      lt_of_le_of_lt hc1 (lt_of_lt_of_le hc2 hc3)
    omega
  · simpa [show 2 * n - 2 - 1 = 2 * n - 3 by omega] using hq
