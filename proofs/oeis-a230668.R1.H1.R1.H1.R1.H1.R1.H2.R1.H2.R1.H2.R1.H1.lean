import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

def sieveIndex (j : ℕ) := 202065 + 180*j

def checked : ℕ → Bool
  | 0 => true
  | j+1 => decide (2 ^ (sieveIndex j - 1) % sieveIndex j ≠ 1) && checked j

lemma checked_lt {n : ℕ} (h : checked n = true) (j : ℕ) (hj : j < n) :
    2 ^ (sieveIndex j - 1) % sieveIndex j ≠ 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checked, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_eq_of_le (show j ≤ n by omega) with hl|rfl
    · exact ih h.2 hl
    · exact h.1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
lemma cert : checked 1122 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hmod _ _ hg
  have hj : m / 180 - 1122 < 1122 := by omega
  have hu := checked_lt cert _ hj
  rw [show sieveIndex (m / 180 - 1122) = m+2*1 by unfold sieveIndex; omega] at hu
  rcases hg 1 (by decide) with hp|hp
  · have hd : 3 ∣ m+2*1 := ⟨60*(m/180)+35, by omega⟩
    have := (Nat.dvd_prime hp).mp hd
    omega
  · exact hu hp.2

