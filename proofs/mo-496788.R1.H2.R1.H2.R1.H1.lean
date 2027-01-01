import OMAReductions.R_mo_496788_R1_H2_R1_H2_R1
import Mathlib

/-!
The same pair works throughout this interval. The prime 8501 divides
164511353 - 1 exactly once and does not divide 13367 - 1.
-/

namespace Totient41

def allPos (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => f (i+1) && allPos f i

lemma allPos_spec {f : ℕ → Bool} {n : ℕ} (h : allPos f n = true)
    {i : ℕ} (hi : 0 < i) (hle : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allPos, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hle with rfl | hl
    · exact h.1
    · exact ih h.2 (by omega)

def trial (q : ℕ) := allPos (fun i =>
  allPos (fun j => q % ((i - 1) * 115 + j + 1) != 0) 115) 115

lemma trial_prime {q : ℕ} (hq : 2 ≤ q) (hs : q < 13227 * 13227)
    (he : trial q = true) : Nat.Prime q := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hq, ?_⟩
  intro m hm hm' hd
  have ht : Nat.sqrt q < 13227 := Nat.sqrt_lt.mpr hs
  unfold trial at he
  have h1 := allPos_spec he (by omega : 0 < (m-2) / 115 + 1) (by omega)
  have h2 := allPos_spec h1 (by omega : 0 < (m-2) % 115 + 1) (by omega)
  rw [show ((m - 2) / 115 + 1 - 1) * 115 + ((m - 2) % 115 + 1) + 1 = m by omega,
    Nat.mod_eq_zero_of_dvd hd] at h2
  contradiction

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma value : (2 ^ 41 - 1 : ℕ).totient = 13366 * 164511352 := by
  have h : Nat.Prime 164511353 :=
    trial_prime (by decide) (by decide) (by decide +kernel)
  rw [show (2 ^ 41 - 1 : ℕ) = 13367 * 164511353 by decide,
    Nat.totient_mul (by decide +kernel), Nat.totient_prime h,
    Nat.totient_prime (by norm_num : Nat.Prime 13367)]

end Totient41

theorem OMA.solution : OMA.R_mo_496788_R1_H2_R1_H2_R1.H1 := by
  intro B _ hu _
  refine ⟨41, 8501, by norm_num, by omega, by norm_num, by decide, ?_⟩
  rw [Totient41.value]
  decide
