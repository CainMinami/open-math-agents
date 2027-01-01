import OMAReductions.R_oeis_a113191_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
A fifth or higher power divisible by five is divisible by 3125.
The finite scan bounds the valuation by seven. For the remaining prime
exponents, test powers in three residue fields for exponent five and
one for exponent seven.
-/

namespace LucasDiff

def obs (z m k : ℕ) : Bool := (z % m) ^ (k+1) % m != z % m

lemma obs_false (a p m k : ℕ) (hm : 0 < m)
    (h : ∀ x : Fin m, obs (x.val ^ p) m k = false) : obs (a ^ p) m k = false := by
  unfold obs
  rw [Nat.pow_mod a p m]
  exact h ⟨a % m, Nat.mod_lt _ hm⟩

def check (z : ℕ) : Bool :=
  z % 3125 != 0 ||
  (z % 390625 != 0 && (obs z 521 104 || obs z 311 62 || obs z 41 8) &&
    (z % 78125 != 0 || obs z 29 4))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma sound (z a p : ℕ) (hd : 5 ∣ z) (hp : p.Prime) (h5 : 5 ≤ p)
    (hc : check z = true) : z ≠ a ^ p := by
  rintro rfl
  have ha : 5 ∣ a := (by decide : Nat.Prime 5).dvd_of_dvd_pow hd
  have hpow (k : ℕ) (hk : k ≤ p) : a ^ p % (5 ^ k) = 0 :=
    Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd ha k).trans (pow_dvd_pow a hk))
  have e5 : a ^ p % 3125 = 0 := hpow 5 h5
  unfold check at hc
  by_cases h8 : 8 ≤ p
  · have e8 : a ^ p % 390625 = 0 := hpow 8 h8
    simp [e5, e8] at hc
  have cases : p = 5 ∨ p = 7 := by
    have hn : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
    omega
  rcases cases with rfl | rfl
  · have h1 := obs_false a 5 521 104 (by decide) (by decide +kernel)
    have h2 := obs_false a 5 311 62 (by decide) (by decide +kernel)
    have h3 := obs_false a 5 41 8 (by decide) (by decide +kernel)
    simp [e5, h1, h2, h3] at hc
  · have e7 : a ^ 7 % 78125 = 0 := hpow 7 le_rfl
    have h4 := obs_false a 7 29 4 (by decide) (by decide +kernel)
    simp [e5, e7, h4] at hc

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

def row (u : ℕ) : Bool := allPos (fun v => check (5 * Nat.fib u * Nat.fib v)) u

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem cert : allPos row 300 = true := by decide +kernel

theorem band (u v a p : ℕ) (hu : u ≤ 300) (hv : 0 < v) (hle : v ≤ u)
    (hp : p.Prime) (h5 : 5 ≤ p) : 5 * Nat.fib u * Nat.fib v ≠ a ^ p := by
  have hu' : 0 < u := hv.trans_le hle
  have hr := allPos_spec cert hu' hu
  unfold row at hr
  have hc := allPos_spec hr hv hle
  exact sound _ _ _ ((dvd_mul_right 5 _).mul_right _) hp h5 hc

end LucasDiff

theorem OMA.solution : OMA.R_oeis_a113191_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro u v a p _ hu _ hv hle _ _ _ hp h5 _
  exact LucasDiff.band u v a p hu hv hle hp h5
