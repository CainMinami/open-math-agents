import OMAReductions.R_oeis_a113191_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A fifth or higher power divisible by five is divisible by 3125.
The finite scan bounds the valuation by nine. For the remaining prime
exponents, test powers in four residue fields for exponent five and
one for exponent seven.
-/

namespace LucasDiffLarge

def obs (z m k : ℕ) : Bool := (z % m) ^ (k+1) % m != z % m

lemma obs_false (a p m k : ℕ) (hm : 0 < m)
    (h : ∀ x : Fin m, obs (x.val ^ p) m k = false) : obs (a ^ p) m k = false := by
  unfold obs
  rw [Nat.pow_mod a p m]
  exact h ⟨a % m, Nat.mod_lt _ hm⟩

def check (z : ℕ) : Bool :=
  z % 3125 != 0 ||
  (z % 9765625 != 0 && (obs z 491 98 || obs z 431 86 || obs z 271 54 || obs z 181 36) &&
    (z % 78125 != 0 || obs z 421 60))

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
  by_cases h8 : 10 ≤ p
  · have e8 : a ^ p % 9765625 = 0 := hpow 10 h8
    simp [e5, e8] at hc
  have cases : p = 5 ∨ p = 7 := by
    have hn : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
    have hne8 : p ≠ 8 := by rintro rfl; exact (by decide : ¬ Nat.Prime 8) hp
    have hne9 : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
    omega
  rcases cases with rfl | rfl
  · have h1 := obs_false a 5 491 98 (by decide) (by decide +kernel)
    have h2 := obs_false a 5 431 86 (by decide) (by decide +kernel)
    have h3 := obs_false a 5 271 54 (by decide) (by decide +kernel)
    have h0 := obs_false a 5 181 36 (by decide) (by decide +kernel)
    simp [e5, h1, h2, h3, h0] at hc
  · have e7 : a ^ 7 % 78125 = 0 := hpow 7 le_rfl
    have h4 := obs_false a 7 421 60 (by decide) (by decide +kernel)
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

def row (e u : ℕ) : Bool :=
  allPos (fun j => check (5 * Nat.fib u * Nat.fib (e * j))) (u / e)

def grid (d e : ℕ) : Bool :=
  allPos (fun i => row e (600 + d * i)) (600 / d)

lemma grid_spec {d e u v : ℕ} (hd : 0 < d) (he : 0 < e)
    (hg : grid d e = true) (hlo : 600 < u) (hu : u ≤ 1200) (hv : 0 < v)
    (hle : v ≤ u) (hdu : d ∣ u - 600) (hev : e ∣ v) :
    check (5 * Nat.fib u * Nat.fib v) = true := by
  obtain ⟨i, hi⟩ := hdu
  obtain ⟨j, rfl⟩ := hev
  have eq : 600 + d * i = u := by omega
  have hip : 0 < i := by
    by_contra! hh
    rw [show i = 0 by omega, mul_zero] at eq
    omega
  have hjp : 0 < j := Nat.pos_of_mul_pos_left hv
  have hiu : i ≤ 600 / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
  have hjv : j ≤ u / e := (Nat.le_div_iff_mul_le he).mpr (by rw [mul_comm]; exact hle)
  unfold grid at hg
  have hr : row e (600 + d * i) = true := allPos_spec hg hip hiu
  rw [eq] at hr
  unfold row at hr
  exact allPos_spec hr hjp hjv

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem cert : ((grid 25 2 && grid 1 50) && grid 5 10) = true := by decide +kernel

end LucasDiffLarge

open LucasDiffLarge

theorem OMA.solution : OMA.R_oeis_a113191_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v a p hlo hu hv hle hv2 _ hdiv hp h5 _
  apply sound _ _ _ ((dvd_mul_right 5 _).mul_right _) hp h5
  have h2 := hv2.two_dvd
  have hc := cert
  simp only [Bool.and_eq_true] at hc
  rcases hdiv with ⟨h, h'⟩ | h | h
  · exact grid_spec (by decide : 0 < 5) (by decide : 0 < 10) hc.2 hlo hu hv hle
      (by omega) (by omega)
  · exact grid_spec (by decide : 0 < 25) (by decide : 0 < 2) hc.1.1 hlo hu hv hle
      (by omega) h2
  · exact grid_spec (by decide : 0 < 1) (by decide : 0 < 50) hc.1.2 hlo hu hv hle
      (one_dvd _) (by omega)
