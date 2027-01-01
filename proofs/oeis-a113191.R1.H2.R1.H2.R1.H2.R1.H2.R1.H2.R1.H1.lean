import OMAReductions.R_oeis_a113191_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A fifth or higher power divisible by five is divisible by 3125.
The finite scan bounds the valuation by nine. For the remaining prime
exponents, test powers in five residue fields for exponent five and
two for exponent seven.
-/

namespace LucasDiff2400

def obs (z m k : ℕ) : Bool := (z % m) ^ (k+1) % m != z % m

lemma obs_false (a p m k : ℕ) (hm : 0 < m)
    (h : ∀ x : Fin m, obs (x.val ^ p) m k = false) : obs (a ^ p) m k = false := by
  unfold obs
  rw [Nat.pow_mod a p m]
  exact h ⟨a % m, Nat.mod_lt _ hm⟩

def check (z : ℕ) : Bool :=
  z % 3125 != 0 ||
  (z % 9765625 != 0 && (obs z 491 98 || obs z 211 42 || obs z 131 26 || obs z 331 66 || obs z 421 84) &&
    (z % 78125 != 0 || obs z 421 60 || obs z 127 18))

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
    have h2 := obs_false a 5 211 42 (by decide) (by decide +kernel)
    have h3 := obs_false a 5 131 26 (by decide) (by decide +kernel)
    have h0 := obs_false a 5 331 66 (by decide) (by decide +kernel)
    have h6 := obs_false a 5 421 84 (by decide) (by decide +kernel)
    simp [e5, h1, h2, h3, h0, h6] at hc
  · have e7 : a ^ 7 % 78125 = 0 := hpow 7 le_rfl
    have h4 := obs_false a 7 421 60 (by decide) (by decide +kernel)
    have h7 := obs_false a 7 127 18 (by decide) (by decide +kernel)
    simp [e5, e7, h4, h7] at hc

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
  allPos (fun j => check (5 * Nat.fastFib u * Nat.fastFib (e * j))) (u / e)

def grid (d e : ℕ) : Bool :=
  allPos (fun i => row e (1200 + d * i)) (1200 / d)

lemma grid_spec {d e u v : ℕ} (hd : 0 < d) (he : 0 < e)
    (hg : grid d e = true) (hlo : 1200 < u) (hu : u ≤ 2400) (hv : 0 < v)
    (hle : v ≤ u) (hdu : d ∣ u - 1200) (hev : e ∣ v) :
    check (5 * Nat.fib u * Nat.fib v) = true := by
  obtain ⟨i, hi⟩ := hdu
  obtain ⟨j, rfl⟩ := hev
  have eq : 1200 + d * i = u := by omega
  have hip : 0 < i := by
    by_contra! hh
    rw [show i = 0 by omega, mul_zero] at eq
    omega
  have hjp : 0 < j := Nat.pos_of_mul_pos_left hv
  have hiu : i ≤ 1200 / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
  have hjv : j ≤ u / e := (Nat.le_div_iff_mul_le he).mpr (by rw [mul_comm]; exact hle)
  unfold grid at hg
  have hr : row e (1200 + d * i) = true := allPos_spec hg hip hiu
  rw [eq] at hr
  unfold row at hr
  have hcheck := allPos_spec hr hjp hjv
  simpa only [Nat.fastFib_eq] using hcheck

lemma allPos_intro {f : ℕ → Bool} {n : ℕ}
    (h : ∀ i : ℕ, 0 < i → i ≤ n → f i = true) : allPos f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allPos, Bool.and_eq_true]
    exact ⟨h _ (by omega) le_rfl, ih (fun i hi hi' => h i hi (by omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockA0 : PLift
    (allPos (fun j => row 2 (1200 + 25 * (0 + j))) 12 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockA1 : PLift
    (allPos (fun j => row 2 (1200 + 25 * (12 + j))) 12 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockA2 : PLift
    (allPos (fun j => row 2 (1200 + 25 * (24 + j))) 12 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockA3 : PLift
    (allPos (fun j => row 2 (1200 + 25 * (36 + j))) 12 = true) :=
  ⟨by decide +kernel⟩

theorem certA : grid 25 2 = true := by
  unfold grid
  apply allPos_intro
  intro i hi hle
  change i ≤ 48 at hle
  by_cases h12 : i ≤ 12
  · have r : row 2 (1200 + 25 * (0 + (i - 0))) = true :=
      allPos_spec blockA0.down (by omega : 0 < i - 0) (by omega)
    rwa [show 0 + (i - 0) = i by omega] at r
  by_cases h24 : i ≤ 24
  · have r : row 2 (1200 + 25 * (12 + (i - 12))) = true :=
      allPos_spec blockA1.down (by omega : 0 < i - 12) (by omega)
    rwa [show 12 + (i - 12) = i by omega] at r
  by_cases h36 : i ≤ 36
  · have r : row 2 (1200 + 25 * (24 + (i - 24))) = true :=
      allPos_spec blockA2.down (by omega : 0 < i - 24) (by omega)
    rwa [show 24 + (i - 24) = i by omega] at r
  have r : row 2 (1200 + 25 * (36 + (i - 36))) = true :=
    allPos_spec blockA3.down (by omega : 0 < i - 36) (by omega)
  rwa [show 36 + (i - 36) = i by omega] at r

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockB0 : PLift
    (allPos (fun j => row 50 (1200 + 1 * (0 + j))) 300 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockB1 : PLift
    (allPos (fun j => row 50 (1200 + 1 * (300 + j))) 300 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockB2 : PLift
    (allPos (fun j => row 50 (1200 + 1 * (600 + j))) 300 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockB3 : PLift
    (allPos (fun j => row 50 (1200 + 1 * (900 + j))) 300 = true) :=
  ⟨by decide +kernel⟩

theorem certB : grid 1 50 = true := by
  unfold grid
  apply allPos_intro
  intro i hi hle
  change i ≤ 1200 at hle
  by_cases h300 : i ≤ 300
  · have r : row 50 (1200 + 1 * (0 + (i - 0))) = true :=
      allPos_spec blockB0.down (by omega : 0 < i - 0) (by omega)
    rwa [show 0 + (i - 0) = i by omega] at r
  by_cases h600 : i ≤ 600
  · have r : row 50 (1200 + 1 * (300 + (i - 300))) = true :=
      allPos_spec blockB1.down (by omega : 0 < i - 300) (by omega)
    rwa [show 300 + (i - 300) = i by omega] at r
  by_cases h900 : i ≤ 900
  · have r : row 50 (1200 + 1 * (600 + (i - 600))) = true :=
      allPos_spec blockB2.down (by omega : 0 < i - 600) (by omega)
    rwa [show 600 + (i - 600) = i by omega] at r
  have r : row 50 (1200 + 1 * (900 + (i - 900))) = true :=
    allPos_spec blockB3.down (by omega : 0 < i - 900) (by omega)
  rwa [show 900 + (i - 900) = i by omega] at r

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockC0 : PLift
    (allPos (fun j => row 10 (1200 + 5 * (0 + j))) 60 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockC1 : PLift
    (allPos (fun j => row 10 (1200 + 5 * (60 + j))) 60 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockC2 : PLift
    (allPos (fun j => row 10 (1200 + 5 * (120 + j))) 60 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
private def blockC3 : PLift
    (allPos (fun j => row 10 (1200 + 5 * (180 + j))) 60 = true) :=
  ⟨by decide +kernel⟩

theorem certC : grid 5 10 = true := by
  unfold grid
  apply allPos_intro
  intro i hi hle
  change i ≤ 240 at hle
  by_cases h60 : i ≤ 60
  · have r : row 10 (1200 + 5 * (0 + (i - 0))) = true :=
      allPos_spec blockC0.down (by omega : 0 < i - 0) (by omega)
    rwa [show 0 + (i - 0) = i by omega] at r
  by_cases h120 : i ≤ 120
  · have r : row 10 (1200 + 5 * (60 + (i - 60))) = true :=
      allPos_spec blockC1.down (by omega : 0 < i - 60) (by omega)
    rwa [show 60 + (i - 60) = i by omega] at r
  by_cases h180 : i ≤ 180
  · have r : row 10 (1200 + 5 * (120 + (i - 120))) = true :=
      allPos_spec blockC2.down (by omega : 0 < i - 120) (by omega)
    rwa [show 120 + (i - 120) = i by omega] at r
  have r : row 10 (1200 + 5 * (180 + (i - 180))) = true :=
    allPos_spec blockC3.down (by omega : 0 < i - 180) (by omega)
  rwa [show 180 + (i - 180) = i by omega] at r

end LucasDiff2400

open LucasDiff2400

theorem OMA.solution : OMA.R_oeis_a113191_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v a p hlo hu hv hle hv2 _ hdiv hp h5 _
  apply sound _ _ _ ((dvd_mul_right 5 _).mul_right _) hp h5
  have h2 := hv2.two_dvd
  rcases hdiv with ⟨h, h'⟩ | h | h
  · exact grid_spec (by decide : 0 < 5) (by decide : 0 < 10) certC hlo hu hv hle
      (by omega) (by omega)
  · exact grid_spec (by decide : 0 < 25) (by decide : 0 < 2) certA hlo hu hv hle
      (by omega) h2
  · exact grid_spec (by decide : 0 < 1) (by decide : 0 < 50) certB hlo hu hv hle
      (one_dvd _) (by omega)
