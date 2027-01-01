import OMAReductions.R_oeis_a268112_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Compute the second harmonic sum as a fraction without cancellation.
Its reduced numerator divides the first component of the pair.
A gcd with 35 factorial skips composites in the interval.
-/

namespace HarmonicNumerators

open Finset

def totals : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 =>
    let t := totals n
    (t.1*(n+1)^2+t.2, t.2*(n+1)^2)

lemma denominator (n : ℕ) : 0 < (totals n).2 := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [totals]
    exact Nat.mul_pos ih (by positivity)

lemma fraction (n : ℕ) :
    (∑ i ∈ Icc 1 n, ((i:ℚ)^2)⁻¹) = ((totals n).1:ℚ) / (totals n).2 := by
  induction n with
  | zero => simp [totals]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, totals]
    have hn : ((totals n).2:ℚ) ≠ 0 := by exact_mod_cast (denominator n).ne'
    have hk : ((n:ℚ)+1) ≠ 0 := by positivity
    push_cast
    field_simp

lemma num_dvd (n : ℕ) :
    (∑ i ∈ Icc 1 n, ((i:ℚ)^2)⁻¹).num ∣ ((totals n).1:ℤ) := by
  have hne : ((totals n).2:ℤ) ≠ 0 := by exact_mod_cast (denominator n).ne'
  have hd := Rat.num_dvd ((totals n).1:ℤ) hne
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at hd
  rwa [fraction]

def scan : ℕ → Bool
  | 0 => true
  | n+1 =>
    (decide (n+1 ≤ 600) || Nat.gcd (n+1) (Nat.factorial 35) != 1 ||
      (totals n).1 % ((n+1)^3) != 0) && scan n

lemma scan_ok {p b : ℕ} (h : scan b = true)
    (hl : 600 < p) (hu : p ≤ b) (hp : p.Prime) :
    (totals (p-1)).1 % (p^3) ≠ 0 := by
  induction b with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hu with rfl | ht
    · have hc : Nat.gcd (n+1) (Nat.factorial 35) = 1 :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by
          have := hp.dvd_factorial.mp hd
          omega)).gcd_eq_one
      have hx := h.1
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hx
      rcases hx with (h1 | h1) | h1
      · omega
      · exact (h1 hc).elim
      · exact h1
    exact ih h.2 (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private def verified : PLift (scan 1200 = true) := ⟨by decide +kernel⟩

end HarmonicNumerators

open HarmonicNumerators

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hl hu hp _ _ _ hd
  have hx := hd.trans (num_dvd (p-1))
  have hv : p^3 ∣ (totals (p-1)).1 := by exact_mod_cast hx
  exact scan_ok verified.down hl hu hp (Nat.mod_eq_zero_of_dvd hv)
