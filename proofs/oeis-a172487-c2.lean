import OMAStatements.S_oeis_a172487_c2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a172487_c2

private theorem twinResidue {p : Nat} (hp : Nat.Prime p)
    (ht : Nat.Prime (p + 2)) (h : 3 < p) : p % 6 = 5 := by
  have odd : p % 2 ≠ 0 := by
    intro hz
    have hd : 2 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hz
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  have left : p % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hz
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  have right : (p + 2) % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p + 2 := Nat.dvd_iff_mod_eq_zero.mpr hz
    rcases (Nat.dvd_prime ht).mp hd with he | he <;> omega
  have hr : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a172487_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq hgt hpq
    have hrp := twinResidue hp.1 hp.2.1 hgt
    have hrq := twinResidue hq.1 hq.2.1 (by omega)
    refine ⟨(q : Int) / 6 - (p : Int) / 6, ?_⟩
    omega
  · unfold term semi
    decide
  · unfold term semi
    decide
  · intro p h hp
    interval_cases p <;> first | rfl | (exfalso; revert hp; unfold term semi; decide)
  · decide
