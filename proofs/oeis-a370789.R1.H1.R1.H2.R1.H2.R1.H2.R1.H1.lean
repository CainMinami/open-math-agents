import OMAReductions.R_oeis_a370789_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
An odd square below 1200 that is coprime to three has square root
at most 34. Above one, each possible root is prime or equal to 25.
-/

private lemma small_root {r : ℕ} (hl : 1 < r) (hu : r ≤ 34)
    (h2 : ¬ 2 ∣ r) (h3 : ¬ 3 ∣ r) : IsPrimePow r := by
  have hs : r.Prime ∨ r = 25 := by
    interval_cases r <;> first | omega | norm_num
  rcases hs with h | rfl
  · exact h.prime.isPrimePow
  · exact ⟨5, 2, (by norm_num : Nat.Prime 5).prime, by decide, by decide⟩

theorem OMA.solution : OMA.R_oeis_a370789_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn ho _ d hd h1 hlt h3 hnpp hs
  obtain ⟨r,rfl⟩ := hs
  have hl : 1 < r := by nlinarith
  have hu : r ≤ 34 := by nlinarith
  have h2 : ¬ 2 ∣ r := by
    intro h
    have hh : 2 ∣ n := (dvd_mul_of_dvd_left h r).trans (Nat.dvd_of_mem_divisors hd)
    obtain ⟨k,hk⟩ := ho
    omega
  have hpow := small_root hl hu h2 (fun h => h3 (dvd_mul_of_dvd_left h r))
  exact (hnpp (by rw [← pow_two]; exact hpow.pow (by decide))).elim
