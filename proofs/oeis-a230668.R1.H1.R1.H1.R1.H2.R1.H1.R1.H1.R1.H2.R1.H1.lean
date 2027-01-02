import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
The range `50540 < m ≤ 51040` with `m % 180 = 83` contains only `m = 50663, 50843, 51023`.
For each of them `m + 2` is a multiple of `5` larger than `5`, so it is not prime, and the
base-2 Fermat test fails at `m + 2` (`2 ^ (m + 1) % (m + 2)` is `16`, `16`, `44916`).
Hence `Good (m + 2)` fails and the five-term window is not all `Good`.
-/

open OMA.S_oeis_a230668

private lemma notGood_of_five_dvd (n : ℕ) (h5 : 5 ∣ n) (hn : 5 < n)
    (hf : 2 ^ (n - 1) % n ≠ 1) : ¬ Good n := by
  rintro (hp | ⟨_, h2⟩)
  · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h5
    omega
  · exact hf h2

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hlo _ hhi hmod _ hall
  have h1 : Good (m + 2) := by simpa using hall 1 (by norm_num)
  have key : m = 50663 ∨ m = 50843 ∨ m = 51023 := by omega
  rcases key with rfl | rfl | rfl
  · exact notGood_of_five_dvd 50665 (by norm_num) (by norm_num) (by decide +kernel) h1
  · exact notGood_of_five_dvd 50845 (by norm_num) (by norm_num) (by decide +kernel) h1
  · exact notGood_of_five_dvd 51025 (by norm_num) (by norm_num) (by decide +kernel) h1
