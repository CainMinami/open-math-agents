import OMAStatements.S_mo_263835
import Mathlib

/-!
Source: https://mathoverflow.net/questions/263835
Credit: @Captain-Hank-Murphy

Write an odd n at least 7 as 3 + (n - 3), where n - 3 is even and at least 4.
The range up to 101 is checked case by case with explicit primes.
-/

open OMA.S_mo_263835

theorem OMA.solution : type_of% @OMA.S_mo_263835.main := by
  refine ⟨?_, ?_⟩
  · intro hG n h7 hodd
    obtain ⟨k, rfl⟩ := hodd
    obtain ⟨p, q, hp, hq, hpq⟩ := hG (2 * k + 1 - 3) (by omega) ⟨k - 1, by omega⟩
    exact ⟨3, p, q, Nat.prime_three, hp, hq, by omega⟩
  · intro n h7 h101 hodd
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd
    interval_cases n
    · exact ⟨3, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 7, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 7, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 7, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 7, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 7, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 7, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 7, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · omega
    · exact ⟨3, 19, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
