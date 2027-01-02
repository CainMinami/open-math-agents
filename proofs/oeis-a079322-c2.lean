import OMAStatements.S_oeis_a079322_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a079322_c2.main := by
  intro n hn hp
  by_cases h : 11 ≤ n
  · have hd : 11 ∣ ∏ k ∈ Finset.Icc 1 n, k ^ k :=
      (dvd_pow_self 11 (by norm_num : (11:ℕ) ≠ 0)).trans
        (Finset.dvd_prod_of_mem (fun k : ℕ => k ^ k) (Finset.mem_Icc.mpr ⟨by norm_num, h⟩))
    have hpos : 0 < ∏ k ∈ Finset.Icc 1 n, k ^ k :=
      Finset.prod_pos fun k hk => pow_pos (by have := (Finset.mem_Icc.mp hk).1; omega) k
    have h2 := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 11) hp).mp
      (Nat.dvd_add hd (dvd_refl 11))
    omega
  · push_neg at h
    revert hp
    interval_cases n <;> norm_num [Finset.prod_Icc_succ_top]
