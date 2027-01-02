import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R3
import Mathlib

-- Shorter proof of the same statement (the earlier body was a copy of the proof named in the Source line).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1.lean (via LTS Wiki)

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R3
-- Credit: @muhuuh (uses sum_udiv_of_isUnitaryPerfect and sum_udiv_eq_prod from the ancestor reduction
-- Erdos1052.erdos_1052.R2)
-- For a simple odd prime p of n, 1 + p is a factor of ∏ (1 + q^e) = 2n. It is even, so (p+1)/2 | n, and it is
-- coprime to p, so 1 + p | 2p · (n/p) gives 1 + p | 2 · (n/p).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R3.H1 := by
  intro n hn p hp
  obtain ⟨hpf, hp2, he⟩ := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hd : 1 + p ∣ 2 * n := by
    rw [← (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2,
      OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne']
    simpa [he] using Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpf
  obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
  have := hpp.two_le
  refine ⟨by omega, Nat.dvd_of_mul_dvd_mul_left two_pos
    (by rwa [show 2 * ((p + 1) / 2) = 1 + p by omega]),
    (Nat.coprime_add_self_left.2 (Nat.coprime_one_left p)).dvd_of_dvd_mul_left ?_⟩
  rwa [mul_left_comm, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hpf)]
