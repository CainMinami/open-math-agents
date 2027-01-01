import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R5
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R5.H1 := by
  intro k B hB2 hkB M
  let P := primorial B
  have hP2 : 2 ≤ P := hB2.trans le_primorial_self
  have hM : k + 1 < M := by
    have : (k + 1) * 2 ≤ M := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hP2
    omega
  have hs : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := fun p hp h => by
    rcases hp.dvd_mul.1 h with h | h
    · have := hp.dvd_factorial.1 h
      omega
    · exact hp.dvd_primorial_iff.1 h
  have key (t : ℕ) : ∃ Q, (M * (t + 1) - 1).descFactorial (k + 1) = (k + 1).factorial * Q ∧
      Q ≠ 0 ∧ ∀ p, p.Prime → p ≤ B → ¬ p ∣ Q := by
    have hd : ∀ i ∈ range (k + 1), i + 1 ∣ (k + 1).factorial := fun i hi =>
      Nat.dvd_factorial i.succ_pos (mem_range.1 hi)
    have e : (M * (t + 1) - 1).descFactorial (k + 1) =
        (k + 1).factorial * ∏ i ∈ range (k + 1), (M / (i + 1) * (t + 1) - 1) := by
      rw [Nat.descFactorial_eq_prod_range]
      rw [← prod_range_add_one_eq_factorial, ← prod_mul_distrib]
      refine prod_congr rfl fun i hi => ?_
      rw [Nat.mul_sub, ← mul_assoc, Nat.mul_div_cancel' (show i + 1 ∣ M from (hd i hi).mul_right _)]
      omega
    refine ⟨_, e, fun h => ?_, fun p hp hpB h => ?_⟩
    · rw [h, mul_zero, Nat.descFactorial_eq_zero_iff_lt] at e
      have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M t.succ_pos
      omega
    · obtain ⟨i, hi, h⟩ := (hp.prime.dvd_finsetProd_iff _).1 h
      have h1 : p ∣ M / (i + 1) * (t + 1) := by
        show p ∣ (k + 1).factorial * P / (i + 1) * (t + 1)
        rw [Nat.mul_div_right_comm (hd i hi)]
        exact ((hp.dvd_primorial_iff.2 hpB).mul_left _).mul_right _
      have h2 : M / (i + 1) * (t + 1) ≠ 0 :=
        Nat.mul_ne_zero (Nat.div_pos (lt_of_le_of_lt (mem_range.1 hi) hM).le i.succ_pos).ne' t.succ_ne_zero
      have := Nat.dvd_sub h1 h
      rw [Nat.sub_sub_self (Nat.one_le_iff_ne_zero.2 h2)] at this
      exact hp.not_dvd_one this
  refine ⟨hM, hs, fun t => ?_⟩
  have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M t.succ_pos
  refine ⟨by omega, fun p hp hpB => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, e, hQ, h⟩ := key t
  constructor
  · rw [show M * (t + 1) - 1 + 1 = M * (t + 1) by omega, pow_succ]
    exact (Nat.mul_dvd_mul pow_padicValNat_dvd (hp.dvd_primorial_iff.2 hpB)).mul_right _
  · rw [Nat.descFactorial_eq_prod_range] at e
    simp_rw [← Nat.factorization_def _ hp]
    rw [← Nat.factorization_prod_apply fun i hi => by rw [mem_range] at hi; omega, e,
      Nat.factorization_mul (Nat.factorial_ne_zero _) hQ, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (h p hp hpB)]
    omega
