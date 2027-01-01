import OMAReductions.R_oeis_a401378_R1_H2_R1_H1_R1
import Mathlib

/-! The binary logarithm bounds every exponent in the factorization. -/

theorem OMA.solution : OMA.R_oeis_a401378_R1_H2_R1_H1_R1.H1 := by
  intro d M hd hm
  constructor
  · intro h
    apply (Nat.factorization_le_iff_dvd hd (pow_ne_zero _ hm)).mp
    intro q
    by_cases hq : d.factorization q = 0
    · rw [hq]
      exact Nat.zero_le _
    have hmem : q ∈ d.primeFactors := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    obtain ⟨hp,hqd,_⟩ := Nat.mem_primeFactors.mp hmem
    have hqm : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h _ hp hqd,hm⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hqm
    have hle : 2 ^ d.factorization q ≤ d :=
      (Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
        ((hp.pow_dvd_iff_le_factorization hd).mpr le_rfl))
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hle).trans
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hqm))
  · intro h q hp hdq
    exact hp.dvd_of_dvd_pow (hdq.trans h)
