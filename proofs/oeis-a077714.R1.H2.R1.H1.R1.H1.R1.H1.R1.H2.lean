import OMAReductions.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open OMA.S_oeis_a077714

theorem OMA.solution : OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  constructor
  · let S := {p : ℕ | p.Prime ∧ ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
        (Nat.digits 10 0).length ≤ k ∧ p = d * 10^k + 0}
    have h : 2 ∈ S := ⟨Nat.prime_two,2,0,by decide,by decide,by simp,by norm_num⟩
    exact le_antisymm (Nat.sInf_le h) (Nat.sInf_mem (show S.Nonempty from ⟨2,h⟩)).1.two_le
  · unfold nextPrimePrefix
    rw [show {p : ℕ | p.Prime ∧ ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
        (Nat.digits 10 2).length ≤ k ∧ p = d * 10^k + 2} = ∅ from ?_,Nat.sInf_empty]
    apply Set.eq_empty_of_forall_notMem
    rintro p ⟨hp,d,k,hd,_,hk,rfl⟩
    have hlen : (Nat.digits 10 2).length = 1 := by decide
    rw [hlen] at hk
    have hk' : k ≠ 0 := by omega
    have h2 : 2 ∣ 10^k := dvd_pow (by decide : 2 ∣ 10) hk'
    have hdv := dvd_add (dvd_mul_of_dvd_right h2 d) (dvd_refl 2)
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdv
    have : 0 < d * 10^k := by positivity
    omega
