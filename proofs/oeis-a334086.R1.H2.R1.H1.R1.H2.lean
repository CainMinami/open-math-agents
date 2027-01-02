import OMAReductions.R_oeis_a334086_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a334086 (Rep)
open OMA.R_oeis_a334086_R1_H2_R1
open Finset

private theorem evenPowD (p e : ℕ) (hp : Odd p) (he : Even e) :
    p^e ≡ 1 [MOD 4] := by
  have h2 : p^2 ≡ 1 [MOD 4] := by
    have ho := Nat.odd_iff.mp hp
    have h : p%4=1 ∨ p%4=3 := by omega
    change p^2%4=1
    rw [pow_two,Nat.mul_mod]
    rcases h with h|h <;> rw [h]
  obtain ⟨a,ha⟩ := he
  rw [ha,← two_mul,pow_mul]
  simpa using h2.pow a

private theorem oddPowD (p e : ℕ) (hp : Odd p) (he : Odd e) :
    p^e ≡ p [MOD 4] := by
  obtain ⟨a,rfl⟩ := he
  rw [pow_succ]
  simpa using (evenPowD p (2*a) hp (even_two_mul a)).mul (Nat.ModEq.refl p)

private theorem parityD (m : ℕ) (hm : m%4 = 1) :
    Even (m.primeFactors.filter (fun p => p%4=3 ∧ ¬ Even (m.factorization p))).card := by
  have hm0 : m ≠ 0 := by omega
  have hmo : Odd m := Nat.odd_iff.mpr (by omega)
  have hp : m ≡ ∏ p ∈ m.primeFactors,
      (if p%4=3 ∧ ¬ Even (m.factorization p) then 3 else 1) [MOD 4] := by
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization hm0]
    apply Nat.ModEq.prod
    intro p h
    have ho := hmo.of_dvd_nat (Nat.mem_primeFactors.mp h).2.1
    rcases Nat.even_or_odd (m.factorization p) with he|he
    · rw [if_neg (fun h' => h'.2 he)]
      exact evenPowD p _ ho he
    refine (oddPowD p _ ho he).trans ?_
    have ho' := Nat.odd_iff.mp ho
    split_ifs with hc
    · exact hc.1
    · have hn : ¬ Even (m.factorization p) := Nat.not_even_iff_odd.mpr he
      have hn3 : p%4 ≠ 3 := fun h => hc ⟨h,hn⟩
      change p%4 = 1
      omega
  rw [prod_ite,prod_const,prod_const,one_pow,mul_one] at hp
  by_contra h
  have he := Nat.not_even_iff_odd.mp h
  have : m ≡ 3 [MOD 4] := hp.trans (oddPowD 3 _ (by decide) he)
  change m%4 = 3 at this
  omega

theorem OMA.solution : OMA.R_oeis_a334086_R1_H2_R1_H1_R1.H2 := parityD
