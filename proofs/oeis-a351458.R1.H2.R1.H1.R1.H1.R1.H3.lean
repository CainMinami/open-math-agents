import OMAReductions.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1
import Mathlib

open ArithmeticFunction Finset

-- Credit: @para1lel, A351458 parent, for the order modulo q argument.
private theorem cubic_residueG {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega

theorem OMA.solution : OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro p t pr r ht res
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro q pq dq dl
  have dc := dl.trans (Nat.div_dvd_of_dvd (show 3 ∣ p^2+p+1 by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,r]))
  have h := cubic_residueG pq dc
  rcases pq.dvd_mul.mp dq with a|b
  · rcases pq.dvd_mul.mp a with u|v
    · have := (Nat.prime_two.eq_one_or_self_of_dvd q u).resolve_left pq.ne_one
      omega
    · have eq := (pr.eq_one_or_self_of_dvd q v).resolve_left pq.ne_one
      subst q
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,
        Nat.mod_self] at dc
      simp [Nat.mod_eq_of_lt pr.one_lt] at dc
  · have := res q (Nat.mem_primeFactors.mpr ⟨pq,b,ht.ne'⟩)
    omega
