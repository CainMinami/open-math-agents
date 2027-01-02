import OMAReductions.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R2
import Mathlib

open ArithmeticFunction Finset

namespace EvB1

lemma splitSum (q j : ℕ) (hp : q.Prime) :
    sigma 1 (q^(2*j+1)) = (q+1) * (∑ i ∈ range (j+1), q^(2*i)) := by
  rw [sigma_one_apply_prime_pow hp]
  induction j with
  | zero => simp [sum_range_succ,add_comm]
  | succ j ih =>
    rw [show 2*(j+1)+1+1=2*j+1+1+1+1 by omega,sum_range_succ,
      sum_range_succ (fun i => q^i) (2*j+1+1),ih,sum_range_succ _ (j+1),
      show 2*(j+1)=2*j+1+1 by omega,pow_succ q (2*j+1+1)]
    ring

lemma oddBlock (m : ℕ) (hm : 0 < m) (he : Even (sigma 1 m)) :
    ∃ q j b y : ℕ, q.Prime ∧ 0 < b ∧ q.Coprime b ∧ m=q*(q^(2*j)*b) ∧
      sigma 1 m = (q+1)*y ∧ q^(2*j)*b ≤ y ∧
      (∑ i ∈ range (j+1), q^(2*i)) * sigma 1 b = y := by
  have hprod := Nat.sum_divisors hm.ne'
  rw [sigma_one_apply,hprod,even_iff_two_dvd] at he
  obtain ⟨q,hq,hg⟩ := ((Nat.prime_iff.mp Nat.prime_two).dvd_finsetProd_iff _).mp he
  have hp := Nat.prime_of_mem_primeFactors hq
  have odd : Odd (m.factorization q) := by
    rcases Nat.even_or_odd (m.factorization q) with ev|od
    · obtain ⟨r,hr⟩ := ev
      rw [hr,← two_mul] at hg
      suffices (∑ i ∈ range (2*r+1),q^i)%2=1 by omega
      clear hg hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show 2*(r+1)+1=2*r+1+1+1 by omega,sum_range_succ,
          sum_range_succ _ (2*r+1),pow_succ q (2*r+1)]
        have e : 2 ∣ q^(2*r+1)*(1+q) := by
          rcases Nat.even_or_odd q with h|h
          · exact dvd_mul_of_dvd_left (dvd_pow (even_iff_two_dvd.mp h) (by omega)) _
          · exact dvd_mul_of_dvd_right (by have := Nat.odd_iff.mp h; omega) _
        rw [mul_add,mul_one] at e
        omega
    · exact od
  obtain ⟨j,hj⟩ := odd
  let b := m / q^m.factorization q
  have hb : q^(2*j+1)*b = m := by
    rw [← hj]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hc : q.Coprime b := Nat.coprime_ordCompl hp hm.ne'
  have bp : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hb; omega)
  refine ⟨q,j,b,_,hp,bp,hc,?_,?_,?_,rfl⟩
  · rw [← hb,pow_succ',mul_assoc]
  · conv_lhs => rw [← hb]
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),splitSum _ _ hp,mul_assoc]
  · apply Nat.mul_le_mul
    · exact single_le_sum (f := fun i => q^(2*i)) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    · rw [sigma_one_apply]
      exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl _,bp.ne'⟩)

end EvB1

theorem OMA.solution : OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R2.H1 :=
  EvB1.oddBlock

