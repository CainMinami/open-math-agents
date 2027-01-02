import OMAReductions.R_oeis_a351458_R1_H2_R1_H1_R1_H2_R1
import Mathlib

open ArithmeticFunction Finset

-- The squarefree product identity follows @para1lel in the parent.
private lemma square_productG (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

private lemma exact_threeG (q : ℕ) :
    let W := (q^2+q+1)/(if q%3=1 then 3 else 1)
    q^2+q+1 = 3^(if q%3=1 then 1 else 0 : ℕ)*W ∧ ¬3 ∣ W := by
  intro W
  unfold W
  split
  next h =>
    have d : 3 ∣ q^2+q+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (q^2),Nat.pow_mod,h]
    have r : (q^2+q+1)%9=3 := by
      rw [Nat.add_mod,Nat.add_mod (q^2),Nat.pow_mod]
      have n : q%9=1 ∨ q%9=4 ∨ q%9=7 := by omega
      rcases n with h'|h'|h' <;> rw [h']
    simp only [pow_one]
    exact ⟨(Nat.mul_div_cancel' d).symm,by omega⟩
  next h =>
    simp only [Nat.div_one,pow_zero,one_mul,true_and]
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (q^2),Nat.pow_mod]
    rcases (show q%3=0 ∨ q%3=2 by omega) with h'|h' <;> rw [h'] <;> decide

theorem OMA.solution : OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro t ht c W
  have prod := square_productG t.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [Nat.prod_primeFactors_of_squarefree ht] at prod
  constructor
  · rw [prod]
    refine (Finset.prod_congr rfl (fun q _ => (exact_threeG q).1)).trans ?_
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,sum_boole,Nat.cast_id]
  · apply Nat.prime_three.coprime_iff_not_dvd.mp
    exact Nat.coprime_prod_right_iff.mpr fun q _ =>
      Nat.prime_three.coprime_iff_not_dvd.mpr (exact_threeG q).2
