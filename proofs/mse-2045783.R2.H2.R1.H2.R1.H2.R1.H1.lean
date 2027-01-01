import OMAReductions.R_mse_2045783_R2_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
open Finset
namespace GiugaBound

private def small := (Ico 5 109).filter Nat.Prime

-- The first 26 primes from 5 have reciprocal sum below 1.
-- Round each reciprocal up in millionths so only integers are needed.
set_option maxRecDepth 8000 in
private lemma small_bound (n : ℕ) : ∑ p ∈ small, n / p ≤ n := by
  have check : ∑ p ∈ small, (1000000 / p + 1) ≤ 1000000 := by
    unfold small
    decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000000)
  calc
    _ = ∑ p ∈ small, 1000000 * (n/p) := mul_sum ..
    _ ≤ ∑ p ∈ small, (1000000/p+1) * n := by
      refine sum_le_sum fun p hp => ?_
      have pp := (mem_filter.mp hp).2.pos
      calc
        _ ≤ (p * (1000000/p + 1)) * (n/p) :=
          Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ _ pp).le
        _ = (1000000/p+1) * (p * (n/p)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ check

-- Compare the primes missing from the first 26 with those beyond 107.
-- An excess of the latter forces the product past the cutoff. Otherwise
-- the sum of the quotients is bounded by the sum on the first 26.
private lemma sum_bound (n : ℕ) (nz : n ≠ 0) (lo : ∀ p ∈ n.primeFactors, 5 ≤ p)
    (hi : n < 109 * ∏ p ∈ small, p) : ∑ p ∈ n.primeFactors, n / p ≤ n := by
  let S := n.primeFactors
  let T := S ∩ small
  have st : T ⊆ S := inter_subset_left
  have tt : T ⊆ small := inter_subset_right
  have large (p) (hp : p ∈ S \ T) : 109 ≤ p := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact le_of_not_gt fun bad => h' (mem_inter.mpr ⟨h, mem_filter.mpr
      ⟨mem_Ico.mpr ⟨lo _ h,bad⟩,(Nat.mem_primeFactors.mp h).1⟩⟩)
  have little (p) (hp : p ∈ small \ T) : 5 ≤ p ∧ p < 109 :=
    mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
  have count : (S \ T).card ≤ (small \ T).card := by
    by_contra! h
    have cap : 109 * (∏ p ∈ small \ T, p) ≤ ∏ p ∈ S \ T, p := by
      calc
        _ ≤ 109 * ∏ _p ∈ small \ T, 109 :=
          Nat.mul_le_mul_left _ (prod_le_prod (by intros; omega) fun p hp => (little p hp).2.le)
        _ ≤ ∏ _p ∈ S \ T, 109 := by
          rw [prod_const,prod_const,← pow_succ']
          exact Nat.pow_le_pow_right (by decide) h
        _ ≤ _ := prod_le_prod (by intros; omega) large
    have e := Nat.mul_le_mul_right (∏ p ∈ T, p) cap
    rw [mul_assoc, prod_sdiff tt, prod_sdiff st] at e
    exact hi.not_ge (e.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) n.prod_primeFactors_dvd))
  have cap : ∑ p ∈ S \ T, n/p ≤ ∑ p ∈ small \ T, n/p := by
    calc
      _ ≤ ∑ _p ∈ S \ T, n/109 := sum_le_sum fun p hp =>
        Nat.div_le_div_left (large p hp) (by decide)
      _ ≤ ∑ _p ∈ small \ T, n/109 := by
        simp only [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ count
      _ ≤ _ := sum_le_sum fun p hp => Nat.div_le_div_left (little p hp).2.le
        (by have := (little p hp).1; omega)
  apply le_trans _ (small_bound n)
  change ∑ p ∈ S, n/p ≤ _
  rw [← sum_sdiff st, ← sum_sdiff tt]
  exact Nat.add_le_add_right cap _

-- Only the quotient congruences are needed, without the Korselt condition.
theorem criterion (n : ℕ) (hn : 1 < n) (odd : Odd n) (three : ¬ 3 ∣ n)
    (hi : n < 46622499469642489363046026978677968279166205)
    (localEq : ∀ p : ℕ, p.Prime → p ∣ n → Nat.ModEq p (n/p) 1) : n.Prime := by
  have sq : Squarefree n := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp h => ?_
    have d : p ∣ n := dvd_trans (dvd_mul_right p p) h
    exact hp.ne_one (Nat.dvd_one.mp (((localEq p hp d).dvd_iff (dvd_refl _)).mp
      ((Nat.dvd_div_iff_mul_dvd d).mpr h)))
  have lo (p) (hp : p ∈ n.primeFactors) : 5 ≤ p := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! h
    have e : p = 2 ∨ p = 3 := by interval_cases p <;> first | decide | contradiction
    rcases e with rfl | rfl
    · exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d)
    · exact three d
  have bound := sum_bound n (by omega) lo (by
    apply lt_of_lt_of_le hi
    unfold small
    decide +kernel)
  let a := ∑ p ∈ n.primeFactors, n/p
  have modp (p : ℕ) (hp : p ∈ n.primeFactors) : Nat.ModEq p a 1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have rest : p ∣ ∑ q ∈ n.primeFactors.erase p, n/q := by
      refine dvd_sum fun q hq => ?_
      obtain ⟨ne,hq⟩ := mem_erase.mp hq
      obtain ⟨qr,qd,_⟩ := Nat.mem_primeFactors.mp hq
      exact (Nat.dvd_div_iff_mul_dvd qd).mpr
        (((Nat.coprime_primes qr pr).mpr ne).mul_dvd_of_dvd_of_dvd qd d)
    unfold a
    rw [← add_sum_erase _ _ hp]
    simpa using (localEq p pr d).add (Nat.modEq_zero_iff_dvd.mpr rest)
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,d,by omega⟩
  have le : n/p ≤ a := single_le_sum (f := fun q => n/q) (fun _ _ => Nat.zero_le _) mem
  have pos := Nat.div_pos (Nat.le_of_dvd (by omega) d) hp.pos
  have eq : a = 1 := by
    by_contra h
    have nz : a-1 ≠ 0 := by omega
    have divides : n ∣ a-1 := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree sq]
      refine (Nat.prod_primeFactors_dvd_iff nz).mpr fun q hq => ?_
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
        (Nat.modEq_iff_dvd' (by omega : 1 ≤ a)).mp (modp q hq).symm,nz⟩
    change a ≤ n at bound
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) divides).not_gt (by omega)
  have e : n = p := by
    rw [← Nat.div_mul_cancel d, show n/p = 1 by omega, one_mul]
  exact e.symm ▸ hp

end GiugaBound

theorem OMA.solution : OMA.R_mse_2045783_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi odd three h
  exact GiugaBound.criterion n (by omega) odd three (by omega) fun p hp d => (h p hp d).2

