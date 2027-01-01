import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Nothing meets all the conditions. n = q^k m^2 ≤ 2400 with q ≥ 5 and k ≡ 1 mod 4
forces k = 1 and m odd, m ≤ 21. Since q ∤ m, σ(n) = (q+1) σ(m^2) = 2 q m^2, i.e.
q (2 m^2 − σ(m^2)) = σ(m^2). A kernel check over the eleven odd m ≤ 21 shows that
2 m^2 − σ(m^2) never divides σ(m^2) with quotient a prime ≡ 1 mod 4 (m = 1 gives
quotient 1), so no such n, q, k, m exist. -/

namespace Aux

def okm (m : ℕ) : Bool :=
  let S := ∑ x ∈ (m ^ 2).divisors, x
  let D := 2 * m ^ 2 - S
  if D = 0 then true
  else if S % D == 0 then !(decide (Nat.Prime (S / D)) && ((S / D) % 4 == 1))
  else true

lemma check_true : (List.range 22).all (fun m => !(decide (m % 2 = 1)) || okm m) = true := by
  decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n q k m hlo hhi hodd hperf h39 hq hq4 hk4 hqnm hn
  have hck := Aux.check_true
  have hq5 : 5 ≤ q := by
    have h1 : q = 4 * (q / 4) + 1 := by omega
    have h2 : 1 < q := hq.one_lt
    rcases Nat.eq_zero_or_pos (q / 4) with h | h
    · omega
    · omega
  have hk1 : k = 1 := by
    by_contra hne
    have hk5 : 5 ≤ k := by
      have h1 : k = 4 * (k / 4) + 1 := by omega
      rcases Nat.eq_zero_or_pos (k / 4) with h | h
      · omega
      · omega
    have hmne : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hn
        simp at hn
        omega
      · exact h
    have hqk : q ^ k ≤ n := by
      rw [hn]
      have hpos : 0 < m ^ 2 := pow_pos hmne 2
      exact Nat.le_mul_of_pos_right (q ^ k) hpos
    have h3125 : 3125 ≤ q ^ k := by
      have h1 : 5 ^ 5 ≤ q ^ 5 := Nat.pow_le_pow_left hq5 5
      have h2 : q ^ 5 ≤ q ^ k := Nat.pow_le_pow_right (by omega : 0 < q) hk5
      have h3 : (5 : ℕ) ^ 5 = 3125 := by norm_num
      omega
    omega
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hn
      simp at hn
      omega
    · exact h
  have hmody : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · exfalso
      obtain ⟨t, ht⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
      have hn2 : n = q * (4 * (t * t)) := by
        rw [hn, hk1, ht]
        ring
      have hdvd : 2 ∣ n := ⟨q * (2 * (t * t)), by rw [hn2]; ring⟩
      have h0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hodd2 : n % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    · exact h
  have hnmul : n = q * m ^ 2 := by rw [hn, hk1, pow_one]
  have hm21 : m ≤ 21 := by
    by_contra hcon
    push_neg at hcon
    have h3 : 484 ≤ m ^ 2 := by
      have h := Nat.pow_le_pow_left (by omega : 22 ≤ m) 2
      have e : (22 : ℕ) ^ 2 = 484 := by norm_num
      omega
    have h5 : 5 * m ^ 2 ≤ n := by
      rw [hnmul]
      exact Nat.mul_le_mul_right _ hq5
    omega
  -- the kernel check at m
  have hstep := List.all_eq_true.mp hck m (List.mem_range.mpr (by omega : m < 22))
  have hok : Aux.okm m = true := by simpa [hmody] using hstep
  -- sigma equation
  have hnpos : 0 < n := by omega
  have hσn : (∑ i ∈ n.divisors, i) = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hnpos).mp hperf
  have hcop : Nat.Coprime q (m ^ 2) :=
    hq.coprime_iff_not_dvd.mpr (fun hd => hqnm (hq.dvd_of_dvd_pow hd))
  have hσq : (∑ x ∈ q.divisors, x) = q + 1 := by
    have h := Nat.sum_divisors_prime_pow (k := 1) (f := fun x : ℕ => x) hq
    rw [pow_one] at h
    have h2 : (∑ x ∈ Finset.range (1 + 1), q ^ x) = q + 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      omega
    rw [h2] at h
    exact h
  have hσmul : (∑ i ∈ n.divisors, i) = (q + 1) * (∑ x ∈ (m ^ 2).divisors, x) := by
    rw [hnmul]
    have h := Nat.Coprime.sum_divisors_mul hcop
    rw [hσq] at h
    exact h
  set S := ∑ x ∈ (m ^ 2).divisors, x with hSdef
  set D := 2 * m ^ 2 - S with hDdef
  have hSpos : 0 < S := by
    have hmem : 1 ∈ (m ^ 2).divisors := by
      rw [Nat.mem_divisors]
      refine ⟨one_dvd _, ?_⟩
      have := pow_pos hm0 2
      omega
    have h := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hmem
    have h' : 1 ≤ S := by rwa [← hSdef] at h
    omega
  have hEq : (q + 1) * S = 2 * q * m ^ 2 := by
    rw [show (q + 1) * S = ∑ i ∈ n.divisors, i from hσmul.symm, hσn, hnmul]
    ring
  have hDS : q * D = S := by
    have h2 : q * S + S = q * (2 * m ^ 2) := by linear_combination hEq
    have hSle : S ≤ 2 * m ^ 2 := by
      by_contra hcon
      push_neg at hcon
      have hlt : q * (2 * m ^ 2) < q * S := Nat.mul_lt_mul_of_pos_left hcon (by omega)
      omega
    rw [hDdef, Nat.mul_sub_left_distrib]
    omega
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0] at hDS
    omega
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
  have hdiv : (S % D == 0) = true := by
    rw [beq_iff_eq]
    exact Nat.mod_eq_zero_of_dvd ⟨q, by rw [mul_comm]; exact hDS.symm⟩
  have hqval : S / D = q := by
    rw [← hDS, mul_comm q D]
    exact Nat.mul_div_right q hDpos
  simp only [Aux.okm, ← hSdef, ← hDdef] at hok
  rw [if_neg hD0, if_pos hdiv] at hok
  have hb : (decide (Nat.Prime (S / D)) && ((S / D) % 4 == 1)) = false := by
    have h2 := congrArg Bool.not hok
    simpa using h2
  have hnot : ¬ (Nat.Prime (S / D) ∧ (S / D) % 4 = 1) := by
    intro hcon
    have htrue : (decide (Nat.Prime (S / D)) && ((S / D) % 4 == 1)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact hcon
    rw [htrue] at hb
    exact absurd hb (by decide)
  exact absurd ⟨by rwa [hqval], by rw [hqval]; exact hq4⟩ hnot
