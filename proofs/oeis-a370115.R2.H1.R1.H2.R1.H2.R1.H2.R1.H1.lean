import OMAReductions.R_oeis_a370115_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
OEIS A370115, forced least common multiple, 1201 through 2400.
At d = 2310 the primorial expansion needs a sixth digit. The lower bound
from the repeated prime is no longer always decisive. We compute the exact
arithmetic derivative only when the bound does not suffice.
-/

-- Adapted from the preceding band.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e60375830d0c3a4c2c03d02a9eaee99c1b47938b/proofs/oeis-a370115.R2.H1.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb74912043ce2329f3881289b7e88fd0ea7bb917/proofs/oeis-a370115.R2.H1.R1.H1.lean
-- Credit: @max-otc

open OMA.S_oeis_a370115 Finset

private lemma nth_prime_three : Nat.nth Nat.Prime 3 = 7 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 7)

private lemma nth_prime_four : Nat.nth Nat.Prime 4 = 11 := by
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 11)

private lemma nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 13)

private lemma expAux_zero : ∀ fuel i, expAux fuel i 0 = 1 := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ fuel ih =>
    intro i
    simp [expAux, ih]

private def primExpFast (m : ℕ) : ℕ :=
  2 ^ (m % 2) * 3 ^ ((m / 2) % 3) * 5 ^ ((m / 6) % 5) *
    7 ^ ((m / 30) % 7) * 11 ^ ((m / 210) % 11) * 13 ^ ((m / 2310) % 13)

private lemma primExpFast_pos (m : ℕ) : 0 < primExpFast m := by
  unfold primExpFast
  positivity

private lemma primExp_eq_fast {m : ℕ} (lo : 1200 < m) (hi : m ≤ 2400) :
    primExp m = primExpFast m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
  unfold primExp primExpFast
  simp only [expAux, Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, nth_prime_three, nth_prime_four, nth_prime_five]
  have hdiv6 : (k + 6) / 2 / 3 = (k + 6) / 6 := by omega
  have hdiv30 : (k + 6) / 2 / 3 / 5 = (k + 6) / 30 := by omega
  have hdiv210 : (k + 6) / 2 / 3 / 5 / 7 = (k + 6) / 210 := by omega
  have hdiv2310 : (k + 6) / 2 / 3 / 5 / 7 / 11 = (k + 6) / 2310 := by omega
  have hdiv0 : (k + 6) / 2 / 3 / 5 / 7 / 11 / 13 = 0 := by omega
  rw [hdiv0, expAux_zero, mul_one, hdiv2310, hdiv210, hdiv30, hdiv6]
  ring

private lemma arithDeriv_ge_two_mul_div {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hsq : p * p ∣ n) : 2 * (n / p) ≤ arithDeriv n := by
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_left p p) hsq, hn⟩
  have hfac : 2 ≤ n.factorization p := by
    rw [← sq] at hsq
    exact (hp.pow_dvd_iff_le_factorization hn).mp hsq
  have hterm : n / p * n.factorization p ≤ arithDeriv n :=
    Finset.single_le_sum (f := fun q => n / q * n.factorization q)
      (fun _ _ => Nat.zero_le _) hmem
  have hmul : 2 * (n / p) ≤ n / p * n.factorization p := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ hfac
  exact le_trans hmul hterm

private def checkFactor (d p : ℕ) : Bool :=
  let n := Nat.lcm (p*p) (primExpFast d)
  decide (d < 2 * (n / p)) || decide (¬ p.Prime) || decide (arithDeriv n ≠ d)

private lemma checkFactor_sound {d p : ℕ} (hp : p.Prime) (h : checkFactor d p = true) :
    arithDeriv (Nat.lcm (p*p) (primExpFast d)) ≠ d := by
  simp only [checkFactor, Bool.or_eq_true, decide_eq_true_eq, hp, not_true_eq_false, or_false] at h
  rcases h with h | h
  · have nz := Nat.lcm_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero) (primExpFast_pos d).ne'
    have lb := arithDeriv_ge_two_mul_div nz hp (Nat.dvd_lcm_left (p*p) (primExpFast d))
    exact ne_of_gt (lt_of_lt_of_le h lb)
  · exact h

-- Any factorization d = p*q has a factor below 49 because 49^2 > 2400.
private def checkRow (d : ℕ) : Bool :=
  (List.range 49).all fun q =>
    d % q != 0 || (checkFactor d q && checkFactor d (d / q))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem verified :
    (List.range 1200).all (fun i => checkRow (1201 + i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a370115_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d p lo hi hd hp dvd
  rw [primExp_eq_fast lo hi]
  apply checkFactor_sound hp
  have row := List.all_eq_true.mp verified (d - 1201) (List.mem_range.mpr (by omega))
  rw [show 1201 + (d - 1201) = d by omega] at row
  have both (q : ℕ) (hq : q < 49) (hqd : q ∣ d) :
      checkFactor d q = true ∧ checkFactor d (d / q) = true := by
    have h := List.all_eq_true.mp row q (List.mem_range.mpr hq)
    simpa only [Nat.mod_eq_zero_of_dvd hqd, bne_iff_ne, ne_eq, not_true_eq_false,
      Bool.or_eq_true, Bool.and_eq_true, false_or] using h
  by_cases h : p < 49
  · exact (both p h dvd).1
  obtain ⟨q, rfl⟩ := dvd
  have hq : q < 49 := by
    by_contra! hge
    have := Nat.mul_le_mul (Nat.le_of_not_gt h) hge
    omega
  have hpos : 0 < q := Nat.pos_of_mul_pos_left hd
  have res := (both q hq (dvd_mul_left q p)).2
  rwa [Nat.mul_div_cancel p hpos] at res
