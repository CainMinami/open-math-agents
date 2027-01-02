import OMAReductions.R_oeis_a191677_R1_H1_R2_H1_R1
import Mathlib

open Finset

private theorem modD (n : ℕ) (ho : Odd n) (s : Finset ℕ) (hs : ∀ p ∈ s, p ∣ n) :
    (∑ p ∈ s, n / p) % 2 = s.card % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hd := hs p (by simp)
    have hp : ¬ 2 ∣ n / p := by
      intro h
      have hdiv : 2 ∣ n := by
        rw [← Nat.div_mul_cancel hd]
        exact dvd_mul_of_dvd_left h p
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hdiv)
    have h := ih (fun r hr => hs r (by simp [hr]))
    rw [sum_insert hn,card_insert_of_notMem hn]
    omega

private theorem twiceD (n : ℕ) (hn : 1 < n) (ho : Odd n) (hc : Odd n.primeFactors.card)
    (hd : n ∣ (∑ p ∈ n.primeFactors, n / p) - 1)
    (hs : (1 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ)) :
    ∃ j : ℕ, 1 ≤ j ∧ (∑ p ∈ n.primeFactors, n / p) = n*(2*j)+1 ∧
      2*(j:ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
  let M := ∑ p ∈ n.primeFactors, n / p
  have hsum : (n : ℚ) * (∑ p ∈ n.primeFactors, (1 : ℚ) / p) = M := by
    unfold M
    rw [mul_sum,Nat.cast_sum]
    apply sum_congr rfl
    intro p hp
    have hne := (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) (by exact_mod_cast hne : (p:ℚ) ≠ 0)]
    ring
  have hn' : (0:ℚ) < n := by positivity
  have hmn : n < M := by
    have h : (n:ℚ) < M := by nlinarith
    exact_mod_cast h
  obtain ⟨k,hk⟩ := hd
  change M-1 = n*k at hk
  have hmod : M % 2 = 1 :=
    (modD n ho _ (fun _ hp => Nat.dvd_of_mem_primeFactors hp)).trans (Nat.odd_iff.mp hc)
  have hke : Even k := by
    by_contra he
    have hkodd := ho.mul (Nat.not_even_iff_odd.mp he)
    rw [Nat.odd_iff] at hkodd
    omega
  have hk2 : 2 ≤ k := by
    have : k ≠ 0 := by intro e; rw [e,mul_zero] at hk; omega
    rw [Nat.even_iff] at hke
    omega
  obtain ⟨j,hj⟩ := even_iff_two_dvd.mp hke
  have he : M = n*(2*j)+1 := by rw [← hj]; omega
  refine ⟨j,by omega,he,?_⟩
  have hm2 : (M:ℚ) = n*(2*(j:ℚ))+1 := by exact_mod_cast he
  exact (mul_lt_mul_iff_right₀ hn').mp (by rw [hsum,hm2]; linarith)

theorem OMA.solution : OMA.R_oeis_a191677_R1_H1_R2_H1_R1.H1 := twiceD
