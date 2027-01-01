import OMAReductions.R_oeis_a105402_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Idea: k is odd, so 2 is not a prime factor; every prime factor is an odd prime and
appears with an even exponent, hence exponent at least 2.  Three distinct prime
factors are at least 3, 5, 7, so k is divisible by 3^2 * 5^2 * 7^2 = 11025,
contradicting k ≤ 1200.  (IsTerm and the last hypothesis are not needed.)
-/

namespace Aux

/-- For a set T of three distinct odd primes, ∏ q^2 ≥ 11025. -/
theorem prod_sq_ge (T : Finset ℕ) (hcard : T.card = 3) (hp : ∀ p ∈ T, p.Prime)
    (hne : ∀ p ∈ T, p ≠ 2) : 11025 ≤ ∏ p ∈ T, p ^ 2 := by
  let e := T.orderEmbOfFin hcard
  have hrange : Finset.univ.image e = T := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem T hcard i
    · intro hmem
      have hr : p ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hmem
      obtain ⟨i, rfl⟩ := hr
      exact ⟨i, rfl⟩
  have hm : ∀ i : Fin 3, e i ∈ T := fun i => Finset.orderEmbOfFin_mem T hcard i
  have hi0 : (3 : ℕ) ≤ e 0 := by
    have h2 := (hp _ (hm 0)).two_le
    have h3 := hne _ (hm 0)
    omega
  have hi1 : 5 ≤ e 1 := by
    have hodd := (hp _ (hm 1)).odd_of_ne_two (hne _ (hm 1))
    obtain ⟨j, hj⟩ := hodd
    have := e.strictMono (by decide : (0 : Fin 3) < 1)
    omega
  have hi2 : 7 ≤ e 2 := by
    have hodd := (hp _ (hm 2)).odd_of_ne_two (hne _ (hm 2))
    obtain ⟨j, hj⟩ := hodd
    have := e.strictMono (by decide : (1 : Fin 3) < 2)
    omega
  have hprod : ∏ p ∈ T, p ^ 2 = ∏ i : Fin 3, (e i) ^ 2 := by
    rw [← hrange, Finset.prod_image e.injective.injOn]
  rw [hprod, Fin.prod_univ_three]
  calc (11025 : ℕ) = 3 ^ 2 * 5 ^ 2 * 7 ^ 2 := by norm_num
    _ ≤ e 0 ^ 2 * e 1 ^ 2 * e 2 ^ 2 := by
        apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hi2 2)
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_left hi0 2
        · exact Nat.pow_le_pow_left hi1 2

end Aux

theorem OMA.solution :
    OMA.R_oeis_a105402_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k h600 h1200 hterm hodd heven hcard hbad
  have hk2 : ¬ (2 ∣ k) := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have h2not : (2 : ℕ) ∉ k.primeFactors := by
    rw [Nat.mem_primeFactors]
    rintro ⟨-, hdvd, -⟩
    exact hk2 hdvd
  have hk0 : k ≠ 0 := by omega
  obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ k.primeFactors.card)
  have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hTS hp)).1
  have hTne2 : ∀ p ∈ T, p ≠ 2 := by
    intro p hp hp2
    rw [hp2] at hp
    exact h2not (hTS hp)
  have hTeven : ∀ p ∈ T, 2 ≤ k.factorization p := by
    intro p hp
    have hpprime : p.Prime := hTprime p hp
    have hdvd : p ∣ k := (Nat.mem_primeFactors.mp (hTS hp)).2.1
    have hpos' : 1 ≤ k.factorization p := hpprime.dvd_iff_one_le_factorization hk0 |>.mp hdvd
    have hev := heven p
    obtain ⟨j, hj⟩ := hev
    omega
  have hbound : ∀ p ∈ T, p ^ 2 ≤ p ^ k.factorization p := by
    intro p hp
    exact Nat.pow_le_pow_right (hTprime p hp).one_lt.le (hTeven p hp)
  have hprod_ge : 11025 ≤ ∏ p ∈ T, p ^ k.factorization p := by
    calc (11025 : ℕ) ≤ ∏ p ∈ T, p ^ 2 := Aux.prod_sq_ge T hT3 hTprime hTne2
      _ ≤ ∏ p ∈ T, p ^ k.factorization p := Finset.prod_le_prod (fun p hp => Nat.zero_le _) hbound
  have hdvd : ∏ p ∈ T, p ^ k.factorization p ∣ k := by
    have h1 : ∏ p ∈ T, p ^ k.factorization p ∣ ∏ p ∈ k.primeFactors, p ^ k.factorization p :=
      Finset.prod_dvd_prod_of_subset T k.primeFactors (fun p => p ^ k.factorization p) hTS
    have h2 : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k :=
      (Nat.prod_primeFactors_pow_factorization hk0).symm
    rw [h2] at h1
    exact h1
  have := Nat.le_of_dvd (by omega : 0 < k) hdvd
  omega
