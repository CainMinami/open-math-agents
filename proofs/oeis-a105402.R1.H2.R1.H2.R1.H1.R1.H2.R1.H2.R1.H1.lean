import OMAReductions.R_oeis_a105402_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Idea: k is odd, so 2 is not among its prime factors.  Five distinct prime factors
are therefore odd primes; the five smallest odd primes 3, 5, 7, 11, 13 have product
15015, so any five distinct odd primes have product at least 15015.  Taking five
of the prime factors of k, their product divides k, hence k ≥ 15015 > 1200,
contradicting k ≤ 1200.  (The hypotheses about exponents and IsTerm are not needed.)
-/

namespace Aux

/-- Five distinct odd primes have product at least 15015. -/
theorem prod_ge (T : Finset ℕ) (hcard : T.card = 5) (hp : ∀ p ∈ T, p.Prime)
    (hne : ∀ p ∈ T, p ≠ 2) : 15015 ≤ ∏ p ∈ T, p := by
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
  have hm : ∀ i : Fin 5, e i ∈ T := fun i => Finset.orderEmbOfFin_mem T hcard i
  have hi0 : (3 : ℕ) ≤ e 0 := by
    have h2 := (hp _ (hm 0)).two_le
    have h3 := hne _ (hm 0)
    omega
  have hi1 : 5 ≤ e 1 := by
    have hodd := (hp _ (hm 1)).odd_of_ne_two (hne _ (hm 1))
    obtain ⟨j, hj⟩ := hodd
    have := e.strictMono (by decide : (0 : Fin 5) < 1)
    omega
  have hi2 : 7 ≤ e 2 := by
    have hodd := (hp _ (hm 2)).odd_of_ne_two (hne _ (hm 2))
    obtain ⟨j, hj⟩ := hodd
    have := e.strictMono (by decide : (1 : Fin 5) < 2)
    omega
  have hi3 : 11 ≤ e 3 := by
    have hpr := hp _ (hm 3)
    have hne9 : e 3 ≠ 9 := by
      intro h9
      rw [h9] at hpr
      exact absurd hpr (by norm_num)
    have hodd := hpr.odd_of_ne_two (hne _ (hm 3))
    obtain ⟨j, hj⟩ := hodd
    have := e.strictMono (by decide : (2 : Fin 5) < 3)
    omega
  have hi4 : 13 ≤ e 4 := by
    have hodd := (hp _ (hm 4)).odd_of_ne_two (hne _ (hm 4))
    obtain ⟨j, hj⟩ := hodd
    have := e.strictMono (by decide : (3 : Fin 5) < 4)
    omega
  have hprod : ∏ p ∈ T, p = ∏ i : Fin 5, e i := by
    rw [← hrange, Finset.prod_image e.injective.injOn]
  rw [hprod, Fin.prod_univ_five]
  calc (15015 : ℕ) = 3 * 5 * 7 * 11 * 13 := by norm_num
    _ ≤ e 0 * e 1 * e 2 * e 3 * e 4 := by
        apply Nat.mul_le_mul _ hi4
        apply Nat.mul_le_mul _ hi3
        apply Nat.mul_le_mul _ hi2
        exact Nat.mul_le_mul hi0 hi1

end Aux

theorem OMA.solution :
    OMA.R_oeis_a105402_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k h600 h1200 hterm hodd heven h3 hcard
  have hk2 : ¬ (2 ∣ k) := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have h2not : (2 : ℕ) ∉ k.primeFactors := by
    rw [Nat.mem_primeFactors]
    rintro ⟨-, hdvd, -⟩
    exact hk2 hdvd
  obtain ⟨T, hTS, hT5⟩ := Finset.exists_subset_card_eq hcard
  have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hTS hp)).1
  have hTne2 : ∀ p ∈ T, p ≠ 2 := by
    intro p hp hp2
    rw [hp2] at hp
    exact h2not (hTS hp)
  have hTprod : 15015 ≤ ∏ p ∈ T, p := Aux.prod_ge T hT5 hTprime hTne2
  have hkdvd : ∏ p ∈ T, p ∣ k := by
    refine dvd_trans (Finset.prod_dvd_prod_of_subset T k.primeFactors id hTS) (Nat.prod_primeFactors_dvd k)
  have hk0 : 0 < k := by omega
  have := Nat.le_of_dvd hk0 hkdvd
  omega
