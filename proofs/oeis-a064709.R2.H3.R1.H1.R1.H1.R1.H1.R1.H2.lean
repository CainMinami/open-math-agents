import OMAReductions.R_oeis_a064709_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Removing the known powers of two and three

The remaining factors are coprime to the removed primes.
Disjointness of the prime supports then leaves exactly one prime.
-/

private lemma removeKnown (p k z : ℕ) (hp : p.Prime) (hk : 0 < k)
    (h : ¬ p ∣ z) (card : (p^k * z).primeFactors.card = 2) : IsPrimePow z := by
  have hz : z ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  have hpow := pow_ne_zero k hp.ne_zero
  have cop := (hp.coprime_iff_not_dvd.mpr h).pow_left k
  rw [Nat.primeFactors_mul hpow hz, Finset.card_union_of_disjoint
    ((Nat.disjoint_primeFactors hpow hz).mpr cop), Nat.primeFactors_prime_pow
    (by omega) hp, Finset.card_singleton] at card
  exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)

theorem OMA.solution : OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro a b ha hb h
  let n := 2^a * 3^b
  let x := 2^(a-2) * 3^b
  let y := 2^(a-1) * 3^b
  let z := 2^a * 3^(b-1)
  have ex : n = 4*x := by
    unfold n x
    have h2 : 2^a = 4 * 2^(a-2) :=
      (congrArg (fun i : ℕ => (2:ℕ)^i) (show a = 2 + (a-2) by omega)).trans (pow_add _ _ _)
    rw [h2,mul_assoc]
  have ey : n = 2*y := by
    unfold n y
    have h2 : 2^a = 2 * 2^(a-1) :=
      (congrArg (fun i : ℕ => (2:ℕ)^i) (show a = 1 + (a-1) by omega)).trans
        (by rw [pow_add, pow_one])
    rw [h2,mul_assoc]
  have ez : n = 3*z := by
    unfold n z
    have h3 : 3^b = 3 * 3^(b-1) :=
      (congrArg (fun i : ℕ => (3:ℕ)^i) (show b = 1 + (b-1) by omega)).trans
        (by rw [pow_add, pow_one])
    rw [h3]
    ring
  have dx : 2 ∣ x := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have dy : 2 ∣ y := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have dz : 3 ∣ z := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have xp : 0 < x := by unfold x; positivity
  have good : ∀ j, j < 9 → ∀ w : ℕ, n-5+j = w → w.primeFactors.card = 2 :=
    fun j hj w hw => hw ▸ h j hj
  exact ⟨removeKnown 2 2 (x-1) Nat.prime_two (by decide) (by omega)
          (good 1 (by decide) _ (by omega)),
    removeKnown 2 1 (y-1) Nat.prime_two (by decide) (by omega)
          (good 3 (by decide) _ (by omega)),
    removeKnown 2 1 (y+1) Nat.prime_two (by decide) (by omega)
          (good 7 (by decide) _ (by omega)),
    removeKnown 3 1 (z-1) Nat.prime_three (by decide) (by omega)
          (good 2 (by decide) _ (by omega)),
    removeKnown 3 1 (z+1) Nat.prime_three (by decide) (by omega)
          (good 8 (by decide) _ (by omega))⟩
