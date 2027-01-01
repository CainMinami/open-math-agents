import OMAReductions.R_mo_370047_R1_H2_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic

open ArithmeticFunction

namespace OMA.R_mo_370047_R1_H2_R2_H4_R1

/-- Case 3 ∣ x: all prime factors of x are 3 or ≡ 2 (mod 3), 13 ∣ y, 603 < x,
    y is odd, and 72 ∣ σ(y). -/
def H1 : Prop :=
  ∀ x : ℕ, Odd x → 603 < x → ¬ IsSquare x → ¬ x.Prime → Squarefree x → 3 ∣ x →
    (∀ p ∈ x.primeFactors, p = 3 ∨ p % 3 = 2) →
    (∀ p m : ℕ, x = p * m → p.Prime → ¬ p ∣ m → 201 < m ∧ p < (sigma 1 (m ^ 2)) ^ 4) →
    let y := sigma 1 (x ^ 2)
    Odd y → 13 ∣ y → ¬ IsSquare y → sigma 1 y < 2 * y → ¬ 3 ∣ y →
    (∀ q ∈ y.primeFactors, q % 3 = 1) → 33 ≤ y.primeFactors.card →
    72 ∣ sigma 1 y → sigma 1 y ≠ 2 * x * sigma 1 x

/-- Case 3 ∤ x: every prime factor of x satisfies p ≡ 2 (mod 3), y is odd,
    and 72 ∣ σ(y). -/
def H2 : Prop :=
  ∀ x : ℕ, Odd x → 1 < x → ¬ IsSquare x → ¬ x.Prime → Squarefree x → ¬ 3 ∣ x →
    (∀ p ∈ x.primeFactors, p % 3 = 2) →
    (∀ p m : ℕ, x = p * m → p.Prime → ¬ p ∣ m → 201 < m ∧ p < (sigma 1 (m ^ 2)) ^ 4) →
    let y := sigma 1 (x ^ 2)
    Odd y → ¬ IsSquare y → sigma 1 y < 2 * y → ¬ 3 ∣ y →
    (∀ q ∈ y.primeFactors, q % 3 = 1) → 33 ≤ y.primeFactors.card →
    72 ∣ sigma 1 y → sigma 1 y ≠ 2 * x * sigma 1 x

lemma sigma_prod_coprime {S : Finset ℕ} {f : ℕ → ℕ}
    (hcop : (S : Set ℕ).Pairwise (fun a b => (f a).Coprime (f b))) :
    sigma 1 (∏ a ∈ S, f a) = ∏ a ∈ S, sigma 1 (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [isMultiplicative_sigma.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : (f a).Coprime (∏ b ∈ s, f b) := by
      refine Nat.Coprime.prod_right fun b hb => ?_
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_a, ih]
    exact hcop.mono (Finset.subset_insert a s)

lemma sigma_eq_prod_factorization {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ (n.factorization p)) := by
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hn).symm
  conv_lhs => rw [hfac]
  refine sigma_prod_coprime fun p hp q hq hne => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  exact ((Nat.coprime_primes hp' hq').mpr hne).pow _ _

lemma not_isUnit_of_prime {p : ℕ} (hp : p.Prime) : ¬ IsUnit p := by
  intro hu
  have h1 := Nat.isUnit_iff.mp hu
  have h2 := hp.two_le
  omega

lemma odd_sigma_odd_sq {x : ℕ} (hodd : Odd x) : Odd (sigma 1 (x ^ 2)) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hodd
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  rw [sigma_eq_prod_factorization hx2]
  refine Finset.prod_induction _ (fun n => Odd n) (fun _ _ ha hb => ha.mul hb) odd_one ?_
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ x := hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  have hpodd : Odd p := by
    rw [Nat.odd_iff]
    obtain ⟨k, hk⟩ := hpdvd
    have := Nat.odd_iff.mp hodd
    by_contra h
    have h2p : p % 2 = 0 := by omega
    have : (p * k) % 2 = 0 := by rw [Nat.mul_mod, h2p]; simp
    omega
  have hexp : (x ^ 2).factorization p = 2 * x.factorization p := by
    rw [Nat.factorization_pow]; rfl
  rw [hexp, sigma_one_apply_prime_pow hpr, Nat.odd_iff]
  induction (x.factorization p) with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have hp1 : p ^ (2 * k + 1) % 2 = 1 := by
      rw [Nat.pow_mod, Nat.odd_iff.mp hpodd, one_pow]; rfl
    have hp2 : p ^ (2 * k + 2) % 2 = 1 := by
      rw [Nat.pow_mod, Nat.odd_iff.mp hpodd, one_pow]; rfl
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    omega

lemma sigma_sq_factor_dvd {x p : ℕ} (hsqf : Squarefree x) (hp : p ∈ x.primeFactors) :
    p ^ 2 + p + 1 ∣ sigma 1 (x ^ 2) := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ x := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨m, hm⟩ := hpdvd
  have hnotdvd : ¬ p ∣ m := by
    intro hpm
    have hp2 : p * p ∣ x := by
      rw [hm]
      exact mul_dvd_mul_left p hpm
    exact not_isUnit_of_prime hpr (hsqf p hp2)
  have hcop : (p ^ 2).Coprime (m ^ 2) :=
    ((hpr.coprime_iff_not_dvd.mpr hnotdvd).pow_left 2).pow_right 2
  have hx2 : x ^ 2 = p ^ 2 * m ^ 2 := by rw [hm]; ring
  rw [hx2, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsp2 : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    rw [sigma_one_apply_prime_pow hpr]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
    ring
  rw [hsp2]
  exact dvd_mul_right _ _

lemma two_le_card_primeFactors {x : ℕ} (hx1 : 1 < x) (hnp : ¬ x.Prime) (hsqf : Squarefree x) :
    2 ≤ x.primeFactors.card := by
  have hx0 : x ≠ 0 := by omega
  by_contra hlt
  have hle1 : x.primeFactors.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpd, hx0⟩
    rw [Finset.card_eq_zero] at h0
    simp [h0] at hmem
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hmem : p ∈ x.primeFactors := by rw [hp_eq]; simp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have hfac : x = ∏ q ∈ x.primeFactors, q ^ (x.factorization q) :=
      (Nat.prod_factorization_pow_eq_self hx0).symm
    rw [hp_eq, Finset.prod_singleton] at hfac
    have he1 : x.factorization p = 1 := by
      have hpos : 0 < x.factorization p := hpr.factorization_pos_of_dvd hx0 (Nat.dvd_of_mem_primeFactors hmem)
      by_contra hne
      have hge2 : 2 ≤ x.factorization p := by omega
      have hp2 : p * p ∣ x := by
        rw [hfac]
        have : p ^ 2 ∣ p ^ x.factorization p := Nat.pow_dvd_pow p hge2
        simpa [sq] using this
      exact not_isUnit_of_prime hpr (hsqf p hp2)
    rw [he1, pow_one] at hfac
    exact hnp (hfac ▸ hpr)

lemma sigma_squarefree_eq_prod {x : ℕ} (hx0 : x ≠ 0) (hsqf : Squarefree x) :
    sigma 1 x = ∏ p ∈ x.primeFactors, (p + 1) := by
  rw [sigma_eq_prod_factorization hx0]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he1 : x.factorization p = 1 := by
    have hpos : 0 < x.factorization p := hpr.factorization_pos_of_dvd hx0 (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    have hge2 : 2 ≤ x.factorization p := by omega
    have hp2 : p * p ∣ x := by
      have h1 : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
      have h2 : p ^ 2 ∣ p ^ x.factorization p := Nat.pow_dvd_pow p hge2
      simpa [sq] using dvd_trans h2 h1
    exact not_isUnit_of_prime hpr (hsqf p hp2)
  rw [he1, sigma_one_apply_prime_pow (i := 1) hpr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  ring

theorem main : H1 → H2 → OMA.R_mo_370047_R1_H2_R2.H4 := by
  intro h1 h2 x hodd hx1 hnsq hnp hpm y hnsqy hlt hnot3 hsqf hqmod3 hcard heq
  have hx0 : x ≠ 0 := by omega
  have hoddy : Odd y := odd_sigma_odd_sq hodd
  have hp_mod3 : ∀ p ∈ x.primeFactors, p = 3 ∨ p % 3 = 2 := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ^ 2 + p + 1 ∣ y := sigma_sq_factor_dvd hsqf hp
    by_cases hp3 : p = 3
    · exact Or.inl hp3
    · right
      have hne0 : p % 3 ≠ 0 := by
        intro h0
        have := hpr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hne1 : p % 3 ≠ 1 := by
        intro h1m
        have h3dvd : 3 ∣ p ^ 2 + p + 1 := by
          refine ⟨3 * (p / 3) ^ 2 + 3 * (p / 3) + 1, ?_⟩
          have : p = 3 * (p / 3) + 1 := by omega
          nlinarith
        exact hnot3 (dvd_trans h3dvd hdvd)
      omega
  have hcard2 : 2 ≤ x.primeFactors.card := two_le_card_primeFactors hx1 hnp hsqf
  obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < x.primeFactors.card)
  have hsigx : sigma 1 x = ∏ p ∈ x.primeFactors, (p + 1) := sigma_squarefree_eq_prod hx0 hsqf
  have hpair_dvd : (p1 + 1) * (p2 + 1) ∣ sigma 1 x := by
    rw [hsigx]
    have hsub : ({p1, p2} : Finset ℕ) ⊆ x.primeFactors := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hprod_eq : ∏ q ∈ ({p1, p2} : Finset ℕ), (q + 1) = (p1 + 1) * (p2 + 1) := by
      rw [Finset.prod_pair hne12]
    rw [← hprod_eq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h8_dvd : 8 ∣ sigma 1 y := by
    rw [heq]
    have h2p1 : 2 ∣ p1 + 1 := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hp1
      have hox := Nat.odd_iff.mp hodd
      have hp1m : p1 % 2 = 1 := by
        by_contra h
        have h2p : p1 % 2 = 0 := by omega
        have : (p1 * k) % 2 = 0 := by rw [Nat.mul_mod, h2p]; simp
        omega
      omega
    have h2p2 : 2 ∣ p2 + 1 := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hp2
      have hox := Nat.odd_iff.mp hodd
      have hp2m : p2 % 2 = 1 := by
        by_contra h
        have h2p : p2 % 2 = 0 := by omega
        have : (p2 * k) % 2 = 0 := by rw [Nat.mul_mod, h2p]; simp
        omega
      omega
    have h4sig : 4 ∣ sigma 1 x := dvd_trans (mul_dvd_mul h2p1 h2p2) hpair_dvd
    obtain ⟨c, hc⟩ := h4sig
    exact ⟨x * c, by rw [hc]; ring⟩
  have h9_dvd : 9 ∣ sigma 1 y := by
    rw [heq]
    rcases hp_mod3 p1 hp1 with rfl | h1m
    · have h2m : p2 % 3 = 2 := by
        rcases hp_mod3 p2 hp2 with rfl | h
        · exact absurd rfl hne12
        · exact h
      have h3x : 3 ∣ x := Nat.dvd_of_mem_primeFactors hp1
      have h3s : 3 ∣ sigma 1 x := by
        have h3p2 : 3 ∣ p2 + 1 := by omega
        exact dvd_trans h3p2 (dvd_trans (dvd_mul_left (p2 + 1) (3 + 1)) hpair_dvd)
      obtain ⟨a, ha⟩ := h3x
      obtain ⟨b, hb⟩ := h3s
      exact ⟨2 * a * b, by rw [hb, ha]; ring⟩
    · rcases hp_mod3 p2 hp2 with rfl | h2m
      · have h3x : 3 ∣ x := Nat.dvd_of_mem_primeFactors hp2
        have h3s : 3 ∣ sigma 1 x := by
          have h3p1 : 3 ∣ p1 + 1 := by omega
          exact dvd_trans h3p1 (dvd_trans (dvd_mul_right (p1 + 1) (3 + 1)) hpair_dvd)
        obtain ⟨a, ha⟩ := h3x
        obtain ⟨b, hb⟩ := h3s
        exact ⟨2 * a * b, by rw [hb, ha]; ring⟩
      · have h3p1 : 3 ∣ p1 + 1 := by omega
        have h3p2 : 3 ∣ p2 + 1 := by omega
        have h9s : 9 ∣ sigma 1 x := dvd_trans (mul_dvd_mul h3p1 h3p2) hpair_dvd
        obtain ⟨c, hc⟩ := h9s
        exact ⟨2 * x * c, by rw [hc]; ring⟩
  have h72_dvd : 72 ∣ sigma 1 y := by
    have hcop89 : Nat.Coprime 8 9 := by decide
    exact hcop89.mul_dvd_of_dvd_of_dvd h8_dvd h9_dvd
  by_cases h3x : 3 ∣ x
  · obtain ⟨m, hm⟩ := h3x
    have hnot3m : ¬ 3 ∣ m := by
      intro h3m
      have h9x : 3 * 3 ∣ x := by rw [hm]; exact mul_dvd_mul_left 3 h3m
      exact not_isUnit_of_prime Nat.prime_three (hsqf 3 h9x)
    have hm201 : 201 < m := (hpm 3 m hm Nat.prime_three hnot3m).1
    have hx603 : 603 < x := by omega
    have h13y : 13 ∣ y := by
      have hmem3 : 3 ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ⟨m, hm⟩, hx0⟩
      simpa using sigma_sq_factor_dvd hsqf hmem3
    exact h1 x hodd hx603 hnsq hnp hsqf ⟨m, hm⟩ hp_mod3 hpm hoddy h13y hnsqy hlt hnot3 hqmod3 hcard h72_dvd heq
  · have hp_mod3_2 : ∀ p ∈ x.primeFactors, p % 3 = 2 := by
      intro p hp
      rcases hp_mod3 p hp with rfl | h
      · exact absurd (Nat.dvd_of_mem_primeFactors hp) h3x
      · exact h
    exact h2 x hodd hx1 hnsq hnp hsqf h3x hp_mod3_2 hpm hoddy hnsqy hlt hnot3 hqmod3 hcard h72_dvd heq

end OMA.R_mo_370047_R1_H2_R2_H4_R1
