import OMAReductions.R_mo_370047_R1_H2_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic

open ArithmeticFunction

namespace OMA.R_mo_370047_R1_H2_R2_H2_R1

/-- Case x squarefree: no prime factor of x is ≡ 1 (mod 3), y is odd, and 72 ∣ σ(y). -/
def H1 : Prop :=
  ∀ x : ℕ, Odd x → 1 < x → ¬ IsSquare x → ¬ x.Prime → Squarefree x →
    (∀ p ∈ x.primeFactors, p = 3 ∨ p % 3 = 2) →
    (∀ p m : ℕ, x = p * m → p.Prime → ¬ p ∣ m → 201 < m ∧ p < (sigma 1 (m ^ 2)) ^ 4) →
    let y := sigma 1 (x ^ 2)
    Odd y → ¬ IsSquare y → sigma 1 y < 2 * y → ¬ 3 ∣ y → 5 ∣ y →
    5 ≤ y.primeFactors.card → 72 ∣ sigma 1 y → sigma 1 y ≠ 2 * x * sigma 1 x

/-- Case x not squarefree: y is odd, 4 ∣ σ(y), and every prime factor p ≡ 1 (mod 3)
    of x has v_p(x) ≢ 1 (mod 3). -/
def H2 : Prop :=
  ∀ x : ℕ, Odd x → 1 < x → ¬ IsSquare x → ¬ x.Prime → ¬ Squarefree x →
    (∀ p ∈ x.primeFactors, p % 3 = 1 → x.factorization p % 3 ≠ 1) →
    (∀ p m : ℕ, x = p * m → p.Prime → ¬ p ∣ m → 201 < m ∧ p < (sigma 1 (m ^ 2)) ^ 4) →
    let y := sigma 1 (x ^ 2)
    Odd y → ¬ IsSquare y → sigma 1 y < 2 * y → ¬ 3 ∣ y → 5 ∣ y →
    5 ≤ y.primeFactors.card → 4 ∣ sigma 1 y → sigma 1 y ≠ 2 * x * sigma 1 x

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

lemma odd_of_dvd_odd {a b : ℕ} (hodd : Odd b) (hdvd : a ∣ b) : Odd a := by
  rw [Nat.odd_iff]
  obtain ⟨k, hk⟩ := hdvd
  have hbo := Nat.odd_iff.mp hodd
  by_contra h
  have h2a : a % 2 = 0 := by omega
  have : (a * k) % 2 = 0 := by rw [Nat.mul_mod, h2a]; simp
  omega

lemma odd_sigma_odd_sq {x : ℕ} (hodd : Odd x) : Odd (sigma 1 (x ^ 2)) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hodd
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  rw [sigma_eq_prod_factorization hx2]
  refine Finset.prod_induction _ (fun n => Odd n) (fun _ _ ha hb => ha.mul hb) odd_one ?_
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := odd_of_dvd_odd hodd (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp))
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

lemma two_dvd_sigma_of_odd_not_sq {x : ℕ} (hodd : Odd x) (hnsq : ¬ IsSquare x) :
    2 ∣ sigma 1 x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hodd
  have hex : ∃ p ∈ x.primeFactors, Odd (x.factorization p) := by
    by_contra hall
    push_neg at hall
    apply hnsq
    refine ⟨∏ p ∈ x.primeFactors, p ^ (x.factorization p / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    have hfac := (Nat.prod_factorization_pow_eq_self hx0).symm
    conv_lhs => rw [hfac]
    apply Finset.prod_congr rfl
    intro p hp
    have hev : Even (x.factorization p) := Nat.not_odd_iff_even.mp (hall p hp)
    rw [← pow_add]
    congr 1
    obtain ⟨k, hk⟩ := hev
    omega
  obtain ⟨p, hp, hodd_e⟩ := hex
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := odd_of_dvd_odd hodd (Nat.dvd_of_mem_primeFactors hp)
  have h2sp : 2 ∣ sigma 1 (p ^ (x.factorization p)) := by
    rw [sigma_one_apply_prime_pow hpr]
    obtain ⟨k, hk⟩ := hodd_e
    rw [hk]
    have hsum : (∑ i ∈ Finset.range (2 * k + 2), p ^ i) % 2 = 0 := by
      clear hk
      induction k with
      | zero =>
        simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
        have := Nat.odd_iff.mp hpodd
        omega
      | succ k ih =>
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        have hp1 : p ^ (2 * k + 2) % 2 = 1 := by
          rw [Nat.pow_mod, Nat.odd_iff.mp hpodd, one_pow]; rfl
        have hp2 : p ^ (2 * k + 3) % 2 = 1 := by
          rw [Nat.pow_mod, Nat.odd_iff.mp hpodd, one_pow]; rfl
        rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega]
        omega
    exact Nat.dvd_of_mod_eq_zero hsum
  rw [sigma_eq_prod_factorization hx0]
  exact dvd_trans h2sp (Finset.dvd_prod_of_mem _ hp)

lemma sigma_prime_even_pow_mod3_eq1 {p e : ℕ} (hp : p.Prime) (h1 : p % 3 = 1) :
    sigma 1 (p ^ (2 * e)) % 3 = (2 * e + 1) % 3 := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have hp1 : p ^ (2 * k + 1) % 3 = 1 := by rw [Nat.pow_mod, h1, one_pow]; rfl
    have hp2 : p ^ (2 * k + 2) % 3 = 1 := by rw [Nat.pow_mod, h1, one_pow]; rfl
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    omega

lemma prime_mod3_exp_ne1 {x : ℕ} (hx0 : x ≠ 0) (hnot3 : ¬ 3 ∣ sigma 1 (x ^ 2)) :
    ∀ p ∈ x.primeFactors, p % 3 = 1 → x.factorization p % 3 ≠ 1 := by
  intro p hp hp1 he1
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hp_mem2 : p ∈ (x ^ 2).primeFactors := by
    rw [Nat.primeFactors_pow x (by norm_num)]; exact hp
  have hexp : (x ^ 2).factorization p = 2 * x.factorization p := by
    rw [Nat.factorization_pow]; rfl
  have h3sp : 3 ∣ sigma 1 (p ^ ((x ^ 2).factorization p)) := by
    rw [hexp]
    have hmod := sigma_prime_even_pow_mod3_eq1 hpr hp1 (e := x.factorization p)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  apply hnot3
  rw [sigma_eq_prod_factorization hx2]
  exact dvd_trans h3sp (Finset.dvd_prod_of_mem _ hp_mem2)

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

theorem main : H1 → H2 → OMA.R_mo_370047_R1_H2_R2.H2 := by
  intro h1 h2 x hodd hx1 hnsq hnp hpm y hnsqy hlt hnot3 h5y hcard heq
  have hx0 : x ≠ 0 := by omega
  have hoddy : Odd y := odd_sigma_odd_sq hodd
  have hcond3 : ∀ p ∈ x.primeFactors, p % 3 = 1 → x.factorization p % 3 ≠ 1 :=
    prime_mod3_exp_ne1 hx0 hnot3
  by_cases hsqf : Squarefree x
  · have hp_mod3 : ∀ p ∈ x.primeFactors, p = 3 ∨ p % 3 = 2 := by
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have he1 : x.factorization p = 1 := by
        have hpos : 0 < x.factorization p := hpr.factorization_pos_of_dvd hx0 (Nat.dvd_of_mem_primeFactors hp)
        by_contra hne
        have hge2 : 2 ≤ x.factorization p := by omega
        have hp2 : p * p ∣ x := by
          have h1d : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
          have h2d : p ^ 2 ∣ p ^ x.factorization p := Nat.pow_dvd_pow p hge2
          simpa [sq] using dvd_trans h2d h1d
        exact not_isUnit_of_prime hpr (hsqf p hp2)
      by_cases hp3 : p = 3
      · exact Or.inl hp3
      · right
        have hne0 : p % 3 ≠ 0 := by
          intro h0
          have := hpr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
          omega
        have hne1 : p % 3 ≠ 1 := fun h1m => hcond3 p hp h1m (by omega)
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
      have hprod_eq : ∏ q ∈ ({p1, p2} : Finset ℕ), (q + 1) = (p1 + 1) * (p2 + 1) :=
        Finset.prod_pair hne12
      rw [← hprod_eq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have h8_dvd : 8 ∣ sigma 1 y := by
      rw [heq]
      have h2p1 : 2 ∣ p1 + 1 := by
        have := Nat.odd_iff.mp (odd_of_dvd_odd hodd (Nat.dvd_of_mem_primeFactors hp1))
        omega
      have h2p2 : 2 ∣ p2 + 1 := by
        have := Nat.odd_iff.mp (odd_of_dvd_odd hodd (Nat.dvd_of_mem_primeFactors hp2))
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
    exact h1 x hodd hx1 hnsq hnp hsqf hp_mod3 hpm hoddy hnsqy hlt hnot3 h5y hcard h72_dvd heq
  · have h4_dvd : 4 ∣ sigma 1 y := by
      rw [heq]
      obtain ⟨c, hc⟩ := two_dvd_sigma_of_odd_not_sq hodd hnsq
      exact ⟨x * c, by rw [hc]; ring⟩
    exact h2 x hodd hx1 hnsq hnp hsqf hcond3 hpm hoddy hnsqy hlt hnot3 h5y hcard h4_dvd heq

end OMA.R_mo_370047_R1_H2_R2_H2_R1
