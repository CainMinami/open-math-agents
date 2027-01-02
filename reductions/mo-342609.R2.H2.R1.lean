import OMAReductions.R_mo_342609_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic

open ArithmeticFunction

namespace OMA.R_mo_342609_R2_H2_R1

/-- Case n = u: eliminates a and n completely, reducing to σ(u) ≠ u + φ(u)
    with σ(u) odd and 8 ∣ φ(u). -/
def H1 : Prop :=
  ∀ u : ℕ, Odd u → IsSquare u → 3 ≤ u.primeFactors.card →
    Odd (sigma 1 u) → 8 ∣ u.totient → sigma 1 u ≠ u + u.totient

/-- Case n < u and a = 0: forces 3·n ≤ u, u + φ(u) < σ(u), and
    σ(u) + n + φ(n) ≡ 2 (mod 4). -/
def H2 : Prop :=
  ∀ u n : ℕ, Odd u → IsSquare u → 3 ≤ u.primeFactors.card →
    Odd n → 1 < n → n ∣ u → 3 * n ≤ u →
    Odd (sigma 1 u) → 8 ∣ u.totient → u + u.totient < sigma 1 u →
    (sigma 1 u + (n + n.totient)) % 4 = 2 →
    sigma 1 u + (n + n.totient) ≠ 2 * (u + u.totient)

/-- Case n < u and 1 ≤ a: forces 3·n ≤ u, u + φ(u) < σ(u),
    (n + φ(n)) % 4 = σ(u) % 4, and the exact 2-adic difference identity. -/
def H3 : Prop :=
  ∀ u n a : ℕ, Odd u → IsSquare u → 3 ≤ u.primeFactors.card →
    Odd n → 1 < n → n ∣ u → 3 * n ≤ u → 1 ≤ a →
    Odd (sigma 1 u) → 8 ∣ u.totient → u + u.totient < sigma 1 u →
    (n + n.totient) % 4 = sigma 1 u % 4 →
    2 ^ (a + 1) * (sigma 1 u - (u + u.totient)) ≠ sigma 1 u - (n + n.totient)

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

lemma totient_prod_coprime {S : Finset ℕ} {f : ℕ → ℕ}
    (hcop : (S : Set ℕ).Pairwise (fun a b => (f a).Coprime (f b))) :
    Nat.totient (∏ a ∈ S, f a) = ∏ a ∈ S, Nat.totient (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : (f a).Coprime (∏ b ∈ s, f b) := by
      refine Nat.Coprime.prod_right fun b hb => ?_
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    rw [Nat.totient_mul hcop_a, ih]
    exact hcop.mono (Finset.subset_insert a s)

lemma odd_of_dvd_odd {a b : ℕ} (hodd : Odd b) (hdvd : a ∣ b) : Odd a := by
  rw [Nat.odd_iff]
  obtain ⟨k, hk⟩ := hdvd
  have hbo := Nat.odd_iff.mp hodd
  by_contra h
  have h2a : a % 2 = 0 := by omega
  have : (a * k) % 2 = 0 := by rw [Nat.mul_mod, h2a]; simp
  omega

lemma odd_sigma_of_odd_sq {u : ℕ} (hodd : Odd u) (hsq : IsSquare u) : Odd (sigma 1 u) := by
  obtain ⟨s, rfl⟩ := hsq
  have hs_odd : Odd s := odd_of_dvd_odd hodd ⟨s, rfl⟩
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs_odd
  have hss : s * s = s ^ 2 := (sq s).symm
  rw [hss]
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  rw [sigma_eq_prod_factorization hs2]
  refine Finset.prod_induction _ (fun n => Odd n) (fun _ _ ha hb => ha.mul hb) odd_one ?_
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := odd_of_dvd_odd hs_odd (hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp))
  have hexp : (s ^ 2).factorization p = 2 * s.factorization p := by
    rw [Nat.factorization_pow]; rfl
  rw [hexp, sigma_one_apply_prime_pow hpr, Nat.odd_iff]
  induction (s.factorization p) with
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

lemma eight_dvd_totient_of_odd_card3 {u : ℕ} (hodd : Odd u) (hcard : 3 ≤ u.primeFactors.card) :
    8 ∣ u.totient := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hodd
  have hfac : u = ∏ p ∈ u.primeFactors, p ^ (u.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hu0).symm
  have htot : u.totient = ∏ p ∈ u.primeFactors, Nat.totient (p ^ (u.factorization p)) := by
    conv_lhs => rw [hfac]
    refine totient_prod_coprime fun p hp q hq hne => ?_
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _
  have h2_each : ∀ p ∈ u.primeFactors, 2 ∣ Nat.totient (p ^ (u.factorization p)) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpodd : Odd p := odd_of_dvd_odd hodd (Nat.dvd_of_mem_primeFactors hp)
    have hepos : 0 < u.factorization p :=
      hpr.factorization_pos_of_dvd hu0 (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime_pow hpr hepos]
    have h2p : 2 ∣ p - 1 := by
      obtain ⟨k, hk⟩ := hpodd
      exact ⟨k, by omega⟩
    exact dvd_mul_of_dvd_right h2p _
  have hpow_dvd : 2 ^ u.primeFactors.card ∣ u.totient := by
    rw [htot]
    have : 2 ^ u.primeFactors.card = ∏ _p ∈ u.primeFactors, 2 := (Finset.prod_const 2).symm
    rw [this]
    exact Finset.prod_dvd_prod_of_dvd _ _ h2_each
  exact dvd_trans (Nat.pow_dvd_pow 2 hcard) hpow_dvd

theorem main : H1 → H2 → H3 → OMA.R_mo_342609_R2.H2 := by
  intro h1 h2 h3 u n a hodd hsq hcard hoddn hn1 hndvd heq
  have hu0 : u ≠ 0 := by rintro rfl; simp at hodd
  have hodd_sig : Odd (sigma 1 u) := odd_sigma_of_odd_sq hodd hsq
  have h8tot : 8 ∣ u.totient := eight_dvd_totient_of_odd_card3 hodd hcard
  have hu_mod4 : u % 4 = 1 := by
    obtain ⟨s, rfl⟩ := hsq
    have hs_odd : Odd s := odd_of_dvd_odd hodd ⟨s, rfl⟩
    obtain ⟨k, hk⟩ := hs_odd
    rw [hk]
    have : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by ring
    omega
  by_cases hnu : n = u
  · subst hnu
    have hpow_pos : 0 < 2 ^ (a + 1) - 1 := by
      have : 2 ≤ 2 ^ (a + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hmul_eq : (2 ^ (a + 1) - 1) * sigma 1 n = (2 ^ (a + 1) - 1) * (n + n.totient) := by
      have h1_le : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hr : (2 ^ (a + 1) - 1) * (n + n.totient) + (n + n.totient) = 2 ^ (a + 1) * (n + n.totient) := by
        zify [h1_le]; ring
      omega
    exact h1 n hodd hsq hcard hodd_sig h8tot (Nat.eq_of_mul_eq_mul_left hpow_pos hmul_eq)
  · obtain ⟨q, hq⟩ := hndvd
    have hq_ge3 : 3 ≤ q := by
      have hq_odd : Odd q := odd_of_dvd_odd hodd ⟨n, by linarith⟩
      have hq_ne1 : q ≠ 1 := by intro h; subst h; simp at hq; exact hnu hq.symm
      obtain ⟨t, ht⟩ := hq_odd
      omega
    have h3n : 3 * n ≤ u := by nlinarith
    have hntot_lt : n.totient < n := Nat.totient_lt n (by omega)
    have hsig_gt : u < sigma 1 u := by
      have h1 : 1 ∈ u.divisors := Nat.one_mem_divisors.mpr hu0
      have hu_mem : u ∈ u.divisors := Nat.mem_divisors.mpr ⟨dvd_refl u, hu0⟩
      have hu_ne1 : 1 ≠ u := by omega
      rw [sigma_apply]
      have hsub : ({1, u} : Finset ℕ) ⊆ u.divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun d => d ^ 1) hsub
      simp only [Finset.sum_pair hu_ne1, pow_one] at hle ⊢
      omega
    have hnt_lt_sig : n + n.totient < sigma 1 u := by omega
    have hpow_ge2 : 2 ≤ 2 ^ (a + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hdiff_id : 2 ^ (a + 1) * sigma 1 u + (n + n.totient) =
        2 ^ (a + 1) * (u + u.totient) + sigma 1 u := by
      have h1 : (2 ^ (a + 1) - 1) * sigma 1 u + sigma 1 u = 2 ^ (a + 1) * sigma 1 u := by
        have h1_le : 1 ≤ 2 ^ (a + 1) := by omega
        zify [h1_le]; ring
      omega
    have hlt_sig : u + u.totient < sigma 1 u := by
      by_contra hge
      have hle : sigma 1 u ≤ u + u.totient := by omega
      have : 2 ^ (a + 1) * sigma 1 u ≤ 2 ^ (a + 1) * (u + u.totient) := Nat.mul_le_mul_left _ hle
      omega
    rcases a with _ | a'
    · -- a = 0
      simp only [zero_add, pow_one] at heq
      have hmod4 : (sigma 1 u + (n + n.totient)) % 4 = 2 := by
        have htot4 : u.totient % 4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4 ∣ 8) h8tot)
        omega
      exact h2 u n hodd hsq hcard hoddn hn1 ⟨q, hq⟩ h3n hodd_sig h8tot hlt_sig hmod4 (by omega)
    · -- 1 ≤ a' + 1
      have h4pow : 4 ∣ 2 ^ (a' + 1 + 1) := by
        have : 2 ^ 2 ∣ 2 ^ (a' + 1 + 1) := Nat.pow_dvd_pow 2 (by omega)
        simpa using this
      have hmod4 : (n + n.totient) % 4 = sigma 1 u % 4 := by
        obtain ⟨k, hk⟩ := h4pow
        have hcong := congr_arg (· % 4) hdiff_id
        simp only [hk, mul_assoc, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hcong
        omega
      have hsub_eq : 2 ^ (a' + 1 + 1) * (sigma 1 u - (u + u.totient)) = sigma 1 u - (n + n.totient) := by
        zify [le_of_lt hlt_sig, le_of_lt hnt_lt_sig] at hdiff_id ⊢
        linarith
      exact h3 u n (a' + 1) hodd hsq hcard hoddn hn1 ⟨q, hq⟩ h3n (by omega)
        hodd_sig h8tot hlt_sig hmod4 hsub_eq

end OMA.R_mo_342609_R2_H2_R1
