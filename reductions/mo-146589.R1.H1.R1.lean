import OMAReductions.R_mo_146589_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient

open ArithmeticFunction

namespace OMA.R_mo_146589_R1_H1_R1

/-- Case e = 1, p = 2: odd m > 4 with 4 ∤ σ(m) and m·φ(m) ≡ 1 (mod 3). -/
def H1 : Prop :=
  ∀ m : ℕ, 4 < m → Odd m → ¬ 4 ∣ sigma 1 m → (m * m.totient) % 3 = 1 →
    ¬ ((m * 2) * Nat.totient (m * 2) ≡ 2 [MOD sigma 1 (m * 2)])

/-- Case e = 1, p ≡ 1 (mod 4): σ(m) must be odd (all p ≡ 3 mod 4 eliminated). -/
def H2 : Prop :=
  ∀ m p : ℕ, 2 < m → p.Prime → p % 4 = 1 → m.Coprime p → Odd (sigma 1 m) →
    p + 1 ∣ 2 * (m * m.totient - 1) →
    ¬ ((m * p) * Nat.totient (m * p) ≡ 2 [MOD sigma 1 (m * p)])

/-- Case e = 2: 4 ∤ σ(m). -/
def H3 : Prop :=
  ∀ m p : ℕ, 2 < m → p.Prime → m.Coprime p → ¬ 4 ∣ sigma 1 m →
    (let a := m * m.totient; p ^ 2 + p + 1 ∣ 3 * a ^ 2 + 6 * a + 4) →
    ¬ ((m * p ^ 2) * Nat.totient (m * p ^ 2) ≡ 2 [MOD sigma 1 (m * p ^ 2)])

/-- Case e = 3: every odd prime p is eliminated (4 ∣ σ(p^3)), forcing p = 2,
    odd m with 4 ∤ σ(m), and m·φ(m) ≡ 1 (mod 15). -/
def H4 : Prop :=
  ∀ m : ℕ, 2 < m → Odd m → ¬ 4 ∣ sigma 1 m → (m * m.totient) % 15 = 1 →
    ¬ ((m * 2 ^ 3) * Nat.totient (m * 2 ^ 3) ≡ 2 [MOD sigma 1 (m * 2 ^ 3)])

lemma four_dvd_n_mul_totient {m p e : ℕ} (hm : 2 < m) (hp : p.Prime)
    (hcop : m.Coprime p) (he : 1 ≤ e) :
    4 ∣ (m * p ^ e) * Nat.totient (m * p ^ e) := by
  have h1 : 2 ∣ m.totient := even_iff_two_dvd.mp (Nat.totient_even hm)
  have h2 : 2 ∣ p ^ e * (p ^ e).totient := by
    by_cases hp2 : p = 2
    · subst hp2
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    · have hodd : Odd p := hp.odd_of_ne_two hp2
      have hpe : (p ^ e).totient = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp (by omega)
      rw [hpe]
      have hd : 2 ∣ p - 1 := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k, by omega⟩
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  have htot : Nat.totient (m * p ^ e) = m.totient * (p ^ e).totient :=
    Nat.totient_mul (hcop.pow_right e)
  rw [htot]
  have hrew : m * p ^ e * (m.totient * (p ^ e).totient) =
      (m * m.totient) * (p ^ e * (p ^ e).totient) := by ring
  rw [hrew]
  obtain ⟨k1, hk1⟩ := dvd_mul_of_dvd_right h1 m
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 * k2, by rw [hk1, hk2]; ring⟩

lemma not_four_dvd_sigma {m p e : ℕ} (hm : 2 < m) (hp : p.Prime)
    (hcop : m.Coprime p) (he : 1 ≤ e)
    (hcong : (m * p ^ e) * Nat.totient (m * p ^ e) ≡ 2 [MOD sigma 1 (m * p ^ e)]) :
    ¬ 4 ∣ sigma 1 (m * p ^ e) := by
  intro h4
  have hmod4 : (m * p ^ e) * Nat.totient (m * p ^ e) ≡ 2 [MOD 4] :=
    Nat.ModEq.of_dvd h4 hcong
  have hdvd4 : 4 ∣ (m * p ^ e) * Nat.totient (m * p ^ e) :=
    four_dvd_n_mul_totient hm hp hcop he
  rw [Nat.ModEq] at hmod4
  have h0 : ((m * p ^ e) * Nat.totient (m * p ^ e)) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd4
  omega

lemma sigma_prime_one {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (p := p) (i := 1) hp
  simpa [Finset.sum_range_succ, add_comm] using this

lemma sigma_prime_three {p : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ 3) = (p + 1) * (p ^ 2 + 1) := by
  have := sigma_one_apply_prime_pow (p := p) (i := 3) hp
  rw [this]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_146589_R1.H1 := by
  intro h1 h2 h3 h4 m p e hm hp hcop hgt hdisj hcong
  have he_pos : 1 ≤ e := by
    rcases hdisj with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hnot4 : ¬ 4 ∣ sigma 1 (m * p ^ e) := not_four_dvd_sigma hm hp hcop he_pos hcong
  have hsig_mul : sigma 1 (m * p ^ e) = sigma 1 m * sigma 1 (p ^ e) :=
    isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)
  have hnot4_m : ¬ 4 ∣ sigma 1 m := by
    intro h4m
    exact hnot4 (hsig_mul ▸ dvd_mul_of_dvd_left h4m _)
  rcases hdisj with ⟨rfl, hdvd⟩ | ⟨rfl, hdvd⟩ | ⟨rfl, hdvd⟩
  · -- e = 1
    simp only [pow_one] at hgt hcong hnot4 hsig_mul
    have hsp : sigma 1 p = p + 1 := sigma_prime_one hp
    by_cases hp2 : p = 2
    · subst hp2
      have hm4 : 4 < m := by omega
      have hodd_m : Odd m := Nat.odd_iff.mpr (by
        have hgc := Nat.Coprime.gcd_eq_one hcop
        have : m % 2 ≠ 0 := by
          intro h0
          have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero h0
          have h2g : 2 ∣ Nat.gcd m 2 := Nat.dvd_gcd h2m (dvd_refl 2)
          omega
        omega)
      have h3_dvd : 3 ∣ sigma 1 (m * 2) := by
        rw [hsig_mul, hsp]
        exact dvd_mul_left 3 _
      have hmod3 : (m * 2) * Nat.totient (m * 2) ≡ 2 [MOD 3] :=
        Nat.ModEq.of_dvd h3_dvd hcong
      have htot2 : Nat.totient (m * 2) = m.totient := by
        rw [Nat.totient_mul hcop, Nat.totient_two, mul_one]
      rw [htot2, Nat.ModEq] at hmod3
      have ha3 : (m * m.totient) % 3 = 1 := by
        have : (m * 2 * m.totient) % 3 = (2 * (m * m.totient)) % 3 := by ring_nf
        omega
      exact h1 m hm4 hodd_m hnot4_m ha3 hcong
    · have hodd_p : Odd p := hp.odd_of_ne_two hp2
      have hp_mod4 : p % 4 = 1 := by
        obtain ⟨k, hk⟩ := hodd_p
        by_contra hne
        have h4p : 4 ∣ p + 1 := by omega
        exact hnot4 (hsig_mul ▸ hsp ▸ dvd_mul_of_dvd_right h4p _)
      have hodd_sigm : Odd (sigma 1 m) := by
        rw [Nat.odd_iff]
        by_contra hne
        have h2m : 2 ∣ sigma 1 m := Nat.dvd_of_mod_eq_zero (by omega)
        have h2p : 2 ∣ p + 1 := by omega
        obtain ⟨a, ha⟩ := h2m
        obtain ⟨b, hb⟩ := h2p
        apply hnot4
        rw [hsig_mul, hsp, ha, hb]
        exact ⟨a * b, by ring⟩
      exact h2 m p hm hp hp_mod4 hcop hodd_sigm hdvd hcong
  · -- e = 2
    exact h3 m p hm hp hcop hnot4_m hdvd hcong
  · -- e = 3
    have hsp3 : sigma 1 (p ^ 3) = (p + 1) * (p ^ 2 + 1) := sigma_prime_three hp
    by_cases hp2 : p = 2
    · subst hp2
      have hodd_m : Odd m := Nat.odd_iff.mpr (by
        have hgc := Nat.Coprime.gcd_eq_one hcop
        have : m % 2 ≠ 0 := by
          intro h0
          have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero h0
          have h2g : 2 ∣ Nat.gcd m 2 := Nat.dvd_gcd h2m (dvd_refl 2)
          omega
        omega)
      have h15_dvd : 15 ∣ sigma 1 (m * 2 ^ 3) := by
        rw [hsig_mul, hsp3]
        exact dvd_mul_left 15 _
      have hmod15 : (m * 2 ^ 3) * Nat.totient (m * 2 ^ 3) ≡ 2 [MOD 15] :=
        Nat.ModEq.of_dvd h15_dvd hcong
      have htot8 : Nat.totient (m * 2 ^ 3) = m.totient * 4 := by
        rw [Nat.totient_mul (hcop.pow_right 3)]
        have : Nat.totient (2 ^ 3) = 4 := by decide
        rw [this]
      rw [htot8, Nat.ModEq] at hmod15
      have ha15 : (m * m.totient) % 15 = 1 := by
        have hrew : m * 2 ^ 3 * (m.totient * 4) = 32 * (m * m.totient) := by ring
        rw [hrew] at hmod15
        omega
      exact h4 m hm hodd_m hnot4_m ha15 hcong
    · exfalso
      have hodd_p : Odd p := hp.odd_of_ne_two hp2
      obtain ⟨k, hk⟩ := hodd_p
      have h4p : 4 ∣ (p + 1) * (p ^ 2 + 1) := by
        have h1 : 2 ∣ p + 1 := ⟨k + 1, by omega⟩
        have h2 : 2 ∣ p ^ 2 + 1 := ⟨2 * k ^ 2 + 2 * k + 1, by rw [hk]; ring⟩
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        exact ⟨a * b, by rw [ha, hb]; ring⟩
      exact hnot4 (hsig_mul ▸ hsp3 ▸ dvd_mul_of_dvd_right h4p _)

end OMA.R_mo_146589_R1_H1_R1
