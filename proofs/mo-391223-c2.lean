import OMAStatements.S_mo_391223_c2

namespace OMA.S_mo_391223_c2

private lemma pow_one_add_mul_dvd {p r a : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hodd : p ≠ 2) :
    ∃ b : ℕ, (1 + a * p ^ r) ^ p = 1 + a * p ^ (r + 1) + b * p ^ (r + 2) := by
  have hbin := add_pow (a * p ^ r) 1 p
  rw [add_comm] at hbin
  rw [hbin]
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  have hp_sub : p = (p - 1) + 1 := by omega
  have hterm1 : a * p ^ r * p = a * p ^ (r + 1) := by rw [pow_succ]; ring
  have hdvd : p ^ (r + 2) ∣
      ∑ x ∈ Finset.range (p - 1),
        (a * p ^ r) ^ (x + 1 + 1) * (p.choose (x + 1 + 1) : ℕ) := by
    apply Finset.dvd_sum
    intro x hx
    simp only [Finset.mem_range] at hx
    simp only [mul_pow, ← pow_mul]
    by_cases hx0 : x = 0
    · subst hx0
      have hch : p ∣ p.choose 2 := hp.dvd_choose_self (by omega) (by omega)
      obtain ⟨c, hc⟩ := hch
      have hle : r + 2 ≤ r * 2 + 1 := by omega
      have h1 : p ^ (r + 2) ∣ p ^ (r * 2) * p := by
        rw [← pow_succ]
        exact pow_dvd_pow p hle
      rw [hc]
      refine dvd_trans h1 ?_
      refine ⟨a ^ 2 * c, ?_⟩
      ring
    · have hx1 : 1 ≤ x := by omega
      have hle : r + 2 ≤ r * (x + 1 + 1) := by nlinarith
      have h1 : p ^ (r + 2) ∣ p ^ (r * (x + 1 + 1)) := pow_dvd_pow p hle
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
  obtain ⟨b, hb⟩ := hdvd
  refine ⟨b, ?_⟩
  have hsplit : ∑ x ∈ Finset.range p, (a * p ^ r) ^ (x + 1) * (p.choose (x + 1) : ℕ) =
      (∑ x ∈ Finset.range (p - 1), (a * p ^ r) ^ (x + 1 + 1) * (p.choose (x + 1 + 1) : ℕ)) +
      a * p ^ r * p := by
    conv_lhs => rw [hp_sub, Finset.sum_range_succ']
    simp [← hp_sub]
  linarith [hsplit, hb, hterm1]

private lemma pow_one_add_mul_general {p r a q : ℕ} (hr : 1 ≤ r) :
    ∃ b : ℕ, (1 + a * p ^ r) ^ q = 1 + q * a * p ^ r + b * p ^ (r + 1) := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨b, hb⟩ := ih
    rw [pow_succ, hb]
    have h2 : p ^ (r + 1) ∣ q * a ^ 2 * p ^ (2 * r) + b * a * p ^ (r + 1 + r) := by
      apply dvd_add
      · exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _
    obtain ⟨c, hc⟩ := h2
    refine ⟨b + c, ?_⟩
    have hp1 : p ^ (2 * r) = p ^ r * p ^ r := by rw [← pow_add]; congr 1; omega
    have hp2 : p ^ (r + 1 + r) = p ^ (r + 1) * p ^ r := by rw [pow_add]
    rw [hp1, hp2] at hc
    nlinarith

private lemma pow_prime_pow_form {p g : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hg : 1 ≤ g) (hd1 : p ∣ g - 1) (hd2 : ¬ p ^ 2 ∣ g - 1) :
    ∀ e : ℕ, ∃ u : ℕ, ¬ p ∣ u ∧ g ^ (p ^ e) = 1 + u * p ^ (e + 1) := by
  intro e
  induction e with
  | zero =>
    obtain ⟨u, hu⟩ := hd1
    refine ⟨u, ?_, ?_⟩
    · intro hpu
      obtain ⟨v, rfl⟩ := hpu
      apply hd2
      exact ⟨v, by rw [hu]; ring⟩
    · simp only [pow_zero, pow_one]
      have : g = 1 + (g - 1) := by omega
      rw [this, hu]
      ring
  | succ e ih =>
    obtain ⟨u, hu, heq⟩ := ih
    rw [pow_succ, pow_mul, heq]
    obtain ⟨b, hb⟩ := pow_one_add_mul_dvd hp (by omega : 1 ≤ e + 1) hodd (a := u)
    refine ⟨u + b * p, ?_, ?_⟩
    · intro hdvd
      apply hu
      have h1 : p ∣ b * p := dvd_mul_left p b
      exact (Nat.dvd_add_left h1).mp hdvd
    · rw [hb]
      have hp1 : p ^ (e + 1 + 1 + 1) = p * p ^ (e + 1 + 1) := by rw [pow_succ]; ring
      rw [hp1]
      ring

private lemma pow_dvd_sub_one_iff {p g d D : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hg : 1 ≤ g) (hd1 : p ∣ g - 1) (hd2 : ¬ p ^ 2 ∣ g - 1) (hD : 1 ≤ D) (hd : 0 < d) :
    p ^ D ∣ g ^ d - 1 ↔ p ^ (D - 1) ∣ d := by
  let e := d.factorization p
  have hpe : p ^ e ∣ d := Nat.ordProj_dvd d p
  obtain ⟨q, hq⟩ := hpe
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hq; omega
    · exact hpos
  have hndvd_q : ¬ p ∣ q := by
    intro hdiv
    have hsucc : p ^ (e + 1) ∣ d := by
      obtain ⟨r, rfl⟩ := hdiv
      exact ⟨r, by rw [hq, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hd.ne').mp hsucc
    omega
  obtain ⟨u, hu, hform⟩ := pow_prime_pow_form hp hodd hg hd1 hd2 e
  have hgd : g ^ d = (g ^ (p ^ e)) ^ q := by rw [hq, pow_mul]
  rw [hgd, hform]
  obtain ⟨b, hb⟩ := pow_one_add_mul_general (p := p) (r := e + 1) (a := u) (q := q) (by omega)
  rw [hb]
  have hsub : 1 + q * u * p ^ (e + 1) + b * p ^ (e + 1 + 1) - 1 =
      (q * u + b * p) * p ^ (e + 1) := by
    rw [add_assoc, Nat.add_sub_cancel_left]
    have : p ^ (e + 1 + 1) = p * p ^ (e + 1) := by rw [pow_succ]; ring
    rw [this]
    ring
  rw [hsub]
  have hndvd_qu : ¬ p ∣ (q * u + b * p) := by
    intro hdiv
    have hqu : p ∣ q * u := (Nat.dvd_add_left (dvd_mul_left p b)).mp hdiv
    rcases hp.dvd_mul.mp hqu with hq' | hu'
    · exact hndvd_q hq'
    · exact hu hu'
  constructor
  · intro hDvd
    by_cases hle : D ≤ e + 1
    · have : D - 1 ≤ e := by omega
      exact dvd_trans (pow_dvd_pow p this) (by rw [hq]; exact dvd_mul_right _ _)
    · exfalso
      have hge : e + 2 ≤ D := by omega
      have h2 : p ^ (e + 2) ∣ (q * u + b * p) * p ^ (e + 1) :=
        dvd_trans (pow_dvd_pow p hge) hDvd
      have hpow_pos : 0 < p ^ (e + 1) := pow_pos hp.pos _
      have h3 : p ∣ q * u + b * p := by
        rw [show p ^ (e + 2) = p * p ^ (e + 1) by rw [pow_succ]; ring] at h2
        exact (mul_dvd_mul_iff_right hpow_pos.ne').mp h2
      exact hndvd_qu h3
  · intro hDvd
    have hle : D - 1 ≤ e := (hp.pow_dvd_iff_le_factorization hd.ne').mp hDvd
    have hle' : D ≤ e + 1 := by omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow p hle') _

private lemma part1 (p g D m n : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hg : 1 ≤ g)
    (hd1 : p ∣ g - 1) (hd2 : ¬ p ^ 2 ∣ g - 1) (hD : 1 ≤ D) :
    g ^ m ≡ g ^ n [MOD p ^ D] ↔ m ≡ n [MOD p ^ (D - 1)] := by
  have hcop_g : Nat.Coprime g p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro hpg
    obtain ⟨k, hk⟩ := hd1
    have h1 : p ∣ 1 := by
      have : g = 1 + p * k := by omega
      exact (Nat.dvd_add_left (dvd_mul_right p k)).mp (this ▸ hpg)
    exact hp.not_dvd_one h1
  have hcop_pow : ∀ k, Nat.Coprime (g ^ k) (p ^ D) := fun k => (hcop_g.pow_left k).pow_right D
  wlog hmn : n ≤ m generalizing m n
  · rw [Nat.ModEq.comm, Nat.ModEq.comm (a := m)]
    exact this n m (by omega)
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp [Nat.ModEq.refl]
  have hdiff_pos : 0 < m - n := by omega
  have hgm : g ^ m = g ^ n * g ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  have h1 : g ^ m ≡ g ^ n [MOD p ^ D] ↔ g ^ (m - n) ≡ 1 [MOD p ^ D] := by
    rw [hgm]
    constructor
    · intro h
      have h' : g ^ n * g ^ (m - n) ≡ g ^ n * 1 [MOD p ^ D] := by simpa using h
      exact Nat.ModEq.cancel_left_of_coprime (hcop_pow n).symm h'
    · intro h
      simpa using h.mul_left (g ^ n)
  have h2 : g ^ (m - n) ≡ 1 [MOD p ^ D] ↔ p ^ D ∣ g ^ (m - n) - 1 := by
    have hge1 : 1 ≤ g ^ (m - n) := Nat.one_le_pow _ _ hg
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hge1]
  have h3 : m ≡ n [MOD p ^ (D - 1)] ↔ p ^ (D - 1) ∣ m - n := by
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hmn]
  rw [h1, h2, h3]
  exact pow_dvd_sub_one_iff hp hodd hg hd1 hd2 hD hdiff_pos

private lemma pow_dvd_step_ge2 {p r a : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    p ^ (r + 1) ∣ (1 + a * p ^ r) ^ p - 1 := by
  have hbin := add_pow (a * p ^ r) 1 p
  rw [add_comm] at hbin
  rw [hbin, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_tsub_cancel_right]
  apply Finset.dvd_sum
  intro x _
  simp only [one_pow, mul_one, mul_pow, ← pow_mul]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [zero_add, pow_one, mul_one, Nat.choose_one_right, Nat.cast_id]
    have : p ^ (r + 1) = p ^ r * p := by rw [pow_succ]
    rw [this]
    refine ⟨a, ?_⟩
    ring
  · have hx1 : 1 ≤ x := by omega
    have hle : r + 1 ≤ r * (x + 1) := by nlinarith
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow p hle) _) _

private lemma part2 (p g D : ℕ) (hp : p.Prime) (hg : 1 ≤ g) (hd2 : p ^ 2 ∣ g - 1) (hD : 3 ≤ D) :
    g ^ (p ^ (D - 2)) ≡ g ^ 0 [MOD p ^ D] ∧ ¬ (p ^ (D - 2) ≡ 0 [MOD p ^ (D - 1)]) := by
  constructor
  · have hind : ∀ k : ℕ, p ^ (k + 2) ∣ g ^ (p ^ k) - 1 := by
      intro k
      induction k with
      | zero => simpa using hd2
      | succ k ih =>
        obtain ⟨a, ha⟩ := ih
        have hge : 1 ≤ g ^ (p ^ k) := Nat.one_le_pow _ _ hg
        have heq : g ^ (p ^ k) = 1 + a * p ^ (k + 2) := by
          linarith [Nat.sub_add_cancel hge, ha]
        rw [show p ^ (k + 1) = p ^ k * p by rw [pow_succ], pow_mul, heq]
        have hstep := pow_dvd_step_ge2 (p := p) (r := k + 2) (a := a) hp (by omega)
        simpa [add_assoc] using hstep
    have hDvd := hind (D - 2)
    have hsub : D - 2 + 2 = D := by omega
    rw [hsub] at hDvd
    have hge1 : 1 ≤ g ^ (p ^ (D - 2)) := Nat.one_le_pow _ _ hg
    rw [pow_zero, Nat.ModEq.comm, Nat.modEq_iff_dvd' hge1]
    exact hDvd
  · intro hmod
    have hdvd : p ^ (D - 1) ∣ p ^ (D - 2) := Nat.modEq_zero_iff_dvd.mp hmod
    have hle : p ^ (D - 1) ≤ p ^ (D - 2) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : p ^ (D - 2) < p ^ (D - 1) :=
      Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega

end OMA.S_mo_391223_c2

theorem OMA.solution : type_of% @OMA.S_mo_391223_c2.main :=
  ⟨OMA.S_mo_391223_c2.part1, OMA.S_mo_391223_c2.part2⟩
