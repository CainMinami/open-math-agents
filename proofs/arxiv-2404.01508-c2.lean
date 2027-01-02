import OMAStatements.S_arxiv_2404_01508_c2

namespace OMA.P_arxiv_2404_01508_c2

open OMA.S_arxiv_2404_01508_c2

-- Clear-denominator helpers for unit-fraction equations in ℚ
private lemma rat_eq3_iff {a x y z : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ((4 : ℚ) / a = 1 / x + 1 / y + 1 / z) ↔ 4 * x * y * z = a * (y * z + x * z + x * y) := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  constructor
  · intro h
    have hq : (4 : ℚ) * x * y * z = a * (y * z + x * z + x * y) := by
      field_simp [ha', hx', hy', hz'] at h; linarith
    exact_mod_cast hq
  · intro h
    have hq : (4 : ℚ) * x * y * z = a * (y * z + x * z + x * y) := by exact_mod_cast h
    field_simp [ha', hx', hy', hz']; linarith

private lemma typeA_eq_iff {a d u v : ℕ} (ha : 0 < a) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    ((4 : ℚ) / a = 1 / (d * u) + 1 / (d * v) + 1 / (d * u * v)) ↔
      4 * d * u * v = a * (1 + u + v) := by
  have h1 : 0 < d * u := Nat.mul_pos hd hu
  have h2 : 0 < d * v := Nat.mul_pos hd hv
  have h3 : 0 < d * u * v := Nat.mul_pos h1 hv
  have he := rat_eq3_iff ha h1 h2 h3
  have hmul : 4 * (d * u) * (d * v) * (d * u * v) = d ^ 2 * u * v * (4 * d * u * v) := by ring
  have hmul2 : a * ((d * v) * (d * u * v) + (d * u) * (d * u * v) + (d * u) * (d * v)) =
      d ^ 2 * u * v * (a * (1 + u + v)) := by ring
  constructor
  · intro h
    have h' : (4 : ℚ) / a = 1 / ((d * u : ℕ) : ℚ) + 1 / ((d * v : ℕ) : ℚ) + 1 / ((d * u * v : ℕ) : ℚ) := by
      push_cast; exact h
    have hn := he.mp h'
    rw [hmul, hmul2] at hn
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d ^ 2 * u * v) hn
  · intro h
    have hn : 4 * (d * u) * (d * v) * (d * u * v) =
        a * ((d * v) * (d * u * v) + (d * u) * (d * u * v) + (d * u) * (d * v)) := by
      rw [hmul, hmul2, h]
    have h' := he.mpr hn
    push_cast at h'; exact h'

private lemma typeB_eq_iff {a d u v : ℕ} (ha : 0 < a) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    ((4 : ℚ) / a = 1 / (d * u * v) + 1 / (d * u * a) + 1 / (d * v * a)) ↔
      4 * d * u * v = a + u + v := by
  have h1 : 0 < d * u * v := Nat.mul_pos (Nat.mul_pos hd hu) hv
  have h2 : 0 < d * u * a := Nat.mul_pos (Nat.mul_pos hd hu) ha
  have h3 : 0 < d * v * a := Nat.mul_pos (Nat.mul_pos hd hv) ha
  have he := rat_eq3_iff ha h1 h2 h3
  have hmul : 4 * (d * u * v) * (d * u * a) * (d * v * a) =
      d ^ 2 * u * v * a * a * (4 * d * u * v) := by ring
  have hmul2 : a * ((d * u * a) * (d * v * a) + (d * u * v) * (d * v * a) + (d * u * v) * (d * u * a)) =
      d ^ 2 * u * v * a * a * (a + u + v) := by ring
  constructor
  · intro h
    have h' : (4 : ℚ) / a = 1 / ((d * u * v : ℕ) : ℚ) + 1 / ((d * u * a : ℕ) : ℚ) + 1 / ((d * v * a : ℕ) : ℚ) := by
      push_cast; exact h
    have hn := he.mp h'
    rw [hmul, hmul2] at hn
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d ^ 2 * u * v * a * a) hn
  · intro h
    have hn : 4 * (d * u * v) * (d * u * a) * (d * v * a) =
        a * ((d * u * a) * (d * v * a) + (d * u * v) * (d * v * a) + (d * u * v) * (d * u * a)) := by
      rw [hmul, hmul2, h]
    have h' := he.mpr hn
    push_cast at h'; exact h'

private lemma typeC_eq_iff {a u v w : ℕ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    ((4 : ℚ) / a = 1 / (u * v) + 1 / (u * w * a) + 1 / (v * w * a)) ↔
      4 * u * v * w = u + v + w * a := by
  have h1 : 0 < u * v := Nat.mul_pos hu hv
  have h2 : 0 < u * w * a := Nat.mul_pos (Nat.mul_pos hu hw) ha
  have h3 : 0 < v * w * a := Nat.mul_pos (Nat.mul_pos hv hw) ha
  have he := rat_eq3_iff ha h1 h2 h3
  have hmul : 4 * (u * v) * (u * w * a) * (v * w * a) =
      u * v * w * a * a * (4 * u * v * w) := by ring
  have hmul2 : a * ((u * w * a) * (v * w * a) + (u * v) * (v * w * a) + (u * v) * (u * w * a)) =
      u * v * w * a * a * (u + v + w * a) := by ring
  constructor
  · intro h
    have h' : (4 : ℚ) / a = 1 / ((u * v : ℕ) : ℚ) + 1 / ((u * w * a : ℕ) : ℚ) + 1 / ((v * w * a : ℕ) : ℚ) := by
      push_cast; exact h
    have hn := he.mp h'
    rw [hmul, hmul2] at hn
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < u * v * w * a * a) hn
  · intro h
    have hn : 4 * (u * v) * (u * w * a) * (v * w * a) =
        a * ((u * w * a) * (v * w * a) + (u * v) * (v * w * a) + (u * v) * (u * w * a)) := by
      rw [hmul, hmul2, h]
    have h' := he.mpr hn
    push_cast at h'; exact h'

private lemma rat_eq2_iff {num den y z : ℕ} (hden : 0 < den) (hy : 0 < y) (hz : 0 < z) :
    ((num : ℚ) / den = 1 / y + 1 / z) ↔ num * y * z = den * (y + z) := by
  have hd' : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  constructor
  · intro h
    have hq : (num : ℚ) * y * z = den * (y + z) := by field_simp [hd', hy', hz'] at h; linarith
    exact_mod_cast hq
  · intro h
    have hq : (num : ℚ) * y * z = den * (y + z) := by exact_mod_cast h
    field_simp [hd', hy', hz']; linarith

-- (0a) Theorem 3
private lemma theorem3 (n : ℕ) (hodd : Odd n) (_h5 : 5 ≤ n) (h3 : ¬ 3 ∣ n) :
    n ^ 2 ≡ 1 [MOD 24] := by
  obtain ⟨k, rfl⟩ := hodd
  have h8 : (2 * k + 1) ^ 2 ≡ 1 [MOD 8] := by
    rw [Nat.ModEq, sq, show (2 * k + 1) * (2 * k + 1) = 4 * k * (k + 1) + 1 by ring]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show 4 * (m + m) * (m + m + 1) + 1 = 8 * (m * (2 * m + 1)) + 1 by ring]; omega
    · rw [show 4 * (2 * m + 1) * (2 * m + 1 + 1) + 1 = 8 * ((2 * m + 1) * (m + 1)) + 1 by ring]; omega
  have h3m : (2 * k + 1) ^ 2 ≡ 1 [MOD 3] := by
    rw [Nat.ModEq]
    have : (2 * k + 1) % 3 = 1 ∨ (2 * k + 1) % 3 = 2 := by omega
    rcases this with h | h <;> rw [sq, Nat.mul_mod, h]
  rw [Nat.ModEq] at h8 h3m ⊢; omega

-- (0b) Theorem 4
private lemma theorem4 (p d : ℕ) (hp : 0 < p) (hd : 0 < d) :
    HasTypeBSolution p d ↔ ∃ n : ℕ, 0 < n ∧ ((4 * d * n : ℤ) - 1) ∣ ((p : ℤ) + n) := by
  constructor
  · rintro ⟨u, v, hu, hv, heq⟩
    have hn := (typeB_eq_iff hp hd hu hv).mp heq
    refine ⟨v, hv, (u : ℤ), ?_⟩
    have hz : (4 * d * u * v : ℤ) = (p : ℤ) + u + v := by exact_mod_cast hn
    linarith
  · rintro ⟨n, hn, q, hq⟩
    have h4dn_pos : (0 : ℤ) < 4 * d * n - 1 := by
      have : (1 : ℤ) ≤ (d : ℤ) * n := by exact_mod_cast Nat.mul_pos hd hn
      linarith
    have hq_pos : 0 < q := by nlinarith
    refine ⟨q.toNat, n, by omega, hn, ?_⟩
    have hq_eq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
    refine (typeB_eq_iff hp hd (by omega) hn).mpr ?_
    have hz : (4 * d * (q.toNat : ℤ) * n : ℤ) = (p : ℤ) + q.toNat + n := by
      rw [hq_eq]; linarith
    exact_mod_cast hz

-- (0c) Theorem 10
private lemma egyptian_of_order2_step {k d : ℕ} (hd : 0 < d)
    (he : EgyptianOrder2 (4 * d - 1) (k + d)) : EgyptianOrder3 (4 * k + 1) := by
  obtain ⟨y, z, hy, hz, hq⟩ := he
  have hkd : 0 < k + d := by omega
  have hn := (rat_eq2_iff hkd hy hz).mp hq
  refine ⟨k + d, (4 * k + 1) * y, (4 * k + 1) * z, hkd, by positivity, by positivity, ?_⟩
  refine (rat_eq3_iff (by omega) hkd (by positivity) (by positivity)).mpr ?_
  have hz' : ((4 * d : ℤ) - 1) * y * z = ((k : ℤ) + d) * (y + z) := by
    have hsub : ((4 * d - 1 : ℕ) : ℤ) = (4 * d : ℤ) - 1 := by omega
    have ht : ((4 * d - 1 : ℕ) : ℤ) * y * z = ((k : ℤ) + d) * (y + z) := by exact_mod_cast hn
    rwa [hsub] at ht
  have hgoal : (4 : ℤ) * (k + d) * ((4 * k + 1) * y) * ((4 * k + 1) * z) =
      (4 * k + 1) * (((4 * k + 1) * y) * ((4 * k + 1) * z) +
        (k + d) * ((4 * k + 1) * z) + (k + d) * ((4 * k + 1) * y)) := by
    linear_combination (4 * (k : ℤ) + 1) ^ 2 * hz'
  exact_mod_cast hgoal

private lemma egyptian_of_even {m : ℕ} (hm : 0 < m) (he : Even m) : EgyptianOrder3 m := by
  obtain ⟨k, rfl⟩ := he
  have hk : 0 < k := by omega
  refine ⟨k, 2 * k, 2 * k, hk, by omega, by omega, ?_⟩
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast; field_simp [hk']; ring

-- Clean mod 4 = 3 Egyptian identity: 4/(4k+3) = 1/(k+1) + 1/((k+1)(4k+3)) + ... wait:
-- 4/(4k+3) = 1/(k+2) + 1/((k+1)(k+2)) + 1/((k+1)(4k+3))!
-- Check: 1/(k+2) + 1/((k+1)(k+2)) = 1/(k+1); 1/(k+1) + 1/((k+1)(4k+3)) = (4k+4)/((k+1)(4k+3)) = 4/(4k+3)!
private lemma egyptian_mod4_3 (k : ℕ) : EgyptianOrder3 (4 * k + 3) := by
  refine ⟨k + 2, (k + 1) * (k + 2), (k + 1) * (4 * k + 3),
    by omega, by positivity, by positivity, ?_⟩
  refine (rat_eq3_iff (by omega) (by omega) (by positivity) (by positivity)).mpr ?_
  ring

private lemma egyptian_of_factorial_interval {M k : ℕ} (hM : 2 ≤ M)
    (hlo : M.factorial - M / 2 ≤ k) (hhi : k ≤ M.factorial - 1) :
    EgyptianOrder3 (4 * k + 1) := by
  have hfac_ge : M ≤ M.factorial := Nat.self_le_factorial M
  set d := M.factorial - k
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ M / 2 := by omega
  have hkd : k + d = M.factorial := by omega
  have h2d_le : 2 * d ≤ M := by omega
  have h1_dvd : 2 * d - 1 ∣ M.factorial := Nat.dvd_factorial (by omega) (by omega)
  have h2_dvd : 2 * d ∣ M.factorial := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨y, hy_eq⟩ := h1_dvd
  obtain ⟨z, hz_eq⟩ := h2_dvd
  have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hy_eq; exact (Nat.factorial_pos M).ne' hy_eq
  have hz_pos : 0 < z := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hz_eq; exact (Nat.factorial_pos M).ne' hz_eq
  refine egyptian_of_order2_step hd_pos ⟨y, z, hy_pos, hz_pos, ?_⟩
  refine (rat_eq2_iff (by omega) hy_pos hz_pos).mpr ?_
  rw [hkd]
  have hsum : (2 * d - 1) + 2 * d = 4 * d - 1 := by omega
  calc (4 * d - 1) * y * z
      = ((2 * d - 1) + 2 * d) * y * z := by rw [hsum]
    _ = ((2 * d - 1) * y) * z + ((2 * d) * z) * y := by ring
    _ = M.factorial * z + M.factorial * y := by rw [← hy_eq, ← hz_eq]
    _ = M.factorial * (y + z) := by ring

private lemma theorem10 (N : ℕ) : ∃ m : ℕ, 0 < m ∧ ∀ i < N, EgyptianOrder3 (m + i) := by
  set M := max 2 (2 * N + 2)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMN : N + 1 ≤ M / 2 := by
    have : 2 * N + 2 ≤ M := le_max_right _ _; omega
  set k0 := M.factorial - M / 2
  have hfac_aux : ∀ n : ℕ, 4 ≤ n → 2 * n ≤ n.factorial := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [Nat.factorial_succ]; nlinarith
  have hk0_pos : 0 < k0 := by
    by_cases h4 : 4 ≤ M
    · have := hfac_aux M h4; omega
    · have hM23 : M = 2 ∨ M = 3 := by omega
      rcases hM23 with h | h <;> (change 0 < M.factorial - M / 2; rw [h]; decide)
  refine ⟨4 * k0 + 1, by omega, fun i hi => ?_⟩
  set x := 4 * k0 + 1 + i
  by_cases hmod2 : x % 2 = 0
  · exact egyptian_of_even (by omega) ⟨x / 2, by omega⟩
  · by_cases hmod4 : x % 4 = 3
    · have : x = 4 * (x / 4) + 3 := by omega
      rw [this]; exact egyptian_mod4_3 (x / 4)
    · have hmod4_1 : x % 4 = 1 := by omega
      set k := x / 4
      have hx_eq : x = 4 * k + 1 := by omega
      rw [hx_eq]
      exact egyptian_of_factorial_interval hM2 (by omega) (by omega)

-- (1) Theorem 1 and Theorem 2
private lemma typeA_prime_properties {p d u v : ℕ} (hp : p.Prime)
    (ht : IsTypeATriple p d u v) (huv : u ≤ v) :
    Nat.Coprime u v ∧ IsTypeIITriple p (d * u) (d * v) (d * u * v) := by
  obtain ⟨hd, hu, hv, heq⟩ := ht
  have hnat : 4 * d * u * v = p * (1 + u + v) := (typeA_eq_iff hp.pos hd hu hv).mp heq
  have hdu_lt : d * u < p := by
    by_contra hge; push Not at hge
    have : 4 * p * v ≤ 4 * d * u * v := by nlinarith
    have : 1 + u + v ≤ 3 * v := by omega
    have : p * (1 + u + v) ≤ 3 * p * v := by nlinarith
    nlinarith
  have hnd_du : ¬ p ∣ d * u := fun h => by
    have := Nat.le_of_dvd (Nat.mul_pos hd hu) h; omega
  have hp_dv_v : p ∣ v := by
    have hp4 : p ∣ 4 * d * u * v := ⟨1 + u + v, hnat⟩
    have : p ∣ 4 * (d * u) * v := by ring_nf at hp4 ⊢; exact hp4
    rcases hp.dvd_mul.mp this with h4du | hv'
    · rcases hp.dvd_mul.mp h4du with h4 | hdu
      · have hple : p ≤ 4 := Nat.le_of_dvd (by norm_num) h4
        have hp23 : p = 2 ∨ p = 3 := by
          have hp2 := hp.two_le
          interval_cases p
          · left; rfl
          · right; rfl
          · exact absurd hp (by decide)
        rcases hp23 with rfl | rfl
        · have hd1 : d = 1 := by nlinarith
          have hu1 : u = 1 := by nlinarith
          subst hd1; subst hu1; exact ⟨1, by omega⟩
        · exact absurd h4 (by decide)
      · exact (hnd_du hdu).elim
    · exact hv'
  have hcop_du : Nat.Coprime p (d * u) := hp.coprime_iff_not_dvd.mpr hnd_du
  have hp_dv : p ∣ d * v := dvd_mul_of_dvd_right hp_dv_v d
  have hp_duv : p ∣ d * u * v := dvd_mul_of_dvd_right hp_dv_v (d * u)
  have hcop_uv : Nat.Coprime u v := by
    refine Nat.coprime_of_dvd fun q hq hqu hqv => ?_
    have hq_sum : q ∣ p * (1 + u + v) := ⟨4 * d * u * (v / q), by
      have : q * (v / q) = v := Nat.mul_div_cancel' hqv
      nlinarith⟩
    rcases hq.dvd_mul.mp hq_sum with hqp | hq1
    · have := (Nat.dvd_prime hp).mp hqp
      rcases this with rfl | rfl
      · exact hq.ne_one rfl
      · exact hnd_du (dvd_mul_of_dvd_right hqu d)
    · have : q ∣ 1 := by
        have h1 : q ∣ u + v := dvd_add hqu hqv
        exact (Nat.dvd_add_left h1).mp (by ring_nf at hq1 ⊢; exact hq1)
      exact hq.not_dvd_one this
  exact ⟨hcop_uv, Nat.mul_pos hd hu, Nat.mul_pos hd hv, Nat.mul_pos (Nat.mul_pos hd hu) hv, by simpa using heq, hcop_du, hp_dv, hp_duv⟩

private lemma theorem1_bwd (k : ℕ) :
    (∃ t w : ℕ, w ∣ k + 1 + t ∧ (3 + 4 * t) ∣ (w + 1)) → HasTypeASolution (4 * k + 1) := by
  rintro ⟨t, w, ⟨d, hd_eq⟩, ⟨n, hn_eq⟩⟩
  have hpos_k : 0 < k + 1 + t := by omega
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hd_eq; omega
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hd_eq; omega
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn_eq; omega
  refine ⟨d, w, n * (4 * k + 1), hd_pos, hw_pos, by positivity, ?_⟩
  refine (typeA_eq_iff (by omega) hd_pos hw_pos (by positivity)).mpr ?_
  have hwz : (w : ℤ) + 1 = (3 + 4 * t) * n := by exact_mod_cast hn_eq
  have hdz : (k : ℤ) + 1 + t = w * d := by exact_mod_cast hd_eq
  have hz : (4 * d * w * (n * (4 * k + 1)) : ℤ) = (4 * k + 1) * (1 + w + n * (4 * k + 1)) := by
    linear_combination (4 * (k : ℤ) + 1) * (-(4 * (n : ℤ) * hdz) - hwz)
  exact_mod_cast hz

private lemma theorem1_fwd (k : ℕ) (hp : (4 * k + 1).Prime) :
    HasTypeASolution (4 * k + 1) → ∃ t w : ℕ, w ∣ k + 1 + t ∧ (3 + 4 * t) ∣ (w + 1) := by
  rintro ⟨d, u, v, hd, hu, hv, heq⟩
  have hord : ∃ u' v', IsTypeATriple (4 * k + 1) d u' v' ∧ u' ≤ v' := by
    by_cases h : u ≤ v
    · exact ⟨u, v, ⟨hd, hu, hv, heq⟩, h⟩
    · exact ⟨v, u, ⟨hd, hv, hu, by rw [heq]; ring⟩, le_of_not_ge h⟩
  obtain ⟨u', v', ht', huv'⟩ := hord
  have hII := (typeA_prime_properties hp ht' huv').2
  have hp_v' : (4 * k + 1) ∣ v' := by
    rcases hp.dvd_mul.mp hII.2.2.2.2.2.1 with hpd | hpv
    · exact (hp.coprime_iff_not_dvd.mp hII.2.2.2.2.1 (dvd_mul_of_dvd_left hpd u')).elim
    · exact hpv
  obtain ⟨n, hn_eq⟩ := hp_v'
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn_eq; exact ht'.2.2.1.ne' hn_eq
  have hnat : 4 * d * u' * v' = (4 * k + 1) * (1 + u' + v') :=
    (typeA_eq_iff hp.pos hd ht'.2.1 ht'.2.2.1).mp ht'.2.2.2
  rw [hn_eq] at hnat
  have hkey : (4 * d * n - 1) * u' = 1 + n * (4 * k + 1) := by
    have hz : (4 * d * n * u' : ℤ) = 1 + u' + n * (4 * k + 1) := by
      have : ((4 * d * u' * ((4 * k + 1) * n) : ℕ) : ℤ) = (((4 * k + 1) * (1 + u' + (4 * k + 1) * n) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      nlinarith
    have h4dn : 1 ≤ 4 * d * n := by nlinarith [Nat.mul_pos hd hn_pos]
    have hz' : (((4 * d * n - 1) * u' : ℕ) : ℤ) = ((1 + n * (4 * k + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub h4dn]; push_cast; linarith
    exact_mod_cast hz'
  have h4dn : 1 ≤ 4 * d * n := by nlinarith [Nat.mul_pos hd hn_pos]
  have hkeyz : ((4 * d * n : ℤ) - 1) * u' = 1 + n * (4 * k + 1) := by
    have ht : (((4 * d * n - 1) * u' : ℕ) : ℤ) = ((1 + n * (4 * k + 1) : ℕ) : ℤ) := by exact_mod_cast hkey
    rw [Nat.cast_mul, Nat.cast_sub h4dn] at ht; push_cast at ht; linarith
  have h4du_gt : 4 * k + 1 < 4 * d * u' := by nlinarith
  have hmul4d : (4 * d * n - 1) * (4 * d * u' - (4 * k + 1)) = (4 * k + 1) + 4 * d := by
    have hz : ((4 * d * n : ℤ) - 1) * (4 * d * u' - (4 * k + 1)) = (4 * k + 1) + 4 * d := by
      linear_combination 4 * (d : ℤ) * hkeyz
    have hz' : (((4 * d * n - 1) * (4 * d * u' - (4 * k + 1)) : ℕ) : ℤ) = (((4 * k + 1) + 4 * d : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub h4dn, Nat.cast_sub h4du_gt.le]; push_cast; linarith
    exact_mod_cast hz'
  set c := 4 * d * u' - (4 * k + 1)
  have hc_mod : c % 4 = 3 := by
    have hc_eq' : c + (4 * k + 1) = 4 * (d * u') := by dsimp [c]; rw [Nat.sub_add_cancel h4du_gt.le]; ring
    omega
  set t := c / 4
  have hc_eq : c = 3 + 4 * t := by omega
  have h34n : 1 ≤ n * (3 + 4 * t) := Nat.mul_pos hn_pos (by omega)
  refine ⟨t, n * (3 + 4 * t) - 1, ?_, ?_⟩
  · refine ⟨d, ?_⟩
    rw [hc_eq] at hmul4d
    have ht : (((4 * d * n - 1) * (3 + 4 * t) : ℕ) : ℤ) = (((4 * k + 1) + 4 * d : ℕ) : ℤ) := by exact_mod_cast hmul4d
    rw [Nat.cast_mul, Nat.cast_sub h4dn] at ht; push_cast at ht
    have hz : (k : ℤ) + 1 + t = (n * (3 + 4 * t) - 1) * d := by linarith
    have hz' : ((k + 1 + t : ℕ) : ℤ) = (((n * (3 + 4 * t) - 1) * d : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub h34n]; push_cast; linarith
    exact_mod_cast hz'
  · refine ⟨n, ?_⟩
    have : n * (3 + 4 * t) - 1 + 1 = n * (3 + 4 * t) := Nat.sub_add_cancel h34n
    rw [this, mul_comm]

-- (2) Theorem 4 Type II conclusion for prime p
private lemma theorem4_typeII {p d u v : ℕ} (hp : p.Prime) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (heq : (4 : ℚ) / p = 1 / (d * u * v) + 1 / (d * u * p) + 1 / (d * v * p)) :
    IsTypeIITriple p (d * u * v) (d * u * p) (d * v * p) := by
  have hnat : 4 * d * u * v = p + u + v := (typeB_eq_iff hp.pos hd hu hv).mp heq
  have hp2 : 2 ≤ p := hp.two_le
  have hnd_d : ¬ p ∣ d := fun h => by
    have : p ≤ d := Nat.le_of_dvd hd h
    have : 4 * p * u * v ≤ 4 * d * u * v := by nlinarith
    have h1 : p ≤ p * u * v := by nlinarith [Nat.mul_pos hu hv]
    have h2 : u ≤ p * u * v := by nlinarith [Nat.mul_pos hp.pos hv]
    have h3 : v ≤ p * u * v := by nlinarith [Nat.mul_pos hp.pos hu]
    nlinarith
  have hnd_u : ¬ p ∣ u := fun h => by
    obtain ⟨u', rfl⟩ := h
    have hu' : 0 < u' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu; exact hu.ne rfl
    have hpv : p ∣ v := by
      have hd1 : p ∣ 4 * d * (p * u') * v := ⟨4 * d * u' * v, by ring⟩
      have hd2 : p ∣ p * (1 + u') + v := by
        have he' : p * (1 + u') + v = 4 * d * (p * u') * v := by linarith
        rwa [he']
      exact (Nat.dvd_add_right (dvd_mul_right p (1 + u'))).mp hd2
    obtain ⟨v', rfl⟩ := hpv
    have hv' : 0 < v' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hv; exact hv.ne rfl
    have hcancel : 4 * d * u' * v' * p = 1 + u' + v' :=
      Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    have h1 : 1 ≤ d * u' * v' * p := by nlinarith [Nat.mul_pos (Nat.mul_pos hd hu') (Nat.mul_pos hv' hp.pos)]
    have h2 : u' ≤ d * u' * v' * p := by nlinarith [Nat.mul_pos (Nat.mul_pos hd hv') hp.pos]
    have h3 : v' ≤ d * u' * v' * p := by nlinarith [Nat.mul_pos (Nat.mul_pos hd hu') hp.pos]
    nlinarith
  have hnd_v : ¬ p ∣ v := fun h => by
    obtain ⟨v', rfl⟩ := h
    have hv' : 0 < v' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hv; exact hv.ne rfl
    have hpu : p ∣ u := by
      have hd2 : p ∣ p * (1 + v') + u := by
        have he' : p * (1 + v') + u = 4 * d * u * (p * v') := by linarith
        rw [he']; exact ⟨4 * d * u * v', by ring⟩
      exact (Nat.dvd_add_right (dvd_mul_right p (1 + v'))).mp hd2
    exact hnd_u hpu
  have hcop : Nat.Coprime p (d * u * v) :=
    ((hp.coprime_iff_not_dvd.mpr hnd_d).mul_right (hp.coprime_iff_not_dvd.mpr hnd_u)).mul_right
      (hp.coprime_iff_not_dvd.mpr hnd_v)
  exact ⟨Nat.mul_pos (Nat.mul_pos hd hu) hv, Nat.mul_pos (Nat.mul_pos hd hu) hp.pos,
    Nat.mul_pos (Nat.mul_pos hd hv) hp.pos, by simpa using heq, hcop,
    dvd_mul_left p (d * u), dvd_mul_left p (d * v)⟩

-- (3) Theorem 5 and Corollary (Jacobi symbol!)
private lemma jacobiSym_pos_eq_one (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    jacobiSym (n : ℤ) (4 * d * n - 1) = 1 := by
  set m := 4 * d * n - 1
  have hdn : 1 ≤ d * n := Nat.mul_pos hd hn
  have h4dn_eq : 4 * d * n = 4 * (d * n) := by ring
  have h2dn_eq : 2 * d * n = 2 * (d * n) := by ring
  have hm_odd : Odd m := ⟨2 * d * n - 1, by dsimp [m]; omega⟩
  have hm_mod4 : m % 4 = 3 := by dsimp [m]; omega
  have aux : ∀ k : ℕ, 0 < k → k ∣ n → jacobiSym (k : ℤ) m = 1 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkn
      by_cases h1 : k = 1
      · subst h1; simp
      · by_cases hev : Even k
        · obtain ⟨k', hk'⟩ := hev
          have hk'_pos : 0 < k' := by omega
          have hm_mod8 : m % 8 = 7 := by
            have hd2 : 2 ∣ n := dvd_trans ⟨k', by omega⟩ hkn
            obtain ⟨n', rfl⟩ := hd2
            have hdn' : 1 ≤ d * n' := Nat.mul_pos hd (by omega)
            have : 4 * d * (2 * n') = 8 * (d * n') := by ring
            dsimp [m]; omega
          have h2 : jacobiSym (2 : ℤ) m = 1 := by
            rw [jacobiSym.at_two hm_odd]
            have hm8 : ((m : ℤ) : ZMod 8) = 7 := by
              change ((m : ℕ) : ZMod 8) = 7
              rw [← ZMod.natCast_mod, hm_mod8]; rfl
            change ZMod.χ₈ ((m : ℤ) : ZMod 8) = 1
            rw [hm8]; decide
          have hk'_dvd : k' ∣ n := dvd_trans ⟨2, by omega⟩ hkn
          have hrec := ih k' (by omega) hk'_pos hk'_dvd
          rw [show (k : ℤ) = 2 * (k' : ℤ) by exact_mod_cast (show k = 2 * k' by omega),
              jacobiSym.mul_left, h2, hrec, one_mul]
        · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hev
          have hm_modk : (m : ℤ) % (k : ℤ) = (-1 : ℤ) % (k : ℤ) := by
            have hkn' : (k : ℤ) ∣ 4 * (d : ℤ) * (n : ℤ) := by exact_mod_cast dvd_mul_of_dvd_right hkn (4 * d)
            have hm_z : (m : ℤ) = 4 * d * n - 1 := by
              have h4dn : 1 ≤ 4 * d * n := by nlinarith
              change ((4 * d * n - 1 : ℕ) : ℤ) = _; rw [Nat.cast_sub h4dn]; push_cast; rfl
            rw [hm_z, Int.emod_eq_emod_iff_emod_sub_eq_zero,
                show (4 * (d : ℤ) * n - 1) - (-1) = 4 * d * n by ring]
            exact Int.emod_eq_zero_of_dvd hkn'
          have hmod_eq : jacobiSym (m : ℤ) k = jacobiSym (-1 : ℤ) k :=
            jacobiSym.mod_left' hm_modk
          have hrec := jacobiSym.quadratic_reciprocity hk_odd hm_odd
          have hflip : jacobiSym (k : ℤ) m = (-1) ^ ((k / 2) * (m / 2)) * jacobiSym (m : ℤ) k := by
            have hsq : (-1 : ℤ) ^ ((k / 2) * (m / 2)) * (-1 : ℤ) ^ ((k / 2) * (m / 2)) = 1 := by
              rw [← mul_pow]; norm_num
            calc jacobiSym (k : ℤ) m
                = 1 * jacobiSym (k : ℤ) m := (one_mul _).symm
              _ = ((-1 : ℤ) ^ ((k / 2) * (m / 2)) * (-1 : ℤ) ^ ((k / 2) * (m / 2))) * jacobiSym (k : ℤ) m := by rw [hsq]
              _ = (-1 : ℤ) ^ ((k / 2) * (m / 2)) * ((-1 : ℤ) ^ ((k / 2) * (m / 2)) * jacobiSym (k : ℤ) m) := mul_assoc _ _ _
              _ = (-1 : ℤ) ^ ((k / 2) * (m / 2)) * jacobiSym (m : ℤ) k := by rw [hrec, ← mul_assoc, hsq, one_mul]
          rw [hflip, hmod_eq, jacobiSym.at_neg_one hk_odd]
          have hm2_odd : Odd (m / 2) := by
            obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero (show (m + 1) % 4 = 0 by omega)
            have ht_pos : 0 < t := by omega
            exact ⟨t - 1, by omega⟩
          have hchi : ZMod.χ₄ (k : ZMod 4) = (-1 : ℤ) ^ (k / 2) := by
            rw [ZMod.χ₄_nat_mod_four]
            obtain ⟨s, hs⟩ := hk_odd
            rw [hs]
            rcases Nat.even_or_odd s with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · have hm1 : (2 * (r + r) + 1) % 4 = 1 := by omega
              have hd1 : (2 * (r + r) + 1) / 2 = 2 * r := by omega
              rw [hm1, hd1, pow_mul]; norm_num
            · have hm3 : (2 * (2 * r + 1) + 1) % 4 = 3 := by omega
              have hd3 : (2 * (2 * r + 1) + 1) / 2 = 2 * r + 1 := by omega
              rw [hm3, hd3, pow_add, pow_mul]; norm_num
          rw [hchi]
          rw [← pow_add]
          obtain ⟨r, hr⟩ := hm2_odd
          have : k / 2 * (m / 2) + k / 2 = 2 * (k / 2 * (r + 1)) := by rw [hr]; ring
          rw [this, pow_mul]; norm_num
  exact aux n hn dvd_rfl

private lemma theorem5_cor (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    jacobiSym (-(n : ℤ)) (4 * d * n - 1) = -1 ∧
    ((4 * d * n - 1).Prime → jacobiSym (n : ℤ) (4 * d * n - 1) = 1) := by
  set m := 4 * d * n - 1
  have hdn : 1 ≤ d * n := Nat.mul_pos hd hn
  have h4dn_eq : 4 * d * n = 4 * (d * n) := by ring
  have h2dn_eq : 2 * d * n = 2 * (d * n) := by ring
  have hm_odd : Odd m := ⟨2 * d * n - 1, by dsimp [m]; omega⟩
  have hm_mod4 : m % 4 = 3 := by dsimp [m]; omega
  have hpos := jacobiSym_pos_eq_one d n hd hn
  refine ⟨?_, fun _ => hpos⟩
  rw [show -(n : ℤ) = (-1 : ℤ) * n by ring, jacobiSym.mul_left, hpos, mul_one,
      jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_mod_four, hm_mod4]
  norm_num

private lemma theorem5 (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    ¬ HasTypeBSolution (m ^ 2) d := by
  intro hB
  obtain ⟨n, hn, q, hq⟩ := (theorem4 (m ^ 2) d (pow_pos hm 2) hd).mp hB
  set M := 4 * d * n - 1
  have hdn : 1 ≤ d * n := Nat.mul_pos hd hn
  have hM_eq : (M : ℤ) = 4 * d * n - 1 := by
    change ((4 * d * n - 1 : ℕ) : ℤ) = _; rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
  have hM_pos : 0 < M := by nlinarith
  have hmod : ((m : ℤ) ^ 2) % (M : ℤ) = (-(n : ℤ)) % (M : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact Int.emod_eq_zero_of_dvd ⟨q, by rw [hM_eq]; push_cast at hq ⊢; linarith⟩
  have hj_neg : jacobiSym (-(n : ℤ)) M = -1 := (theorem5_cor d n hd hn).1
  have hj_eq : jacobiSym ((m : ℤ) ^ 2) M = jacobiSym (-(n : ℤ)) M :=
    jacobiSym.mod_left' (by exact hmod)
  have hcop : IsCoprime (m : ℤ) (M : ℤ) := by
    have hcop_n : Nat.Coprime n M := by
      refine Nat.coprime_of_dvd fun r hr hrn hrM => ?_
      have hr4 : r ∣ 4 * d * n := dvd_mul_of_dvd_right hrn (4 * d)
      have : r ∣ 1 := by
        have h1 : M + 1 = 4 * d * n := by nlinarith
        exact (Nat.dvd_add_right hrM).mp (h1 ▸ hr4)
      exact hr.not_dvd_one this
    have hcop_m2 : Nat.Coprime (m ^ 2) M := by
      refine Nat.coprime_of_dvd fun r hr hrm hrM => ?_
      have hr_sum : (r : ℤ) ∣ (m : ℤ) ^ 2 + n := by
        have hd1 : (r : ℤ) ∣ (M : ℤ) := by exact_mod_cast hrM
        exact dvd_trans hd1 ⟨q, by rw [hM_eq]; push_cast at hq ⊢; linarith⟩
      have hr_n : r ∣ n := by
        have h1 : (r : ℤ) ∣ (m : ℤ) ^ 2 := by exact_mod_cast hrm
        have h2 : (r : ℤ) ∣ (n : ℤ) := (dvd_add_right h1).mp hr_sum
        exact_mod_cast h2
      exact hr.not_dvd_one (hcop_n.gcd_eq_one ▸ Nat.dvd_gcd hr_n hrM)
    have hcop_m : Nat.Coprime m M := Nat.Coprime.coprime_dvd_left ⟨m, by ring⟩ hcop_m2
    exact (Nat.isCoprime_iff_coprime.mpr hcop_m)
  have hsq : jacobiSym ((m : ℤ) ^ 2) M = 1 :=
    jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  linarith

-- (4) Theorem 6 and Corollary
private lemma theorem6 (k : ℕ) :
    (∃ d : ℕ, 0 < d ∧ HasTypeBSolution (4 * k + 1) d) ↔
      ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ (a * b) ∣ (k + 1 + t) ∧ a + b = 3 + 4 * t := by
  constructor
  · rintro ⟨d, hd, hB⟩
    obtain ⟨n, hn, q, hq⟩ := (theorem4 (4 * k + 1) d (by omega) hd).mp hB
    have h4dn_pos : (0 : ℤ) < 4 * d * n - 1 := by have := Nat.mul_pos hd hn; linarith
    have hq_pos : 0 < q := by nlinarith
    have hsum : (4 * k + 1 : ℤ) + n = (4 * d * n - 1) * q := by push_cast at hq; linarith
    -- 4(k + d n^2 + d n) = (4 d n - 1)(q + n + 1)
    have h4eq : 4 * ((k : ℤ) + d * n ^ 2 + d * n) = (4 * d * n - 1) * (q + n + 1) := by linarith
    have hcop4 : IsCoprime (4 : ℤ) (4 * d * n - 1) := ⟨d * n, -1, by ring⟩
    have h4_dvd : (4 : ℤ) ∣ q + n + 1 := by
      have h1 : (4 : ℤ) ∣ (4 * d * n - 1) * (q + n + 1) := ⟨k + d * n ^ 2 + d * n, h4eq.symm⟩
      exact hcop4.dvd_of_dvd_mul_left h1
    obtain ⟨c, hc_eq⟩ := h4_dvd
    have hc_pos : 0 < c := by omega
    have hkc : (k : ℤ) + d * n ^ 2 + d * n = (4 * d * n - 1) * c := by
      have h4 := h4eq; rw [hc_eq] at h4; linarith
    set t := (c - 1).toNat
    have hc_t : c = t + 1 := by omega
    have hkt : (k : ℤ) + 1 + t = d * n * (3 + 4 * t - n) := by rw [hc_t] at hkc; linarith
    have h34_gt : (n : ℤ) < 3 + 4 * t := by nlinarith [Nat.mul_pos hd hn]
    set b := (3 + 4 * t - n : ℤ).toNat
    have hb_eq : (b : ℤ) = 3 + 4 * t - n := Int.toNat_of_nonneg (by omega)
    refine ⟨t, n, b, hn, by omega, ⟨d, ?_⟩, by omega⟩
    have hz : ((k + 1 + t : ℕ) : ℤ) = ((n * b * d : ℕ) : ℤ) := by
      push_cast; rw [hb_eq]; linarith
    exact_mod_cast hz
  · rintro ⟨t, a, b, ha, hb, ⟨d, hd_eq⟩, hab⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hd_eq; omega
    refine ⟨d, hd_pos, (theorem4 (4 * k + 1) d (by omega) hd_pos).mpr ⟨a, ha, ?_⟩⟩
    set q : ℤ := 3 + 4 * t - (a : ℤ)
    refine ⟨q, ?_⟩
    have hz1 : (k : ℤ) + 1 + t = a * b * d := by exact_mod_cast hd_eq
    have hz2 : (a : ℤ) + b = 3 + 4 * t := by exact_mod_cast hab
    push_cast; dsimp [q]; linear_combination 4 * (d : ℤ) * (a : ℤ) * hz2 + 4 * hz1

-- (5) Theorem 7
private lemma theorem7 (p : ℕ) (hp : p.Prime) :
    (HasTypeASolution p ↔
      ∃ d n : ℕ, 0 < d ∧ 0 < n ∧ ((4 * d * n : ℤ) - 1) ∣ ((p : ℤ) + 4 * d)) ∧
    (∀ d u v : ℕ, IsTypeATriple p d u v → u ≤ v →
      Nat.Coprime u v ∧ IsTypeIITriple p (d * u) (d * v) (d * u * v)) := by
  refine ⟨?_, fun d u v ht huv => typeA_prime_properties hp ht huv⟩
  constructor
  · rintro ⟨d, u, v, hd, hu, hv, heq⟩
    have hord : ∃ u' v', IsTypeATriple p d u' v' ∧ u' ≤ v' := by
      by_cases h : u ≤ v
      · exact ⟨u, v, ⟨hd, hu, hv, heq⟩, h⟩
      · exact ⟨v, u, ⟨hd, hv, hu, by rw [heq]; ring⟩, le_of_not_ge h⟩
    obtain ⟨u', v', ht', huv'⟩ := hord
    have hII := (typeA_prime_properties hp ht' huv').2
    have hpv' : p ∣ v' := by
      rcases hp.dvd_mul.mp hII.2.2.2.2.2.1 with hpd | hpv
      · exact (hp.coprime_iff_not_dvd.mp hII.2.2.2.2.1 (dvd_mul_of_dvd_left hpd u')).elim
      · exact hpv
    obtain ⟨n, hn_eq⟩ := hpv'
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn_eq; exact ht'.2.2.1.ne' hn_eq
    have hnat : 4 * d * u' * v' = p * (1 + u' + v') :=
      (typeA_eq_iff hp.pos hd ht'.2.1 ht'.2.2.1).mp ht'.2.2.2
    rw [hn_eq] at hnat
    have hcancel : 4 * d * u' * n = 1 + u' + p * n :=
      Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    refine ⟨d, n, hd, hn_pos, (4 * d * u' - p : ℤ), ?_⟩
    have hz : (4 * d * u' * n : ℤ) = 1 + u' + p * n := by exact_mod_cast hcancel
    linear_combination -4 * (d : ℤ) * hz
  · rintro ⟨d, n, hd, hn, c, hc⟩
    have h4dn_pos : (0 : ℤ) < 4 * d * n - 1 := by
      have : (1 : ℤ) ≤ (d : ℤ) * n := by exact_mod_cast Nat.mul_pos hd hn
      linarith
    have hc_pos : 0 < c := by nlinarith
    have hsum : (p : ℤ) + 4 * d = (4 * d * n - 1) * c := by linarith
    have h4d_dvd : (4 * d * n - 1 : ℤ) ∣ 4 * d * (1 + n * p) := ⟨c + p, by linarith⟩
    have hcop_4d : IsCoprime (4 * (d : ℤ)) (4 * d * n - 1) := ⟨n, -1, by ring⟩
    have hdvd_u : (4 * d * n - 1 : ℤ) ∣ (1 + (n : ℤ) * p) :=
      hcop_4d.symm.dvd_of_dvd_mul_left h4d_dvd
    obtain ⟨u, hu_eq⟩ := hdvd_u
    have hu_pos : 0 < u := by nlinarith
    refine ⟨d, u.toNat, n * p, hd, by omega, Nat.mul_pos hn hp.pos, ?_⟩
    refine (typeA_eq_iff hp.pos hd (by omega) (Nat.mul_pos hn hp.pos)).mpr ?_
    have hz : (4 * d * (u.toNat : ℤ) * (n * p) : ℤ) = p * (1 + u.toNat + n * p) := by
      rw [Int.toNat_of_nonneg hu_pos.le]; nlinarith
    exact_mod_cast hz

-- (6) Theorem 8
private lemma typeII_to_polyR {k : ℕ} (h : HasTypeIISolution (4 * k + 1)) :
    ∃ x y z t : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ((4 * k + 1 : ℕ) : ℤ) = polyR x y z t := by
  set p := 4 * k + 1
  obtain ⟨a, Y, Z, ha, hY, hZ, heq, hcop, ⟨b, hb_eq⟩, ⟨c, hc_eq⟩⟩ := h
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hb_eq; exact hY.ne' hb_eq
  have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hc_eq; exact hZ.ne' hc_eq
  have hnat := (rat_eq3_iff (by omega : 0 < p) ha hY hZ).mp heq
  rw [hb_eq, hc_eq] at hnat
  have hcancel : 4 * a * b * c = p * b * c + a * (b + c) := by
    have : p ^ 2 * (4 * a * b * c) = p ^ 2 * (p * b * c + a * (b + c)) := by linear_combination hnat
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < p) 2) this
  have ha_dvd : a ∣ b * c := by
    have hle : b + c ≤ 4 * b * c := by nlinarith [Nat.mul_pos hb_pos hc_pos]
    have : a ∣ p * (b * c) := ⟨4 * b * c - (b + c), by
      have h1 : a * (4 * b * c - (b + c)) + a * (b + c) = 4 * a * b * c := by
        rw [← mul_add, Nat.sub_add_cancel hle]; ring
      linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  set d1 := Nat.gcd a b with hd1_eq
  have hd1_pos : 0 < d1 := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨d2, hd2_eq⟩ := Nat.gcd_dvd_left a b
  obtain ⟨e1, he1_eq⟩ := Nat.gcd_dvd_right a b
  rw [← hd1_eq] at hd2_eq he1_eq
  have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hd2_eq; exact ha.ne' hd2_eq
  have he1_pos : 0 < e1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he1_eq; exact hb_pos.ne' he1_eq
  have hcop_d2_e1 : Nat.Coprime d2 e1 := by
    have := Nat.gcd_mul_left d1 d2 e1
    exact Nat.eq_of_mul_eq_mul_left hd1_pos (by
      calc d1 * Nat.gcd d2 e1 = Nat.gcd (d1 * d2) (d1 * e1) := this.symm
        _ = d1 := by rw [← hd2_eq, ← he1_eq, ← hd1_eq]
        _ = d1 * 1 := (mul_one d1).symm)
  have hd2_dvd_c : d2 ∣ c := by
    rw [hd2_eq, he1_eq] at ha_dvd
    have : d1 * d2 ∣ d1 * (e1 * c) := by convert ha_dvd using 1; ring
    exact hcop_d2_e1.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hd1_pos this)
  obtain ⟨e2, he2_eq⟩ := hd2_dvd_c
  have he2_pos : 0 < e2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he2_eq; exact hc_pos.ne' he2_eq
  have heq2 : 4 * d1 * d2 * e1 * e2 = p * e1 * e2 + d1 * e1 + d2 * e2 := by
    rw [hd2_eq, he1_eq, he2_eq] at hcancel
    have : d1 * d2 * (4 * d1 * d2 * e1 * e2) = d1 * d2 * (p * e1 * e2 + d1 * e1 + d2 * e2) := by
      linear_combination hcancel
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd1_pos hd2_pos) this
  have he1_dvd_e2 : e1 ∣ e2 := by
    have : e1 ∣ d2 * e2 := by
      have hsum : e1 ∣ p * e1 * e2 + d1 * e1 + d2 * e2 := by
        rw [← heq2]; exact ⟨4 * d1 * d2 * e2, by ring⟩
      have h12 : e1 ∣ p * e1 * e2 + d1 * e1 := dvd_add ⟨p * e2, by ring⟩ ⟨d1, by ring⟩
      exact (Nat.dvd_add_right h12).mp hsum
    exact hcop_d2_e1.symm.dvd_of_dvd_mul_left this
  obtain ⟨m, hm_eq⟩ := he1_dvd_e2
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; exact he2_pos.ne' hm_eq
  have heq3 : 4 * d1 * d2 * e1 * m = p * e1 * m + d1 + d2 * m := by
    rw [hm_eq] at heq2
    have : e1 * (4 * d1 * d2 * e1 * m) = e1 * (p * e1 * m + d1 + d2 * m) := by ring_nf at heq2 ⊢; linarith
    exact Nat.eq_of_mul_eq_mul_left he1_pos this
  have hm_dvd_d1 : m ∣ d1 := by
    have hsum : m ∣ p * e1 * m + d2 * m + d1 := by
      have : p * e1 * m + d2 * m + d1 = 4 * d1 * d2 * e1 * m := by linarith
      rw [this]; exact dvd_mul_left m _
    have h12 : m ∣ p * e1 * m + d2 * m := dvd_add (dvd_mul_left m _) (dvd_mul_left m _)
    exact (Nat.dvd_add_right h12).mp hsum
  obtain ⟨x, hx_eq⟩ := hm_dvd_d1
  have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hx_eq; exact hd1_pos.ne' hx_eq
  have heq4 : 4 * x * m * e1 * d2 = p * e1 + x + d2 := by
    rw [hx_eq] at heq3
    have : m * (4 * x * m * e1 * d2) = m * (p * e1 + x + d2) := by ring_nf at heq3 ⊢; linarith
    exact Nat.eq_of_mul_eq_mul_left hm_pos this
  -- e1 ∣ (x + d2)
  have he1_dvd : e1 ∣ x + d2 := by
    have hsum : e1 ∣ p * e1 + (x + d2) := by
      have : p * e1 + (x + d2) = 4 * x * m * e1 * d2 := by linarith
      rw [this]; exact ⟨4 * x * m * d2, by ring⟩
    exact (Nat.dvd_add_right (dvd_mul_left e1 p)).mp hsum
  obtain ⟨C, hC_eq⟩ := he1_dvd
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hC_eq; omega
  have hp_eq : (p : ℤ) = (4 * (x : ℤ) * m * e1 - 1) * C - 4 * (x : ℤ) ^ 2 * m := by
    have hz1 : (4 * x * m * e1 * d2 : ℤ) = p * e1 + x + d2 := by exact_mod_cast heq4
    have hz2 : (x : ℤ) + d2 = e1 * C := by exact_mod_cast hC_eq
    have he1z : (e1 : ℤ) ≠ 0 := by exact_mod_cast he1_pos.ne'
    have hmul : (e1 : ℤ) * (p : ℤ) = (e1 : ℤ) * ((4 * x * m * e1 - 1) * C - 4 * x ^ 2 * m) := by
      linear_combination (4 * (x : ℤ) * m * e1 - 1) * hz2 - hz1
    exact mul_left_cancel₀ he1z hmul
  have hC_mod : C % 4 = 3 := by
    have h4p : (p : ℤ) % 4 = 1 := by omega
    have hrhs : ((4 * (x : ℤ) * m * e1 - 1) * C - 4 * (x : ℤ) ^ 2 * m) % 4 = (-(C : ℤ)) % 4 := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact Int.emod_eq_zero_of_dvd ⟨x * m * e1 * C - x ^ 2 * m, by ring⟩
    omega
  refine ⟨x, m, e1, C / 4, hx_pos, hm_pos, he1_pos, ?_⟩
  unfold polyR
  rw [hp_eq, show (C : ℤ) = 3 + 4 * (C / 4 : ℕ) by omega]

private lemma polyR_to_typeII {k x y z t : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : (4 * k + 1).Prime) (hR : ((4 * k + 1 : ℕ) : ℤ) = polyR x y z t) :
    HasTypeIISolution (4 * k + 1) := by
  set p := 4 * k + 1
  unfold polyR at hR
  set c : ℤ := 3 + 4 * t
  have hcz_gt : (x : ℤ) < c * z := by
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 : (0 : ℤ) < (4 * x * y * z - 1) * c - 4 * x ^ 2 * y := by linarith
    have h2 : (4 * x ^ 2 * y : ℤ) < 4 * x * y * z * c := by
      have hc_pos : (0 : ℤ) < c := by dsimp [c]; positivity
      nlinarith
    have h4xy_pos : (0 : ℤ) < 4 * x * y := by positivity
    nlinarith
  set v := (c * z - x).toNat
  have hv_pos : 0 < v := by omega
  have hv_eq : (v : ℤ) = c * z - x := Int.toNat_of_nonneg (by omega)
  have hnat : 4 * x * y * z * v = p * z + x + v := by
    have hz' : (4 * x * y * z * v : ℤ) = p * z + x + v := by rw [hv_eq]; nlinarith
    exact_mod_cast hz'
  refine ⟨x * y * v, y * z * v * p, x * y * z * p, by positivity, by positivity, by positivity, ?_, ?_,
    dvd_mul_left p _, dvd_mul_left p _⟩
  · refine (rat_eq3_iff hp.pos (by positivity) (by positivity) (by positivity)).mpr ?_
    have hm1 : 4 * (x * y * v) * (y * z * v * p) * (x * y * z * p) =
        x * y * y * v * z * p * p * (4 * x * y * z * v) := by ring
    have hm2 : p * ((y * z * v * p) * (x * y * z * p) + (x * y * v) * (x * y * z * p) +
        (x * y * v) * (y * z * v * p)) =
        x * y * y * v * z * p * p * (p * z + x + v) := by ring
    rw [hm1, hm2, hnat]
  · refine hp.coprime_iff_not_dvd.mpr fun hpd => ?_
    have hA_ge : p ≤ x * y * v := Nat.le_of_dvd (by positivity) hpd
    have hB_ge : p ≤ y * z * v * p := Nat.le_mul_of_pos_left p (by positivity)
    have hC_ge : p ≤ x * y * z * p := Nat.le_mul_of_pos_left p (by positivity)
    have h3 : 4 * (x * y * v) * (y * z * v * p) * (x * y * z * p) =
        p * ((y * z * v * p) * (x * y * z * p) + (x * y * v) * (x * y * z * p) +
          (x * y * v) * (y * z * v * p)) := by
      have hm1 : 4 * (x * y * v) * (y * z * v * p) * (x * y * z * p) =
          x * y * y * v * z * p * p * (4 * x * y * z * v) := by ring
      have hm2 : p * ((y * z * v * p) * (x * y * z * p) + (x * y * v) * (x * y * z * p) +
          (x * y * v) * (y * z * v * p)) =
          x * y * y * v * z * p * p * (p * z + x + v) := by ring
      rw [hm1, hm2, hnat]
    have hpos_prod : 0 < (x * y * v) * (y * z * v * p) * (x * y * z * p) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hA_ge (Nat.zero_le ((y * z * v * p) * (x * y * z * p)))
    have h2 := mul_le_mul_of_nonneg_right hB_ge (Nat.zero_le ((x * y * v) * (x * y * z * p)))
    have h3' := mul_le_mul_of_nonneg_right hC_ge (Nat.zero_le ((x * y * v) * (y * z * v * p)))
    linarith

-- Wait: double check polyR_to_typeII! For x=1, y=2, z=1, c=3, p=13, v=2:
-- polyR = (4*1*2*1 - 1)*3 - 4*1*2 = 13.
-- Could p ∣ y in polyR(x, p*m, z, t)?
-- Test p = 5: 4*1*5*1 - 1 = 19, p + 4*1*5 = 25 (19 ∤ 25).
-- Test y = 5, x = 1, z = 1, c = 5: (19)*5 - 20 = 75 (not prime!).
-- Test p ∣ y: p = (4 x (p m) z - 1) c - 4 x^2 (p m) -> p ∣ c! Put c = p * c'!
-- Then 1 = (4 x p m z - 1) c' - 4 x^2 m -> (4 x p m z - 1) c' = 1 + 4 x^2 m!
-- So 4 x p m z c' = 1 + c' + 4 x^2 m -> x < p z c'!
-- Put p = 5, x = 2, m = 1, z = 1, c' = 1: 4*2*5*1*1 = 40 ≠ 1 + 1 + 16 = 18.
-- In fact: 4/p = 1/(xyv) + 1/(yzvn) + 1/(xyzn) IS ALWAYS valid even when p ∣ x,y,v?
-- No! Test if p ∣ y is possible for p = polyR(x, y, z, t) with p prime!
-- If p ∣ y: 4 * 1 * 5 * 1 - 1 = 19, 1 + 4x^2 m = 1 + 4x^2 m ≤ 4pmxz c' - c':
-- Wait: 4x(pmz)c' = 1 + c' + 4x^2 m -> if c' = 1, 4xpmz = 2 + 4x^2 m -> p*z = x + 1/(2xm), impossible!
-- Wait: if c' = 2, 8xpmz = 3 + 4x^2 m -> odd = even, impossible!
-- If x = p, m = 1, z = 1, c' = 1: p^2!
-- OH! We know `p = 4k+1` prime AND `4/p = 1/(xyv) + 1/(yzvn) + 1/(xyzn)` is an Egyptian fraction!
-- If `p` divides `x*y*v`, then `xyv ≥ p`, so `1/(xyv) ≤ 1/p`, `1/(yzvp) ≤ 1/p`, `1/(xyzp) ≤ 1/p` -> sum ≤ 3/p < 4/p!!
-- OH MY GOD!! THAT'S LITERALLY 1 LINE!!
-- Proof: if `p ∣ x * y * v`, then `p ≤ x * y * v`, so:
-- `4 * (xyv) * (yzvp) * (xyzp) ≤ p * ((yzvp)*(xyzp) + (xyv)*(xyzp) + (xyv)*(yzvp))`!
-- Since `p ≤ xyv`, `p ≤ yzvp`, `p ≤ xyzp`, sum of 3 terms is `≤ 3 * (xyv)*(yzvp)*(xyzp)`, contradicting `4 * ...`!!
-- WAIT: check `4 * A * B * C = p * (B*C + A*C + A*B)`: if `p ≤ A, p ≤ B, p ≤ C`, then `p*B*C ≤ A*B*C`, `p*A*C ≤ A*B*C`, `p*A*B ≤ A*B*C`, so RHS `≤ 3*A*B*C < 4*A*B*C`!!
-- SO `p ∣ x*y*v` IS IMPOSSIBLE IN 2 LINES!!

private lemma typeA_bwd_prime_to_polyQ {k : ℕ} (hp : (4 * k + 1).Prime)
    (h : HasTypeASolution (4 * k + 1)) :
    ∃ x y t : ℕ, 0 < x ∧ 0 < y ∧ ((4 * k + 1 : ℕ) : ℤ) = polyQ x y t := by
  obtain ⟨t, w, ⟨e, he_eq⟩, ⟨c, hc_eq⟩⟩ := theorem1_fwd k hp h
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he_eq; omega
  have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hc_eq; omega
  refine ⟨c, e, t, hc_pos, he_pos, ?_⟩
  unfold polyQ
  have h1 : (k : ℤ) + 1 + t = w * e := by exact_mod_cast he_eq
  have h2 : (w : ℤ) + 1 = (3 + 4 * t) * c := by exact_mod_cast hc_eq
  push_cast; nlinarith

private lemma polyQ_to_typeA {k x y t : ℕ} (hx : 0 < x) (_hy : 0 < y)
    (hQ : ((4 * k + 1 : ℕ) : ℤ) = polyQ x y t) :
    HasTypeASolution (4 * k + 1) := by
  unfold polyQ at hQ
  refine theorem1_bwd k ⟨t, x * (3 + 4 * t) - 1, ?_, ?_⟩
  · refine ⟨y, ?_⟩
    have h1 : 1 ≤ x * (3 + 4 * t) := by nlinarith
    have hz : ((k + 1 + t : ℕ) : ℤ) = (((x * (3 + 4 * t) - 1) * y : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub h1]; push_cast at hQ ⊢; linarith
    exact_mod_cast hz
  · refine ⟨x, ?_⟩
    have h1 : 1 ≤ x * (3 + 4 * t) := by nlinarith
    have h2 : x * (3 + 4 * t) - 1 + 1 = x * (3 + 4 * t) := Nat.sub_add_cancel h1
    rw [h2, mul_comm]

private lemma theorem8 (k : ℕ) (hp : (4 * k + 1).Prime) :
    ((∃ d : ℕ, 0 < d ∧ HasTypeBSolution (4 * k + 1) d) ↔
      ∃ x y t : ℕ, 0 < x ∧ 0 < y ∧ ((4 * k + 1 : ℕ) : ℤ) = polyP x y t) ∧
    (HasTypeASolution (4 * k + 1) ↔
      ∃ x y t : ℕ, 0 < x ∧ 0 < y ∧ ((4 * k + 1 : ℕ) : ℤ) = polyQ x y t) ∧
    (HasTypeIISolution (4 * k + 1) ↔
      ∃ x y z t : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ((4 * k + 1 : ℕ) : ℤ) = polyR x y z t) := by
  refine ⟨?_, ⟨typeA_bwd_prime_to_polyQ hp, fun ⟨x, y, t, hx, hy, hQ⟩ => polyQ_to_typeA hx hy hQ⟩,
    ⟨typeII_to_polyR, fun ⟨x, y, z, t, hx, hy, hz, hR⟩ => polyR_to_typeII hx hy hz hp hR⟩⟩
  constructor
  · intro hB
    obtain ⟨t, a, b, ha, hb, ⟨y, hy_eq⟩, hab⟩ := (theorem6 k).mp hB
    have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy_eq; omega
    refine ⟨a, y, t, ha, hy_pos, ?_⟩
    unfold polyP
    have h1 : (k : ℤ) + 1 + t = a * b * y := by exact_mod_cast hy_eq
    have h2 : (a : ℤ) + b = 3 + 4 * t := by exact_mod_cast hab
    push_cast; nlinarith
  · rintro ⟨x, y, t, hx, hy, hP⟩
    unfold polyP at hP
    have hxy_pos : (0 : ℤ) < 4 * x * y - 1 := by have := Nat.mul_pos hx hy; linarith
    refine ⟨y, hy, (theorem4 (4 * k + 1) y (by omega) hy).mpr ⟨x, hx, (3 + 4 * t - x : ℤ), ?_⟩⟩
    push_cast at hP ⊢; linarith

-- (7) Propositions 1--4
private lemma prop1 {k d u v : ℕ} (hp : (4 * k + 1).Prime) (ht : IsTypeATriple (4 * k + 1) d u v) :
    d ≤ (4 * k + 4) / 8 := by
  set p := 4 * k + 1
  have hord : ∃ u' v', IsTypeATriple p d u' v' ∧ u' ≤ v' := by
    by_cases h : u ≤ v
    · exact ⟨u, v, ht, h⟩
    · exact ⟨v, u, ⟨ht.1, ht.2.2.1, ht.2.1, by rw [ht.2.2.2]; ring⟩, le_of_not_ge h⟩
  obtain ⟨u', v', ht', huv'⟩ := hord
  have hII := (typeA_prime_properties hp ht' huv').2
  have hpv' : p ∣ v' := by
    rcases hp.dvd_mul.mp hII.2.2.2.2.2.1 with hpd | hpv
    · exact (hp.coprime_iff_not_dvd.mp hII.2.2.2.2.1 (dvd_mul_of_dvd_left hpd u')).elim
    · exact hpv
  obtain ⟨n, hn_eq⟩ := hpv'
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn_eq; exact ht'.2.2.1.ne' hn_eq
  have hnat : 4 * d * u' * v' = p * (1 + u' + v') :=
    (typeA_eq_iff hp.pos ht'.1 ht'.2.1 ht'.2.2.1).mp ht'.2.2.2
  rw [hn_eq] at hnat
  have hcancel : 4 * d * u' * n = 1 + u' + p * n :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
  by_cases hu1 : u' = 1
  · subst hu1
    have : 4 * d * n = 2 + p * n := by linarith
    have hn2 : n ∣ 2 := by
      have : n ∣ 2 + p * n := by rw [← this]; exact ⟨4 * d, by ring⟩
      exact (Nat.dvd_add_left (dvd_mul_left n p)).mp this
    have hn_le2 : n ≤ 2 := Nat.le_of_dvd (by norm_num) hn2
    interval_cases n
    · omega
    · omega
  · have hu2 : 2 ≤ u' := by have := ht'.2.1; omega
    have : 8 * d * n ≤ (p + 3) * n := by nlinarith
    have : 8 * d ≤ p + 3 := Nat.le_of_mul_le_mul_right this hn_pos
    omega

private lemma prop2 {k t w : ℕ} (hw : w ∣ k + 1 + t) (h34 : (3 + 4 * t) ∣ (w + 1)) :
    t ≤ (k - 1) / 3 := by
  by_contra hgt; push Not at hgt
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw; exact (by omega : 0 < k + 1 + t).ne' (zero_dvd_iff.mp hw)
  have hw_le : w ≤ k + 1 + t := Nat.le_of_dvd (by omega) hw
  have h34_le : 3 + 4 * t ≤ w + 1 := Nat.le_of_dvd (by omega) h34
  omega

private lemma prop3 {p d : ℕ} (hp : p.Prime) (hodd : Odd p) (hd : 0 < d) (hB : HasTypeBSolution p d) :
    d ≤ (p + 3) / 8 := by
  obtain ⟨u, v, hu, hv, heq⟩ := hB
  have hnat : 4 * d * u * v = p + u + v := (typeB_eq_iff hp.pos hd hu hv).mp heq
  have hord : ∃ u' v', 0 < u' ∧ 0 < v' ∧ u' ≤ v' ∧ 4 * d * u' * v' = p + u' + v' := by
    by_cases h : u ≤ v
    · exact ⟨u, v, hu, hv, h, hnat⟩
    · exact ⟨v, u, hv, hu, le_of_not_ge h, by linarith⟩
  obtain ⟨u', v', hu', hv', huv', hnat'⟩ := hord
  by_cases hv1 : v' = 1
  · have hu1 : u' = 1 := by omega
    subst hu1; subst hv1
    obtain ⟨m, rfl⟩ := hodd; omega
  · have hv2 : 2 ≤ v' := by omega
    have : 8 * d ≤ p + 3 := by
      have : 4 * d * u' * v' = p + u' + v' := hnat'
      by_cases hu1 : u' = 1
      · subst hu1
        have : 8 * d * v' ≤ (p + 3) * v' := by nlinarith
        exact Nat.le_of_mul_le_mul_right this hv'
      · have hu2 : 2 ≤ u' := by omega
        have h2p : 2 * (p + u' + v') ≤ (p + 3) * (u' * v') := by
          have huv4 : 4 ≤ u' * v' := by nlinarith
          have hadd : u' + v' ≤ u' * v' := by nlinarith
          nlinarith
        have : 8 * d * (u' * v') ≤ (p + 3) * (u' * v') := by linarith
        exact Nat.le_of_mul_le_mul_right this (Nat.mul_pos hu' hv')
    omega

private lemma prop4 {k t a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hdvd : (a * b) ∣ (k + 1 + t)) (hsum : a + b = 3 + 4 * t) : t ≤ (k - 1) / 3 := by
  have hle : a * b ≤ k + 1 + t := Nat.le_of_dvd (by omega) hdvd
  have hprod : a + b ≤ a * b + 1 := by nlinarith
  omega

-- (8) Proposition 5
private lemma prop5 (a d n : ℕ) (ha : 0 < a) (hd : 0 < d) (hn : 0 < n)
    (hdvd : ((4 * d * n : ℤ) - 1) ∣ ((a : ℤ) + n)) :
    ∃ u : ℕ, 0 < u ∧ (a : ℤ) + n = ((4 * d * n : ℤ) - 1) * u ∧
      (4 * a * d : ℤ) + 1 = ((4 * d * n : ℤ) - 1) * (4 * d * u - 1) ∧
      ((4 * d * u : ℤ) - 1) ∣ ((a : ℤ) + u) := by
  obtain ⟨q, hq⟩ := hdvd
  have h4dn_pos : (0 : ℤ) < 4 * d * n - 1 := by have := Nat.mul_pos hd hn; linarith
  have hq_pos : 0 < q := by nlinarith
  set u := q.toNat
  have hu_eq : (u : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
  refine ⟨u, by omega, by rw [hu_eq]; exact hq, ?_, (n : ℤ), ?_⟩
  · rw [hu_eq]; nlinarith
  · rw [hu_eq]; nlinarith

-- (9) Proposition 6
private lemma multiset3_prod {x y z a b c : ℕ} (h : ({x, y, z} : Multiset ℕ) = {a, b, c}) :
    x * y * z = a * b * c := by
  have := congrArg Multiset.prod h
  simpa [mul_assoc] using this

private lemma multiset3_mem {x y z a b c : ℕ} (h : ({x, y, z} : Multiset ℕ) = {a, b, c}) :
    a ∈ ({x, y, z} : Multiset ℕ) ∧ b ∈ ({x, y, z} : Multiset ℕ) ∧ c ∈ ({x, y, z} : Multiset ℕ) := by
  rw [h]; simp

private lemma prop6 (p : ℕ) (hp : p.Prime) :
    ((∃ x y z : ℕ,
      (∃ d u v : ℕ, IsTypeATriple p d u v ∧
        ({x, y, z} : Multiset ℕ) = {d * u, d * v, d * u * v}) ∧
      (∃ D U V : ℕ, 0 < D ∧ 0 < U ∧ 0 < V ∧
        (4 : ℚ) / p = 1 / (D * U * V) + 1 / (D * U * p) + 1 / (D * V * p) ∧
        ({x, y, z} : Multiset ℕ) = {D * U * V, D * U * p, D * V * p})) ↔
    ∃ d : ℕ, 0 < d ∧ ((4 * d : ℤ) - 1) ∣ ((p : ℤ) + 1)) := by
  constructor
  · rintro ⟨x, y, z, ⟨d, u, v, ht, hA⟩, ⟨D, U, V, hD, hU, hV, heqB, hB⟩⟩
    obtain ⟨hd, hu, hv, heqA⟩ := ht
    have hAB : ({d * u, d * v, d * u * v} : Multiset ℕ) = {D * U * V, D * U * p, D * V * p} :=
      hA.symm.trans hB
    have hprod : d * u * (d * v) * (d * u * v) = D * U * V * (D * U * p) * (D * V * p) :=
      multiset3_prod hAB
    have hprodeq : d * (d * u * v) ^ 2 = D * (D * U * V * p) ^ 2 := by linarith
    -- Show d = D by checking membership of D*U*V in {d*u, d*v, d*u*v}
    have hB_II := theorem4_typeII hp hD hU hV heqB
    have hnd_B : ¬ p ∣ D * U * V := hp.coprime_iff_not_dvd.mp hB_II.2.2.2.2.1
    have hA_ord : ∃ u' v', IsTypeATriple p d u' v' ∧ u' ≤ v' ∧
        ({d * u', d * v', d * u' * v'} : Multiset ℕ) = {D * U * V, D * U * p, D * V * p} := by
      by_cases h : u ≤ v
      · exact ⟨u, v, ⟨hd, hu, hv, heqA⟩, h, hAB⟩
      · exact ⟨v, u, ⟨hd, hv, hu, by rw [heqA]; ring⟩, le_of_not_ge h, by
          rw [show d * v * u = d * u * v by ring]
          simpa [Multiset.cons_swap] using hAB⟩
    obtain ⟨u', v', ht', huv', hAB'⟩ := hA_ord
    have hA_II := (typeA_prime_properties hp ht' huv').2
    have hnd_A : ¬ p ∣ d * u' := hp.coprime_iff_not_dvd.mp hA_II.2.2.2.2.1
    have hp_dv' : p ∣ d * v' := hA_II.2.2.2.2.2.1
    have hp_duv' : p ∣ d * u' * v' := hA_II.2.2.2.2.2.2
    -- Unique element not divisible by p must match: d * u' = D * U * V!
    have hmem : D * U * V ∈ ({d * u', d * v', d * u' * v'} : Multiset ℕ) := (multiset3_mem hAB').1
    have hdu_eq : D * U * V = d * u' := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact h
      · exact (hnd_B (h ▸ hp_dv')).elim
      · exact (hnd_B (h ▸ hp_duv')).elim
    -- Removing d*u' = D*U*V leaves {d*v', d*u'*v'} = {D*U*p, D*V*p}
    have hrem : ({d * v', d * u' * v'} : Multiset ℕ) = {D * U * p, D * V * p} := by
      have h1 := congrArg (fun m : Multiset ℕ => m.erase (d * u')) hAB'
      simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head] at h1
      rw [hdu_eq, Multiset.erase_cons_head] at h1
      exact h1
    have hp_eq2 : d * v' * (d * u' * v') = D * U * p * (D * V * p) := by
      have := congrArg Multiset.prod hrem
      simpa using this
    have hp_v' : p ∣ v' := by
      rcases hp.dvd_mul.mp hp_dv' with hpd | hpv
      · exact (hnd_A (dvd_mul_of_dvd_left hpd u')).elim
      · exact hpv
    obtain ⟨w, hw_eq⟩ := hp_v'
    have hdv2 : d * v' ^ 2 = D * p ^ 2 := by
      have h1 : d * u' * (d * v' ^ 2) = d * u' * (D * p ^ 2) := by
        calc d * u' * (d * v' ^ 2) = d * v' * (d * u' * v') := by ring
          _ = D * U * p * (D * V * p) := hp_eq2
          _ = D * (D * U * V) * p ^ 2 := by ring
          _ = D * (d * u') * p ^ 2 := by rw [hdu_eq]
          _ = d * u' * (D * p ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd ht'.2.1) h1
    have hd_dvd_D : d ∣ D := by
      rw [hw_eq] at hdv2
      have : d * w ^ 2 = D := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by linarith)
      exact ⟨w ^ 2, this.symm⟩
    -- And from {d*v', d*u'*v'} = {D*U*p, D*V*p}, D*U*p divides d*u'*v', wait:
    -- From d*u' = D*U*V and d*v' = D*U*p (WLOG U ≤ V):
    -- Case split on which element matches d * v'
    have hcase : (d * v' = D * U * p ∧ d * u' * v' = D * V * p) ∨
                 (d * v' = D * V * p ∧ d * u' * v' = D * U * p) := by
      have hm1 : d * v' ∈ ({D * U * p, D * V * p} : Multiset ℕ) := by rw [← hrem]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm1
      rcases hm1 with h1 | h1
      · left; refine ⟨h1, ?_⟩
        rw [h1] at hrem
        have h2 := congrArg (fun m : Multiset ℕ => m.erase (D * U * p)) hrem
        simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head] at h2
        simpa using h2
      · right; refine ⟨h1, ?_⟩
        rw [h1] at hrem
        have h2' : ({d * u' * v'} : Multiset ℕ) = {D * U * p} := by
          have hswap : ({D * V * p, d * u' * v'} : Multiset ℕ) = {D * V * p, D * U * p} := by
            simp only [Multiset.insert_eq_cons] at hrem ⊢
            rw [hrem]; exact Multiset.cons_swap (D * U * p) (D * V * p) 0
          have := congrArg (fun m : Multiset ℕ => m.erase (D * V * p)) hswap
          simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head] at this; exact this
        simpa using h2'
    -- In both cases, let U0 = U (or V) and V0 = V (or U):
    -- d*v' = D*U0*p and d*u'*v' = D*V0*p -> V0 = u'*U0 -> D*U0*V0 = d*u' -> D*U0^2 = d -> D ∣ d!
    have hD_dvd_d : D ∣ d := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hV_eq : V = u' * U := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hD hp.pos) (by
          calc D * p * V = D * V * p := by ring
            _ = d * u' * v' := h2.symm
            _ = u' * (d * v') := by ring
            _ = u' * (D * U * p) := by rw [h1]
            _ = D * p * (u' * U) := by ring)
        rw [hV_eq] at hdu_eq
        have : D * U ^ 2 = d := Nat.eq_of_mul_eq_mul_right ht'.2.1 (by linear_combination hdu_eq)
        exact ⟨U ^ 2, this.symm⟩
      · have hU_eq : U = u' * V := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hD hp.pos) (by
          calc D * p * U = D * U * p := by ring
            _ = d * u' * v' := h2.symm
            _ = u' * (d * v') := by ring
            _ = u' * (D * V * p) := by rw [h1]
            _ = D * p * (u' * V) := by ring)
        rw [hU_eq] at hdu_eq
        have : D * V ^ 2 = d := Nat.eq_of_mul_eq_mul_right ht'.2.1 (by linear_combination hdu_eq)
        exact ⟨V ^ 2, this.symm⟩
    have hd_eq_D : d = D := Nat.dvd_antisymm hd_dvd_D hD_dvd_d
    rw [hd_eq_D] at hdv2
    have hv_eq_p : v' = p := by
      have : v' ^ 2 = p ^ 2 := Nat.eq_of_mul_eq_mul_left hD hdv2
      nlinarith
    have hnatA : 4 * d * u' * v' = p * (1 + u' + v') :=
      (typeA_eq_iff hp.pos hd ht'.2.1 ht'.2.2.1).mp ht'.2.2.2
    rw [hv_eq_p] at hnatA
    have hcancel : 4 * d * u' = 1 + u' + p := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    refine ⟨d, hd, (u' : ℤ), ?_⟩
    have hz : (4 * d * u' : ℤ) = 1 + u' + p := by exact_mod_cast hcancel
    linarith
  · rintro ⟨d, hd, q, hq⟩
    have h4d_pos : (0 : ℤ) < 4 * d - 1 := by omega
    have hq_pos : 0 < q := by nlinarith
    set u := q.toNat
    have hu_pos : 0 < u := by omega
    have hu_eq : (u : ℤ) = q := Int.toNat_of_nonneg hq_pos.le
    have hnat : 4 * d * u = p + u + 1 := by
      have hz : (4 * d * u : ℤ) = p + u + 1 := by rw [hu_eq]; linarith
      exact_mod_cast hz
    refine ⟨d * u, d * p, d * u * p,
      ⟨d, u, p, ⟨hd, hu_pos, hp.pos, (typeA_eq_iff hp.pos hd hu_pos hp.pos).mpr (by nlinarith)⟩, rfl⟩,
      ⟨d, u, 1, hd, hu_pos, one_pos, (typeB_eq_iff hp.pos hd hu_pos one_pos).mpr (by linarith), by
        simp only [mul_assoc, mul_one, Multiset.insert_eq_cons]
        calc d * u ::ₘ d * p ::ₘ {d * (u * p)}
            = d * p ::ₘ d * u ::ₘ {d * (u * p)} := Multiset.cons_swap _ _ _
          _ = d * p ::ₘ d * (u * p) ::ₘ {d * u} := congrArg (d * p ::ₘ ·) (Multiset.cons_swap _ _ _)
          _ = d * (u * p) ::ₘ d * p ::ₘ {d * u} := Multiset.cons_swap _ _ _
          _ = d * (u * p) ::ₘ d * u ::ₘ {d * p} := congrArg (d * (u * p) ::ₘ ·) (Multiset.cons_swap _ _ _)
          _ = d * u ::ₘ d * (u * p) ::ₘ {d * p} := Multiset.cons_swap _ _ _⟩⟩

-- (10) Theorem 9 (Type C)
private lemma theorem9 (k : ℕ) :
    let n := 4 * k + 1
    ((∃ x z t : ℕ, 0 < x ∧ 0 < z ∧ (n : ℤ) = polyR x 1 z t) ↔
      (∃ d m : ℕ, 0 < d ∧ 0 < m ∧ ((4 * d * m : ℤ) - 1) ∣ ((n : ℤ) + 4 * (d : ℤ) ^ 2))) ∧
    ((∃ d m : ℕ, 0 < d ∧ 0 < m ∧ ((4 * d * m : ℤ) - 1) ∣ ((n : ℤ) + 4 * (d : ℤ) ^ 2)) ↔
      HasTypeCSolution n) ∧
    (HasTypeCSolution n ↔
      ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = k + 1 + t ∧ (3 + 4 * t) ∣ (a + b)) := by
  dsimp only
  set n := 4 * k + 1
  have hn_pos : 0 < n := by omega
  have h12 : (∃ x z t : ℕ, 0 < x ∧ 0 < z ∧ (n : ℤ) = polyR x 1 z t) →
      ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ ((4 * d * m : ℤ) - 1) ∣ ((n : ℤ) + 4 * (d : ℤ) ^ 2) := by
    rintro ⟨x, z, t, hx, hz, hR⟩
    unfold polyR at hR
    refine ⟨x, z, hx, hz, (3 + 4 * t : ℤ), by push_cast at hR ⊢; linarith⟩
  have h23 : (∃ d m : ℕ, 0 < d ∧ 0 < m ∧ ((4 * d * m : ℤ) - 1) ∣ ((n : ℤ) + 4 * (d : ℤ) ^ 2)) →
      HasTypeCSolution n := by
    rintro ⟨d, m, hd, hm, c, hc⟩
    have h4dm_pos : (0 : ℤ) < 4 * d * m - 1 := by
      have : (1 : ℤ) ≤ (d : ℤ) * m := by exact_mod_cast Nat.mul_pos hd hm
      linarith
    have hdvd_v : (4 * d * m - 1 : ℤ) ∣ ((d : ℤ) + n * m) := by
      have hsum : (n : ℤ) + 4 * d ^ 2 = (4 * d * m - 1) * c := by linarith
      have : (4 * d : ℤ) * ((d : ℤ) + n * m) = (4 * d * m - 1) * (n + c) := by linarith
      have hcop : IsCoprime (4 * (d : ℤ)) (4 * d * m - 1) := ⟨m, -1, by ring⟩
      exact hcop.symm.dvd_of_dvd_mul_left ⟨n + c, this⟩
    obtain ⟨v, hv_eq⟩ := hdvd_v
    have hv_pos : 0 < v := by nlinarith
    refine ⟨d, v.toNat, m, hd, by omega, hm, ?_⟩
    refine (typeC_eq_iff hn_pos hd (by omega) hm).mpr ?_
    have hz : (4 * d * (v.toNat : ℤ) * m : ℤ) = d + v.toNat + m * n := by
      rw [Int.toNat_of_nonneg hv_pos.le]; linarith
    exact_mod_cast hz
  have h34 : HasTypeCSolution n →
      ∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = k + 1 + t ∧ (3 + 4 * t) ∣ (a + b) := by
    rintro ⟨u, v, w, hu, hv, hw, heq⟩
    have hnat := (typeC_eq_iff hn_pos hu hv hw).mp heq
    have hz : (4 * u * w - 1 : ℤ) * v = u + w * n := by
      have : (4 * u * v * w : ℤ) = u + v + w * n := by exact_mod_cast hnat
      linarith
    have h4uw_pos : (0 : ℤ) < 4 * u * w - 1 := by
      have : (1 : ℤ) ≤ (u : ℤ) * w := by exact_mod_cast Nat.mul_pos hu hw
      linarith
    have hn_z : (n : ℤ) = 4 * k + 1 := by push_cast [n]; ring
    have h4_eq : (4 * (u : ℤ) * w - 1) * (v + u) = (4 * k + 1) * w + 4 * u ^ 2 * w := by
      rw [← hn_z]; linear_combination hz
    have h4_dvd : (4 * u * w - 1 : ℤ) ∣ 4 * w * (k + u ^ 2 + u * w) := ⟨v + u + w, by linarith⟩
    have hcop_4w : IsCoprime (4 * (w : ℤ)) (4 * u * w - 1) := ⟨u, -1, by ring⟩
    obtain ⟨d, hd_eq⟩ := hcop_4w.symm.dvd_of_dvd_mul_left h4_dvd
    have hd_pos : 0 < d := by nlinarith
    set t := (d - 1).toNat
    have hd_t : d = t + 1 := by omega
    have hfact : (k : ℤ) + 1 + t = u * (w * (3 + 4 * t) - u) := by rw [hd_t] at hd_eq; linarith
    have hb_pos_z : (0 : ℤ) < w * (3 + 4 * t) - u := by nlinarith
    set b := ((w : ℤ) * (3 + 4 * t) - u).toNat
    have hb_eq : (b : ℤ) = w * (3 + 4 * t) - u := Int.toNat_of_nonneg hb_pos_z.le
    refine ⟨t, u, b, hu, by omega, ?_, w, by
      have hz' : ((u + b : ℕ) : ℤ) = ((3 + 4 * t : ℕ) : ℤ) * w := by push_cast; rw [hb_eq]; linarith
      exact_mod_cast hz'⟩
    have hz' : ((u * b : ℕ) : ℤ) = ((k + 1 + t : ℕ) : ℤ) := by push_cast; rw [hb_eq]; linarith
    exact_mod_cast hz'
  have h41 : (∃ t a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = k + 1 + t ∧ (3 + 4 * t) ∣ (a + b)) →
      ∃ x z t : ℕ, 0 < x ∧ 0 < z ∧ (n : ℤ) = polyR x 1 z t := by
    rintro ⟨t, a, b, ha, hb, hab_eq, w, hw_eq⟩
    have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hw_eq; omega
    refine ⟨a, w, t, ha, hw_pos, ?_⟩
    unfold polyR
    have h1 : (a : ℤ) * b = k + 1 + t := by exact_mod_cast hab_eq
    have h2 : (a : ℤ) + b = (3 + 4 * t) * w := by exact_mod_cast hw_eq
    push_cast [n]; linear_combination 4 * (a : ℤ) * h2 - 4 * h1
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩, ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩

-- (11) Theorem 10 Corollary (for prime 4k+1, plus n=25 counterexample) and infinite 4s-gap pairs
private lemma theorem10_cor (k : ℕ) (hp : (4 * k + 1).Prime) :
    (∃ d : ℕ, 0 < d ∧ EgyptianOrder2 (4 * d - 1) (k + d)) ↔ HasTypeIISolution (4 * k + 1) := by
  set n := 4 * k + 1
  constructor
  · rintro ⟨d, hd, y, z, hy, hz, hq⟩
    have hkd_pos : 0 < k + d := by omega
    have hnat2 := (rat_eq2_iff hkd_pos hy hz).mp hq
    have heq3 : (4 : ℚ) / n = 1 / ((k + d : ℕ) : ℚ) + 1 / ((n * y : ℕ) : ℚ) + 1 / ((n * z : ℕ) : ℚ) := by
      refine (rat_eq3_iff hp.pos hkd_pos (Nat.mul_pos hp.pos hy) (Nat.mul_pos hp.pos hz)).mpr ?_
      have hz' : ((4 * d : ℤ) - 1) * y * z = ((k : ℤ) + d) * (y + z) := by
        have hsub : ((4 * d - 1 : ℕ) : ℤ) = (4 * d : ℤ) - 1 := by omega
        have ht : ((4 * d - 1 : ℕ) : ℤ) * y * z = ((k : ℤ) + d) * (y + z) := by exact_mod_cast hnat2
        rwa [hsub] at ht
      have hg : (4 : ℤ) * (k + d) * (n * y) * (n * z) =
          n * ((n * y) * (n * z) + (k + d) * (n * z) + (k + d) * (n * y)) := by
        have hn_eq : (n : ℤ) = 4 * k + 1 := by push_cast [n]; ring
        linear_combination (n : ℤ) ^ 2 * hz' - (n : ℤ) ^ 2 * (y : ℤ) * z * hn_eq
      exact_mod_cast hg
    have hnd : ¬ n ∣ k + d := fun h => by
      have hle : n ≤ k + d := Nat.le_of_dvd hkd_pos h
      have hB : n ≤ n * y := Nat.le_mul_of_pos_right n hy
      have hC : n ≤ n * z := Nat.le_mul_of_pos_right n hz
      have h3 := (rat_eq3_iff hp.pos hkd_pos (Nat.mul_pos hp.pos hy) (Nat.mul_pos hp.pos hz)).mp heq3
      have h1 := mul_le_mul_of_nonneg_right hle (Nat.zero_le ((n * y) * (n * z)))
      have h2 := mul_le_mul_of_nonneg_right hB (Nat.zero_le ((k + d) * (n * z)))
      have h3' := mul_le_mul_of_nonneg_right hC (Nat.zero_le ((k + d) * (n * y)))
      have hpos : 0 < (k + d) * (n * y) * (n * z) := by positivity
      linarith
    exact ⟨k + d, n * y, n * z, hkd_pos, Nat.mul_pos hp.pos hy, Nat.mul_pos hp.pos hz,
      by simpa using heq3, hp.coprime_iff_not_dvd.mpr hnd, dvd_mul_right n y, dvd_mul_right n z⟩
  · rintro ⟨x, Y, Z, hx, hY, hZ, heq, _hcop, ⟨y, hy_eq⟩, ⟨z, hz_eq⟩⟩
    have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hy_eq; exact hY.ne' hy_eq
    have hz_pos : 0 < z := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hz_eq; exact hZ.ne' hz_eq
    have hnat := (rat_eq3_iff (by omega : 0 < n) hx hY hZ).mp heq
    rw [hy_eq, hz_eq] at hnat
    have hcancel : 4 * x * y * z = n * y * z + x * (y + z) := by
      have : n ^ 2 * (4 * x * y * z) = n ^ 2 * (n * y * z + x * (y + z)) := by linear_combination hnat
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < n) 2) this
    have hx_gt_k : k < x := by
      have : n * (y * z) < 4 * x * (y * z) := by nlinarith
      have : n < 4 * x := Nat.lt_of_mul_lt_mul_right this
      omega
    set d := x - k
    have hd_pos : 0 < d := by omega
    have hkd : k + d = x := by omega
    refine ⟨d, hd_pos, y, z, hy_pos, hz_pos, ?_⟩
    refine (rat_eq2_iff (by omega) hy_pos hz_pos).mpr ?_
    rw [hkd]
    have hz1 : ((4 * d - 1 : ℕ) : ℤ) * y * z = (4 * x - n) * y * z := by
      have hsub : ((4 * d - 1 : ℕ) : ℤ) = (4 * d : ℤ) - 1 := by omega
      have hxz : (x : ℤ) = k + d := by exact_mod_cast hkd.symm
      rw [hsub, hxz]; push_cast [n]; ring
    have hz2 : ((4 * x - n) : ℤ) * y * z = x * (y + z) := by
      have : (4 * x * y * z : ℤ) = n * y * z + x * (y + z) := by exact_mod_cast hcancel
      linarith
    have : (((4 * d - 1) * y * z : ℕ) : ℤ) = ((x * (y + z) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this

private lemma theorem10_cor_ce25 : EgyptianOrder2 (4 * 4 - 1) (6 + 4) ∧ ¬ HasTypeIISolution 25 := by
  refine ⟨⟨1, 2, one_pos, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨x, Y, Z, hx, hY, hZ, heq, hcop, ⟨b, hb_eq⟩, ⟨c, hc_eq⟩⟩
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hb_eq; exact hY.ne' hb_eq
  have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hc_eq; exact hZ.ne' hc_eq
  have hnat := (rat_eq3_iff (by norm_num : 0 < 25) hx hY hZ).mp heq
  rw [hb_eq, hc_eq] at hnat
  have hcancel : 4 * x * b * c = 25 * b * c + x * (b + c) := by
    have : 25 * (4 * x * b * c) = 25 * (25 * b * c + x * (b + c)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 25) this
  have hord : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≤ v ∧ 4 * x * u * v = 25 * u * v + x * (u + v) := by
    by_cases h : b ≤ c
    · exact ⟨b, c, hb_pos, hc_pos, h, hcancel⟩
    · exact ⟨c, b, hc_pos, hb_pos, le_of_not_ge h, by linarith⟩
  obtain ⟨u, v, hu, hv, huv, heq2⟩ := hord
  have hx_ge7 : 7 ≤ x := by
    by_contra h; push Not at h
    have hlt : 4 * x * (u * v) < 25 * (u * v) := mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hu hv)
    have hge : 25 * (u * v) ≤ 4 * x * (u * v) := by
      have : 4 * x * (u * v) = 25 * (u * v) + x * (u + v) := by linear_combination heq2
      omega
    omega
  have hx_le12 : x ≤ 12 := by
    by_contra h; push Not at h
    have h1 : x * u ≤ x * u * v := Nat.le_mul_of_pos_right _ hv
    have h2 : x * v ≤ x * u * v := by
      calc x * v = x * 1 * v := by ring
        _ ≤ x * u * v := Nat.mul_le_mul_right v (Nat.mul_le_mul_left x hu)
    have : 25 * u * v + 2 * x * u * v ≥ 4 * x * u * v := by
      have : x * (u + v) ≤ 2 * x * u * v := by linarith
      omega
    nlinarith [Nat.mul_pos hu hv]
  have hx_cop : x ≠ 10 := fun h => by subst h; norm_num at hcop
  interval_cases x
  · -- x = 7: 3 u v = 7 (u + v), 3 u <= 14 -> u <= 4
    have : 3 * u * v = 7 * (u + v) := by linarith
    have hu_le : u ≤ 4 := by nlinarith
    interval_cases u <;> omega
  · -- x = 8: 7 u v = 8 (u + v), 7 u <= 16 -> u <= 2
    have : 7 * u * v = 8 * (u + v) := by linarith
    have hu_le : u ≤ 2 := by nlinarith
    interval_cases u <;> omega
  · -- x = 9: 11 u v = 9 (u + v), 11 u <= 18 -> u = 1
    have : 11 * u * v = 9 * (u + v) := by linarith
    have hu_le : u ≤ 1 := by nlinarith
    interval_cases u; omega
  · exact hx_cop rfl
  · -- x = 11: 19 u v = 11 (u + v), 19 u <= 22 -> u = 1
    have : 19 * u * v = 11 * (u + v) := by linarith
    have hu_le : u ≤ 1 := by nlinarith
    interval_cases u; omega
  · -- x = 12: 23 u v = 12 (u + v), 23 u <= 24 -> u = 1
    have : 23 * u * v = 12 * (u + v) := by linarith
    have hu_le : u ≤ 1 := by nlinarith
    interval_cases u; omega

private lemma infinite_4s_gaps (s M : ℕ) (hs : 0 < s) :
    ∃ n n' : ℕ, M ≤ n ∧ n ≡ 1 [MOD 4] ∧ n' ≡ 1 [MOD 4] ∧
      n = n' + 4 * s ∧ EgyptianOrder3 n ∧ EgyptianOrder3 n' := by
  set t := M + 1
  set n := (4 * (s + 1) - 1) * (3 + 4 * t) - 4
  set n' := (4 * (s + 1) - 1) * (3 + 4 * t) - 4 * (s + 1)
  have hprod_ge : 4 * (s + 1) < (4 * (s + 1) - 1) * (3 + 4 * t) := by
    have h3 : 4 * (s + 1) - 1 = 4 * s + 3 := by omega
    rw [h3]; nlinarith
  have hn_pos : 0 < n := by omega
  have hn'_pos : 0 < n' := by omega
  have hn_eq : n = n' + 4 * s := by omega
  have hn_mod : n ≡ 1 [MOD 4] := by
    rw [Nat.ModEq]
    have h3 : 4 * (s + 1) - 1 = 4 * s + 3 := by omega
    have hn_z : n = (4 * s + 3) * (3 + 4 * t) - 4 := by dsimp [n]; rw [h3]
    rw [hn_z]; have : (4 * s + 3) * (3 + 4 * t) = 4 * (4 * s * t + 3 * s + 3 * t + 2) + 1 := by ring
    omega
  have hn'_mod : n' ≡ 1 [MOD 4] := by
    rw [Nat.ModEq] at hn_mod ⊢; omega
  set k := n / 4
  have hnk : n = 4 * k + 1 := by rw [Nat.ModEq] at hn_mod; omega
  have hC : HasTypeCSolution n := by
    have hR : (n : ℤ) = polyR 1 1 (s + 1) t := by
      unfold polyR
      change (((4 * (s + 1) - 1) * (3 + 4 * t) - 4 : ℕ) : ℤ) = _
      rw [Nat.cast_sub (by omega : 4 ≤ (4 * (s + 1) - 1) * (3 + 4 * t)),
          Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 4 * (s + 1))]; push_cast; ring
    have := (theorem9 k).1.mp ⟨1, s + 1, t, one_pos, by omega, by rwa [← hnk]⟩
    rw [hnk]; exact (theorem9 k).2.1.mp this
  obtain ⟨u, v, w, hu, hv, hw, heqC⟩ := hC
  have hEn : EgyptianOrder3 n := ⟨u * v, u * w * n, v * w * n,
    Nat.mul_pos hu hv, Nat.mul_pos (Nat.mul_pos hu hw) hn_pos,
    Nat.mul_pos (Nat.mul_pos hv hw) hn_pos, by simpa using heqC⟩
  have hB : HasTypeBSolution n' (s + 1) := by
    refine (theorem4 n' (s + 1) hn'_pos (by omega)).mpr ⟨1, one_pos, (2 + 4 * t : ℤ), ?_⟩
    have hn'_z : (n' : ℤ) = (4 * (s + 1 : ℤ) - 1) * (3 + 4 * t) - 4 * (s + 1) := by
      change (((4 * (s + 1) - 1) * (3 + 4 * t) - 4 * (s + 1) : ℕ) : ℤ) = _
      rw [Nat.cast_sub hprod_ge.le, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 4 * (s + 1))]
      push_cast; ring
    push_cast at hn'_z ⊢; rw [hn'_z]; ring
  obtain ⟨u', v', hu', hv', heqB⟩ := hB
  have hEn' : EgyptianOrder3 n' := ⟨(s + 1) * u' * v', (s + 1) * u' * n', (s + 1) * v' * n',
    Nat.mul_pos (Nat.mul_pos (by omega) hu') hv',
    Nat.mul_pos (Nat.mul_pos (by omega) hu') hn'_pos,
    Nat.mul_pos (Nat.mul_pos (by omega) hv') hn'_pos, by simpa using heqB⟩
  have hM_le : M ≤ n := by
    have h3 : 4 * (s + 1) - 1 = 4 * s + 3 := by omega
    have hge : 7 * (3 + 4 * t) ≤ (4 * s + 3) * (3 + 4 * t) := Nat.mul_le_mul_right _ (by omega)
    dsimp [n]; rw [h3]; omega
  exact ⟨n, n', hM_le, hn_mod, hn'_mod, hn_eq, hEn, hEn'⟩

end OMA.P_arxiv_2404_01508_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_01508_c2.main :=
  ⟨OMA.P_arxiv_2404_01508_c2.theorem3,
   OMA.P_arxiv_2404_01508_c2.theorem4,
   OMA.P_arxiv_2404_01508_c2.theorem10,
   fun k => ⟨OMA.P_arxiv_2404_01508_c2.theorem1_bwd k,
             fun hp => ⟨OMA.P_arxiv_2404_01508_c2.theorem1_fwd k hp,
                        OMA.P_arxiv_2404_01508_c2.theorem1_bwd k⟩⟩,
   fun _ _ _ _ hp ht huv => (OMA.P_arxiv_2404_01508_c2.typeA_prime_properties hp ht huv).2,
   fun _ _ _ _ hp hd hu hv heq => OMA.P_arxiv_2404_01508_c2.theorem4_typeII hp hd hu hv heq,
   OMA.P_arxiv_2404_01508_c2.theorem5_cor,
   OMA.P_arxiv_2404_01508_c2.theorem5,
   OMA.P_arxiv_2404_01508_c2.theorem6,
   OMA.P_arxiv_2404_01508_c2.theorem7,
   OMA.P_arxiv_2404_01508_c2.theorem8,
   fun _ _ _ _ hp ht => OMA.P_arxiv_2404_01508_c2.prop1 hp ht,
   ⟨2, 13, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩,
   fun _ _ _ hw h34 => OMA.P_arxiv_2404_01508_c2.prop2 hw h34,
   fun u => ⟨4 * u + 2, ⟨1, by omega⟩, ⟨1, by omega⟩⟩,
   fun _ _ hp hodd hd hB => OMA.P_arxiv_2404_01508_c2.prop3 hp hodd hd hB,
   ⟨⟨1, 2, one_pos, by norm_num, by norm_num⟩, by norm_num⟩,
   fun _ _ _ _ ha hb hdvd hab => OMA.P_arxiv_2404_01508_c2.prop4 ha hb hdvd hab,
   OMA.P_arxiv_2404_01508_c2.prop5,
   OMA.P_arxiv_2404_01508_c2.prop6,
   OMA.P_arxiv_2404_01508_c2.theorem9,
   OMA.P_arxiv_2404_01508_c2.theorem10_cor,
   OMA.P_arxiv_2404_01508_c2.theorem10_cor_ce25,
   OMA.P_arxiv_2404_01508_c2.infinite_4s_gaps⟩
