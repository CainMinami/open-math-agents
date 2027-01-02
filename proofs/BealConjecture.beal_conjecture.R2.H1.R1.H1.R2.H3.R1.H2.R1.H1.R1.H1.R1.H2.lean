import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H2_R1_H1_R1_H1_R1

/-!
Here 75 < a <= 150.  The hypotheses give a factorization of c^p - b^p = a^p:
either c - b = u^p and S = v^p, or c - b = p^(p-1) * u^p and S = p * v^p, where
S = sum_{k<p} c^k * b^(p-1-k) >= c^(p-1).
Second case never holds, since S >= c^(p-1): c >= p^(p-1) + 6 and p*v <= 150 give, for p >= 7,
p*v^p = (p*v)^p / p^(p-1) <= 150^p / p^(p-1) < p^((p-1)^2) <= c^(p-1), and for p = 5,
5*v^5 <= 5*30^5 < 631^4 <= c^4; both contradict S = p*v^p.
First case: c^(p-1) <= v^p <= 150^p gives c^4 <= 150^5, so c <= 524; then 2^p | c - a gives
p <= 8, so p = 5 or 7; u^p = c - b <= 524 with u odd gives u = 1 or 3; u = 3 fails by size
(c >= 249 and v <= 50 against v^p >= c^(p-1)); so u = 1, c = b + 1, and the remaining range
2^p | c - a, 76 <= a <= 149 odd, c <= 524 is checked prime by prime.
-/

theorem sum_ge (c b p : ℕ) (hp : 0 < p) :
    c ^ (p - 1) ≤ ∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k) := by
  have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  calc c ^ (p - 1) = c ^ (p - 1) * b ^ (p - 1 - (p - 1)) := by
        rw [Nat.sub_self, pow_zero, mul_one]
    _ ≤ ∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k) :=
        Finset.single_le_sum (f := fun k => c ^ k * b ^ (p - 1 - k))
          (fun i _ => Nat.zero_le _) hmem

theorem no5 (a c : ℕ) (ha1 : 76 ≤ a) (ha2 : a ≤ 150) (hc2 : c ≤ 524) (hac : a < c) (hodd : Odd a)
    (h : a ^ 5 + (c - 1) ^ 5 = c ^ 5) (h32 : 32 ∣ c - a) : False := by
  obtain ⟨k, hk⟩ := h32
  have hck : c = a + 32 * k := by omega
  subst hck
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 14 := by omega
  obtain ⟨t, rfl⟩ := hodd
  have ht1 : 38 ≤ t := by omega
  have ht2 : t ≤ 74 := by omega
  interval_cases t <;> (interval_cases k <;> norm_num at h)

theorem no7 (a c : ℕ) (ha1 : 76 ≤ a) (ha2 : a ≤ 150) (hc2 : c ≤ 524) (hac : a < c) (hodd : Odd a)
    (h : a ^ 7 + (c - 1) ^ 7 = c ^ 7) (h128 : 128 ∣ c - a) : False := by
  obtain ⟨k, hk⟩ := h128
  have hck : c = a + 128 * k := by omega
  subst hck
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 3 := by omega
  obtain ⟨t, rfl⟩ := hodd
  have ht1 : 38 ≤ t := by omega
  have ht2 : t ≤ 74 := by omega
  interval_cases t <;> (interval_cases k <;> norm_num at h)

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b c p u v r1 r2 hlo hhi h3 hb hbc hcb h15 hOddA h2b hOddC hcab hcac hcbc hp hOddp
    hp5 hr1 hr2 hrne hr1c hr2c hbodd h2pdvd h32dvd hu0 hv0 hOddu hOddv hnpdv huv hdisj
  intro heq
  rcases hdisj with ⟨hpa, huv_a, hcb_pow, hS⟩ | ⟨hpa, hpuv_a, hcb_pow, hS⟩
  · -- ===== case 1: c - b = u^p, S = v^p =====
    have hSge : c ^ (p - 1) ≤ v ^ p := by rw [← hS]; exact sum_ge c b p (by omega)
    have hva : v ≤ a := by
      rw [← huv_a]; exact Nat.le_mul_of_pos_left v hu0
    have hcp : c ^ (p - 1) ≤ 150 ^ p := by
      refine le_trans hSge (le_trans (Nat.pow_le_pow_left hva p) (Nat.pow_le_pow_left hhi p))
    have hc4 : c ^ 4 ≤ 150 ^ 5 := by
      by_cases hc150 : c ≤ 150
      · exact le_trans (Nat.pow_le_pow_left hc150 4) (by norm_num)
      · have h1 : c ^ (p - 1) = c ^ 4 * c ^ (p - 5) := by
          rw [← pow_add]; congr 1; omega
        have h2 : 150 ^ p = 150 ^ 5 * 150 ^ (p - 5) := by
          rw [← pow_add]; congr 1; omega
        have h3 : c ^ 4 * c ^ (p - 5) ≤ 150 ^ 5 * 150 ^ (p - 5) := by
          rw [← h1, ← h2]; exact hcp
        have h4 : c ^ 4 * 150 ^ (p - 5) ≤ 150 ^ 5 * 150 ^ (p - 5) :=
          le_trans (Nat.mul_le_mul_left (c ^ 4)
            (Nat.pow_le_pow_left (by omega : 150 ≤ c) (p - 5))) h3
        exact le_of_mul_le_mul_right h4 (by positivity)
    have hc524 : c ≤ 524 := by
      by_contra hcon
      have h525 : 525 ≤ c := by omega
      have h1 : (525 : ℕ) ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left h525 4
      have h2 : (525 : ℕ) ^ 4 > 150 ^ 5 := by norm_num
      omega
    have hp8 : p ≤ 8 := by
      have h1 : 2 ^ p ≤ c - a := Nat.le_of_dvd (by omega) h2pdvd
      by_contra hcon
      have h2 : (2 : ℕ) ^ 9 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : (2 : ℕ) ^ 9 = 512 := by norm_num
      omega
    have hp57 : p = 5 ∨ p = 7 := by
      interval_cases p
      · exact Or.inl rfl
      · exact absurd hp (by norm_num)
      · exact Or.inr rfl
      · exact absurd hp (by norm_num)
    have hu3 : u ≤ 3 := by
      have h1 : u ^ p ≤ 524 := by
        have : u ^ p = c - b := hcb_pow.symm
        omega
      by_contra hcon
      have h4 : 4 ≤ u := by omega
      have h5 : 4 ^ 5 ≤ u ^ p :=
        le_trans (Nat.pow_le_pow_left h4 5) (Nat.pow_le_pow_right hu0 (by omega))
      norm_num at h5
      omega
    have hu13 : u = 1 ∨ u = 3 := by
      interval_cases u
      · exact Or.inl rfl
      · norm_num at hOddu
      · exact Or.inr rfl
    rcases hu13 with rfl | rfl
    · -- u = 1
      have hb1 : b = c - 1 := by
        have h1 : c - b = 1 := by rw [hcb_pow]; norm_num
        omega
      subst hb1
      rcases hp57 with rfl | rfl
      · exact no5 a c (by omega) hhi hc524 hbc hOddA heq h32dvd
      · exact no7 a c (by omega) hhi hc524 hbc hOddA heq (by simpa using h2pdvd)
    · -- u = 3
      rcases hp57 with rfl | rfl
      · have h1 : c - b = 243 := by rw [hcb_pow]; norm_num
        have hc249 : 249 ≤ c := by omega
        have h2 : c ^ 4 ≤ v ^ 5 := by
          have := hSge
          norm_num at this
          exact this
        have h3 : 249 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left hc249 4
        have hv50 : v ≤ 50 := by omega
        have h4 : v ^ 5 ≤ 50 ^ 5 := Nat.pow_le_pow_left hv50 5
        have h5 : (249 : ℕ) ^ 4 > 50 ^ 5 := by norm_num
        omega
      · have h1 : c - b = 3 ^ 7 := hcb_pow
        have h2 : (3 : ℕ) ^ 7 = 2187 := by norm_num
        omega
  · -- ===== case 2: c - b = p^(p-1) * u^p, S = p * v^p =====
    have hSge : c ^ (p - 1) ≤ p * v ^ p := by rw [← hS]; exact sum_ge c b p (by omega)
    have hpv : p * v ≤ 150 := by
      calc p * v ≤ p * u * v := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left p (Nat.le_mul_of_pos_left v hu0)
        _ = a := hpuv_a
        _ ≤ 150 := hhi
    have hc_ge : 6 + p ^ (p - 1) ≤ c := by
      have h1 : p ^ (p - 1) ≤ p ^ (p - 1) * u ^ p :=
        Nat.le_mul_of_pos_right _ (pow_pos hu0 p)
      have h2 : c - b = p ^ (p - 1) * u ^ p := hcb_pow
      omega
    by_cases hp7 : 7 ≤ p
    · -- p >= 7
      have h150 : 150 < p ^ (p - 1) := by
        have h1 : (7 : ℕ) ^ 6 ≤ p ^ (p - 1) :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_left hp7 (p - 1))
        norm_num at h1 ⊢
        omega
      have hl1 : 150 ^ p < (p ^ (p - 1)) ^ p := Nat.pow_lt_pow_left h150 (by omega)
      have hl2 : (p * v) ^ p ≤ 150 ^ p := Nat.pow_le_pow_left hpv p
      have e1 : (p ^ (p - 1)) ^ p = p ^ (p - 1) * p ^ ((p - 1) * (p - 1)) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have h1 : p = (p - 1) + 1 := by omega
        nlinarith
      have e2 : (p * v) ^ p = p ^ (p - 1) * (p * v ^ p) := by
        rw [mul_pow]
        have h1 : p ^ p = p ^ (p - 1) * p := by
          have h2 := pow_succ p (p - 1)
          rw [show (p - 1) + 1 = p from by omega] at h2
          exact h2
        rw [h1]
        ring
      rw [e1] at hl1
      rw [e2] at hl2
      have hlt : p ^ (p - 1) * (p * v ^ p) < p ^ (p - 1) * p ^ ((p - 1) * (p - 1)) :=
        lt_of_le_of_lt hl2 hl1
      have h2 : p ^ ((p - 1) * (p - 1)) ≤ c ^ (p - 1) := by
        rw [show p ^ ((p - 1) * (p - 1)) = (p ^ (p - 1)) ^ (p - 1) from pow_mul _ _ _]
        exact Nat.pow_le_pow_left (by omega) (p - 1)
      exact absurd (Nat.lt_of_mul_lt_mul_left hlt) (not_lt.mpr (le_trans h2 hSge))
    · -- p = 5
      have hp5' : p = 5 := by
        have h6 : p ≤ 6 := by omega
        interval_cases p
        · rfl
        · exact absurd hp (by norm_num)
      subst hp5'
      have hv30 : v ≤ 30 := by omega
      have hc631 : 631 ≤ c := by
        have h1 : (5 : ℕ) ^ (5 - 1) = 625 := by norm_num
        omega
      have h2 : c ^ 4 ≤ 5 * v ^ 5 := by
        have := hSge
        norm_num at this
        exact this
      have h3 : 631 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left hc631 4
      have h4 : 5 * v ^ 5 ≤ 5 * 30 ^ 5 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hv30 5)
      have h5 : (631 : ℕ) ^ 4 > 5 * 30 ^ 5 := by norm_num
      omega
