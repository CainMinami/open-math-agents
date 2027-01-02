import OMAStatements.S_mo_499779_c2
import Mathlib

namespace W4P499779

lemma pow3_mod8 (d : ℕ) : 3 ^ d % 8 = if Even d then 1 else 3 := by
  rcases Nat.even_or_odd d with ⟨e, he⟩ | ⟨e, he⟩
  · have : 3 ^ d = 9 ^ e := by rw [he, ← two_mul, pow_mul]; norm_num
    rw [this, Nat.pow_mod]; simp [he]
  · have : 3 ^ d = 3 * 9 ^ e := by rw [he, pow_succ, pow_mul]; norm_num; ring
    rw [this, Nat.mul_mod, Nat.pow_mod]
    have hne : ¬ Even d := Nat.not_even_iff_odd.mpr ⟨e, he⟩
    simp [hne]

lemma pow2_dvd8 (a : ℕ) (ha : 3 ≤ a) : 2 ^ a % 8 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add]; norm_num [Nat.mul_mod_right]

/-- `3^b + 1 = 2^c` forces `b ≤ 1`. -/
lemma lemA (b c : ℕ) (h : 3 ^ b + 1 = 2 ^ c) : b ≤ 1 := by
  have hc : c ≤ 2 := by
    by_contra hc
    have h8 := pow2_dvd8 c (by omega)
    have h3 := pow3_mod8 b
    split_ifs at h3 <;> omega
  have h4 : 2 ^ c ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hc
  by_contra hb
  have h9 : 3 ^ 2 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at h4 h9
  omega

/-- `2^a + 1 = 3^d` forces `a = 1` or `a = 3`. -/
lemma lemB (a d : ℕ) (h : 2 ^ a + 1 = 3 ^ d) : a = 1 ∨ a = 3 := by
  have h3 := pow3_mod8 d
  by_cases ha : 3 ≤ a
  · have h8 := pow2_dvd8 a ha
    have hev : Even d := by
      by_contra hne
      rw [if_neg hne] at h3
      omega
    obtain ⟨e, he⟩ := hev
    have hx : 2 ^ a + 1 = (3 ^ e) ^ 2 := by rw [h, he, ← two_mul, pow_mul']
    obtain ⟨y, hy⟩ : ∃ y, 3 ^ e = y + 1 := ⟨3 ^ e - 1, by have := Nat.one_le_pow e 3 (by norm_num); omega⟩
    rw [hy] at hx
    have hfac : 2 ^ a = y * (y + 2) := by nlinarith
    have hdvd : y + 2 ∣ 2 ^ a := ⟨y, by rw [hfac]; ring⟩
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have he1 := lemA e j (by omega)
    interval_cases e
    · simp at hy; subst hy; simp at hfac
    · simp at hy; subst hy
      right
      have : 2 ^ a = 2 ^ 3 := by rw [hfac]; norm_num
      exact Nat.pow_right_injective le_rfl this
  · interval_cases a
    · split_ifs at h3 <;> omega
    · left; rfl
    · split_ifs at h3 <;> omega

lemma pos23 (a b : ℕ) : 0 < 2 ^ a * 3 ^ b := by positivity

/-- Consecutive `{2,3}`-smooth numbers. -/
lemma consec (M : ℕ) (h1 : OMA.S_mo_499779_c2.Smooth23 M) (h2 : OMA.S_mo_499779_c2.Smooth23 (M + 1)) :
    M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 8 := by
  obtain ⟨a, b, hM⟩ := h1
  obtain ⟨c, d, hM1⟩ := h2
  have hac : a = 0 ∨ c = 0 := by
    by_contra hh
    push Not at hh
    have d1 : 2 ∣ M := hM ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hh.1) _
    have d2 : 2 ∣ M + 1 := hM1 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hh.2) _
    omega
  have hbd : b = 0 ∨ d = 0 := by
    by_contra hh
    push Not at hh
    have d1 : 3 ∣ M := hM ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hh.1) _
    have d2 : 3 ∣ M + 1 := hM1 ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hh.2) _
    omega
  rcases hac with rfl | rfl <;> rcases hbd with rfl | rfl
  · left; simpa using hM
  · simp at hM hM1
    have := lemA b c (by omega)
    interval_cases b <;> simp at hM <;> omega
  · simp at hM hM1
    rcases lemB a d (by omega) with rfl | rfl <;> simp at hM <;> omega
  · simp at hM1
    have := pos23 a b
    omega

end W4P499779

open OMA.S_mo_499779_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_499779_c2.main := by
  intro N
  constructor
  · rintro ⟨⟨a, b, hN⟩, ⟨c, d, hN3⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Nat.eq_zero_or_pos b with rfl | hb <;> rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hN hN3
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · left; simpa using hN
      · rcases Nat.eq_zero_or_pos c with rfl | hc
        · simp at hN3
        · have d1 : 2 ∣ N := hN ▸ dvd_pow_self 2 ha.ne'
          have d2 : 2 ∣ N + 3 := hN3 ▸ dvd_pow_self 2 hc.ne'
          omega
    · exfalso
      have d2 : 3 ∣ N + 3 := hN3 ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hd.ne') _
      have d1 : 3 ∣ 2 ^ a := by simp at hN; rw [← hN]; omega
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three d1)
      omega
    · exfalso
      have d1 : 3 ∣ N := hN ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hb.ne') _
      have d2 : 3 ∣ 2 ^ c := by simp at hN3; rw [← hN3]; omega
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three d2)
      omega
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hb
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hd
      have e1 : N = 3 * (2 ^ a * 3 ^ b) := by rw [hN]; ring
      have e2 : N + 3 = 3 * (2 ^ c * 3 ^ d) := by rw [hN3]; ring
      have hc := W4P499779.consec (2 ^ a * 3 ^ b) ⟨a, b, rfl⟩ ⟨c, d, by omega⟩
      omega
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, 0, rfl⟩, ⟨2, 0, rfl⟩⟩
    · exact ⟨⟨0, 1, rfl⟩, ⟨1, 1, rfl⟩⟩
    · exact ⟨⟨1, 1, rfl⟩, ⟨0, 2, rfl⟩⟩
    · exact ⟨⟨0, 2, rfl⟩, ⟨2, 1, rfl⟩⟩
    · exact ⟨⟨3, 1, rfl⟩, ⟨0, 3, rfl⟩⟩
