import OMAStatements.S_mo_296529_c2
import Mathlib

namespace JumpSer
open OMA.S_mo_296529_c2 PowerSeries

lemma sq_eq (f : PowerSeries (ZMod 2)) : f ^ 2 = expand 2 two_ne_zero f := by
  have := MvPowerSeries.map_frobenius_expand (R := ZMod 2) (p := 2) two_ne_zero (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at this
  exact this.symm

lemma coeff_ser (A : Set ℕ) (n : ℕ) [Decidable (n ∈ A)] :
    coeff n (ser A) = if n ∈ A then 1 else 0 := by
  rw [ser, coeff_mk]; congr

lemma memD_odd {T : Set ℕ} {n : ℕ} (hn : Odd n) : n ∈ D T ↔ n ∈ T := by
  constructor
  · rintro (rfl | ⟨a, t, ht, rfl⟩)
    · exact absurd hn (by decide)
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simpa using ht
      · exfalso
        have : Even (2 ^ a * t) := (Nat.even_pow.2 ⟨even_two, ha.ne'⟩).mul_right t
        exact (Nat.not_even_iff_odd.2 hn) this
  · intro h; exact Or.inr ⟨0, n, h, by simp⟩

lemma memD_even {T : Set ℕ} (hT : ∀ t ∈ T, Odd t) {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) :
    n ∈ D T ↔ n / 2 ∈ D T := by
  obtain ⟨m, rfl⟩ := he
  rw [Nat.mul_div_cancel_left _ two_pos]
  constructor
  · rintro (h | ⟨a, t, ht, h⟩)
    · omega
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · exfalso
        have := hT t ht
        rw [pow_zero, one_mul] at h
        rw [← h] at this
        exact (Nat.not_even_iff_odd.2 this) (even_two_mul m)
      · refine Or.inr ⟨a - 1, t, ht, ?_⟩
        have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
        rw [this, mul_assoc] at h
        omega
  · rintro (h | ⟨a, t, ht, h⟩)
    · omega
    · exact Or.inr ⟨a + 1, t, ht, by rw [h, pow_succ']; ring⟩

lemma part1 (T : Set ℕ) (hT : ∀ t ∈ T, Odd t) : ser (D T) + ser (D T) ^ 2 = ser T := by
  classical
  ext n
  rw [map_add, sq_eq, coeff_expand, coeff_ser, coeff_ser, coeff_ser]
  rcases Nat.even_or_odd n with he | ho
  · have h2 : 2 ∣ n := even_iff_two_dvd.1 he
    have hnT : n ∉ T := fun h => (Nat.not_even_iff_odd.2 (hT n h)) he
    rw [if_pos h2, if_neg hnT]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (0 : ℕ) ∈ D T := Or.inl rfl
      simp only [Nat.zero_div, if_pos this]; decide
    · rw [memD_even hT hn h2]
      split_ifs <;> decide
  · have h2 : ¬ 2 ∣ n := fun h => (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 h)
    rw [if_neg h2, add_zero]
    simp only [memD_odd ho]

lemma memB (n : ℕ) : n ∈ B ↔ n % 4 ≤ 1 ∧ n / 4 ∈ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [B]
  · simp only [B, Set.mem_ofPred_eq]
    rw [Nat.digits_def' (by norm_num) hn]
    simp

/-- the series of `B` satisfies `P = (1 + X) P ^ 4` -/
lemma keyP : ser B = (1 + X) * expand 4 (by norm_num) (ser B) := by
  classical
  ext n
  rw [add_mul, one_mul, map_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul,
      add_zero, constantCoeff_expand]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [coeff_succ_X_mul, coeff_expand, coeff_expand, coeff_ser, coeff_ser, coeff_ser]
  rw [memB (m + 1)]
  have : (m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1 ∨ (m + 1) % 4 = 2 ∨ (m + 1) % 4 = 3 := by omega
  rcases this with h | h | h | h
  · rw [if_pos (show 4 ∣ m + 1 by omega), if_neg (show ¬ 4 ∣ m by omega), add_zero]
    simp only [h, zero_le_one, true_and]
  · rw [if_neg (show ¬ 4 ∣ m + 1 by omega), if_pos (show 4 ∣ m by omega), zero_add,
      show m / 4 = (m + 1) / 4 by omega]
    simp only [h, le_refl, true_and]
  · rw [if_neg (show ¬ 4 ∣ m + 1 by omega), if_neg (show ¬ 4 ∣ m by omega),
      if_neg (fun hh => by omega)]; simp
  · rw [if_neg (show ¬ 4 ∣ m + 1 by omega), if_neg (show ¬ 4 ∣ m by omega),
      if_neg (fun hh => by omega)]; simp

lemma pow4 (f : PowerSeries (ZMod 2)) : f ^ 4 = expand 4 (by norm_num) f := by
  rw [show f ^ 4 = (f ^ 2) ^ 2 by ring, sq_eq, sq_eq]
  exact (expand_mul 2 two_ne_zero 2 two_ne_zero f).symm

lemma serT0 : ser T₀ = X * expand 4 (by norm_num) (ser B) := by
  classical
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_ser, if_neg]
    · simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
    rintro ⟨b, _, h⟩; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [coeff_succ_X_mul, coeff_expand, coeff_ser, coeff_ser]
  by_cases h4 : 4 ∣ m
  · rw [if_pos h4]
    obtain ⟨c, rfl⟩ := h4
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    congr 1
    apply propext
    constructor
    · rintro ⟨b, hb, h⟩; rwa [show c = b by omega]
    · intro h; exact ⟨c, h, by ring⟩
  · rw [if_neg h4, if_neg]
    rintro ⟨b, _, h⟩; exact h4 ⟨b, by omega⟩

end JumpSer

open JumpSer OMA.S_mo_296529_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_296529_c2.main := by
  have hT : ∀ t ∈ T₀, Odd t := by
    rintro t ⟨b, _, rfl⟩; exact ⟨2 * b, by ring⟩
  refine ⟨part1, ?_⟩
  rw [part1 T₀ hT, serT0]
  set R := expand 4 (by norm_num) (ser B) with hR
  have key : R = (1 + X ^ 4) * R ^ 4 := by
    rw [hR, ← map_pow, pow4 (ser B)]
    conv_lhs => rw [keyP]
    rw [map_mul, map_add, map_one, expand_X]
  have hR0 : R ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [hR, constantCoeff_expand, map_zero, ← coeff_zero_eq_constantCoeff_apply] at this
    classical
    rw [coeff_ser, if_pos (by simp [B])] at this
    exact one_ne_zero this
  have h3 : R ^ 3 * (1 + X ^ 4) = 1 := by
    have : R * (R ^ 3 * (1 + X ^ 4) - 1) = 0 := by
      have e : R * (R ^ 3 * (1 + X ^ 4)) = (1 + X ^ 4) * R ^ 4 := by ring
      rw [mul_sub, e, ← key, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hR0)
  calc (X * R) ^ 3 * (1 + X ^ 4) = X ^ 3 * (R ^ 3 * (1 + X ^ 4)) := by ring
    _ = X ^ 3 := by rw [h3, mul_one]
