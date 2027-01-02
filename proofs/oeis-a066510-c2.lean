import OMAStatements.S_oeis_a066510_c2
import Mathlib

namespace W66510
open OMA.S_oeis_a066510_c2

def wit : List (ℕ × ℤ × ℤ × ℕ × ℕ) :=
  [(2, 1, -1, 2, 3), (10, 3, -1, 2, 3), (18, 3, 3, 3, 2), (22, 7, 3, 2, 3), (26, 5, -1, 2, 3),
   (30, 83, 19, 2, 3), (38, 37, 11, 2, 3), (46, 17, 3, 2, 5), (50, 7, -1, 2, 3), (54, 9, 3, 2, 3),
   (74, 99, 985, 3, 2), (82, 9, -1, 2, 3), (94, 11, 3, 2, 3), (98, 21, 7, 2, 3),
   (106, 11, 35, 3, 2), (118, 7, 15, 3, 2), (122, 11, -1, 2, 3), (126, 1, -5, 2, 3),
   (134, 3, -5, 2, 3), (138, 173, 31, 2, 3), (142, 13, 3, 2, 3), (146, 195, 2723, 3, 2),
   (150, 5, -5, 2, 3), (154, 111, 23, 2, 3), (162, 3, 9, 5, 2), (166, 7, 129, 5, 2),
   (170, 13, -1, 2, 3), (174, 7, -5, 2, 3), (186, 23, 7, 2, 3), (190, 39, 11, 2, 3),
   (194, 3, 7, 5, 2), (198, 15, 3, 2, 3), (206, 9, -5, 2, 3), (214, 49, 3, 2, 7),
   (218, 3, 5, 5, 2), (222, 7, 11, 3, 2), (226, 15, -1, 2, 3), (234, 3, 3, 5, 2),
   (242, 11, 33, 3, 2), (246, 11, -5, 2, 3), (250, 11, 401, 5, 2), (262, 17, 3, 2, 3),
   (270, 39, 243, 3, 2), (282, 25, 7, 2, 3), (286, 23, 109, 3, 2), (290, 17, -1, 2, 3),
   (294, 13, -5, 2, 3), (298, 19, 81, 3, 2), (318, 7, 5, 3, 2), (334, 19, 3, 2, 3),
   (338, 3, 43, 7, 2), (342, 7, 1, 3, 2), (346, 61, 15, 2, 3), (350, 15, -5, 2, 3),
   (354, 131, 7, 2, 5), (362, 19, -1, 2, 3), (366, 85, 19, 2, 3), (370, 11, 31, 3, 2),
   (382, 25, 3, 2, 5), (386, 27, 7, 2, 3), (406, 1107, 107, 2, 3), (414, 17, -5, 2, 3),
   (442, 21, -1, 2, 3), (486, 19, -5, 2, 3), (490, 11, 29, 3, 2), (498, 29, 7, 2, 3),
   (502, 23, 3, 2, 3), (506, 323, 47, 2, 3), (518, 43, 11, 2, 3), (530, 23, -1, 2, 3),
   (546, 43, 281, 3, 2), (550, 31, 171, 3, 2), (566, 21, -5, 2, 3), (574, 365, 51, 2, 3),
   (582, 283, 43, 2, 3), (586, 115, 1233, 3, 2), (594, 63, 15, 2, 3), (598, 25, 3, 2, 3),
   (602, 11, 27, 3, 2), (618, 31, 7, 2, 3), (622, 127, 1431, 3, 2), (626, 25, -1, 2, 3),
   (638, 549, 67, 2, 3), (654, 23, -5, 2, 3), (666, 3, 39, 7, 2), (674, 75, 649, 3, 2),
   (678, 7, 127, 5, 2), (686, 2395, 179, 2, 3), (694, 45, 11, 2, 3), (702, 27, 3, 2, 3),
   (706, 11, 25, 3, 2), (710, 87, 19, 2, 3), (718, 23, 107, 3, 2), (726, 55, 407, 3, 2),
   (730, 1, -9, 2, 3), (734, 15, 871, 5, 2), (738, 3, -9, 2, 3), (746, 33, 7, 2, 3),
   (750, 25, -5, 2, 3), (754, 5, -9, 2, 3), (766, 143, 27, 2, 3), (774, 15, 51, 3, 2),
   (778, 7, -9, 2, 3), (782, 47, 321, 3, 2), (802, 11, 23, 3, 2), (806, 209, 35, 2, 3),
   (810, 9, -9, 2, 3), (814, 29, 3, 2, 3), (818, 3, 37, 7, 2), (834, 175, 31, 2, 3),
   (838, 55, 3, 2, 7), (842, 29, -1, 2, 3), (846, 33, 3, 2, 5), (850, 11, -9, 2, 3),
   (854, 27, -5, 2, 3), (866, 1155, 39253, 3, 2), (878, 47, 11, 2, 3), (882, 35, 7, 2, 3),
   (890, 11, 21, 3, 2), (894, 7, 907, 7, 2), (898, 13, -9, 2, 3), (906, 409, 55, 2, 3),
   (914, 27, 137, 3, 2), (930, 19, 77, 3, 2), (934, 31, 3, 2, 3), (938, 5, 3, 5, 7),
   (954, 15, -9, 2, 3), (962, 31, -1, 2, 3), (966, 29, -5, 2, 3), (970, 11, 19, 3, 2),
   (974, 15, 49, 3, 2), (982, 35, 3, 2, 5)]

lemma tab : ∀ n < 1001, n % 4 = 2 → n ∈ listed ∨
    ∃ e ∈ wit, 1 < e.2.2.2.1 ∧ 1 < e.2.2.2.2 ∧ e.1 = n ∧ (e.1 : ℤ) = e.2.1 ^ e.2.2.2.1 - e.2.2.1 ^ e.2.2.2.2 := by
  decide +kernel

lemma mod4 (n : ℕ) (h : IsTerm n) : n % 4 = 2 := by
  obtain ⟨h0, h⟩ := h
  by_contra hc
  apply h
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    refine ⟨m + 1, m - 1, 2, 2, by norm_num, by norm_num, ?_⟩
    subst hm; subst hk; push_cast; ring
  · refine ⟨k + 1, k, 2, 2, by norm_num, by norm_num, ?_⟩
    subst hk; push_cast; ring

lemma sq4 : ∀ a b : ZMod 4, a ^ 2 - b ^ 2 ≠ 2 := by decide

lemma evens (n : ℕ) (hn : n % 4 = 2) (r s : ℤ) (i j : ℕ) (h : (n : ℤ) = r ^ i - s ^ j) :
    ¬ (2 ∣ i ∧ 2 ∣ j) := by
  rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  have h2 : ((n : ℤ) : ZMod 4) = 2 := by
    have : n = 4 * (n / 4) + 2 := by omega
    rw [this]; push_cast
    rw [show (4 : ZMod 4) = 0 from by decide]; ring
  rw [h] at h2
  push_cast at h2
  rw [mul_comm 2 a, mul_comm 2 b, pow_mul, pow_mul] at h2
  exact sq4 _ _ h2

lemma jac (N : ℕ) (y c : ℤ) (h : (N : ℤ) ∣ y ^ 2 - c) : jacobiSym c N = jacobiSym y N ^ 2 := by
  rw [← jacobiSym.pow_left]
  apply jacobiSym.mod_left'
  exact Int.modEq_iff_dvd.2 h

lemma m8a : ∀ u w : ZMod 8, u ^ 2 - w ^ 3 = 6 → w = 3 := by decide
lemma m8b : ∀ u w : ZMod 8, w ^ 3 - u ^ 2 = 6 → w = 7 := by decide

lemma red8 (w : ℤ) (c : ℕ) (hc : c < 8) (h : (w : ZMod 8) = (c : ℕ)) : ∃ k : ℤ, w = 8 * k + c := by
  have : ((w - c : ℤ) : ZMod 8) = 0 := by push_cast; rw [h]; simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 this
  exact ⟨k, by push_cast at hk; omega⟩

lemma mordA (u w : ℤ) : u ^ 2 - w ^ 3 ≠ 6 := by
  intro h
  have h8 := m8a u w (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) h)
  obtain ⟨k, rfl⟩ := red8 w 3 (by norm_num) (by exact_mod_cast h8)
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 8 * (8 * k ^ 2 + 4 * k) + 7 by nlinarith [sq_nonneg (4 * k + 1)])
  have hm : N % 8 = 7 := by omega
  have hj := jac N u (-2) ⟨8 * k + 5, by rw [← hN]; push_cast at h ⊢; linear_combination h⟩
  rw [jacobiSym.at_neg_two (Nat.odd_iff.2 (by omega)), show ((N : ℕ) : ZMod 8) = ((7 : ℕ) : ZMod 8) from
      (ZMod.natCast_eq_natCast_iff' _ _ 8).2 hm,
    show ZMod.χ₈' ((7 : ℕ) : ZMod 8) = -1 by decide] at hj
  nlinarith [sq_nonneg (jacobiSym u N)]

lemma mordB (u w : ℤ) : w ^ 3 - u ^ 2 ≠ 6 := by
  intro h
  have h8 := m8b u w (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) h)
  obtain ⟨k, rfl⟩ := red8 w 7 (by norm_num) (by exact_mod_cast h8)
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 8 * (8 * (k + 1) ^ 2) + 3 by positivity)
  have hm : N % 8 = 3 := by omega
  have hj := jac N u 2 ⟨8 * k + 5, by rw [← hN]; push_cast at h ⊢; linear_combination -h⟩
  rw [jacobiSym.at_two (Nat.odd_iff.2 (by omega)), ZMod.χ₈_nat_mod_eight, hm,
    show ZMod.χ₈ ((3 : ℕ) : ZMod 8) = -1 by decide] at hj
  nlinarith [sq_nonneg (jacobiSym u N)]

/-- consecutive powers of positive numbers are far apart -/
lemma gap (a b p : ℕ) (hab : b < a) (ha : 3 ≤ a) (hp : 3 ≤ p) : b ^ p + 9 ≤ a ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h1 : b ^ q ≤ a ^ q := Nat.pow_le_pow_left hab.le q
  have h2 : 3 ^ 2 ≤ a ^ q := le_trans (Nat.pow_le_pow_left ha 2) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_succ, pow_succ]
  nlinarith [Nat.mul_le_mul h1 (Nat.le_refl b), Nat.mul_le_mul (Nat.le_refl (a ^ q)) hab]

lemma oddpow (u v : ℤ) (p : ℕ) (hp : Odd p) (h3 : 3 ≤ p) : u ^ p - v ^ p ≠ 6 := by
  intro h
  have hpar : Odd u ∧ Odd v := by
    have e : Even (u ^ p - v ^ p) := by rw [h]; decide
    rw [Int.even_sub, Int.even_pow' (by omega), Int.even_pow' (by omega)] at e
    by_cases hu : Even u
    · have hv := e.1 hu
      have d1 : (2 : ℤ) ^ 2 ∣ u ^ p := (pow_dvd_pow 2 (by omega)).trans (pow_dvd_pow_of_dvd hu.two_dvd p)
      have d2 : (2 : ℤ) ^ 2 ∣ v ^ p := (pow_dvd_pow 2 (by omega)).trans (pow_dvd_pow_of_dvd hv.two_dvd p)
      have := dvd_sub d1 d2
      rw [h] at this
      norm_num at this
    · exact ⟨Int.not_even_iff_odd.1 hu, Int.not_even_iff_odd.1 (fun x => hu (e.2 x))⟩
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hpar
  have hneg : ∀ x : ℤ, (-x) ^ p = - x ^ p := fun x => hp.neg_pow x
  have big : ∀ a : ℕ, 3 ≤ a → 9 ≤ a ^ p := fun a ha => by exact le_trans (Nat.le_add_left 9 _) (gap a 0 p (by omega) ha h3)
  rcases Int.eq_nat_or_neg u with ⟨a, rfl | rfl⟩ <;> rcases Int.eq_nat_or_neg v with ⟨b, rfl | rfl⟩
  · have h' : a ^ p = b ^ p + 6 := by zify; linarith
    have hlt : b < a := lt_of_pow_lt_pow_left₀ p (by omega) (by omega)
    have := gap a b p hlt (by omega) h3
    omega
  · rw [hneg] at h
    have h' : a ^ p + b ^ p = 6 := by zify; linarith
    by_cases h1 : 3 ≤ a
    · have := big a h1; omega
    by_cases h2 : 3 ≤ b
    · have := big b h2; omega
    have ea : a = 1 := by omega
    have eb : b = 1 := by omega
    subst ea; subst eb; simp at h'
  · rw [hneg] at h
    have : (0 : ℤ) ≤ (a : ℤ) ^ p := by positivity
    have : (0 : ℤ) ≤ (b : ℤ) ^ p := by positivity
    linarith
  · rw [hneg, hneg] at h
    have h' : b ^ p = a ^ p + 6 := by zify; linarith
    have hlt : a < b := lt_of_pow_lt_pow_left₀ p (by omega) (by omega)
    have := gap b a p hlt (by omega) h3
    omega

lemma six (r s : ℤ) (i j : ℕ) (h : (6 : ℤ) = r ^ i - s ^ j) :
      Nat.Coprime i j ∧ ¬ (2 ∣ i ∧ 3 ∣ j) ∧ ¬ (3 ∣ i ∧ 2 ∣ j) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    obtain ⟨p, hp, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    rcases hp.eq_two_or_odd' with rfl | ho
    · exact evens 6 (by norm_num) r s _ _ h ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
    · have := hp.two_le
      have h3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := ho; omega
      refine oddpow (r ^ a) (s ^ b) p ho h3 ?_
      rw [← pow_mul, ← pow_mul, mul_comm a, mul_comm b, ← h]
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    refine mordA (r ^ a) (s ^ b) ?_
    rw [← pow_mul, ← pow_mul, mul_comm a, mul_comm b, ← h]
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    refine mordB (s ^ b) (r ^ a) ?_
    rw [← pow_mul, ← pow_mul, mul_comm a, mul_comm b, ← h]

end W66510

theorem OMA.solution : type_of% @OMA.S_oeis_a066510_c2.main := by
  refine ⟨W66510.mod4, ?_, fun n hn r s i j _ _ h => W66510.evens n hn r s i j h,
    fun r s i j _ _ h => W66510.six r s i j h⟩
  intro n hn ht
  rcases W66510.tab n (by omega) (W66510.mod4 n ht) with h | ⟨e, _, h1, h2, h3, h4⟩
  · exact h
  · exact absurd ⟨_, _, _, _, h1, h2, h3 ▸ h4⟩ ht.2
