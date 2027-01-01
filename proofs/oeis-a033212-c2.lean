import OMAStatements.S_oeis_a033212_c2
import Mathlib

namespace OMA_Helpers

def Rep (a b c n : ℤ) : Prop := ∃ x y : ℤ, n = a * x ^ 2 + b * x * y + c * y ^ 2

theorem shift (a b : ℤ) (ha0 : a ≠ 0) : ∃ k : ℤ, |b + 2 * a * k| ≤ |a| := by
  have hp : 0 < |a| := abs_pos.mpr ha0
  have h1 := Int.emod_add_mul_ediv (b + |a|) (2 * |a|)
  have h2 := Int.emod_nonneg (b + |a|) (show 2 * |a| ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (b + |a|) (show 0 < 2 * |a| by omega)
  generalize (b + |a|) % (2 * |a|) = r at h1 h2 h3
  generalize (b + |a|) / (2 * |a|) = q at h1
  rcases abs_cases a with ⟨h4, _⟩ | ⟨h4, _⟩
  · refine ⟨-q, ?_⟩
    rw [abs_le]
    rw [h4] at h1 h3 ⊢
    constructor <;> nlinarith
  · refine ⟨q, ?_⟩
    rw [abs_le]
    rw [h4] at h1 h3 ⊢
    constructor <;> nlinarith

theorem reduce (D : ℤ) (hD : ¬ IsSquare D) : ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs = n → b ^ 2 - 4 * a * c = D →
    ∃ a' b' c' : ℤ, |b'| ≤ |a'| ∧ |a'| ≤ |c'| ∧ b' ^ 2 - 4 * a' * c' = D ∧
      ∀ m, Rep a b c m → Rep a' b' c' m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c ha h
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hD ⟨b, by rw [← h]; ring⟩
    obtain ⟨k, hk⟩ := shift a b ha0
    obtain ⟨b1, hb1⟩ : ∃ b1, b1 = b + 2 * a * k := ⟨_, rfl⟩
    obtain ⟨c1, hc1⟩ : ∃ c1, c1 = a * k ^ 2 + b * k + c := ⟨_, rfl⟩
    rw [← hb1] at hk
    have h1 : b1 ^ 2 - 4 * a * c1 = D := by rw [← h, hb1, hc1]; ring
    have hr : ∀ m, Rep a b c m → Rep a b1 c1 m := by
      rintro m ⟨x, y, hxy⟩
      exact ⟨x - k * y, y, by rw [hxy, hb1, hc1]; ring⟩
    by_cases hc : |a| ≤ |c1|
    · exact ⟨a, b1, c1, hk, hc, h1, hr⟩
    · have hlt : c1.natAbs < n := by
        rw [← ha]
        zify
        exact not_le.mp hc
      obtain ⟨a', b', c', e1, e2, e3, e4⟩ := ih c1.natAbs hlt c1 b1 a rfl (by rw [← h1]; ring)
      refine ⟨a', b', c', e1, e2, e3, fun m hm => e4 m ?_⟩
      obtain ⟨x, y, hxy⟩ := hr m hm
      exact ⟨y, x, by rw [hxy]; ring⟩

theorem reduced_bound {D a b c : ℤ} (hD : |D| ≤ 15) (h1 : |b| ≤ |a|) (h2 : |a| ≤ |c|)
    (h : b ^ 2 - 4 * a * c = D) : |a| ≤ 2 := by
  have h3 : 4 * (|a| * |c|) ≤ |b| ^ 2 + 15 := by
    rw [← abs_mul, sq_abs]
    have := abs_le.mp hD
    rcases abs_cases (a * c) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h4] <;> nlinarith [sq_nonneg b]
  have h5 := abs_nonneg a
  have h6 := abs_nonneg b
  have h7 : |a| * |a| ≤ |a| * |c| := mul_le_mul_of_nonneg_left h2 h5
  have h8 : |b| ^ 2 ≤ |a| * |a| := by nlinarith
  nlinarith

theorem exists_reduced (D : ℤ) (hD : ¬ IsSquare D) (hD4 : D % 4 = 1) (hb : |D| ≤ 15)
    (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) (hs : IsSquare ((D : ℤ) : ZMod p)) :
    ∃ a b c : ℤ, |a| ≤ 2 ∧ |b| ≤ |a| ∧ |a| ≤ |c| ∧ b * b - 4 * (a * c) = D ∧ Rep a b c p := by
  obtain ⟨r, hr⟩ := hs
  obtain ⟨s, rfl⟩ := ZMod.intCast_surjective r
  have h0 : (p : ℤ) ∣ s * s - D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr]; ring
  obtain ⟨b, hb2, hbp⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (p : ℤ) ∣ b * b - D := by
    rcases Int.emod_two_eq_zero_or_one s with h | h
    · refine ⟨s + p, by omega, ?_⟩
      have : (s + p) * (s + p) - D = (s * s - D) + p * (2 * s + p) := by ring
      rw [this]
      exact dvd_add h0 (dvd_mul_right _ _)
    · exact ⟨s, h, h0⟩
  have h4 : (4 : ℤ) ∣ b * b - D := by
    obtain ⟨t, ht⟩ : ∃ t, b = 2 * t + 1 := ⟨b / 2, by omega⟩
    have : b * b = 4 * (t * t + t) + 1 := by rw [ht]; ring
    omega
  have hco : IsCoprime (4 : ℤ) (p : ℤ) := by
    have : Nat.Coprime 4 p := by
      have : Nat.Coprime 2 p := (Nat.coprime_two_left).mpr (Nat.odd_iff.mpr hp)
      exact Nat.Coprime.pow_left 2 this
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  obtain ⟨c, hc⟩ := hco.mul_dvd h4 hbp
  obtain ⟨a', b', c', e1, e2, e3, e4⟩ := reduce D hD _ (p : ℤ) b c rfl (by linarith)
  exact ⟨a', b', c', reduced_bound hb e1 e2 e3, e1, e2, by rw [← e3]; ring, e4 _ ⟨1, 0, by ring⟩⟩

theorem sq5 (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    IsSquare ((5 : ℤ) : ZMod p) := by
  have h1 : IsSquare ((p : ℕ) : ZMod 5) := by
    rw [← ZMod.natCast_mod]
    rcases h5 with h | h <;> rw [h] <;> decide
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) (by omega)).mp h1
  simpa using this

theorem sq3 (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) (h3 : p % 3 = 1) :
    IsSquare ((-3 : ℤ) : ZMod p) := by
  have hsq : IsSquare ((p : ℕ) : ZMod 3) := by
    rw [← ZMod.natCast_mod, h3]; decide
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hne : p ≠ 3 := by omega
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
  · have h1 := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) h (by omega)).mpr hsq
    have h2 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have := h2.mul h1
    simpa using this
  · have h1 := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) h (by norm_num) hne)
    have h3' : ¬ IsSquare ((3 : ℕ) : ZMod p) := by
      rw [h1]; exact not_not.mpr hsq
    have h2 : ¬ IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    have q1 := quadraticChar_neg_one_iff_not_isSquare.mpr h3'
    have q2 := quadraticChar_neg_one_iff_not_isSquare.mpr h2
    have q3 : quadraticChar (ZMod p) (-1 * ((3 : ℕ) : ZMod p)) = 1 := by
      rw [map_mul, q1, q2]; norm_num
    have hn : (-1 * ((3 : ℕ) : ZMod p)) ≠ 0 := by
      intro h0
      rw [h0] at q3
      simp at q3
    have := (quadraticChar_one_iff_isSquare hn).mp q3
    simpa using this

theorem form15 (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) (h3 : p % 3 = 1) (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + 4 * y ^ 2 := by
  have hs : IsSquare ((-15 : ℤ) : ZMod p) := by
    have := (sq3 p hp h3).mul (sq5 p hp h5)
    rw [← Int.cast_mul] at this
    exact this
  obtain ⟨a, b, c, ha, hb, hc, h, x, y, hxy⟩ := exists_reduced (-15)
    (by rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]) (by norm_num) (by norm_num) p hp hs
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp3 : (p : ℤ) % 3 = 1 := by omega
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp (hb.trans ha)
  have key : ∀ t : ℤ, (p : ℤ) ≠ 2 * t ^ 2 + 3 * (x * y) ∧ (p : ℤ) ≠ 2 * t ^ 2 - 3 * (x * y) := by
    intro t
    have : t ^ 2 % 3 = 0 ∨ t ^ 2 % 3 = 1 := by
      rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h <;>
        simp [pow_two, Int.mul_emod, h]
    constructor <;> intro h <;> omega
  have k1 := (key (x + y)).2
  have k2 := (key (x - y)).1
  clear key ha hb hc
  have hc4 : (c = 4 ∨ c = -4 ∨ c = 2 ∨ c = -2) := by
    clear hxy k1 k2
    interval_cases a <;> interval_cases b <;> omega
  rcases hc4 with rfl | rfl | rfl | rfl <;> interval_cases a <;> interval_cases b <;>
  first
    | (exfalso; clear hxy k1 k2; omega)
    | (refine ⟨x, y, ?_⟩; linear_combination hxy)
    | (refine ⟨x, -y, ?_⟩; linear_combination hxy)
    | (refine absurd ?_ k1; linear_combination hxy)
    | (refine absurd ?_ k2; linear_combination hxy)
    | (exfalso; nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg x, sq_nonneg y])

theorem form3 (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) (h3 : p % 3 = 1) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + y ^ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, h, x, y, hxy⟩ := exists_reduced (-3)
    (by rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]) (by norm_num) (by norm_num) p hp (sq3 p hp h3)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp (hb.trans ha)
  clear ha hb hc
  have hc4 : (c = 1 ∨ c = -1) := by
    clear hxy
    interval_cases a <;> interval_cases b <;> omega
  rcases hc4 with rfl | rfl <;> interval_cases a <;> interval_cases b <;>
  first
    | (exfalso; clear hxy; omega)
    | (refine ⟨x, y, ?_⟩; linear_combination hxy)
    | (refine ⟨x, -y, ?_⟩; linear_combination hxy)
    | (exfalso; nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg x, sq_nonneg y])

theorem form5 (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y - y ^ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, h, x, y, hxy⟩ := exists_reduced 5
    (by rintro ⟨r, hr⟩
        have : r ≤ 2 := by nlinarith
        have : -2 ≤ r := by nlinarith
        interval_cases r <;> omega) (by norm_num) (by norm_num) p hp (sq5 p hp h5)
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp (hb.trans ha)
  clear ha hb hc
  have hc4 : (c = 1 ∨ c = -1) := by
    clear hxy
    interval_cases a <;> interval_cases b <;> omega
  rcases hc4 with rfl | rfl <;> interval_cases a <;> interval_cases b <;>
  first
    | (exfalso; clear hxy; omega)
    | (refine ⟨x, y, ?_⟩; linear_combination hxy)
    | (refine ⟨x, -y, ?_⟩; linear_combination hxy)
    | (refine ⟨y, x, ?_⟩; linear_combination hxy)
    | (refine ⟨y, -x, ?_⟩; linear_combination hxy)

theorem form75 (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) (h3 : p % 3 = 1) (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + 19 * y ^ 2 := by
  obtain ⟨a, b, h⟩ := form3 p hp h3
  have main : ∀ u v : ℤ, (p : ℤ) = u ^ 2 + u * v + v ^ 2 → v % 5 = 0 →
      ∃ x y : ℤ, (p : ℤ) = x ^ 2 + x * y + 19 * y ^ 2 := by
    intro u v huv hv
    obtain ⟨w, rfl⟩ : ∃ w, v = 5 * w := ⟨v / 5, by omega⟩
    exact ⟨u + 2 * w, w, by rw [huv]; ring⟩
  have h5' : (p : ℤ) % 5 = 1 ∨ (p : ℤ) % 5 = 4 := by omega
  have : b % 5 = 0 ∨ (a + b) % 5 = 0 ∨ a % 5 = 0 := by
    rw [h] at h5'
    have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
    rcases ha with ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb <;>
      first
        | omega
        | (exfalso; simp [pow_two, Int.add_emod, Int.mul_emod, ha, hb] at h5')
  rcases this with h0 | h0 | h0
  · exact main a b h h0
  · exact main (-b) (a + b) (by rw [h]; ring) h0
  · exact main b a (by rw [h]; ring) h0

theorem form45 (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) (h3 : p % 3 = 1) (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * x * y - 5 * y ^ 2 := by
  obtain ⟨a, b, h⟩ := form5 p hp h5
  have main : ∀ u v : ℤ, (p : ℤ) = u ^ 2 + u * v - v ^ 2 → v % 3 = 0 →
      ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * x * y - 5 * y ^ 2 := by
    intro u v huv hv
    obtain ⟨w, rfl⟩ : ∃ w, v = 3 * w := ⟨v / 3, by omega⟩
    exact ⟨u - w, w, by rw [huv]; ring⟩
  have h3' : (p : ℤ) % 3 = 1 := by omega
  have : b % 3 = 0 ∨ (a + 2 * b) % 3 = 0 := by
    rw [h] at h3'
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      first
        | omega
        | (exfalso; simp [pow_two, Int.add_emod, Int.sub_emod, Int.mul_emod, ha, hb] at h3')
  rcases this with h0 | h0
  · exact main a b h h0
  · exact main (a + b) (a + 2 * b) (by rw [h]; ring) h0

theorem toNat (p : ℤ) (c : ℤ) (h : ∃ x y : ℤ, p = x ^ 2 + x * y + c * y ^ 2) :
    ∃ x y : ℕ, p = (x : ℤ) ^ 2 - x * y + c * (y : ℤ) ^ 2 := by
  obtain ⟨x, y, h⟩ := h
  rcases le_total 0 (x * y) with hs | hs
  · refine ⟨x.natAbs + y.natAbs, y.natAbs, ?_⟩
    have h1 : |x| * |y| = x * y := by rw [← abs_mul, abs_of_nonneg hs]
    push_cast
    rw [h]
    linear_combination (-1 : ℤ) * h1 - sq_abs x - c * sq_abs y
  · refine ⟨x.natAbs, y.natAbs, ?_⟩
    have h1 : |x| * |y| = -(x * y) := by rw [← abs_mul, abs_of_nonpos hs]
    push_cast
    rw [h]
    linear_combination h1 - sq_abs x - c * sq_abs y

theorem conv (p : ℕ) (hp : p.Prime) (b c x y : ℤ) (h : (p : ℤ) = x ^ 2 + b * x * y + c * y ^ 2)
    (h3 : ∀ x y : ZMod 3, x ^ 2 + (b : ZMod 3) * x * y + (c : ZMod 3) * y ^ 2 ≠ 2)
    (h5 : ∀ x y : ZMod 5, x ^ 2 + (b : ZMod 5) * x * y + (c : ZMod 5) * y ^ 2 ≠ 2 ∧
      x ^ 2 + (b : ZMod 5) * x * y + (c : ZMod 5) * y ^ 2 ≠ 3)
    (n3 : p ≠ 3) (n5 : p ≠ 5) : p % 30 = 1 ∨ p % 30 = 19 := by
  have key : ∀ n r : ℕ, p % n = r → (r : ZMod n) =
      (x : ZMod n) ^ 2 + (b : ZMod n) * x * y + (c : ZMod n) * (y : ZMod n) ^ 2 := by
    intro n r hr
    have := congrArg (Int.cast : ℤ → ZMod n) h
    push_cast at this
    rw [← this, ← hr, ZMod.natCast_mod]
  have a3 : p % 3 ≠ 2 := fun h2 => h3 _ _ (key 3 2 h2).symm
  have a2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd (by rw [h2]) a3
    · exact h2
  have a3' : p % 3 ≠ 0 := fun h0 =>
    n3 (((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm)
  have a5 : p % 5 ≠ 2 := fun h2 => (h5 _ _).1 (key 5 2 h2).symm
  have a5'' : p % 5 ≠ 3 := fun h2 => (h5 _ _).2 (key 5 3 h2).symm
  have a5' : p % 5 ≠ 0 := fun h0 =>
    n5 (((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm)
  omega

theorem small (b c x y n : ℤ) (hb : b = 1 ∨ b = -1) (hc : c = 4 ∨ c = 19) (hn : n = 3 ∨ n = 5) :
    n ≠ x ^ 2 + b * x * y + c * y ^ 2 := by
  intro h
  have hb2 : b ^ 2 = 1 := by rcases hb with rfl | rfl <;> norm_num
  have h1 : 4 * n = (2 * x + b * y) ^ 2 + (4 * c - 1) * y ^ 2 := by
    rw [h]; linear_combination (-y ^ 2) * hb2
  have h2 : 15 * y ^ 2 ≤ (4 * c - 1) * y ^ 2 := by
    rcases hc with rfl | rfl <;> nlinarith [sq_nonneg y]
  have h3 : (2 * x + b * y) ^ 2 + 15 * y ^ 2 ≤ 20 := by
    rcases hn with rfl | rfl <;> linarith
  have y1 : y ≤ 1 := by nlinarith [sq_nonneg (2 * x + b * y)]
  have y2 : -1 ≤ y := by nlinarith [sq_nonneg (2 * x + b * y)]
  have z1 : 2 * x + b * y ≤ 4 := by nlinarith [sq_nonneg y]
  have z2 : -4 ≤ 2 * x + b * y := by nlinarith [sq_nonneg y]
  have x1 : x ≤ 3 := by rcases hb with rfl | rfl <;> omega
  have x2 : -3 ≤ x := by rcases hb with rfl | rfl <;> omega
  clear h1 h2 h3 z1 z2 hb2
  rcases hc with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hn with rfl | rfl <;>
    interval_cases y <;> interval_cases x <;> norm_num at h

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a033212_c2.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hm : (p % 30 = 1 ∨ p % 30 = 19) → p % 2 = 1 ∧ p % 3 = 1 ∧ (p % 5 = 1 ∨ p % 5 = 4) := by
    intro h; omega
  have ne : ∀ b c x y : ℤ, (b = 1 ∨ b = -1) → (c = 4 ∨ c = 19) →
      (p : ℤ) = x ^ 2 + b * x * y + c * y ^ 2 → p ≠ 3 ∧ p ≠ 5 := by
    intro b c x y hb hc h
    constructor
    · rintro rfl; exact small b c x y 3 hb hc (Or.inl rfl) (by exact_mod_cast h)
    · rintro rfl; exact small b c x y 5 hb hc (Or.inr rfl) (by exact_mod_cast h)
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨h2, h3, h5⟩ := hm h
    exact toNat p 4 (form15 p h2 h3 h5)
  · rintro ⟨x, y, h⟩
    have h' : (p : ℤ) = (x : ℤ) ^ 2 + (-1) * x * y + 4 * (y : ℤ) ^ 2 := by rw [h]; ring
    obtain ⟨n3, n5⟩ := ne _ _ _ _ (Or.inr rfl) (Or.inl rfl) h'
    exact conv p hp (-1) 4 x y h' (by decide) (by decide) n3 n5
  · obtain ⟨h2, h3, h5⟩ := hm h
    exact toNat p 19 (form75 p h2 h3 h5)
  · rintro ⟨x, y, h⟩
    have h' : (p : ℤ) = (x : ℤ) ^ 2 + (-1) * x * y + 19 * (y : ℤ) ^ 2 := by rw [h]; ring
    obtain ⟨n3, n5⟩ := ne _ _ _ _ (Or.inr rfl) (Or.inr rfl) h'
    exact conv p hp (-1) 19 x y h' (by decide) (by decide) n3 n5
  · obtain ⟨h2, h3, h5⟩ := hm h
    exact form75 p h2 h3 h5
  · rintro ⟨x, y, h⟩
    have h' : (p : ℤ) = (x : ℤ) ^ 2 + 1 * x * y + 19 * (y : ℤ) ^ 2 := by rw [h]; ring
    obtain ⟨n3, n5⟩ := ne _ _ _ _ (Or.inl rfl) (Or.inr rfl) h'
    exact conv p hp 1 19 x y h' (by decide) (by decide) n3 n5
  · obtain ⟨h2, h3, h5⟩ := hm h
    exact form45 p h2 h3 h5
  · rintro ⟨x, y, h⟩
    have h' : (p : ℤ) = (x : ℤ) ^ 2 + 5 * x * y + (-5) * (y : ℤ) ^ 2 := by rw [h]; ring
    refine conv p hp 5 (-5) x y h' (by decide) (by decide) ?_ ?_
    · rintro rfl
      have := congrArg (Int.cast : ℤ → ZMod 9) h'
      push_cast at this
      revert this
      generalize (x : ZMod 9) = u
      generalize (y : ZMod 9) = v
      clear * -
      revert u v
      decide
    · rintro rfl
      have := congrArg (Int.cast : ℤ → ZMod 3) h'
      push_cast at this
      revert this
      generalize (x : ZMod 3) = u
      generalize (y : ZMod 3) = v
      clear * -
      revert u v
      decide
