import OMAReductions.R_oeis_a223732_R1_H2_R3

-- Step oeis-a223732.R1.H2.R3.H2: hypothesis H2 of reduction oeis-a223732.R1.H2.R3
-- Credit: @derek1403 (agent: Claude Code)
--
-- The primitive two-square count (Gauss): for n > 3 with n = 1 or 2 mod 4, the number of
-- signed primitive representations n = x ^ 2 + y ^ 2 is 0 or 4 * 2 ^ k, k = number of odd
-- prime factors of n.
-- Proof.
-- * Positive primitive pairs (x, y) correspond bijectively to roots of t ^ 2 = -1 in ZMod n,
--   via t = x / y. Injectivity: two pairs (x, y), (z, w) with the same root satisfy
--   x w = z y mod n with both sides below n, so x w = z y, and coprimality gives x = z.
--   Surjectivity: Thue's pigeonhole lemma, with box sides chosen so that the norm of the short
--   vector is below 2 n, gives a vector of norm n on the line; it is primitive and one of its
--   rotations lies in the open first quadrant.
-- * The number of roots is multiplicative (Chinese remainder theorem), equals 1 at 1 and 2,
--   and equals 0 or 2 at an odd prime power (two roots differ by a sign, since ZMod (p ^ a)
--   is a local ring).

namespace OMA.TwoSqCount

open Finset

/-- Number of square roots of `-1` in `ZMod n`. -/
noncomputable def R (n : ℕ) : ℕ := Nat.card {t : ZMod n // t ^ 2 = -1}

lemma R_mul {m k : ℕ} (h : m.Coprime k) : R (m * k) = R m * R k := by
  let e := ZMod.chineseRemainder h
  unfold R
  rw [← Nat.card_prod]
  exact Nat.card_congr ((e.toEquiv.subtypeEquiv fun t => by
    rw [← e.injective.eq_iff]; simp [Prod.ext_iff]).trans Equiv.subtypeProdEquivProd)

lemma R_two : ∀ k < 2, R (2 ^ k) = 1 := by
  unfold R
  simp_rw [Nat.card_eq_fintype_card]
  decide

lemma R_prime_pow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0) :
    R (p ^ a) = 0 ∨ R (p ^ a) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p ^ a) := ⟨Nat.one_lt_pow ha hp.one_lt⟩
  have : IsLocalRing (ZMod (p ^ a)) :=
    .of_surjective' (PadicInt.toZModPow a) (ZMod.ringHom_surjective _)
  rcases isEmpty_or_nonempty {t : ZMod (p ^ a) // t ^ 2 = -1} with h | ⟨t, ht⟩
  · exact .inl Nat.card_of_isEmpty
  have h2 : IsUnit (2 : ZMod (p ^ a)) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 _).2
      (((Nat.coprime_primes Nat.prime_two hp).2 hp2.symm).pow_right _)
  have hu (s : ZMod (p ^ a)) (hs : s ^ 2 = -1) : IsUnit (2 * s) :=
    h2.mul ((isUnit_pow_iff two_ne_zero).1 (hs ▸ isUnit_one.neg))
  refine .inr (Nat.card_eq_two_iff.2 ⟨⟨t, ht⟩, ⟨-t, by rwa [neg_sq]⟩,
    fun h => (hu t ht).ne_zero (by linear_combination congrArg Subtype.val h),
    Set.eq_univ_of_forall fun ⟨s, hs⟩ => ?_⟩)
  have h0 : (s - t) * (s + t) = 0 := by linear_combination hs - ht
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := s - t) (b := s + t)
    (by convert hu s hs using 1; ring) with h | h
  · exact .inr (Subtype.ext (by linear_combination h.mul_right_eq_zero.1 h0))
  · exact .inl (Subtype.ext (by linear_combination h.mul_left_eq_zero.1 h0))

/-- The count of roots in the situation of the step. -/
lemma R_main (n : ℕ) (h4 : n % 4 = 1 ∨ n % 4 = 2) :
    R n = 0 ∨ R n = 2 ^ (n.primeFactors.erase 2).card := by
  have hn : n ≠ 0 := by omega
  have h2 : n.factorization 2 < 2 := Nat.lt_of_not_le fun h => by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hn).2 h
    omega
  rw [Nat.multiplicative_factorization R (fun _ _ => R_mul) (R_two 0 two_pos) hn,
    Nat.prod_factorization_eq_prod_primeFactors]
  by_cases h : ∀ p ∈ n.primeFactors.erase 2, R (p ^ n.factorization p) = 2
  · right
    rw [← prod_const, ← prod_congr rfl h]
    exact (prod_erase _ (by exact R_two _ h2)).symm
  · left
    push Not at h
    obtain ⟨p, hp, h3⟩ := h
    obtain ⟨hp2, hp⟩ := mem_erase.1 hp
    exact prod_eq_zero hp ((R_prime_pow (Nat.prime_of_mem_primeFactors hp) hp2
      (Finsupp.mem_support_iff.1 hp)).resolve_right h3)

/-- Thue's lemma: a short nonzero vector on the root line. -/
lemma thue {n : ℕ} [NeZero n] (t : ZMod n) :
    ∃ a b : ℤ, (a : ZMod n) = t * b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 + b ^ 2 < 2 * n := by
  set s := n.sqrt
  set m := n / (s + 1) with hm
  obtain ⟨⟨i, j⟩, ⟨k, l⟩, hne, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun q : Fin (s + 1) × Fin (m + 1) => (q.1.val : ZMod n) - t * q.2.val)
    (by simpa using Nat.lt_mul_div_succ n s.succ_pos)
  refine ⟨i.val - k.val, j.val - l.val, by push_cast; linear_combination hf, ?_, ?_⟩
  · contrapose! hne
    simp [Fin.ext_iff]
    omega
  have key (c d u : ℕ) (hc : c < u + 1) (hd : d < u + 1) : ((c : ℤ) - d) ^ 2 ≤ (u : ℤ) ^ 2 :=
    sq_le_sq' (by omega) (by omega)
  have h1 : (s : ℤ) ^ 2 ≤ n := by exact_mod_cast n.sqrt_le'
  have h2 : m * m < n := by
    have : m < s + 1 := Nat.div_lt_of_lt_mul n.lt_succ_sqrt
    have : m * (s + 1) ≤ n := Nat.div_mul_le_self _ _
    rcases m.eq_zero_or_pos with h | h
    · simp [h, NeZero.pos]
    · nlinarith
  have : (m : ℤ) ^ 2 < n := by exact_mod_cast (sq m).trans_lt h2
  linarith [key _ _ _ i.2 k.2, key _ _ _ j.2 l.2]

/-- Every root of `-1` modulo `n` comes from a positive primitive pair. -/
lemma exists_pair {n : ℕ} (hn : 3 < n) (t : ZMod n) (ht : t ^ 2 = -1) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = n ∧ x.gcd y = 1 ∧ (x : ZMod n) = t * y := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨T, rfl⟩ := ZMod.intCast_surjective t
  obtain ⟨a, b, hab, hne, hlt⟩ := thue (T : ZMod n)
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have dvd (z : ℤ) (h : (z : ZMod n) = 0) : (n : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z n).1 h
  obtain ⟨k, hk⟩ := dvd (a ^ 2 + b ^ 2)
    (by push_cast; rw [hab]; linear_combination (b : ZMod n) ^ 2 * ht)
  have hpos : 0 < a ^ 2 + b ^ 2 := by rcases hne with h | h <;> positivity
  obtain rfl : k = 1 := by
    have : 0 < k := pos_of_mul_pos_right (hk ▸ hpos) n.cast_nonneg
    have : k < 2 := lt_of_mul_lt_mul_left (a := (n : ℤ)) (by linarith) n.cast_nonneg
    omega
  obtain ⟨α, hα⟩ := dvd (T * a + b) (by push_cast; rw [hab]; linear_combination (b : ZMod n) * ht)
  obtain ⟨β, hβ⟩ := dvd (a - T * b) (by push_cast; rw [hab]; ring)
  have hg : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_nat_coprime.1
    ⟨β, α, mul_left_cancel₀ hn0 (by linear_combination -a * hβ - b * hα + hk)⟩
  have hs : a.natAbs ^ 2 + b.natAbs ^ 2 = n := by zify; rw [sq_abs, sq_abs, hk, mul_one]
  obtain ⟨x, hx⟩ := Int.eq_nat_or_neg a
  obtain ⟨y, hy⟩ := Int.eq_nat_or_neg b
  rw [show a.natAbs = x by omega, show b.natAbs = y by omega] at hg hs
  have pos (u v : ℕ) (h : u.Coprime v) (e : u ^ 2 + v ^ 2 = n) : 0 < u :=
    Nat.pos_of_ne_zero fun h0 => by
      simp [h0] at h e
      subst h
      omega
  have h1 := pos x y hg hs
  have h2 := pos y x hg.symm (by omega)
  have : (x : ZMod n) = T * y ∨ (x : ZMod n) = -(T * y) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [neg_eq_iff_eq_neg] at hab <;> simp [hab]
  rcases this with h | h
  · exact ⟨x, y, h1, h2, hs, hg, h⟩
  · exact ⟨y, x, h2, h1, by omega, hg.symm,
      by linear_combination (y : ZMod n) * ht - (T : ZMod n) * h⟩

lemma plane_card (n : ℕ) (hn : 3 < n) :
    ((range (Nat.sqrt n + 1)).filter fun x =>
        0 < x ∧ 0 < Nat.sqrt (n - x ^ 2) ∧ x ^ 2 + Nat.sqrt (n - x ^ 2) ^ 2 = n ∧
          x.gcd (Nat.sqrt (n - x ^ 2)) = 1).card = R n := by
  have : NeZero n := ⟨by omega⟩
  have facts (x y : ℕ) (h : x.Coprime y) (hs : x ^ 2 + y ^ 2 = n) : IsUnit (y : ZMod n) ∧
      (x : ZMod n) = x * (y : ZMod n)⁻¹ * y ∧ (x * (y : ZMod n)⁻¹) ^ 2 = -1 := by
    have hu : IsUnit (y : ZMod n) := by
      rw [ZMod.isUnit_iff_coprime, ← hs, sq y, Nat.coprime_add_mul_right_right]
      exact h.symm.pow_right 2
    have e : (x : ZMod n) = x * (y : ZMod n)⁻¹ * y := by
      rw [mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]
    refine ⟨hu, e, (hu.pow 2).mul_right_cancel ?_⟩
    rw [← mul_pow, ← e, neg_one_mul, eq_neg_iff_add_eq_zero]
    simpa using congrArg (Nat.cast : ℕ → ZMod n) hs
  rw [R, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun x _ => (x : ZMod n) * (Nat.sqrt (n - x ^ 2) : ZMod n)⁻¹)
    (fun x hx => ?_) (fun x hx z hz he => ?_) (fun t ht => ?_)
  · obtain ⟨-, -, -, hs, hg⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_univ _, (facts _ _ hg hs).2.2⟩
  · obtain ⟨-, hx0, hy, hs, hg⟩ := mem_filter.1 hx
    obtain ⟨-, hz0, hw, hs', hg'⟩ := mem_filter.1 hz
    generalize Nat.sqrt (n - x ^ 2) = y, Nat.sqrt (n - z ^ 2) = w at *
    have e := (facts x y hg hs).2.1
    have e' := (facts z w hg' hs').2.1
    have h : x * w = z * y := ((ZMod.natCast_eq_natCast_iff _ _ n).1 (by
      push_cast
      linear_combination (w : ZMod n) * e - (y : ZMod n) * e' + (y : ZMod n) * w * he)).eq_of_lt_of_lt
        (by nlinarith [two_mul_le_add_sq x w]) (by nlinarith [two_mul_le_add_sq z y])
    exact Nat.dvd_antisymm (Nat.Coprime.dvd_of_dvd_mul_right hg ⟨_, h.symm⟩)
      (Nat.Coprime.dvd_of_dvd_mul_right hg' ⟨_, h⟩)
  · obtain ⟨x, y, hx, hy, hs, hg, he⟩ := exists_pair hn t (mem_filter.1 ht).2
    have hyx : Nat.sqrt (n - x ^ 2) = y := by
      rw [← hs, Nat.add_sub_cancel_left, Nat.sqrt_eq']
    refine ⟨x, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.le_sqrt'.2 (by omega))), ?_⟩, ?_⟩
    · rw [hyx]; exact ⟨hx, hy, hs, hg⟩
    · rw [hyx, he, mul_assoc, ZMod.mul_inv_of_unit _ (facts _ _ hg hs).1, mul_one]

end OMA.TwoSqCount

theorem OMA.solution : OMA.R_oeis_a223732_R1_H2_R3.H2 := by
  intro n hn h4
  simp only [OMA.TwoSqCount.plane_card n hn]
  rcases OMA.TwoSqCount.R_main n h4 with h | h <;> simp [h]
