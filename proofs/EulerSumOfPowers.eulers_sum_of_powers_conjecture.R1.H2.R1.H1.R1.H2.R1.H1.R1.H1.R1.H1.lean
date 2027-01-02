import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @Qwert-ly

/-!
Direct proof of the Euler sum of powers leaf step.
-/

namespace EulerPowersAux

-- The certificates list h distinct roots. The degree bound proves completeness,
-- so the kernel only needs to test successors of the listed residues.
private def powMod (q t : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | n + 1 => powMod q t n * t % q

private theorem powMod_eq (q t n : ℕ) : powMod q t n = t ^ n % q := by
  induction n with
  | zero => rw [powMod, pow_zero]
  | succ n ih => rw [powMod, ih, Nat.mod_mul_mod, pow_succ]

private theorem root_iff {q : ℕ} (hq : q.Prime) (t h : ℕ) :
    (t : ZMod q) ^ h = 1 ↔ powMod q t h = 1 := by
  let : NeZero q := ⟨hq.ne_zero⟩
  rw [powMod_eq, ← Nat.cast_pow, ← (ZMod.val_injective q).eq_iff,
    ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hq.one_lt]

private abbrev Checks (p h q : ℕ) (xs : List ℕ) : Prop :=
  p < q ∧ p * h = q - 1 ∧ 0 < h ∧ powMod q p h ≠ 1 ∧
  xs.Nodup ∧ xs.length = h ∧
  (xs.all fun t => decide (t < q ∧ powMod q t h = 1 ∧ powMod q (t + 1) h ≠ 1)) = true

private def Auxiliary (p : ℕ) : Prop :=
  ∃ h q : ℕ, q.Prime ∧ p < q ∧ p * h = q - 1 ∧ (p : ZMod q) ^ h ≠ 1 ∧
    ∀ t : ZMod q, t ^ h = 1 → (t + 1) ^ h ≠ 1

private theorem certify (p h q : ℕ) (xs : List ℕ) (hq : q.Prime)
    (hc : Checks p h q xs) : Auxiliary p := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨hpq, he, hh, hbad, hnd, hlen, hall⟩ := hc
  refine ⟨h, q, hq, hpq, he, fun e => hbad ((root_iff hq p h).mp e), ?_⟩
  have check : ∀ t ∈ xs, t < q ∧ powMod q t h = 1 ∧ powMod q (t + 1) h ≠ 1 :=
    fun t ht => of_decide_eq_true (List.all_eq_true.mp hall t ht)
  let roots := Polynomial.nthRootsFinset h (1 : ZMod q)
  have sub : xs.toFinset ⊆ roots.image ZMod.val := by
    intro t ht
    obtain ⟨hlt, ht1, _⟩ := check t (List.mem_toFinset.mp ht)
    exact Finset.mem_image.mpr ⟨(t : ZMod q),
      (Polynomial.mem_nthRootsFinset hh _).mpr ((root_iff hq t h).mpr ht1),
      ZMod.val_natCast_of_lt hlt⟩
  have bound : roots.card ≤ h := by
    unfold roots
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have cover : xs.toFinset = roots.image ZMod.val := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [List.toFinset_card_of_nodup hnd, hlen]
    exact Finset.card_image_le.trans bound
  intro t ht hnext
  have hm : t.val ∈ xs.toFinset := by
    rw [cover]
    exact Finset.mem_image.mpr ⟨t, (Polynomial.mem_nthRootsFinset hh _).mpr ht, rfl⟩
  apply (check t.val (List.mem_toFinset.mp hm)).2.2
  apply (root_iff hq (t.val + 1) h).mp
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  exact hnext

private theorem cert307 : Auxiliary 307 :=
  certify 307 4 1229
    [1, 597, 632, 1228] (by norm_num) (by decide)

private theorem cert311 : Auxiliary 311 :=
  certify 311 20 6221
    [1, 296, 388, 522, 1013, 1121, 1240, 2103, 2757, 2870,
     3351, 3464, 4118, 4981, 5100, 5208, 5699, 5833, 5925, 6220] (by norm_num) (by decide)

private theorem cert313 : Auxiliary 313 :=
  certify 313 16 5009
    [1, 463, 488, 539, 893, 1018, 2288, 2445, 2564, 2721,
     3991, 4116, 4470, 4521, 4546, 5008] (by norm_num) (by decide)

private theorem cert317 : Auxiliary 317 :=
  certify 317 26 8243
    [1, 542, 656, 1103, 1700, 1816, 2395, 2984, 3293, 3355,
     3913, 3925, 3939, 4304, 4318, 4330, 4888, 4950, 5259, 5848,
     6427, 6543, 7140, 7587, 7701, 8242] (by norm_num) (by decide)

private theorem cert331 : Auxiliary 331 :=
  certify 331 16 5297
    [1, 91, 385, 609, 1397, 2044, 2313, 2449, 2848, 2984,
     3253, 3900, 4688, 4912, 5206, 5296] (by norm_num) (by decide)

private theorem cert337 : Auxiliary 337 :=
  certify 337 10 3371
    [1, 591, 1175, 1303, 1485, 1886, 2068, 2196, 2780, 3370] (by norm_num) (by decide)

private theorem cert347 : Auxiliary 347 :=
  certify 347 8 2777
    [1, 190, 224, 905, 1872, 2553, 2587, 2776] (by norm_num) (by decide)

private theorem cert349 : Auxiliary 349 :=
  certify 349 10 3491
    [1, 267, 523, 1231, 1469, 2022, 2260, 2968, 3224, 3490] (by norm_num) (by decide)

private theorem cert353 : Auxiliary 353 :=
  certify 353 14 4943
    [1, 12, 144, 412, 964, 1682, 1728, 3215, 3261, 3979,
     4531, 4799, 4931, 4942] (by norm_num) (by decide)

private theorem cert359 : Auxiliary 359 :=
  certify 359 2 719
    [1, 718] (by norm_num) (by decide)

private theorem cert367 : Auxiliary 367 :=
  certify 367 10 3671
    [1, 129, 846, 996, 1714, 1957, 2675, 2825, 3542, 3670] (by norm_num) (by decide)

private theorem cert373 : Auxiliary 373 :=
  certify 373 4 1493
    [1, 432, 1061, 1492] (by norm_num) (by decide)

private abbrev Sieve (n : ℕ) : Prop :=
  n % 2 ≠ 0 → n % 3 ≠ 0 → n % 5 ≠ 0 → n % 7 ≠ 0 →
  n % 11 ≠ 0 → n % 13 ≠ 0 → n % 17 ≠ 0 → n % 19 ≠ 0 →
  n = 307 ∨ n = 311 ∨ n = 313 ∨ n = 317 ∨ n = 331 ∨ n = 337 ∨
  n = 347 ∨ n = 349 ∨ n = 353 ∨ n = 359 ∨ n = 367 ∨ n = 373

private theorem sieve_band :
    (List.range 75).all (fun i => decide (Sieve (301 + i))) = true := by decide

private theorem auxiliary_of_band {p : ℕ} (lo : 300 < p) (hi : p ≤ 375)
    (hp : p.Prime) : Auxiliary p := by
  have avoid (d : ℕ) (hd : 2 ≤ d) (hle : d ≤ 19) : p % d ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
    omega
  have hs : Sieve p := by
    have hb := List.all_eq_true.mp sieve_band (p - 301)
      (List.mem_range.mpr (by omega))
    rw [show 301 + (p - 301) = p by omega] at hb
    exact of_decide_eq_true hb
  have casesP := hs
    (avoid 2 (by decide) (by decide)) (avoid 3 (by decide) (by decide))
    (avoid 5 (by decide) (by decide)) (avoid 7 (by decide) (by decide))
    (avoid 11 (by decide) (by decide)) (avoid 13 (by decide) (by decide))
    (avoid 17 (by decide) (by decide)) (avoid 19 (by decide) (by decide))
  rcases casesP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert307
  · exact cert311
  · exact cert313
  · exact cert317
  · exact cert331
  · exact cert337
  · exact cert347
  · exact cert349
  · exact cert353
  · exact cert359
  · exact cert367
  · exact cert373

-- Track the cofactor together with its value modulo u + v.
private theorem difference (u v : ℤ) (n : ℕ) :
    ∃ B k : ℤ, (u + v) * B = u ^ (n + 1) - (-v) ^ (n + 1) ∧
      B = ((n + 1 : ℕ) : ℤ) * u ^ n + (u + v) * k := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨B, k, hB, hk⟩ := ih
    refine ⟨u ^ (n + 1) - v * B, -((n + 1 : ℕ) : ℤ) * u ^ n - v * k, ?_, ?_⟩
    · calc
        (u + v) * (u ^ (n + 1) - v * B)
            = (u + v) * u ^ (n + 1) - v * ((u + v) * B) := by ring
        _ = (u + v) * u ^ (n + 1) - v * (u ^ (n + 1) - (-v) ^ (n + 1)) := by rw [hB]
        _ = u ^ (n + 2) - (-v) ^ (n + 2) := by
            rw [pow_succ u (n + 1), pow_succ (-v) (n + 1)]
            ring
    · rw [hk, pow_succ u n]
      push_cast
      ring

private theorem split_powers {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {u v w : ℤ} (huv : IsCoprime u v) (hwp : IsCoprime w (p : ℤ))
    (he : u ^ p + v ^ p + w ^ p = 0) :
    ∃ r s k : ℤ, u + v = r ^ p ∧
      s ^ p = (p : ℤ) * u ^ (p - 1) + (u + v) * k := by
  obtain ⟨B, k, hB, hk⟩ := difference u v (p - 1)
  rw [Nat.sub_add_cancel hp.one_le, ho.neg_pow, sub_neg_eq_add] at hB
  rw [Nat.sub_add_cancel hp.one_le] at hk
  have prod : (u + v) * B = (-w) ^ p := by
    rw [hB, ho.neg_pow]
    exact eq_neg_of_add_eq_zero_left he
  have hdp : IsCoprime (u + v) (p : ℤ) := by
    have hw : IsCoprime ((-w) ^ p) (p : ℤ) := hwp.neg_left.pow_left
    rw [← prod] at hw
    exact hw.of_mul_left_left
  have hdu : IsCoprime (u + v) u := by
    simpa only [mul_one] using huv.symm.mul_add_left_left 1
  have hcop : IsCoprime (u + v) B := by
    rw [hk]
    exact (hdp.mul_right (hdu.pow_right (n := p - 1))).add_mul_left_right k
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcop ho prod
  exact ⟨r, s, k, hr, hs.symm.trans hk⟩

private theorem power_root {p h q : ℕ} [Fact q.Prime] (hp : p.Prime)
    (he : p * h = q - 1) {a r : ZMod q} (ha : a ≠ 0) (hr : a = r ^ p) :
    a ^ h = 1 := by
  have hn : r ≠ 0 := by
    intro hz
    apply ha
    rw [hr, hz, zero_pow hp.ne_zero]
  rw [hr, ← pow_mul, he]
  exact ZMod.pow_card_sub_one_eq_one hn

private theorem no_sum {h q : ℕ} [Fact q.Prime]
    (gap : ∀ t : ZMod q, t ^ h = 1 → (t + 1) ^ h ≠ 1)
    {a b c : ZMod q} (hb : b ≠ 0)
    (ha1 : a ^ h = 1) (hb1 : b ^ h = 1) (hc1 : c ^ h = 1)
    (he : a + b = c) : False := by
  have e : a / b + 1 = c / b := by rw [← he, add_div, div_self hb]
  apply gap (a / b) (by rw [div_pow, ha1, hb1, div_one])
  rw [e, div_pow, hc1, hb1, div_one]

private theorem nonzero_of_coprime {q : ℕ} [Fact q.Prime] {a c : ℤ}
    (hac : IsCoprime a c) (hc : (c : ZMod q) = 0) : (a : ZMod q) ≠ 0 := by
  have h : IsCoprime (a : ZMod q) (c : ZMod q) := hac.map (Int.castRingHom (ZMod q))
  exact h.ne_zero_or_ne_zero.resolve_right (fun hn => hn hc)

-- With c zero modulo q, all three pair sums are p-th powers. First use
-- a + c and b + c to force a + b to vanish, then use its cofactor.
private theorem zero_case {p h q : ℕ} [Fact q.Prime] (hp : p.Prime) (ho : Odd p)
    (hpq : p < q) (he : p * h = q - 1) (hbad : (p : ZMod q) ^ h ≠ 1)
    (gap : ∀ t : ZMod q, t ^ h = 1 → (t + 1) ^ h ≠ 1)
    {a b c : ℤ} (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hap : IsCoprime a (p : ℤ)) (hbp : IsCoprime b (p : ℤ)) (hcp : IsCoprime c (p : ℤ))
    (hsum : a ^ p + b ^ p + c ^ p = 0) (hc : (c : ZMod q) = 0) : False := by
  have ha := nonzero_of_coprime hac hc
  have hb := nonzero_of_coprime hbc hc
  obtain ⟨r, s, k, hr, hs⟩ := split_powers hp ho hab hcp hsum
  obtain ⟨x, _, _, hx, _⟩ := split_powers hp ho hac hbp
    (by rw [add_right_comm]; exact hsum)
  obtain ⟨y, _, _, hy, _⟩ := split_powers hp ho hbc hap
    (by rw [add_comm _ (a ^ p), ← add_assoc]; exact hsum)
  have hxq := congrArg (fun z : ℤ => (z : ZMod q)) hx
  have hyq := congrArg (fun z : ℤ => (z : ZMod q)) hy
  have hrq := congrArg (fun z : ℤ => (z : ZMod q)) hr
  have hsq := congrArg (fun z : ℤ => (z : ZMod q)) hs
  simp only [Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_natCast, hc, add_zero]
    at hxq hyq hrq hsq
  have ha1 := power_root hp he ha hxq
  have hb1 := power_root hp he hb hyq
  have hz : (a : ZMod q) + (b : ZMod q) = 0 := by
    by_contra hn
    exact no_sum gap hb ha1 hb1 (power_root hp he hn hrq) rfl
  rw [hz, zero_mul, add_zero] at hsq
  have hpn : (p : ZMod q) ≠ 0 := by
    intro h0
    exact hpq.not_ge (Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p q).mp h0))
  have hs1 := power_root hp he (mul_ne_zero hpn (pow_ne_zero (p - 1) ha)) hsq.symm
  rw [mul_pow, ← pow_mul, pow_mul' (a : ZMod q) (p - 1) h, ha1, one_pow, mul_one] at hs1
  exact hbad hs1

private theorem first_case {p : ℕ} (hp : p.Prime) (ho : Odd p) (aux : Auxiliary p)
    {a b c : ℤ} (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hap : IsCoprime a (p : ℤ)) (hbp : IsCoprime b (p : ℤ)) (hcp : IsCoprime c (p : ℤ))
    (hsum : a ^ p + b ^ p + c ^ p = 0) : False := by
  obtain ⟨h, q, hq, hpq, he, hbad, gap⟩ := aux
  let : Fact q.Prime := ⟨hq⟩
  by_cases hc : (c : ZMod q) = 0
  · exact zero_case hp ho hpq he hbad gap hab hac hbc hap hbp hcp hsum hc
  by_cases ha : (a : ZMod q) = 0
  · exact zero_case hp ho hpq he hbad gap hbc hab.symm hac.symm hbp hcp hap
      (by rw [add_comm _ (a ^ p), ← add_assoc]; exact hsum) ha
  by_cases hb : (b : ZMod q) = 0
  · exact zero_case hp ho hpq he hbad gap hac hab hbc.symm hap hcp hbp
      (by rw [add_right_comm]; exact hsum) hb
  have eq := congrArg (fun z : ℤ => (z : ZMod q)) hsum
  simp only [Int.cast_add, Int.cast_pow, Int.cast_zero] at eq
  have hneg : (a : ZMod q) ^ p + (b : ZMod q) ^ p = (-(c : ZMod q)) ^ p := by
    rw [ho.neg_pow]
    exact eq_neg_of_add_eq_zero_left eq
  exact no_sum gap (pow_ne_zero p hb)
    (power_root hp he (pow_ne_zero p ha) rfl)
    (power_root hp he (pow_ne_zero p hb) rfl)
    (power_root hp he (pow_ne_zero p (neg_ne_zero.mpr hc)) rfl) hneg

end EulerPowersAux

open EulerPowersAux in
theorem OMA.solution : OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p x y z lo hi hp hp5 _ _ _ _ _ hxy hxz hyz _ hpx hpy hpz eq
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hxp := (hp.coprime_iff_not_dvd.mpr hpx).symm.isCoprime
  have hyp := (hp.coprime_iff_not_dvd.mpr hpy).symm.isCoprime
  have hzp := (hp.coprime_iff_not_dvd.mpr hpz).symm.isCoprime
  refine first_case hp ho (auxiliary_of_band lo hi hp)
    hxy.isCoprime hxz.isCoprime.neg_right hyz.isCoprime.neg_right
    hxp hyp hzp.neg_left ?_
  rw [ho.neg_pow]
  have he : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast eq
  rw [he, add_neg_cancel]
