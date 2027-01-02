import OMAStatements.S_oeis_a320632
import Mathlib

namespace OMA.P_a320632
open ArithmeticFunction OMA.S_oeis_a320632
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

lemma lt_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : 1 < p ^ a := Nat.one_lt_pow ha.ne' hp.one_lt

lemma peel {k : ℕ} (hk : 0 < k) (hk1 : k ≠ 1) : ∃ p a m, p.Prime ∧ 0 < a ∧ p.Coprime m ∧ 0 < m ∧
    k = p ^ a * m ∧ ω k = ω m + 1 ∧ Ω k = Ω m + a ∧ k.divisors.card = (a + 1) * m.divisors.card := by
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
  obtain ⟨a, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
  have hm : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero p)
  have ha : a ≠ 0 := by rintro rfl; exact hpm (by simpa using hpk)
  have hc := hp.coprime_iff_not_dvd.2 hpm
  have hcop := hc.pow_left a
  refine ⟨p, a, m, hp, by omega, hc, by omega, rfl, ?_, ?_, ?_⟩
  · rw [cardDistinctFactors_mul hcop, cardDistinctFactors_apply_prime_pow hp ha, add_comm]
  · rw [cardFactors_mul (pow_ne_zero _ hp.ne_zero) hm, cardFactors_apply_prime_pow hp, add_comm]
  · rw [hcop.card_divisors_mul, ← sigma_zero_apply, sigma_zero_apply_prime_pow hp]

lemma bounds (k : ℕ) (hk : 0 < k) :
    ω k ≤ Ω k ∧ 2 ^ ω k * (2 + Ω k) ≤ 2 * k.divisors.card + 2 ^ ω k * ω k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases eq_or_ne k 1 with rfl | hk1
  · simp
  obtain ⟨p, a, m, hp, ha, -, hm, hkm, hw, hO, hd⟩ := peel hk hk1
  obtain ⟨h1, h2⟩ := ih m (by rw [hkm]; exact lt_mul_of_one_lt_left hm (lt_pow hp ha)) hm
  rw [hw, hO, hd]
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h1
  refine ⟨by omega, ?_⟩
  rw [hy] at h2 ⊢
  rw [pow_succ]
  have hP := Nat.mul_le_mul_left (a' + 2) h2
  nlinarith [Nat.zero_le (a' * 2 ^ ω m * y)]

lemma powf (w : ℕ) (hw : 4 ≤ w) : 2 * w ≤ 2 ^ w ∧ w * w + 3 ≤ 2 ^ w + w := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; constructor <;> nlinarith

lemma arith {D O w : ℕ} (h3 : 3 ≤ w) (hO : 4 ≤ O) (hwO : w ≤ O)
    (hL : 2 ^ w * (2 + O) ≤ 2 * D + 2 ^ w * w) : (D : ℤ) - 2 > ((O : ℤ) - 1) * w := by
  rcases h3.eq_or_lt with rfl | h4
  · norm_num at hL ⊢; omega
  have h := powf w h4
  zify at hL h hwO
  nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 hwO)]

lemma quad {k A B C D : ℕ} (hA : 1 < A) (hB : 1 < B) (hC : 1 < C) (hD : 1 < D) (h1 : B.Coprime C)
    (h2 : A.Coprime D) (hk : A * B * (D * C) = k) : InSeq k := by
  have h : ∀ x ∈ ({A * B, D * C} : Multiset ℕ), ∀ y ∈ ({A * C, D * B} : Multiset ℕ),
      ¬x ∣ y ∧ ¬y ∣ x := by
    simp [Nat.mul_dvd_mul_iff_left, Nat.mul_dvd_mul_iff_right, Nat.zero_lt_of_lt hA,
      Nat.zero_lt_of_lt hB, Nat.zero_lt_of_lt hC, Nat.zero_lt_of_lt hD,
      mt h1.eq_one_of_dvd hB.ne', mt h1.symm.eq_one_of_dvd hC.ne', mt h2.eq_one_of_dvd hA.ne',
      mt h2.symm.eq_one_of_dvd hD.ne']
  refine ⟨{A * B, D * C}, {A * C, D * B}, ⟨?_, by simp [← hk]⟩, ⟨?_, by simp [← hk]; ring⟩,
    fun e => (h _ (by simp) (A * B) (by rw [← e]; simp)).1 dvd_rfl, h⟩
  · simp [one_lt_mul'' hA hB, one_lt_mul'' hD hC]
  · simp [one_lt_mul'' hA hC, one_lt_mul'' hD hB]

lemma notS_qpp {q r c : ℕ} (hq : q.Prime) (hr : r.Prime) : ¬InSeq (q * r ^ c) := by
  rintro ⟨F, G, ⟨-, hF⟩, ⟨-, hG⟩, -, h⟩
  have key : ∀ H : Multiset ℕ, H.prod = q * r ^ c → ∃ i, q * r ^ i ∈ H := by
    intro H hH
    obtain ⟨x, hx, y, rfl⟩ := hq.prime.exists_mem_multiset_dvd (hH ▸ dvd_mul_right q _)
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hr).1
      (Nat.dvd_of_mul_dvd_mul_left hq.pos (hH ▸ Multiset.dvd_prod hx))
    exact ⟨i, hx⟩
  obtain ⟨i, hx⟩ := key F hF
  obtain ⟨j, hy⟩ := key G hG
  rcases le_total i j with hij | hij
  · exact (h _ hx _ hy).1 (mul_dvd_mul_left q (pow_dvd_pow r hij))
  · exact (h _ hx _ hy).2 (mul_dvd_mul_left q (pow_dvd_pow r hij))

lemma notS_cf3 {k : ℕ} (hk : Ω k ≤ 3) : ¬InSeq k := by
  rintro ⟨F, G, ⟨hF, rfl⟩, ⟨hG, hGF⟩, hne, h⟩
  have h2 : ∀ n ∈ F.map Ω, 2 ≤ n := by
    rw [Multiset.forall_mem_map_iff]
    intro x hx
    refine (Nat.succ_le_of_lt (cardFactors_pos_iff_one_lt.2 (hF x hx))).lt_of_ne' fun e => ?_
    obtain ⟨y, hy, hxy⟩ := (cardFactors_eq_one_iff_prime.1 e).prime.exists_mem_multiset_dvd
      (hGF ▸ Multiset.dvd_prod hx)
    exact (h x hx y hy).1 hxy
  rw [cardFactors_multiset_prod (Multiset.prod_ne_zero fun h0 => by simpa using hF 0 h0)] at hk
  have := Multiset.card_nsmul_le_sum h2
  rw [Multiset.card_map, smul_eq_mul] at this
  rcases (by omega : F.card = 0 ∨ F.card = 1) with hc | hc
  · rw [Multiset.card_eq_zero] at hc
    subst hc
    refine hne (Multiset.eq_zero_of_forall_notMem fun y hy => ?_).symm
    exact (hG y hy).ne' (Nat.dvd_one.1 (by simpa [hGF] using Multiset.dvd_prod hy))
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 hc
    rw [Multiset.prod_singleton] at hGF
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero (s := G) (by
      rintro rfl; have := hF x (by simp); simp at hGF; omega)
    exact (h x (by simp) y hy).2 (hGF ▸ Multiset.dvd_prod hy)

theorem final (k : ℕ) (hk : 0 < k) :
    InSeq k ↔ (k.divisors.card : ℤ) - 2 > ((Ω k : ℤ) - 1) * ω k := by
  rcases eq_or_ne k 1 with rfl | hk1
  · simpa using notS_cf3 (k := 1) (by simp)
  obtain ⟨hwO, hL⟩ := bounds k hk
  obtain ⟨p, a, m, hp, ha, cp, hm, rfl, hw1, hO1, hd1⟩ := peel hk hk1
  rcases eq_or_ne m 1 with rfl | hm1
  · refine iff_of_false ?_ (by rw [hw1, hO1, hd1]; simp; omega)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    simpa [pow_succ'] using notS_qpp (c := e) hp hp
  obtain ⟨q, b, n, hq, hb, cq, hn, rfl, hw2, hO2, hd2⟩ := peel hm hm1
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff hb] at cp
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [hd1, hd2, hw1, hw2, hO1, hO2]
    by_cases hab : a = 1 ∨ b = 1
    · refine iff_of_false ?_ (by rcases hab with rfl | rfl <;> simp <;> omega)
      rcases hab with rfl | rfl
      · simpa using notS_qpp (c := b) hp hq
      · simpa [mul_comm] using notS_qpp (c := a) hq hp
    · obtain ⟨e, rfl⟩ : ∃ e, a = e + 2 := ⟨a - 2, by omega⟩
      obtain ⟨f, rfl⟩ : ∃ f, b = f + 2 := ⟨b - 2, by omega⟩
      refine iff_of_true (quad (lt_pow hp e.add_one_pos) hp.one_lt (lt_pow hq f.add_one_pos) hq.one_lt
        (cp.1.pow_right _) (cp.1.pow_left _) (by ring)) ?_
      simp
      nlinarith [Int.natCast_nonneg (e * f)]
  obtain ⟨r, c, t, hr, hc, cr, ht, rfl, hw3, hO3, hd3⟩ := peel hn hn1
  simp only [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff hc] at cp cq
  rw [hw1, hw2, hw3, hO1, hO2, hO3] at hwO hL ⊢
  by_cases h4 : Ω t + c + b + a ≤ 3
  · refine iff_of_false (notS_cf3 (by rw [hO1, hO2, hO3]; exact h4)) ?_
    obtain rfl : t = 1 := by
      have := cardFactors_eq_zero_iff_eq_zero_or_one.1 (show Ω t = 0 by omega)
      omega
    obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := by omega
    rw [hd1, hd2, hd3]
    simp
  refine iff_of_true ?_ (arith (by omega) (by omega) hwO hL)
  have h1t : 1 < r ^ c * t := one_lt_mul_of_lt_of_le (lt_pow hr hc) ht
  rcases (show 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ t ≠ 1 by
    by_contra! h
    obtain ⟨_, _, _, rfl⟩ := h
    simp at h4
    omega) with h | h | h | h
  · obtain ⟨e, rfl⟩ : ∃ e, a = e + 2 := ⟨a - 2, by omega⟩
    exact quad (lt_pow hp e.add_one_pos) hp.one_lt (lt_pow hq hb) h1t (cp.1.pow_right _)
      ((cp.2.1.pow_right _).mul_right cp.2.2 |>.pow_left _) (by ring)
  · obtain ⟨f, rfl⟩ : ∃ f, b = f + 2 := ⟨b - 2, by omega⟩
    exact quad (lt_pow hq f.add_one_pos) hq.one_lt (lt_pow hp ha) h1t (cp.1.symm.pow_right _)
      ((cq.1.pow_right _).mul_right cq.2 |>.pow_left _) (by ring)
  · obtain ⟨g, rfl⟩ : ∃ g, c = g + 2 := ⟨c - 2, by omega⟩
    exact quad (lt_pow hr g.add_one_pos) hr.one_lt (lt_pow hp ha)
      (one_lt_mul_of_lt_of_le (lt_pow hq hb) ht) (cp.2.1.symm.pow_right _)
      ((cq.1.symm.pow_right _).mul_right cr |>.pow_left _) (by ring)
  · exact quad (lt_pow hp ha) (lt_pow hq hb) (lt_pow hr hc) (by omega : 1 < t) (cq.1.pow _ _)
      (cp.2.2.pow_left _) (by ring)

end OMA.P_a320632

theorem OMA.solution : type_of% @OMA.S_oeis_a320632.main := by
  exact OMA.P_a320632.final
