import OMAStatements.S_oeis_a122957_c2

namespace OMA.S_oeis_a122957_c2

open Nat

private lemma mul_bound (a b : ℕ) : totient (a * b) ≤ a * totient b := by
  induction a using Nat.recOnMul generalizing b with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases hd : p ∣ b
    · exact (Nat.totient_mul_of_prime_of_dvd hp hd).le
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  | mul a c ha hc =>
    rw [mul_assoc, mul_assoc]
    exact (ha _).trans (Nat.mul_le_mul_left _ (hc _))

/-- 把奇数的素因子 p 换成 p+1。新数更大，欧拉函数至多为原余因子
欧拉函数的 (p+1)/2 倍。因此满足后缀最小条件的奇数没有大于 3 的素因子。 -/
private lemma odd_factor {m p : ℕ} (hm : InA122957 m) (ho : Odd m)
    (hp : p.Prime) (hd : p ∣ m) : p = 3 := by
  obtain ⟨b, rfl⟩ := hd
  have hb : 0 < b := Nat.pos_of_mul_pos_left hm.1
  obtain ⟨hop, hob⟩ := Nat.odd_mul.mp ho
  obtain ⟨t, ht⟩ := hop
  have hlt := hm.2 ((p + 1) * b) (Nat.mul_lt_mul_of_pos_right (by omega) hb)
  have hu : totient ((p + 1) * b) ≤ (t + 1) * totient b := by
    rw [show (p + 1) * b = (t + 1) * (2 * b) by rw [ht]; ring]
    exact (mul_bound _ _).trans_eq (by rw [Nat.totient_two_mul_of_odd hob])
  have hl := Nat.totient_super_multiplicative p b
  rw [Nat.totient_prime hp] at hl
  have h := Nat.le_of_mul_le_mul_right (hl.trans (hlt.trans hu)) (Nat.totient_pos.mpr hb)
  have := hp.two_le
  omega

private lemma even_of_large {m : ℕ} (hm : InA122957 m) (h : 4 < m) : Even m := by
  by_contra hn
  have ho : Odd m := Nat.not_even_iff_odd.mp hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain rfl := odd_factor hm ho hp hd
  obtain ⟨b, rfl⟩ := hd
  have hb : 1 < b := by omega
  obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  obtain rfl := odd_factor hm ho hq (dvd_mul_of_dvd_right hqb 3)
  have hlt := hm.2 (4 * b) (by omega)
  rw [Nat.totient_mul_of_prime_of_dvd hp hqb, show 4 * b = 2 * (2 * b) by ring,
    Nat.totient_two_mul_of_even (even_two_mul b),
    Nat.totient_two_mul_of_odd (Nat.odd_mul.mp ho).2] at hlt
  have := Nat.totient_pos.mpr (show 0 < b by omega)
  omega

private lemma zero_iff {n : ℕ} (hn : 1 ≤ n) : A066362 n = 0 ↔ InA122957 n := by
  classical
  unfold A066362
  split
  · next h =>
      obtain ⟨hl, ht⟩ := Nat.find_spec h
      exact iff_of_false (by omega) (fun hm => ht.not_ge (hm.2 _ hl))
  · next h =>
      exact iff_of_true rfl ⟨hn, fun k hk => le_of_not_gt (fun ht => h ⟨k, hk, ht⟩)⟩

private lemma first_drop {n m : ℕ} (he : A066362 n = m) (hm : m ≠ 0) :
    n < m ∧ totient m < totient n ∧
    ∀ k, n < k → k < m → totient n ≤ totient k := by
  classical
  unfold A066362 at he
  split at he
  · next h =>
      subst m
      exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
        fun k hk hkm => le_of_not_gt (fun ht => Nat.find_min h hkm ⟨hk, ht⟩)⟩
  · exact (hm he.symm).elim

private lemma next_drop {n : ℕ} (h : totient (n + 1) < totient n) :
    A066362 n = n + 1 := by
  classical
  have hex : ∃ k, n < k ∧ totient k < totient n := ⟨n + 1, by omega, h⟩
  unfold A066362
  rw [dif_pos hex]
  exact le_antisymm (Nat.find_min' hex ⟨by omega, h⟩) (Nat.find_spec hex).1

/-- 首次下降的落点恰为相邻两项严格下降的位置。 -/
private lemma value_iff {m : ℕ} :
    NonzeroValue m ↔ 1 < m ∧ totient m < totient (m - 1) := by
  constructor
  · rintro ⟨hm, n, hn, he⟩
    obtain ⟨hlt, ht, hmin⟩ := first_drop he hm
    refine ⟨by omega, ht.trans_le ?_⟩
    rcases eq_or_lt_of_le (show n ≤ m - 1 by omega) with heq | h
    · rw [heq]
    · exact hmin _ h (by omega)
  · rintro ⟨hm, h⟩
    have he : m - 1 + 1 = m := by omega
    refine ⟨by omega, m - 1, by omega, ?_⟩
    exact (next_drop (n := m - 1) (by rw [he]; exact h)).trans he

private lemma small {m : ℕ} (h : 1 ≤ m ∧ m ≤ 4) :
    InA122957 m ∧ ¬ NonzeroValue m := by
  have ht : totient m ≤ 2 := by
    obtain ⟨_, _⟩ := h
    interval_cases m <;> decide
  constructor
  · refine ⟨h.1, fun k hk => ?_⟩
    have hpos := Nat.totient_pos.mpr (show 0 < k by omega)
    by_cases he : totient k = 1
    · have := Nat.totient_eq_one_iff.mp he
      have hm : m = 1 := by omega
      rw [hm, Nat.totient_one, he]
    · omega
  · rw [value_iff]
    obtain ⟨_, _⟩ := h
    interval_cases m <;> decide

private lemma large_value {m : ℕ} (hm : InA122957 m) (h : 4 < m) : NonzeroValue m := by
  have he := even_of_large hm h
  rw [value_iff]
  refine ⟨by omega, ?_⟩
  by_contra! hle
  have hprev : InA122957 (m - 1) := by
    refine ⟨by omega, fun k hk => hle.trans ?_⟩
    rcases eq_or_lt_of_le (show m ≤ k by omega) with rfl | hlt
    · exact le_rfl
    · exact hm.2 k hlt
  have he' := even_of_large hprev (by obtain ⟨t, ht⟩ := he; omega)
  obtain ⟨t, ht⟩ := he
  obtain ⟨s, hs⟩ := he'
  omega

/-- 对素数 p ≡ 79 (mod 96)，令 p+1 = 16b。此时 b 与 18 互素，
所以 φ(18b) = 6φ(b) < φ(16b)，而 p 到 p+1 又是严格下降。 -/
private lemma surplus (B : ℕ) : ∃ m > B, NonzeroValue m ∧ ¬ InA122957 m := by
  obtain ⟨p, hB, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq B
    (show 96 ≠ 0 by decide) (show Nat.Coprime 79 96 by decide)
  change p % 96 = 79 % 96 at hmod
  let b := 6 * (p / 96) + 5
  have he : p + 1 = 16 * b := by unfold b; omega
  have hb : 0 < b := by omega
  have hc : Nat.Coprime 18 b := by
    have h2 : Nat.Coprime 2 b := Nat.prime_two.coprime_iff_not_dvd.mpr (by unfold b; omega)
    have h3 : Nat.Coprime 3 b := Nat.prime_three.coprime_iff_not_dvd.mpr (by unfold b; omega)
    exact h2.mul_left (h3.mul_left h3)
  have hu : totient (16 * b) ≤ 8 * b := by
    rw [show 16 * b = b * 16 by ring]
    exact (mul_bound b 16).trans_eq (by rw [show totient 16 = 8 by decide, mul_comm])
  refine ⟨p + 1, by omega, value_iff.mpr ⟨by omega, ?_⟩, ?_⟩
  · rw [Nat.add_sub_cancel, Nat.totient_prime hp, he]
    omega
  · intro hm
    have hle := hm.2 (18 * b) (by omega)
    rw [he, Nat.totient_mul hc, show totient 18 = 6 by decide] at hle
    have hlo := Nat.totient_super_multiplicative 16 b
    rw [show totient 16 = 8 by decide] at hlo
    have := Nat.totient_pos.mpr hb
    omega

end OMA.S_oeis_a122957_c2

open OMA.S_oeis_a122957_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a122957_c2.main := by
  refine ⟨?_, ?_, surplus, ?_⟩
  · intro m
    constructor
    · rintro ⟨hm, hn⟩
      exact ⟨hm.1, le_of_not_gt (fun h => hn (large_value hm h))⟩
    · exact small
  · intro m
    rw [value_iff]
    constructor
    · rintro ⟨⟨hm, hd⟩, hn⟩
      refine ⟨hm, hd, ?_⟩
      by_contra! h
      exact hn ⟨by omega, h⟩
    · rintro ⟨hm, hd, k, hk, ht⟩
      exact ⟨⟨hm, hd⟩, fun h => ht.not_ge (h.2 k hk)⟩
  · intro m
    constructor
    · rintro ⟨hm, h⟩
      have hd := (value_iff.mp (large_value hm h)).2
      have he : m - 1 + 1 = m := by omega
      refine ⟨by omega, m - 1, by omega, ?_, ?_⟩
      · exact (next_drop (n := m - 1) (by rw [he]; exact hd)).trans he
      · rw [he]
        exact (zero_iff hm.1).mpr hm
    · rintro ⟨hm, n, hn, he, hz⟩
      have hs := (zero_iff (show 1 ≤ n + 1 by omega)).mp hz
      obtain ⟨hlt, ht, hmin⟩ := first_drop he hm
      have heq : n + 1 = m := by
        by_contra hne
        have hlt' : n + 1 < m := by omega
        exact ht.not_ge ((hmin _ (by omega) hlt').trans (hs.2 m hlt'))
      rw [heq] at hs
      refine ⟨hs, lt_of_not_ge (fun h => ?_)⟩
      exact (small ⟨hs.1, h⟩).2 ⟨hm, n, hn, he⟩
