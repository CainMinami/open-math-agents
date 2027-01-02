import OMAStatements.S_oeis_a083476_c2

namespace DecimalBlocks

open Nat

/-- 比较两端。a、b 是最高位和最低位，x、y 是中间部分及其反转。
c 把反转后的最高位 b 和可能的额外进位合在一起。 -/
private lemma ends {a b c t x y e : ℕ} (ha : a < 10) (hb : b < 10)
    (hx : x < t) (hy : y < t) (he : e ≤ 2)
    (h : 2 * (b + 10 * (x + t * a)) = a + 10 * (y + t * c) + e) :
    (2 * b) % 10 = (a + e) % 10 ∧ c ≤ 2 * a + 1 ∧
      (2 * a ≤ c ∨ (2 * a = c + 1 ∧ b = 0)) := by
  refine ⟨by omega, ?_, ?_⟩
  · by_contra! hbad
    have hh := Nat.mul_le_mul_left t hbad
    nlinarith only [hh, h, hb, hx, Nat.zero_le a, Nat.zero_le y, Nat.zero_le e]
  · by_cases hbig : 2 * a ≤ c
    · exact Or.inl hbig
    right
    have hl : t * (c + 1) ≤ t * (2 * a) := Nat.mul_le_mul_left t (by omega)
    have hz : b = 0 := by
      nlinarith only [hl, h, ha, hy, he, Nat.zero_le x, Nat.zero_le b]
    refine ⟨?_, hz⟩
    by_contra! hbad
    have hh : t * (c + 2) ≤ t * (2 * a) := Nat.mul_le_mul_left t (by omega)
    nlinarith only [hh, h, ha, hy, he, Nat.zero_le x, Nat.zero_le b, Nat.zero_le y]

private lemma strip {a b t x y : ℕ} (ha : a < 10) (hb : b < 10)
    (hx : x < t) (hy : y < t) (hp : 0 < b + 10 * (x + t * a))
    (h : 2 * (b + 10 * (x + t * a)) = a + 10 * (y + t * b) ∨
         2 * (b + 10 * (x + t * a)) = a + 10 * (y + t * b) + t * 10 * 10 ∨
         2 * (b + 10 * (x + t * a)) = a + 10 * (y + t * b) + t * 10 * 10 + 2) :
    0 < x ∧ (2 * x = y ∨ 2 * x = y + t ∨ 2 * x = y + t + 2) := by
  rcases h with h | h | h
  · have hd := ends (c := b) (e := 0) ha hb hx hy (by decide) (by simpa using h)
    have : a = 0 ∧ b = 0 := by interval_cases b <;> omega
    obtain ⟨rfl, rfl⟩ := this
    simp only [mul_zero] at hp h
    omega
  · have hd := ends (c := b + 10) (e := 0) ha hb hx hy (by decide) (by rw [h]; ring)
    have : a = 6 ∧ b = 3 := by interval_cases b <;> omega
    obtain ⟨rfl, rfl⟩ := this
    omega
  · have hd := ends (c := b + 10) (e := 2) ha hb hx hy (by decide) (by rw [h]; ring)
    interval_cases b <;> omega

/-- 十进制非零数字串的两倍不可能是其反转值，也不可能是反转值
加上一个超出原长度的进位后再加 0 或 2。允许中间串带零。 -/
private lemma no_double (l : List ℕ) (hd : ∀ d ∈ l, d < 10)
    (hp : 0 < ofDigits 10 l)
    (h : 2 * ofDigits 10 l = ofDigits 10 l.reverse ∨
         2 * ofDigits 10 l = ofDigits 10 l.reverse + 10 ^ l.length ∨
         2 * ofDigits 10 l = ofDigits 10 l.reverse + 10 ^ l.length + 2) : False := by
  induction l using List.bidirectionalRec with
  | nil => simp at hp
  | singleton a =>
    have ha := hd a (by simp)
    rw [ofDigits_singleton] at hp
    simp at h
    omega
  | cons_append b l a ih =>
    have ha := hd a (by simp)
    have hb := hd b (by simp)
    have hl : ∀ d ∈ l, d < 10 := fun d hmem => hd d (by simp [hmem])
    have hr : ∀ d ∈ l.reverse, d < 10 := by simpa using hl
    have hx := ofDigits_lt_base_pow_length (by decide : 1 < 10) hl
    have hy := ofDigits_lt_base_pow_length (by decide : 1 < 10) hr
    rw [List.length_reverse] at hy
    rw [show (b :: (l ++ [a])).reverse = a :: (l.reverse ++ [b]) by simp] at h
    simp only [ofDigits_cons, ofDigits_append, ofDigits_nil, mul_zero, add_zero,
      List.length_cons, List.length_append, List.length_nil, List.length_reverse, pow_succ] at hp h
    obtain ⟨hpos, heq⟩ := strip ha hb hx hy hp h
    exact ih hl hpos heq

/-- 回文数去掉低 i 位后，剩余部分反转就是同样长度的低位块。 -/
private lemma mirror {p : ℕ} (hp : (digits 10 p).reverse = digits 10 p) (i : ℕ) :
    p % 10 ^ ((digits 10 p).drop i).length =
      ofDigits 10 ((digits 10 p).drop i).reverse := by
  rw [self_mod_pow_eq_ofDigits_take _ _ (by decide), List.reverse_drop, hp, List.length_drop]

private lemma leading_one {p i : ℕ} (hp : (digits 10 p).reverse = digits 10 p)
    (hl : 10 ^ i ≤ p) (hu : p < 2 * 10 ^ i) : p % 10 = 1 := by
  have hlen : ((digits 10 p).drop i).length = 1 := by
    have h₁ := (lt_digits_length_iff (by decide : 1 < 10) p).mpr hl
    have h₂ : (digits 10 p).length ≤ i + 1 := by
      rw [digits_length_le_iff (by decide), pow_succ]
      omega
    rw [List.length_drop]
    omega
  have hdiv : p / 10 ^ i = 1 := by
    exact Nat.div_eq_of_lt_le (by simpa using hl) (by simpa [mul_comm] using hu)
  have h := mirror hp i
  rw [hlen, pow_one] at h
  rw [self_div_pow_eq_ofDigits_drop _ _ (by decide)] at hdiv
  obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hlen
  rw [hd, List.reverse_singleton] at h
  rw [hd] at hdiv
  exact h.trans hdiv

/-- 小于 10^(2m) 时，高位块最多有 m 位。乘积的同长度低位块
等于 2k 对相应的十次幂取余。 -/
private lemma small {m p k : ℕ} (hk : 0 < k)
    (he : p = 2 * k + 10 ^ m * k)
    (hp : (digits 10 p).reverse = digits 10 p) (hu : p < 10 ^ (m + m)) : False := by
  let l := (digits 10 p).drop m
  let t := 10 ^ l.length
  have hd : ∀ d ∈ l, d < 10 := fun _ h =>
    digits_lt_base (by decide) (List.mem_of_mem_drop h)
  have hlen : l.length ≤ m := by
    have := (digits_length_le_iff (by decide : 1 < 10) p).mpr hu
    unfold l
    rw [List.length_drop]
    omega
  have ht : t ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) hlen
  have ht' : ofDigits 10 l < t := ofDigits_lt_base_pow_length (by decide) hd
  have hv : ofDigits 10 l = 2 * k / 10 ^ m + k := by
    unfold l
    rw [← self_div_pow_eq_ofDigits_drop _ _ (by decide), he, Nat.add_mul_div_left _ _ (by omega)]
  have hr : ofDigits 10 l.reverse = (2 * k) % t := by
    refine (mirror hp m).symm.trans ?_
    change p % t = _
    rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (show t ∣ 10 ^ m * k from dvd_mul_of_dvd_left (pow_dvd_pow 10 hlen) k), add_zero, Nat.mod_mod]
  have hkv : k ≤ ofDigits 10 l := by rw [hv]; exact Nat.le_add_left _ _
  apply no_double l hd (hk.trans_le hkv)
  change 2 * ofDigits 10 l = ofDigits 10 l.reverse ∨
    2 * ofDigits 10 l = ofDigits 10 l.reverse + t ∨
    2 * ofDigits 10 l = ofDigits 10 l.reverse + t + 2
  by_cases h : 2 * k < t
  · rw [Nat.mod_eq_of_lt h] at hr
    rw [Nat.div_eq_of_lt (h.trans_le ht)] at hv
    omega
  · have ht2 : 2 * k < t + t := by omega
    rw [Nat.mod_eq_sub_mod (by omega : t ≤ 2 * k), Nat.mod_eq_of_lt (by omega)] at hr
    by_cases h' : 2 * k < 10 ^ m
    · rw [Nat.div_eq_of_lt h'] at hv
      omega
    · have hdiv : 2 * k / 10 ^ m = 1 := by
        exact Nat.div_eq_of_lt_le (by simpa using le_of_not_gt h') (by omega)
      rw [hdiv] at hv
      omega

/-- 对每个 m ≥ 1，10^m + 2 都是 A083476 中不被 10 整除的项。 -/
private lemma family (m : ℕ) (hm : 1 ≤ m) :
    ¬ 10 ∣ 10 ^ m + 2 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 10 ^ m + 2 →
        (digits 10 ((10 ^ m + 2) * k)).reverse ≠ digits 10 ((10 ^ m + 2) * k) := by
  have hd : 10 ∣ 10 ^ m := dvd_pow_self 10 (by omega)
  have hb : 10 ≤ 10 ^ m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hm
  refine ⟨by omega, ?_⟩
  intro k hk hk' hp
  by_cases h : (10 ^ m + 2) * k < 10 ^ (m + m)
  · exact small hk (by ring) hp h
  have hu : (10 ^ m + 2) * k < 2 * 10 ^ (m + m) := by
    rw [pow_add]
    calc
      _ ≤ (10 ^ m + 2) * (10 ^ m + 2) := Nat.mul_le_mul_left _ hk'
      _ < _ := by nlinarith
  have hlast := leading_one hp (le_of_not_gt h) hu
  rw [add_mul] at hlast
  have hmul : 10 ∣ 10 ^ m * k := dvd_mul_of_dvd_left hd k
  omega

end DecimalBlocks

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a083476_c2.main) := by
  rintro ⟨N, hN, h⟩
  obtain ⟨hd, hnone⟩ := DecimalBlocks.family N hN
  have hlarge : N < 10 ^ N := Nat.lt_pow_self (by decide)
  obtain ⟨k, hk, hk', hp⟩ := h (10 ^ N + 2) (by omega) hd
  exact hnone k hk hk' hp
