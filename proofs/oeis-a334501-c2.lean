import OMAStatements.S_oeis_a334501_c2

open OMA.S_oeis_a334501_c2

private lemma a_eq_of_fundamental {n p : ℕ} (hn : n ≠ 0) (hf : Fundamental n p) : a n = p := by
  unfold a
  rw [if_neg hn, dif_pos ⟨p, hf⟩]
  have hch := Classical.choose_spec (⟨p, hf⟩ : ∃ q, Fundamental n q)
  exact le_antisymm (hch.2 p hf.1) (hf.2 _ hch.1)

private lemma state_lt {n : ℕ} (hn : 1 ≤ n) : ∀ t : ℕ, state n t < 2 ^ n
  | 0 => by simpa [state] using Nat.one_lt_two_pow (by omega : n ≠ 0)
  | t + 1 => by
    have ih := state_lt hn t
    simp only [state, step]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hleft : (2 * state n t) % 2 ^ n + state n t / 2 ^ (n - 1) < 2 ^ n := by
      have h1 : (2 * state n t) % 2 ^ n = 2 * (state n t % 2 ^ (n - 1)) := by
        rw [hpow, Nat.mul_mod_mul_left]
      have h2 : state n t % 2 ^ (n - 1) < 2 ^ (n - 1) := Nat.mod_lt _ (by positivity)
      have h3 : state n t / 2 ^ (n - 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
      omega
    have hright : state n t / 2 + state n t % 2 * 2 ^ (n - 1) < 2 ^ n := by
      have h1 : state n t / 2 < 2 ^ (n - 1) := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
      have h2 : state n t % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h3 : state n t % 2 ≤ 1 := by omega
      have h4 : state n t % 2 * 2 ^ (n - 1) ≤ 2 ^ (n - 1) := by nlinarith
      omega
    exact Nat.or_lt_two_pow (Nat.xor_lt_two_pow hleft ih) hright

private lemma testBit_step {n s i : ℕ} (hn : 1 ≤ n) (hs : s < 2 ^ n) (hi : i < n) :
    (step n s).testBit i =
      ((s.testBit (if i = 0 then n - 1 else i - 1) ^^ s.testBit i) ||
        s.testBit (if i + 1 = n then 0 else i + 1)) := by
  simp only [step, Nat.testBit_or, Nat.testBit_xor]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hleft : ((2 * s) % 2 ^ n + s / 2 ^ (n - 1)).testBit i =
      s.testBit (if i = 0 then n - 1 else i - 1) := by
    have h1 : (2 * s) % 2 ^ n = 2 * (s % 2 ^ (n - 1)) := by
      rw [hpow, Nat.mul_mod_mul_left]
    have hbit0 : s / 2 ^ (n - 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    rw [h1, add_comm]
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos rfl, Nat.testBit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbit0]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hbit0]
    · rw [if_neg hi0]
      have hdiv : (s / 2 ^ (n - 1) + 2 * (s % 2 ^ (n - 1))) / 2 = s % 2 ^ (n - 1) := by
        rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hbit0, zero_add]
      have hi' : i = (i - 1) + 1 := by omega
      rw [hi', Nat.testBit_succ, hdiv, Nat.testBit_mod_two_pow]
      simp [show i - 1 < n - 1 by omega]
  have hright : (s / 2 + s % 2 * 2 ^ (n - 1)).testBit i =
      s.testBit (if i + 1 = n then 0 else i + 1) := by
    have h1 : s / 2 < 2 ^ (n - 1) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega
    have h2 : s % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases hin : i + 1 = n
    · rw [if_pos hin]
      have hi_eq : i = n - 1 := by omega
      rw [hi_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt h1, zero_add, Nat.mod_eq_of_lt h2, Nat.testBit_zero]
    · rw [if_neg hin]
      have hi_lt : i < n - 1 := by omega
      have hadd : (s / 2 + s % 2 * 2 ^ (n - 1)) % 2 ^ (n - 1) = s / 2 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
      have htb : (s / 2 + s % 2 * 2 ^ (n - 1)).testBit i = (s / 2).testBit i := by
        have := congrArg (fun x => x.testBit i) hadd
        rw [Nat.testBit_mod_two_pow] at this
        simpa [hi_lt] using this
      rw [htb, ← Nat.testBit_succ]
  rw [hleft, hright]

private lemma a_small_one : a 1 = 1 := by
  apply a_eq_of_fundamental (by decide)
  refine ⟨⟨by decide, 0, fun t _ => ?_⟩, fun q hq => hq.1⟩
  have hst : ∀ k, state 1 k = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [state, ih, step]
  simp [bit, hst]

private lemma a_small_two : a 2 = 1 := by
  apply a_eq_of_fundamental (by decide)
  refine ⟨⟨by decide, 1, fun t ht => ?_⟩, fun q hq => hq.1⟩
  have hst : ∀ k, 1 ≤ k → state 2 k = 3 := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => decide
    | succ m ih => rw [show m + 1 + 1 = (m + 1) + 1 by rfl, state, ih (by omega)]; decide
  simp [bit, hst t ht, hst (t + 1) (by omega)]

private lemma a_small_three : a 3 = 1 := by
  apply a_eq_of_fundamental (by decide)
  refine ⟨⟨by decide, 1, fun t ht => ?_⟩, fun q hq => hq.1⟩
  have hst : ∀ k, 1 ≤ k → state 3 k = 7 := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => decide
    | succ m ih => rw [show m + 1 + 1 = (m + 1) + 1 by rfl, state, ih (by omega)]; decide
  simp [bit, hst t ht, hst (t + 1) (by omega)]

private lemma bool_rule_mod4 (k : ℕ) :
    ((decide ((k + 3) % 4 ≠ 3) ^^ decide (k % 4 ≠ 3)) || decide ((k + 1) % 4 ≠ 3)) =
      decide ((k + 1) % 4 ≠ 3) := by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [Nat.add_mod, h]

private lemma testBit_state_transient {n : ℕ} (hn : 4 ≤ n) :
    ∀ t : ℕ, t ≤ n / 2 → ∀ i : ℕ, i < n →
      (state n t).testBit i =
        if i < t then decide ((t + i) % 4 ≠ 3)
        else if i = t then true
        else if i < n - t then false
        else decide ((t + i - n) % 4 ≠ 3)
  | 0, _, i, hi => by
    simp only [state, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hi]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt : 1 < 2 ^ i := Nat.one_lt_two_pow hi0
      simp [hi0, Nat.div_eq_of_lt hlt]
  | t + 1, ht, i, hi => by
    have ih := testBit_state_transient hn t (by omega)
    rw [state, testBit_step (by omega) (state_lt (by omega) t) hi]
    rw [ih _ (by split_ifs <;> omega), ih i hi, ih _ (by split_ifs <;> omega)]
    by_cases h1 : i < t + 1
    · rw [if_pos h1]
      by_cases hi0 : i = 0
      · subst hi0
        by_cases ht0 : t = 0
        · subst ht0
          simp only [↓reduceIte, Nat.not_lt_zero, show n - 1 ≠ 0 by omega,
            show n - 1 < n - 0 by omega, show (0 : ℕ) + 1 ≠ n by omega,
            show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) < n - 0 by omega,
            Bool.xor_true, Bool.or_false]
          decide
        · simp only [↓reduceIte, Nat.not_lt_zero, show ¬ (n - 1 < t) by omega,
            show ¬ (n - 1 = t) by omega, show ¬ (n - 1 < n - t) by omega,
            show (0 : ℕ) + 1 ≠ n by omega, show (0 : ℕ) < t by omega]
          by_cases ht1 : t = 1
          · subst ht1; simp
          · simp only [show (1 : ℕ) < t by omega, ↓reduceIte]
            have heq : (t + (n - 1) - n) % 4 = (t + 3) % 4 := by omega
            have heq2 : (t + 1 + 0) % 4 = (t + 1) % 4 := by omega
            rw [heq, heq2, Nat.add_zero]
            exact bool_rule_mod4 t
      · rw [if_neg hi0, if_neg (show i + 1 ≠ n by omega)]
        by_cases hit : i < t
        · simp only [hit, show i - 1 < t by omega, ↓reduceIte]
          by_cases hit1 : i + 1 < t
          · simp only [hit1, ↓reduceIte]
            have heq1 : (t + (i - 1)) % 4 = (t + i + 3) % 4 := by omega
            have heq2 : (t + (i + 1)) % 4 = (t + i + 1) % 4 := by omega
            have heq3 : (t + 1 + i) % 4 = (t + i + 1) % 4 := by omega
            rw [heq1, heq2, heq3]
            exact bool_rule_mod4 (t + i)
          · have heq : i + 1 = t := by omega
            simp only [hit1, heq, ↓reduceIte, Bool.or_true]
            have : (t + 1 + i) % 4 ≠ 3 := by omega
            simp [this]
        · have heq : i = t := by omega
          subst heq
          simp only [show i - 1 < i by omega, lt_irrefl, ↓reduceIte,
            show ¬ (i + 1 < i) by omega, show i + 1 ≠ i by omega,
            show i + 1 < n - i by omega, Bool.or_false]
          have hmod : (i + (i - 1)) % 4 = 1 ∨ (i + (i - 1)) % 4 = 3 := by omega
          rcases hmod with hm | hm
          · have h2 : (i + 1 + i) % 4 = 3 := by omega
            simp [hm, h2]
          · have h2 : (i + 1 + i) % 4 = 1 := by omega
            simp [hm, h2]
    · rw [if_neg h1]
      by_cases h2 : i = t + 1
      · subst h2
        rw [if_pos rfl, if_neg (show t + 1 ≠ 0 by omega), if_neg (show t + 1 + 1 ≠ n by omega)]
        simp only [Nat.add_sub_cancel, lt_irrefl, ↓reduceIte, show ¬ (t + 1 < t) by omega,
          show t + 1 ≠ t by omega, show t + 1 < n - t by omega, Bool.xor_false, Bool.true_or]
      · rw [if_neg h2]
        by_cases h3 : i < n - (t + 1)
        · rw [if_pos h3, if_neg (show i ≠ 0 by omega), if_neg (show i + 1 ≠ n by omega)]
          simp only [show ¬ (i - 1 < t) by omega, show i - 1 ≠ t by omega,
            show i - 1 < n - t by omega, show ¬ (i < t) by omega, show i ≠ t by omega,
            show i < n - t by omega, show ¬ (i + 1 < t) by omega, show i + 1 ≠ t by omega,
            show i + 1 < n - t by omega, ↓reduceIte, Bool.xor_self, Bool.or_self]
        · rw [if_neg h3, if_neg (show i ≠ 0 by omega)]
          by_cases h4 : i = n - (t + 1)
          · subst h4
            by_cases ht0 : t = 0
            · subst ht0
              have : (0 + 1 + (n - (0 + 1)) - n) % 4 = 0 := by omega
              simp [show n - 1 + 1 = n by omega, this]
            · rw [if_neg (show n - (t + 1) + 1 ≠ n by omega)]
              simp only [show ¬ (n - (t + 1) + 1 < t) by omega, show n - (t + 1) + 1 ≠ t by omega,
                show ¬ (n - (t + 1) + 1 < n - t) by omega, ↓reduceIte]
              have heq1 : (t + (n - (t + 1) + 1) - n) % 4 = 0 := by omega
              have heq2 : (t + 1 + (n - (t + 1)) - n) % 4 = 0 := by omega
              simp [heq1, heq2]
          · by_cases hin : i + 1 = n
            · rw [if_pos hin]
              have hi_eq : i = n - 1 := by omega
              subst hi_eq
              by_cases ht1 : t = 1
              · subst ht1
                have heq : (1 + 1 + (n - 1) - n) % 4 = 1 := by omega
                simp [show (0 : ℕ) < 1 by omega, heq]
              · simp only [show ¬ (n - 1 - 1 < t) by omega, show n - 1 - 1 ≠ t by omega,
                  show ¬ (n - 1 - 1 < n - t) by omega, show ¬ (n - 1 < t) by omega,
                  show n - 1 ≠ t by omega, show ¬ (n - 1 < n - t) by omega,
                  show (0 : ℕ) < t by omega, ↓reduceIte]
                have heq1 : (t + (n - 1 - 1) - n) % 4 = (t + (n - 1) - n + 3) % 4 := by omega
                have heq2 : (t + 0) % 4 = (t + (n - 1) - n + 1) % 4 := by omega
                have heq3 : (t + 1 + (n - 1) - n) % 4 = (t + (n - 1) - n + 1) % 4 := by omega
                rw [heq1, heq2, heq3]
                exact bool_rule_mod4 (t + (n - 1) - n)
            · rw [if_neg hin]
              by_cases hiedge : i = n - t
              · subst hiedge
                have heq1 : (t + (n - t + 1) - n) % 4 = 1 := by omega
                have heq2 : (t + 1 + (n - t) - n) % 4 = 1 := by omega
                simp [show ¬ (n - t + 1 < t) by omega, show n - t + 1 ≠ t by omega,
                  show ¬ (n - t + 1 < n - t) by omega, heq1, heq2]
              · simp only [show ¬ (i - 1 < t) by omega, show i - 1 ≠ t by omega,
                  show ¬ (i - 1 < n - t) by omega, show ¬ (i < t) by omega, show i ≠ t by omega,
                  show ¬ (i < n - t) by omega, show ¬ (i + 1 < t) by omega, show i + 1 ≠ t by omega,
                  show ¬ (i + 1 < n - t) by omega, ↓reduceIte]
                have heq1 : (t + (i - 1) - n) % 4 = (t + i - n + 3) % 4 := by omega
                have heq2 : (t + (i + 1) - n) % 4 = (t + i - n + 1) % 4 := by omega
                have heq3 : (t + 1 + i - n) % 4 = (t + i - n + 1) % 4 := by omega
                rw [heq1, heq2, heq3]
                exact bool_rule_mod4 (t + i - n)

private lemma state_half_gap {n j : ℕ} (hn : 4 ≤ n) (hj : j < n)
    (hfalse : (state n (n / 2)).testBit j = false) :
    (state n (n / 2)).testBit ((j + n - 1) % n) = true ∧
    (state n (n / 2)).testBit ((j + n - 2) % n) = true := by
  have hm1 : (j + n - 1) % n = if j = 0 then n - 1 else j - 1 := by
    split_ifs with h
    · subst h; simp [Nat.mod_eq_of_lt (show n - 1 < n by omega)]
    · rw [show j + n - 1 = (j - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hm2 : (j + n - 2) % n = if j < 2 then j + n - 2 else j - 2 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show j + n - 2 = (j - 2) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [testBit_state_transient hn (n / 2) le_rfl j hj] at hfalse
  rw [hm1, hm2,
      testBit_state_transient hn (n / 2) le_rfl _ (by split_ifs <;> omega),
      testBit_state_transient hn (n / 2) le_rfl _ (by split_ifs <;> omega)]
  split_ifs at hfalse with h1 h2 h3
  · simp only [decide_eq_false_iff_not, ne_eq, not_not] at hfalse
    constructor <;> (split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega) | omega)
  · exfalso; omega
  · simp only [decide_eq_false_iff_not, ne_eq, not_not] at hfalse
    constructor <;> (split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega) | omega)

private lemma testBit_state_periodic {n : ℕ} (hn : 4 ≤ n) :
    ∀ k i : ℕ, i < n →
      (state n (n / 2 + k)).testBit i = (state n (n / 2)).testBit ((i + k) % n)
  | 0, i, hi => by simp [Nat.mod_eq_of_lt hi]
  | k + 1, i, hi => by
    have ih := testBit_state_periodic hn k
    rw [show n / 2 + (k + 1) = n / 2 + k + 1 by omega, state,
        testBit_step (by omega) (state_lt (by omega) _) hi]
    rw [ih _ (by split_ifs <;> omega), ih i hi, ih _ (by split_ifs <;> omega)]
    have hidx_r : ((if i + 1 = n then 0 else i + 1) + k) % n = (i + (k + 1)) % n := by
      split_ifs with h
      · rw [zero_add, show i + (k + 1) = n + k by omega, Nat.add_mod_left]
      · congr 1; omega
    have hidx_m : (i + k) % n = ((i + (k + 1)) % n + n - 1) % n := by
      have h1 : (i + (k + 1)) % n + n - 1 = (i + (k + 1)) % n + (n - 1) := by omega
      conv_rhs => rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show i + (k + 1) + (n - 1) = (i + k) + n by omega, Nat.add_mod_right]
    have hidx_l : ((if i = 0 then n - 1 else i - 1) + k) % n = ((i + (k + 1)) % n + n - 2) % n := by
      have h1 : (i + (k + 1)) % n + n - 2 = (i + (k + 1)) % n + (n - 2) := by omega
      conv_rhs => rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      split_ifs with h
      · subst h
        rw [show 0 + (k + 1) + (n - 2) = n - 1 + k by omega]
      · rw [show i + (k + 1) + (n - 2) = (i - 1 + k) + n by omega, Nat.add_mod_right]
    rw [hidx_r, hidx_m, hidx_l]
    cases hr : (state n (n / 2)).testBit ((i + (k + 1)) % n) with
    | true => simp
    | false =>
      obtain ⟨hm, hl⟩ := state_half_gap hn (Nat.mod_lt _ (by omega)) hr
      simp [hm, hl]

private lemma bit_eq_of_periodic {n k : ℕ} (hn : 4 ≤ n) :
    bit n (n / 2 + k) = if (state n (n / 2)).testBit (k % n) then 1 else 0 := by
  unfold bit
  have h := testBit_state_periodic hn k 0 (by omega)
  rw [Nat.testBit_zero, zero_add] at h
  cases hb : (state n (n / 2)).testBit (k % n) with
  | true => simp [hb] at h; simpa [hb] using h
  | false =>
    simp [hb] at h
    have hlt : state n (n / 2 + k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    omega

private lemma a_ge_four_div4 {n : ℕ} (hn : 4 ≤ n) (h4 : 4 ∣ n) : a n = 4 := by
  apply a_eq_of_fundamental (by omega)
  have htb : ∀ j < n, (state n (n / 2)).testBit j = decide ((n / 2 + j) % 4 ≠ 3) := by
    intro j hj
    rw [testBit_state_transient hn (n / 2) le_rfl j hj]
    obtain ⟨m, rfl⟩ := h4
    split_ifs <;> simp <;> omega
  have hbit : ∀ k, bit n (n / 2 + k) = if (n / 2 + k) % 4 ≠ 3 then 1 else 0 := by
    intro k
    rw [bit_eq_of_periodic hn, htb (k % n) (Nat.mod_lt _ (by omega))]
    obtain ⟨m, rfl⟩ := h4
    have : (4 * m / 2 + k % (4 * m)) % 4 = (4 * m / 2 + k) % 4 := by
      have h1 : (k % (4 * m)) % 4 = k % 4 := Nat.mod_mod_of_dvd k ⟨m, by ring⟩
      rw [Nat.add_mod, h1, ← Nat.add_mod]
    simp [this]
  refine ⟨⟨by decide, n / 2, fun t ht => ?_⟩, fun q ⟨hq_pos, start, hstart⟩ => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_assoc, hbit, hbit]
    have : (n / 2 + (k + 4)) % 4 = (n / 2 + k) % 4 := by omega
    simp [this]
  · by_contra hlt
    push Not at hlt
    let k0 := start + 3 - (n / 2 + start) % 4 + 4
    have hk0_ge : start ≤ n / 2 + k0 := by omega
    have h0 := hstart (n / 2 + k0) hk0_ge
    rw [add_assoc, hbit, hbit] at h0
    have hm1 : (n / 2 + k0) % 4 = 3 := by omega
    have hm2 : (n / 2 + (k0 + q)) % 4 ≠ 3 := by omega
    simp [hm1, hm2] at h0

private lemma a_ge_four_not_div4 {n : ℕ} (hn : 4 ≤ n) (h4 : ¬ 4 ∣ n) : a n = n := by
  apply a_eq_of_fundamental (by omega)
  refine ⟨⟨by omega, n / 2, fun t ht => ?_⟩, fun q ⟨hq_pos, start, hstart⟩ => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_assoc, bit_eq_of_periodic hn, bit_eq_of_periodic hn, Nat.add_mod_right]
  · by_contra hlt
    push Not at hlt
    have hper : ∀ j < n, (state n (n / 2)).testBit ((j + q) % n) = (state n (n / 2)).testBit j := by
      intro j hj
      let k := start * n + j
      have hk_ge : start ≤ n / 2 + k := by
        have : start ≤ start * n := Nat.le_mul_of_pos_right start (by omega)
        omega
      have h0 := hstart (n / 2 + k) hk_ge
      rw [add_assoc, bit_eq_of_periodic hn, bit_eq_of_periodic hn] at h0
      have hm1 : k % n = j := by
        simp only [k]
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
      have hm2 : (k + q) % n = (j + q) % n := by
        rw [Nat.add_mod, hm1]
        conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
      rw [hm1, hm2] at h0
      cases hb1 : (state n (n / 2)).testBit ((j + q) % n) <;>
        cases hb2 : (state n (n / 2)).testBit j <;> simp [hb1, hb2] at h0 ⊢
    -- Unique j* < n with testBit j* = false and testBit ((j* + 4) % n) = true
    let jstar := n / 2 - 1 - (n / 2 + (n / 2 - 1) + 1) % 4
    have hjstar_lt : jstar < n / 2 := by omega
    have hjstar_false : (state n (n / 2)).testBit jstar = false := by
      rw [testBit_state_transient hn (n / 2) le_rfl jstar (by omega), if_pos hjstar_lt]
      simp; omega
    have hjstar_next : (state n (n / 2)).testBit ((jstar + 4) % n) = true := by
      have hm4 : (jstar + 4) % n = if jstar + 4 < n then jstar + 4 else jstar + 4 - n := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm4, testBit_state_transient hn (n / 2) le_rfl _ (by split_ifs <;> omega)]
      split_ifs <;> first | rfl | (simp only [decide_eq_true_eq]; omega) | omega
    have huniq : ∀ j < n, j ≠ jstar → (state n (n / 2)).testBit j = false →
        (state n (n / 2)).testBit ((j + 4) % n) = false := by
      intro j hj hne hfj
      rw [testBit_state_transient hn (n / 2) le_rfl j hj] at hfj
      rw [testBit_state_transient hn (n / 2) le_rfl ((j + 4) % n) (Nat.mod_lt _ (by omega))]
      split_ifs at hfj with h1 h2 h3
      · simp only [decide_eq_false_iff_not, ne_eq, not_not] at hfj
        have hj4 : j + 4 < n / 2 := by omega
        have hmod : (j + 4) % n = j + 4 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, if_pos hj4]; simp; omega
      · exfalso; omega
      · simp only [decide_eq_false_iff_not, ne_eq, not_not] at hfj
        by_cases hj4 : j + 4 < n
        · rw [Nat.mod_eq_of_lt hj4]
          split_ifs <;> first | rfl | (simp only [decide_eq_false_iff_not, ne_eq, not_not]; omega) | omega
        · have hmod : (j + 4) % n = j + 4 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          split_ifs <;> first | rfl | (simp only [decide_eq_false_iff_not, ne_eq, not_not]; omega) | omega
    let j' := (jstar + q) % n
    have hj'_lt : j' < n := Nat.mod_lt _ (by omega)
    have hj'_ne : j' ≠ jstar := by
      intro heq
      have h1 : jstar + q ≡ jstar + 0 [MOD n] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (show jstar < n by omega)] using heq
      have h2 : q % n = 0 := by
        have := Nat.ModEq.add_left_cancel' jstar h1
        simpa [Nat.ModEq] using this
      rw [Nat.mod_eq_of_lt hlt] at h2
      omega
    have hj'_false : (state n (n / 2)).testBit j' = false := by
      rw [hper jstar (by omega), hjstar_false]
    have hj'_next := huniq j' hj'_lt hj'_ne hj'_false
    have hcomm : (j' + 4) % n = ((jstar + 4) % n + q) % n := by
      simp only [j']
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((jstar + 4) % n), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hcomm, hper ((jstar + 4) % n) (Nat.mod_lt _ (by omega)), hjstar_next] at hj'_next
    cases hj'_next

private lemma a_formula (n : ℕ) (hn : 4 ≤ n) : a n = if 4 ∣ n then 4 else n := by
  by_cases h4 : 4 ∣ n
  · rw [if_pos h4]; exact a_ge_four_div4 hn h4
  · rw [if_neg h4]; exact a_ge_four_not_div4 hn h4

theorem OMA.solution : type_of% @OMA.S_oeis_a334501_c2.main := by
  intro n
  have ha0 : a 0 = 0 := by simp [a]
  by_cases h12 : n < 12
  · interval_cases n <;> simp [ha0, a_small_one, a_small_two, a_small_three, a_formula, numerator]
  · have hge : 12 ≤ n := by omega
    rw [if_pos (by omega : 4 ≤ n), if_pos (by omega : 8 ≤ n)]
    rw [a_formula n (by omega), a_formula (n - 4) (by omega), a_formula (n - 8) (by omega)]
    have hnum : numerator n = 0 := by
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals first | omega | rfl
    rw [hnum]
    have hdvd4 : 4 ∣ n - 4 ↔ 4 ∣ n := by omega
    have hdvd8 : 4 ∣ n - 8 ↔ 4 ∣ n := by omega
    by_cases h4 : 4 ∣ n
    · simp [h4, hdvd4.mpr h4, hdvd8.mpr h4]
    · simp [h4, mt hdvd4.mp h4, mt hdvd8.mp h4]; omega
