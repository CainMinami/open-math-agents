import OMAStatements.S_mo_405933_c2

open OMA.S_mo_405933_c2

private theorem power_value (a e : ℕ) : value (power a e) = a ^ e := by
  induction e using Nat.binaryRec' with
  | zero => simp [value, power]
  | bit d n hd ih =>
    unfold value power at *
    rw [Nat.bits_append_bit n d hd, List.reverse_cons, List.flatMap_append,
        List.foldl_append, ih, Nat.bit_val, pow_add, mul_comm 2 n, pow_mul, sq]
    cases d <;> simp [step]

private theorem power_length (a e : ℕ) : (power a e).length = 2 * e.bits.length := by
  induction e using Nat.binaryRec' with
  | zero => simp [power]
  | bit d n hd ih =>
    unfold power at *
    rw [Nat.bits_append_bit n d hd, List.reverse_cons, List.flatMap_append,
        List.length_append, ih]
    simp [Nat.mul_add]

private theorem cap_mul (x y m : ℕ) : min (min x m * y) m = min (x * y) m := by
  rcases le_total x m with h | h
  · rw [min_eq_left h]
  cases y with
  | zero => simp
  | succ y =>
    rw [min_eq_right h, min_eq_right (Nat.le_mul_of_pos_right m (Nat.succ_pos y)),
      min_eq_right (h.trans (Nat.le_mul_of_pos_right x (Nat.succ_pos y)))]

private theorem cap_step (op : Op) (x m : ℕ) :
    min (step (min x m) op) m = min (step x op) m := by
  cases op with
  | add c => simp only [step]; omega
  | mul c => exact cap_mul x c m
  | sq =>
    simp only [step]
    rw [cap_mul, mul_comm x, cap_mul]

private theorem mod_step (op : Op) (x m : ℕ) :
    step (x % m) op % m = step x op % m := by
  cases op <;> simp only [step, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_add_mod]

private theorem probe_spec (p : List Op) (m : ℕ) :
    probe p m = (value p % m, min (value p) m) := by
  unfold probe value
  suffices ∀ x : ℕ,
      p.foldl (fun z op => (step z.1 op % m, min (step z.2 op) m)) (x % m, min x m) =
        (p.foldl step x % m, min (p.foldl step x) m) from this 1
  induction p with
  | nil => intro x; rfl
  | cons op p ih =>
    intro x
    simp only [List.foldl_cons, mod_step, cap_step]
    exact ih _

private theorem step_bound {b x k : ℕ} (hb : 2 ≤ b) (hx : x < b ^ k) (op : Op) :
    step x op < b ^ grow k op := by
  have hc (c : ℕ) : c < b ^ c := Nat.lt_pow_self hb
  cases op with
  | add c =>
    have h₁ := hx.trans_le (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_add_right k c))
    have h₂ := (hc c).trans_le (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_add_left c k))
    simp only [step, grow, pow_succ]
    nlinarith
  | mul c =>
    simp only [step, grow, pow_succ, pow_add]
    exact (Nat.mul_lt_mul_of_lt_of_lt hx (hc c)).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  | sq =>
    simp only [step, grow, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hx

private theorem bound {b : ℕ} (hb : 2 ≤ b) (p : List Op) :
    value p < b ^ (p.foldl grow 1) := by
  suffices ∀ x k : ℕ, x < b ^ k → p.foldl step x < b ^ p.foldl grow k from
    this 1 1 (by rw [pow_one]; omega)
  induction p with
  | nil => exact fun _ _ h => h
  | cons op p ih => exact fun _ _ h => ih _ _ (step_bound hb h op)

private theorem pos_budget (p : List Op) : 0 < p.foldl grow 1 := by
  suffices ∀ k : ℕ, 0 < k → 0 < p.foldl grow k from this 1 (by decide)
  induction p with
  | nil => exact fun _ h => h
  | cons op p ih =>
    intro k hk
    apply ih (grow k op)
    cases op <;> simp only [grow] <;> omega

private theorem scan_spec (p : List Op) {b : ℕ} (hb : 2 ≤ b) (fuel j : ℕ)
    (hf : 0 < fuel) (hj : j = 0 ∨ b ^ j ≤ value p)
    (hu : value p < b ^ (j + fuel)) :
    ((scan p b fuel j).1 = true ↔
      value p = 0 ∨ ∃ i, j ≤ i ∧ b ^ i ≤ value p ∧ value p / b ^ i % b = 0) ∧
    (∀ k : ℕ, k < (scan p b fuel j).2 ↔
      k ≤ j ∨ (b ^ k ≤ value p ∧ ∀ i, j ≤ i → i < k → value p / b ^ i % b ≠ 0)) := by
  have bp : 0 < b := by omega
  have mono : ∀ {i k : ℕ}, i ≤ k → b ^ i ≤ b ^ k := fun h => Nat.pow_le_pow_right bp h
  induction fuel generalizing j with
  | zero => omega
  | succ f ih =>
    have ht : 0 < b ^ j := pow_pos bp _
    have digit : value p % b ^ (j + 1) < b ^ j ↔ value p / b ^ j % b = 0 := by
      rw [pow_succ, ← Nat.mod_mul_right_div_self, Nat.div_eq_zero_iff]
      omega
    simp only [scan, probe_spec, digit, min_lt_iff, lt_self_iff_false, or_false, ← pow_succ]
    by_cases hz : value p / b ^ j % b = 0
    · rw [if_pos hz]
      constructor
      · refine iff_of_true rfl ?_
        by_cases hn : value p = 0
        · exact .inl hn
        refine .inr ⟨j, le_rfl, ?_, hz⟩
        rcases hj with rfl | h
        · rw [pow_zero]; omega
        · exact h
      · intro k
        change k < j + 1 ↔ _
        refine ⟨fun h => .inl (by omega), ?_⟩
        rintro (h | ⟨_, h⟩)
        · omega
        · by_contra! hq
          exact h j le_rfl (by omega) hz
    rw [if_neg hz]
    by_cases he : value p < b ^ (j + 1)
    · rw [if_pos he]
      constructor
      · refine ⟨by simp, ?_⟩
        rintro (h | ⟨i, hi, hi', hd⟩)
        · simp [h] at hz
        · rcases hi.eq_or_lt with rfl | h
          · exact (hz hd).elim
          · exact (he.not_ge ((mono h).trans hi')).elim
      · intro k
        change k < j + 1 ↔ _
        refine ⟨fun h => .inl (by omega), ?_⟩
        rintro (h | ⟨h, _⟩)
        · omega
        · exact lt_of_not_ge fun hk => he.not_ge ((mono hk).trans h)
    rw [if_neg he]
    have hl : b ^ (j + 1) ≤ value p := le_of_not_gt he
    have hf' : 0 < f := by
      by_contra! h
      have : f = 0 := by omega
      subst f
      exact he hu
    obtain ⟨ha, hc⟩ := ih (j + 1) hf' (.inr hl) (by
      rw [show j + 1 + f = j + (f + 1) by omega]
      exact hu)
    constructor
    · rw [ha]
      apply or_congr_right
      constructor
      · rintro ⟨i, h, hi⟩
        exact ⟨i, by omega, hi⟩
      · rintro ⟨i, h, hi, hd⟩
        rcases h.eq_or_lt with rfl | h'
        · exact (hz hd).elim
        · exact ⟨i, h', hi, hd⟩
    · intro k
      rw [hc]
      constructor
      · rintro (h | ⟨hk, h⟩)
        · by_cases h' : k ≤ j
          · exact .inl h'
          · refine .inr ⟨(mono h).trans hl, fun i hi hi' => ?_⟩
            rwa [show i = j by omega]
        · refine .inr ⟨hk, fun i hi hi' => ?_⟩
          rcases hi.eq_or_lt with rfl | h'
          · exact hz
          · exact h i h' hi'
      · rintro (h | ⟨hk, h⟩)
        · exact .inl (by omega)
        · exact .inr ⟨hk, fun i hi => h i (by omega)⟩

private theorem check_spec {b : ℕ} (hb : 2 ≤ b) (p : List Op) :
    ((check b p).1 = true ↔ hasZero b (value p)) ∧
    (∀ k : ℕ, k < (check b p).2 ↔
      k = 0 ∨ (b ^ k ≤ value p ∧ ∀ i < k, value p / b ^ i % b ≠ 0)) := by
  simpa [check, hasZero] using
    scan_spec p hb _ 0 (pos_budget p) (.inl rfl) (by simpa using bound hb p)

private def survivors (b k u : ℕ) : Finset ℕ :=
  (Finset.range (u * b ^ k)).filter fun n =>
    b ^ k ≤ n ∧ ∀ i < k, n / b ^ i % b ≠ 0

private theorem peel {b : ℕ} (hb : 2 ≤ b) (k u n : ℕ) :
    n ∈ survivors b (k + 1) u ↔
      n / b ∈ survivors b k u ∧ n % b ∈ Finset.Ico 1 b := by
  have bp : 0 < b := by omega
  have hr := Nat.mod_lt n bp
  simp only [survivors, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, pow_succ,
    ← mul_assoc, Nat.div_lt_iff_lt_mul bp, Nat.le_div_iff_mul_le bp]
  constructor
  · rintro ⟨h, h', hd⟩
    have hn := hd 0 (by omega)
    simp only [pow_zero, Nat.div_one] at hn
    refine ⟨⟨h, h', fun i hi => ?_⟩, by omega, hr⟩
    rw [Nat.div_div_eq_div_mul, mul_comm b]
    exact hd (i + 1) (by omega)
  · rintro ⟨⟨h, h', hd⟩, hn, _⟩
    refine ⟨h, h', fun i hi => ?_⟩
    cases i with
    | zero => simpa using (show n % b ≠ 0 by omega)
    | succ i =>
      have hi' := hd i (by omega)
      rw [Nat.div_div_eq_div_mul, mul_comm b] at hi'
      exact hi'

private theorem survivor_count {b : ℕ} (hb : 2 ≤ b) (k u : ℕ) :
    (survivors b k u).card = (u - 1) * (b - 1) ^ k := by
  have bp : 0 < b := by omega
  induction k with
  | zero =>
    have h : survivors b 0 u = Finset.Ico 1 u := by
      ext n
      simp [survivors, and_comm]
    simp [h]
  | succ k ih =>
    calc
      _ = ((survivors b k u) ×ˢ (Finset.Ico 1 b)).card := by
        apply Finset.card_bij (fun n _ => (n / b, n % b))
        · intro n hn
          exact Finset.mem_product.mpr ((peel hb k u n).mp hn)
        · intro n _ m _ he
          obtain ⟨hq, hr⟩ := Prod.mk.inj he
          calc
            n = n % b + b * (n / b) := (Nat.mod_add_div n b).symm
            _ = m := by rw [hq, hr, Nat.mod_add_div]
        · rintro ⟨q, r⟩ h
          obtain ⟨hq, hr⟩ := Finset.mem_product.mp h
          have hlt : r < b := (Finset.mem_Ico.mp hr).2
          have hdiv : (b * q + r) / b = q := by rw [Nat.mul_add_div bp, Nat.div_eq_of_lt hlt, add_zero]
          have hmod : (b * q + r) % b = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          refine ⟨b * q + r, (peel hb k u _).mpr ?_, by rw [hdiv, hmod]⟩
          rw [hdiv, hmod]
          exact ⟨hq, hr⟩
      _ = _ := by rw [Finset.card_product, Nat.card_Ico, ih, pow_succ, mul_assoc]

private theorem tail_count (b k u : ℕ) (hb : 2 ≤ b) (hk : 0 < k) :
    ((Finset.range (u * b ^ k)).filter fun n => k < (check b (literal n)).2).card =
      (u - 1) * (b - 1) ^ k := by
  rw [← survivor_count hb k u]
  congr 1
  ext n
  simp only [survivors, Finset.mem_filter, (check_spec hb (literal n)).2, hk.ne',
    false_or, show value (literal n) = n by simp [literal, value, step]]

/- 从指数 256359 开始，每增加 312500，末八位保持不变。 -/
private theorem period_ex :
    2 ^ (256359 + 312500) ≡ 2 ^ 256359 [MOD 100000000] := by decide +kernel

private theorem residue_ex : 2 ^ 256359 % 100000000 = 6847488 := by decide +kernel

private theorem exponent_ex : 13579 ^ 3597 % 312500 = 256359 := by decide +kernel

private theorem tower_mod :
    2 ^ (13579 ^ 3597) % 100000000 = 6847488 := by
  have cycle (q : ℕ) :
      2 ^ (256359 + 312500 * q) ≡ 2 ^ 256359 [MOD 100000000] := by
    induction q with
    | zero => exact Nat.ModEq.refl _
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, add_right_comm, pow_add]
      apply (period_ex.mul_right _).trans
      rw [← pow_add]
      exact ih
  have h := Nat.mod_add_div (13579 ^ 3597) 312500
  rw [exponent_ex] at h
  have hr := cycle (13579 ^ 3597 / 312500)
  rw [h] at hr
  exact Eq.trans hr residue_ex

private theorem eight (p : List Op) (hl : 10 ^ 8 ≤ value p)
    (hr : value p % 10 ^ 8 = 6847488) : check 10 p = (true, 8) := by
  have digit (i : ℕ) (hi : i < 8) :
      value p / 10 ^ i % 10 = 6847488 / 10 ^ i % 10 := by
    have hd : 10 ^ i * 10 ∣ (10 : ℕ) ^ 8 := by
      rw [← pow_succ]
      exact pow_dvd_pow _ hi
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd (value p) hd, hr,
      Nat.mod_mul_right_div_self]
  have hz : value p / 10 ^ 7 % 10 = 0 := by rw [digit 7 (by decide)]; decide
  have h₇ : 10 ^ 7 ≤ value p := le_trans (by decide : (10 : ℕ) ^ 7 ≤ 10 ^ 8) hl
  obtain ⟨ha, hc⟩ := check_spec (by decide : 2 ≤ 10) p
  apply Prod.ext
  · exact ha.mpr (.inr ⟨7, h₇, hz⟩)
  · have hlo : 7 < (check 10 p).2 := by
      refine (hc 7).mpr (.inr ⟨h₇, fun i hi => ?_⟩)
      rw [digit i (by omega)]
      interval_cases i <;> decide
    have hhi : ¬ 8 < (check 10 p).2 := by
      intro h
      rcases (hc 8).mp h with h | ⟨_, h⟩
      · omega
      · exact h 7 (by decide) hz
    change (check 10 p).2 = 8
    omega

private theorem run_eight (e : ℕ) (h : 27 ≤ e) (hr : 2 ^ e % 100000000 = 6847488) :
    check 10 (power 2 e) = (true, 8) := by
  apply eight
  · rw [power_value]
    exact le_trans (by decide : (10 : ℕ) ^ 8 ≤ 2 ^ 27) (Nat.pow_le_pow_right (by decide) h)
  · rw [power_value]
    exact hr

theorem OMA.solution : type_of% @OMA.S_mo_405933_c2.main := by
  exact ⟨fun _ hb => check_spec hb, tail_count,
    fun a e => ⟨power_value a e, power_length a e⟩,
    run_eight (13579 ^ 3597) (by decide +kernel) tower_mod⟩
