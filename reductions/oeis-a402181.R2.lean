import OMAStatements.S_oeis_a402181

-- Reduction oeis-a402181.R2 of A402181: Numbers k such that the decimal concatenation of the sum and product of the digits of 2^k, in either order (allowing leading zeros
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a402181_R2

open OMA.S_oeis_a402181 (P Q cat)

-- Let r be the binary logarithm rounded down. A zero-free power whose digit
-- sum is another power of two must satisfy the residue and size tests below.
-- On these exponents ask for a hit in the bottom tenth of a residue interval.
def H1 : Prop :=
  ∀ r k : ℕ, 9 ≤ r → 2^r ≤ k → k < 2^(r+1) →
    ((k-r)%6 = 0 ∨ (k-r)%6 = 1 ∨
      ((k-r)%6 = 2 ∧ 4*2^r ≤ 3*k+9) ∨ ((k-r)%6 = 5 ∧ 3*k < 5*2^r)) →
    ∃ i : ℕ, i < 16*r ∧ 2*(2^(k-i-1) % 5^(i+1)) < 5^i

-- In the other classes the bottom fifth supplies a factor 5 of the product.
def H2 : Prop :=
  ∀ r k : ℕ, 9 ≤ r → 2^r ≤ k → k < 2^(r+1) →
    ¬ ((k-r)%6 = 0 ∨ (k-r)%6 = 1 ∨
      ((k-r)%6 = 2 ∧ 4*2^r ≤ 3*k+9) ∨ ((k-r)%6 = 5 ∧ 3*k < 5*2^r)) →
    ∃ i : ℕ, i < 8*r ∧ 2^(k-i) % 5^(i+1) < 5^i

-- Count visits to the bottom half. Each gives an even digit, hence a factor 2.
def H3 : Prop :=
  ∀ r k : ℕ, 9 ≤ r → 2^r ≤ k → k < 2^(r+1) →
    ¬ ((k-r)%6 = 0 ∨ (k-r)%6 = 1 ∨
      ((k-r)%6 = 2 ∧ 4*2^r ≤ 3*k+9) ∨ ((k-r)%6 = 5 ∧ 3*k < 5*2^r)) →
    7*r+6 ≤ 10 * ((Finset.range (8*r)).filter (fun i => 2*(2^(k-i-1) % 5^i) < 5^i)).card

-- A single computable exponent suffices for each finite power test.
lemma is_pow_iff (x : ℕ) : (∃ m : ℕ, x = 2 ^ m) ↔ x = 2 ^ x.log2 := by
  constructor
  · rintro ⟨m, rfl⟩
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  · exact fun h => ⟨_, h⟩

lemma cat_test (s p : ℕ) :
    (∃ m : ℕ, cat s p = 2 ^ m ∨ cat p s = 2 ^ m) ↔
    cat s p = 2 ^ (cat s p).log2 ∨ cat p s = 2 ^ (cat p s).log2 := by
  rw [exists_or, is_pow_iff, is_pow_iff]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
lemma small (k : ℕ) (hk : k ≤ 86) :
    (P k ↔ k = 6 ∨ k = 85) ∧
    (Q k ↔ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 9 ∨ k = 36 ∨ k = 85) := by
  unfold P Q
  rw [cat_test, is_pow_iff]
  interval_cases k <;> decide +kernel

lemma count_at_hit (p : ℕ → Prop) [DecidablePred p] {i : ℕ} (hi : Nat.nth p i ≠ 0) :
    Nat.count p (Nat.nth p i) = i := by
  apply Nat.count_nth
  intro hf
  by_contra! h
  exact hi (Nat.nth_eq_zero.mpr (Or.inr ⟨hf, h⟩))

lemma before_start (p : ℕ → Prop) [DecidablePred p] (q : ℕ → Prop) [DecidablePred q]
    (h : ∀ k < 85, p k ↔ q k) : Nat.count p 85 = Nat.count q 85 := by
  exact le_antisymm (Nat.count_mono_left fun k hk => (h k hk).mp)
    (Nat.count_mono_left fun k hk => (h k hk).mpr)

lemma starting_counts [DecidablePred P] [DecidablePred Q] :
    Nat.count P 85 = 1 ∧ Nat.count Q 85 = 6 := by
  constructor
  · rw [before_start P (fun k => k = 6) (by
      intro k hk
      rw [(small k (by omega)).1]
      omega)]
    decide +kernel
  · rw [before_start Q (fun k => k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 9 ∨ k = 36) (by
      intro k hk
      rw [(small k (by omega)).2]
      omega)]
    decide +kernel

-- Compare counts at each nonzero term. Both sequences may be finite.
lemma shift_tail (tail : ∀ k : ℕ, 86 < k → (P k ↔ Q k)) :
    ∀ n : ℕ, 2 ≤ n → Nat.nth P (n - 1) = Nat.nth Q (n + 4) := by
  classical
  have eq : ∀ k : ℕ, 85 ≤ k → (P k ↔ Q k) := by
    intro k hk
    by_cases h : 86 < k
    · exact tail k h
    · obtain ⟨hp,hq⟩ := small k (by omega)
      rw [hp, hq]
      omega
  obtain ⟨hp,hq⟩ := starting_counts
  have gap : ∀ k : ℕ, 85 ≤ k → Nat.count Q k = Nat.count P k + 5 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => omega
    | succ k hk ih =>
      rw [Nat.count_succ, Nat.count_succ, eq k hk, ih]
      omega
  intro n hn
  by_cases a : Nat.nth P (n-1) = 0
  · by_cases b : Nat.nth Q (n+4) = 0
    · exact a.trans b.symm
    · have hcount := count_at_hit Q b
      have he : 85 ≤ Nat.nth Q (n+4) := by
        by_contra! hl
        have hm := Nat.count_monotone Q (show Nat.nth Q (n+4) + 1 ≤ 85 by omega)
        rw [Nat.count_succ, if_pos (Nat.nth_mem_of_ne_zero b)] at hm
        omega
      have hx := (eq _ he).mpr (Nat.nth_mem_of_ne_zero b)
      have hi := gap _ he
      rw [show n-1 = Nat.count P (Nat.nth Q (n+4)) by omega, Nat.nth_count hx]
  · have hcount := count_at_hit P a
    have he : 85 ≤ Nat.nth P (n-1) := by
      by_contra! hl
      have hm := Nat.count_monotone P (show Nat.nth P (n-1) + 1 ≤ 85 by omega)
      rw [Nat.count_succ, if_pos (Nat.nth_mem_of_ne_zero a)] at hm
      omega
    have hx := (eq _ he).mp (Nat.nth_mem_of_ne_zero a)
    have hi := gap _ he
    rw [show n+4 = Nat.count Q (Nat.nth P (n-1)) by omega, Nat.nth_count hx]

lemma not_five (a b l m : ℕ) (hl : 0 < l) (h : a * 10^l + b = 2^m) : ¬ 5 ∣ b := by
  intro hb
  have h5 : 5 ∣ 2^m := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow (by decide : 5 ∣ 10) hl.ne') _) hb
  exact (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5)

lemma pow_dvd_counterpart {a b t m : ℕ} (h : a + b = 2^m) (ha : 0 < a) (hd : 2^t ∣ a) :
    2^t ∣ b := by
  have ht : t ≤ m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← h]
    exact le_trans (Nat.le_of_dvd ha hd) (Nat.le_add_right _ _)
  apply (Nat.dvd_add_right hd).mp
  rw [h]
  exact Nat.pow_dvd_pow _ ht


lemma digit_bounds (xs : List ℕ) (hb : ∀ d ∈ xs, d < 10) (hz : 0 ∉ xs) :
    xs.length ≤ xs.sum ∧ xs.sum ≤ 9 * xs.length := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    have h1 := hb d (by simp)
    have h2 : d ≠ 0 := by intro e; subst d; simp at hz
    obtain ⟨h3,h4⟩ := ih (fun i hi => hb i (by simp [hi])) (by simp_all)
    simp only [List.length_cons, List.sum_cons]
    omega

-- Use 8 < 10 and 10^3 < 2^10 to bound the length without real logarithms.
lemma digit_window (k : ℕ) (hz : 0 ∉ Nat.digits 10 (2^k)) :
    3*k < 10 * (Nat.digits 10 (2^k)).sum ∧ (Nat.digits 10 (2^k)).sum ≤ 3*k+9 := by
  have hl : (Nat.digits 10 (2^k)).length ≤ k/3+1 := by
    rw [Nat.digits_length_le_iff (by decide : 1 < 10)]
    calc
      2^k < 2^(3*(k/3+1)) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ = (2^3)^(k/3+1) := pow_mul _ _ _
      _ ≤ 10^(k/3+1) := Nat.pow_le_pow_left (by decide) _
  have hu : 3*k < 10 * (Nat.digits 10 (2^k)).length := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.mul_comm 3 k, pow_mul, pow_mul]
    have hh := Nat.lt_base_pow_length_digits (m := 2^k) (by decide : 1 < 10)
    calc
      (2^k)^3 < (10^(Nat.digits 10 (2^k)).length)^3 :=
        Nat.pow_lt_pow_left hh (by decide)
      _ = (10^3)^(Nat.digits 10 (2^k)).length := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by decide : 10^3 ≤ 2^10) _
  obtain ⟨h1,h2⟩ := digit_bounds _ (fun _ h => Nat.digits_lt_base (by decide : 1 < 10) h) hz
  omega

lemma two_period (n : ℕ) : (2^n : ℕ) % 9 = 2^(n%6) % 9 := by
  calc
    (2^n : ℕ) % 9 = 2^(n%6+6*(n/6)) % 9 := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^6) (n/6) 9,
        show (2^6 : ℕ) % 9 = 1 by decide, one_pow]
      simp

lemma cycle_inj (k a : ℕ) (h : (2^k : ℕ) % 9 = 2^a % 9) : k % 6 = a % 6 := by
  rw [two_period k, two_period a] at h
  have hfin : ∀ i j : Fin 6, (2^(i:ℕ) : ℕ) % 9 = 2^(j:ℕ) % 9 → (i:ℕ) = j := by
    decide +kernel
  exact hfin ⟨k%6, Nat.mod_lt _ (by decide)⟩ ⟨a%6, Nat.mod_lt _ (by decide)⟩ h

-- Write the digit sum as 2^a. Then r-1 ≤ a ≤ r+2 and a = k modulo 6.
lemma phase (k r : ℕ) (hk : 86 < k) (hr : 2^r ≤ k) (hr' : k < 2^(r+1))
    (hz : 0 ∉ Nat.digits 10 (2^k)) (hq : Q k) :
    ((k-r)%6 = 0 ∨ (k-r)%6 = 1 ∨
      ((k-r)%6 = 2 ∧ 4*2^r ≤ 3*k+9) ∨ ((k-r)%6 = 5 ∧ 3*k < 5*2^r)) := by
  obtain ⟨a,ha⟩ := hq
  have hc := Nat.modEq_nine_digits_sum (2^k)
  rw [ha] at hc
  have hk6 := cycle_inj k a hc
  obtain ⟨hs, ht⟩ := digit_window k hz
  rw [ha] at hs ht
  have hr1 : r < a+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add, show (2:ℕ)^2 = 4 by decide]
    omega
  have hr2 : a < r+3 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add, show (2:ℕ)^3 = 8 by decide]
    rw [pow_succ] at hr'
    omega
  have hkr : r ≤ k := le_trans (Nat.lt_two_pow_self (n := r)).le hr
  rcases (show a = r ∨ a = r+1 ∨ a = r+2 ∨ r = a+1 by omega) with h|h|h|h
  · left; omega
  · right; left; omega
  · right; right; left
    rw [h, pow_add, show (2:ℕ)^2 = 4 by decide] at ht
    exact ⟨by omega, by omega⟩
  · right; right; right
    refine ⟨by omega, ?_⟩
    rw [h,pow_succ]
    omega

-- These positions are inside the numeral. No zero from padding can count.
lemma block_fits (r k : ℕ) (hr : 9 ≤ r) (hk : 2^r ≤ k) :
    10^(16*r) ≤ 2^k ∧ 16*r ≤ k := by
  have hb : 56*r ≤ 2^r := by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ]; omega
  refine ⟨?_, by omega⟩
  calc
    10^(16*r) = (10^16)^r := pow_mul _ _ _
    _ ≤ (2^56)^r := Nat.pow_le_pow_left (by decide) _
    _ = 2^(56*r) := (pow_mul _ _ _).symm
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)

lemma block_prod (n w : ℕ) (hn : 10^w ≤ n) :
    (∏ i ∈ Finset.range w, n / 10^i % 10) ∣ (Nat.digits 10 n).prod := by
  induction w generalizing n with
  | zero => simp
  | succ w ih =>
    have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
    have hle : 10^w ≤ n / 10 := (Nat.le_div_iff_mul_le (by decide)).mpr (by
      rwa [pow_succ] at hn)
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hpos.ne', List.prod_cons,
      Finset.prod_range_succ']
    simp only [pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm _ (n % 10)]
    exact Nat.mul_dvd_mul (dvd_refl _) (ih _ hle)

-- Cancel the binary part of the decimal divisor before testing each place.
lemma floor_digit (k i : ℕ) (hi : i ≤ k) :
    2^k / 10^i = 2^(k-i) / 5^i := by
  conv_lhs =>
    rw [show (10 : ℕ) = 2*5 by decide, mul_pow,
      show (2:ℕ)^k = 2^i * 2^(k-i) by rw [← pow_add, Nat.add_sub_of_le hi]]
  exact Nat.mul_div_mul_left _ _ (by positivity)

lemma residue_divisor {m x b : ℕ} (h : x % (b*m) < b) : m ∣ x / b := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_mul_right_div_self]
  exact Nat.div_eq_of_lt h

lemma twice_residue (k i m : ℕ) (hm : 2*m ∣ 10) (hi : i < k)
    (h : 2*(2^(k-i-1) % (5^i*m)) < 5^i) :
    2*m ∣ 2^k / 10^i % 10 := by
  rw [floor_digit _ _ hi.le]
  have hd : 2*m ∣ 2^(k-i) / 5^i := by
    apply residue_divisor
    rw [show 5^i*(2*m) = 2*(5^i*m) by ring,
      show (2:ℕ)^(k-i) = 2*2^(k-i-1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
      Nat.mul_mod_mul_left]
    exact h
  exact (Nat.dvd_mod_iff hm).mpr hd

lemma large_hit (h1 : H1) (r k : ℕ) (hr : 9 ≤ r) (hl : 2^r ≤ k) (hu : k < 2^(r+1))
    (hc : ((k-r)%6 = 0 ∨ (k-r)%6 = 1 ∨
      ((k-r)%6 = 2 ∧ 4*2^r ≤ 3*k+9) ∨ ((k-r)%6 = 5 ∧ 3*k < 5*2^r))) :
    0 ∈ Nat.digits 10 (2^k) := by
  obtain ⟨hw, hw'⟩ := block_fits r k hr hl
  obtain ⟨i, hi, hm⟩ := h1 r k hr hl hu hc
  rw [pow_succ (5:ℕ) i] at hm
  have hd : 10 ∣ 2^k / 10^i % 10 :=
    twice_residue k i 5 (by decide) (by omega) hm
  have z : 2^k / 10^i % 10 = 0 :=
    Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt _ (by decide))
  have hp : (2^k / 10^i % 10) ∣ (Nat.digits 10 (2^k)).prod :=
    dvd_trans (Finset.dvd_prod_of_mem (fun j => 2^k / 10^j % 10)
      (Finset.mem_range.mpr hi)) (block_prod _ _ hw)
  rw [z, zero_dvd_iff] at hp
  exact List.prod_eq_zero_iff.mp hp

lemma prod_hits (h2 : H2) (h3 : H3) (r k : ℕ) (hr : 9 ≤ r) (hl : 2^r ≤ k)
    (hu : k < 2^(r+1)) (hc : ¬ ((k-r)%6 = 0 ∨ (k-r)%6 = 1 ∨
      ((k-r)%6 = 2 ∧ 4*2^r ≤ 3*k+9) ∨ ((k-r)%6 = 5 ∧ 3*k < 5*2^r))) :
    5 ∣ (Nat.digits 10 (2^k)).prod ∧ 2^((7*r+15)/10) ∣ (Nat.digits 10 (2^k)).prod := by
  obtain ⟨hw, hw'⟩ := block_fits r k hr hl
  have hprod := block_prod (2^k) (8*r)
    (le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)) hw)
  constructor
  · obtain ⟨i, hi, hm⟩ := h2 r k hr hl hu hc
    rw [pow_succ (5:ℕ) i] at hm
    refine dvd_trans ?_ hprod
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun j => 2^k / 10^j % 10)
      (Finset.mem_range.mpr hi))
    rw [floor_digit k i (by omega), Nat.dvd_mod_iff (by decide : 5 ∣ 10)]
    exact residue_divisor hm
  · refine dvd_trans ?_ hprod
    have hb := h3 r k hr hl hu hc
    have hm : (7*r+15)/10 ≤ ((Finset.range (8*r)).filter
        (fun i => 2*(2^(k-i-1) % 5^i) < 5^i)).card := by omega
    refine dvd_trans (Nat.pow_dvd_pow 2 hm) ?_
    have he : (∏ i ∈ (Finset.range (8*r)).filter (fun i => 2*(2^(k-i-1) % 5^i) < 5^i),
        (2:ℕ)) ∣ ∏ i ∈ Finset.range (8*r), 2^k / 10^i % 10 := by
      rw [Finset.prod_filter]
      apply Finset.prod_dvd_prod_of_dvd
      intro i hi
      simp only [Finset.mem_range] at hi
      split
      · rename_i hh
        have h := twice_residue k i 1 (by decide) (by omega) (by simpa using hh)
        simpa using h
      · exact one_dvd _
    simpa only [Finset.prod_const] using he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma middle (k : ℕ) (hl : 86 < k) (hu : k < 512) :
    0 ∈ Nat.digits 10 (2^k) := by
  interval_cases k <;> decide +kernel

lemma zero_equiv {k : ℕ} (hz : 0 ∈ Nat.digits 10 (2^k)) : P k ↔ Q k := by
  unfold P Q cat
  rw [List.prod_eq_zero hz]
  constructor
  · rintro ⟨m, hs | hp⟩
    · exact (not_five _ _ _ _ (by omega) hs (dvd_zero 5)).elim
    · exact ⟨m, by simpa using hp⟩
  · rintro ⟨m,hm⟩
    exact ⟨m,Or.inr (by simpa using hm)⟩


-- The width of the digit sum contributes the remaining powers of two.
lemma width_bound (r s : ℕ) (hs : 2^r < 4*s) :
    r+1 ≤ (7*r+15)/10 + max 1 (Nat.digits 10 s).length := by
  let w := (Nat.digits 10 s).length
  have hw : 3*r < 6+10*w := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [mul_comm 3, pow_mul, pow_add, pow_mul]
    calc
      (2^r)^3 < (4*10^w)^3 := Nat.pow_lt_pow_left
        (lt_trans hs (Nat.mul_lt_mul_of_pos_left
          (Nat.lt_base_pow_length_digits (by decide : 1 < 10)) (by decide))) (by decide)
      _ = 2^6*(10^3)^w := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm w 3, pow_mul]
        rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 10^3 ≤ 2^10) _)
  change r+1 ≤ (7*r+15)/10 + max 1 w
  omega

-- After division by 2^(r+1) only 1, 2 or 3 can remain. A digit sum of
-- a power of two is never divisible by 3.
lemma sum_dvd_implies (k r : ℕ) (hr : 9 ≤ r) (hu : k < 2^(r+1))
    (hz : 0 ∉ Nat.digits 10 (2^k))
    (hd : 2^(r+1) ∣ (Nat.digits 10 (2^k)).sum) : Q k := by
  obtain ⟨hs,ht⟩ := digit_window k hz
  obtain ⟨c,hc⟩ := hd
  have hp : 512 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hc4 : c < 4 := by
    by_contra! hh
    have := Nat.mul_le_mul_left (2^(r+1)) hh
    rw [pow_succ] at hu hc this
    omega
  interval_cases c
  · rw [Nat.mul_zero] at hc
    omega
  · exact ⟨r+1, by simpa using hc⟩
  · exact ⟨r+2, hc.trans (pow_succ (2:ℕ) (r+1)).symm⟩
  · have hd3 : 3 ∣ 2^k :=
      (Nat.three_dvd_iff (2^k)).mpr (by rw [hc]; exact dvd_mul_left 3 _)
    exact ((by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd3)).elim

lemma prod_implies (k r : ℕ) (hr : 9 ≤ r) (hl : 2^r ≤ k) (hu : k < 2^(r+1))
    (hz : 0 ∉ Nat.digits 10 (2^k))
    (h5 : 5 ∣ (Nat.digits 10 (2^k)).prod)
    (h2 : 2^((7*r+15)/10) ∣ (Nat.digits 10 (2^k)).prod) : P k → Q k := by
  obtain ⟨hs,ht⟩ := digit_window k hz
  rintro ⟨m, h | h⟩
  · unfold cat at h
    exact (not_five _ _ _ _ (by omega) h h5).elim
  · unfold cat at h
    have hp : 0 < (Nat.digits 10 (2^k)).prod :=
      Nat.pos_of_ne_zero (mt List.prod_eq_zero_iff.mp hz)
    apply sum_dvd_implies k r hr hu hz
    refine pow_dvd_counterpart h (by positivity) ?_
    have hw := width_bound r (Nat.digits 10 (2^k)).sum (by omega)
    refine dvd_trans (Nat.pow_dvd_pow 2 hw) ?_
    rw [pow_add]
    exact Nat.mul_dvd_mul h2 (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a402181.main := by
  intro h1 h2 h3
  apply shift_tail
  intro k hk
  by_cases hs : k < 512
  · exact zero_equiv (middle k hk hs)
  let r := Nat.log 2 k
  have hr : 9 ≤ r := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    change 512 ≤ k
    omega
  have hl : 2^r ≤ k := Nat.pow_log_le_self _ (by omega)
  have hu : k < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  by_cases hc : ((k-r)%6 = 0 ∨ (k-r)%6 = 1 ∨
      ((k-r)%6 = 2 ∧ 4*2^r ≤ 3*k+9) ∨ ((k-r)%6 = 5 ∧ 3*k < 5*2^r))
  · exact zero_equiv (large_hit h1 r k hr hl hu hc)
  by_cases hz : 0 ∈ Nat.digits 10 (2^k)
  · exact zero_equiv hz
  obtain ⟨h5,hp⟩ := prod_hits h2 h3 r k hr hl hu hc
  exact ⟨prod_implies k r hr hl hu hz h5 hp, fun hq => (hc (phase k r hk hl hu hz hq)).elim⟩

end OMA.R_oeis_a402181_R2
