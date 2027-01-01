import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Goldbach H1 finite range 26001 <= m <= 52000

Uniform lower bound for the factored Goldbach sum from a finite prime-pair
certificate together with a divisor-weight cap.
-/

-- Credit: @Qwert-ly

noncomputable section
open Classical Finset

namespace Goldbach52000

def pool : Finset ℕ :=
  ⟨([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] : List ℕ), by decide⟩

def small : Finset ℕ :=
  ⟨([3, 5, 7, 11] : List ℕ), by decide⟩

lemma in_pool {p : ℕ} (hp : p ∈ pool) :
    3 ≤ p ∧ p ≤ 78 ∧ p.Prime ∧ (p ≤ 11 ∨ 13 ≤ p) ∧ (p ≤ 13 ∨ 17 ≤ p) := by
  have h : ∀ n ∈ pool, 3 ≤ n ∧ n ≤ 78 ∧ Nat.Prime n ∧
      (n ≤ 11 ∨ 13 ≤ n) ∧ (n ≤ 13 ∨ 17 ≤ n) := by decide +kernel
  exact h p hp

lemma mem_pool {p : ℕ} (h : 3 ≤ p) (u : p ≤ 78) (hp : p.Prime) : p ∈ pool := by
  have t : ∀ n : Fin 79, 3 ≤ n.val → n.val.Prime → n.val ∈ pool := by decide +kernel
  exact t ⟨p, by omega⟩ h hp

lemma small_spec {p : ℕ} : p ∈ small ↔ p ∈ pool ∧ p ≤ 11 := by
  have h : ∀ n ∈ small, n ∈ pool ∧ n ≤ 11 := by decide +kernel
  have t : ∀ n ∈ pool, n ≤ 11 → n ∈ small := by decide +kernel
  exact ⟨h p, fun a => t p a.1 a.2⟩

-- Bounds on 100 times the natural logarithm.
def digit (p : ℕ) : ℕ :=
  if p = 3 then 109 else
  if p = 5 then 160 else
  if p = 7 then 194 else
  if p = 11 then 239 else
  if p = 13 then 256 else
  if p = 17 then 283 else
  if p = 19 then 294 else
  if p = 23 then 313 else
  if p = 29 then 336 else
  if p = 31 then 343 else
  if p = 37 then 361 else
  if p = 41 then 371 else
  if p = 43 then 376 else
  if p = 47 then 385 else
  if p = 53 then 397 else
  if p = 59 then 407 else
  if p = 61 then 411 else
  if p = 67 then 420 else
  if p = 71 then 426 else
  if p = 73 then 429 else 0

def powerTest (p a : ℕ) : Prop :=
  27183 ^ a ≤ p ^ 100 * 10000 ^ a ∧
  p ^ 100 * 10000 ^ (a + 1) ≤ 27182 ^ (a + 1)

lemma powers {p : ℕ} (hp : p ∈ pool) : powerTest p (digit p) := by
  have h : ∀ n ∈ pool, 27183 ^ digit n ≤ n ^ 100 * 10000 ^ digit n ∧
      n ^ 100 * 10000 ^ (digit n + 1) ≤ 27182 ^ (digit n + 1) := by decide +kernel
  exact h p hp

lemma log_bounds {p : ℕ} (hp : p ∈ pool) :
    (digit p : ℝ) ≤ 100 * Real.log p ∧ 100 * Real.log p ≤ (digit p : ℝ) + 1 := by
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (in_pool hp).2.2.1.pos
  have he : Real.exp 1 ≤ (27183 : ℝ) / 10000 := by linarith [Real.exp_one_lt_d9]
  have hf : (27182 : ℝ) / 10000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hex (k : ℕ) : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hl : Real.exp (100 * Real.log p) = (p : ℝ) ^ 100 := by
    have h : Real.exp ((↑(100 : ℕ) : ℝ) * Real.log p) = (p : ℝ) ^ 100 := by
      rw [Real.exp_nat_mul, Real.exp_log hpos]
    simpa only [Nat.cast_ofNat] using h
  obtain ⟨lo, hi⟩ := powers hp
  constructor
  · apply Real.exp_le_exp.mp
    rw [hex, hl]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le he _).trans ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast lo
  · apply Real.exp_le_exp.mp
    have hx := hex (digit p + 1)
    rw [Nat.cast_add, Nat.cast_one] at hx
    rw [hl, hx]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hf _)
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast hi

def den (p : ℕ) : ℝ := ((p - 1 : ℕ) : ℝ)
def base (p : ℕ) : ℝ := Real.log p / den p
def pair (p q : ℕ) : ℝ := (Real.log p + Real.log q) / (den p * den q)
def credit (p : ℕ) : ℕ := 100 * digit p / (p - 1)
def cost (p q : ℕ) : ℕ := 100 * (digit p + digit q + 2) / ((p - 1) * (q - 1)) + 1

lemma den_pos {p : ℕ} (hp : p ∈ pool) : 0 < den p := by
  have := (in_pool hp).1
  unfold den
  exact_mod_cast (show 0 < p - 1 by omega)

lemma credit_le {p : ℕ} (hp : p ∈ pool) : (credit p : ℝ) ≤ 10000 * base p := by
  unfold base
  rw [← mul_div_assoc, le_div_iff₀ (den_pos hp)]
  have h : (credit p : ℝ) * den p ≤ 100 * (digit p : ℝ) := by
    unfold credit den
    exact_mod_cast Nat.div_mul_le_self (100 * digit p) (p - 1)
  linarith [(log_bounds hp).1]

lemma cost_ge {p q : ℕ} (hp : p ∈ pool) (hq : q ∈ pool) :
    10000 * pair p q ≤ (cost p q : ℝ) := by
  unfold pair
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos (den_pos hp) (den_pos hq))]
  have hn : 0 < (p - 1) * (q - 1) := by
    have lp := (in_pool hp).1
    have lq := (in_pool hq).1
    exact Nat.mul_pos (by omega) (by omega)
  have h : 100 * (digit p + digit q + 2) ≤ cost p q * ((p - 1) * (q - 1)) := by
    unfold cost
    exact le_of_lt ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _))
  have hr : 100 * ((digit p : ℝ) + digit q + 2) ≤ (cost p q : ℝ) * (den p * den q) := by
    unfold den
    exact_mod_cast h
  linarith [(log_bounds hp).2, (log_bounds hq).2]

def active (m D : ℕ) : Finset ℕ :=
  (Icc 2 D).filter fun p => p.Prime ∧ Nat.Coprime p (2 * m)

lemma active_spec {m D p : ℕ} :
    p ∈ active m D ↔ 3 ≤ p ∧ p ≤ D ∧ p.Prime ∧ ¬ p ∣ m := by
  simp only [active, mem_filter, mem_Icc, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨⟨h, u⟩, hp, h2, hm⟩
    have ht := hp.coprime_iff_not_dvd.mp h2
    have : p ≠ 2 := by rintro rfl; exact ht (dvd_refl 2)
    exact ⟨by omega, u, hp, hp.coprime_iff_not_dvd.mp hm⟩
  · rintro ⟨h, u, hp, hm⟩
    exact ⟨⟨by omega, u⟩, hp, hp.coprime_iff_not_dvd.mpr
      (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega),
      hp.coprime_iff_not_dvd.mpr hm⟩

lemma active_pool {m D p : ℕ} (hu : D ≤ 78) (h : p ∈ active m D) : p ∈ pool := by
  obtain ⟨l, u, hp, _⟩ := active_spec.mp h
  exact mem_pool l (u.trans hu) hp

def inner (m D p : ℕ) : Finset ℕ :=
  (Icc 1 (D / p)).filter fun k => Nat.Coprime k (2 * m * p) ∧ Squarefree k

lemma inner_prime {m D p k : ℕ} (hu : D ≤ 78) (hp : p ∈ active m D)
    (hk : k ∈ (inner m D p).erase 1) :
    k ∈ active m D ∧ k ≠ p ∧ p * k ≤ D := by
  obtain ⟨pl, _, pp, _⟩ := active_spec.mp hp
  simp only [inner, mem_erase, mem_filter, mem_Icc, Nat.coprime_mul_iff_right] at hk
  obtain ⟨hne, ⟨kl, ku⟩, ⟨⟨h2, hm⟩, hc⟩, hs⟩ := hk
  have hkD := (Nat.le_div_iff_mul_le pp.pos).mp ku
  have hk26 : k ≤ 26 := by
    have := (Nat.mul_le_mul_left k pl).trans (hkD.trans hu)
    omega
  have h9 : ¬ 9 ∣ k := fun h => by
    have t := hs 3 h
    norm_num [Nat.isUnit_iff] at t
  have h25 : ¬ 25 ∣ k := fun h => by
    have t := hs 5 h
    norm_num [Nat.isUnit_iff] at t
  have tab : ∀ i : Fin 27, 1 ≤ i.val → i.val ≠ 1 → Nat.Coprime i.val 2 →
      ¬ 9 ∣ i.val → ¬ 25 ∣ i.val → i.val.Prime ∨ i.val = 15 ∨ i.val = 21 := by
    decide +kernel
  have hprime : k.Prime := by
    have options : k.Prime ∨ k = 15 ∨ k = 21 := tab ⟨k, by omega⟩ kl hne h2 h9 h25
    rcases options with h | h | h
    · exact h
    · subst k
      have pu : p ≤ 5 := by omega
      have pt : p = 3 ∨ p = 4 ∨ p = 5 := by omega
      rcases pt with rfl | rfl | rfl
      · exact absurd hc (by decide)
      · exact absurd pp (by decide)
      · exact absurd hc (by decide)
    · subst k
      have : p = 3 := by omega
      subst p
      exact absurd hc (by decide)
  have hkp := hprime.coprime_iff_not_dvd.mp hc
  have hkt := hprime.coprime_iff_not_dvd.mp h2
  have hne2 : k ≠ 2 := by rintro rfl; exact hkt (dvd_refl 2)
  have hle : k ≤ D := by
    have := Nat.mul_le_mul_left k (show 1 ≤ p by omega)
    omega
  exact ⟨active_spec.mpr ⟨by omega, hle, hprime, hprime.coprime_iff_not_dvd.mp hm⟩,
    by rintro rfl; exact hkp (dvd_refl _), by rwa [mul_comm]⟩

def term (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ)

lemma term_one : term 1 = 1 := by
  have h : ArithmeticFunction.cardFactors 1 = 0 := by decide +kernel
  simp [term, h]

lemma term_prime {k : ℕ} (hp : k.Prime) (hl : 3 ≤ k) (hu : k ≤ 26) :
    term k = -(1 / den k) := by
  have tab : ∀ i : Fin 27, 3 ≤ i.val → i.val.Prime →
      ArithmeticFunction.cardFactors i.val = 1 := by decide +kernel
  have h : ArithmeticFunction.cardFactors k = 1 := tab ⟨k, by omega⟩ hl hp
  simp only [term, h, pow_one, Nat.totient_prime hp, den, neg_div]

def directed (H p q : ℕ) : ℝ :=
  if q ≠ p ∧ p * q ≤ H then base p / den q else 0

lemma base_nonneg {p : ℕ} (hp : p ∈ pool) : 0 ≤ base p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (in_pool hp).2.2.1.one_lt.le)) (den_pos hp).le

lemma row_bound {m D H p : ℕ} (hd : D ≤ H) (hu : H ≤ 78) (hp : p ∈ active m D) :
    base p - ∑ q ∈ active m D, directed H p q ≤ base p * ∑ k ∈ inner m D p, term k := by
  have pp := active_pool (hd.trans hu) hp
  have h1 : 1 ∈ inner m D p := by
    have ht := active_spec.mp hp
    have : 1 ≤ D / p := (Nat.le_div_iff_mul_le ht.2.2.1.pos).mpr (by simpa using ht.2.1)
    simp [inner, this]
  have hsub : (inner m D p).erase 1 ⊆ active m D :=
    fun _ h => (inner_prime (hd.trans hu) hp h).1
  have hsum : (∑ q ∈ (inner m D p).erase 1, directed H p q) ≤
      ∑ q ∈ active m D, directed H p q := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
    unfold directed
    split
    · exact div_nonneg (base_nonneg pp) (den_pos (active_pool (hd.trans hu) hq)).le
    · exact le_rfl
  refine (sub_le_sub le_rfl hsum).trans ?_
  rw [← add_sum_erase _ term h1, term_one, mul_add, mul_one, sub_eq_add_neg,
    ← sum_neg_distrib, mul_sum]
  refine le_of_eq (congrArg (fun x : ℝ => base p + x) (sum_congr rfl ?_))
  intro q hq
  obtain ⟨hqa, hne, hmul⟩ := inner_prime (hd.trans hu) hp hq
  obtain ⟨ql, _, qp, _⟩ := active_spec.mp hqa
  have qu : q ≤ 26 := by
    have := (Nat.mul_le_mul_right q (in_pool pp).1).trans (hmul.trans (hd.trans hu))
    omega
  rw [directed, if_pos (And.intro hne (hmul.trans hd)), term_prime qp ql qu, mul_neg, mul_one_div]

-- Put both orders of a pair in the row of its larger prime.
def leftPart (H p q : ℕ) : ℝ :=
  if q < p ∧ p * q ≤ H then base p / den q else 0

def rightPart (H p q : ℕ) : ℝ :=
  if q < p ∧ p * q ≤ H then base q / den p else 0

def charge (H p q : ℕ) : ℝ :=
  if q < p ∧ p * q ≤ H then pair p q else 0

lemma direct_split (H p q : ℕ) :
    directed H p q = leftPart H p q + rightPart H q p := by
  unfold directed leftPart rightPart
  rw [Nat.mul_comm q p]
  by_cases h : p * q ≤ H
  · rcases lt_trichotomy q p with hl | he | hg
    · simp [h, hl, hl.ne, not_lt.mpr hl.le]
    · subst q
      simp
    · simp [h, hg, hg.ne', not_lt.mpr hg.le]
  · simp [h]

lemma charge_split (H p q : ℕ) :
    charge H p q = leftPart H p q + rightPart H p q := by
  unfold charge leftPart rightPart
  split
  · unfold pair base
    by_cases hp : den p = 0
    · simp [hp]
    by_cases hq : den q = 0
    · simp [hq]
    field_simp
  · simp

lemma regroup (A : Finset ℕ) (H : ℕ) :
    (∑ p ∈ A, ∑ q ∈ A, directed H p q) = ∑ p ∈ A, ∑ q ∈ A, charge H p q := by
  simp only [direct_split, charge_split, sum_add_distrib]
  exact congrArg (fun x => (∑ p ∈ A, ∑ q ∈ A, leftPart H p q) + x)
    (show (∑ p ∈ A, ∑ q ∈ A, rightPart H q p) =
      ∑ q ∈ A, ∑ p ∈ A, rightPart H q p by rw [sum_comm])

def mask (a b c d : Bool) (p : ℕ) : Bool :=
  if p = 3 then a else if p = 5 then b else if p = 7 then c else d

def bits (m : ℕ) : ℕ → Bool :=
  mask (decide (¬ 3 ∣ m)) (decide (¬ 5 ∣ m)) (decide (¬ 7 ∣ m)) (decide (¬ 11 ∣ m))

lemma bits_spec {m p : ℕ} (hp : p ∈ small) : bits m p = true ↔ ¬ p ∣ m := by
  have t : ∀ n ∈ small, n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 := by decide +kernel
  rcases t p hp with rfl | rfl | rfl | rfl <;> simp [bits, mask]

lemma small_charge {m D H : ℕ} (hl : 58 ≤ D) (hu : H ≤ 78) (p : ℕ) :
    (∑ q ∈ active m D, charge H p q) =
      ∑ q ∈ small, if bits m q = true then charge H p q else 0 := by
  rw [← sum_filter]
  symm
  refine sum_subset ?_ ?_
  · intro q h
    obtain ⟨hq, hb⟩ := mem_filter.mp h
    obtain ⟨hq', l⟩ := small_spec.mp hq
    have ht := in_pool hq'
    exact active_spec.mpr ⟨ht.1, by omega, ht.2.2.1, (bits_spec hq).mp hb⟩
  · intro q hq hn
    unfold charge
    refine if_neg fun h => hn ?_
    have hle : q ≤ 11 := by
      by_contra! hbig
      have := (Nat.mul_le_mul (show 12 ≤ p by omega) (show 12 ≤ q by omega)).trans
        (h.2.trans hu)
      omega
    obtain ⟨l, _, hpr, hnd⟩ := active_spec.mp hq
    have hs := small_spec.mpr ⟨mem_pool l (by omega) hpr, hle⟩
    exact mem_filter.mpr ⟨hs, (bits_spec hs).mpr hnd⟩

def fee (b : ℕ → Bool) (H p q : ℕ) : ℤ :=
  if b q = true then
    if q < p ∧ p * q ≤ H then (cost p q : ℤ) else 0
  else 0

def weight (b : ℕ → Bool) (H p : ℕ) : ℤ :=
  (credit p : ℤ) - ∑ q ∈ small, fee b H p q

lemma weight_le {m D H p : ℕ} (hl : 58 ≤ D) (hu : H ≤ 78) (hp : p ∈ pool) :
    (weight (bits m) H p : ℝ) ≤
      10000 * (base p - ∑ q ∈ active m D, charge H p q) := by
  rw [small_charge hl hu, mul_sub, mul_sum]
  unfold weight
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_sum]
  refine sub_le_sub (credit_le hp) (sum_le_sum fun q hq => ?_)
  unfold fee charge
  split
  · split
    · rw [Int.cast_natCast]
      exact cost_ge hp (small_spec.mp hq).1
    · simp
  · simp

lemma total_bound {m D H : ℕ} (hl : 58 ≤ D) (hd : D ≤ H) (hu : H ≤ 78) :
    ((∑ p ∈ active m D, weight (bits m) H p : ℤ) : ℝ) ≤
      10000 * ∑ p ∈ active m D, base p * ∑ k ∈ inner m D p, term k := by
  rw [Int.cast_sum]
  calc
    _ ≤ ∑ p ∈ active m D, 10000 * (base p - ∑ q ∈ active m D, charge H p q) :=
      sum_le_sum fun _ hp => weight_le hl hu (active_pool (hd.trans hu) hp)
    _ = 10000 * ∑ p ∈ active m D, (base p - ∑ q ∈ active m D, directed H p q) := by
      rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, regroup]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun _ hp => row_bound hd hu hp)
      (by norm_num)

-- Bound the number of missing large primes by multiplying distinct divisors.
def missing (m : ℕ) := pool.filter fun p => 11 < p ∧ p ∣ m

lemma missing_info {p m : ℕ} (h : p ∈ missing m) :
    13 ≤ p ∧ (p ≤ 13 ∨ 17 ≤ p) ∧ p.Prime ∧ p ∣ m := by
  obtain ⟨hp, hl, hd⟩ := mem_filter.mp h
  obtain ⟨_, _, hpr, hs, ht⟩ := in_pool hp
  exact ⟨hs.resolve_left (not_le.mpr hl), ht, hpr, hd⟩

lemma take_min {s : Finset ℕ} {k : ℕ} (h : k < s.card) :
    ∃ a ∈ s, ∃ t : Finset ℕ, t ⊆ s ∧ k ≤ t.card ∧ ∀ b ∈ t, a < b := by
  have hn : s.Nonempty := card_pos.mp (by omega)
  have ha := min'_mem s hn
  refine ⟨s.min' hn, ha, s.erase (s.min' hn), erase_subset _ _, ?_, ?_⟩
  · rw [card_erase_of_mem ha]
    omega
  · intro b hb
    obtain ⟨hne, hm⟩ := mem_erase.mp hb
    exact lt_of_le_of_ne (min'_le s b hm) (Ne.symm hne)

lemma cop_lt {a b : ℕ} (ha : 0 < a) (hb : b.Prime) (h : a < b) : Nat.Coprime a b :=
  (hb.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr h) (Nat.le_of_dvd ha hd))).symm

lemma missing_three {m : ℕ} (hm : 0 < m) (hu : m ≤ 52000) : (missing m).card ≤ 3 := by
  by_contra! h
  obtain ⟨a, ha, s, hs, hs3, has⟩ := take_min h
  obtain ⟨b, hb, t, ht, ht2, hbt⟩ := take_min (show 2 < s.card from hs3)
  obtain ⟨c, hc, u, hu', hu1, hcu⟩ := take_min (show 1 < t.card from ht2)
  obtain ⟨d, hd⟩ := card_pos.mp hu1
  have hab := has b hb
  have hbc := hbt c hc
  have hcd := hcu d hd
  obtain ⟨la, _, _, da⟩ := missing_info ha
  obtain ⟨lb, gb, pb, db⟩ := missing_info (hs hb)
  obtain ⟨lc, _, pc, dc⟩ := missing_info (hs (ht hc))
  obtain ⟨_, _, pd, dd⟩ := missing_info (hs (ht (hu' hd)))
  have cab := cop_lt (by omega) pb hab
  have cac := cop_lt (by omega) pc (hab.trans hbc)
  have cbc := cop_lt (by omega) pc hbc
  have cad := cop_lt (by omega) pd (hab.trans (hbc.trans hcd))
  have cbd := cop_lt (by omega) pd (hbc.trans hcd)
  have ccd := cop_lt (by omega) pd hcd
  have cabc : Nat.Coprime (a * b) c := Nat.coprime_mul_iff_left.mpr ⟨cac, cbc⟩
  have cabcd : Nat.Coprime (a * b * c) d :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨cad, cbd⟩, ccd⟩
  have hdvd := cabcd.mul_dvd_of_dvd_of_dvd
    (cabc.mul_dvd_of_dvd_of_dvd (cab.mul_dvd_of_dvd_of_dvd da db) dc) dd
  have low : 13 * 17 * 17 * 17 ≤ a * b * c * d :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul la (by omega)) (by omega)) (by omega)
  have := low.trans ((Nat.le_of_dvd hm hdvd).trans hu)
  omega

lemma missing_one {m : ℕ} (hm : 0 < m) (hu : m ≤ 52000)
    (h5 : 5 ∣ m) (h7 : 7 ∣ m) (h11 : 11 ∣ m) : (missing m).card ≤ 1 := by
  by_contra! h
  obtain ⟨a, ha, s, hs, hs1, has⟩ := take_min h
  obtain ⟨b, hb⟩ := card_pos.mp hs1
  have hab := has b hb
  obtain ⟨la, _, pa, da⟩ := missing_info ha
  obtain ⟨lb, _, pb, db⟩ := missing_info (hs hb)
  have hc : ∀ p : ℕ, 13 ≤ p → p.Prime → Nat.Coprime (5 * 7 * 11) p := by
    intro p lp pp
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨⟨cop_lt (by decide) pp (by omega), cop_lt (by decide) pp (by omega)⟩,
      cop_lt (by decide) pp (by omega)⟩
  have hdvd : 5 * 7 * 11 ∣ m :=
    (show Nat.Coprime (5 * 7) 11 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd h5 h7) h11
  have cp : Nat.Coprime (5 * 7 * 11 * a) b :=
    Nat.coprime_mul_iff_left.mpr ⟨hc b lb pb, cop_lt (by omega) pb hab⟩
  have hh := cp.mul_dvd_of_dvd_of_dvd ((hc a la pa).mul_dvd_of_dvd_of_dvd hdvd da) db
  have low : 5 * 7 * 11 * 13 * 13 ≤ 5 * 7 * 11 * a * b :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ la) lb
  have := low.trans ((Nat.le_of_dvd hm hh).trans hu)
  omega

def allowance (b : ℕ → Bool) : ℕ :=
  if b 5 = false ∧ b 7 = false ∧ b 11 = false then 1 else 3

lemma missing_bound {m : ℕ} (hm : 0 < m) (hu : m ≤ 52000) :
    (missing m).card ≤ allowance (bits m) := by
  unfold allowance
  split
  · rename_i h
    simp [bits, mask] at h
    exact missing_one hm hu h.1 h.2.1 h.2.2
  · exact missing_three hm hu

-- Each omitted large prime can cost at most T after capping its weight.
def capped (b : ℕ → Bool) (L H : ℕ) (T : ℤ) (p : ℕ) : ℤ :=
  if p ≤ L then
    if p ≤ 11 then
      if b p = true then weight b H p else 0
    else min (weight b H p) T
  else 0

lemma high_weight {p H : ℕ} (b : ℕ → Bool) (hp : 58 < p) (hu : H ≤ 78) :
    0 ≤ weight b H p := by
  have hz : ∑ q ∈ small, fee b H p q = 0 := by
    refine sum_eq_zero fun q hq => ?_
    have h3 := (in_pool (small_spec.mp hq).1).1
    have hmul := Nat.mul_le_mul_left p h3
    have h : ¬ (q < p ∧ p * q ≤ H) := by omega
    unfold fee
    rw [if_neg h, ite_self]
  rw [weight, hz, sub_zero]
  exact Int.natCast_nonneg _

lemma capped_le {m p L D H : ℕ} {T : ℤ} (hp : p ∈ pool)
    (hl : 58 ≤ L) (hd : L ≤ D) (hu : H ≤ 78) (ht : 0 ≤ T) :
    capped (bits m) L H T p ≤
      (if p ∈ active m D then weight (bits m) H p else 0) +
      (if 11 < p ∧ p ∣ m then T else 0) := by
  have hiff : p ∈ active m D ↔ p ≤ D ∧ ¬ p ∣ m := by
    have h := in_pool hp
    simp only [active_spec, h.1, h.2.2.1, true_and]
  unfold capped
  by_cases hpl : p ≤ L
  · rw [if_pos hpl]
    have he : p ∈ active m D ↔ ¬ p ∣ m := by simp [hiff, hpl.trans hd]
    by_cases hps : p ≤ 11
    · have hs := small_spec.mpr ⟨hp, hps⟩
      simp only [if_pos hps, bits_spec hs, he, not_lt.mpr hps, false_and, if_false,
        add_zero, le_refl]
    · rw [if_neg hps]
      by_cases hpm : p ∣ m
      · rw [if_neg (fun ha => he.mp ha hpm), if_pos (And.intro (lt_of_not_ge hps) hpm), zero_add]
        exact min_le_right _ _
      · rw [if_pos (he.mpr hpm), if_neg (fun h : 11 < p ∧ p ∣ m => hpm h.2), add_zero]
        exact min_le_left _ _
  · rw [if_neg hpl]
    apply add_nonneg
    · split
      · exact high_weight _ (by omega) hu
      · exact le_rfl
    · split
      · exact ht
      · exact le_rfl

lemma capped_sum {m L D H : ℕ} {T : ℤ} (hm : 0 < m) (hm' : m ≤ 52000)
    (hl : 58 ≤ L) (hd : L ≤ D) (dh : D ≤ H) (hu : H ≤ 78) (ht : 0 ≤ T) :
    (∑ p ∈ pool, capped (bits m) L H T p) ≤
      (∑ p ∈ active m D, weight (bits m) H p) + (allowance (bits m) : ℤ) * T := by
  have he : pool.filter (fun p => p ∈ active m D) = active m D := by
    ext p
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨active_pool (dh.trans hu) h, h⟩⟩
  calc
    _ ≤ ∑ p ∈ pool, ((if p ∈ active m D then weight (bits m) H p else 0) +
        (if 11 < p ∧ p ∣ m then T else 0)) :=
      sum_le_sum fun p hp => capped_le hp hl hd hu ht
    _ = (∑ p ∈ active m D, weight (bits m) H p) + ((missing m).card : ℤ) * T := by
      unfold missing
      rw [sum_add_distrib, ← sum_filter, he, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast missing_bound hm hm') ht)

def checkBound (b : ℕ → Bool) (L H : ℕ) (T : ℤ) : Prop :=
  10000 + (allowance b : ℤ) * T < ∑ p ∈ pool, capped b L H T p

-- Separate the two ranges and split the four Boolean coordinates evenly.
lemma check58_false (b c d : Bool) :
    checkBound (mask false b c d) 58 64 1300 := by
  unfold checkBound
  cases b <;> cases c <;> cases d <;> decide +kernel

lemma check58_true (b c d : Bool) :
    checkBound (mask true b c d) 58 64 1300 := by
  unfold checkBound
  cases b <;> cases c <;> cases d <;> decide +kernel

lemma check65_false (b c d : Bool) :
    checkBound (mask false b c d) 65 78 1000 := by
  unfold checkBound
  cases b <;> cases c <;> cases d <;> decide +kernel

lemma check65_true (b c d : Bool) :
    checkBound (mask true b c d) 65 78 1000 := by
  unfold checkBound
  cases b <;> cases c <;> cases d <;> decide +kernel

lemma checked (m : ℕ) :
    checkBound (bits m) 58 64 1300 ∧ checkBound (bits m) 65 78 1000 := by
  unfold bits
  cases decide (¬ 3 ∣ m)
  · exact ⟨check58_false _ _ _, check65_false _ _ _⟩
  · exact ⟨check58_true _ _ _, check65_true _ _ _⟩

lemma conclude {m D L H : ℕ} {T : ℤ} (hm : 0 < m) (hm' : m ≤ 52000)
    (hl : 58 ≤ L) (hd : L ≤ D) (dh : D ≤ H) (hu : H ≤ 78) (ht : 0 ≤ T)
    (cert : checkBound (bits m) L H T) :
    (1 : ℝ) < ∑ p ∈ active m D, base p * ∑ k ∈ inner m D p, term k := by
  have hi : (10000 : ℤ) < ∑ p ∈ active m D, weight (bits m) H p := by
    have h := capped_sum hm hm' hl hd dh hu ht
    unfold checkBound at cert
    omega
  have hr : (10000 : ℝ) < ((∑ p ∈ active m D, weight (bits m) H p : ℤ) : ℝ) := by
    exact_mod_cast hi
  have h := hr.trans_le (total_bound (hl.trans hd) dh hu)
  linarith only [h]

lemma cutoff {n : ℕ} (hl : 52000 < n) (hu : n ≤ 104000) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 78 := by
  have h15 : 15 ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have h : n < 79 * 79 * Nat.sqrt (Nat.sqrt n) := by
    by_cases h16 : 65536 ≤ n
    · have h16' : 16 ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr h16)
      by_cases h17 : 83521 ≤ n
      · have h17' : 17 ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr h17)
        omega
      · omega
    · omega
  have hv := (Nat.div_lt_iff_lt_mul (show 0 < Nat.sqrt (Nat.sqrt n) by omega)).mpr h
  by_contra! hn
  have h79 : 79 ≤ Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) := hn
  exact (not_le.mpr hv) (Nat.le_sqrt.mp h79)

end Goldbach52000
end

open Goldbach52000 in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  let D := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
  change 58 ≤ D → (1 : ℝ) <
    ∑ p ∈ active m D, base p * ∑ k ∈ Goldbach52000.inner m D p, Goldbach52000.term k
  intro h58
  have h78 : D ≤ 78 := cutoff (by omega : 52000 < 2 * m) (by omega)
  by_cases h : D ≤ 64
  · exact conclude (T := 1300) (by omega) hhi le_rfl h58 h (by decide) (by decide) (checked m).1
  · exact conclude (L := 65) (T := 1000) (by omega) hhi (by decide) (by omega) h78
      le_rfl (by decide) (checked m).2
