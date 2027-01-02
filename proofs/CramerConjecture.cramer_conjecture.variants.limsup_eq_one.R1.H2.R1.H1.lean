import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H2_R1

-- Credit: @Qwert-ly

open Finset Filter Real
noncomputable section

namespace CramerSieve

def den (q : ℕ) : ℝ := (q.totient : ℝ) / q

lemma den_pos {q : ℕ} (hq : 0 < q) : 0 < den q :=
  div_pos (by exact_mod_cast Nat.totient_pos.mpr hq) (by exact_mod_cast hq)

lemma den_le (q : ℕ) : den q ≤ 1 := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp [den]
  exact (div_le_iff₀ (by positivity : 0 < (q : ℝ))).mpr (by
    rw [one_mul]
    exact_mod_cast Nat.totient_le q)

lemma den_mul {p q : ℕ} (h : p.Coprime q) : den (p * q) = den p * den q := by
  unfold den
  rw [Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

lemma den_prime {p : ℕ} (hp : p.Prime) : den p = 1 - (p : ℝ)⁻¹ := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [den, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [sub_div, div_self h.ne', one_div]

def leftSet (q a : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter fun j => q.Coprime (a + j + 1)

def score (q : ℕ) (s : Finset ℕ) : ℝ :=
  (∑ a ∈ range q, if (leftSet q a s).card = 0 then (1 : ℝ) else 0) / q

lemma score_nn (q : ℕ) (s : Finset ℕ) : 0 ≤ score q s :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

lemma crt_left {p q a b d : ℕ} (h : d ≡ a [MOD p]) (k : d ≡ b [MOD q])
    (s : Finset ℕ) : leftSet (p * q) d s = leftSet q b (leftSet p a s) := by
  have aux {m x : ℕ} (e : d ≡ x [MOD m]) (j : ℕ) :
      m.Coprime (d + j + 1) ↔ m.Coprime (x + j + 1) := by
    simp only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm m (d + j + 1),
      Nat.gcd_comm m (x + j + 1),
      ((e.add_right j).add_right 1).gcd_eq]
  ext j
  simp only [leftSet, mem_filter, Nat.coprime_mul_iff_left, aux h, aux k, and_assoc]

lemma score_mul {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (s : Finset ℕ) :
    score (p * q) s = (∑ a ∈ range p, score q (leftSet p a s)) / p := by
  unfold score
  rw [← sum_div, div_div]
  have eq :
      (∑ d ∈ range (p * q), if (leftSet (p * q) d s).card = 0 then (1 : ℝ) else 0) =
      ∑ a ∈ range p, ∑ b ∈ range q,
        if (leftSet q b (leftSet p a s)).card = 0 then (1 : ℝ) else 0 := by
    rw [← sum_product']
    refine sum_bij (fun d _ => (d % p, d % q)) ?_ ?_ ?_ ?_
    · intro d _
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt d hp), mem_range.mpr (Nat.mod_lt d hq)⟩
    · intro d hd e he hh
      have h := Nat.mod_lcm (show d ≡ e [MOD p] from congrArg Prod.fst hh)
        (show d ≡ e [MOD q] from congrArg Prod.snd hh)
      rw [hc.lcm_eq_mul, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hd),
        Nat.mod_eq_of_lt (mem_range.mp he)] at h
      exact h
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      refine ⟨_, mem_range.mpr (Nat.chineseRemainder_lt_mul hc a b hp.ne' hq.ne'), ?_⟩
      have h := (Nat.chineseRemainder hc a b).property
      unfold Nat.ModEq at h
      exact Prod.ext (h.1.trans (Nat.mod_eq_of_lt (mem_range.mp ha)))
        (h.2.trans (Nat.mod_eq_of_lt (mem_range.mp hb)))
    · intro d _
      rw [crt_left (Nat.mod_modEq d p).symm (Nat.mod_modEq d q).symm]
  rw [eq, Nat.cast_mul, mul_comm (p : ℝ)]

lemma mean_left (q : ℕ) (s : Finset ℕ) :
    (∑ a ∈ range q, ((leftSet q a s).card : ℝ)) = s.card * (q.totient : ℝ) := by
  simp only [leftSet, natCast_card_filter]
  rw [sum_comm]
  have aux (j : ℕ) :
      (∑ a ∈ range q, if q.Coprime (a + j + 1) then (1 : ℝ) else 0) = q.totient := by
    simp_rw [Nat.add_assoc]
    rw [range_eq_Ico, sum_Ico_add' (fun i => if q.Coprime i then (1 : ℝ) else 0),
      zero_add, Nat.add_comm q, sum_boole, Nat.filter_coprime_Ico_eq_totient]
  simp only [aux, sum_const, nsmul_eq_mul]

lemma bias {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (s : Finset ℕ) (a : ℕ) :
    score q (leftSet p a s) / p ≤ score (p * q) s := by
  rw [score_mul hp hq hc]
  have e : leftSet p a s = leftSet p (a % p) s := by
    ext j
    simp only [leftSet, mem_filter, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm p (a + j + 1),
      Nat.gcd_comm p (a % p + j + 1),
      (((Nat.mod_modEq a p).add_right j).add_right 1).gcd_eq]
  rw [e]
  exact div_le_div_of_nonneg_right
    (single_le_sum (f := fun b => score q (leftSet p b s)) (fun _ _ => score_nn _ _)
      (mem_range.mpr (Nat.mod_lt a hp))) (by positivity)

-- A second order lower estimate for the occupancy recurrence.
def slope (n : ℕ) (t : ℝ) : ℝ := n * t ^ (n - 1)

def pairs (n : ℕ) (t : ℝ) : ℝ := n * ((n : ℝ) - 1) / 2 * t ^ (n - 2)

lemma pairs_nn (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pairs n t := by
  rcases n.eq_zero_or_pos with e | h
  · simp [e, pairs]
  have h1 : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast h)
  unfold pairs
  positivity

lemma slope_succ (n : ℕ) (t : ℝ) :
    slope (n + 1) t = t ^ n + t * slope n t := by
  cases n <;> simp [slope, pow_succ]
  ring

lemma pairs_succ (n : ℕ) (t : ℝ) :
    pairs (n + 1) t = slope n t + t * pairs n t := by
  match n with
  | 0 => norm_num [pairs, slope]
  | 1 => norm_num [pairs, slope]
  | n + 2 =>
    change pairs (n + 3) t = slope (n + 2) t + t * pairs (n + 2) t
    unfold pairs slope
    rw [show n + 3 - 2 = n + 1 by omega,
      show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

lemma slope_bound (n : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    t ^ n + v * slope n t ≤ (t + v) ^ n ∧
    (t + v) ^ n ≤ t ^ n + v * slope n (t + v) := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    have h := pow_le_pow_left₀ ht (le_add_of_nonneg_right hv) n
    rw [slope_succ, slope_succ, pow_succ, pow_succ]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ih.1 ht, mul_le_mul_of_nonneg_left h hv]
    · linarith only [mul_le_mul_of_nonneg_left ih.2 (add_nonneg ht hv),
        mul_le_mul_of_nonneg_left h hv]

lemma quadratic_bound (n : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    (t + v) ^ n ≤ t ^ n + v * slope n t + v ^ 2 * pairs n (t + v) := by
  induction n with
  | zero => simp [pairs, slope]
  | succ n ih =>
    rw [slope_succ, pairs_succ, pow_succ, pow_succ]
    have he := pairs_nn n (add_nonneg ht hv)
    linarith only [mul_le_mul_of_nonneg_left ih ht,
      mul_le_mul_of_nonneg_left (slope_bound n ht hv).2 hv,
      mul_nonneg (pow_nonneg hv 3) he]

lemma pairs_step (n : ℕ) {t r : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hr : 0 ≤ r) :
    pairs n t + n * r * (pairs (n - 1) t - pairs n t) ≤ pairs n (t + r * (1 - t)) := by
  match n with
  | 0 => norm_num [pairs]
  | 1 => norm_num [pairs]
  | 2 =>
    norm_num [pairs]
    linarith
  | k + 3 =>
    have h := (slope_bound (k + 1) ht (mul_nonneg hr (sub_nonneg.mpr hu))).1
    rw [slope, Nat.add_sub_cancel] at h
    push_cast at h
    have h' := mul_le_mul_of_nonneg_left h
      (show 0 ≤ ((k : ℝ) + 3) * (k + 2) / 2 by positivity)
    change pairs (k + 3) t + (↑(k + 3) : ℝ) * r * (pairs (k + 2) t - pairs (k + 3) t)
      ≤ pairs (k + 3) (t + r * (1 - t))
    unfold pairs
    rw [show k + 3 - 2 = k + 1 by omega, Nat.add_sub_cancel]
    push_cast
    simp only [pow_succ t] at h' ⊢
    linarith only [h', show 0 ≤ ((k : ℝ) + 3) * (k + 2) * r * t ^ k * t by positivity]

def approx (t e : ℝ) (n : ℕ) : ℝ := t ^ n - e * pairs n t

lemma approx_step (n : ℕ) {t e r : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : 0 ≤ e) (hr : 0 ≤ r) :
    approx (t + r * (1 - t)) (e + r ^ 2) n ≤
      approx t e n + n * r * (approx t e (n - 1) - approx t e n) := by
  have hv := mul_nonneg hr (sub_nonneg.mpr hu)
  have h := quadratic_bound n ht hv
  have h' := mul_le_mul_of_nonneg_left (pairs_step n ht hu hr) he
  have hq := pairs_nn n (add_nonneg ht hv)
  have hle : (r * (1 - t)) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ hv (mul_le_of_le_one_right hr (sub_le_self 1 ht)) _
  have eq : r * (1 - t) * slope n t = n * r * (t ^ (n - 1) - t ^ n) := by
    cases n <;> simp [slope, pow_succ]
    ring
  rw [eq] at h
  unfold approx
  linarith only [h, h', mul_le_mul_of_nonneg_right hle hq]

lemma left_size {p w : ℕ} (hp : p.Prime) (hw : w ≤ p)
    {s : Finset ℕ} (hs : s ⊆ range w) (a : ℕ) :
    (leftSet p a s).card = s.card ∨ (leftSet p a s).card = s.card - 1 := by
  let b := s.filter fun j => ¬p.Coprime (a + j + 1)
  have hb : b.card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨hj, h⟩ := mem_filter.mp hj
    obtain ⟨hk, g⟩ := mem_filter.mp hk
    have m := (Nat.modEq_zero_iff_dvd.mpr (hp.dvd_iff_not_coprime.mpr h)).trans
      (Nat.modEq_zero_iff_dvd.mpr (hp.dvd_iff_not_coprime.mpr g)).symm
    have e := (m.add_right_cancel' 1).add_left_cancel' a
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ((mem_range.mp (hs hj)).trans_le hw),
      Nat.mod_eq_of_lt ((mem_range.mp (hs hk)).trans_le hw)] at e
  have h : (leftSet p a s).card + b.card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun j => p.Coprime (a + j + 1))
  omega

lemma row_mean {p w : ℕ} (hp : p.Prime) (hw : w ≤ p)
    {s : Finset ℕ} (hs : s ⊆ range w) (f : ℕ → ℝ) :
    (∑ a ∈ range p, f (leftSet p a s).card) / p =
      f s.card + s.card * (p : ℝ)⁻¹ * (f (s.card - 1) - f s.card) := by
  have h (a : ℕ) : f (leftSet p a s).card = f s.card +
      ((s.card : ℝ) - (leftSet p a s).card) * (f (s.card - 1) - f s.card) := by
    rcases left_size hp hw hs a with e | e
    · rw [e]; ring
    · rw [e]
      rcases s.card.eq_zero_or_pos with z | z
      · rw [z]; norm_num
      rw [Nat.cast_sub z, Nat.cast_one]
      ring
  simp_rw [h]
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, mean_left, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one, sum_const, sum_const, card_range,
    nsmul_eq_mul, nsmul_eq_mul]
  have hpos := hp.pos
  field_simp
  ring

def block (a b : ℕ) : ℕ := ∏ p ∈ Nat.primesLE b \ Nat.primesLE a, p

lemma block_pos (a b : ℕ) : 0 < block a b :=
  prod_pos fun _ h => (Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1).pos

lemma block_mul {a b : ℕ} (h : a ≤ b) :
    primorial a * block a b = primorial b := by
  rw [mul_comm]
  exact prod_sdiff (f := id) (Nat.primesLE_mono h)

lemma block_cop (a b : ℕ) : (primorial a).Coprime (block a b) := by
  rw [block, Nat.coprime_prod_right_iff]
  intro p hp
  obtain ⟨h, k⟩ := mem_sdiff.mp hp
  have h' := Nat.prime_of_mem_primesLE h
  exact (h'.coprime_iff_not_dvd.mpr fun d =>
    k (Nat.mem_primesLE.mpr ⟨h'.dvd_primorial_iff.mp d, h'⟩)).symm

lemma block_step {a b : ℕ} (hab : a ≤ b) :
    block a (b + 1) = if (b + 1).Prime then (b + 1) * block a b else block a b := by
  unfold block
  rw [Nat.primesLE_succ]
  split
  · have h : b + 1 ∉ Nat.primesLE a :=
      fun m => Nat.notMem_primesLE b (Nat.primesLE_mono hab m)
    rw [insert_sdiff_of_notMem _ h, prod_insert (fun m => Nat.notMem_primesLE b (mem_sdiff.mp m).1)]
  · rfl

lemma occ {w T z : ℕ} (hw : w ≤ T) (hT : 0 < T) (hz : T ≤ z)
    {s : Finset ℕ} (hs : s ⊆ range w) :
    approx (1 - den (block T z)) ((T : ℝ)⁻¹ - (z : ℝ)⁻¹) s.card ≤ score (block T z) s := by
  induction z, hz using Nat.le_induction generalizing s with
  | base =>
    have h : block T T = 1 := by simp [block]
    rw [h, sub_self]
    by_cases e : s.card = 0
    · simp [approx, den, score, leftSet, card_eq_zero.mp e]
    · have hn : s ≠ ∅ := fun h => e (by simp [h])
      simp [approx, den, score, leftSet, hn, zero_pow e]
  | succ z hz ih =>
    rw [block_step hz]
    have hpos : (0 : ℝ) < z := by exact_mod_cast hT.trans_le hz
    have ht : (0 : ℝ) < T := by exact_mod_cast hT
    have hz' : (T : ℝ) ≤ z := by exact_mod_cast hz
    have he := sub_nonneg.mpr (one_div_le_one_div_of_le ht hz')
    simp only [one_div] at he
    have hq := block_pos T z
    have ht0 := sub_nonneg.mpr (den_le (block T z))
    have ht1 : 1 - den (block T z) ≤ 1 := sub_le_self _ (den_pos hq).le
    have hmono (x u v : ℝ) (hx : 0 ≤ x) (hu : u ≤ v) :
        approx x v s.card ≤ approx x u s.card := by
      unfold approx
      have h := pairs_nn s.card hx
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hu h) _
    split
    next hp =>
      have hc : (z + 1).Coprime (block T z) := by
        apply hp.coprime_iff_not_dvd.mpr
        intro h
        apply Nat.not_succ_le_self z
        apply hp.dvd_primorial_iff.mp
        rw [← block_mul hz]
        exact dvd_mul_of_dvd_right h _
      rw [score_mul hp.pos hq hc, den_mul hc, den_prime hp]
      let t := 1 - den (block T z)
      let e := (T : ℝ)⁻¹ - (z : ℝ)⁻¹
      let r := ((↑(z + 1) : ℝ))⁻¹
      have hh : 1 - (1 - r) * den (block T z) = t + r * (1 - t) := by
        dsimp [t]; ring
      have hle : e + r ^ 2 ≤ (T : ℝ)⁻¹ - ((↑(z + 1) : ℝ))⁻¹ := by
        have he' : r ^ 2 + r ≤ (z : ℝ)⁻¹ := by
          unfold r
          push_cast
          field_simp
          linarith
        unfold e
        linarith only [he']
      rw [hh]
      have hr : 0 ≤ r := by unfold r; positivity
      refine (hmono _ _ _ (add_nonneg ht0 (mul_nonneg hr (sub_nonneg.mpr ht1)))
        hle).trans ((approx_step s.card ht0 ht1 he hr).trans ?_)
      rw [← row_mean hp (hw.trans (hz.trans (Nat.le_succ z))) hs (approx t e)]
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun a _ => ih (s := leftSet (z + 1) a s)
          ((filter_subset _ _).trans hs)) (by positivity)
    next =>
      refine (hmono _ _ _ ht0 ?_).trans (ih (s := s) hs)
      apply sub_le_sub_left
      simp only [← one_div]
      exact one_div_le_one_div_of_le hpos (by push_cast; linarith)

lemma occ_half {w T z : ℕ} (hw : w ≤ T) (hT : 0 < T) (hz : T ≤ z)
    (hbig : 4 * w ^ 2 ≤ T) (hb : den (block T z) ≤ 1 / 2)
    {s : Finset ℕ} (hs : s ⊆ range w) :
    (1 - den (block T z)) ^ s.card / 2 ≤ score (block T z) s := by
  refine le_trans ?_ (occ hw hT hz hs)
  let t := 1 - den (block T z)
  have ht : 1 / 2 ≤ t := by unfold t; linarith
  have hpos : 0 < t := by linarith
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : 4 * (s.card : ℝ) ^ 2 ≤ T := by
    have h : s.card ≤ w := (card_le_card hs).trans (card_range w).le
    exact_mod_cast (show 4 * s.card ^ 2 ≤ T from le_trans (by gcongr) hbig)
  change t ^ s.card / 2 ≤ approx t _ _
  unfold approx pairs
  match hn : s.card with
  | 0 => norm_num
  | 1 => norm_num; linarith
  | n + 2 =>
    rw [hn] at hc
    have h : ((T : ℝ)⁻¹ - (z : ℝ)⁻¹) *
        ((↑(n + 2) : ℝ) * ((↑(n + 2) : ℝ) - 1) / 2) ≤ t ^ 2 / 2 := by
      have h1 : 0 ≤ (↑(n + 2) : ℝ) - 1 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        _ ≤ (T : ℝ)⁻¹ * ((↑(n + 2) : ℝ) ^ 2 / 2) := by
          apply mul_le_mul (sub_le_self _ (by positivity)) _ (by positivity) (by positivity)
          nlinarith [Nat.cast_nonneg (α := ℝ) (n + 2)]
        _ ≤ 1 / 8 := by field_simp; linarith
        _ ≤ _ := by nlinarith
    rw [Nat.add_sub_cancel, pow_add]
    linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg hpos.le n)]

-- Elementary log-weighted prime estimates from the factorial.
def mass (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, log p / ((p : ℝ) - 1)

def cost (n : ℕ) : ℝ := (den (primorial n))⁻¹

lemma cost_pos (n : ℕ) : 0 < cost n := inv_pos.mpr (den_pos (primorial_pos n))

lemma prime_step {p : ℕ} (hp : p.Prime) : 0 < (p : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast hp.one_lt)

lemma mass_nn (n : ℕ) : 0 ≤ mass n :=
  sum_nonneg fun _ h => div_nonneg (log_nonneg (by exact_mod_cast
    (Nat.prime_of_mem_primesLE h).one_le)) (prime_step (Nat.prime_of_mem_primesLE h)).le

lemma updates (n : ℕ) :
    mass (n + 1) = (if (n + 1).Prime then log (n + 1 : ℕ) / ((↑(n + 1) : ℝ) - 1)
      else 0) + mass n ∧
    cost (n + 1) = (if (n + 1).Prime then (↑(n + 1) : ℝ) / ((↑(n + 1) : ℝ) - 1)
      else 1) * cost n := by
  unfold mass cost
  rw [primorial_eq_prod_primesLE, primorial_eq_prod_primesLE, Nat.primesLE_succ]
  by_cases hp : (n + 1).Prime
  · simp only [if_pos hp, sum_insert (Nat.notMem_primesLE n), prod_insert (Nat.notMem_primesLE n)]
    have h := (hp.coprime_iff_not_dvd.mpr
      (mt hp.dvd_primorial_iff.mp (Nat.not_succ_le_self n)))
    refine ⟨True.intro, ?_⟩
    change (den ((n + 1) * primorial n))⁻¹ = _ * (den (primorial n))⁻¹
    rw [den_mul h, mul_inv, den, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
      Nat.cast_one, inv_div]
  · simp [hp]

lemma factorial_sum (n : ℕ) :
    log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * log p := by
  have h : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_ne_zero _), Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2, h.1⟩,
      fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1⟩⟩
  have e := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
  rw [h] at e
  conv_lhs => rw [e, Nat.cast_prod]
  rw [log_prod]
  · simp only [Nat.cast_pow, log_pow]
  · intro p hp
    exact_mod_cast pow_ne_zero (n.factorial.factorization p) (Nat.prime_of_mem_primesLE hp).ne_zero

lemma digit_error {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / (p - 1 : ℝ) ∧
    (n : ℝ) / (p - 1 : ℝ) ≤ n.factorial.factorization p + (p.log n : ℝ) + 1 := by
  have h := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have hd := List.sum_le_card_nsmul (p.digits n) (p - 1)
    (fun d hd => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hd))
  rw [Nat.length_digits p n hp.one_lt hn.ne', smul_eq_mul] at hd
  have a : n.factorial.factorization p * (p - 1) ≤ n := by
    rw [Nat.mul_comm, h]; omega
  have b : n ≤ (n.factorial.factorization p + p.log n + 1) * (p - 1) := by
    rw [Nat.add_assoc, Nat.add_mul, Nat.mul_comm (n.factorial.factorization p)]
    omega
  rw [le_div_iff₀ (prime_step hp), div_le_iff₀ (prime_step hp),
    ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_le]
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

lemma mass_bounds {n : ℕ} (hn : 0 < n) :
    log n - 1 ≤ mass n ∧ mass n ≤ log n + 10 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h : log (n.factorial : ℝ) ≤ n * mass n ∧
      n * mass n ≤ log (n.factorial : ℝ) + Chebyshev.psi n + Chebyshev.theta n := by
    rw [factorial_sum, Chebyshev.psi_eq_sum_mul_log_prime,
      Chebyshev.theta_eq_sum_primesLE_log, mass, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    constructor
    · apply sum_le_sum
      intro p hp
      have h := Nat.prime_of_mem_primesLE hp
      have hl := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast h.one_le)
      convert! mul_le_mul_of_nonneg_right (digit_error h hn).1 hl using 1
      ring
    · apply sum_le_sum
      intro p hp
      have h := Nat.prime_of_mem_primesLE hp
      have hl := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast h.one_le)
      convert! mul_le_mul_of_nonneg_right (digit_error h hn).2 hl using 1 <;> ring
  constructor
  · apply le_of_mul_le_mul_left _ hnr
    have hlog := log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    have hpi := log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    linarith [Stirling.le_log_factorial_stirling hn.ne', h.1]
  · apply le_of_mul_le_mul_left _ hnr
    have hu := log_le_log (show 0 < (n.factorial : ℝ) by positivity)
      (show (n.factorial : ℝ) ≤ (n : ℝ) ^ n by exact_mod_cast Nat.factorial_le_pow n)
    rw [log_pow] at hu
    have h4 := log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith only [hu, h.2, Chebyshev.psi_le_const_mul_self hnr.le,
      Chebyshev.theta_le_log4_mul_x hnr.le, mul_le_mul_of_nonneg_right h4 hnr.le]

-- Truncated harmonic sums with a linear weight in the logarithm.
def smooth (y n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (· ∈ Nat.smoothNumbers (y + 1))

def wt (u d : ℝ) (m : ℕ) : ℝ := (u - d * log m) / m

def sm (y n : ℕ) (u d : ℝ) : ℝ := ∑ m ∈ smooth y n, wt u d m

lemma sm_step {y : ℕ} (hp : (y + 1).Prime) (n : ℕ) (u d : ℝ) :
    sm (y + 1) n u d = sm y n u d +
      sm (y + 1) (n / (y + 1)) (u - d * log (y + 1 : ℕ)) d / (y + 1 : ℕ) := by
  let p := y + 1
  have hsub : smooth y n ⊆ smooth p n := by
    intro m hm
    obtain ⟨a, b⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨a, Nat.smoothNumbers_mono (Nat.le_succ p) b⟩
  unfold sm
  rw [← sum_sdiff hsub, add_comm, sum_div]
  congr 1
  symm
  refine sum_bij (fun m _ => m * p) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨h, g⟩ := mem_filter.mp hm
    obtain ⟨hm, hn⟩ := mem_Icc.mp h
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos hm hp.pos, (Nat.le_div_iff_mul_le hp.pos).mp hn⟩, ?_⟩, ?_⟩
    · apply Nat.mem_smoothNumbers'.mpr
      intro q hq hq'
      rcases hq.dvd_mul.mp hq' with h | h
      · exact Nat.mem_smoothNumbers'.mp g q hq h
      · exact Nat.lt_succ_of_le (Nat.le_of_dvd hp.pos h)
    · intro h
      exact lt_irrefl p (Nat.mem_smoothNumbers'.mp (mem_filter.mp h).2 p hp (dvd_mul_left p m))
  · intro a _ b _ e
    exact Nat.eq_of_mul_eq_mul_right hp.pos e
  · intro m hm
    obtain ⟨h, g⟩ := mem_sdiff.mp hm
    obtain ⟨h, k⟩ := mem_filter.mp h
    have hd : p ∣ m := by
      by_contra hno
      apply g
      refine mem_filter.mpr ⟨h, Nat.mem_smoothNumbers'.mpr ?_⟩
      intro q hq hqm
      have e : q < p + 1 := Nat.mem_smoothNumbers'.mp k q hq hqm
      refine lt_of_le_of_ne (Nat.le_of_lt_succ e) ?_
      intro eq
      rw [eq] at hqm
      exact hno hqm
    obtain ⟨a, rfl⟩ := hd
    rw [Nat.mul_comm p a] at h k ⊢
    obtain ⟨ha, hb⟩ := mem_Icc.mp h
    have ha' : 1 ≤ a := by
      by_contra! hzero
      have e : a = 0 := by omega
      simp [e] at ha
    exact ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha',
      (Nat.le_div_iff_mul_le hp.pos).mpr hb⟩,
        Nat.mem_smoothNumbers_of_dvd k (dvd_mul_right a p)⟩, rfl⟩
  · intro m hm
    have hm' : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
    have hp' : 0 < p := hp.pos
    change wt (u - d * log p) d m / p = wt u d (m * p)
    rw [wt, wt, Nat.cast_mul, log_mul (by positivity) (by positivity), div_div]
    congr 1
    ring

lemma sm_flat {y : ℕ} (hp : ¬(y + 1).Prime) (n : ℕ) (u d : ℝ) :
    sm (y + 1) n u d = sm y n u d := by
  have e : smooth (y + 1) n = smooth y n := by
    ext m
    simp only [smooth, mem_filter, Nat.smoothNumbers_succ hp]
  rw [sm, e, sm]

lemma sm_linear (y n : ℕ) (u d : ℝ) (hd : 0 ≤ d) (hu : u ≤ d * log (n + 1 : ℕ)) :
    cost y * (u - d * mass y) ≤ sm y n u d := by
  induction y generalizing n u with
  | zero =>
    have he : cost 0 = 1 := by simp [cost, den]
    have hm : mass 0 = 0 := by simp [mass, Nat.primesLE_zero]
    rw [he, hm, mul_zero, sub_zero, one_mul]
    cases n with
    | zero =>
      simp only [zero_add, Nat.cast_one, log_one, mul_zero] at hu
      simpa [sm, smooth] using hu
    | succ n =>
      have e : smooth 0 (n + 1) = {1} := by
        ext m
        rw [smooth, mem_filter, mem_Icc, mem_singleton]
        change (1 ≤ m ∧ m ≤ n + 1) ∧ m ∈ Nat.smoothNumbers 1 ↔ m = 1
        rw [Nat.smoothNumbers_one, Set.mem_singleton_iff]
        omega
      simp [sm, e, wt]
  | succ y ih =>
    by_cases hp : (y + 1).Prime
    · induction n using Nat.strong_induction_on generalizing u with
      | h n smaller =>
        by_cases hn : n = 0
        · subst n
          simp only [zero_add, Nat.cast_one, log_one, mul_zero] at hu
          have h := mul_nonpos_of_nonneg_of_nonpos (cost_pos (y + 1)).le
            (show u - d * mass (y + 1) ≤ 0 by
              exact sub_nonpos.mpr (hu.trans (mul_nonneg hd (mass_nn _))))
          simpa [sm, smooth] using h
        have hp' : 0 < (↑(y + 1) : ℝ) := by positivity
        have hlog := log_le_log (show (0 : ℝ) < (↑(n + 1) : ℝ) by positivity)
          (show (↑(n + 1) : ℝ) ≤ (↑(y + 1) : ℝ) * ↑(n / (y + 1) + 1) by
            exact_mod_cast (show n + 1 ≤ (y + 1) * (n / (y + 1) + 1) from Nat.lt_mul_div_succ n hp.pos))
        rw [log_mul hp'.ne' (by positivity)] at hlog
        have h := smaller _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)
          (u - d * log (y + 1 : ℕ)) (by linarith [mul_le_mul_of_nonneg_left hlog hd])
        rw [sm_step hp]
        refine le_trans (le_of_eq ?_) (add_le_add (ih n u hu)
          (div_le_div_of_nonneg_right h hp'.le))
        rw [(updates y).1, (updates y).2, if_pos hp, if_pos hp]
        have hs := prime_step hp
        field_simp
        ring
    · rw [(updates y).1, (updates y).2, if_neg hp, if_neg hp, zero_add, one_mul]
      rw [sm_flat hp]
      exact ih n u hu

lemma sm_full {n y : ℕ} (h : n ≤ y) (u d : ℝ) :
    sm y n u d = ∑ m ∈ Icc 1 n, wt u d m := by
  unfold sm smooth
  rw [filter_true_of_mem]
  intro m hm
  apply Nat.mem_smoothNumbers'.mpr
  intro p _ hd
  obtain ⟨a, b⟩ := mem_Icc.mp hm
  exact Nat.lt_succ_of_le ((Nat.le_of_dvd a hd).trans (b.trans h))

def H (n : ℕ) : ℝ := ∑ m ∈ Icc 1 n, (m : ℝ)⁻¹

lemma H_bounds (n : ℕ) : log (n + 1 : ℕ) ≤ H n ∧ H n ≤ 1 + log n := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, H]
    using And.intro (log_add_one_le_harmonic n) (harmonic_le_one_add_log n)

lemma cost_lower (n : ℕ) : log (n + 1 : ℕ) ≤ cost n := by
  have h := sm_linear n n (-1) 0 le_rfl (by simp)
  rw [sm_full le_rfl] at h
  simp only [wt, zero_mul, sub_zero, neg_div, one_div, sum_neg_distrib, mul_neg, mul_one] at h
  exact (H_bounds n).1.trans (neg_le_neg_iff.mp h)

lemma moment (n : ℕ) :
    H n ^ 2 / 2 - 2 * H n ≤ (∑ m ∈ Icc 1 n, log m / m) ∧
    (∑ m ∈ Icc 1 n, log m / m) ≤ H n ^ 2 / 2 := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    have e : H (n + 1) = H n + (↑(n + 1) : ℝ)⁻¹ :=
      sum_Icc_succ_top (by omega) _
    have h : (1 : ℝ) ≤ (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hi : (↑(n + 1) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    have hl : H n ≤ 1 + log (n + 1 : ℕ) := by
      cases n with
      | zero => norm_num [H]
      | succ n =>
        exact (H_bounds _).2.trans (add_le_add_right
          (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (n + 1))) 1)
    rw [e, sum_Icc_succ_top (by omega), div_eq_mul_inv (log (n + 1 : ℕ))]
    have h0 : (0 : ℝ) ≤ (↑(n + 1) : ℝ)⁻¹ := by positivity
    constructor
    · linarith only [ih.1, h0, mul_le_mul_of_nonneg_right hi h0, mul_le_mul_of_nonneg_right hl h0]
    · linarith only [ih.2, sq_nonneg ((↑(n + 1) : ℝ)⁻¹),
        mul_le_mul_of_nonneg_right (H_bounds n).1 h0]

lemma full_bounds {n y : ℕ} (hy : n ≤ y) {u : ℝ}
    (hl : log n ≤ u) (hu : u ≤ log (n + 1 : ℕ)) :
    u ^ 2 / 2 - 1 ≤ sm y n u 1 ∧ sm y n u 1 ≤ u ^ 2 / 2 + 2 * (u + 1) := by
  have h1 := hu.trans (H_bounds n).1
  have h2 := (H_bounds n).2.trans (add_le_add_right hl 1)
  rw [sm_full hy]
  simp only [wt, one_mul, sub_div, sum_sub_distrib, div_eq_mul_inv u, ← mul_sum]
  change u ^ 2 / 2 - 1 ≤ u * H n - (∑ m ∈ Icc 1 n, log m / m) ∧
    u * H n - (∑ m ∈ Icc 1 n, log m / m) ≤ u ^ 2 / 2 + 2 * (u + 1)
  constructor
  · nlinarith only [(moment n).2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2), h1, h2]
  · nlinarith only [(moment n).1, sq_nonneg (H n - u), h2]

def remMass (L : ℝ) (k : ℕ) := max (2 * L - mass k - 3) 0

lemma rem_step {k : ℕ} (hp : (k + 1).Prime) (L : ℝ) :
    remMass L k ^ 4 - remMass L (k + 1) ^ 4 ≤
      4 * (log (k + 1 : ℕ) / ((↑(k + 1) : ℝ) - 1)) * remMass L k ^ 3 := by
  let a := remMass L k
  let b := remMass L (k + 1)
  let d := log (k + 1 : ℕ) / ((↑(k + 1) : ℝ) - 1)
  have hd : 0 ≤ d := div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (prime_step hp).le
  have hb : 0 ≤ b := le_max_right _ _
  have hv : b ≤ a ∧ a - b ≤ d := by
    dsimp [a, b, remMass, d]
    rw [(updates k).1, if_pos hp]
    unfold d at hd
    constructor
    · exact max_le_max (by linarith) le_rfl
    · rw [sub_le_iff_le_add]
      apply max_le
      · linarith [le_max_left (2 * L -
          (log (k + 1 : ℕ) / ((↑(k + 1) : ℝ) - 1) + mass k) - 3) 0]
      · exact add_nonneg hd (le_max_right _ _)
  have ha := hb.trans hv.1
  change a ^ 4 - b ^ 4 ≤ 4 * d * a ^ 3
  have h := (slope_bound 4 hb (sub_nonneg.mpr hv.1)).2
  rw [add_sub_cancel, slope] at h
  norm_num at h
  linarith only [h, mul_le_mul_of_nonneg_right hv.2 (pow_nonneg ha 3)]

lemma correction {y k : ℕ} (hy : 1001 ≤ y) (hk : y ≤ k) (hk' : k + 1 ≤ y ^ 2)
    (hp : (k + 1).Prime) :
    remMass (log y) k ^ 4 - remMass (log y) (k + 1) ^ 4 ≤
      8.01 * log y ^ 2 * (sm (k + 1) (y ^ 2) (2 * log y) 1 - sm k (y ^ 2) (2 * log y) 1) := by
  let p := k + 1
  let L := log y
  let u := 2 * L - log p
  let n := y ^ 2 / p
  have hp' : (1001 : ℝ) ≤ p := by exact_mod_cast (show 1001 ≤ p by unfold p; omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hy0 : 0 < y := by omega
  have hL : log (y ^ 2 : ℕ) = 2 * L := by
    rw [Nat.cast_pow, log_pow]; norm_num [L]
  have hn : 0 < n := Nat.div_pos hk' hp.pos
  have hn' : n ≤ p := by
    have h : y ^ 2 ≤ p * p := by
      rw [← sq]
      exact Nat.pow_le_pow_left (by unfold p; omega) _
    exact (Nat.div_le_div_right (c := p) h).trans (by rw [Nat.mul_div_cancel _ hp.pos])
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo : log n ≤ u := by
    have h := log_le_log (mul_pos hn0 hp0)
      (show (n : ℝ) * p ≤ ↑(y ^ 2 : ℕ) by exact_mod_cast Nat.div_mul_le_self (y ^ 2) p)
    rw [log_mul hn0.ne' hp0.ne', hL] at h
    exact le_sub_iff_add_le.mpr h
  have hhi : u ≤ log (n + 1 : ℕ) := by
    have h := log_le_log (show (0 : ℝ) < ↑(y ^ 2 : ℕ) by positivity)
      (show (↑(y ^ 2) : ℝ) ≤ (p : ℝ) * ↑(n + 1) by
        exact_mod_cast (Nat.lt_mul_div_succ (y ^ 2) hp.pos).le)
    rw [hL, log_mul hp0.ne' (by positivity)] at h
    unfold u
    linarith
  let a := remMass L k
  have ha : 0 ≤ a := le_max_right _ _
  have hu := (log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)).trans hlo
  have had : a = 0 ∨ a + 1 ≤ u := by
    have h : log p ≤ log k + 1 := by
      have hkpos : 0 < k := by omega
      have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have h := log_le_sub_one_of_pos (show (0 : ℝ) < p / (k : ℝ) by positivity)
      rw [log_div hp0.ne' (by positivity)] at h
      have h' : (p : ℝ) / k ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by
        unfold p; push_cast; linarith)
      linarith
    unfold a remMass u
    rcases le_total (2 * L - mass k - 3) 0 with e | e
    · exact Or.inl (max_eq_right e)
    · rw [max_eq_left e]
      exact Or.inr (by linarith [(mass_bounds (show 0 < k by omega)).1])
  have hf : a ^ 2 / 2 ≤ sm p n u 1 := by
    rcases had with h | h
    · rw [h, zero_pow (by decide : 2 ≠ 0), zero_div, sm_full hn']
      apply sum_nonneg
      intro m hm
      obtain ⟨hm, hmn⟩ := mem_Icc.mp hm
      rw [wt, one_mul]
      exact div_nonneg (sub_nonneg.mpr ((log_le_log (by exact_mod_cast hm)
        (by exact_mod_cast hmn)).trans hlo)) (by positivity)
    · by_cases hsmall : u < 2
      · rw [sm_full hn']
        refine le_trans ?_ (single_le_sum (f := wt u 1) ?_ (left_mem_Icc.mpr hn))
        · simp [wt]
          nlinarith only [ha, h, hsmall]
        · intro m hm
          obtain ⟨hm, hmn⟩ := mem_Icc.mp hm
          rw [wt, one_mul]
          exact div_nonneg (sub_nonneg.mpr ((log_le_log (by exact_mod_cast hm)
            (by exact_mod_cast hmn)).trans hlo)) (by positivity)
      · have hs := pow_le_pow_left₀ ha (show a ≤ u - 1 by linarith) 2
        linarith only [hs, hsmall, (full_bounds hn' hlo hhi).1]
  have hprod : log p * a ≤ L ^ 2 := by
    have hlog := log_nonneg (show 1 ≤ (p : ℝ) by linarith)
    have h : a ≤ u := had.elim (fun e => e.le.trans hu) (fun e => by linarith)
    unfold u at h
    linarith only [mul_le_mul_of_nonneg_left h hlog, sq_nonneg (L - log p)]
  rw [sm_step hp, one_mul, add_sub_cancel_left]
  refine (rem_step hp L).trans ?_
  change 4 * (log p / ((p : ℝ) - 1)) * a ^ 3 ≤ 8.01 * L ^ 2 * (sm p n u 1 / p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hp0.le)
    (by positivity))
  have hps : 0 < (p : ℝ) - 1 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hprod
    (show 0 ≤ 4 * (p : ℝ) * a ^ 2 by positivity),
    mul_nonneg (show 0 ≤ 0.005 * (p : ℝ) - 4.005 by linarith) (show 0 ≤ L ^ 2 * a ^ 2 by positivity)]

lemma cost_upper {y : ℕ} (hy : 1001 ≤ y) (hl : 1000000 ≤ log y) :
    cost y ≤ 1.88 * log y := by
  let L := log y
  have hL : 1000000 ≤ L := hl
  have hy0 : 0 < y := by omega
  have hlog : log (y ^ 2 : ℕ) = 2 * L := by
    rw [Nat.cast_pow, log_pow]; norm_num [L]
  have htop : 2 * L ≤ log (y ^ 2 + 1 : ℕ) := by
    rw [← hlog]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)
  let F := fun k => sm k (y ^ 2) (2 * L) 1
  have hsum (k : ℕ) (hk : y ≤ k) (hk' : k ≤ y ^ 2) :
      remMass L y ^ 4 - remMass L k ^ 4 ≤ 8.01 * L ^ 2 * (F k - F y) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have h : remMass L k ^ 4 - remMass L (k + 1) ^ 4 ≤
          8.01 * L ^ 2 * (F (k + 1) - F k) := by
        by_cases hp : (k + 1).Prime
        · exact correction hy hk hk' hp
        · simp only [F, sm_flat hp, remMass, (updates k).1,
            if_neg hp, zero_add, sub_self, mul_zero, le_refl]
      linarith only [h, ih (by omega)]
  have hyy : y ≤ y ^ 2 := by simpa using Nat.pow_le_pow_right hy0 (show 1 ≤ 2 by decide)
  have e : remMass L (y ^ 2) = 0 := max_eq_right (by
    linarith [(mass_bounds (show 0 < y ^ 2 by positivity)).1])
  have hm : mass y ≤ L + 10 := (mass_bounds hy0).2
  have hbase : 0.9999 * L ≤ remMass L y := le_max_of_le_left (by linarith)
  have h := hsum _ hyy le_rfl
  rw [e, zero_pow (by decide : 4 ≠ 0), sub_zero] at h
  have hd := (pow_le_pow_left₀ (by linarith : 0 ≤ 0.9999 * L) hbase 4).trans h
  have hlp : 0 < L := by linarith
  have diff : 0.124 * L ^ 2 ≤ F (y ^ 2) - F y := by
    apply le_of_mul_le_mul_left _ (show 0 < 8.01 * L ^ 2 by positivity)
    linarith only [hd, pow_nonneg hlp.le 4]
  have hf : F (y ^ 2) ≤ (2 * L) ^ 2 / 2 + 2 * (2 * L + 1) :=
    (full_bounds le_rfl hlog.le htop).2
  have hg : cost y * (2 * L - mass y) ≤ F y := by
    simpa only [one_mul] using sm_linear y (y ^ 2) (2 * L) 1 zero_le_one (by simpa using htop)
  apply le_of_mul_le_mul_right _ (show 0 < 2 * L - mass y by linarith)
  change _ ≤ 1.88 * L * _
  linarith only [hg, hf, diff, hL, mul_le_mul_of_nonneg_left hm hlp.le,
    mul_le_mul_of_nonneg_right hL hlp.le]

-- A logarithmically averaged choice of the initial residue.
def band (a b : ℕ) := Nat.primesLE b \ Nat.primesLE a

def weight (s : Finset ℕ) : ℝ := ∑ m ∈ s, (m : ℝ)⁻¹

lemma weight_nn (s : Finset ℕ) : 0 ≤ weight s :=
  sum_nonneg fun _ _ => by positivity

lemma weight_mono {s t : Finset ℕ} (h : s ⊆ t) : weight s ≤ weight t :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

lemma weight_band {a b : ℕ} (ha : 0 < a) (hb : a ≤ b) :
    log a * weight (band a b) ≤ log b - log a + 11 := by
  have hsub := Nat.primesLE_mono hb
  have h : log a * weight (band a b) ≤ mass b - mass a := by
    rw [weight, mul_sum, mass, mass, ← sum_sdiff hsub, add_sub_cancel_right]
    apply sum_le_sum
    intro p hp
    obtain ⟨h, k⟩ := mem_sdiff.mp hp
    have h' := Nat.prime_of_mem_primesLE h
    have hap : a < p := lt_of_not_ge fun g => k (Nat.mem_primesLE.mpr ⟨g, h'⟩)
    rw [← div_eq_mul_inv]
    exact div_le_div₀ (log_natCast_nonneg p)
      (log_le_log (by positivity) (by exact_mod_cast hap.le)) (prime_step h') (by linarith)
  linarith [h, (mass_bounds ha).1, (mass_bounds (ha.trans_le hb)).2]

lemma weight_products (s : Finset ℕ) :
    weight ((s ×ˢ s).image (fun p => p.1 * p.2)) ≤ weight s ^ 2 := by
  have aux (t : Finset (ℕ × ℕ)) :
      weight (t.image (fun p => p.1 * p.2)) ≤ ∑ p ∈ t, ((↑(p.1 * p.2) : ℝ))⁻¹ := by
    induction t using Finset.induction_on with
    | empty => simp [weight]
    | @insert p t h ih =>
      rw [image_insert, sum_insert h]
      by_cases e : p.1 * p.2 ∈ t.image (fun p => p.1 * p.2)
      · rw [insert_eq_of_mem e]
        exact ih.trans (le_add_of_nonneg_left (by positivity))
      · unfold weight at *
        rw [sum_insert e]
        exact add_le_add le_rfl ih
  refine (aux (s ×ˢ s)).trans (le_of_eq ?_)
  rw [sum_product, weight, sq, sum_mul]
  simp only [Nat.cast_mul, mul_inv, mul_sum]

lemma rough_cover {y K a b m : ℕ} (ha : 1 ≤ a) (ham : a < m) (hm : m ≤ b)
    (hb : b ≤ K * y ^ 2) (hk : K ≤ y) (hy : (primorial y).Coprime m) :
    m ∈ band a b ∪ ((band y (K * y) ×ˢ band y (K * y)).image (fun p => p.1 * p.2)) := by
  have aux {p : ℕ} (hp : p.Prime) (hd : p ∣ m) : y < p := by
    apply lt_of_not_ge
    intro h
    exact hp.coprime_iff_not_dvd.mp (hy.coprime_dvd_left (hp.dvd_primorial_iff.mpr h)) hd
  by_cases h : m.Prime
  · exact mem_union_left _ (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hm, h⟩,
      fun g => (not_le.mpr ham) (Nat.le_of_mem_primesLE g)⟩)
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ m := Nat.minFac_dvd _
  have hp' := aux hp hd
  let q := m / p
  have he : p * q = m := Nat.mul_div_cancel' hd
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) h
  have hq0 : 1 < q := hp.one_lt.trans_le hpq
  have hqd : q ∣ m := ⟨p, he.symm.trans (Nat.mul_comm _ _)⟩
  have hq : q.Prime := by
    by_contra hn
    have ht := aux (Nat.minFac_prime hq0.ne') ((Nat.minFac_dvd q).trans hqd)
    have hs : y ^ 2 ≤ q := (Nat.pow_le_pow_left ht.le 2).trans
      (Nat.minFac_sq_le_self (by omega) hn)
    have hlt : K * y ^ 2 < p * q := by
      have hpos : 0 < q := by omega
      exact (Nat.mul_le_mul_left K hs).trans_lt (Nat.mul_lt_mul_of_pos_right (hk.trans_lt hp') hpos)
    exact hlt.not_ge (he.le.trans (hm.trans hb))
  have hy0 : 0 < y := by
    by_contra! hzero
    have e : y = 0 := by omega
    simp [e] at hb
    omega
  have hq' : q ≤ K * y := by
    apply Nat.le_of_mul_le_mul_left _ hy0
    calc
      y * q ≤ p * q := Nat.mul_le_mul_right _ hp'.le
      _ ≤ K * y ^ 2 := he.le.trans (hm.trans hb)
      _ = y * (K * y) := by ring
  have mem {r : ℕ} (hr : r.Prime) (hrm : r ∣ m) (hrq : r ≤ q) : r ∈ band y (K * y) :=
    mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hrq.trans hq', hr⟩,
      fun e => (aux hr hrm).not_ge (Nat.le_of_mem_primesLE e)⟩
  exact mem_union_right _ (mem_image.mpr ⟨(p, q),
    mem_product.mpr ⟨mem hp hd hpq, mem hq hqd le_rfl⟩, he⟩)

def rough (y a b : ℕ) := (Ioc a b).filter (fun m => (primorial y).Coprime m)

lemma rough_weight {y K a b : ℕ} (ha : 1 ≤ a)
    (hb : b ≤ K * y ^ 2) (hk : K ≤ y) :
    weight (rough y a b) ≤ weight (band a b) + weight (band y (K * y)) ^ 2 := by
  let s := band a b
  let t := (band y (K * y) ×ˢ band y (K * y)).image (fun p => p.1 * p.2)
  have h : rough y a b ⊆ s ∪ t := by
    intro m hm
    obtain ⟨h, g⟩ := mem_filter.mp hm
    exact rough_cover ha (mem_Ioc.mp h).1 (mem_Ioc.mp h).2 hb hk g
  have he : weight (s ∪ t) + weight (s ∩ t) = weight s + weight t :=
    by unfold weight; rw [sum_union_inter]
  exact (weight_mono h).trans ((le_add_of_nonneg_right (weight_nn (s ∩ t))).trans
    (he.le.trans (add_le_add le_rfl (weight_products _))))

lemma slide {a b w y : ℕ} (ha : 0 < a) (hw : 1000 * w ≤ a) :
    (∑ i ∈ Ioc a b, ((leftSet (primorial y) i (range w)).card : ℝ) * (i : ℝ)⁻¹) ≤
      w * (1.001 * weight (rough y a (b + w))) := by
  simp only [leftSet, natCast_card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  have h (j : ℕ) (hj : j ∈ range w) :
      (∑ i ∈ Ioc a b, if (primorial y).Coprime (i + j + 1) then (i : ℝ)⁻¹ else 0) ≤
        1.001 * weight (rough y a (b + w)) := by
    let s := (Ioc a b).filter (fun i => (primorial y).Coprime (i + j + 1))
    let f := fun i : ℕ => i + j + 1
    have hj' := mem_range.mp hj
    have hsub : s.image f ⊆ rough y a (b + w) := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      obtain ⟨hi, h⟩ := mem_filter.mp hi
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by unfold f; omega), h⟩
    rw [← sum_filter]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_mono hsub) (by norm_num : (0 : ℝ) ≤ 1.001))
    have hinj : Set.InjOn f (s : Set ℕ) := by
      intro i _ k _ e
      unfold f at e
      omega
    rw [weight, sum_image hinj, mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := (mem_Ioc.mp (mem_filter.mp hi).1).1
    have hpos : 0 < i := by omega
    have hf : 0 < f i := by unfold f; omega
    have hle : 1000 * (f i : ℝ) ≤ 1001 * i := by
      exact_mod_cast (show 1000 * f i ≤ 1001 * i by unfold f; omega)
    field_simp
    linarith
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum h

lemma good_shift {a b w y : ℕ} (ha : 0 < a) (hab : a < b) (hw : 1000 * w ≤ a)
    (hl : 0 < log y)
    (h : 1.001 * (log y * weight (rough y a (b + w))) ≤
      0.502 * (log b - log a - 1)) :
    ∃ i : ℕ, log y * ((leftSet (primorial y) i (range w)).card : ℝ) ≤ 0.502 * w := by
  by_contra! bad
  have hgap : log b - log a - 1 ≤ ∑ i ∈ Ioc a b, (i : ℝ)⁻¹ := by
    have e : H a + (∑ i ∈ Ioc a b, (i : ℝ)⁻¹) = H b := by
      simpa only [H, ← Icc_add_one_left_eq_Ioc, zero_add] using
        sum_Ioc_consecutive (fun i => (i : ℝ)⁻¹) (Nat.zero_le a) hab.le
    have hle := log_le_log (show (0 : ℝ) < b by exact_mod_cast ha.trans hab)
      (show (b : ℝ) ≤ ↑(b + 1) by exact_mod_cast Nat.le_succ b)
    linarith [e, (H_bounds a).2, (H_bounds b).1]
  have hlt := sum_lt_sum_of_nonempty (show (Ioc a b).Nonempty from ⟨b, mem_Ioc.mpr ⟨hab, le_rfl⟩⟩)
    (fun i hi => mul_lt_mul_of_pos_right (bad i)
      (show 0 < (i : ℝ)⁻¹ by
        have hi' := ha.trans (mem_Ioc.mp hi).1
        positivity))
  rw [← mul_sum] at hlt
  simp only [mul_assoc (log y), ← mul_sum] at hlt
  linarith only [hlt, mul_le_mul_of_nonneg_left (slide (b := b) (y := y) ha hw) hl.le,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) w),
    mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) w)]

lemma small_residue :
    ∀ᶠ y : ℕ in atTop, ∀ w : ℕ, w ≤ 1000000000 * y ^ 2 →
      ∃ i : ℕ, ((leftSet (primorial y) i (range w)).card : ℝ) * cost y ≤ 0.944 * w := by
  have hlim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hc, hc'⟩ := ((hlim.eventually (eventually_ge_atTop 100000)).and
    (eventually_ge_atTop 2)).exists
  let K := 2 * C * 1000000000000
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1001,
    hlim.eventually (eventually_ge_atTop 1000000),
    hlim.eventually (eventually_ge_atTop ((log K + 11) ^ 2))] with y hk hy hl hK
  intro w hw
  let a := 1000000000000 * y ^ 2
  let b := C * a
  have hy0 : 0 < y := by omega
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := by
    change a < C * a
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < C by omega) ha
  have hwa : 1000 * w ≤ a := by unfold a; omega
  have hkb : b + w ≤ K * y ^ 2 := by
    have e : K * y ^ 2 = 2 * b := by unfold K b a; ring
    omega
  have hK0 : 0 < K := by unfold K; omega
  have hC0 : 0 < C := by omega
  have hyl : 0 < log y := by linarith
  have hlog : log b = log C + log a := by
    unfold b
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have hlog' : 2 * log y ≤ log a := by
    have h : y ^ 2 ≤ a := by unfold a; omega
    have e := log_le_log (show (0 : ℝ) < ↑(y ^ 2 : ℕ) by positivity)
      (show (↑(y ^ 2) : ℝ) ≤ a by exact_mod_cast h)
    rw [Nat.cast_pow, log_pow] at e
    norm_num at e
    exact e
  have hb : 0 < b := ha.trans hab
  have hu : log (b + w : ℕ) ≤ 1 + log b := by
    have h := log_le_log (show (0 : ℝ) < ↑(b + w) by positivity)
      (show (↑(b + w) : ℝ) ≤ 2 * b by exact_mod_cast (show b + w ≤ 2 * b by omega))
    rw [log_mul (by norm_num) (by positivity)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : log y * weight (band y (K * y)) ^ 2 ≤ 1 := by
    have h := weight_band hy0 (show y ≤ K * y from Nat.le_mul_of_pos_left y hK0)
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at h
    have h' : log y * weight (band y (K * y)) ≤ log K + 11 := by linarith
    apply le_of_mul_le_mul_left _ hyl
    have e := pow_le_pow_left₀ (mul_nonneg hyl.le (weight_nn _)) h' 2
    linarith only [e, hK]
  have hmain : log y * weight (band a (b + w)) ≤ (log C + 12) / 2 := by
    linarith only [weight_band ha (show a ≤ b + w by omega),
      mul_le_mul_of_nonneg_right hlog' (weight_nn (band a (b + w))), hlog, hu]
  obtain ⟨i, hi⟩ := good_shift ha hab hwa hyl (by
    linarith only [hc, hlog, hs, hmain, mul_le_mul_of_nonneg_left
      (rough_weight ha hkb hk) hyl.le])
  refine ⟨i, ?_⟩
  linarith only [hi, mul_le_mul_of_nonneg_left (cost_upper hy hl)
    (Nat.cast_nonneg (α := ℝ) (leftSet (primorial y) i (range w)).card),
    Nat.cast_nonneg (α := ℝ) w]

-- Average over the middle block by a supporting line to the exponential.
lemma jensen {p : ℕ} (hp : 0 < p) (s : Finset ℕ) {t : ℝ} (ht : 0 < t) :
    exp (s.card * den p * log t) ≤
      (∑ i ∈ range p, t ^ (leftSet p i s).card) / p := by
  let m := s.card * den p * log t
  have h (i : ℕ) :
      exp m * ((((leftSet p i s).card : ℝ) * log t - m) + 1) ≤ t ^ (leftSet p i s).card := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos m).le).trans ?_
    rw [← exp_add, add_sub_cancel, exp_nat_mul, exp_log ht]
  have e := sum_le_sum (s := range p) (fun i _ => h i)
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_mul, mean_left, sum_const, sum_const,
    card_range, nsmul_eq_mul, nsmul_eq_mul] at e
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < p)]
  refine le_trans (le_of_eq ?_) e
  change exp m * _ = _
  have hmean : (p : ℝ) * m = s.card * (p.totient : ℝ) * log t := by
    unfold m den
    rw [← mul_assoc, mul_left_comm (p : ℝ), mul_div_cancel₀ _ (by positivity : (p : ℝ) ≠ 0)]
  rw [hmean, sub_self, zero_add, mul_one]

lemma middle {w T z p : ℕ} (hw : w ≤ T) (hT : 0 < T) (hz : T ≤ z)
    (hbig : 4 * w ^ 2 ≤ T) (hb : den (block T z) ≤ 1 / 2)
    (hp : 0 < p) (hc : p.Coprime (block T z))
    {s : Finset ℕ} (hs : s ⊆ range w) :
    exp (s.card * den p * log (1 - den (block T z))) / 2 ≤ score (p * block T z) s := by
  rw [score_mul hp (block_pos _ _) hc]
  refine (div_le_div_of_nonneg_right (jensen hp s (by linarith :
    0 < 1 - den (block T z))) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [div_div, mul_comm (p : ℝ), ← div_div, sum_div]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => occ_half hw hT hz hbig hb (s := leftSet p i s)
      ((filter_subset _ _).trans hs))
      (by positivity)

lemma den_block {a b : ℕ} (h : a ≤ b) :
    den (block a b) = cost a / cost b := by
  unfold cost
  rw [← block_mul h, den_mul (block_cop a b), inv_div_inv,
    mul_div_cancel_left₀ _ (den_pos (primorial_pos a)).ne']

def cutoff (m : ℕ) := Nat.findGreatest
  (fun z => (primorial z : ℝ) ≤ (Nat.totient (primorial z) : ℝ) * log m) m

lemma admissible (z m : ℕ) :
    (primorial z : ℝ) ≤ (Nat.totient (primorial z) : ℝ) * log m ↔ cost z ≤ log m := by
  have hphi : (0 : ℝ) < Nat.totient (primorial z) := by
    exact_mod_cast Nat.totient_pos.mpr (primorial_pos z)
  rw [cost, den, inv_div, div_le_iff₀ hphi, mul_comm (log m)]

lemma calibration {m T : ℕ} (hm : 0 < m) (ht : 10000 ≤ T) (htm : T ≤ m)
    (hc : cost T ≤ log m) :
    T ≤ cutoff m ∧ 0.999 * log m ≤ cost (cutoff m) := by
  have h : T ≤ cutoff m :=
    Nat.le_findGreatest (P := fun j => (primorial j : ℝ) ≤
      (Nat.totient (primorial j) : ℝ) * log m) htm ((admissible T m).mpr hc)
  refine ⟨h, ?_⟩
  let z := cutoff m
  by_cases he : z < m
  · have hf : log m < cost (z + 1) := lt_of_not_ge fun hh =>
      Nat.findGreatest_is_greatest (P := fun j => (primorial j : ℝ) ≤
        (Nat.totient (primorial j) : ℝ) * log m) (n := m) (Nat.lt_succ_self z) he
          ((admissible _ _).mpr hh)
    rw [(updates z).2] at hf
    change 0.999 * log m ≤ cost z
    split at hf
    next hp =>
      have h0 : (10000 : ℝ) ≤ z := by exact_mod_cast ht.trans h
      have e : 0.999 * ((↑(z + 1) : ℝ) / ((↑(z + 1) : ℝ) - 1)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_iff₀ (prime_step hp)]
        push_cast
        linarith
      linarith only [hf, mul_le_mul_of_nonneg_right e (cost_pos z).le]
    next =>
      linarith [log_natCast_nonneg m]
  · have eq : cutoff m = m := le_antisymm (Nat.findGreatest_le _) (le_of_not_gt he)
    rw [eq]
    have hle := log_le_log (show (0 : ℝ) < m by positivity)
      (show (m : ℝ) ≤ ↑(m + 1) by exact_mod_cast Nat.le_succ m)
    linarith [cost_lower m, log_natCast_nonneg m]

lemma log_prob {b : ℝ} (h0 : 0 ≤ b) (h : b ≤ 0.0005) :
    -(1.001 * b) ≤ log (1 - b) := by
  have hp : 0 < 1 - b := by linarith
  have he := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at he
  have hle : (1 - b)⁻¹ ≤ 1 + 1.001 * b := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  linarith

lemma exp_cost {s y T z w : ℕ} {L : ℝ} (hL : 0 < L) (hy : y ≤ T) (hz : T ≤ z)
    (hb : den (block T z) ≤ 0.0005)
    (hs : (s : ℝ) * cost y ≤ 0.944 * w) (hw : (w : ℝ) ≤ 1.001 * L ^ 2)
    (hc : 0.999 * L ≤ cost z) :
    -(0.947 * L) ≤ s * den (block y T) * log (1 - den (block T z)) := by
  have h1 := den_pos (block_pos y T)
  have h2 := den_pos (block_pos T z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_prob h2.le hb)
    (mul_nonneg (Nat.cast_nonneg _) h1.le))
  rw [den_block hy, den_block hz]
  have ht := cost_pos T
  have hzc := cost_pos z
  have he : (s : ℝ) * (cost y / cost T) * -(1.001 * (cost T / cost z)) =
      -(1.001 * (s * cost y)) / cost z := by
    calc
      _ = -(1.001 * s * (cost y / cost T * (cost T / cost z))) := by ring
      _ = _ := by rw [div_mul_div_cancel₀ ht.ne']; ring
  rw [he, le_div_iff₀ hzc]
  linarith only [hs, hw, mul_le_mul_of_nonneg_left hc hL.le, sq_nonneg L]

lemma start_bound {x m w y T : ℕ} (hx : 100000 ≤ log x) (hx0 : 0 < x) (hm : x ≤ m)
    (hy : y ≤ T) (hy' : 10000 * (y : ℝ) ≤ log x) (ht : 10000 ≤ T)
    (htx : T ≤ x) (hc : cost T ≤ 0.0004 * log x)
    (hw : (w : ℝ) ≤ 1.001 * log x ^ 2) (hbig : 4 * w ^ 2 ≤ T)
    (hres : ∃ i : ℕ, ((leftSet (primorial y) i (range w)).card : ℝ) * cost y ≤ 0.944 * w) :
    exp (-(0.948 * log x)) ≤ score (primorial (cutoff m)) (range w) := by
  let z := cutoff m
  have hL : 0 < log x := by linarith
  have hl := log_le_log (show (0 : ℝ) < x by positivity)
    (show (x : ℝ) ≤ m by exact_mod_cast hm)
  obtain ⟨hz, hc'⟩ := calibration (hx0.trans_le hm) ht (htx.trans hm) (by linarith)
  have hzc : 0.999 * log x ≤ cost z := by unfold z; linarith
  have hb : den (block T z) ≤ 0.0005 := by
    rw [den_block hz, div_le_iff₀ (cost_pos _)]
    linarith
  obtain ⟨a, ha⟩ := hres
  let s := leftSet (primorial y) a (range w)
  have hs : s ⊆ range w := filter_subset _ _
  have hcop : (block y T).Coprime (block T z) := by
    apply (block_cop T z).coprime_dvd_left
    rw [← block_mul hy]
    exact dvd_mul_left _ _
  have hwt : w ≤ T := by
    have e : w ≤ w ^ 2 := by
      rcases w.eq_zero_or_pos with h | h
      · simp [h]
      · simpa using Nat.pow_le_pow_right h (show 1 ≤ 2 by decide)
    omega
  have hT : 0 < T := by omega
  have hmid := middle hwt hT hz hbig (by change den (block T z) ≤ 1 / 2; linarith)
    (block_pos y T) hcop hs
  have hcost := exp_cost hL hy hz hb ha hw hzc
  have hp : (0 : ℝ) < primorial y := by exact_mod_cast primorial_pos y
  have hlog := log_le_log hp (show (primorial y : ℝ) ≤ (4 : ℝ) ^ y by
    exact_mod_cast primorial_le_four_pow y)
  rw [log_pow] at hlog
  have hfee : log 2 + log (primorial y) ≤ 0.001 * log x := by
    linarith only [hlog, hx, hy', log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
        (Nat.cast_nonneg (α := ℝ) y)]
  have hfin := bias (primorial_pos y) (Nat.mul_pos (block_pos y T) (block_pos T z))
    (show (primorial y).Coprime (block y T * block T z) from
      Nat.Coprime.mul_right (block_cop y T) ((block_cop T z).coprime_dvd_left
        (primorial_dvd_primorial hy))) (range w) a
  rw [← Nat.mul_assoc, block_mul hy, block_mul hz] at hfin
  refine le_trans ?_ ((div_le_div_of_nonneg_right hmid hp.le).trans hfin)
  rw [le_div_iff₀ hp, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have he : exp (-(0.948 * log x)) * primorial y * 2 =
      exp (-(0.948 * log x) + log (primorial y) + log 2) := by
    rw [exp_add, exp_add, exp_log hp, exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [he, exp_le_exp]
  change -(0.947 * log x) ≤ (s.card : ℝ) * den (block y T) * log (1 - den (block T z)) at hcost
  linarith only [hcost, hfee]

lemma large_cut {x y : ℕ} (hx : 0 < x) (hy : 1001 ≤ y) (hl : 1000000 ≤ log y)
    (he : 10000 * (y : ℝ) ≤ log x) :
    y ^ 6 ≤ x ∧ cost (y ^ 6) ≤ 0.0004 * log x := by
  have hy0 : 0 < y := by omega
  have h1 : y ≤ y ^ 6 := by simpa using Nat.pow_le_pow_right hy0 (show 1 ≤ 6 by decide)
  have h2 : log (y ^ 6 : ℕ) = 6 * log y := by rw [Nat.cast_pow, log_pow]; norm_num
  have h3 : log y ≤ (y : ℝ) / 4 := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < (y : ℝ) / 8 by positivity)
    rw [log_div (by positivity) (by norm_num)] at h
    have hy' : (1001 : ℝ) ≤ y := by exact_mod_cast hy
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  constructor
  · have h := (log_le_log_iff (by positivity : (0 : ℝ) < ↑(y ^ 6 : ℕ))
      (by positivity : (0 : ℝ) < x)).mp (by linarith)
    exact_mod_cast h
  · linarith only [h2, h3, he, hl, cost_upper (hy.trans h1) (by linarith)]

lemma width_bounds {c : ℝ} (hc : 0 < c) (hc' : c < 1) {x y : ℕ}
    (hx : 0 < x) (hl : 100000 ≤ log x) (hy : 10000000000 ≤ y)
    (he : log x / 10000 < (y : ℝ) + 1) :
    let w := ⌈c * log (2 * x : ℝ) ^ 2⌉₊
    (w : ℝ) ≤ 1.001 * log x ^ 2 ∧ w ≤ 1000000000 * y ^ 2 ∧ 4 * w ^ 2 ≤ y ^ 6 := by
  intro w
  have hw : (w : ℝ) ≤ 1.001 * log x ^ 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ c * log (2 * x : ℝ) ^ 2 by positivity)
    have hu := mul_le_mul_of_nonneg_right hc'.le (sq_nonneg (log (2 * x : ℝ)))
    refine h.le.trans (le_trans (add_le_add hu le_rfl) ?_)
    rw [log_mul (by norm_num) (by positivity)]
    have h2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hp := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hsq := pow_le_pow_left₀ (show 0 ≤ log 2 + log x by linarith)
      (show log 2 + log x ≤ 1 + log x by linarith) 2
    nlinarith
  have hy' : (10000000000 : ℝ) ≤ y := by exact_mod_cast hy
  have hw' : w ≤ 1000000000 * y ^ 2 := by
    have h := pow_le_pow_left₀ (log_natCast_nonneg x)
      (show log x ≤ 20000 * y by linarith) 2
    exact_mod_cast (show (w : ℝ) ≤ 1000000000 * (y : ℝ) ^ 2 by nlinarith)
  refine ⟨hw, hw', ?_⟩
  calc
    4 * w ^ 2 ≤ 4 * (1000000000 * y ^ 2) ^ 2 := by gcongr
    _ = (4 * 1000000000 ^ 2) * y ^ 4 := by ring
    _ ≤ y ^ 2 * y ^ 4 := by
      exact Nat.mul_le_mul_right _ ((by norm_num : 4 * 1000000000 ^ 2 ≤ (10000000000 : ℕ) ^ 2).trans
        (Nat.pow_le_pow_left hy 2))
    _ = y ^ 6 := by ring

lemma cutoff_add (x i : ℕ) :
    Nat.findGreatest (fun j => (primorial j : ℝ) ≤
      (Nat.totient (primorial j) : ℝ) * log (x + i)) (x + i) = cutoff (x + i) := by
  unfold cutoff
  apply le_antisymm
  · apply Nat.findGreatest_mono_left
    intro j hj
    exact_mod_cast hj
  · apply Nat.findGreatest_mono_left
    intro j hj
    exact_mod_cast hj

lemma eventual_score (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ i : ℕ, exp (-(0.948 * log x)) ≤
      score (primorial (cutoff (x + i))) (range ⌈c * log (2 * x : ℝ) ^ 2⌉₊) := by
  let f (x : ℕ) := ⌊log x / 10000⌋₊
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop atTop :=
    tendsto_nat_floor_atTop.comp (hlog.atTop_div_const (by norm_num : (0 : ℝ) < 10000))
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 100000),
    hf.eventually (eventually_ge_atTop 10000000000),
    hf.eventually (hlog.eventually (eventually_ge_atTop 1000000)),
    hf.eventually small_residue] with x hx hl hy hly hr
  intro i
  have he : 10000 * (f x : ℝ) ≤ log x := by
    have h : (f x : ℝ) ≤ log x / 10000 := Nat.floor_le (by positivity)
    linarith
  obtain ⟨htx, ht⟩ := large_cut hx (show 1001 ≤ f x by omega) hly he
  obtain ⟨hw, hw', hbig⟩ := width_bounds hc hc' hx hl hy (Nat.lt_floor_add_one _)
  have hyp : 0 < f x := by omega
  have hyT : f x ≤ f x ^ 6 := by simpa using Nat.pow_le_pow_right hyp (show 1 ≤ 6 by decide)
  exact start_bound hl hx (Nat.le_add_right x i) hyT he (by omega) htx ht hw hbig (hr _ hw')

end CramerSieve

end

open CramerSieve

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H2_R1.H1 := by
  intro c hc hc'
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventual_score c hc hc').and
    ((eventually_ge_atTop 1).and (hlog.eventually (eventually_ge_atTop 100000))))
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨h, hx0, hl⟩ := hN x hx
  change 2 * exp (log x / 20) < ∑ i ∈ range x,
    score (primorial (Nat.findGreatest (fun j => (primorial j : ℝ) ≤
      (Nat.totient (primorial j) : ℝ) * log (x + i)) (x + i)))
      (range ⌈c * log (2 * x : ℝ) ^ 2⌉₊)
  simp_rw [cutoff_add]
  refine lt_of_lt_of_le ?_ (sum_le_sum (s := range x) (fun i _ => h i))
  rw [sum_const, card_range, nsmul_eq_mul]
  have hpos : (0 : ℝ) < x := by exact_mod_cast hx0
  have he : exp (log 2 + log x / 20) < exp (log x + -(0.948 * log x)) := by
    rw [exp_lt_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rwa [exp_add, exp_add, exp_log hpos, exp_log (by norm_num : (0 : ℝ) < 2)] at he

