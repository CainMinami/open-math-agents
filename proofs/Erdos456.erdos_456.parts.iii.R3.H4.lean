import OMAReductions.R_Erdos456_erdos_456_parts_iii_R3

namespace UniqueTotient

open Nat Finset Filter OMA.R_Erdos456_erdos_456_parts_iii_R3

/- 先把斜率 A 的线性式在剩余类上的计数换成普通素数在模 A * d 的计数。 -/
def ap (X A q a : ℕ) : ℕ :=
  ((Ioc (A * X + 1) (A * (2 * X) + 1)).filter
    fun p => p.Prime ∧ p ≡ a [MOD q]).card

lemma ap_reindex (X A d b : ℕ) (ha : 0 < A) :
    ((Ioc X (2 * X)).filter (fun n =>
      (A * n + 1).Prime ∧ n ≡ b [MOD d])).card =
      ap X A (A * d) (A * b + 1) := by
  have h (n : ℕ) : A * n + 1 ≡ A * b + 1 [MOD A * d] ↔ n ≡ b [MOD d] :=
    (Nat.ModEq.add_iff_right rfl).trans (Nat.ModEq.mul_left_cancel_iff' ha.ne')
  refine card_bij (fun n _ => A * n + 1) (fun n hn => ?_) (by simp [ha.ne']) fun p hp => ?_
  · simp_all
  · obtain ⟨hI, hpr, hb⟩ := mem_filter.1 hp
    obtain ⟨n, hn⟩ := ((hb.of_dvd (dvd_mul_right A d)).trans Nat.ModEq.modulus_mul_add).symm.dvd'
    obtain rfl : p = A * n + 1 := by have := mem_Ioc.1 hI; omega
    refine ⟨n, mem_filter.2 ⟨?_, hpr, (h n).1 hb⟩, rfl⟩
    simpa [ha, mul_lt_mul_iff_of_pos_left, mul_le_mul_iff_of_pos_left] using hI

lemma ap_zero {X A d b : ℕ} (ha : 0 < A) (hd : d ∈ Icc 1 X)
    (h : ¬ (A * b + 1).Coprime (A * d)) : ap X A (A * d) (A * b + 1) = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp ⟨hpr, hr⟩ => h ?_)
  obtain ⟨h1, h2⟩ := mem_Icc.1 hd
  have := Nat.mul_le_mul_left A h2
  rw [mem_Ioc] at hp
  exact hr.gcd_eq.symm.trans (coprime_of_lt_prime (mul_pos ha h1).ne' (by omega) hpr)

noncomputable def weight (D : ℕ) (c : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, ∑ b ∈ range d, if n ≡ b [MOD d] then c d b else 0

noncomputable def hit (A n : ℕ) : ℝ := if (A * n + 1).Prime then 1 else 0

lemma reindex_weight (X A D : ℕ) (ha : 0 < A) (c : ℕ → ℕ → ℝ) :
    (∑ n ∈ Ioc X (2 * X), weight D c n * hit A n) =
      ∑ d ∈ Icc 1 D, ∑ b ∈ range d, c d b * ap X A (A * d) (A * b + 1) := by
  simp only [weight, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← ap_reindex X A d b ha, card_filter, Nat.cast_sum, mul_sum]
  exact sum_congr rfl fun n _ => by unfold hit; split_ifs <;> simp_all

noncomputable def hits (n : ℕ) : ℝ := ∑ i ∈ Icc 1 105, hit (36 ^ i) n

/- 允许下界权重取负值。第二矩只需控制其正部。 -/
lemma extract (X R : ℕ) (hx : 0 < X) (w : ℕ → ℝ)
    (hr : ∀ n ∈ Ioc X (2 * X), 0 < w n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r)
    (hm : (∑ n ∈ Ioc X (2 * X), max (w n) 0) + X ≤
      ∑ n ∈ Ioc X (2 * X), w n * hits n)
    (hv : (36 : ℝ) ^ 105 * 2 * 105 ^ 2 * (∑ n ∈ Ioc X (2 * X), max (w n) 0 ^ 2) <
      (R : ℝ) * X) :
    ∃ T : Finset ℕ, 36 ^ 105 * (2 * X) < T.card * R ∧
      ∀ n ∈ T, X < n ∧ n ≤ 2 * X ∧
        (∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
        ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 105 ∧
          (36 ^ i * n + 1).Prime ∧ (36 ^ j * n + 1).Prime := by
  let U := Ioc X (2 * X)
  let T := U.filter fun n => 0 < w n ∧ 1 < hits n
  let v := fun n => max (w n) 0
  have hgap : (X : ℝ) ≤ ∑ n ∈ T, 105 * v n := by
    rw [sum_filter]
    rw [← le_sub_iff_add_le', ← sum_sub_distrib] at hm
    refine hm.trans (sum_le_sum fun n _ => ?_)
    have h0 : 0 ≤ hits n := by simp [hits, hit]
    have h1 : hits n ≤ 105 := by
      simp [hits, hit]
      exact_mod_cast card_filter_le (Icc 1 105) _
    have hv0 : 0 ≤ v n := le_max_right _ _
    have hh := mul_le_mul_of_nonneg_right (show w n ≤ v n from le_max_left _ _) h0
    change w n * hits n - v n ≤ _
    split_ifs with h
    · linarith [mul_le_mul_of_nonneg_left h1 hv0]
    · rcases not_and_or.1 h with h | h
      · have : v n = 0 := max_eq_right (not_lt.1 h)
        rw [this] at hh ⊢
        linarith
      · linarith [mul_le_of_le_one_right hv0 (not_lt.1 h)]
  have hsq : (X : ℝ) ^ 2 ≤ (T.card : ℝ) * (105 ^ 2 * ∑ n ∈ U, v n ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) hgap 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    simp_rw [mul_pow, ← mul_sum]
    gcongr
    exact filter_subset _ _
  have hx' : 0 < (X : ℝ) := by exact_mod_cast hx
  have ht : 0 < (T.card : ℝ) :=
    pos_of_mul_pos_left ((pow_pos hx' 2).trans_le hsq) (by positivity)
  refine ⟨T, ?_, fun n hn => ?_⟩
  · have hreal : (36 : ℝ) ^ 105 * (2 * X) < T.card * (R : ℝ) := by
      apply lt_of_mul_lt_mul_right _ hx'.le
      linarith only [mul_le_mul_of_nonneg_left hsq (show (0:ℝ) ≤ 36^105*2 by norm_num),
        mul_lt_mul_of_pos_left hv ht]
    exact_mod_cast hreal
  · obtain ⟨hU, hw, h1⟩ := mem_filter.1 hn
    refine ⟨(mem_Ioc.1 hU).1, (mem_Ioc.1 hU).2, hr n hU hw, ?_⟩
    simp [hits, hit] at h1
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 h1
    simp only [mem_filter, mem_Icc] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    exacts [⟨i, j, hi.1.1, h, hj.1.2, hi.2, hj.2⟩, ⟨j, i, hj.1.1, h, hi.1.2, hj.2, hi.2⟩]

noncomputable def cap (X A d : ℕ) : ℝ :=
  1 + (X : ℝ) / d + (A : ℝ) * X / (A * d).totient

noncomputable def level (X : ℕ) : ℕ := ⌊(X : ℝ) ^ ((4999 : ℝ) / 10000)⌋₊

def density (X A : ℕ) (Y : ℝ) : Prop :=
  (99999 : ℝ) / 100000 * (A * (X : ℝ) / Real.log X) ≤ Y ∧ Y ≤ (A : ℝ) * X

/- 从普通的 Bombieri–Vinogradov 估计转到各斜率的剩余类。
   将端点取作 N+1，使区间与 A*n+1 的像完全一致。 -/
def cutSet (N q a : ℕ) :=
  (range (N + 2)).filter fun p => p.Prime ∧ p ≡ a [MOD q]

lemma ap_cap {X A d : ℕ} (ha : 0 < A) (a : ℕ) :
    (ap X A (A * d) a : ℝ) ≤ 1 + (X : ℝ) / d := by
  have hm : ap X A (A * d) a ≤ (range (X / d + 1)).card := by
    refine card_le_card_of_injOn (fun p => (p - (A * X + 1)) / (A * d)) (fun p hp => ?_)
      fun p hp t ht he => ?_
    all_goals simp only [mem_coe, mem_filter, mem_Ioc] at *
    · refine mem_range.2 (Nat.lt_succ_of_le ?_)
      rw [← Nat.mul_div_mul_left X d ha]
      rw [show A * (2 * X) = A * X + A * X by ring] at hp
      exact Nat.div_le_div_right (by omega)
    · have := Nat.ext_div_mod he
        ((hp.2.2.trans ht.2.2.symm).sub_right (a := A * X + 1) (by omega) (by omega))
      omega
  refine (Nat.cast_le.2 hm).trans ?_
  rw [card_range, Nat.cast_add_one]
  linarith [Nat.cast_div_le (α := ℝ) (m := X) (n := d)]

lemma one_cut (hb : H1) (K A : ℕ) (ha : 0 < A) (S : ℕ) (hs : 0 < S) (hsa : S ≤ A) :
    ∀ᶠ X : ℕ in atTop, ∃ E : ℕ → ℝ, (∀ q, 0 ≤ E q) ∧
      (∀ q ∈ Icc 1 (A * level X), ∀ a : ℕ, a.Coprime q →
        |((cutSet (A * X) q a).card : ℝ) -
          (primeCounting (A * X + 1) : ℝ) / q.totient| ≤ E q) ∧
      Real.log X ^ K * (∑ d ∈ Icc 1 (level X), E (S * d)) ≤ X / (840 : ℝ) := by
  have ht : Tendsto (A * ·) atTop atTop := tendsto_id.const_mul_atTop' ha
  have ht' : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 20000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (hb (K+1)), eventually_gt_atTop 1,
    ht'.eventually_ge_atTop (840 * A), hr.eventually_ge_atTop (A : ℝ)]
    with X ⟨E, he, he1, he2⟩ hx hl h
  have hlev : A * level X ≤ ⌊((A * X : ℕ) : ℝ) ^ ((49995 : ℝ) / 100000)⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_mul, Nat.cast_mul]
    refine (mul_le_mul h (Nat.floor_le (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
    norm_num
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha)
  refine ⟨E, he, fun q hq => he1 q (Icc_subset_Icc le_rfl hlev hq), ?_⟩
  have lx : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have lz : Real.log X ≤ Real.log ((A * X : ℕ) : ℝ) := Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.le_mul_of_pos_left X ha)
  have hsum : ∑ d ∈ Icc 1 (level X), E (S * d) ≤ ∑ q ∈ Icc 1 (A * level X), E q := by
    rw [← sum_image fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hs]
    refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun d hd => ?_) fun _ _ _ => he _
    rw [mem_Icc] at hd ⊢
    exact ⟨mul_pos hs hd.1, Nat.mul_le_mul hsa hd.2⟩
  refine le_of_mul_le_mul_left ?_ (by norm_num [ha] : (0 : ℝ) < 840 * A)
  refine (mul_le_mul (hl.trans lz) (mul_le_mul (pow_le_pow_left₀ lx.le lz K)
    (hsum.trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hlev) fun _ _ _ => he _))
    (sum_nonneg fun _ _ => he _) (pow_nonneg (lx.le.trans lz) _))
    (mul_nonneg (pow_nonneg lx.le _) (sum_nonneg fun _ _ => he _)) (lx.le.trans lz)).trans ?_
  rw [← mul_assoc, ← _root_.pow_succ']
  exact he2.trans_eq (by push_cast; ring)

lemma density_dilation (hp : H2) (A : ℕ) (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, density X A
      ((primeCounting (2*A*X+1) : ℝ) - primeCounting (A*X+1)) := by
  have ht : Tendsto (A * ·) atTop atTop := tendsto_id.const_mul_atTop' ha
  have ht' : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hp, eventually_gt_atTop 1,
    ht'.eventually_ge_atTop (1000000 * Real.log A)] with X hp' hx hl
  have lx : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  rw [density, mul_assoc]
  refine ⟨le_trans ?_ hp', ?_⟩
  · have := Real.log_natCast_nonneg A
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), mul_div_assoc', mul_div_assoc',
      div_le_div_iff₀ lx (by positivity)]
    have := mul_le_mul_of_nonneg_left (show (99999 : ℝ) / 100000 * (Real.log A + Real.log X) ≤
      999999 / 1000000 * Real.log X by linarith) (by positivity : (0 : ℝ) ≤ A * X)
    linarith
  · rw [sub_le_iff_le_add']
    unfold primeCounting primeCounting'
    rw [show 2*(A*X)+1+1 = A*X+1+1+A*X by ring, Nat.count_add]
    exact_mod_cast Nat.add_le_add_left (Nat.count_le _) _

theorem distribution (hb : H1) (hp : H2) (K : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ i ∈ Icc 1 105,
    ∃ Y : ℝ, density X (36 ^ i) Y ∧ ∀ c : ℕ → ℕ → ℝ,
      (∑ d ∈ Icc 1 (level X), (∑ b ∈ range d, |c d b|) ^ 2 * cap X (36 ^ i) d) ≤
        Real.log X ^ K * X / 210 →
      (∑ d ∈ Icc 1 (level X), ∑ b ∈ range d, c d b *
          (if (36 ^ i * b + 1).Coprime (36 ^ i * d) then Y / (36 ^ i * d).totient else 0)) -
        (∑ n ∈ Ioc X (2 * X), weight (level X) c n * hit (36 ^ i) n) ≤ (X : ℝ) / 105 := by
  refine (eventually_all_finset _).2 fun i _ => ?_
  have ha : 0 < 36 ^ i := by positivity
  generalize 36 ^ i = A at ha ⊢
  filter_upwards [one_cut hb K A ha A ha le_rfl, one_cut hb K (2 * A) (by omega) A ha (by omega),
    density_dilation hp A ha, eventually_gt_atTop 1]
    with X ⟨E, he, he1, he2⟩ ⟨F, hf, hf1, hf2⟩ hY hx
  have hx' : 1 < (X : ℝ) := by exact_mod_cast hx
  have lx := Real.log_pos hx'
  have hD : level X ≤ X := floor_le_of_le (Real.rpow_le_self_of_one_le hx'.le (by norm_num))
  refine ⟨_, hY, fun c hr => ?_⟩
  have hy : (0 : ℝ) ≤ primeCounting (2 * A * X + 1) - primeCounting (A * X + 1) :=
    le_trans (by positivity) hY.1
  let G := fun d => min (F (A * d) + E (A * d)) (cap X A d)
  have hG : ∀ d, 0 ≤ G d := fun d =>
    le_min (add_nonneg (hf _) (he _)) (by unfold cap; positivity)
  have hs : Real.log X ^ K * (∑ d ∈ Icc 1 (level X), G d) ≤ X / 210 := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => min_le_left _ _)
      (pow_nonneg lx.le K)).trans ?_
    rw [sum_add_distrib, mul_add]
    linarith only [he2, hf2, hx']
  rw [reindex_weight X A _ ha, ← sum_sub_distrib]
  refine (sum_le_sum (g := fun d => (∑ b ∈ range d, |c d b|) * G d) fun d hd => ?_).trans ?_
  · obtain ⟨hd1, hd2⟩ := mem_Icc.1 hd
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split_ifs with h
    · have hq : A * d ∈ Icc 1 (A * level X) :=
        mem_Icc.2 ⟨mul_pos ha hd1, Nat.mul_le_mul_left A hd2⟩
      have hc : (ap X A (A * d) (A * b + 1) : ℝ) =
          (cutSet (2 * A * X) (A * d) (A * b + 1)).card -
            (cutSet (A * X) (A * d) (A * b + 1)).card := by
        rw [eq_sub_iff_add_eq']
        norm_cast
        simp only [ap, cutSet, card_filter, ← Ico_add_one_add_one_eq_Ioc]
        rw [show A * (2 * X) = 2 * A * X by ring]
        exact sum_range_add_sum_Ico _ (by nlinarith)
      rw [abs_sub_comm]
      refine le_min ?_ ?_
      · rw [hc, sub_div, sub_sub_sub_comm]
        exact (abs_sub _ _).trans (add_le_add
          (hf1 _ (Icc_subset_Icc le_rfl (Nat.mul_le_mul_right _ (by omega)) hq) _ h)
          (he1 _ hq _ h))
      · refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
        exact add_le_add (ap_cap ha _) (div_le_div_of_nonneg_right hY.2 (by positivity))
    · rw [ap_zero ha (mem_Icc.2 ⟨hd1, hd2.trans hD⟩) h]
      simpa using hG d
  · refine le_of_mul_le_mul_left ?_ (pow_pos lx K)
    rw [mul_sum]
    refine (sum_le_sum (g := fun d => (∑ b ∈ range d, |c d b|) ^ 2 * cap X A d +
        Real.log X ^ K * (Real.log X ^ K * G d)) fun d _ => ?_).trans ?_
    · have h1 : G d ≤ cap X A d := min_le_right _ _
      linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (∑ b ∈ range d, |c d b|)),
        mul_nonneg (sq_nonneg (∑ b ∈ range d, |c d b| - Real.log X ^ K)) (hG d),
        mul_nonneg (sq_nonneg (Real.log X ^ K)) (hG d),
        mul_nonneg (sq_nonneg (∑ b ∈ range d, |c d b|)) (hG d)]
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [hr, mul_le_mul_of_nonneg_left hs (pow_pos lx K).le]

end UniqueTotient

open UniqueTotient Finset Filter in
theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R3.H4 := by
  intro hb hp ⟨K, hK⟩ B
  obtain ⟨X, ⟨R, c, hr, hv, hrow, hmain⟩, hbig, hdist⟩ :=
    (hK.and_eventually ((eventually_gt_atTop (B + 1)).and (distribution hb hp K))).exists
  choose! Y hY ht using hdist
  have h := sum_le_sum (s := Icc 1 105) fun i hi => ht i hi c (hrow i hi)
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, sum_comm (s := Icc 1 105)
    (t := Ioc X (2 * X))] at h
  simp_rw [← mul_sum] at h
  have hm := (hmain Y hY).trans (sub_le_iff_le_add.1 h)
  obtain ⟨T, hT⟩ := extract X R (by omega) (weight (level X) c) hr
    (by norm_num [weight, level, hits] at hm ⊢; linarith) hv
  exact ⟨X, R, T, by omega, hT⟩
