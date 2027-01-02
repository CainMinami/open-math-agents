import OMAStatements.S_oeis_a135406_c2
import Mathlib

namespace W135406
open OMA.S_oeis_a135406_c2 Finset

lemma semi_iff (m : ℕ) : IsSemiprime m ↔
    ∃ p ∈ range (m + 1), ∃ q ∈ range (m + 1), p.Prime ∧ q.Prime ∧ m = p * q := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have h1 : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
    have h2 : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    exact ⟨p, mem_range.2 (by omega), q, mem_range.2 (by omega), hp, hq, rfl⟩
  · rintro ⟨p, _, q, _, hp, hq, h⟩
    exact ⟨p, q, hp, hq, h⟩

instance : DecidablePred IsSemiprime := fun m => decidable_of_iff _ (semi_iff m).symm

lemma inf : {m | IsSemiprime m}.Infinite := by
  refine (Nat.infinite_setOfPred_prime.image (f := fun p => 2 * p)
    (fun x _ y _ h => by simpa using h)).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨2, p, Nat.prime_two, hp, rfl⟩

lemma S_mono : StrictMono S := Nat.nth_strictMono inf

lemma val (c y : ℕ) (hy : IsSemiprime y) (hc : Nat.count IsSemiprime y = c) : S c = y := by
  rw [← hc]; exact Nat.nth_count hy

lemma s0 : S 0 = 4 := val 0 4 ⟨2, 2, by norm_num, by norm_num, rfl⟩ (by decide +kernel)
lemma s1 : S 1 = 6 := val 1 6 ⟨2, 3, by norm_num, by norm_num, rfl⟩ (by decide +kernel)
lemma s2 : S 2 = 9 := val 2 9 ⟨3, 3, by norm_num, by norm_num, rfl⟩ (by decide +kernel)
lemma s3 : S 3 = 10 := val 3 10 ⟨2, 5, by norm_num, by norm_num, rfl⟩ (by decide +kernel)
lemma s4 : S 4 = 14 := val 4 14 ⟨2, 7, by norm_num, by norm_num, rfl⟩ (by decide +kernel)

lemma cs (n : ℕ) : (S n - 4) ^ 2 ≤ n * a n := by
  have h := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun k => S (k + 1) - S k)
  rw [Finset.sum_range_tsub S_mono.monotone, card_range, s0] at h
  exact h

/-- numbers below N coprime to M -/
lemma cop (M N : ℕ) (hM : 0 < M) :
    (((range N).filter (Nat.Coprime M)).card : ℝ) ≤ (Nat.totient M : ℝ) / M * N + M := by
  have h := Nat.Ico_filter_coprime_le (a := M) 0 N hM.ne'
  rw [zero_add, Nat.Ico_zero_eq_range] at h
  have h1 : (((range N).filter (Nat.Coprime M)).card : ℝ) ≤ Nat.totient M * ((N / M : ℕ) + 1) := by
    exact_mod_cast h
  have h2 : ((N / M : ℕ) : ℝ) ≤ N / M := Nat.cast_div_le
  have h3 : (Nat.totient M : ℝ) ≤ M := by exact_mod_cast Nat.totient_le M
  have h4 : (0 : ℝ) ≤ Nat.totient M := by positivity
  calc _ ≤ (Nat.totient M : ℝ) * ((N / M : ℕ) + 1) := h1
    _ ≤ Nat.totient M * (N / M) + Nat.totient M := by nlinarith
    _ ≤ _ := by rw [div_mul_eq_mul_div, mul_div_assoc]; linarith

lemma small (ε : ℝ) (hε : 0 < ε) : ∃ K M : ℕ, 0 < M ∧ (∀ m, ¬ Nat.Coprime M m → ∃ r < K, r.Prime ∧ r ∣ m) ∧
    (Nat.totient M : ℝ) / M ≤ ε := by
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n))
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n)).1 not_summable_one_div_on_primes
  obtain ⟨K, hK⟩ := (hd.eventually_ge_atTop (- Real.log ε)).exists
  set s := (range K).filter Nat.Prime with hs
  have hsp : ∀ p ∈ s, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hsp p hp).pos
  refine ⟨K, ∏ p ∈ s, p, hpos, ?_, ?_⟩
  · intro m hm
    rw [Nat.coprime_prod_left_iff] at hm
    push Not at hm
    obtain ⟨p, hp, h⟩ := hm
    exact ⟨p, mem_range.1 (mem_filter.1 hp).1, hsp p hp, by
      by_contra h'; exact h ((hsp p hp).coprime_iff_not_dvd.2 h')⟩
  · have h1 := Nat.totient_eq_mul_prod_factors (∏ p ∈ s, p)
    rw [Nat.primeFactors_prod hsp] at h1
    have h2 : (Nat.totient (∏ p ∈ s, p) : ℝ) = ((∏ p ∈ s, p : ℕ) : ℝ) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
      have h2 := congrArg (Rat.cast : ℚ → ℝ) h1
      push_cast at h2 ⊢
      exact h2
    have h0 : ((∏ p ∈ s, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [h2, mul_div_cancel_left₀ _ h0]
    have h3 : ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ s, Real.exp (-(p : ℝ)⁻¹) := by
      refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
      · have : (1 : ℝ) ≤ p := by exact_mod_cast (hsp p hp).one_lt.le
        have := inv_le_one_of_one_le₀ this
        linarith
      · have := Real.add_one_le_exp (-(p : ℝ)⁻¹)
        linarith
    rw [← Real.exp_sum] at h3
    refine h3.trans ?_
    rw [← Real.le_log_iff_exp_le hε, Finset.sum_neg_distrib]
    have h4 : ∑ i ∈ range K, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i = ∑ p ∈ s, (p : ℝ)⁻¹ := by
      rw [hs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Set.indicator, one_div]
      rfl
    rw [h4] at hK
    linarith

lemma primes_dens (ε : ℝ) (hε : 0 < ε) : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, (((range N).filter Nat.Prime).card : ℝ) ≤ ε * N + B := by
  obtain ⟨K, M, hM, h1, h2⟩ := small ε hε
  refine ⟨K + M, by positivity, fun N => ?_⟩
  have hsub : (range N).filter Nat.Prime ⊆ range K ∪ (range N).filter (Nat.Coprime M) := by
    intro p hp
    obtain ⟨hpN, hp⟩ := mem_filter.1 hp
    by_cases h : Nat.Coprime M p
    · exact mem_union_right _ (mem_filter.2 ⟨hpN, h⟩)
    · obtain ⟨r, hr, hr1, hr2⟩ := h1 p h
      rw [(Nat.prime_dvd_prime_iff_eq hr1 hp).1 hr2] at hr
      exact mem_union_left _ (mem_range.2 hr)
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at h3
  have h3' : (((range N).filter Nat.Prime).card : ℝ) ≤ K + ((range N).filter (Nat.Coprime M)).card := by exact_mod_cast h3
  have h4 := cop M N hM
  have h5 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) N)
  linarith

lemma semi_dens (ε : ℝ) (hε : 0 < ε) : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, (((range N).filter IsSemiprime).card : ℝ) ≤ ε * N + B := by
  obtain ⟨K, M, hM, h1, h2⟩ := small (ε / 2) (by positivity)
  obtain ⟨B, hB, h6⟩ := primes_dens (ε / (2 * (K + 1))) (by positivity)
  refine ⟨K * B + M, by positivity, fun N => ?_⟩
  have hsub : (range N).filter IsSemiprime ⊆
      ((range K) ×ˢ ((range N).filter Nat.Prime)).image (fun x => x.1 * x.2) ∪ (range N).filter (Nat.Coprime M) := by
    intro m hm
    obtain ⟨hmN, p, q, hp, hq, rfl⟩ := mem_filter.1 hm
    have hmN := mem_range.1 hmN
    have e1 : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
    have e2 : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    by_cases h : Nat.Coprime M (p * q)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_range.2 hmN, h⟩)
    · obtain ⟨r, hr, hr1, hr2⟩ := h1 _ h
      refine mem_union_left _ (mem_image.2 ?_)
      rcases (hr1.dvd_mul).1 hr2 with h' | h'
      · rw [(Nat.prime_dvd_prime_iff_eq hr1 hp).1 h'] at hr
        exact ⟨(p, q), mem_product.2 ⟨mem_range.2 hr, mem_filter.2 ⟨mem_range.2 (by omega), hq⟩⟩, rfl⟩
      · rw [(Nat.prime_dvd_prime_iff_eq hr1 hq).1 h'] at hr
        exact ⟨(q, p), mem_product.2 ⟨mem_range.2 hr, mem_filter.2 ⟨mem_range.2 (by omega), hp⟩⟩, mul_comm _ _⟩
  have h3 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  rw [card_product, card_range] at h3
  have h3' : (((range N).filter IsSemiprime).card : ℝ) ≤
      K * ((range N).filter Nat.Prime).card + ((range N).filter (Nat.Coprime M)).card := by exact_mod_cast h3
  have h4 := cop M N hM
  have h5 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) N)
  have h7 := mul_le_mul_of_nonneg_left (h6 N) (Nat.cast_nonneg (α := ℝ) K)
  have h8 : (K : ℝ) * (ε / (2 * (K + 1)) * N) ≤ ε / 2 * N := by
    have e : (K : ℝ) * (ε / (2 * (K + 1)) * N) = (K / (K + 1)) * (ε / 2 * N) := by field_simp
    have l : (K : ℝ) / (K + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [e]
    exact mul_le_of_le_one_left (by positivity) l
  rw [mul_add] at h7
  linarith

lemma idx (ε : ℝ) (hε : 0 < ε) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (n : ℝ) ≤ ε * S n + B := by
  obtain ⟨B, hB, h⟩ := semi_dens ε hε
  refine ⟨B, hB, fun n => ?_⟩
  have h1 : Nat.count IsSemiprime (S n) = n := Nat.count_nth_of_infinite inf n
  have h2 := h (S n)
  rwa [← Nat.count_eq_card_filter_range, h1] at h2

lemma S_ge (n : ℕ) : n + 4 ≤ S n := by
  induction n with
  | zero => rw [s0]
  | succ n ih => have := S_mono (Nat.lt_succ_self n); simp only [Nat.succ_eq_add_one] at this; omega

lemma csR (n : ℕ) : ((S n : ℝ) - 4) ^ 2 ≤ n * a n := by
  have h := cs n
  have h1 := S_ge n
  have h2 : (((S n - 4) ^ 2 : ℕ) : ℝ) ≤ ((n * a n : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_pow, Nat.cast_sub (by omega)] at h2
  push_cast at h2
  exact h2

lemma S_ev (x : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, x ≤ S n := by
  filter_upwards [Filter.eventually_ge_atTop ⌈x⌉₊] with n hn
  have h1 := Nat.le_ceil x
  have h2 : ((⌈x⌉₊ : ℕ) : ℝ) ≤ S n := by exact_mod_cast (by have := S_ge n; omega)
  linarith

end W135406

theorem OMA.solution : type_of% @OMA.S_oeis_a135406_c2.main := by
  refine ⟨?_, W135406.cs, ?_, ?_⟩
  · simp only [OMA.S_oeis_a135406_c2.a, Finset.sum_range_succ, Finset.sum_range_zero, W135406.s0, W135406.s1,
      W135406.s2, W135406.s3, W135406.s4, zero_add, Nat.reduceAdd]
    norm_num
  · intro ε hε
    filter_upwards [W135406.S_ev (8 / ε)] with n hn
    have h := W135406.csR n
    rw [div_le_iff₀ hε] at hn
    rw [div_le_iff₀ (by positivity)]
    have h0 : (0 : ℝ) ≤ OMA.S_oeis_a135406_c2.S n := by positivity
    have h1 : (0 : ℝ) ≤ OMA.S_oeis_a135406_c2.a n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hn h0]
  · intro C
    obtain ⟨B, hB, h⟩ := W135406.idx (1 / (4 * (|C| + 1))) (by positivity)
    have hD : 0 < |C| + 1 := by positivity
    filter_upwards [W135406.S_ev 16, W135406.S_ev (4 * (|C| + 1) * B)] with n h16 h2
    have h3 := h n
    have h4 := W135406.csR n
    have h1 : (0 : ℝ) ≤ OMA.S_oeis_a135406_c2.a n := by positivity
    set s : ℝ := (OMA.S_oeis_a135406_c2.S n : ℝ) with hs
    set b : ℝ := (OMA.S_oeis_a135406_c2.a n : ℝ) with hb
    have h5 : 2 * (|C| + 1) * n ≤ s := by
      have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * (|C| + 1) by positivity)
      have e : 4 * (|C| + 1) * (1 / (4 * (|C| + 1)) * s + B) = s + 4 * (|C| + 1) * B := by field_simp
      rw [e] at h6
      linarith
    have h7 : s ^ 2 / 2 ≤ (s - 4) ^ 2 := by nlinarith
    have h8 := mul_le_mul_of_nonneg_right h5 h1
    have h9 := mul_le_mul_of_nonneg_left (h7.trans h4) (show 0 ≤ 2 * (|C| + 1) by positivity)
    have h10 : s * ((|C| + 1) * s) ≤ s * b := by nlinarith
    have h11 := le_of_mul_le_mul_left h10 (by linarith)
    have h12 := mul_le_mul_of_nonneg_right (show C ≤ |C| + 1 by linarith [le_abs_self C]) (show 0 ≤ s by linarith)
    linarith
