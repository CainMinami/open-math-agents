import OMAStatements.S_mo_506508_c2
import Mathlib

namespace W506508

open OMA.S_mo_506508_c2 LSeries

lemma card_dA (n : ℕ) : n.divisorsAntidiagonal.card = n.divisors.card := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]

lemma tau_mul_le (m n : ℕ) : (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le

lemma tau_pow_summable (k : ℕ) :
    LSeriesSummable (fun n => ((n.divisors.card : ℂ)) ^ k) (2 : ℂ) := by
  induction k with
  | zero =>
    refine LSeriesSummable_of_le_const_mul_rpow (x := 1) (by norm_num) ⟨1, fun n hn => ?_⟩
    simp
  | succ k ih =>
    have h := ih.convolution ih
    refine Summable.of_norm_bounded h.norm fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [term_of_ne_zero hn, term_of_ne_zero hn, norm_div, norm_div]
    gcongr
    rw [convolution_def]
    have e : ∀ p ∈ n.divisorsAntidiagonal,
        ((n.divisors.card : ℝ)) ^ k ≤ (p.1.divisors.card : ℝ) ^ k * (p.2.divisors.card : ℝ) ^ k := by
      intro p hp
      rw [← mul_pow]
      have := tau_mul_le p.1 p.2
      rw [(Nat.mem_divisorsAntidiagonal.1 hp).1] at this
      gcongr
      exact_mod_cast this
    have e2 := Finset.sum_le_sum e
    rw [Finset.sum_const, card_dA, nsmul_eq_mul] at e2
    have e3 : (∑ p ∈ n.divisorsAntidiagonal,
        (p.1.divisors.card : ℂ) ^ k * (p.2.divisors.card : ℂ) ^ k) =
        ((∑ p ∈ n.divisorsAntidiagonal,
        (p.1.divisors.card : ℝ) ^ k * (p.2.divisors.card : ℝ) ^ k : ℝ) : ℂ) := by
      push_cast; rfl
    beta_reduce
    rw [e3, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow, Complex.norm_natCast,
      pow_succ, mul_comm]
    exact e2

lemma tau_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  obtain ⟨C, hC⟩ := (tau_pow_summable k).le_const_mul_rpow
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 one_ne_zero)
  refine ⟨C ^ (1 / (k : ℝ)), by positivity, fun n hn => ?_⟩
  have h1 := hC n (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [norm_pow, Complex.norm_natCast] at h1
  have h2 := Real.rpow_le_rpow (by positivity) h1 (z := 1 / (k : ℝ)) (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hk0.ne',
    Real.rpow_one, Real.mul_rpow hC0 (by positivity), ← Real.rpow_mul (by positivity)] at h2
  refine h2.trans ?_
  gcongr
  · rw [show (2 : ℂ).re = 2 by norm_num, mul_one_div, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hε] at hk; linarith

lemma ram_nonneg {a : ℕ → ℂ} (h : RamanujanBound a) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨C, by simpa using (norm_nonneg _).trans (hC 1 le_rfl), hC⟩

lemma ram_add {a b : ℕ → ℂ} (ha : RamanujanBound a) (hb : RamanujanBound b) :
    RamanujanBound (a + b) := by
  intro ε hε
  obtain ⟨C, hC⟩ := ha ε hε
  obtain ⟨D, hD⟩ := hb ε hε
  refine ⟨C + D, fun n hn => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (hC n hn) (hD n hn)

lemma ram_mul {a b : ℕ → ℂ} (ha : RamanujanBound a) (hb : RamanujanBound b) :
    RamanujanBound (convolution a b) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := ram_nonneg ha (ε / 2) (by positivity)
  obtain ⟨D, hD0, hD⟩ := ram_nonneg hb (ε / 2) (by positivity)
  obtain ⟨E, hE0, hE⟩ := tau_bound (ε / 2) (by positivity)
  refine ⟨E * (C * D), fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [convolution_def]
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ p ∈ n.divisorsAntidiagonal, ‖a p.1 * b p.2‖ ≤ C * D * (n : ℝ) ^ (ε / 2) := by
    intro p hp
    have hp' := Nat.mem_divisorsAntidiagonal.1 hp
    have h1 : 1 ≤ p.1 := Nat.one_le_iff_ne_zero.2 (by rintro h; simp [h] at hp'; omega)
    have h2 : 1 ≤ p.2 := Nat.one_le_iff_ne_zero.2 (by rintro h; simp [h] at hp'; omega)
    rw [norm_mul, ← hp'.1, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    calc _ ≤ (C * (p.1 : ℝ) ^ (ε / 2)) * (D * (p.2 : ℝ) ^ (ε / 2)) :=
          mul_le_mul (hC _ h1) (hD _ h2) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum e).trans ?_
  rw [Finset.sum_const, card_dA, nsmul_eq_mul]
  calc _ ≤ (E * (n : ℝ) ^ (ε / 2)) * (C * D * (n : ℝ) ^ (ε / 2)) := by
        gcongr; exact hE n hn
    _ = E * (C * D) * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hn1, add_halves]

lemma ram_log {a : ℕ → ℂ} (ha : RamanujanBound a) : RamanujanBound (logMul a) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := ram_nonneg ha (ε / 2) (by positivity)
  refine ⟨C / (ε / 2), fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_rpow_div hn1.le (ε := ε / 2) (by positivity)
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [logMul, norm_mul, Complex.natCast_log.symm, Complex.norm_real, Real.norm_of_nonneg hl0]
  calc _ ≤ ((n : ℝ) ^ (ε / 2) / (ε / 2)) * (C * (n : ℝ) ^ (ε / 2)) :=
        mul_le_mul hl (hC n hn) (norm_nonneg _) (by positivity)
    _ = C / (ε / 2) * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hn1, add_halves]

lemma ram_logs {a : ℕ → ℂ} (ha : RamanujanBound a) (m : ℕ) : RamanujanBound (logMul^[m] a) := by
  induction m with
  | zero => simpa
  | succ m ih => rw [Function.iterate_succ_apply']; exact ram_log ih

lemma ram_smul {a : ℕ → ℂ} (ha : RamanujanBound a) (c : ℂ) : RamanujanBound (c • a) := by
  intro ε hε
  obtain ⟨C, hC⟩ := ha ε hε
  refine ⟨‖c‖ * C, fun n hn => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n hn) (norm_nonneg _)

lemma ram_delta : RamanujanBound delta := by
  intro ε hε
  refine ⟨1, fun n hn => ?_⟩
  have : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  rw [one_mul]; refine le_trans ?_ this
  unfold delta; split_ifs <;> simp

lemma ram_summable {a : ℕ → ℂ} (ha : RamanujanBound a) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable a s := by
  obtain ⟨C, hC⟩ := ha ((s.re - 1) / 2) (by linarith)
  refine LSeriesSummable_of_le_const_mul_rpow (x := 1 + (s.re - 1) / 2) (by linarith)
    ⟨C, fun n hn => ?_⟩
  rw [add_sub_cancel_left]
  exact hC n (Nat.one_le_iff_ne_zero.2 hn)

lemma ram_absc {a : ℕ → ℂ} (ha : RamanujanBound a) {s : ℂ} (hs : 1 < s.re) :
    abscissaOfAbsConv a < s.re := by
  have : LSeriesSummable a (((1 + s.re) / 2 : ℝ) : ℂ) :=
    ram_summable ha (by rw [Complex.ofReal_re]; linarith)
  refine lt_of_le_of_lt this.abscissaOfAbsConv_le ?_
  rw [Complex.ofReal_re]
  exact_mod_cast (by linarith : (1 + s.re) / 2 < s.re)

/-- The key closure statement. -/
lemma polyClosure {u : ℕ} (L : Fin u → ℂ → ℂ) (a : Fin u → ℕ → ℂ)
    (ha : ∀ i, RamanujanBound (a i))
    (hL : ∀ i, ∀ s : ℂ, 1 < s.re → L i s = LSeries (a i) s) (P : MvPolynomial (Fin u × ℕ) ℂ) :
    ∃ b : ℕ → ℂ, RamanujanBound b ∧ ∀ s : ℂ, 1 < s.re → polyInDerivs L P s = LSeries b s := by
  unfold polyInDerivs
  have hX : ∀ x : Fin u × ℕ, ∃ b : ℕ → ℂ, RamanujanBound b ∧
      ∀ s : ℂ, 1 < s.re → iteratedDeriv x.2 (L x.1) s = LSeries b s := by
    intro x
    refine ⟨(-1 : ℂ) ^ x.2 • logMul^[x.2] (a x.1), ram_smul (ram_logs (ha _) _) _, fun s hs => ?_⟩
    have he : L x.1 =ᶠ[nhds s] LSeries (a x.1) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
      exact hL _ z hz
    rw [he.iteratedDeriv_eq, LSeries_iteratedDeriv _ (ram_absc (ha _) hs), LSeries_smul]
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c • delta, ram_smul ram_delta c, fun s hs => ?_⟩
    rw [LSeries_smul, LSeries_delta]; simp
  | add p q hp hq =>
    obtain ⟨b, hb, hb'⟩ := hp
    obtain ⟨d, hd, hd'⟩ := hq
    refine ⟨b + d, ram_add hb hd, fun s hs => ?_⟩
    rw [map_add, hb' s hs, hd' s hs, LSeries_add (ram_summable hb hs) (ram_summable hd hs)]
  | mul_X p x hp =>
    obtain ⟨b, hb, hb'⟩ := hp
    obtain ⟨d, hd, hd'⟩ := hX x
    refine ⟨convolution b d, ram_mul hb hd, fun s hs => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, hb' s hs, hd' s hs,
      LSeries_convolution' (ram_summable hb hs) (ram_summable hd hs)]

lemma lead {b : ℕ → ℂ} (hb : RamanujanBound b) {n₀ : ℕ} (h1 : 1 ≤ n₀)
    (h0 : ∀ n : ℕ, 1 ≤ n → n < n₀ → b n = 0) :
    ∃ K : ℝ, ∀ s : ℂ, 2 ≤ s.re →
      ‖(n₀ : ℂ) ^ s * LSeries b s - b n₀‖ ≤ K * ((n₀ : ℝ) / (n₀ + 1)) ^ s.re := by
  have hN : (0 : ℝ) < n₀ := by exact_mod_cast h1
  set r : ℝ := (n₀ : ℝ) / (n₀ + 1) with hr
  have hr0 : 0 < r := by positivity
  have hsum : Summable fun n => ‖term b 2 n‖ := (ram_summable hb (by norm_num)).norm
  set c : ℝ := (n₀ : ℝ) ^ (2 : ℝ) * r ^ (-2 : ℝ) with hc
  refine ⟨c * ∑' n, ‖term b 2 n‖, fun s hs => ?_⟩
  have hS := ram_summable hb (show 1 < s.re by linarith)
  have hne : (n₀ : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : (n₀ : ℂ) ^ s * LSeries b s - b n₀ =
      ∑' n, if n = n₀ then 0 else (n₀ : ℂ) ^ s * term b s n := by
    rw [LSeries, ← tsum_mul_left, (Summable.mul_left _ hS).tsum_eq_add_tsum_ite n₀,
      term_of_ne_zero (by omega), mul_div_cancel₀ _ (by simp [Complex.cpow_eq_zero_iff, hne]),
      add_sub_cancel_left]
  have key : ∀ n, ‖(if n = n₀ then 0 else (n₀ : ℂ) ^ s * term b s n : ℂ)‖ ≤
      c * r ^ s.re * ‖term b 2 n‖ := by
    intro n
    split_ifs with h
    · simp; positivity
    rcases Nat.lt_or_ge n n₀ with hlt | hge
    · have : term b s n = 0 := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [term_of_ne_zero hn, h0 n (by omega) hlt, zero_div]
      rw [this]; simp; positivity
    have hn : n ≠ 0 := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hle : (n₀ : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : n₀ + 1 ≤ n)
    rw [term_of_ne_zero hn, term_of_ne_zero hn, norm_mul, norm_div, norm_div,
      Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_natCast_cpow_of_pos (by omega),
      Complex.norm_natCast_cpow_of_pos (by omega), show (2 : ℂ).re = 2 by norm_num]
    have hq : ((n₀ : ℝ) / n) ^ (s.re - 2) ≤ r ^ (s.re - 2) := by
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      rw [hr]; gcongr
    rw [Real.rpow_sub (by positivity), Real.rpow_sub hr0, Real.div_rpow hN.le hn'.le,
      Real.div_rpow hN.le hn'.le] at hq
    have a1 : (0 : ℝ) < (n₀ : ℝ) ^ s.re := by positivity
    have a2 : (0 : ℝ) < (n : ℝ) ^ s.re := by positivity
    have a3 : (0 : ℝ) < (n₀ : ℝ) ^ (2 : ℝ) := by positivity
    have a4 : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by positivity
    have a5 : (0 : ℝ) < r ^ (2 : ℝ) := by positivity
    calc (n₀ : ℝ) ^ s.re * (‖b n‖ / (n : ℝ) ^ s.re)
        = ((n₀ : ℝ) ^ s.re / (n : ℝ) ^ s.re / ((n₀ : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ))) *
            ((n₀ : ℝ) ^ (2 : ℝ) * (‖b n‖ / (n : ℝ) ^ (2 : ℝ))) := by field_simp
      _ ≤ (r ^ s.re / r ^ (2 : ℝ)) * ((n₀ : ℝ) ^ (2 : ℝ) * (‖b n‖ / (n : ℝ) ^ (2 : ℝ))) := by
          gcongr
      _ = _ := by rw [hc, Real.rpow_neg hr0.le]; field_simp
  rw [e1]
  have := tsum_of_norm_bounded (hsum.mul_left (c * r ^ s.re)).hasSum key
  rw [tsum_mul_left] at this
  refine this.trans (le_of_eq (by ring))

end W506508

open W506508 OMA.S_mo_506508_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_506508_c2.main := by
  intro u L a ha hL P
  obtain ⟨b, hb, hF⟩ := polyClosure L a ha hL P
  refine ⟨b, hb, fun s hs => ⟨ram_summable hb hs, hF s hs⟩, ?_⟩
  by_cases hz : ∀ n : ℕ, 1 ≤ n → b n = 0
  · left
    intro s hs
    rw [hF s hs, LSeries_congr (g := 0) (fun {n} hn => hz n (Nat.one_le_iff_ne_zero.2 hn)) s]
    simp
  right
  push Not at hz
  classical
  have hsp := Nat.find_spec hz
  have hmin : ∀ n : ℕ, 1 ≤ n → n < Nat.find hz → b n = 0 := by
    intro n hn hlt
    by_contra hne
    exact Nat.find_min hz hlt ⟨hn, hne⟩
  generalize Nat.find hz = n₀ at hsp hmin
  obtain ⟨K, hK⟩ := lead hb hsp.1 hmin
  have hK' : ∀ s : ℂ, 2 ≤ s.re → ‖(n₀ : ℂ) ^ s * polyInDerivs L P s - b n₀‖ ≤
      K * ((n₀ : ℝ) / (n₀ + 1)) ^ s.re := by
    intro s hs
    rw [hF s (by linarith)]; exact hK s hs
  refine ⟨n₀, hsp.1, hsp.2, hmin, ⟨K, hK'⟩, ?_⟩
  have hN : (0 : ℝ) < n₀ := by exact_mod_cast hsp.1
  have hlim : Filter.Tendsto (fun x : ℝ => K * ((n₀ : ℝ) / (n₀ + 1)) ^ x) Filter.atTop (nhds (K * 0)) :=
    (tendsto_rpow_atTop_of_base_lt_one _ (by have : (0:ℝ) < (n₀ : ℝ) / (n₀ + 1) := by positivity
                                             linarith)
      (by rw [div_lt_one (by positivity)]; linarith)).const_mul K
  rw [mul_zero] at hlim
  have hev := hlim.eventually (gt_mem_nhds (norm_pos_iff.2 hsp.2))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max B 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun s hs h0 => ?_⟩
  have h1 := hK' s ((le_max_right _ _).trans hs)
  have h2 := hB s.re ((le_max_left _ _).trans hs)
  rw [h0, mul_zero, zero_sub, norm_neg] at h1
  exact absurd h1 (not_le.2 h2)
