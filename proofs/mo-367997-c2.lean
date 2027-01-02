import OMAStatements.S_mo_367997_c2

open Filter Real OMA.S_mo_367997_c2
open scoped Nat.Prime

namespace PrimeSplit

private lemma split_bounds {n : ℕ} (hn : 1 < n) : 0 < π n ∧ π n < n := by
  constructor
  · rw [Nat.pos_iff_ne_zero, Ne, Nat.primeCounting_eq_zero_iff]
    omega
  · have hs : Nat.primesLE n ⊆ Finset.Icc 2 n := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
    have := Finset.card_le_card hs
    rw [Nat.primesLE_card_eq_primeCounting] at this
    simp at this
    omega

private lemma base {i n : ℕ} (h : n ≤ i) : a i n = 1 := by
  rw [a]
  split <;> omega

private lemma step {i n : ℕ} (hi : 2 ≤ i) (h : i < n) :
    a i n = a i (π n) + a i (n - π n) := by
  rw [a]
  split <;> omega

/-- 每一步只有一个子问题的规模增加 1。 -/
private lemma slow {i : ℕ} (hi : 2 ≤ i) (n : ℕ) (hn : 0 < n) :
    a i n ≤ a i (n+1) ∧ a i (n+1) ≤ a i n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n + 1 ≤ i
    · rw [base (show n ≤ i by omega), base hs]
      omega
    obtain ⟨hp, hq⟩ := split_bounds (n := n+1) (by omega)
    by_cases he : n ≤ i
    · rw [base he, step hi (by omega : i < n+1),
        base (show π (n+1) ≤ i by omega), base (show n+1 - π (n+1) ≤ i by omega)]
      omega
    obtain ⟨hp', hq'⟩ := split_bounds (n := n) (by omega)
    have hsuc : π (n+1) = π n ∨ π (n+1) = π n + 1 := by
      change Nat.count Nat.Prime (n+1+1) = Nat.count Nat.Prime (n+1) ∨
        Nat.count Nat.Prime (n+1+1) = Nat.count Nat.Prime (n+1) + 1
      rw [Nat.count_succ Nat.Prime (n+1)]
      split <;> omega
    rw [step hi (by omega : i < n), step hi (by omega : i < n+1)]
    rcases hsuc with h | h
    · have := ih (n - π n) (by omega) (by omega)
      rw [h, show n+1 - π n = n - π n + 1 by omega]
      omega
    · have := ih (π n) hq' hp'
      rw [h, Nat.add_sub_add_right]
      omega

private lemma slopes {i : ℕ} (hi : 2 ≤ i) {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    a i m ≤ a i n ∧ a i n + m ≤ a i m + n := by
  induction n, h using Nat.le_induction with
  | base => omega
  | succ n h ih =>
    have := slow hi n (by omega)
    omega

private lemma size {i : ℕ} (hi : 2 ≤ i) {n : ℕ} (hn : 0 < n) : a i n ≤ n := by
  have h := (slopes hi (m := 1) (n := n) (by omega) (by omega)).2
  rw [base (by omega : 1 ≤ i)] at h
  omega

/-!
用三重对数衡量从 n 到 π(n) 的进度。它趋于无穷，而每次的差
至多为常数乘 π(n)/n。这正是下文每次可以缩小尾部区间的比例。
-/

private noncomputable def V (n : ℕ) : ℝ := log (log (log n))

private lemma V_top : Tendsto V atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma log_increment {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (log x - log y) * y ≤ x - y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have h' := (le_div_iff₀ hy).mp (show log x - log y + 1 ≤ x / y by linarith)
  linarith

private lemma prime_lower {n : ℕ} (hn : 1 < n) :
    (n : ℝ) ≤ 8 * (π n : ℝ) * log n := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ π n := by exact_mod_cast (split_bounds hn).1
  have hl : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
  have h : log ((n : ℝ) + 1) ≤ log 2 + log n := by
    rw [← log_mul (by norm_num) (by linarith : (n : ℝ) ≠ 0)]
    exact log_le_log (by positivity) (by linarith)
  have hpi := (div_le_iff₀ (log_pos hn')).mp (Chebyshev.pi_ge n)
  have hprod : log n ≤ (π n : ℝ) * log n := le_mul_of_one_le_left (log_pos hn').le hp
  have hhalf : (n : ℝ) * (1/2) ≤ (n : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
  linarith [log_pos hn']

private lemma V_step : ∀ᶠ n : ℕ in atTop,
    V n - V (π n) ≤ 64 * ((π n : ℝ) / n) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop 64),
    (ht.comp Nat.tendsto_primeCounting).eventually (eventually_ge_atTop 8)] with n hn hx hy
  change 64 ≤ log n at hx
  change 8 ≤ log (π n) at hy
  have hn0 : (0 : ℝ) < n := by positivity
  have hm0 : (0 : ℝ) < π n := by exact_mod_cast (split_bounds hn).1
  have hx0 : 0 < log n := by linarith
  have hy0 : 0 < log (π n) := by linarith
  have hmain := prime_lower hn
  have hdiff : log n - log (π n) ≤ log 8 + log (log n) := by
    have h := log_le_log hn0 hmain
    rw [log_mul (by positivity) hx0.ne', log_mul (by norm_num) hm0.ne'] at h
    linarith
  have hdouble : log n ≤ 2 * log (π n) := by
    have h := log_le_sub_one_of_pos (show 0 < log n / 4 by positivity)
    rw [log_div hx0.ne' (by norm_num)] at h
    linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 4),
      log_le_self (by norm_num : (0 : ℝ) ≤ 8)]
  have hd : log n - log (π n) ≤ 4 * log (log (π n)) := by
    have h := log_le_log hx0 hdouble
    rw [log_mul (by norm_num) hy0.ne'] at h
    linarith [log_le_log (by norm_num : (0 : ℝ) < 8) hy,
      log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ log (π n)),
      log_pos (show 1 < log (π n) by linarith)]
  have hy1 := log_pos (show 1 < log (π n) by linarith)
  have hv : (V n - V (π n)) * log (π n) ≤ 4 := by
    apply le_of_mul_le_mul_right _ hy1
    unfold V
    have h := log_increment (log_pos (show 1 < log n by linarith)) hy1
    linarith only [mul_le_mul_of_nonneg_right h hy0.le, log_increment hx0 hy0, hd]
  rw [← mul_div_assoc]
  refine (le_div_iff₀ hy0).mpr hv |>.trans ?_
  rw [div_le_div_iff₀ hy0 hn0]
  linarith only [hmain, mul_le_mul_of_nonneg_left hdouble hm0.le]

private lemma small_prime {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (π n : ℝ) ≤ ε / 8 * n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop ((log 4 + 1) / (ε/8))),
    eventually_gt_atTop 1] with n hu hl hn
  rw [Nat.floor_natCast] at hu
  change (log 4 + 1) / (ε / 8) ≤ log n at hl
  refine hu.trans ((div_le_iff₀ (log_pos (by exact_mod_cast hn : (1 : ℝ) < n))).mpr ?_)
  have h := (div_le_iff₀ (by positivity : 0 < ε/8)).mp hl
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

/-- 在 m 处超过原下界的余量，先沿较大的子问题传递。
超过 n 后，两个子问题都在 m 以上，从而可以保持改进后的斜率。 -/
private lemma improve {f : ℕ → ℝ} {n m : ℕ} {l ε : ℝ}
    (hm : 1 < m) (hmn : m = π n)
    (he : 0 < ε) (he1 : ε ≤ 1) (hl : l ≤ 1)
    (small : ∀ t ≥ m, (π t : ℝ) ≤ ε / 8 * t)
    (mono : ∀ t ≥ m, f m ≤ f t)
    (recf : ∀ t ≥ m, f t = f (π t) + f (t - π t))
    (low : ∀ k ≥ π m, l * k ≤ f k)
    (extra : (l + ε/2) * m ≤ f m) :
    ∀ t ≥ m, (l + ε/4 * ((m : ℝ)/n)) * t ≤ f t := by
  have hm0 : 0 < m := by omega
  have hn0 : (0 : ℝ) < n := by
    have : n ≠ 0 := by rintro rfl; simp at hmn; omega
    positivity
  have abs_gain : ∀ t ≥ m, l * t + ε/4 * m ≤ f t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      obtain ⟨hp, hq⟩ := split_bounds (n := t) (by omega)
      by_cases hlarge : m ≤ t - π t
      · have h₁ := ih (t - π t) (by omega) hlarge
        have h₂ := low (π t) (Nat.monotone_primeCounting ht)
        rw [Nat.cast_sub hq.le] at h₁
        rw [recf t ht]
        linarith only [h₁, h₂]
      · have hst := small t ht
        have hcross : (t : ℝ) < m + (π t : ℝ) := by
          exact_mod_cast (show t < m + π t by omega)
        have ht' : (m : ℝ) ≤ t := by exact_mod_cast ht
        have ht2 : (t : ℝ) ≤ 2 * m := by
          linarith only [hcross, hst, mul_le_mul_of_nonneg_right he1
            (Nat.cast_nonneg (α := ℝ) t), Nat.cast_nonneg (α := ℝ) m]
        have hdiff : (t : ℝ) - m ≤ ε/4 * m := by
          linarith only [hcross, hst, mul_le_mul_of_nonneg_left ht2 he.le]
        linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ht'),
          hdiff, extra, mono t ht]
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases htn : t ≤ n
    · have hrat : ((m : ℝ) / n) * t ≤ m := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast htn) (by positivity)
      linarith only [abs_gain t ht, mul_le_mul_of_nonneg_left hrat he.le]
    · obtain ⟨hp, hq⟩ := split_bounds (n := t) (by omega)
      have h₁ : m ≤ π t := hmn ▸ Nat.monotone_primeCounting (by omega : n ≤ t)
      have hhalf : π t + π t ≤ t := by
        have h : (π t : ℝ) + π t ≤ (t : ℝ) := by
          linarith only [small t ht, mul_le_mul_of_nonneg_right he1
            (Nat.cast_nonneg (α := ℝ) t), Nat.cast_nonneg (α := ℝ) t]
        exact_mod_cast h
      have h₂ := ih (t - π t) (by omega) (by omega)
      rw [Nat.cast_sub hq.le] at h₂
      rw [recf t ht]
      linarith only [ih (π t) hq h₁, h₂]

/-- 从 M 开始，所有正指标处的比值都在 [l,u] 中。 -/
private def Cover (i M : ℕ) (l u : ℝ) : Prop :=
  0 ≤ l ∧ u ≤ 1 ∧ ∀ t ≥ M, 0 < t → l * t ≤ (a i t : ℝ) ∧ (a i t : ℝ) ≤ u * t

private lemma Cover.ordered {i M : ℕ} {l u : ℝ} (h : Cover i M l u) : l ≤ u := by
  obtain ⟨h₁, h₂⟩ := h.2.2 (M+1) (by omega) (by omega)
  exact le_of_mul_le_mul_right (h₁.trans h₂) (by positivity)

private lemma unit_cover {i : ℕ} (hi : 2 ≤ i) (M : ℕ) : Cover i M 0 1 := by
  refine ⟨le_rfl, le_rfl, fun t _ ht => ?_⟩
  simp only [zero_mul, one_mul]
  exact ⟨by positivity, by exact_mod_cast size hi ht⟩

/-- 根据中点两侧的情形，对 aᵢ(t) 或 t - aᵢ(t) 应用同一引理。 -/
private lemma contract {i n m : ℕ} {l u ε : ℝ} (hi : 2 ≤ i) (him : i < m)
    (hmn : m = π n) (he : 0 < ε) (he1 : ε ≤ 1)
    (small : ∀ t ≥ m, (π t : ℝ) ≤ ε / 8 * t)
    (h : Cover i (π m) l u) (hgap : ε ≤ u - l) :
    ∃ L U : ℝ, Cover i m L U ∧ U - L ≤ u - l - ε/4 * ((m : ℝ)/n) := by
  have hm : 1 < m := by omega
  obtain ⟨hp, hq⟩ := split_bounds hm
  have hlo := h.1
  have hup := h.2.1
  have hle := h.ordered
  have bounds : ∀ t ≥ π m, l * t ≤ (a i t : ℝ) ∧ (a i t : ℝ) ≤ u * t :=
    fun t ht => h.2.2 t ht (by omega)
  have recA (t : ℕ) (ht : m ≤ t) :
      (a i t : ℝ) = a i (π t) + (a i (t - π t) : ℝ) := by
    exact_mod_cast step hi (show i < t by omega)
  let d := ε/4 * ((m : ℝ)/n)
  have hd : 0 ≤ d := by unfold d; positivity
  by_cases high : (l + ε/2) * m ≤ (a i m : ℝ)
  · have monoA (t : ℕ) (ht : m ≤ t) : (a i m : ℝ) ≤ a i t := by
      exact_mod_cast (slopes hi (by omega : 0 < m) ht).1
    have gain := improve (f := fun t => (a i t : ℝ)) hm hmn he he1 (hle.trans hup)
      small monoA recA (fun k hk => (bounds k hk).1) high
    refine ⟨l+d, u, ⟨add_nonneg hlo hd, hup, fun t ht _ =>
      ⟨gain t ht, (bounds t (by omega)).2⟩⟩, ?_⟩
    unfold d
    linarith
  · let b (t : ℕ) : ℝ := (t : ℝ) - a i t
    have monoB (t : ℕ) (ht : m ≤ t) : b m ≤ b t := by
      have hs : (a i t : ℝ) + m ≤ (a i m : ℝ) + t := by
        exact_mod_cast (slopes hi (by omega : 0 < m) ht).2
      unfold b
      linarith
    have recB (t : ℕ) (ht : m ≤ t) : b t = b (π t) + b (t - π t) := by
      unfold b
      rw [recA t ht, Nat.cast_sub (split_bounds (n := t) (by omega)).2.le]
      ring
    have lowB (k : ℕ) (hk : π m ≤ k) : (1-u) * k ≤ b k := by
      unfold b
      linarith only [(bounds k hk).2]
    have extraB : (1-u + ε/2) * m ≤ b m := by
      unfold b
      linarith only [high, mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg (α := ℝ) m)]
    have gain := improve hm hmn he he1 (by linarith : 1-u ≤ 1) small monoB recB lowB extraB
    refine ⟨l, u-d, ⟨hlo, by linarith, fun t ht _ => ⟨(bounds t (by omega)).1, ?_⟩⟩, ?_⟩
    · have g := gain t ht
      unfold b at g
      unfold d
      linarith only [g]
    · unfold d
      linarith

/-- 若所有尾部区间的宽度都至少为 ε，每次从 π(n) 到 n，
区间宽度的减少足以抵消 ε V(n) / 256 的增长。这与 V 无界矛盾。 -/
private lemma narrow {i : ℕ} (hi : 2 ≤ i) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ M : ℕ, ∃ l u : ℝ, Cover i M l u ∧ u - l < ε := by
  by_contra hno
  have wide (M : ℕ) (l u : ℝ) (h : Cover i M l u) : ε ≤ u - l :=
    le_of_not_gt fun hlt => hno ⟨M, l, u, h, hlt⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 (small_prime he)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_gt_atTop 1).and
    (V_step.and (Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (max (i+1) T)))))
  obtain ⟨C, hC⟩ := ((Set.finite_Iic N).image V).bddAbove
  have control (n : ℕ) : ∃ l u : ℝ, Cover i (π n) l u ∧
      ε * V n + 256 * (u-l) ≤ ε * C + 256 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : N ≤ n
      · obtain ⟨hn1, hv, hm⟩ := hN n hn
        obtain ⟨l, u, hc, hbound⟩ := ih (π n) (split_bounds hn1).2
        have hs : ∀ t ≥ π n, (π t : ℝ) ≤ ε / 8 * t :=
          fun t ht => hT t (by omega)
        obtain ⟨L, U, hnew, hgain⟩ := contract hi (by omega : i < π n) rfl he he1 hs hc
          (wide _ _ _ hc)
        refine ⟨L, U, hnew, ?_⟩
        linarith only [hbound, hgain, mul_le_mul_of_nonneg_left hv he.le]
      · have hvc : V n ≤ C := hC ⟨n, Set.mem_Iic.mpr (by omega), rfl⟩
        refine ⟨0, 1, unit_cover hi _, ?_⟩
        linarith only [mul_le_mul_of_nonneg_left hvc he.le]
  obtain ⟨n, hn⟩ := (V_top.eventually (eventually_gt_atTop ((ε * C + 256) / ε))).exists
  obtain ⟨l, u, hc, hbound⟩ := control n
  linarith only [(div_lt_iff₀ he).mp hn, hbound, hc.ordered]

private lemma convergence {i : ℕ} (hi : 2 ≤ i) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (a i n : ℝ) / n) atTop (nhds c) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε he
  obtain ⟨M, l, u, hc, hu⟩ := narrow hi (lt_min he zero_lt_one) (min_le_right _ _)
  have hwidth := hu.trans_le (min_le_left _ _)
  have hb (n : ℕ) (hn : M+1 ≤ n) : l ≤ (a i n : ℝ) / n ∧ (a i n : ℝ) / n ≤ u := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨h₁, h₂⟩ := hc.2.2 n (by omega) (by omega)
    exact ⟨(le_div_iff₀ hn0).mpr h₁, (div_le_iff₀ hn0).mpr h₂⟩
  refine ⟨M+1, fun m hm n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [(hb m hm).1, (hb m hm).2, (hb n hn).1, (hb n hn).2, hwidth]

end PrimeSplit

theorem OMA.solution : type_of% @OMA.S_mo_367997_c2.main := by
  intro i hi
  exact PrimeSplit.convergence hi
