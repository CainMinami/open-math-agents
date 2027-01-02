import OMAStatements.S_mo_259278_c3

/-!
Complete proof of all four conjectures from MathOverflow 259278
(https://mathoverflow.net/questions/259278), resolving the conditional statement
and omitted conjectures of mo-259278-c2 (from which the base, tower, and q-binomial
definitions are adapted).

Overview of the proof:
1. Base bijection and tower convergence to exp q.
2. Power series construction of the Poincare linearization H0(w) = exp q - sum b_n w^n
   with b_n > 0 from the differential equation q H'(qw) = alpha H'(w) H(qw), rescaled
   to H1(w) = H0(c w) matching the integer power tower.
3. Analytic continuation of H from ball 0 R to ball 0 (q^(-1) R) via a power series
   logarithm, reaching ball 0 (q^(-2)), with full Taylor expansion and value uniqueness.
4. Conjecture 1: q-binomial theorem interpolation plus the Hermite Cauchy integral
   remainder formula yields exponential convergence of the finite sums on ball 0 (q^(-2)).
5. Conjecture 2: periodicity with period 2 pi i / log q, explicit horizontal integral
   analytic continuation to the slit plane, and divergence to infinity at m + n tau (m <= -2).
6. Conjecture 3: positivity of the rescaled Taylor coefficients b_n c^n > 0 gives
   complete monotonicity of the real derivative on (-2, infinity).
7. Conjecture 4: Taylor integral remainder extends any completely monotone solution
   holomorphically and boundedly to Re(z) > -1, and a Blaschke product plus Maximum
   Modulus Principle argument yields uniqueness on (-2, infinity).
-/

namespace OMA.P_mo_259278_c3

open Filter Topology
open OMA.S_mo_259278_c3

/-! Section 1: Base bijection and tower convergence -/

lemma base_pos (q : ℝ) : 0 < base q := Real.exp_pos _

lemma alpha_pos {q : ℝ} (hq0 : 0 < q) : 0 < q / Real.exp q :=
  div_pos hq0 (Real.exp_pos q)

lemma base_rpow_eq_exp (q x : ℝ) : base q ^ x = Real.exp ((q / Real.exp q) * x) := by
  unfold base
  rw [← Real.exp_mul]

lemma base_cpow_eq_exp (q : ℝ) (z : ℂ) :
    (base q : ℂ) ^ z = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (base_pos q).ne')]
  rw [← Complex.ofReal_log (base_pos q).le]
  unfold base
  rw [Real.log_exp]

lemma base_bijection (a : ℝ) (ha1 : 1 < a) (ha2 : a < Real.exp (Real.exp (-1))) :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧ base q = a := by
  let g : ℝ → ℝ := fun x => x / Real.exp x
  have hg_cont : Continuous g := continuous_id.div Real.continuous_exp (fun x => (Real.exp_pos x).ne')
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((1 - x) / Real.exp x) x := fun x => by
    have h1 := (hasDerivAt_id x).div (Real.hasDerivAt_exp x) (Real.exp_pos x).ne'
    have heq : (1 * Real.exp x - id x * Real.exp x) / Real.exp x ^ 2 = (1 - x) / Real.exp x := by
      have hexp := (Real.exp_pos x).ne'
      simp only [id_eq]
      field_simp [hexp]
    rw [heq] at h1
    exact h1
  have hg_strict : StrictMonoOn g (Set.Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg_cont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hg_deriv x).deriv]
    exact div_pos (by linarith [hx.2]) (Real.exp_pos x)
  have hlog_pos : 0 < Real.log a := Real.log_pos ha1
  have hlog_lt : Real.log a < Real.exp (-1) := by
    have := Real.log_lt_log (by linarith) ha2
    rwa [Real.log_exp] at this
  have hmem : Real.log a ∈ Set.Icc (g 0) (g 1) := by
    simp only [g, zero_div, one_div, ← Real.exp_neg, Set.mem_Icc]
    exact ⟨hlog_pos.le, hlog_lt.le⟩
  obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem
  have hq0 : 0 < q := by
    by_contra h
    have hq_zero : q = 0 := le_antisymm (not_lt.mp h) hq_mem.1
    subst hq_zero
    simp [g] at hq_eq
    linarith
  have hq1 : q < 1 := by
    by_contra h
    have hq_one : q = 1 := le_antisymm hq_mem.2 (not_lt.mp h)
    subst hq_one
    simp [g, ← Real.exp_neg] at hq_eq
    linarith
  refine ⟨q, ⟨hq0, hq1, ?_⟩, ?_⟩
  · unfold base
    change Real.exp (g q) = a
    rw [hq_eq, Real.exp_log (by linarith)]
  · rintro q' ⟨hq'0, hq'1, hq'eq⟩
    have hq'_mem : q' ∈ Set.Icc 0 1 := ⟨hq'0.le, hq'1.le⟩
    have hgq' : g q' = g q := by
      have : Real.exp (g q') = Real.exp (g q) := by
        change base q' = Real.exp (g q)
        rw [hq'eq, hq_eq, Real.exp_log (by linarith)]
      exact Real.exp_injective this
    exact hg_strict.injOn hq'_mem hq_mem hgq'

lemma step_gt_self {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx0 : 0 < x) (hx : x < Real.exp q) :
    x < base q ^ x := by
  rw [base_rpow_eq_exp]
  have h1 : x / Real.exp q < 1 := (div_lt_one (Real.exp_pos q)).mpr hx
  have h2 : x / Real.exp q < Real.exp (q * (x / Real.exp q - 1)) := by
    have hlin : x / Real.exp q < 1 + q * (x / Real.exp q - 1) := by nlinarith
    exact lt_of_lt_of_le hlin (by linarith [Real.add_one_le_exp (q * (x / Real.exp q - 1))])
  have h3 : Real.exp (q * (x / Real.exp q - 1)) = Real.exp ((q / Real.exp q) * x) / Real.exp q := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [h3] at h2
  exact (div_lt_div_iff_of_pos_right (Real.exp_pos q)).mp h2

lemma step_lt_exp {q x : ℝ} (hq0 : 0 < q) (hx : x < Real.exp q) :
    base q ^ x < Real.exp q := by
  rw [base_rpow_eq_exp]
  have h : (q / Real.exp q) * x < q := by
    calc (q / Real.exp q) * x < (q / Real.exp q) * Real.exp q :=
          mul_lt_mul_of_pos_left hx (alpha_pos hq0)
      _ = q := div_mul_cancel₀ q (Real.exp_pos q).ne'
  exact Real.exp_lt_exp.mpr h

lemma tower_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ n : ℕ, 1 ≤ tower q n ∧ tower q n < Real.exp q := by
  intro n
  induction n with
  | zero =>
    simp only [tower, le_refl, true_and]
    exact Real.one_lt_exp_iff.mpr hq0
  | succ n ih =>
    simp only [tower]
    refine ⟨?_, step_lt_exp hq0 ih.2⟩
    have hgt := step_gt_self hq0 hq1 (by linarith [ih.1]) ih.2
    linarith [ih.1]

lemma tower_strictMono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : StrictMono (tower q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hb := tower_bounds hq0 hq1 n
  exact step_gt_self hq0 hq1 (by linarith [hb.1]) hb.2

lemma tower_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (tower q) atTop (𝓝 (Real.exp q)) := by
  have hmono : Monotone (tower q) := (tower_strictMono hq0 hq1).monotone
  have hbdd : BddAbove (Set.range (tower q)) :=
    ⟨Real.exp q, by rintro _ ⟨n, rfl⟩; exact (tower_bounds hq0 hq1 n).2.le⟩
  have hlim : Tendsto (tower q) atTop (𝓝 (⨆ n, tower q n)) :=
    tendsto_atTop_ciSup hmono hbdd
  set M := ⨆ n, tower q n
  have hM_ge : 1 ≤ M := by
    calc (1 : ℝ) = tower q 0 := rfl
      _ ≤ M := le_ciSup hbdd 0
  have hM_le : M ≤ Real.exp q := ciSup_le fun n => (tower_bounds hq0 hq1 n).2.le
  have hfix : base q ^ M = M := by
    have h1 : Tendsto (fun n => tower q (n + 1)) atTop (𝓝 M) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => base q ^ tower q n) atTop (𝓝 (base q ^ M)) := by
      have hcont : Continuous (fun x : ℝ => base q ^ x) := by
        simp_rw [base_rpow_eq_exp]
        exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
      exact (hcont.tendsto M).comp hlim
    exact tendsto_nhds_unique h2 h1
  have hMeq : M = Real.exp q := by
    by_contra hne
    have hlt : M < Real.exp q := lt_of_le_of_ne hM_le hne
    have := step_gt_self hq0 hq1 (by linarith) hlt
    linarith
  rwa [hMeq] at hlim

/-! Section 2: Power series construction of H0 and H1 -/

noncomputable def coeffB (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    ((q / Real.exp q) / (((n + 2 : ℕ) : ℝ) * q * (1 - q ^ (n + 1)))) *
      ∑ k ∈ (Finset.Ico 1 (n + 2)).attach,
        have _ := (Finset.mem_Ico.mp k.2).1
        have _ := (Finset.mem_Ico.mp k.2).2
        (k.1 : ℝ) * coeffB q k.1 * coeffB q (n + 2 - k.1) * q ^ (n + 2 - k.1)
termination_by n => n

lemma coeffB_zero (q : ℝ) : coeffB q 0 = 0 := by rw [coeffB]
lemma coeffB_one (q : ℝ) : coeffB q 1 = 1 := by rw [coeffB]
lemma coeffB_add_two (q : ℝ) (n : ℕ) :
    coeffB q (n + 2) =
      ((q / Real.exp q) / (((n + 2 : ℕ) : ℝ) * q * (1 - q ^ (n + 1)))) *
        ∑ k ∈ Finset.Ico 1 (n + 2),
          (k : ℝ) * coeffB q k * coeffB q (n + 2 - k) * q ^ (n + 2 - k) := by
  rw [coeffB]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (n + 2))
    (fun k => (k : ℝ) * coeffB q k * coeffB q (n + 2 - k) * q ^ (n + 2 - k))

lemma coeffB_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ∀ n : ℕ, 1 ≤ n → 0 < coeffB q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => rw [coeffB_one]; norm_num
    | m + 2 =>
      rw [coeffB_add_two]
      have hqpow : q ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)
      have hpref : 0 < (q / Real.exp q) / (((m + 2 : ℕ) : ℝ) * q * (1 - q ^ (m + 1))) := by
        apply div_pos (alpha_pos hq0)
        positivity
      apply mul_pos hpref
      apply Finset.sum_pos
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hk1 : 1 ≤ k := hk.1
        have hkm : 1 ≤ m + 2 - k := by omega
        have h1 := ih k (by omega) hk1
        have h2 := ih (m + 2 - k) (by omega) hkm
        positivity
      · exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

lemma sum_inv_sq_le_two (m : ℕ) : ∑ k ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : ∀ j : ℕ, 1 ≤ j →
        ∑ k ∈ Finset.Ico 1 (j + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (j : ℝ) := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ihj =>
        by_cases hj0 : j = 0
        · subst hj0
          norm_num
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1)]
          have hstep := ihj hj1
          have hpos1 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
          have hpos2 : (0 : ℝ) < (j + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          have htele : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
            push_cast
            rw [div_sub_div _ _ hpos1.ne' (by positivity)]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
    have h := hsub (m + 1) (by omega)
    have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

lemma sum_inv_sq_conv_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k : ℝ) ^ 2 * ((n - k : ℕ) : ℝ) ^ 2) ≤ 16 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      (1 : ℝ) / ((k : ℝ) ^ 2 * ((n - k : ℕ) : ℝ) ^ 2) ≤
        (4 / (n : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2 + 1 / ((n - k : ℕ) : ℝ) ^ 2) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
    have hsum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sub hk.2.le]; ring
    by_cases hhalf : (n : ℝ) ≤ 2 * (k : ℝ)
    · have h1 : (1 : ℝ) / (k : ℝ) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (1 : ℝ) / ((k : ℝ) ^ 2 * ((n - k : ℕ) : ℝ) ^ 2)
          = (1 / (k : ℝ) ^ 2) * (1 / ((n - k : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (4 / (n : ℝ) ^ 2) * (1 / ((n - k : ℕ) : ℝ) ^ 2) := by
            gcongr
        _ ≤ (4 / (n : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2 + 1 / ((n - k : ℕ) : ℝ) ^ 2) := by
            gcongr; linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 by positivity]
    · have hhalf2 : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by linarith
      have h1 : (1 : ℝ) / ((n - k : ℕ) : ℝ) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (1 : ℝ) / ((k : ℝ) ^ 2 * ((n - k : ℕ) : ℝ) ^ 2)
          = (1 / ((n - k : ℕ) : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2) := by ring
        _ ≤ (4 / (n : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2) := by gcongr
        _ ≤ (4 / (n : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2 + 1 / ((n - k : ℕ) : ℝ) ^ 2) := by
            gcongr; linarith [show (0 : ℝ) ≤ 1 / ((n - k : ℕ) : ℝ) ^ 2 by positivity]
  calc ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k : ℝ) ^ 2 * ((n - k : ℕ) : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Ico 1 n,
          (4 / (n : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2 + 1 / ((n - k : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (4 / (n : ℝ) ^ 2) *
          ((∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (k : ℝ) ^ 2) +
           (∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = (4 / (n : ℝ) ^ 2) * (2 * ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (k : ℝ) ^ 2) := by
        have hrev : ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) ^ 2 =
            ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (k : ℝ) ^ 2 := by
          apply Finset.sum_nbij (fun k => n - k)
          · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
          · intro a ha b hb hab; dsimp at hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
          · intro b hb; simp only [Finset.mem_coe, Finset.mem_Ico] at hb
            exact ⟨n - b, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp; omega⟩
          · intro k _; rfl
        rw [hrev]; ring
    _ ≤ (4 / (n : ℝ) ^ 2) * (2 * 2) := by
        gcongr
        have : n = (n - 1) + 1 := by omega
        rw [this]
        exact sum_inv_sq_le_two (n - 1)
    _ = 16 / (n : ℝ) ^ 2 := by ring

noncomputable def coeffK (q : ℝ) : ℝ := (q / Real.exp q) / (q * (1 - q))

lemma coeffK_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < coeffK q := by
  unfold coeffK
  apply div_pos (alpha_pos hq0)
  exact mul_pos hq0 (sub_pos.mpr hq1)

lemma coeffB_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ n : ℕ, 1 ≤ n → coeffB q n ≤ (16 * coeffK q) ^ (n - 1) / (n : ℝ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => rw [coeffB_one]; norm_num
    | m + 2 =>
      rw [coeffB_add_two]
      have hKpos : 0 < coeffK q := coeffK_pos hq0 hq1
      have h1q : 1 - q ≤ 1 - q ^ (m + 1) := by
        have : q ^ (m + 1) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
        rw [pow_one] at this
        linarith
      have hden_pos : 0 < ((m + 2 : ℕ) : ℝ) * q * (1 - q ^ (m + 1)) := by
        have : q ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
        positivity
      have hsum_le :
          ∑ k ∈ Finset.Ico 1 (m + 2),
            (k : ℝ) * coeffB q k * coeffB q (m + 2 - k) * q ^ (m + 2 - k) ≤
          ((m + 2 : ℕ) : ℝ) * (16 * coeffK q) ^ m *
            ∑ k ∈ Finset.Ico 1 (m + 2),
              (1 : ℝ) / ((k : ℝ) ^ 2 * ((m + 2 - k : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hbk := ih k (by omega) hk.1
        have hbnk := ih (m + 2 - k) (by omega) (by omega)
        have hbk_pos := (coeffB_pos hq0 hq1 k hk.1).le
        have hbnk_pos := (coeffB_pos hq0 hq1 (m + 2 - k) (by omega)).le
        have hqle : q ^ (m + 2 - k) ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hkle : (k : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hk.2.le
        have hexp : (k - 1) + (m + 2 - k - 1) = m := by omega
        calc (k : ℝ) * coeffB q k * coeffB q (m + 2 - k) * q ^ (m + 2 - k)
            ≤ (k : ℝ) * coeffB q k * coeffB q (m + 2 - k) * 1 := by gcongr
          _ ≤ ((m + 2 : ℕ) : ℝ) * ((16 * coeffK q) ^ (k - 1) / (k : ℝ) ^ 2) *
                ((16 * coeffK q) ^ (m + 2 - k - 1) / ((m + 2 - k : ℕ) : ℝ) ^ 2) := by
              rw [mul_one]
              gcongr
          _ = ((m + 2 : ℕ) : ℝ) * (16 * coeffK q) ^ m *
                (1 / ((k : ℝ) ^ 2 * ((m + 2 - k : ℕ) : ℝ) ^ 2)) := by
              have hpow : (16 * coeffK q) ^ (k - 1) * (16 * coeffK q) ^ (m + 2 - k - 1) =
                  (16 * coeffK q) ^ m := by
                rw [← pow_add, hexp]
              calc ((m + 2 : ℕ) : ℝ) * ((16 * coeffK q) ^ (k - 1) / (k : ℝ) ^ 2) *
                    ((16 * coeffK q) ^ (m + 2 - k - 1) / ((m + 2 - k : ℕ) : ℝ) ^ 2)
                  = ((m + 2 : ℕ) : ℝ) * ((16 * coeffK q) ^ (k - 1) * (16 * coeffK q) ^ (m + 2 - k - 1)) *
                      (1 / ((k : ℝ) ^ 2 * ((m + 2 - k : ℕ) : ℝ) ^ 2)) := by ring
                _ = ((m + 2 : ℕ) : ℝ) * (16 * coeffK q) ^ m *
                      (1 / ((k : ℝ) ^ 2 * ((m + 2 - k : ℕ) : ℝ) ^ 2)) := by rw [hpow]
      have hconv := sum_inv_sq_conv_le (m + 2) (by omega)
      have hpref_le : (q / Real.exp q) / (((m + 2 : ℕ) : ℝ) * q * (1 - q ^ (m + 1))) ≤
          coeffK q / ((m + 2 : ℕ) : ℝ) := by
        unfold coeffK
        rw [div_div, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hq_nn := hq0.le
        have hexp_nn := (Real.exp_pos q).le
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1q (mul_nonneg (mul_nonneg hq_nn hexp_nn) (mul_nonneg hm2.le hq_nn))]
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 (m + 2),
          (k : ℝ) * coeffB q k * coeffB q (m + 2 - k) * q ^ (m + 2 - k) := by
        apply Finset.sum_nonneg
        intro k hk
        rw [Finset.mem_Ico] at hk
        have h1 := (coeffB_pos hq0 hq1 k hk.1).le
        have h2 := (coeffB_pos hq0 hq1 (m + 2 - k) (by omega)).le
        positivity
      calc ((q / Real.exp q) / (((m + 2 : ℕ) : ℝ) * q * (1 - q ^ (m + 1)))) *
              ∑ k ∈ Finset.Ico 1 (m + 2),
                (k : ℝ) * coeffB q k * coeffB q (m + 2 - k) * q ^ (m + 2 - k)
          ≤ (coeffK q / ((m + 2 : ℕ) : ℝ)) *
              (((m + 2 : ℕ) : ℝ) * (16 * coeffK q) ^ m * (16 / ((m + 2 : ℕ) : ℝ) ^ 2)) := by
            apply mul_le_mul hpref_le (hsum_le.trans (mul_le_mul_of_nonneg_left hconv (by positivity)))
              hsum_nonneg (by positivity)
        _ = (16 * coeffK q) ^ (m + 1) / ((m + 2 : ℕ) : ℝ) ^ 2 := by
            have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [pow_succ]; field_simp; ring

/-- Term-by-term differentiation of a complex power series on `Metric.ball 0 R`. -/
lemma hasDerivAt_powerSeries {a : ℕ → ℂ} {R : ℝ}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖a n‖ * r ^ n))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (fun z : ℂ => ∑' n : ℕ, a n * z ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * a (n + 1) * w ^ n) w := by
  rw [Metric.mem_ball, dist_zero_right] at hw
  obtain ⟨r, hwr, hrR⟩ := exists_between hw
  obtain ⟨r', hrr', hr'R⟩ := exists_between hrR
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg w) hwr
  have hr'_pos : 0 < r' := lt_trans hr_pos hrr'
  have hratio : r / r' < 1 := (div_lt_one hr'_pos).mpr hrr'
  have hM : ∃ C : ℝ, ∀ n : ℕ, (n : ℝ) * (r / r') ^ n ≤ C := by
    have htend : Tendsto (fun n : ℕ => (n : ℝ) * (r / r') ^ n) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one (div_nonneg hr_pos.le hr'_pos.le) hratio
    obtain ⟨C, hC⟩ := htend.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := hM
  let u : ℕ → ℝ := fun n => (C / r) * (‖a n‖ * r' ^ n)
  have hu : Summable u := (hsum r' hr'_pos.le hr'R).mul_left (C / r)
  have hg : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      HasDerivAt (fun z => a n * z ^ n) (a n * ((n : ℂ) * y ^ (n - 1))) y := by
    intro n y _
    exact (hasDerivAt_pow n y).const_mul (a n)
  have hg' : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      ‖a n * ((n : ℂ) * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero, norm_zero, u]
      have hC0 : 0 ≤ C := by simpa using hC 0
      positivity
    | succ m =>
      simp only [Nat.add_sub_cancel, norm_mul, norm_pow, Complex.norm_natCast]
      have hyr : ‖y‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg y) hy.le m
      calc ‖a (m + 1)‖ * (((m + 1 : ℕ) : ℝ) * ‖y‖ ^ m)
          ≤ ‖a (m + 1)‖ * (((m + 1 : ℕ) : ℝ) * r ^ m) := by gcongr
        _ = ((((m + 1 : ℕ) : ℝ) * (r / r') ^ (m + 1)) / r) * (‖a (m + 1)‖ * r' ^ (m + 1)) := by
            rw [div_pow, pow_succ r, pow_succ r']
            field_simp [hr_pos.ne', hr'_pos.ne']
        _ ≤ (C / r) * (‖a (m + 1)‖ * r' ^ (m + 1)) := by
            gcongr; exact hC (m + 1)
  have hg0 : Summable (fun n => a n * (0 : ℂ) ^ n) := by
    apply (hsum 0 le_rfl (lt_trans hr_pos hrR)).of_norm_bounded
    intro n; simp [norm_mul, norm_pow]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr_pos) hg0
    (Metric.mem_ball.mpr (by simpa using hwr))
  have htsum_eq : (∑' n : ℕ, a n * ((n : ℂ) * w ^ (n - 1))) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * a (n + 1) * w ^ n := by
    have hsm : Summable (fun n : ℕ => a n * ((n : ℂ) * w ^ (n - 1))) :=
      hu.of_norm_bounded (fun n => hg' n w (Metric.mem_ball.mpr (by simpa using hwr)))
    rw [hsm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; ext n; ring
  rwa [htsum_eq] at hd

lemma hasDerivAt_powerSeries_shift {a : ℕ → ℂ} {R : ℝ}
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖a n‖ * r ^ n))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (fun z : ℂ => ∑' n : ℕ, a n * z ^ (n + 1))
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * a n * w ^ n) w := by
  let b : ℕ → ℂ := fun n => match n with | 0 => 0 | k + 1 => a k
  have hsum_b : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n => ‖b n‖ * r ^ n) := by
    intro r hr hrR
    rw [← summable_nat_add_iff 1]
    have h1 := (hsum r hr hrR).mul_right r
    have heq : (fun n : ℕ => ‖b (n + 1)‖ * r ^ (n + 1)) = (fun n : ℕ => ‖a n‖ * r ^ n * r) := by
      ext n; simp only [b, pow_succ]; ring
    rwa [heq]
  have h := hasDerivAt_powerSeries hsum_b hw
  have heq : (fun z : ℂ => ∑' n : ℕ, a n * z ^ (n + 1)) =ᶠ[𝓝 w]
      (fun z : ℂ => ∑' n : ℕ, b n * z ^ n) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hsb : Summable (fun n : ℕ => b n * z ^ n) :=
      (hsum_b ‖z‖ (norm_nonneg z) hz).of_norm_bounded (fun n => by simp [norm_pow])
    rw [hsb.tsum_eq_zero_add]
    simp [b]
  exact h.congr_of_eventuallyEq heq

noncomputable def H0 (q : ℝ) (w : ℂ) : ℂ :=
  (Real.exp q : ℂ) - ∑' n : ℕ, ((coeffB q (n + 1) : ℝ) : ℂ) * w ^ (n + 1)

lemma coeffB_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < (16 * coeffK q)⁻¹) :
    Summable (fun n : ℕ => ‖((coeffB q (n + 1) : ℝ) : ℂ)‖ * r ^ n) := by
  have hKpos : 0 < 16 * coeffK q := mul_pos (by norm_num) (coeffK_pos hq0 hq1)
  have hratio : 16 * coeffK q * r < 1 := by
    calc 16 * coeffK q * r < 16 * coeffK q * (16 * coeffK q)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hKpos.ne'
  have hgeom : Summable (fun n : ℕ => (16 * coeffK q * r) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hratio
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  rw [Complex.norm_real, Real.norm_of_nonneg (coeffB_pos hq0 hq1 (n + 1) (by omega)).le]
  have hle := coeffB_le hq0 hq1 (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hle
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hle2 : coeffB q (n + 1) ≤ (16 * coeffK q) ^ n := by
    calc coeffB q (n + 1) ≤ (16 * coeffK q) ^ n / ((n + 1 : ℕ) : ℝ) ^ 2 := hle
      _ ≤ (16 * coeffK q) ^ n / 1 := by gcongr
      _ = (16 * coeffK q) ^ n := div_one _
  calc coeffB q (n + 1) * r ^ n ≤ (16 * coeffK q) ^ n * r ^ n := by gcongr
    _ = (16 * coeffK q * r) ^ n := (mul_pow _ _ _).symm

lemma H0_hasDerivAt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (16 * coeffK q)⁻¹) :
    HasDerivAt (H0 q)
      (- ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * ((coeffB q (n + 1) : ℝ) : ℂ) * w ^ n) w := by
  unfold H0
  have h := hasDerivAt_powerSeries_shift (fun r hr0 hr => coeffB_summable hq0 hq1 hr0 hr) hw
  have hsub := (hasDerivAt_const w (Real.exp q : ℂ)).sub h
  rw [zero_sub] at hsub
  exact hsub

lemma H0_zero (q : ℝ) : H0 q 0 = (Real.exp q : ℂ) := by
  unfold H0
  simp [zero_pow (Nat.succ_ne_zero _)]

lemma H0_deriv_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    deriv (H0 q) 0 = -1 := by
  have hKpos : 0 < (16 * coeffK q)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (coeffK_pos hq0 hq1))
  have hd := H0_hasDerivAt hq0 hq1 (Metric.mem_ball_self hKpos)
  rw [hd.deriv]
  have htsum : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * ((coeffB q (n + 1) : ℝ) : ℂ) * (0 : ℂ) ^ n) = 1 := by
    rw [tsum_eq_single 0]
    · simp [coeffB_one]
    · intro b hb; simp [zero_pow hb]
  rw [htsum]

lemma H0_conj {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (w : ℂ) :
    H0 q (star w) = star (H0 q w) := by
  unfold H0
  simp only [star_sub, Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [Complex.conj_tsum]
  congr 1
  ext n
  simp [Complex.conj_ofReal]

lemma H0_func_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (16 * coeffK q)⁻¹) :
    H0 q ((q : ℂ) * w) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * H0 q w) := by
  set r0 : ℝ := (16 * coeffK q)⁻¹
  have hr0_pos : 0 < r0 := inv_pos.mpr (mul_pos (by norm_num) (coeffK_pos hq0 hq1))
  set α : ℂ := ((q / Real.exp q : ℝ) : ℂ)
  -- First prove the differential identity q * H0'(q*w) = α * H0'(w) * H0(q*w) on ball 0 r0
  have hdiff_id : ∀ z ∈ Metric.ball (0 : ℂ) r0,
      (q : ℂ) * deriv (H0 q) ((q : ℂ) * z) = α * deriv (H0 q) z * H0 q ((q : ℂ) * z) := by
    intro z hz
    have hqz : (q : ℂ) * z ∈ Metric.ball (0 : ℂ) r0 := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      calc q * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
        _ = ‖z‖ := one_mul _
        _ < r0 := hz
    rw [(H0_hasDerivAt hq0 hq1 hqz).deriv, (H0_hasDerivAt hq0 hq1 hz).deriv]
    rw [Metric.mem_ball, dist_zero_right] at hz
    -- Express both sides as power series in z
    let d : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) * ((coeffB q (n + 1) : ℝ) : ℂ) * z ^ n
    let e : ℕ → ℂ := fun n => match n with
      | 0 => (Real.exp q : ℂ)
      | k + 1 => - ((coeffB q (k + 1) : ℝ) : ℂ) * ((q : ℂ) * z) ^ (k + 1)
    have hsum_d_norm : Summable (fun n => ‖d n‖) := by
      obtain ⟨r, hzr, hrr0⟩ := exists_between hz
      have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
      have hratio : ‖z‖ / r < 1 := (div_lt_one hr_pos).mpr hzr
      have htend : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (‖z‖ / r) ^ n) atTop (𝓝 0) := by
        have h1 := tendsto_self_mul_const_pow_of_lt_one (div_nonneg (norm_nonneg z) hr_pos.le) hratio
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg z) hr_pos.le) hratio
        have h3 := h1.add h2
        simpa [add_mul] using h3
      obtain ⟨C, hC⟩ := htend.bddAbove_range
      apply ((coeffB_summable hq0 hq1 hr_pos.le hrr0).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro n
      simp only [d, norm_mul, norm_pow, Complex.norm_natCast]
      calc ((n + 1 : ℕ) : ℝ) * ‖((coeffB q (n + 1) : ℝ) : ℂ)‖ * ‖z‖ ^ n
          = (((n + 1 : ℕ) : ℝ) * (‖z‖ / r) ^ n) * (‖((coeffB q (n + 1) : ℝ) : ℂ)‖ * r ^ n) := by
              rw [div_pow]; field_simp [hr_pos.ne']
        _ ≤ C * (‖((coeffB q (n + 1) : ℝ) : ℂ)‖ * r ^ n) := by
              gcongr; exact hC ⟨n, rfl⟩
    have hsum_e_norm : Summable (fun n => ‖e n‖) := by
      rw [← summable_nat_add_iff 1]
      have hqz_lt : q * ‖z‖ < r0 := by
        calc q * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
          _ < r0 := by simpa using hz
      have h1 := (coeffB_summable hq0 hq1 (mul_nonneg hq0.le (norm_nonneg z)) hqz_lt).mul_right (q * ‖z‖)
      have heq : (fun n : ℕ => ‖e (n + 1)‖) =
          (fun n : ℕ => ‖((coeffB q (n + 1) : ℝ) : ℂ)‖ * (q * ‖z‖) ^ n * (q * ‖z‖)) := by
        ext n
        simp only [e, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        rw [pow_succ (q * ‖z‖), ← mul_assoc]
      rwa [heq]
    have hH0_eq : H0 q ((q : ℂ) * z) = ∑' n, e n := by
      unfold H0
      rw [hsum_e_norm.of_norm.tsum_eq_zero_add]
      simp only [e, sub_eq_add_neg]
      congr 1
      rw [← tsum_neg]
      congr 1; ext k; ring
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_d_norm hsum_e_norm
    rw [hH0_eq, mul_neg, mul_neg, neg_mul, neg_inj, mul_assoc, hprod]
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1
    ext n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => d i * e j) n]
    cases n with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, d, e, pow_zero, mul_one,
        Nat.cast_zero, zero_add, one_mul, α]
      push_cast
      have hexp_ne : (Real.exp q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos q).ne'
      field_simp [hexp_ne]
    | succ m =>
      -- Separate the j = 0 term (i = m + 1) from i ≤ m (j = m + 1 - i ≥ 1)
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, e, d]
      have hterm0 : α * (((m + 1 + 1 : ℕ) : ℂ) * ((coeffB q (m + 1 + 1) : ℝ) : ℂ) * z ^ (m + 1) * (Real.exp q : ℂ)) =
          (q : ℂ) * ((m + 2 : ℕ) : ℂ) * ((coeffB q (m + 2) : ℝ) : ℂ) * z ^ (m + 1) := by
        simp only [α]
        push_cast
        have hexp_ne : (Real.exp q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos q).ne'
        field_simp [hexp_ne]
        ring
      rw [mul_add, hterm0]
      -- Simplify the remaining sum using coeffB definition for m + 2
      have hrec : ((q : ℂ) ^ (m + 2) - (q : ℂ)) * ((m + 2 : ℕ) : ℂ) * ((coeffB q (m + 2) : ℝ) : ℂ) =
          - α * ∑ i ∈ Finset.range (m + 1),
              ((i + 1 : ℕ) : ℂ) * ((coeffB q (i + 1) : ℝ) : ℂ) *
                ((coeffB q (m + 1 - i) : ℝ) : ℂ) * (q : ℂ) ^ (m + 1 - i) := by
        have hcb : coeffB q (m + 2) =
            ((q / Real.exp q) / (((m + 2 : ℕ) : ℝ) * q * (1 - q ^ (m + 1)))) *
              ∑ k ∈ Finset.Ico 1 (m + 2),
                (k : ℝ) * coeffB q k * coeffB q (m + 2 - k) * q ^ (m + 2 - k) := coeffB_add_two q m
        have hsum_shift : ∑ k ∈ Finset.Ico 1 (m + 2),
              (k : ℝ) * coeffB q k * coeffB q (m + 2 - k) * q ^ (m + 2 - k) =
            ∑ i ∈ Finset.range (m + 1),
              ((i + 1 : ℕ) : ℝ) * coeffB q (i + 1) * coeffB q (m + 1 - i) * q ^ (m + 1 - i) := by
          apply Finset.sum_nbij (fun k => k - 1)
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro a ha b hb hab; dsimp at hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
          · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
            exact ⟨i + 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp⟩
          · intro k hk
            rw [Finset.mem_Ico] at hk
            have hk1 : k - 1 + 1 = k := by omega
            have hk2 : m + 1 - (k - 1) = m + 2 - k := by omega
            rw [hk1, hk2]
        rw [hsum_shift] at hcb
        have hden_ne : (((m + 2 : ℕ) : ℝ) * q * (1 - q ^ (m + 1))) ≠ 0 := by
          have : q ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
          positivity
        have hreal : (q ^ (m + 2) - q) * ((m + 2 : ℕ) : ℝ) * coeffB q (m + 2) =
            -(q / Real.exp q) * ∑ i ∈ Finset.range (m + 1),
              ((i + 1 : ℕ) : ℝ) * coeffB q (i + 1) * coeffB q (m + 1 - i) * q ^ (m + 1 - i) := by
          rw [hcb]
          have hfac : q ^ (m + 2) - q = -(q * (1 - q ^ (m + 1))) := by
            rw [pow_succ']; ring
          rw [hfac]
          have h1q_ne : 1 - q ^ (m + 1) ≠ 0 := by
            have : q ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega); linarith
          have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hexp_ne : Real.exp q ≠ 0 := (Real.exp_pos q).ne'
          field_simp [h1q_ne, hm2_ne, hexp_ne, hq0.ne']
        have hcast := congrArg (fun x : ℝ => (x : ℂ)) hreal
        push_cast at hcast
        simpa [α] using hcast
      -- Match the sum over range (m + 1)
      have hsum_eq :
          (∑ i ∈ Finset.range (m + 1),
            ((i + 1 : ℕ) : ℂ) * ((coeffB q (i + 1) : ℝ) : ℂ) * z ^ i *
              (match m + 1 - i with
              | 0 => (Real.exp q : ℂ)
              | k + 1 => -((coeffB q (k + 1) : ℝ) : ℂ) * ((q : ℂ) * z) ^ (k + 1))) =
          -(∑ i ∈ Finset.range (m + 1),
              ((i + 1 : ℕ) : ℂ) * ((coeffB q (i + 1) : ℝ) : ℂ) *
                ((coeffB q (m + 1 - i) : ℝ) : ℂ) * (q : ℂ) ^ (m + 1 - i)) * z ^ (m + 1) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        obtain ⟨k, hk⟩ : ∃ k, m + 1 - i = k + 1 := ⟨m - i, by omega⟩
        rw [hk]
        have hpow : z ^ i * ((q : ℂ) * z) ^ (k + 1) = (q : ℂ) ^ (k + 1) * z ^ (m + 1) := by
          rw [mul_pow, ← mul_assoc, mul_comm (z ^ i), mul_assoc, ← pow_add]
          congr 2; omega
        linear_combination (((i + 1 : ℕ) : ℂ) * ((coeffB q (i + 1) : ℝ) : ℂ) *
          (-((coeffB q (k + 1) : ℝ) : ℂ))) * hpow
      rw [hsum_eq]
      have hstep : (q : ℂ) * (((m + 1 + 1 : ℕ) : ℂ) * ((coeffB q (m + 1 + 1) : ℝ) : ℂ) * ((q : ℂ) * z) ^ (m + 1)) =
          (q : ℂ) ^ (m + 2) * ((m + 2 : ℕ) : ℂ) * ((coeffB q (m + 2) : ℝ) : ℂ) * z ^ (m + 1) := by
        rw [mul_pow, pow_succ (q : ℂ) (m + 1)]; ring
      rw [hstep]
      linear_combination hrec * z ^ (m + 1)
  -- Now integrate the differential identity on ball 0 r0
  let φ : ℂ → ℂ := fun z => H0 q ((q : ℂ) * z) * Complex.exp (-α * H0 q z)
  have hφ_deriv : ∀ z ∈ Metric.ball (0 : ℂ) r0, HasDerivAt φ 0 z := by
    intro z hz
    have hqz : (q : ℂ) * z ∈ Metric.ball (0 : ℂ) r0 := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      calc q * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
        _ < r0 := by simpa using hz
    have hd1 : HasDerivAt (fun u => H0 q ((q : ℂ) * u)) (deriv (H0 q) ((q : ℂ) * z) * (q : ℂ)) z := by
      have hH := H0_hasDerivAt hq0 hq1 hqz
      rw [← hH.deriv] at hH
      have hc := hH.comp z ((hasDerivAt_id z).const_mul (q : ℂ))
      simpa [Function.comp_def] using hc
    have hd2 : HasDerivAt (fun u => Complex.exp (-α * H0 q u))
        (Complex.exp (-α * H0 q z) * (-α * deriv (H0 q) z)) z := by
      have hH := (H0_hasDerivAt hq0 hq1 hz)
      rw [← hH.deriv] at hH
      exact (hH.const_mul (-α)).cexp
    have hd := hd1.mul hd2
    have hzero_val : deriv (H0 q) ((q : ℂ) * z) * (q : ℂ) * Complex.exp (-α * H0 q z) +
        H0 q ((q : ℂ) * z) * (Complex.exp (-α * H0 q z) * (-α * deriv (H0 q) z)) = 0 := by
      have hid := hdiff_id z hz
      linear_combination Complex.exp (-α * H0 q z) * hid
    rwa [hzero_val] at hd
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r0) := fun z hz =>
    (hφ_deriv z hz).differentiableAt.differentiableWithinAt
  have hφ_zero : ∀ z ∈ Metric.ball (0 : ℂ) r0, deriv φ z = 0 := fun z hz => (hφ_deriv z hz).deriv
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r0).isPreconnected hφ_diff hφ_zero hw (Metric.mem_ball_self hr0_pos)
  have hφ0 : φ 0 = 1 := by
    simp only [φ, mul_zero, H0_zero, α]
    have hmul : -((q / Real.exp q : ℝ) : ℂ) * (Real.exp q : ℂ) = -(q : ℂ) := by
      have hexp_ne : (Real.exp q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos q).ne'
      push_cast; field_simp [hexp_ne]
    rw [hmul, Complex.exp_neg, ← Complex.ofReal_exp, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos q).ne')]
  rw [hφ0] at hconst
  have hexp_mul : H0 q ((q : ℂ) * w) * Complex.exp (-α * H0 q w) * Complex.exp (α * H0 q w) =
      1 * Complex.exp (α * H0 q w) := congrArg (· * Complex.exp (α * H0 q w)) hconst
  rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at hexp_mul
  exact hexp_mul

/-! Section 3: Analytic continuation to `ball 0 (q ^ (-2 : ℝ))` -/

lemma holomorphic_log_on_ball {f : ℂ → ℂ} {R : ℝ} {c0 : ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) R, f w ≠ 0)
    (hf0 : f 0 = Complex.exp c0) :
    ∃ Lf : ℂ → ℂ, DifferentiableOn ℂ Lf (Metric.ball (0 : ℂ) R) ∧
      Lf 0 = c0 ∧ ∀ w ∈ Metric.ball (0 : ℂ) R, Complex.exp (Lf w) = f w := by
  let g : ℂ → ℂ := fun w => deriv f w / f w
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R) := hf.analyticOnNhd Metric.isOpen_ball
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) :=
    (hf_an.deriv.differentiableOn).div hf hne
  let a : ℕ → ℂ := fun n => ((Nat.factorial n : ℂ)⁻¹) * iteratedDeriv n g 0
  have ha_sum : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ => ‖a n‖ * r ^ n) := by
    intro r hr0 hrR
    obtain ⟨r', hrr', hr'R⟩ := exists_between hrR
    have hr'_pos : 0 < r' := lt_of_le_of_lt hr0 hrr'
    let r'nn : NNReal := ⟨r', hr'_pos.le⟩
    have hg_cl : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) r'nn) :=
      hg_diff.mono (Metric.closedBall_subset_ball hr'R)
    have hps := hg_cl.hasFPowerSeriesOnBall (show (0 : NNReal) < r'nn from hr'_pos)
    have hnorm : ∀ n : ℕ, ‖a n‖ ≤
        ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 r' θ)‖) * |r'|⁻¹ ^ n := by
      intro n
      have hfac := hps.factorial_smul (y := (1 : ℂ)) n
      have hiter : iteratedFDeriv ℂ n g 0 (fun _ => (1 : ℂ)) = iteratedDeriv n g 0 := by
        rw [iteratedDeriv_eq_iteratedFDeriv]
      rw [hiter] at hfac
      have ha_eq : a n = cauchyPowerSeries g 0 r'nn n (fun _ => (1 : ℂ)) := by
        simp only [a, ← hfac, nsmul_eq_mul]
        have hfn : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hfn]
      rw [ha_eq]
      have hle1 : ‖cauchyPowerSeries g 0 r'nn n (fun _ => (1 : ℂ))‖ ≤ ‖cauchyPowerSeries g 0 r'nn n‖ := by
        simpa using (cauchyPowerSeries g 0 r'nn n).le_opNorm (fun _ => (1 : ℂ))
      exact hle1.trans (norm_cauchyPowerSeries_le g 0 r'nn n)
    set C := (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 r' θ)‖
    have hratio : r / r' < 1 := (div_lt_one hr'_pos).mpr hrr'
    have hgeom := (summable_geometric_of_lt_one (div_nonneg hr0 hr'_pos.le) hratio).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hgeom
    calc ‖a n‖ * r ^ n ≤ (C * |r'|⁻¹ ^ n) * r ^ n := by gcongr; exact hnorm n
      _ = C * (r / r') ^ n := by
          rw [abs_of_pos hr'_pos, div_eq_mul_inv, mul_pow]; ring
  have hg_eq : ∀ w ∈ Metric.ball (0 : ℂ) R, (∑' n : ℕ, a n * w ^ n) = g w := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    obtain ⟨r', hwr', hr'R⟩ := exists_between hw
    have hr'_pos : 0 < r' := lt_of_le_of_lt (norm_nonneg w) hwr'
    let r'nn : NNReal := ⟨r', hr'_pos.le⟩
    have hg_cl : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) r'nn) :=
      hg_diff.mono (Metric.closedBall_subset_ball hr'R)
    have hps := hg_cl.hasFPowerSeriesOnBall (show (0 : NNReal) < r'nn from hr'_pos)
    have hw_eb : w ∈ Metric.eball (0 : ℂ) (r'nn : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right]
      exact ENNReal.coe_lt_coe.mpr hwr'
    have hsum := hps.hasSum_iteratedFDeriv hw_eb
    rw [zero_add] at hsum
    have heq : (fun n : ℕ => ((Nat.factorial n : ℂ)⁻¹) • iteratedFDeriv ℂ n g 0 (fun _ => w)) =
        (fun n : ℕ => a n * w ^ n) := by
      ext n
      simp only [smul_eq_mul, a, mul_assoc]
      congr 1
      have hsm := (iteratedFDeriv ℂ n g 0).map_smul_univ (fun _ => w) (fun _ => (1 : ℂ))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsm
      rw [hsm, ← iteratedDeriv_eq_iteratedFDeriv, mul_comm]
    rw [heq] at hsum
    exact hsum.tsum_eq
  let Lf : ℂ → ℂ := fun w => c0 + ∑' n : ℕ, (a n / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)
  have hL_sum : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ => ‖a n / ((n + 1 : ℕ) : ℂ)‖ * r ^ n) := by
    intro r hr0 hrR
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (ha_sum r hr0 hrR)
    rw [norm_div, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    gcongr
    exact div_le_self (norm_nonneg _) h1
  have hL_deriv : ∀ w ∈ Metric.ball (0 : ℂ) R, HasDerivAt Lf (g w) w := by
    intro w hw
    have hd := (hasDerivAt_powerSeries_shift hL_sum hw).const_add c0
    have hval : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * (a n / ((n + 1 : ℕ) : ℂ)) * w ^ n) = g w := by
      rw [← hg_eq w hw]
      congr 1; ext n
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn]
    rwa [hval] at hd
  refine ⟨Lf, fun w hw => (hL_deriv w hw).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · simp [Lf, zero_pow (Nat.succ_ne_zero _)]
  · intro w hw
    let ψ : ℂ → ℂ := fun z => f z * Complex.exp (-Lf z)
    have hψ_deriv : ∀ z ∈ Metric.ball (0 : ℂ) R, HasDerivAt ψ 0 z := by
      intro z hz
      have hfd : HasDerivAt f (deriv f z) z :=
        (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have hLd : HasDerivAt (fun u => Complex.exp (-Lf u)) (Complex.exp (-Lf z) * (-g z)) z :=
        (hL_deriv z hz).neg.cexp
      have hd := hfd.mul hLd
      have hzero_val : deriv f z * Complex.exp (-Lf z) + f z * (Complex.exp (-Lf z) * (-g z)) = 0 := by
        simp only [g]
        have hne_z := hne z hz
        field_simp [hne_z]
        ring
      rwa [hzero_val] at hd
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun z hz => (hψ_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hψ_deriv z hz).deriv) hw (Metric.mem_ball_self hR)
    have hψ0 : ψ 0 = 1 := by
      simp only [ψ, hf0, Lf, zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, add_zero]
      rw [Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero c0)]
    rw [hψ0] at hconst
    have hmul := congrArg (· * Complex.exp (Lf w)) hconst
    simp only [ψ, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at hmul
    exact hmul.symm

lemma local_inj_of_deriv_ne_zero {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hd0 : deriv f 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ Set.InjOn f (Metric.ball (0 : ℂ) δ) := by
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R) := hf.analyticOnNhd Metric.isOpen_ball
  have hd_cont : ContinuousAt (deriv f) 0 :=
    (hf_an.deriv 0 (Metric.mem_ball_self hR)).continuousAt
  set c := ‖deriv f 0‖
  have hc : 0 < c := norm_pos_iff.mpr hd0
  have hev := Metric.continuousAt_iff.mp hd_cont (c / 2) (half_pos hc)
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hev
  set δ := min R δ0
  have hδ_pos : 0 < δ := lt_min hR hδ0_pos
  refine ⟨δ, hδ_pos, min_le_left _ _, ?_⟩
  intro x hx y hy hxy
  let g : ℂ → ℂ := fun z => f z - deriv f 0 * z
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) δ, HasDerivWithinAt g (deriv f z - deriv f 0) (Metric.ball (0 : ℂ) δ) z := by
    intro z hz
    have hzR : z ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball (min_le_left _ _) hz
    have hfd : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hzR)).hasDerivAt
    have hgd := hfd.sub ((hasDerivAt_id z).const_mul (deriv f 0))
    rw [mul_one] at hgd
    exact hgd.hasDerivWithinAt
  have hg_bound : ∀ z ∈ Metric.ball (0 : ℂ) δ, ‖deriv f z - deriv f 0‖ ≤ c / 2 := by
    intro z hz
    have hz0 : dist z 0 < δ0 := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)
    exact (Complex.dist_eq (deriv f z) (deriv f 0) ▸ hδ0 hz0).le
  have hmvt := (convex_ball (0 : ℂ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound hx hy
  have hdiff : g y - g x = -(deriv f 0 * (y - x)) := by
    simp only [g, hxy]; ring
  rw [hdiff, norm_neg, norm_mul] at hmvt
  have hnorm0 : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

lemma H_unique_values {q R : ℝ} {H : ℂ → ℂ} {N : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hR : 0 < R)
    (hdiff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) R))
    (hd0 : deriv H 0 ≠ 0)
    (hfunc : ∀ w ∈ Metric.ball (0 : ℂ) R, H ((q : ℂ) * w) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * H w))
    (htower : ∀ m : ℕ, N ≤ m → (q : ℝ) ^ m < R → H ((q : ℂ) ^ m) = (tower q m : ℂ))
    (hN_in : (q : ℝ) ^ N < R) :
    (∀ w ∈ Metric.ball (0 : ℂ) R, H w = 0 → w = (q : ℂ)⁻¹) ∧
    (∀ m : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, H w = (tower q m : ℂ) → w = (q : ℂ) ^ m) := by
  obtain ⟨δ, hδ_pos, hδR, hinj⟩ := local_inj_of_deriv_ne_zero hR hdiff hd0
  have hpow_iter : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R →
      H w = (tower q m : ℂ) → ∀ k : ℕ, H ((q : ℂ) ^ k * w) = (tower q (m + k) : ℂ) := by
    intro m w hw hwm k
    induction k with
    | zero => simpa using hwm
    | succ k ih =>
      have hqkw : (q : ℂ) ^ k * w ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right] at hw ⊢
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        calc q ^ k * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact pow_le_one₀ hq0.le hq1.le
          _ < R := by simpa using hw
      have hstep := hfunc _ hqkw
      have hmul : (q : ℂ) * ((q : ℂ) ^ k * w) = (q : ℂ) ^ (k + 1) * w := by rw [pow_succ']; ring
      rw [hmul, ih] at hstep
      rw [hstep, show m + (k + 1) = (m + k) + 1 by omega, tower, base_rpow_eq_exp]
      rw [Complex.ofReal_exp, Complex.ofReal_mul]
  have hval : ∀ m : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, H w = (tower q m : ℂ) → w = (q : ℂ) ^ m := by
    intro m w hw hwm
    have htend1 : Tendsto (fun k : ℕ => q ^ (m + k)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat m)
      simpa [Function.comp_def, add_comm] using h
    have htend2 : Tendsto (fun k : ℕ => q ^ k * ‖w‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const ‖w‖
    have hev1 : ∀ᶠ k in atTop, q ^ (m + k) < δ := htend1.eventually (gt_mem_nhds hδ_pos)
    have hev2 : ∀ᶠ k in atTop, q ^ k * ‖w‖ < δ := htend2.eventually (gt_mem_nhds hδ_pos)
    have hev3 : ∀ᶠ k in atTop, N ≤ m + k := eventually_atTop.mpr ⟨N, fun k hk => by omega⟩
    obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
    have hmem1 : (q : ℂ) ^ (m + k) ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact hk1
    have hmem2 : (q : ℂ) ^ k * w ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact hk2
    have heq : H ((q : ℂ) ^ k * w) = H ((q : ℂ) ^ (m + k)) := by
      rw [hpow_iter m w hw hwm k, htower (m + k) hk3 (lt_of_lt_of_le hk1 hδR)]
    have harg := hinj hmem2 hmem1 heq
    rw [pow_add, mul_comm ((q : ℂ) ^ m)] at harg
    exact mul_left_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hq0.ne')) harg
  refine ⟨?_, hval⟩
  intro w hw hw0
  have hqw : (q : ℂ) * w ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    calc q * ‖w‖ ≤ 1 * ‖w‖ := by gcongr
      _ < R := by simpa using hw
  have h1 : H ((q : ℂ) * w) = (tower q 0 : ℂ) := by
    rw [hfunc w hw, hw0, mul_zero, Complex.exp_zero]; simp [tower]
  have hqw1 : (q : ℂ) * w = 1 := by simpa using hval 0 _ hqw h1
  have hqne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  calc w = (q : ℂ)⁻¹ * ((q : ℂ) * w) := by field_simp [hqne]
    _ = (q : ℂ)⁻¹ := by rw [hqw1, mul_one]

lemma extend_step {q R c : ℝ} {H : ℂ → ℂ} {N : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hR_pos : 0 < R) (hR_le : R ≤ q⁻¹) (hc : c ≠ 0)
    (hdiff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) R))
    (h0 : H 0 = (Real.exp q : ℂ))
    (hd0 : deriv H 0 = -(c : ℂ))
    (hfunc : ∀ w ∈ Metric.ball (0 : ℂ) R, H ((q : ℂ) * w) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * H w))
    (hconj : ∀ w ∈ Metric.ball (0 : ℂ) R, H (star w) = star (H w))
    (htower : ∀ m : ℕ, N ≤ m → (q : ℝ) ^ m < R → H ((q : ℂ) ^ m) = (tower q m : ℂ))
    (hN_in : (q : ℝ) ^ N < R) :
    ∃ H' : ℂ → ℂ,
      DifferentiableOn ℂ H' (Metric.ball (0 : ℂ) (q⁻¹ * R)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) R, H' w = H w) ∧
      H' 0 = (Real.exp q : ℂ) ∧
      deriv H' 0 = -(c : ℂ) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (q⁻¹ * R), H' ((q : ℂ) * w) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * H' w)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (q⁻¹ * R), H' (star w) = star (H' w)) ∧
      (∀ m : ℕ, N ≤ m → (q : ℝ) ^ m < q⁻¹ * R → H' ((q : ℂ) ^ m) = (tower q m : ℂ)) := by
  have hd0_ne : deriv H 0 ≠ 0 := by rw [hd0]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc)
  have hne : ∀ w ∈ Metric.ball (0 : ℂ) R, H w ≠ 0 := by
    intro w hw hw0
    have hweq := (H_unique_values hq0 hq1 hR_pos hdiff hd0_ne hfunc htower hN_in).1 w hw hw0
    rw [Metric.mem_ball, dist_zero_right, hweq, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hw
    linarith
  obtain ⟨LH, hLH_diff, hLH0, hLH_exp⟩ :=
    holomorphic_log_on_ball hR_pos hdiff hne (by rw [h0, Complex.ofReal_exp])
  set α : ℂ := ((q / Real.exp q : ℝ) : ℂ)
  have hα_ne : α ≠ 0 := Complex.ofReal_ne_zero.mpr (alpha_pos hq0).ne'
  let H' : ℂ → ℂ := fun w => α⁻¹ * LH ((q : ℂ) * w)
  have hball_map : ∀ w ∈ Metric.ball (0 : ℂ) (q⁻¹ * R), (q : ℂ) * w ∈ Metric.ball (0 : ℂ) R := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    calc q * ‖w‖ < q * (q⁻¹ * R) := mul_lt_mul_of_pos_left hw hq0
      _ = R := by field_simp [hq0.ne']
  have hH'_diff : DifferentiableOn ℂ H' (Metric.ball (0 : ℂ) (q⁻¹ * R)) := by
    intro w hw
    have h1 := hLH_diff ((q : ℂ) * w) (hball_map w hw)
    have h2 : DifferentiableAt ℂ LH ((q : ℂ) * w) :=
      h1.differentiableAt (Metric.isOpen_ball.mem_nhds (hball_map w hw))
    have h3 : DifferentiableAt ℂ (fun z => α⁻¹ * LH ((q : ℂ) * z)) w :=
      (h2.comp w (differentiableAt_id.const_mul (q : ℂ))).const_mul α⁻¹
    exact h3.differentiableWithinAt
  have hH'0 : H' 0 = (Real.exp q : ℂ) := by
    simp only [H', mul_zero, hLH0, α]
    push_cast
    have hexp_ne : (Real.exp q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos q).ne'
    field_simp [hexp_ne, Complex.ofReal_ne_zero.mpr hq0.ne']
  have hH'_eq : ∀ w ∈ Metric.ball (0 : ℂ) R, H' w = H w := by
    -- Show α * (H' w - H w) has derivative 0 on ball 0 R, since exp(α * H' w) = H(qw) = exp(α * H w)
    have hsub_deriv : ∀ z ∈ Metric.ball (0 : ℂ) R, HasDerivAt (fun u => H' u - H u) 0 z := by
      intro z hz
      have hz' : z ∈ Metric.ball (0 : ℂ) (q⁻¹ * R) := by
        apply Metric.ball_subset_ball _ hz
        calc R = 1 * R := (one_mul R).symm
          _ ≤ q⁻¹ * R := by gcongr; exact one_le_inv₀ hq0 |>.mpr hq1.le
      have hexp_eq : ∀ u ∈ Metric.ball (0 : ℂ) R, Complex.exp (α * (H' u - H u)) = 1 := by
        intro u hu
        have hu' : u ∈ Metric.ball (0 : ℂ) (q⁻¹ * R) := Metric.ball_subset_ball
          (by calc R = 1 * R := (one_mul R).symm
                _ ≤ q⁻¹ * R := by gcongr; exact (one_le_inv₀ hq0).mpr hq1.le) hu
        rw [mul_sub, Complex.exp_sub]
        have h1 : α * H' u = LH ((q : ℂ) * u) := mul_inv_cancel_left₀ hα_ne _
        rw [h1, hLH_exp _ (hball_map u hu'), hfunc u hu, div_self (Complex.exp_ne_zero _)]
      have hfd1 : HasDerivAt (fun u => H' u - H u) (deriv (fun u => H' u - H u) z) z :=
        ((hH'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz')).sub
          (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz))).hasDerivAt
      have hfd2 : HasDerivAt (fun u => Complex.exp (α * (H' u - H u)))
          (Complex.exp (α * (H' z - H z)) * (α * deriv (fun u => H' u - H u) z)) z :=
        (hfd1.const_mul α).cexp
      have hfd3 : HasDerivAt (fun u => Complex.exp (α * (H' u - H u))) 0 z :=
        (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hexp_eq)
      have hzero := hfd2.unique hfd3
      have hd_zero : deriv (fun u => H' u - H u) z = 0 := by
        have h1 : Complex.exp (α * (H' z - H z)) ≠ 0 := Complex.exp_ne_zero _
        rcases mul_eq_zero.mp hzero with h | h
        · exact absurd h h1
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h hα_ne
          · exact h
      rwa [hd_zero] at hfd1
    intro w hw
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun z hz => (hsub_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hsub_deriv z hz).deriv) hw (Metric.mem_ball_self hR_pos)
    rw [hH'0, h0, sub_self] at hconst
    exact sub_eq_zero.mp hconst
  have hH'_d0 : deriv H' 0 = -(c : ℂ) := by
    have hev : H' =ᶠ[𝓝 (0 : ℂ)] H :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR_pos)) hH'_eq
    rw [hev.deriv_eq, hd0]
  have hH'_func : ∀ w ∈ Metric.ball (0 : ℂ) (q⁻¹ * R),
      H' ((q : ℂ) * w) = Complex.exp (α * H' w) := by
    intro w hw
    have hqw : (q : ℂ) * w ∈ Metric.ball (0 : ℂ) R := hball_map w hw
    rw [hH'_eq _ hqw]
    have h1 : α * H' w = LH ((q : ℂ) * w) := mul_inv_cancel_left₀ hα_ne _
    rw [h1, hLH_exp _ hqw]
  have hH'_conj : ∀ w ∈ Metric.ball (0 : ℂ) (q⁻¹ * R), H' (star w) = star (H' w) := by
    -- Identity theorem on ball 0 (q⁻¹ * R)
    let K : ℂ → ℂ := fun w => star (H' (star w))
    have hK_diff : DifferentiableOn ℂ K (Metric.ball (0 : ℂ) (q⁻¹ * R)) := by
      intro w hw
      have hsw : star w ∈ Metric.ball (0 : ℂ) (q⁻¹ * R) := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      have hfd := (hH'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hsw)).hasDerivAt
      -- K has derivative star (deriv H' (star w)) at w
      have hKd : HasDerivAt K (star (deriv H' (star w))) w := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hfd
        have h2 : Tendsto (fun t : ℂ => star (t⁻¹ • (H' (star w + t) - H' (star w)))) (𝓝[≠] 0)
            (𝓝 (star (deriv H' (star w)))) :=
          (continuous_star.tendsto _).comp h1
        have h3 : Tendsto (fun t : ℂ => star t) (𝓝[≠] 0) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa using (continuous_star.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with t ht
          simpa using ht
        have h4 := h2.comp h3
        convert h4 using 1
        ext t
        simp [K, smul_eq_mul]
      exact hKd.differentiableAt.differentiableWithinAt
    have hR'_pos : 0 < q⁻¹ * R := mul_pos (inv_pos.mpr hq0) hR_pos
    have hEq := (hH'_diff.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hK_diff.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) (q⁻¹ * R)).isPreconnected
      (Metric.mem_ball_self hR'_pos)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR_pos)) fun z hz => by
        have hsz : star z ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using hz
        simp only [K, hH'_eq z hz, hH'_eq (star z) hsz, hconj z hz, star_star])
    intro w hw
    have := congrArg star (hEq hw)
    simpa [K] using this.symm
  have hH'_tower : ∀ m : ℕ, N ≤ m → (q : ℝ) ^ m < q⁻¹ * R → H' ((q : ℂ) ^ m) = (tower q m : ℂ) := by
    intro m hm _
    have hqm : (q : ℝ) ^ m < R := by
      calc (q : ℝ) ^ m ≤ (q : ℝ) ^ N := pow_le_pow_of_le_one hq0.le hq1.le hm
        _ < R := hN_in
    have hmem : (q : ℂ) ^ m ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact hqm
    rw [hH'_eq _ hmem, htower m hm hqm]
  exact ⟨H', hH'_diff, hH'_eq, hH'0, hH'_d0, hH'_func, hH'_conj, hH'_tower⟩

-- Glue A: Rescaling H0 -> H1, iterating extend_step to ball 0 (q ^ (-2)),
-- proving H (q^m) = tower q m for all m, H (q⁻¹) = 0, and H power series on ball 0 (q ^ (-2)).

lemma iteratedDeriv_powerSeries_zero {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ => ‖a n‖ * r ^ n)) :
    ∀ k : ℕ, iteratedDeriv k (fun z : ℂ => ∑' n : ℕ, a n * z ^ n) 0 = (Nat.factorial k : ℂ) * a k := by
  have hgen : ∀ k : ℕ, ∀ (a : ℕ → ℂ),
      (∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ => ‖a n‖ * r ^ n)) →
      iteratedDeriv k (fun z : ℂ => ∑' n : ℕ, a n * z ^ n) 0 = (Nat.factorial k : ℂ) * a k := by
    intro k
    induction k with
    | zero =>
      intro a _
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [zero_pow hn]
    | succ k ih =>
      intro a hsum_a
      rw [iteratedDeriv_succ']
      let a' : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) * a (n + 1)
      have hsum_a' : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ => ‖a' n‖ * r ^ n) := by
        intro r hr0 hrR
        obtain ⟨r', hrr', hr'R⟩ := exists_between hrR
        have hr'_pos : 0 < r' := lt_of_le_of_lt hr0 hrr'
        have hratio : r / r' < 1 := (div_lt_one hr'_pos).mpr hrr'
        have htend : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r / r') ^ n) atTop (𝓝 0) := by
          have h1 := tendsto_self_mul_const_pow_of_lt_one (div_nonneg hr0 hr'_pos.le) hratio
          have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hr'_pos.le) hratio
          simpa [add_mul] using h1.add h2
        obtain ⟨C, hC⟩ := htend.bddAbove_range
        have hshift : Summable (fun n : ℕ => ‖a (n + 1)‖ * r' ^ (n + 1)) :=
          (summable_nat_add_iff 1).mpr (hsum_a r' hr'_pos.le hr'R)
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hshift.mul_left (C / r'))
        simp only [a', norm_mul, Complex.norm_natCast]
        calc ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ * r ^ n
            = ((((n + 1 : ℕ) : ℝ) * (r / r') ^ n) / r') * (‖a (n + 1)‖ * r' ^ (n + 1)) := by
                rw [div_pow, pow_succ r']; field_simp [hr'_pos.ne']
          _ ≤ (C / r') * (‖a (n + 1)‖ * r' ^ (n + 1)) := by
                gcongr; exact hC ⟨n, rfl⟩
      have hev : deriv (fun z : ℂ => ∑' n : ℕ, a n * z ^ n) =ᶠ[𝓝 (0 : ℂ)]
          (fun z : ℂ => ∑' n : ℕ, a' n * z ^ n) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with w hw
        exact (hasDerivAt_powerSeries hsum_a hw).deriv
      rw [hev.iteratedDeriv_eq k, ih a' hsum_a']
      simp only [a', Nat.factorial_succ, Nat.cast_mul]
      ring
  intro k
  exact hgen k a hsum

-- Glue A (H_exists + H_taylor), Glue B (Conjecture 1), Glue C (T_full + singularities), Glue D (Conjectures 3 & 4)

lemma H_exists {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (H : ℂ → ℂ) (c : ℝ),
      0 < c ∧
      DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (q ^ (-2 : ℝ))) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)),
        H ((q : ℂ) * w) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * H w)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)), H (star w) = star (H w)) ∧
      (∀ m : ℕ, H ((q : ℂ) ^ m) = (tower q m : ℂ)) ∧
      H ((q : ℂ)⁻¹) = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)), H w = 0 → w = (q : ℂ)⁻¹) ∧
      (∀ m : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)), H w = (tower q m : ℂ) → w = (q : ℂ) ^ m) ∧
      (∀ r : ℝ, 0 ≤ r → r < q ^ (-2 : ℝ) →
        Summable (fun n : ℕ => coeffB q (n + 1) * c ^ (n + 1) * r ^ (n + 1))) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)),
        H w = (Real.exp q : ℂ) - ∑' n : ℕ, ((coeffB q (n + 1) * c ^ (n + 1) : ℝ) : ℂ) * w ^ (n + 1)) := by
  set r0 : ℝ := (16 * coeffK q)⁻¹ with hr0_def
  have hr0_pos : 0 < r0 := inv_pos.mpr (mul_pos (by norm_num) (coeffK_pos hq0 hq1))
  -- Step 1: On [0, r0/2], x ↦ (H0 q (x : ℂ)).re is continuous, equals exp q at 0, and < exp q at r0/2
  let h0R : ℝ → ℝ := fun x => (H0 q (x : ℂ)).re
  have hh0R_val : ∀ x : ℝ, 0 ≤ x → x < r0 →
      h0R x = Real.exp q - ∑' n : ℕ, coeffB q (n + 1) * x ^ (n + 1) := by
    intro x hx0 hxr0
    have hsumm : Summable (fun n : ℕ => coeffB q (n + 1) * x ^ (n + 1)) := by
      have h1 := (coeffB_summable hq0 hq1 hx0 hxr0).mul_right x
      refine h1.congr fun n => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (coeffB_pos hq0 hq1 (n + 1) (by omega)).le, pow_succ]
      ring
    have heq : (∑' n : ℕ, ((coeffB q (n + 1) : ℝ) : ℂ) * (x : ℂ) ^ (n + 1)) =
        ((∑' n : ℕ, coeffB q (n + 1) * x ^ (n + 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      congr 1; ext n; simp [Complex.ofReal_pow, Complex.ofReal_mul]
    simp only [h0R, H0, heq]
    simp [Complex.exp_ofReal_re]
  have hh0R_half_lt : h0R (r0 / 2) < Real.exp q := by
    rw [hh0R_val (r0 / 2) (by linarith) (by linarith)]
    have hsumm : Summable (fun n : ℕ => coeffB q (n + 1) * (r0 / 2) ^ (n + 1)) := by
      have h1 := (coeffB_summable hq0 hq1 (r := r0 / 2) (by linarith) (by rw [← hr0_def]; linarith)).mul_right (r0 / 2)
      refine h1.congr fun n => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (coeffB_pos hq0 hq1 (n + 1) (by omega)).le, pow_succ]
      ring
    have hge : coeffB q 1 * (r0 / 2) ^ 1 ≤ ∑' n : ℕ, coeffB q (n + 1) * (r0 / 2) ^ (n + 1) :=
      hsumm.le_tsum 0 (fun n _ => mul_nonneg (coeffB_pos hq0 hq1 (n + 1) (by omega)).le (pow_nonneg (by linarith) _))
    rw [coeffB_one, one_mul, pow_one] at hge
    linarith
  have hh0R_cont : ContinuousOn h0R (Set.Icc 0 (r0 / 2)) := by
    have hdiff0 : DifferentiableOn ℂ (H0 q) (Metric.ball (0 : ℂ) r0) := fun w hw =>
      (H0_hasDerivAt hq0 hq1 hw).differentiableAt.differentiableWithinAt
    have hcomp : ContinuousOn (fun x : ℝ => H0 q (x : ℂ)) (Set.Icc 0 (r0 / 2)) :=
      hdiff0.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx => by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.1]
        linarith [hx.2])
    exact Complex.continuous_re.comp_continuousOn hcomp
  -- Pick N with h0R (r0 / 2) < tower q N < exp q
  have hev_tower := (tower_tendsto hq0 hq1).eventually (lt_mem_nhds hh0R_half_lt)
  obtain ⟨N, hN_gt⟩ := eventually_atTop.mp hev_tower
  have hN_lt : tower q N < Real.exp q := (tower_bounds hq0 hq1 N).2
  have hmem_iv : tower q N ∈ Set.Icc (h0R (r0 / 2)) (h0R 0) := by
    have h0eq : h0R 0 = Real.exp q := by simp only [h0R, Complex.ofReal_zero, H0_zero, Complex.ofReal_re]
    rw [h0eq]
    exact ⟨(hN_gt N le_rfl).le, hN_lt.le⟩
  obtain ⟨c0, hc0_mem, hc0_eq⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ r0 / 2) hh0R_cont hmem_iv
  have hc0_pos : 0 < c0 := by
    by_contra h
    have hc0_0 : c0 = 0 := le_antisymm (not_lt.mp h) hc0_mem.1
    subst hc0_0
    have h0eq : h0R 0 = Real.exp q := by simp only [h0R, Complex.ofReal_zero, H0_zero, Complex.ofReal_re]
    linarith
  have hc0_lt : c0 < r0 := lt_of_le_of_lt hc0_mem.2 (by linarith)
  -- Step 2: Rescale H1 w := H0 q (c * w) with c = c0 / q ^ N
  set c := c0 / q ^ N with hc_def
  have hc_pos : 0 < c := div_pos hc0_pos (pow_pos hq0 N)
  set r1 := r0 / c with hr1_def
  have hr1_pos : 0 < r1 := div_pos hr0_pos hc_pos
  have hqN_lt_r1 : q ^ N < r1 := by
    rw [hr1_def, lt_div_iff₀ hc_pos, hc_def, mul_div_cancel₀ _ (pow_pos hq0 N).ne']
    exact hc0_lt
  let H1 : ℂ → ℂ := fun w => H0 q ((c : ℂ) * w)
  have hH1_map : ∀ w ∈ Metric.ball (0 : ℂ) r1, (c : ℂ) * w ∈ Metric.ball (0 : ℂ) r0 := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    calc c * ‖w‖ < c * r1 := mul_lt_mul_of_pos_left hw hc_pos
      _ = r0 := mul_div_cancel₀ r0 hc_pos.ne'
  have hH1_diff : DifferentiableOn ℂ H1 (Metric.ball (0 : ℂ) r1) := fun w hw =>
    ((H0_hasDerivAt hq0 hq1 (hH1_map w hw)).comp w ((hasDerivAt_id w).const_mul (c : ℂ))).differentiableAt.differentiableWithinAt
  have hH1_0 : H1 0 = (Real.exp q : ℂ) := by simp [H1, H0_zero]
  have hH1_d0 : deriv H1 0 = -(c : ℂ) := by
    have h0 : HasDerivAt (H0 q) (-1) ((c : ℂ) * (0 : ℂ)) := by
      rw [mul_zero]
      have h := H0_hasDerivAt hq0 hq1 (Metric.mem_ball_self hr0_pos)
      rw [← h.deriv, H0_deriv_zero hq0 hq1] at h
      exact h
    have hlin : HasDerivAt (fun w : ℂ => (c : ℂ) * w) (c : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (c : ℂ)
    have h1 := h0.comp (0 : ℂ) hlin
    simpa [H1, Function.comp_def] using h1.deriv
  have hH1_func : ∀ w ∈ Metric.ball (0 : ℂ) r1,
      H1 ((q : ℂ) * w) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * H1 w) := by
    intro w hw
    have h1 := H0_func_eq hq0 hq1 (hH1_map w hw)
    have hmul : (q : ℂ) * ((c : ℂ) * w) = (c : ℂ) * ((q : ℂ) * w) := by ring
    simpa only [H1, hmul] using h1
  have hH1_conj : ∀ w ∈ Metric.ball (0 : ℂ) r1, H1 (star w) = star (H1 w) := by
    intro w _
    simp only [H1]
    rw [← H0_conj hq0 hq1]
    congr 1; simp [Complex.star_def]
  have hH1_qN : H1 ((q : ℂ) ^ N) = (tower q N : ℂ) := by
    have hmul : (c : ℂ) * (q : ℂ) ^ N = (c0 : ℂ) := by
      rw [hc_def]; push_cast; exact div_mul_cancel₀ _ (pow_ne_zero N (Complex.ofReal_ne_zero.mpr hq0.ne'))
    have him : (H0 q (c0 : ℂ)).im = 0 := by
      have hc := H0_conj hq0 hq1 (c0 : ℂ)
      have hsr : star (c0 : ℂ) = (c0 : ℂ) := by simp [Complex.star_def]
      rw [hsr] at hc
      have := congrArg Complex.im hc
      simp [Complex.star_def] at this
      linarith
    simp only [H1, hmul]
    apply Complex.ext
    · simpa [h0R] using hc0_eq
    · simpa using him
  have hH1_tower : ∀ m : ℕ, N ≤ m → (q : ℝ) ^ m < r1 → H1 ((q : ℂ) ^ m) = (tower q m : ℂ) := by
    intro m hm hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm hlt
    induction k with
    | zero => simpa using hH1_qN
    | succ k ih =>
      have hmem : (q : ℂ) ^ (N + k) ∈ Metric.ball (0 : ℂ) r1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_right N k)).trans_lt hqN_lt_r1
      have hstep := hH1_func _ hmem
      have hpow : (q : ℂ) * (q : ℂ) ^ (N + k) = (q : ℂ) ^ (N + (k + 1)) := by
        rw [show N + (k + 1) = (N + k) + 1 by omega, pow_succ']
      rw [hpow, ih] at hstep
      rw [hstep, show N + (k + 1) = (N + k) + 1 by omega, tower, base_rpow_eq_exp,
        Complex.ofReal_exp, Complex.ofReal_mul]
  -- Step 3: Iterate extend_step to reach radius ≥ q⁻¹, then one more step to q ^ (-2)
  have hiter : ∀ k : ℕ, ∃ (Hk : ℂ → ℂ),
      let Rk := min (q⁻¹) ((q⁻¹) ^ k * r1)
      DifferentiableOn ℂ Hk (Metric.ball (0 : ℂ) Rk) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (min (q⁻¹) r1), Hk w = H1 w) ∧
      Hk 0 = (Real.exp q : ℂ) ∧
      deriv Hk 0 = -(c : ℂ) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) Rk, Hk ((q : ℂ) * w) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * Hk w)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) Rk, Hk (star w) = star (Hk w)) ∧
      (∀ m : ℕ, N ≤ m → (q : ℝ) ^ m < Rk → Hk ((q : ℂ) ^ m) = (tower q m : ℂ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨H1, ?_, fun _ _ => rfl, hH1_0, hH1_d0, ?_, ?_, ?_⟩
      · exact hH1_diff.mono (Metric.ball_subset_ball (by simp [min_le_right]))
      · intro w hw; exact hH1_func w (Metric.ball_subset_ball (by simp [min_le_right]) hw)
      · intro w hw; exact hH1_conj w (Metric.ball_subset_ball (by simp [min_le_right]) hw)
      · intro m hm hlt; exact hH1_tower m hm (lt_of_lt_of_le hlt (by simp [min_le_right]))
    | succ k ih =>
      obtain ⟨Hk, hdiff, heq1, h0, hd0, hfunc, hconj, htow⟩ := ih
      set Rk := min (q⁻¹) ((q⁻¹) ^ k * r1)
      have hRk_pos : 0 < Rk := lt_min (inv_pos.mpr hq0) (mul_pos (pow_pos (inv_pos.mpr hq0) k) hr1_pos)
      have hRk_le : Rk ≤ q⁻¹ := min_le_left _ _
      have hqN_lt_Rk : q ^ N < Rk := by
        refine lt_min ?_ ?_
        · calc q ^ N ≤ 1 := pow_le_one₀ hq0.le hq1.le
            _ < q⁻¹ := one_lt_inv₀ hq0 |>.mpr hq1
        · have hge1 : 1 ≤ (q⁻¹) ^ k := one_le_pow₀ ((one_le_inv₀ hq0).mpr hq1.le)
          calc q ^ N < r1 := hqN_lt_r1
            _ = 1 * r1 := (one_mul r1).symm
            _ ≤ (q⁻¹) ^ k * r1 := by gcongr
      obtain ⟨Hk1, hd1, heq_k, h01, hd01, hf1, hc1, ht1⟩ :=
        extend_step hq0 hq1 hRk_pos hRk_le hc_pos.ne' hdiff h0 hd0 hfunc hconj htow hqN_lt_Rk
      have hsub : min (q⁻¹) ((q⁻¹) ^ (k + 1) * r1) ≤ q⁻¹ * Rk := by
        have h1 : min (q⁻¹) ((q⁻¹) ^ (k + 1) * r1) ≤ q⁻¹ * q⁻¹ := by
          have : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le
          calc min (q⁻¹) ((q⁻¹) ^ (k + 1) * r1) ≤ q⁻¹ := min_le_left _ _
            _ = q⁻¹ * 1 := (mul_one _).symm
            _ ≤ q⁻¹ * q⁻¹ := by gcongr
        have h2 : min (q⁻¹) ((q⁻¹) ^ (k + 1) * r1) ≤ q⁻¹ * ((q⁻¹) ^ k * r1) := by
          rw [← mul_assoc, ← pow_succ']
          exact min_le_right _ _
        simpa [Rk, mul_min_of_nonneg _ _ (inv_nonneg.mpr hq0.le)] using le_min h1 h2
      have hmin_le : min (q⁻¹) r1 ≤ Rk := by
        apply min_le_min le_rfl
        have hge1 : 1 ≤ (q⁻¹) ^ k := one_le_pow₀ ((one_le_inv₀ hq0).mpr hq1.le)
        calc r1 = 1 * r1 := (one_mul r1).symm
          _ ≤ (q⁻¹) ^ k * r1 := by gcongr
      refine ⟨Hk1, hd1.mono (Metric.ball_subset_ball hsub), ?_, h01, hd01, ?_, ?_, ?_⟩
      · intro w hw
        rw [heq_k w (Metric.ball_subset_ball hmin_le hw), heq1 w hw]
      · intro w hw; exact hf1 w (Metric.ball_subset_ball hsub hw)
      · intro w hw; exact hc1 w (Metric.ball_subset_ball hsub hw)
      · intro m hm hlt; exact ht1 m hm (lt_of_lt_of_le hlt hsub)
  -- Pick k large enough that q⁻¹ ≤ (q⁻¹) ^ k * r1
  have hgt1 : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hgt1).eventually_ge_atTop (q⁻¹ / r1))
  obtain ⟨Hq1, hdq1, heq1, h0q1, hd0q1, hfq1, hcq1, htq1⟩ := hiter k
  have hmin_eq : min (q⁻¹) ((q⁻¹) ^ k * r1) = q⁻¹ := by
    apply min_eq_left
    have := (div_le_iff₀ hr1_pos).mp (hk k le_rfl)
    exact this
  rw [hmin_eq] at hdq1 hfq1 hcq1 htq1
  -- One final extend_step from q⁻¹ to q⁻¹ * q⁻¹ = q ^ (-2)
  have hqN_lt_q1 : q ^ N < q⁻¹ := lt_of_le_of_lt (pow_le_one₀ hq0.le hq1.le) hgt1
  obtain ⟨H, hH_diff, hH_eq_q1, hH0, hHd0, hH_func, hH_conj, hH_towN⟩ :=
    extend_step hq0 hq1 (inv_pos.mpr hq0) le_rfl hc_pos.ne' hdq1 h0q1 hd0q1 hfq1 hcq1 htq1 hqN_lt_q1
  have hq2_eq : q⁻¹ * q⁻¹ = q ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hq0.le, Real.rpow_natCast, sq, mul_inv]
  rw [hq2_eq] at hH_diff hH_func hH_conj hH_towN
  -- Step 4: Backwards induction for H (q^m) = tower q m for ALL m : ℕ, and H (q⁻¹) = 0
  have hH_real : ∀ x : ℝ, |x| < q ^ (-2 : ℝ) → (H (x : ℂ)).im = 0 := by
    intro x hx
    have hmem : (x : ℂ) ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx
    have hc := hH_conj (x : ℂ) hmem
    have hsr : star (x : ℂ) = (x : ℂ) := by simp [Complex.star_def]
    rw [hsr] at hc
    have := congrArg Complex.im hc
    simp [Complex.star_def] at this
    linarith
  have hH_all_tower : ∀ m : ℕ, H ((q : ℂ) ^ m) = (tower q m : ℂ) := by
    -- Downward induction from N
    have hdown : ∀ d : ℕ, ∀ m : ℕ, m + d = N → H ((q : ℂ) ^ m) = (tower q m : ℂ) := by
      intro d
      induction d with
      | zero =>
        intro m hm
        have hmeq : m = N := by omega
        rw [hmeq]
        have hlt : q ^ N < q ^ (-2 : ℝ) := by
          rw [← hq2_eq]
          calc q ^ N < q⁻¹ := hqN_lt_q1
            _ = q⁻¹ * 1 := (mul_one _).symm
            _ ≤ q⁻¹ * q⁻¹ := mul_le_mul_of_nonneg_left hgt1.le (inv_nonneg.mpr hq0.le)
        exact hH_towN N le_rfl hlt
      | succ d ih =>
        intro m hm
        have hsucc := ih (m + 1) (by omega)
        have hqm_lt : q ^ m < q ^ (-2 : ℝ) := by
          rw [← hq2_eq]
          calc q ^ m ≤ 1 := pow_le_one₀ hq0.le hq1.le
            _ < q⁻¹ * q⁻¹ := by nlinarith
        have hqm_mem : (q : ℂ) ^ m ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
          rw [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          exact hqm_lt
        have hfe := hH_func _ hqm_mem
        rw [← pow_succ', hsucc, tower, base_rpow_eq_exp, Complex.ofReal_exp, Complex.ofReal_mul] at hfe
        have him : (H ((q : ℂ) ^ m)).im = 0 := by
          rw [← Complex.ofReal_pow]
          exact hH_real (q ^ m) (by rw [abs_of_pos (pow_pos hq0 m)]; exact hqm_lt)
        have hre_eq : (H ((q : ℂ) ^ m)).re = tower q m := by
          have hexp_re : Real.exp ((q / Real.exp q) * (H ((q : ℂ) ^ m)).re) =
              Real.exp ((q / Real.exp q) * tower q m) := by
            have hnorm := congrArg (‖·‖) hfe
            simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.norm_exp_ofReal] at hnorm
            exact hnorm.symm
          exact mul_left_cancel₀ (alpha_pos hq0).ne' (Real.exp_injective hexp_re)
        apply Complex.ext
        · simpa using hre_eq
        · simpa using him
    intro m
    by_cases hle : m ≤ N
    · exact hdown (N - m) m (by omega)
    · have hlt : q ^ m < q ^ (-2 : ℝ) := by
        rw [← hq2_eq]
        calc q ^ m ≤ 1 := pow_le_one₀ hq0.le hq1.le
          _ < q⁻¹ * q⁻¹ := by nlinarith
      exact hH_towN m (by omega) hlt
  have hH_inv : H ((q : ℂ)⁻¹) = 0 := by
    have hlt : q⁻¹ < q ^ (-2 : ℝ) := by
      rw [← hq2_eq]; nlinarith
    have hmem : (q : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact hlt
    have hfe := hH_func _ hmem
    rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hq0.ne')] at hfe
    have h1 : H 1 = 1 := by simpa [tower] using hH_all_tower 0
    rw [h1] at hfe
    have him : (H ((q : ℂ)⁻¹)).im = 0 := by
      rw [← Complex.ofReal_inv]
      exact hH_real (q⁻¹) (by rw [abs_of_pos (inv_pos.mpr hq0)]; exact hlt)
    have hre : (H ((q : ℂ)⁻¹)).re = 0 := by
      have hnorm := congrArg (‖·‖) hfe
      simp only [norm_one, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hnorm
      have h0 : (q / Real.exp q) * (H ((q : ℂ)⁻¹)).re = 0 := Real.exp_injective (by simpa using hnorm.symm)
      exact (mul_eq_zero.mp h0).resolve_left (alpha_pos hq0).ne'
    apply Complex.ext <;> simp [hre, him]
  -- Step 5: Uniqueness of zeros and tower values on ball 0 (q ^ (-2))
  have hq2_pos : 0 < q ^ (-2 : ℝ) := by rw [← hq2_eq]; positivity
  have hd0_ne : deriv H 0 ≠ 0 := by rw [hHd0]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc_pos.ne')
  have hqN_lt_q2 : q ^ N < q ^ (-2 : ℝ) := by
    rw [← hq2_eq]
    have h1 : q ^ N ≤ 1 := pow_le_one₀ hq0.le hq1.le
    nlinarith
  have huniq := H_unique_values hq0 hq1 hq2_pos hH_diff hd0_ne hH_func (fun m _ _ => hH_all_tower m) hqN_lt_q2
  -- Step 6: Taylor expansion of H on ball 0 (q ^ (-2))
  have hH_eq_H1_nhds : H =ᶠ[𝓝 (0 : ℂ)] H1 := by
    have hr_min_pos : 0 < min (q⁻¹) r1 := lt_min (inv_pos.mpr hq0) hr1_pos
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_min_pos)] with w hw
    have hw_q1 : w ∈ Metric.ball (0 : ℂ) (q⁻¹) := Metric.ball_subset_ball (min_le_left _ _) hw
    rw [hH_eq_q1 w hw_q1, heq1 w hw]
  -- Express H1 as ∑' n, a n * w ^ n near 0 to identify iteratedDeriv n H 0
  let aH : ℕ → ℂ := fun n => match n with
    | 0 => (Real.exp q : ℂ)
    | k + 1 => - ((coeffB q (k + 1) * c ^ (k + 1) : ℝ) : ℂ)
  have haH_sum_r1 : ∀ r : ℝ, 0 ≤ r → r < r1 → Summable (fun n : ℕ => ‖aH n‖ * r ^ n) := by
    intro r hr0 hrr1
    rw [← summable_nat_add_iff 1]
    have hcr : c * r < r0 := by
      calc c * r < c * r1 := mul_lt_mul_of_pos_left hrr1 hc_pos
        _ = r0 := mul_div_cancel₀ r0 hc_pos.ne'
    have h1 := (coeffB_summable hq0 hq1 (mul_nonneg hc_pos.le hr0) hcr).mul_right (c * r)
    refine h1.congr fun n => ?_
    simp only [aH, norm_neg, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (coeffB_pos hq0 hq1 (n + 1) (by omega)).le (pow_nonneg hc_pos.le _)),
      Real.norm_of_nonneg (coeffB_pos hq0 hq1 (n + 1) (by omega)).le]
    rw [mul_pow, pow_succ c, pow_succ r]; ring
  have hH1_eq_aH : ∀ w ∈ Metric.ball (0 : ℂ) r1, H1 w = ∑' n : ℕ, aH n * w ^ n := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hsn : Summable (fun n : ℕ => aH n * w ^ n) :=
      (haH_sum_r1 ‖w‖ (norm_nonneg w) hw).of_norm_bounded (fun n => by simp [norm_pow])
    rw [hsn.tsum_eq_zero_add]
    simp only [aH, pow_zero, mul_one, H1, H0, sub_eq_add_neg]
    congr 1
    rw [← tsum_neg]
    congr 1; ext n; push_cast; rw [mul_pow]; ring
  have hiter_H : ∀ n : ℕ, ((Nat.factorial n : ℂ)⁻¹) * iteratedDeriv n H 0 = aH n := by
    intro n
    have hev : H =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ => ∑' k : ℕ, aH k * z ^ k) := by
      filter_upwards [hH_eq_H1_nhds, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr1_pos)] with z hz1 hz2
      rw [hz1, hH1_eq_aH z hz2]
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_powerSeries_zero hr1_pos haH_sum_r1 n]
    have hfn : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfn]
  have hH_sum_q2 : ∀ r : ℝ, 0 ≤ r → r < q ^ (-2 : ℝ) →
      Summable (fun n : ℕ => coeffB q (n + 1) * c ^ (n + 1) * r ^ (n + 1)) := by
    intro r hr0 hrq2
    obtain ⟨r', hrr', hr'q2⟩ := exists_between hrq2
    have hr'_pos : 0 < r' := lt_of_le_of_lt hr0 hrr'
    let r'nn : NNReal := ⟨r', hr'_pos.le⟩
    have hH_cl : DifferentiableOn ℂ H (Metric.closedBall (0 : ℂ) r'nn) :=
      hH_diff.mono (Metric.closedBall_subset_ball hr'q2)
    have hps := hH_cl.hasFPowerSeriesOnBall (show (0 : NNReal) < r'nn from hr'_pos)
    set C := (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖H (circleMap 0 r' θ)‖
    have hnorm_a : ∀ n : ℕ, ‖aH n‖ ≤ C * |r'|⁻¹ ^ n := by
      intro n
      have hfac := hps.factorial_smul (y := (1 : ℂ)) n
      have hiter_n := hiter_H n
      rw [iteratedDeriv_eq_iteratedFDeriv] at hiter_n
      have ha_eq : aH n = cauchyPowerSeries H 0 r'nn n (fun _ => (1 : ℂ)) := by
        rw [← hiter_n, ← hfac, nsmul_eq_mul]
        have hfn : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hfn]
      rw [ha_eq]
      have hle1 : ‖cauchyPowerSeries H 0 r'nn n (fun _ => (1 : ℂ))‖ ≤ ‖cauchyPowerSeries H 0 r'nn n‖ := by
        simpa using (cauchyPowerSeries H 0 r'nn n).le_opNorm (fun _ => (1 : ℂ))
      exact hle1.trans (norm_cauchyPowerSeries_le H 0 r'nn n)
    have hratio : r / r' < 1 := (div_lt_one hr'_pos).mpr hrr'
    have hgeom := ((summable_geometric_of_lt_one (div_nonneg hr0 hr'_pos.le) hratio).mul_left C).comp_injective Nat.succ_injective
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (coeffB_pos hq0 hq1 (n + 1) (by omega)).le (pow_nonneg hc_pos.le _)) (pow_nonneg hr0 _))
      (fun n => ?_) hgeom
    have hna := hnorm_a (n + 1)
    simp only [aH, norm_neg, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (coeffB_pos hq0 hq1 (n + 1) (by omega)).le (pow_nonneg hc_pos.le _))] at hna
    calc coeffB q (n + 1) * c ^ (n + 1) * r ^ (n + 1)
        ≤ (C * |r'|⁻¹ ^ (n + 1)) * r ^ (n + 1) := by gcongr
      _ = C * (r / r') ^ (n + 1) := by rw [abs_of_pos hr'_pos, div_eq_mul_inv, mul_pow]; ring
  have hH_tsum : ∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)),
      H w = (Real.exp q : ℂ) - ∑' n : ℕ, ((coeffB q (n + 1) * c ^ (n + 1) : ℝ) : ℂ) * w ^ (n + 1) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    obtain ⟨r', hwr', hr'q2⟩ := exists_between hw
    have hr'_pos : 0 < r' := lt_of_le_of_lt (norm_nonneg w) hwr'
    let r'nn : NNReal := ⟨r', hr'_pos.le⟩
    have hH_cl : DifferentiableOn ℂ H (Metric.closedBall (0 : ℂ) r'nn) :=
      hH_diff.mono (Metric.closedBall_subset_ball hr'q2)
    have hps := hH_cl.hasFPowerSeriesOnBall (show (0 : NNReal) < r'nn from hr'_pos)
    have hw_eb : w ∈ Metric.eball (0 : ℂ) (r'nn : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right]
      exact ENNReal.coe_lt_coe.mpr hwr'
    have hsum := hps.hasSum_iteratedFDeriv hw_eb
    rw [zero_add] at hsum
    have heq : (fun n : ℕ => ((Nat.factorial n : ℂ)⁻¹) • iteratedFDeriv ℂ n H 0 (fun _ => w)) =
        (fun n : ℕ => aH n * w ^ n) := by
      ext n
      simp only [smul_eq_mul]
      have hsm := (iteratedFDeriv ℂ n H 0).map_smul_univ (fun _ => w) (fun _ => (1 : ℂ))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsm
      rw [hsm, ← iteratedDeriv_eq_iteratedFDeriv]
      linear_combination w ^ n * hiter_H n
    rw [heq] at hsum
    have hts := hsum.tsum_eq.symm
    rw [hsum.summable.tsum_eq_zero_add] at hts
    simp only [aH, pow_zero, mul_one, neg_mul] at hts
    rw [tsum_neg, ← sub_eq_add_neg] at hts
    exact hts
  exact ⟨H, c, hc_pos, hH_diff, hH_func, hH_conj, hH_all_tower, hH_inv, huniq.1, huniq.2, hH_sum_q2, hH_tsum⟩

/-! Section 4: q-binomial interpolation and Hermite Cauchy integral convergence -/

noncomputable def seriesTermW (q : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1) ^ (n - k) * (q : ℂ) ^ ((n - k).choose 2) *
      qbinW q w n * qbin q n k * (tower q k : ℂ)

noncomputable def finiteSumW (q : ℝ) (N : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, seriesTermW q w n

lemma qfac_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : qfac q n ≠ 0 := by
  unfold qfac
  rw [Finset.prod_ne_zero_iff]
  intro i _
  have hlt : q ^ (i + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero i)
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
  have hpow : ((q : ℂ) ^ (i + 1)).re = q ^ (i + 1) := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  linarith

lemma qfac_zero (q : ℝ) : qfac q 0 = 1 := by simp [qfac]

lemma qfac_succ (q : ℝ) (n : ℕ) : qfac q (n + 1) = qfac q n * (1 - (q : ℂ) ^ (n + 1)) := by
  unfold qfac
  rw [Finset.prod_range_succ]

lemma qbin_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : qbin q n 0 = 1 := by
  simp only [qbin, qfac_zero, one_mul, Nat.sub_zero]
  exact div_self (qfac_ne_zero hq0 hq1 n)

lemma qbin_self {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : qbin q n n = 1 := by
  simp only [qbin, Nat.sub_self, qfac_zero, mul_one]
  exact div_self (qfac_ne_zero hq0 hq1 n)

lemma qbin_mul_qbin {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m n k : ℕ} (hkn : k ≤ n) (hnm : n ≤ m) :
    qbin q m n * qbin q n k = qbin q m k * qbin q (m - k) (n - k) := by
  unfold qbin
  have hsub : m - k - (n - k) = m - n := by omega
  rw [hsub]
  have h1 := qfac_ne_zero hq0 hq1 n
  have h2 := qfac_ne_zero hq0 hq1 k
  have h3 := qfac_ne_zero hq0 hq1 (m - n)
  have h4 := qfac_ne_zero hq0 hq1 (n - k)
  have h5 := qfac_ne_zero hq0 hq1 (m - k)
  field_simp [h1, h2, h3, h4, h5]

lemma qbin_pascal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {d j : ℕ} (hj0 : 1 ≤ j) (hjd : j ≤ d) :
    qbin q (d + 1) j = qbin q d j + (q : ℂ) ^ (d + 1 - j) * qbin q d (j - 1) := by
  cases j with
  | zero => omega
  | succ j' =>
    simp only [Nat.add_sub_cancel]
    unfold qbin
    have h1 : d + 1 - (j' + 1) = d - j' := by omega
    have h2 : d - j' = (d - (j' + 1)) + 1 := by omega
    rw [h1, h2, qfac_succ q d, qfac_succ q (d - (j' + 1)), qfac_succ q j']
    have hf1 := qfac_ne_zero hq0 hq1 j'
    have hf2 := qfac_ne_zero hq0 hq1 (d - (j' + 1))
    have hne1 : 1 - (q : ℂ) ^ (j' + 1) ≠ 0 := by
      have := qfac_ne_zero hq0 hq1 (j' + 1); rw [qfac_succ] at this; exact right_ne_zero_of_mul this
    have hne2 : 1 - (q : ℂ) ^ ((d - (j' + 1)) + 1) ≠ 0 := by
      have := qfac_ne_zero hq0 hq1 ((d - (j' + 1)) + 1); rw [qfac_succ] at this; exact right_ne_zero_of_mul this
    have hexp : (d - (j' + 1) + 1) + (j' + 1) = d + 1 := by omega
    field_simp [hf1, hf2, hne1, hne2]
    rw [← hexp, pow_add]
    ring

lemma qbin_theorem {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) (x : ℂ) :
    (∏ i ∈ Finset.range d, (1 - x * (q : ℂ) ^ i)) =
      ∑ j ∈ Finset.range (d + 1), (-1) ^ j * (q : ℂ) ^ (j.choose 2) * qbin q d j * x ^ j := by
  induction d with
  | zero =>
    simp [qbin_zero hq0 hq1]
  | succ d ih =>
    rw [Finset.prod_range_succ, ih, mul_sub, mul_one, Finset.sum_mul]
    have hR : ∑ j ∈ Finset.range (d + 1 + 1),
          (-1) ^ j * (q : ℂ) ^ (j.choose 2) * qbin q (d + 1) j * x ^ j =
        1 + (∑ j ∈ Finset.range d,
          (-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1).choose 2) * qbin q (d + 1) (j + 1) * x ^ (j + 1)) +
        (-1) ^ (d + 1) * (q : ℂ) ^ ((d + 1).choose 2) * x ^ (d + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp [qbin_zero hq0 hq1, qbin_self hq0 hq1, add_comm, add_left_comm, add_assoc]
    have hL1 : ∑ j ∈ Finset.range (d + 1), (-1) ^ j * (q : ℂ) ^ (j.choose 2) * qbin q d j * x ^ j =
        1 + ∑ j ∈ Finset.range d, (-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1).choose 2) * qbin q d (j + 1) * x ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp [qbin_zero hq0 hq1, add_comm]
    have hL2 : ∑ j ∈ Finset.range (d + 1),
          (-1) ^ j * (q : ℂ) ^ (j.choose 2) * qbin q d j * x ^ j * (x * (q : ℂ) ^ d) =
        (∑ j ∈ Finset.range d,
          (-1) ^ j * (q : ℂ) ^ (j.choose 2) * qbin q d j * x ^ j * (x * (q : ℂ) ^ d)) +
          (-1) ^ d * (q : ℂ) ^ (d.choose 2) * qbin q d d * x ^ d * (x * (q : ℂ) ^ d) :=
      Finset.sum_range_succ _ d
    rw [hR, hL1, hL2, qbin_self hq0 hq1]
    have hchoose : (d + 1).choose 2 = d.choose 2 + d := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have htop : -((-1 : ℂ) ^ d * (q : ℂ) ^ (d.choose 2) * 1 * x ^ d * (x * (q : ℂ) ^ d)) =
        (-1) ^ (d + 1) * (q : ℂ) ^ ((d + 1).choose 2) * x ^ (d + 1) := by
      rw [hchoose, pow_add, pow_succ (-1 : ℂ), pow_succ x]; ring
    have hmid :
        (∑ j ∈ Finset.range d,
          (-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1).choose 2) * qbin q d (j + 1) * x ^ (j + 1)) -
        (∑ j ∈ Finset.range d,
          (-1) ^ j * (q : ℂ) ^ (j.choose 2) * qbin q d j * x ^ j * (x * (q : ℂ) ^ d)) =
        ∑ j ∈ Finset.range d,
          (-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1).choose 2) * qbin q (d + 1) (j + 1) * x ^ (j + 1) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [qbin_pascal hq0 hq1 (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ d)]
      simp only [Nat.add_sub_cancel]
      have hcj : (j + 1).choose 2 = j.choose 2 + j := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      have hexp : j.choose 2 + d = (j + 1).choose 2 + (d - j) := by omega
      have hqpow : (q : ℂ) ^ (j.choose 2) * (q : ℂ) ^ d =
          (q : ℂ) ^ ((j + 1).choose 2) * (q : ℂ) ^ (d - j) := by
        rw [← pow_add, ← pow_add, hexp]
      have hpowx : x ^ j * x = x ^ (j + 1) := by rw [pow_succ]
      have hm1 : -((-1 : ℂ) ^ j) = (-1 : ℂ) ^ (j + 1) := by rw [pow_succ]; ring
      calc (-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1).choose 2) * qbin q d (j + 1) * x ^ (j + 1) -
            (-1) ^ j * (q : ℂ) ^ (j.choose 2) * qbin q d j * x ^ j * (x * (q : ℂ) ^ d)
          = (-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1).choose 2) * qbin q d (j + 1) * x ^ (j + 1) +
            (-((-1) ^ j)) * ((q : ℂ) ^ (j.choose 2) * (q : ℂ) ^ d) * qbin q d j * (x ^ j * x) := by ring
        _ = (-1) ^ (j + 1) * (q : ℂ) ^ ((j + 1).choose 2) *
              (qbin q d (j + 1) + (q : ℂ) ^ (d + 1 - (j + 1)) * qbin q d j) * x ^ (j + 1) := by
            rw [Nat.add_sub_add_right, hm1, hqpow, hpowx]; ring
    linear_combination hmid + htop

lemma qbin_alt_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), (-1) ^ j * (q : ℂ) ^ (j.choose 2) * qbin q d j) =
      if d = 0 then 1 else 0 := by
  have h := qbin_theorem hq0 hq1 d 1
  simp only [one_pow, mul_one, one_mul] at h
  rw [← h]
  cases d with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) (by simp)

lemma qbinW_pow_of_lt {q : ℝ} (hq0 : 0 < q) {m n : ℕ} (hmn : m < n) :
    qbinW q ((q : ℂ) ^ m) n = 0 := by
  unfold qbinW
  have h0 : (∏ i ∈ Finset.range n, (1 - (q : ℂ) ^ m / (q : ℂ) ^ i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hmn)
      (by rw [div_self (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hq0.ne')), sub_self])
  rw [h0, zero_div]

lemma qbinW_pow_of_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m n : ℕ} (hnm : n ≤ m) :
    qbinW q ((q : ℂ) ^ m) n = qbin q m n := by
  unfold qbinW qbin
  have hprod : qfac q (m - n) * (∏ i ∈ Finset.range n, (1 - (q : ℂ) ^ m / (q : ℂ) ^ i)) = qfac q m := by
    have hpow : ∀ i ∈ Finset.range n, 1 - (q : ℂ) ^ m / (q : ℂ) ^ i = 1 - (q : ℂ) ^ (m - i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub : m = (m - i) + i := by omega
      nth_rw 1 [hsub]
      rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero i (Complex.ofReal_ne_zero.mpr hq0.ne'))]
    rw [Finset.prod_congr rfl hpow]
    have hreidx : (∏ i ∈ Finset.range n, (1 - (q : ℂ) ^ (m - i))) =
        ∏ j ∈ Finset.Ico (m - n) m, (1 - (q : ℂ) ^ (j + 1)) := by
      apply Finset.prod_nbij (fun i => m - 1 - i)
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
      · intro a ha b hb hab; dsimp at hab; simp only [Finset.mem_coe, Finset.mem_range] at ha hb; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨m - 1 - j, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
      · intro i hi; rw [Finset.mem_range] at hi; congr 2; omega
    rw [hreidx]
    unfold qfac
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.prod_Ico_consecutive _ (Nat.zero_le _) (Nat.sub_le m n)]
  have h1 := qfac_ne_zero hq0 hq1 n
  have h2 := qfac_ne_zero hq0 hq1 (m - n)
  rw [← hprod]
  field_simp [h1, h2]

lemma finiteSumW_interpolates {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N m : ℕ} (hmN : m < N) :
    finiteSumW q N ((q : ℂ) ^ m) = (tower q m : ℂ) := by
  unfold finiteSumW seriesTermW
  have htrunc : ∑ n ∈ Finset.range N,
      ∑ k ∈ Finset.range (n + 1),
        (-1) ^ (n - k) * (q : ℂ) ^ ((n - k).choose 2) *
          qbinW q ((q : ℂ) ^ m) n * qbin q n k * (tower q k : ℂ) =
      ∑ n ∈ Finset.range (m + 1),
        ∑ k ∈ Finset.range (n + 1),
          (-1) ^ (n - k) * (q : ℂ) ^ ((n - k).choose 2) *
            qbin q m n * qbin q n k * (tower q k : ℂ) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hmN))]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_range] at hn
      apply Finset.sum_congr rfl
      intro k _
      rw [qbinW_pow_of_le hq0 hq1 (Nat.lt_succ_iff.mp hn)]
    · intro n _ hn
      rw [Finset.mem_range] at hn
      apply Finset.sum_eq_zero
      intro k _
      rw [qbinW_pow_of_lt hq0 (by omega)]
      ring
  rw [htrunc]
  -- Swap the order of summation over 0 ≤ k ≤ n ≤ m
  let F : ℕ → ℕ → ℂ := fun n k =>
    (-1) ^ (n - k) * (q : ℂ) ^ ((n - k).choose 2) * qbin q m n * qbin q n k * (tower q k : ℂ)
  have hswap : (∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1), F n k) =
      ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.Ico k (m + 1), F n k := by
    have h1 : ∀ n ∈ Finset.range (m + 1),
        ∑ k ∈ Finset.range (n + 1), F n k = ∑ k ∈ Finset.range (m + 1), if k ≤ n then F n k else 0 := by
      intro n hn
      rw [Finset.mem_range] at hn
      rw [← Finset.sum_filter]
      congr 1
      ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_filter]
    congr 1
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  change (∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1), F n k) = _
  rw [hswap]
  have hinner : ∀ k ∈ Finset.range (m + 1),
      ∑ n ∈ Finset.Ico k (m + 1), F n k = if k = m then (tower q m : ℂ) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp hk
    have hreidx : ∑ n ∈ Finset.Ico k (m + 1), F n k =
        (qbin q m k * (tower q k : ℂ)) *
          ∑ j ∈ Finset.range (m - k + 1), (-1) ^ j * (q : ℂ) ^ (j.choose 2) * qbin q (m - k) j := by
      rw [Finset.mul_sum]
      apply Finset.sum_nbij (fun n => n - k)
      · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; dsimp at hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨k + j, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp; omega⟩
      · intro n hn
        rw [Finset.mem_Ico] at hn
        simp only [F]
        have hmul := qbin_mul_qbin hq0 hq1 hn.1 (Nat.lt_succ_iff.mp hn.2)
        linear_combination ((-1) ^ (n - k) * (q : ℂ) ^ ((n - k).choose 2) * (tower q k : ℂ)) * hmul
    rw [hreidx, qbin_alt_sum hq0 hq1 (m - k)]
    by_cases hkeq : k = m
    · subst hkeq
      simp [qbin_self hq0 hq1]
    · have hne : m - k ≠ 0 := by omega
      simp [hne, hkeq]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp

/-- `finiteSumW q N` is represented by a polynomial of degree `< N`. -/
lemma exists_poly_finiteSumW (q : ℝ) (N : ℕ) :
    ∃ P : Polynomial ℂ, (N = 0 → P = 0) ∧ (0 < N → P.natDegree < N) ∧
      ∀ w : ℂ, P.eval w = finiteSumW q N w := by
  let qbinPoly : ℕ → Polynomial ℂ := fun n =>
    (Polynomial.C (qfac q n)⁻¹) *
      ∏ i ∈ Finset.range n, (1 - Polynomial.C (((q : ℂ) ^ i)⁻¹) * Polynomial.X)
  have hqbin_deg : ∀ n, (qbinPoly n).natDegree ≤ n := by
    intro n
    calc (qbinPoly n).natDegree
        ≤ (Polynomial.C (qfac q n)⁻¹).natDegree +
            (∏ i ∈ Finset.range n, (1 - Polynomial.C (((q : ℂ) ^ i)⁻¹) * Polynomial.X)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + ∑ i ∈ Finset.range n, (1 - Polynomial.C (((q : ℂ) ^ i)⁻¹) * Polynomial.X).natDegree := by
          rw [Polynomial.natDegree_C]
          gcongr
          exact Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i ∈ Finset.range n, 1 := by
          rw [zero_add]
          apply Finset.sum_le_sum
          intro i _
          calc (1 - Polynomial.C (((q : ℂ) ^ i)⁻¹) * Polynomial.X).natDegree
              ≤ max (1 : Polynomial ℂ).natDegree (Polynomial.C (((q : ℂ) ^ i)⁻¹) * Polynomial.X).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ max 0 1 := by
                rw [Polynomial.natDegree_one]
                apply max_le_max le_rfl
                calc (Polynomial.C (((q : ℂ) ^ i)⁻¹) * Polynomial.X).natDegree
                    ≤ (Polynomial.C (((q : ℂ) ^ i)⁻¹)).natDegree + Polynomial.X.natDegree :=
                      Polynomial.natDegree_mul_le
                  _ = 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
      _ = n := by simp
  have hqbin_eval : ∀ n w, (qbinPoly n).eval w = qbinW q w n := by
    intro n w
    simp only [qbinPoly, qbinW, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, div_eq_inv_mul]
  let P : Polynomial ℂ :=
    ∑ n ∈ Finset.range N,
      Polynomial.C (∑ k ∈ Finset.range (n + 1),
        (-1) ^ (n - k) * (q : ℂ) ^ ((n - k).choose 2) * qbin q n k * (tower q k : ℂ)) * qbinPoly n
  refine ⟨P, ?_, ?_, ?_⟩
  · intro hN; subst hN; simp [P]
  · intro hN
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hN, ?_⟩
    intro n hn
    rw [Finset.mem_range] at hn
    calc (Polynomial.C _ * qbinPoly n).natDegree
        ≤ (Polynomial.C _).natDegree + (qbinPoly n).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + n := by rw [Polynomial.natDegree_C]; gcongr; exact hqbin_deg n
      _ < N := by omega
  · intro w
    simp only [P, finiteSumW, seriesTermW, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, hqbin_eval]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- Divided difference of a polynomial `ω`: `ω(ζ) - ω(w) = (ζ - w) * ∑_{k < N} c_k(ζ) w^k`. -/
lemma poly_sub_eval_eq (ω : Polynomial ℂ) (N : ℕ) (hdeg : ω.natDegree ≤ N) (ζ w : ℂ) :
    ω.eval ζ - ω.eval w =
      (ζ - w) * ∑ k ∈ Finset.range N,
        (∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k)) * w ^ k := by
  have h1 : ω.eval ζ - ω.eval w = ∑ d ∈ Finset.range (N + 1), ω.coeff d * (ζ ^ d - w ^ d) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
        ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _; ring
  rw [h1]
  have h2 : ∑ d ∈ Finset.range (N + 1), ω.coeff d * (ζ ^ d - w ^ d) =
      (ζ - w) * ∑ d ∈ Finset.Ico 1 (N + 1), ω.coeff d * ∑ k ∈ Finset.range d, ζ ^ (d - 1 - k) * w ^ k := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, sub_self, mul_zero, add_zero]
    have hshift : ∑ d ∈ Finset.Ico 1 (N + 1), ω.coeff d * ∑ k ∈ Finset.range d, ζ ^ (d - 1 - k) * w ^ k =
        ∑ d ∈ Finset.range N, ω.coeff (d + 1) * ∑ k ∈ Finset.range (d + 1), ζ ^ (d - k) * w ^ k := by
      apply Finset.sum_nbij (fun d => d - 1)
      · intro d hd; rw [Finset.mem_Ico] at hd; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; dsimp at hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
      · intro d hd; simp only [Finset.mem_coe, Finset.mem_range] at hd
        exact ⟨d + 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp⟩
      · intro d hd; rw [Finset.mem_Ico] at hd
        have hd1 : d - 1 + 1 = d := by omega
        rw [hd1]
    rw [hshift, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    have hgeom : (ζ - w) * ∑ k ∈ Finset.range (d + 1), ζ ^ (d - k) * w ^ k = ζ ^ (d + 1) - w ^ (d + 1) := by
      have hg := geom_sum₂_mul ζ w (d + 1)
      -- (∑ i ∈ range (d+1), ζ^i * w^(d - i)) * (ζ - w) = ζ^(d+1) - w^(d+1)
      rw [← hg, mul_comm (ζ - w)]
      congr 1
      apply Finset.sum_nbij (fun k => d - k)
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; dsimp at hab; simp only [Finset.mem_coe, Finset.mem_range] at ha hb; omega
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
        exact ⟨d - i, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp; omega⟩
      · intro k hk; rw [Finset.mem_range] at hk
        simp only [Nat.add_sub_cancel]
        have : d - (d - k) = k := by omega
        rw [this]
    linear_combination ω.coeff (d + 1) * hgeom.symm
  rw [h2]
  congr 1
  -- Swap sums over 1 ≤ d ≤ N and 0 ≤ k < d
  have hswap : ∑ d ∈ Finset.Ico 1 (N + 1), ω.coeff d * ∑ k ∈ Finset.range d, ζ ^ (d - 1 - k) * w ^ k =
      ∑ k ∈ Finset.range N, (∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k)) * w ^ k := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hL : ∀ d ∈ Finset.Ico 1 (N + 1),
        ∑ k ∈ Finset.range d, ω.coeff d * (ζ ^ (d - 1 - k) * w ^ k) =
        ∑ k ∈ Finset.range N, if k < d then ω.coeff d * (ζ ^ (d - 1 - k) * w ^ k) else 0 := by
      intro d hd; rw [Finset.mem_Ico] at hd
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk; rw [Finset.mem_range] at hk
    rw [← Finset.sum_filter]
    have hset : Finset.filter (fun d => k < d) (Finset.Ico 1 (N + 1)) = Finset.Ico (k + 1) (N + 1) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hset]
    apply Finset.sum_congr rfl
    intro d _; ring
  exact hswap

/-- Hermite Cauchy integral error bound for `H w - finiteSumW q N w` on `‖w‖ ≤ r < q^(-2)`. -/
lemma hermite_cauchy_bound {q r : ℝ} {H : ℂ → ℂ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr0 : 0 ≤ r) (hr : r < q ^ (-2 : ℝ))
    (hdiff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (q ^ (-2 : ℝ))))
    (hinterp : ∀ m : ℕ, H ((q : ℂ) ^ m) = (tower q m : ℂ)) :
    ∃ (C ρ : ℝ), 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (N : ℕ) (w : ℂ), ‖w‖ ≤ r → ‖H w - finiteSumW q N w‖ ≤ C * ρ ^ N := by
  have hq2_gt1 : (1 : ℝ) < q ^ (-2 : ℝ) := by
    have : q ^ (-2 : ℝ) = (q ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hq0.le, Real.rpow_natCast]
    rw [this]
    have hq2_lt1 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
    exact one_lt_inv₀ (pow_pos hq0 2) |>.mpr hq2_lt1
  have hmax_lt : max 1 r < q ^ (-2 : ℝ) := max_lt hq2_gt1 hr
  obtain ⟨R, hmaxR, hRq2⟩ := exists_between hmax_lt
  have h1R : 1 < R := lt_of_le_of_lt (le_max_left 1 r) hmaxR
  have hrR : r < R := lt_of_le_of_lt (le_max_right 1 r) hmaxR
  have hR_pos : 0 < R := by linarith
  -- Bound ‖H ζ‖ on sphere 0 R
  have hH_cont : ContinuousOn H (Metric.sphere (0 : ℂ) R) :=
    (hdiff.mono (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hRq2))).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hH_cont
  have hM_nonneg : 0 ≤ max M 0 := le_max_right M 0
  set M' := max M 0
  have hM' : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖H ζ‖ ≤ M' := fun ζ hζ =>
    (hM ζ hζ).trans (le_max_left M 0)
  -- Hermite remainder identity for any N ≥ 1 and w ∈ ball 0 R
  have hrem : ∀ (N : ℕ) (w : ℂ), 0 < N → w ∈ Metric.ball (0 : ℂ) R →
      H w - finiteSumW q N w =
        (2 * Real.pi * Complex.I)⁻¹ *
          ∮ ζ in C(0, R), (H ζ / (ζ - w)) *
            ((∏ j ∈ Finset.range N, (w - (q : ℂ) ^ j)) / (∏ j ∈ Finset.range N, (ζ - (q : ℂ) ^ j))) := by
    intro N w hN hw
    let ω : Polynomial ℂ := ∏ j ∈ Finset.range N, (Polynomial.X - Polynomial.C ((q : ℂ) ^ j))
    have hω_eval : ∀ z : ℂ, ω.eval z = ∏ j ∈ Finset.range N, (z - (q : ℂ) ^ j) := by
      intro z; simp [ω, Polynomial.eval_prod]
    have hω_deg : ω.natDegree ≤ N := by
      calc ω.natDegree ≤ ∑ j ∈ Finset.range N, (Polynomial.X - Polynomial.C ((q : ℂ) ^ j)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ Finset.range N, 1 := by
            apply Finset.sum_le_sum; intro j _
            rw [Polynomial.natDegree_X_sub_C]
        _ = N := by simp
    have hω_ne : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ω.eval ζ ≠ 0 := by
      intro ζ hζ
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      rw [hω_eval, Finset.prod_ne_zero_iff]
      intro j _
      intro h0
      have hζeq : ζ = (q : ℂ) ^ j := sub_eq_zero.mp h0
      have hnorm : ‖ζ‖ ≤ 1 := by
        rw [hζeq, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact pow_le_one₀ hq0.le hq1.le
      linarith
    -- Define the interpolating polynomial Q_poly of degree < N from the contour integral
    let coeffQ : ℕ → ℂ := fun k =>
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ ζ in C(0, R), (H ζ / ω.eval ζ) *
          (∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k))
    let Qpoly : Polynomial ℂ := ∑ k ∈ Finset.range N, Polynomial.C (coeffQ k) * Polynomial.X ^ k
    have hQ_deg : Qpoly.natDegree < N := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨hN, fun k hk => ?_⟩
      rw [Finset.mem_range] at hk
      calc (Polynomial.C (coeffQ k) * Polynomial.X ^ k).natDegree
          ≤ (Polynomial.C (coeffQ k)).natDegree + (Polynomial.X ^ k).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + k := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ < N := by omega
    have hQ_eval : ∀ z ∈ Metric.ball (0 : ℂ) R,
        H z - Qpoly.eval z =
          (2 * Real.pi * Complex.I)⁻¹ *
            ∮ ζ in C(0, R), (H ζ / (ζ - z)) * (ω.eval z / ω.eval ζ) := by
      intro z hz
      have hH_cl : DifferentiableOn ℂ H (Metric.closedBall (0 : ℂ) R) :=
        hdiff.mono (Metric.closedBall_subset_ball hRq2)
      have hcauchy := hH_cl.circleIntegral_sub_inv_smul hz
      have hHz : H z = (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, R), H ζ / (ζ - z) := by
        have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          simp [this, Complex.I_ne_zero]
        have hsmul : (∮ ζ in C(0, R), (ζ - z)⁻¹ • H ζ) = (2 * Real.pi * Complex.I : ℂ) * H z := by
          simpa [smul_eq_mul] using hcauchy
        calc H z = (2 * Real.pi * Complex.I)⁻¹ * ((2 * Real.pi * Complex.I) * H z) := by
              field_simp [h2pi]
          _ = (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, R), H ζ / (ζ - z) := by
              rw [← hsmul]; congr 1
              apply circleIntegral.integral_congr hR_pos.le
              intro ζ _; simp [smul_eq_mul, div_eq_inv_mul]
      have hQ_int : Qpoly.eval z =
          (2 * Real.pi * Complex.I)⁻¹ *
            ∮ ζ in C(0, R), (H ζ / ω.eval ζ) *
              (∑ k ∈ Finset.range N,
                (∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k)) * z ^ k) := by
        simp only [Qpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, coeffQ]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        congr 1
        have hint : ∀ k ∈ Finset.range N,
            CircleIntegrable (fun ζ => (H ζ / ω.eval ζ) *
              ((∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k)) * z ^ k)) 0 R := by
          intro k _
          apply ContinuousOn.circleIntegrable hR_pos.le
          have hω_cont : ContinuousOn (fun ζ => ω.eval ζ) (Metric.sphere (0 : ℂ) R) :=
            ω.continuous.continuousOn
          refine (hH_cont.div hω_cont hω_ne).mul ?_
          refine (continuousOn_finset_sum _ fun d _ =>
            continuousOn_const.mul (continuousOn_id.pow _)).mul continuousOn_const
        have hsum_int :
            (∮ ζ in C(0, R), ∑ k ∈ Finset.range N,
              (H ζ / ω.eval ζ) *
                ((∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k)) * z ^ k)) =
            ∑ k ∈ Finset.range N,
              ∮ ζ in C(0, R), (H ζ / ω.eval ζ) *
                ((∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k)) * z ^ k) :=
          circleIntegral.integral_fun_sum hint
        rw [show (∮ ζ in C(0, R), (H ζ / ω.eval ζ) *
            ∑ k ∈ Finset.range N,
              (∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k)) * z ^ k) =
            ∮ ζ in C(0, R), ∑ k ∈ Finset.range N,
              (H ζ / ω.eval ζ) *
                ((∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k)) * z ^ k) by
          congr 1; ext ζ; rw [Finset.mul_sum]]
        rw [hsum_int]
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_comm _ (z ^ k), ← circleIntegral.integral_const_mul]
        congr 1; ext ζ; ring
      rw [hHz, hQ_int, ← mul_sub]
      congr 1
      have hsub_int : CircleIntegrable (fun ζ => H ζ / (ζ - z)) 0 R := by
        apply ContinuousOn.circleIntegrable hR_pos.le
        apply hH_cont.div (continuousOn_id.sub continuousOn_const)
        intro ζ hζ
        rw [Metric.mem_sphere, dist_zero_right] at hζ
        rw [Metric.mem_ball, dist_zero_right] at hz
        intro h0
        have heq : ζ = z := sub_eq_zero.mp h0
        have : ‖ζ‖ = ‖z‖ := congrArg (‖·‖) heq
        linarith
      have hQ_ci : CircleIntegrable (fun ζ => (H ζ / ω.eval ζ) *
            ∑ k ∈ Finset.range N,
              (∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k)) * z ^ k) 0 R := by
        apply ContinuousOn.circleIntegrable hR_pos.le
        refine (hH_cont.div ω.continuous.continuousOn hω_ne).mul ?_
        exact continuousOn_finsetSum _ fun k _ =>
          (continuousOn_finsetSum _ fun d _ => continuousOn_const.mul (continuousOn_id.pow _)).mul continuousOn_const
      rw [← circleIntegral.integral_sub hsub_int hQ_ci]
      apply circleIntegral.integral_congr hR_pos.le
      intro ζ hζ
      dsimp only
      have hζne : ζ - z ≠ 0 := by
        rw [Metric.mem_sphere, dist_zero_right] at hζ
        rw [Metric.mem_ball, dist_zero_right] at hz
        intro h0
        have heq : ζ = z := sub_eq_zero.mp h0
        have : ‖ζ‖ = ‖z‖ := congrArg (‖·‖) heq
        linarith
      have hωne := hω_ne ζ hζ
      have hdiv := poly_sub_eval_eq ω N hω_deg ζ z
      have hsum_val : (∑ k ∈ Finset.range N,
          (∑ d ∈ Finset.Ico (k + 1) (N + 1), ω.coeff d * ζ ^ (d - 1 - k)) * z ^ k) =
          (ω.eval ζ - ω.eval z) / (ζ - z) := by
        rw [hdiv, mul_div_cancel_left₀ _ hζne]
      rw [hsum_val]
      field_simp [hζne, hωne]
      ring
    -- Show Qpoly = finiteSumW polynomial by interpolation at q^0, ..., q^(N-1)
    obtain ⟨Ppoly, _, hP_deg, hP_eval⟩ := exists_poly_finiteSumW q N
    have hPQ : Qpoly = Ppoly := by
      have hdiff_zero : Qpoly - Ppoly = 0 := by
        apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Qpoly - Ppoly)
          (f := fun m : Fin N => (q : ℂ) ^ (m : ℕ))
        · intro a b hab
          have hnorm : q ^ (a : ℕ) = q ^ (b : ℕ) := by
            have := congrArg (‖·‖) hab
            simpa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] using this
          have hinj : Function.Injective (fun n : ℕ => q ^ n) :=
            (pow_right_strictAnti₀ hq0 hq1).injective
          exact Fin.ext (hinj hnorm)
        · intro m
          rw [Polynomial.eval_sub, hP_eval, finiteSumW_interpolates hq0 hq1 m.isLt]
          have hqm_mem : (q : ℂ) ^ (m : ℕ) ∈ Metric.ball (0 : ℂ) R := by
            rw [Metric.mem_ball, dist_zero_right, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
            exact (pow_le_one₀ hq0.le hq1.le).trans_lt h1R
          have hω0 : ω.eval ((q : ℂ) ^ (m : ℕ)) = 0 := by
            rw [hω_eval]
            exact Finset.prod_eq_zero (Finset.mem_range.mpr m.isLt) (sub_self _)
          have hdiff0 := hQ_eval ((q : ℂ) ^ (m : ℕ)) hqm_mem
          have hzero_ci : (∮ ζ in C(0, R), (H ζ / (ζ - (q : ℂ) ^ (m : ℕ))) * (ω.eval ((q : ℂ) ^ (m : ℕ)) / ω.eval ζ)) = 0 := by
            simp only [hω0, zero_div, mul_zero, circleIntegral, smul_zero, intervalIntegral.integral_zero]
          rw [hzero_ci, mul_zero] at hdiff0
          rw [← sub_eq_zero.mp hdiff0, hinterp m.val, sub_self]
        · rw [Fintype.card_fin]
          exact (Polynomial.natDegree_sub_le Qpoly Ppoly).trans_lt (max_lt hQ_deg (hP_deg hN))
      exact sub_eq_zero.mp hdiff_zero
    rw [← hP_eval w, ← hPQ]
    simpa [hω_eval] using hQ_eval w hw
  -- Now bound the ratio (r + q^j) / (R - q^j) -> r / R < 1
  set ρ := (r / R + 1) / 2 with hρ_def
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ_lt1 : ρ < 1 := by
    have : r / R < 1 := (div_lt_one hR_pos).mpr hrR
    linarith
  have hρ_gt : r / R < ρ := by
    have : r / R < 1 := (div_lt_one hR_pos).mpr hrR
    linarith
  have hlim_rat : Tendsto (fun j : ℕ => (r + q ^ j) / (R - q ^ j)) atTop (𝓝 (r / R)) := by
    have hq0_lim := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have hnum : Tendsto (fun j : ℕ => r + q ^ j) atTop (𝓝 (r + 0)) := tendsto_const_nhds.add hq0_lim
    have hden : Tendsto (fun j : ℕ => R - q ^ j) atTop (𝓝 (R - 0)) := tendsto_const_nhds.sub hq0_lim
    simpa [Pi.div_def] using hnum.div hden (by simpa using hR_pos.ne')
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim_rat.eventually (gt_mem_nhds hρ_gt))
  -- Bound the product over j < N by C_prod * ρ ^ N
  have hρ_pos : 0 < ρ := by
    have : 0 ≤ r / R := div_nonneg hr0 hR_pos.le
    linarith
  let C_prod : ℝ := ∏ j ∈ Finset.range J, max 1 (((r + q ^ j) / (R - q ^ j)) / ρ)
  have hC_prod_pos : 0 < C_prod := by
    apply Finset.prod_pos
    intro j _
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hprod_le : ∀ N : ℕ, (∏ j ∈ Finset.range N, (r + q ^ j) / (R - q ^ j)) ≤ C_prod * ρ ^ N := by
    intro N
    have hfactor : ∀ j : ℕ, 0 ≤ (r + q ^ j) / (R - q ^ j) := by
      intro j
      have hqj : q ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le
      exact div_nonneg (by positivity) (by linarith)
    have hdiv : (∏ j ∈ Finset.range N, (r + q ^ j) / (R - q ^ j)) =
        (∏ j ∈ Finset.range N, ((r + q ^ j) / (R - q ^ j)) / ρ) * ρ ^ N := by
      have hconst : ρ ^ N = ∏ _j ∈ Finset.range N, ρ := by rw [Finset.prod_const, Finset.card_range]
      rw [hconst, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _; field_simp [hρ_pos.ne']
    rw [hdiv]
    gcongr
    have hle1 : (∏ j ∈ Finset.range N, ((r + q ^ j) / (R - q ^ j)) / ρ) ≤
        ∏ j ∈ Finset.range N, if j < J then max 1 (((r + q ^ j) / (R - q ^ j)) / ρ) else 1 := by
      apply Finset.prod_le_prod (fun j _ => div_nonneg (hfactor j) hρ_pos.le)
      intro j _
      split_ifs with hj
      · exact le_max_right _ _
      · exact (div_le_one hρ_pos).mpr (hJ j (not_lt.mp hj)).le
    refine hle1.trans ?_
    calc (∏ j ∈ Finset.range N, if j < J then max 1 (((r + q ^ j) / (R - q ^ j)) / ρ) else 1)
        = ∏ j ∈ (Finset.range N).filter (· < J), max 1 (((r + q ^ j) / (R - q ^ j)) / ρ) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      _ ≤ ∏ j ∈ Finset.range J, max 1 (((r + q ^ j) / (R - q ^ j)) / ρ) := by
          have hsub : (Finset.range N).filter (· < J) ⊆ Finset.range J := by
            intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_range.mpr hj.2
          rw [← Finset.prod_sdiff hsub]
          have hge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range J \ (Finset.range N).filter (· < J),
              max 1 (((r + q ^ j) / (R - q ^ j)) / ρ) :=
            Finset.one_le_prod fun j _ => le_max_left _ _
          have hnn : 0 ≤ ∏ j ∈ (Finset.range N).filter (· < J),
              max 1 (((r + q ^ j) / (R - q ^ j)) / ρ) :=
            Finset.prod_nonneg fun j _ => le_trans zero_le_one (le_max_left _ _)
          nlinarith
  -- Also handle N = 0
  have hH_ball_bdd : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ w : ℂ, ‖w‖ ≤ r → ‖H w‖ ≤ M0 := by
    have hcont : ContinuousOn H (Metric.closedBall (0 : ℂ) r) :=
      (hdiff.mono (Metric.closedBall_subset_ball hr)).continuousOn
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hcont
    exact ⟨max M0 0, le_max_right _ _, fun w hw =>
      (hM0 w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)).trans (le_max_left _ _)⟩
  obtain ⟨M0, hM0_nonneg, hM0⟩ := hH_ball_bdd
  set C := max M0 ((R * M' / (R - r)) * C_prod)
  refine ⟨C, ρ, le_trans hM0_nonneg (le_max_left _ _), hρ_nonneg, hρ_lt1, ?_⟩
  intro N w hw
  cases N with
  | zero =>
    simp only [finiteSumW, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    exact (hM0 w hw).trans (le_max_left _ _)
  | succ m =>
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hw hrR
    rw [hrem (m + 1) w (Nat.succ_pos m) hw_ball]
    rw [norm_mul, norm_inv]
    have h2pi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [h2pi_norm]
    have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
        ‖(H ζ / (ζ - w)) *
          ((∏ j ∈ Finset.range (m + 1), (w - (q : ℂ) ^ j)) /
            (∏ j ∈ Finset.range (m + 1), (ζ - (q : ℂ) ^ j)))‖ ≤
        (M' / (R - r)) * (C_prod * ρ ^ (m + 1)) := by
      intro ζ hζ
      have hζnorm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hζw : R - r ≤ ‖ζ - w‖ := by
        have := norm_sub_norm_le ζ w; linarith
      have h1 : ‖H ζ / (ζ - w)‖ ≤ M' / (R - r) := by
        rw [norm_div]
        exact div_le_div₀ hM_nonneg (hM' ζ hζ) (sub_pos.mpr hrR) hζw
      have h2 : ‖(∏ j ∈ Finset.range (m + 1), (w - (q : ℂ) ^ j)) /
          (∏ j ∈ Finset.range (m + 1), (ζ - (q : ℂ) ^ j))‖ ≤
          ∏ j ∈ Finset.range (m + 1), (r + q ^ j) / (R - q ^ j) := by
        rw [norm_div, norm_prod, norm_prod, ← Finset.prod_div_distrib]
        apply Finset.prod_le_prod (fun j _ => by positivity)
        intro j _
        have hqj : q ^ j ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hnum : ‖w - (q : ℂ) ^ j‖ ≤ r + q ^ j := by
          calc ‖w - (q : ℂ) ^ j‖ ≤ ‖w‖ + ‖(q : ℂ) ^ j‖ := norm_sub_le _ _
            _ = ‖w‖ + q ^ j := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
            _ ≤ r + q ^ j := by linarith
        have hden : R - q ^ j ≤ ‖ζ - (q : ℂ) ^ j‖ := by
          have := norm_sub_norm_le ζ ((q : ℂ) ^ j)
          rw [hζnorm, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at this
          linarith
        exact div_le_div₀ (by positivity) hnum (by linarith) hden
      rw [norm_mul]
      exact mul_le_mul h1 (h2.trans (hprod_le (m + 1))) (by positivity) (div_nonneg hM_nonneg (sub_pos.mpr hrR).le)
    have hint_le := circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le hbound
    calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(0, R), (H ζ / (ζ - w)) *
          ((∏ j ∈ Finset.range (m + 1), (w - (q : ℂ) ^ j)) /
            (∏ j ∈ Finset.range (m + 1), (ζ - (q : ℂ) ^ j)))‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * ((M' / (R - r)) * (C_prod * ρ ^ (m + 1)))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((R * M' / (R - r)) * C_prod) * ρ ^ (m + 1) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ C * ρ ^ (m + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ_nonneg _)

/-! Section 5: Slit plane analytic continuation, periodicity, and singularities -/

lemma period_eq {q : ℝ} : period q = ((2 * Real.pi / Real.log q : ℝ) : ℂ) * Complex.I := by
  unfold period
  push_cast
  ring

lemma period_re (q : ℝ) : (period q).re = 0 := by
  rw [period_eq]; simp

lemma period_im (q : ℝ) : (period q).im = 2 * Real.pi / Real.log q := by
  rw [period_eq]; simp

lemma mem_slitPlane_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    z ∈ slitPlane q ↔ ∀ n : ℤ, z.im = (n : ℝ) * (2 * Real.pi / Real.log q) → -2 < z.re := by
  unfold slitPlane
  simp only [Set.mem_setOf_eq, not_exists, not_and]
  constructor
  · intro h n him
    by_contra hle
    push_neg at hle
    refine h n z.re hle ?_
    apply Complex.ext
    · simp [period_re]
    · simp [period_im, him]
  · intro h n x hx hz
    have hre : z.re = x := by rw [hz]; simp [period_re]
    have him : z.im = (n : ℝ) * (2 * Real.pi / Real.log q) := by rw [hz]; simp [period_im]
    linarith [h n him]

lemma slitPlane_isOpen {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : IsOpen (slitPlane q) := by
  rw [Metric.isOpen_iff]
  intro z hz
  rw [mem_slitPlane_iff hq0 hq1] at hz
  by_cases hre : -2 < z.re
  · refine ⟨z.re + 2, by linarith, ?_⟩
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    rw [mem_slitPlane_iff hq0 hq1]
    intro _ _
    have h1 : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
    have h2 : z.re - w.re ≤ ‖w - z‖ := by linarith [neg_le_abs (w.re - z.re)]
    linarith
  · push_neg at hre
    have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
    set p := -(2 * Real.pi / Real.log q)
    have hp_pos : 0 < p := by
      simp only [p, neg_pos]
      exact div_neg_of_pos_of_neg (by positivity) hlog_neg
    set m : ℤ := ⌊z.im / p⌋
    have hm_le : (m : ℝ) * p ≤ z.im := (Int.floor_le (z.im / p) |> (mul_le_mul_of_nonneg_right · hp_pos.le)).trans
      (by rw [div_mul_cancel₀ _ hp_pos.ne'])
    have hm_lt : z.im < ((m + 1 : ℤ) : ℝ) * p := by
      have h1 : z.im / p < (m : ℝ) + 1 := Int.lt_floor_add_one (z.im / p)
      have h2 := mul_lt_mul_of_pos_right h1 hp_pos
      rw [div_mul_cancel₀ _ hp_pos.ne'] at h2
      simpa [Int.cast_add] using h2
    have hm_strict : (m : ℝ) * p < z.im := by
      apply lt_of_le_of_ne hm_le
      intro heq
      have := hz (-m) (by simp [p]; linarith)
      linarith
    set δ := min (z.im - (m : ℝ) * p) (((m + 1 : ℤ) : ℝ) * p - z.im)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ_pos, ?_⟩
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    rw [mem_slitPlane_iff hq0 hq1]
    intro n hnim
    have hdiff : |w.im - z.im| < δ := by
      have h1 : |w.im - z.im| ≤ ‖w - z‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
      exact lt_of_le_of_lt h1 hw
    have hw_gt : (m : ℝ) * p < w.im := by
      have : z.im - w.im < z.im - (m : ℝ) * p :=
        lt_of_le_of_lt (by linarith [neg_le_abs (w.im - z.im)]) (lt_of_lt_of_le hdiff (min_le_left _ _))
      linarith
    have hw_lt : w.im < ((m + 1 : ℤ) : ℝ) * p := by
      have : w.im - z.im < ((m + 1 : ℤ) : ℝ) * p - z.im :=
        lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hdiff (min_le_right _ _))
      linarith
    have hwp : w.im = ((-n : ℤ) : ℝ) * p := by
      simp only [p, Int.cast_neg]; linarith
    rw [hwp] at hw_gt hw_lt
    have h1 : (m : ℝ) < ((-n : ℤ) : ℝ) := lt_of_mul_lt_mul_right hw_gt hp_pos.le
    have h2 : ((-n : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := lt_of_mul_lt_mul_right hw_lt hp_pos.le
    have hi1 : m < -n := Int.cast_lt.mp h1
    have hi2 : -n < m + 1 := Int.cast_lt.mp h2
    omega

lemma cpow_period {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    (q : ℂ) ^ (z + period q) = (q : ℂ) ^ z := by
  have hqne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [Complex.cpow_def_of_ne_zero hqne, Complex.cpow_def_of_ne_zero hqne]
  rw [← Complex.ofReal_log hq0.le]
  rw [mul_add]
  have hper : (Real.log q : ℂ) * period q = 2 * Real.pi * Complex.I := by
    unfold period
    have hlog_ne : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne
    field_simp [hlog_ne]
  rw [hper, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma cpow_eq_one_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    (q : ℂ) ^ z = 1 ↔ ∃ n : ℤ, z = (n : ℂ) * period q := by
  have hqne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne
  rw [Complex.cpow_def_of_ne_zero hqne, ← Complex.ofReal_log hq0.le, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    unfold period
    field_simp [hlog_ne]
    linear_combination hn
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    unfold period
    field_simp [hlog_ne]

def slitHalf (q : ℝ) (k : ℕ) : Set ℂ :=
  {z ∈ slitPlane q | -2 - (k : ℝ) < z.re}

lemma slitHalf_isOpen {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) : IsOpen (slitHalf q k) :=
  (slitPlane_isOpen hq0 hq1).inter (isOpen_lt continuous_const Complex.continuous_re)

lemma slitHalf_add_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) {z : ℂ}
    (hz : z ∈ slitHalf q (k + 1)) :
    z + 1 ∈ slitHalf q k ∧ ∀ n : ℤ, z + 1 ≠ (-1 : ℂ) + (n : ℂ) * period q := by
  obtain ⟨hzs, hzre⟩ := hz
  rw [mem_slitPlane_iff hq0 hq1] at hzs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_slitPlane_iff hq0 hq1]
    intro n him
    simp only [Complex.add_im, Complex.one_im, add_zero] at him
    simp only [Complex.add_re, Complex.one_re]
    linarith [hzs n him]
  · simp only [Complex.add_re, Complex.one_re, Nat.cast_add, Nat.cast_one] at hzre ⊢
    linarith
  · intro n heq
    have him : z.im = (n : ℝ) * (2 * Real.pi / Real.log q) := by
      have := congrArg Complex.im heq
      simpa [period_im] using this
    have hre : z.re + 1 = -1 := by
      have := congrArg Complex.re heq
      simpa [period_re] using this
    linarith [hzs n him]

lemma slitHalf_seg_mem {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) {z : ℂ}
    (hz : z ∈ slitHalf q (k + 1)) {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) z.re) :
    (s : ℂ) + z.im * Complex.I ∈ slitHalf q (k + 1) := by
  obtain ⟨hzs, hzre⟩ := hz
  rw [mem_slitPlane_iff hq0 hq1] at hzs
  rw [Set.mem_uIcc] at hs
  refine ⟨?_, ?_⟩
  · rw [mem_slitPlane_iff hq0 hq1]
    intro n him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, zero_add, add_zero, Complex.ofReal_re] at him
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    have hzgt := hzs n him
    rcases hs with ⟨h0s, _⟩ | ⟨hsz, _⟩ <;> linarith
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    rcases hs with ⟨h0s, _⟩ | ⟨hsz, _⟩ <;> linarith

/-- Key analyticity lemma for the horizontal integral continuation. -/
lemma hasDerivAt_horiz_integral {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) {F0 : ℝ → ℂ} {z0 : ℂ}
    (hseg : ∀ s ∈ Set.uIcc (0 : ℝ) z0.re, (s : ℂ) + z0.im * Complex.I ∈ U)
    (hF0 : HasDerivAt F0 (Complex.I * g (z0.im * Complex.I)) z0.im) :
    HasDerivAt (fun z : ℂ => F0 z.im + ∫ s in (0 : ℝ)..z.re, g ((s : ℂ) + z.im * Complex.I))
      (g z0) z0 := by
  let F : ℂ → ℂ := fun z => F0 z.im + ∫ s in (0 : ℝ)..z.re, g ((s : ℂ) + z.im * Complex.I)
  -- Compactness gives a δ > 0 such that the tube uIcc 0 z0.re × [z0.im - δ, z0.im + δ] is inside U
  have hcomp : IsCompact ((fun s : ℝ => (s : ℂ) + z0.im * Complex.I) '' Set.uIcc (0 : ℝ) z0.re) :=
    isCompact_uIcc.image (Complex.continuous_ofReal.add continuous_const)
  have hsub : (fun s : ℝ => (s : ℂ) + z0.im * Complex.I) '' Set.uIcc (0 : ℝ) z0.re ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩; exact hseg s hs
  obtain ⟨ε, hε_pos, hε_sub⟩ := hcomp.exists_thickening_subset_open hU hsub
  set δ := ε / 2 with hδ_def
  have hδ_pos : 0 < δ := half_pos hε_pos
  have htube : ∀ s ∈ Set.uIcc (0 : ℝ) z0.re, ∀ y ∈ Metric.closedBall z0.im δ,
      (s : ℂ) + y * Complex.I ∈ U := by
    intro s hs y hy
    apply hε_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨(s : ℂ) + z0.im * Complex.I, ⟨s, hs, rfl⟩, ?_⟩
    rw [Complex.dist_eq]
    have hdiff : ((s : ℂ) + (y : ℂ) * Complex.I) - ((s : ℂ) + (z0.im : ℂ) * Complex.I) =
        ((y - z0.im : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith)
  -- Step 1: HasDerivAt in y at z0.im
  have hg_an : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  have hdg_cont : ContinuousOn (deriv g) U := hg_an.deriv.continuousOn
  have hrect_comp : IsCompact (Set.uIcc (0 : ℝ) z0.re ×ˢ Metric.closedBall z0.im δ) :=
    isCompact_uIcc.prod (isCompact_closedBall z0.im δ)
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hdg_img_cont : ContinuousOn (fun p : ℝ × ℝ => deriv g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.uIcc (0 : ℝ) z0.re ×ˢ Metric.closedBall z0.im δ) :=
    hdg_cont.comp hmap_cont.continuousOn (fun p hp => htube p.1 hp.1 p.2 hp.2)
  obtain ⟨M, hM⟩ := hrect_comp.exists_bound_of_continuousOn hdg_img_cont
  have hy_deriv : HasDerivAt (fun y : ℝ => ∫ s in (0 : ℝ)..z0.re, g ((s : ℂ) + (y : ℂ) * Complex.I))
      (∫ s in (0 : ℝ)..z0.re, Complex.I * deriv g ((s : ℂ) + (z0.im : ℂ) * Complex.I)) z0.im := by
    have hball_nhds : Metric.ball z0.im δ ∈ 𝓝 z0.im := Metric.ball_mem_nhds z0.im hδ_pos
    apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (y s : ℝ) => g ((s : ℂ) + (y : ℂ) * Complex.I))
      (F' := fun (y s : ℝ) => Complex.I * deriv g ((s : ℂ) + (y : ℂ) * Complex.I))
      (bound := fun _ => max M 0)
      hball_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hball_nhds] with y hy
      have hc : ContinuousOn (fun s : ℝ => g ((s : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc 0 z0.re) :=
        hg.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          (fun s hs => htube s hs y (Metric.ball_subset_closedBall hy))
      exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · exact (hg.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun s hs => hseg s hs)).intervalIntegrable
    · have hc : ContinuousOn (fun s : ℝ => Complex.I * deriv g ((s : ℂ) + (z0.im : ℂ) * Complex.I))
          (Set.uIcc 0 z0.re) :=
        continuousOn_const.mul (hdg_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          (fun s hs => hseg s hs))
      exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Filter.Eventually.of_forall fun s hs y hy => ?_
      have hs' : s ∈ Set.uIcc 0 z0.re := Set.uIoc_subset_uIcc hs
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (hM (s, y) ⟨hs', Metric.ball_subset_closedBall hy⟩).trans (le_max_left _ _)
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun s hs y hy => ?_
      have hs' : s ∈ Set.uIcc 0 z0.re := Set.uIoc_subset_uIcc hs
      have hmem : (s : ℂ) + (y : ℂ) * Complex.I ∈ U := htube s hs' y (Metric.ball_subset_closedBall hy)
      have hg_d : HasDerivAt g (deriv g ((s : ℂ) + (y : ℂ) * Complex.I)) ((s : ℂ) + (y : ℂ) * Complex.I) :=
        (hg.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => (s : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (s : ℂ)
      have hcomp_d := hg_d.scomp y hlin
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp_d
  have hftc : (∫ s in (0 : ℝ)..z0.re, Complex.I * deriv g ((s : ℂ) + (z0.im : ℂ) * Complex.I)) =
      Complex.I * (g z0 - g ((z0.im : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => g ((s : ℂ) + (z0.im : ℂ) * Complex.I))
      (f' := fun s : ℝ => deriv g ((s : ℂ) + (z0.im : ℂ) * Complex.I))
      (fun s hs => by
        have hmem := hseg s hs
        have hg_d := (hg.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
        have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (z0.im : ℂ) * Complex.I) 1 s := by
          simpa using Complex.ofRealCLM.hasDerivAt.add_const ((z0.im : ℂ) * Complex.I)
        simpa [Function.comp_def, smul_eq_mul] using hg_d.scomp s hlin)
      ((hdg_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun s hs => hseg s hs)).intervalIntegrable)
    simpa [Complex.re_add_im] using h1
  have hFy : HasDerivAt (fun y : ℝ => F ((z0.re : ℂ) + (y : ℂ) * Complex.I)) (Complex.I * g z0) z0.im := by
    have hsum := hF0.add hy_deriv
    rw [hftc] at hsum
    have heq : (fun y : ℝ => F ((z0.re : ℂ) + (y : ℂ) * Complex.I)) =
        (fun y : ℝ => F0 y + ∫ s in (0 : ℝ)..z0.re, g ((s : ℂ) + (y : ℂ) * Complex.I)) := by
      ext y; simp [F]
    rw [heq]
    have hval : Complex.I * g ((z0.im : ℂ) * Complex.I) +
        Complex.I * (g z0 - g ((z0.im : ℂ) * Complex.I)) = Complex.I * g z0 := by ring
    rwa [hval] at hsum
  -- Step 2: Combine vertical derivative with horizontal integral estimate
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  -- From hFy, get δ1 > 0
  have hFy_o := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hFy) (half_pos hc_pos)
  rw [Metric.eventually_nhds_iff] at hFy_o
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hFy_o
  -- From continuity of g at z0, get δ2 > 0
  have hg_cont_z0 : ContinuousAt g z0 := (hg.differentiableAt (hU.mem_nhds (by
    simpa [Complex.re_add_im] using hseg z0.re Set.right_mem_uIcc))).continuousAt
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp hg_cont_z0 (c / 2) (half_pos hc_pos)
  -- Also ensure ball z0 δ3 ⊆ U
  obtain ⟨δ3, hδ3_pos, hδ3⟩ := Metric.isOpen_iff.mp hU z0 (by
    simpa [Complex.re_add_im] using hseg z0.re Set.right_mem_uIcc)
  set η := min (min δ δ1) (min (δ2 / 2) (δ3 / 2))
  have hη_pos : 0 < η := lt_min (lt_min hδ_pos hδ1_pos) (lt_min (half_pos hδ2_pos) (half_pos hδ3_pos))
  rw [Metric.eventually_nhds_iff]
  refine ⟨η, hη_pos, ?_⟩
  intro z hz
  rw [Complex.dist_eq] at hz
  have hre_le : |z.re - z0.re| ≤ ‖z - z0‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z0)
  have him_le : |z.im - z0.im| ≤ ‖z - z0‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z0)
  have hball_y : z.im ∈ Metric.closedBall z0.im δ := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact (him_le.trans hz.le).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hint1 : IntervalIntegrable (fun s : ℝ => g ((s : ℂ) + (z.im : ℂ) * Complex.I)) MeasureTheory.volume 0 z0.re :=
    (hg.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun s hs => htube s hs z.im hball_y)).intervalIntegrable
  have hseg_z : ∀ s ∈ Set.uIcc z0.re z.re, (s : ℂ) + (z.im : ℂ) * Complex.I ∈ Metric.ball z0 (min δ2 δ3) := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub_eq : ((s : ℂ) + (z.im : ℂ) * Complex.I) - z0 =
        ((s - z0.re : ℝ) : ℂ) + ((z.im - z0.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsub_eq]
    have hs_le : |s - z0.re| ≤ |z.re - z0.re| := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hnorm : ‖((s - z0.re : ℝ) : ℂ) + ((z.im - z0.im : ℝ) : ℂ) * Complex.I‖ ≤
        |s - z0.re| + |z.im - z0.im| := by
      calc _ ≤ ‖((s - z0.re : ℝ) : ℂ)‖ + ‖((z.im - z0.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |s - z0.re| + |z.im - z0.im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    have hlt1 : ‖z - z0‖ < δ2 / 2 := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _))
    have hlt2 : ‖z - z0‖ < δ3 / 2 := lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_right _ _))
    exact lt_min (by linarith) (by linarith)
  have hint2 : IntervalIntegrable (fun s : ℝ => g ((s : ℂ) + (z.im : ℂ) * Complex.I)) MeasureTheory.volume z0.re z.re :=
    (hg.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun s hs => hδ3 (Metric.ball_subset_ball (min_le_right _ _) (hseg_z s hs)))).intervalIntegrable
  have hsplit : F z - F z0 - (z - z0) * g z0 =
      (∫ s in z0.re..z.re, (g ((s : ℂ) + (z.im : ℂ) * Complex.I) - g z0)) +
      (F ((z0.re : ℂ) + (z.im : ℂ) * Complex.I) - F z0 - ((z.im - z0.im : ℝ) : ℂ) * (Complex.I * g z0)) := by
    have hadd : ∫ s in (0 : ℝ)..z.re, g ((s : ℂ) + (z.im : ℂ) * Complex.I) =
        (∫ s in (0 : ℝ)..z0.re, g ((s : ℂ) + (z.im : ℂ) * Complex.I)) +
        ∫ s in z0.re..z.re, g ((s : ℂ) + (z.im : ℂ) * Complex.I) :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hconst_int : ∫ _s in z0.re..z.re, g z0 = ((z.re - z0.re : ℝ) : ℂ) * g z0 := by
      rw [intervalIntegral.integral_const, Complex.real_smul]
    have hsub_int : ∫ s in z0.re..z.re, (g ((s : ℂ) + (z.im : ℂ) * Complex.I) - g z0) =
        (∫ s in z0.re..z.re, g ((s : ℂ) + (z.im : ℂ) * Complex.I)) - ((z.re - z0.re : ℝ) : ℂ) * g z0 := by
      rw [intervalIntegral.integral_sub hint2 intervalIntegrable_const, hconst_int]
    have hz_decomp : z - z0 = ((z.re - z0.re : ℝ) : ℂ) + ((z.im - z0.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hFz0 : F ((z0.re : ℂ) + (z.im : ℂ) * Complex.I) =
        F0 z.im + ∫ s in (0 : ℝ)..z0.re, g ((s : ℂ) + (z.im : ℂ) * Complex.I) := by
      simp [F]
    rw [hsub_int, hFz0, hz_decomp]
    simp only [F, hadd]
    ring
  change ‖F z - F z0 - (z - z0) * g z0‖ ≤ c * ‖z - z0‖
  rw [hsplit]
  have hpart1 : ‖∫ s in z0.re..z.re, (g ((s : ℂ) + (z.im : ℂ) * Complex.I) - g z0)‖ ≤ (c / 2) * ‖z - z0‖ := by
    have hbd : ∀ s ∈ Set.uIoc z0.re z.re, ‖g ((s : ℂ) + (z.im : ℂ) * Complex.I) - g z0‖ ≤ c / 2 := by
      intro s hs
      have hmem := hseg_z s (Set.uIoc_subset_uIcc hs)
      exact (Complex.dist_eq _ _ ▸ hδ2 (Metric.ball_subset_ball (min_le_left _ _) hmem)).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    calc _ ≤ (c / 2) * |z.re - z0.re| := hle
      _ ≤ (c / 2) * ‖z - z0‖ := by gcongr
  have hpart2 : ‖F ((z0.re : ℂ) + (z.im : ℂ) * Complex.I) - F z0 - ((z.im - z0.im : ℝ) : ℂ) * (Complex.I * g z0)‖ ≤
      (c / 2) * ‖z - z0‖ := by
    have hy_dist : dist z.im z0.im < δ1 := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt him_le (lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 := hδ1 hy_dist
    have hFz0_eq : F ((z0.re : ℂ) + (z0.im : ℂ) * Complex.I) = F z0 := by rw [Complex.re_add_im]
    rw [hFz0_eq] at h2
    simp only [Complex.real_smul, Real.norm_eq_abs] at h2
    calc _ ≤ (c / 2) * |z.im - z0.im| := h2
      _ ≤ (c / 2) * ‖z - z0‖ := by gcongr
  calc ‖_ + _‖ ≤ ‖∫ s in z0.re..z.re, (g ((s : ℂ) + (z.im : ℂ) * Complex.I) - g z0)‖ +
        ‖F ((z0.re : ℂ) + (z.im : ℂ) * Complex.I) - F z0 - ((z.im - z0.im : ℝ) : ℂ) * (Complex.I * g z0)‖ :=
      norm_add_le _ _
    _ ≤ (c / 2) * ‖z - z0‖ + (c / 2) * ‖z - z0‖ := add_le_add hpart1 hpart2
    _ = c * ‖z - z0‖ := by ring

-- Glue C: Slit plane continuation T_seq, T_full, and singularity limit at m + n * τ (m ≤ -2).

lemma slitHalf_step {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {H : ℂ → ℂ} {k : ℕ}
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (q ^ (-2 : ℝ))))
    (hH_func : ∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)),
      H ((q : ℂ) * w) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * H w))
    (hH_val : ∀ m : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)), H w = (tower q m : ℂ) → w = (q : ℂ) ^ m)
    {Tk : ℂ → ℂ}
    (hTk_diff : DifferentiableOn ℂ Tk (slitHalf q k))
    (hTk_per : ∀ z ∈ slitHalf q k, Tk (z + period q) = Tk z)
    (hTk_func : ∀ z ∈ slitHalf q k, Tk (z + 1) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * Tk z))
    (hTk_base : ∀ z : ℂ, -2 < z.re → Tk z = H ((q : ℂ) ^ z))
    (hTk_zero : ∀ z ∈ slitHalf q k, Tk z = 0 → ∃ n : ℤ, z = (-1 : ℂ) + (n : ℂ) * period q) :
    ∃ Tk1 : ℂ → ℂ,
      DifferentiableOn ℂ Tk1 (slitHalf q (k + 1)) ∧
      (∀ z ∈ slitHalf q (k + 1), Tk1 (z + period q) = Tk1 z) ∧
      (∀ z ∈ slitHalf q (k + 1), Tk1 (z + 1) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * Tk1 z)) ∧
      (∀ z ∈ slitHalf q k, Tk1 z = Tk z) ∧
      (∀ z : ℂ, -2 < z.re → Tk1 z = H ((q : ℂ) ^ z)) ∧
      (∀ z ∈ slitHalf q (k + 1), Tk1 z = 0 → ∃ n : ℤ, z = (-1 : ℂ) + (n : ℂ) * period q) := by
  set α : ℂ := ((q / Real.exp q : ℝ) : ℂ)
  have hα_ne : α ≠ 0 := Complex.ofReal_ne_zero.mpr (alpha_pos hq0).ne'
  let T0 : ℂ → ℂ := fun z => H ((q : ℂ) ^ z)
  have hT0_diff : DifferentiableOn ℂ T0 {z : ℂ | -2 < z.re} := by
    intro z hz
    have hqz : (q : ℂ) ^ z ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hz
    have hH_at : DifferentiableAt ℂ H ((q : ℂ) ^ z) :=
      hH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hqz)
    have hpow_at : DifferentiableAt ℂ (fun w : ℂ => (q : ℂ) ^ w) z :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne'))
    exact (hH_at.comp z hpow_at).differentiableWithinAt
  have hT0_func : ∀ z : ℂ, -2 < z.re → T0 (z + 1) = Complex.exp (α * T0 z) := by
    intro z hz
    have hqz : (q : ℂ) ^ z ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hz
    have hqadd : (q : ℂ) ^ (z + 1) = (q : ℂ) * (q : ℂ) ^ z := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq0.ne'), Complex.cpow_one, mul_comm]
    simp only [T0, hqadd, hH_func _ hqz]
  let g : ℂ → ℂ := fun z => deriv Tk (z + 1) / Tk (z + 1)
  have hTk_ne : ∀ z ∈ slitHalf q (k + 1), Tk (z + 1) ≠ 0 := by
    intro z hz h0
    have h1 := slitHalf_add_one hq0 hq1 k hz
    obtain ⟨n, hn⟩ := hTk_zero (z + 1) h1.1 h0
    exact h1.2 n hn
  have hg_diff : DifferentiableOn ℂ g (slitHalf q (k + 1)) := by
    have hTk_an : AnalyticOnNhd ℂ Tk (slitHalf q k) := hTk_diff.analyticOnNhd (slitHalf_isOpen hq0 hq1 k)
    have hnum : DifferentiableOn ℂ (fun z => deriv Tk (z + 1)) (slitHalf q (k + 1)) := by
      intro z hz
      have h1 := (slitHalf_add_one hq0 hq1 k hz).1
      have hd : DifferentiableAt ℂ (deriv Tk) (z + 1) :=
        (hTk_an.deriv.differentiableOn).differentiableAt ((slitHalf_isOpen hq0 hq1 k).mem_nhds h1)
      exact (hd.comp z (differentiableAt_id.add (differentiableAt_const 1))).differentiableWithinAt
    have hden : DifferentiableOn ℂ (fun z => Tk (z + 1)) (slitHalf q (k + 1)) := by
      intro z hz
      have h1 := (slitHalf_add_one hq0 hq1 k hz).1
      have hd : DifferentiableAt ℂ Tk (z + 1) :=
        hTk_diff.differentiableAt ((slitHalf_isOpen hq0 hq1 k).mem_nhds h1)
      exact (hd.comp z (differentiableAt_id.add (differentiableAt_const 1))).differentiableWithinAt
    exact hnum.div hden hTk_ne
  let F : ℂ → ℂ := fun z => α * T0 ((z.im : ℂ) * Complex.I) + ∫ s in (0 : ℝ)..z.re, g ((s : ℂ) + (z.im : ℂ) * Complex.I)
  let Tk1 : ℂ → ℂ := fun z => α⁻¹ * F z
  -- Differentiability of F on slitHalf q (k + 1)
  have hF_deriv : ∀ z ∈ slitHalf q (k + 1), HasDerivAt F (g z) z := by
    intro z hz
    apply hasDerivAt_horiz_integral (F0 := fun y : ℝ => α * T0 ((y : ℂ) * Complex.I))
      (slitHalf_isOpen hq0 hq1 (k + 1)) hg_diff
    · intro s hs; exact slitHalf_seg_mem hq0 hq1 k hz hs
    · -- HasDerivAt (fun y : ℝ => α * T0 (y * I)) (I * g (z.im * I)) z.im
      have him_mem : (z.im : ℂ) * Complex.I ∈ {w : ℂ | -2 < w.re} := by simp
      have hT0_at : HasDerivAt T0 (deriv T0 ((z.im : ℂ) * Complex.I)) ((z.im : ℂ) * Complex.I) :=
        (hT0_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds him_mem)).hasDerivAt
      have hlin : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I z.im := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
      have hcomp := (hT0_at.scomp z.im hlin).const_mul α
      -- Show α * deriv T0 (z.im * I) = g (z.im * I)
      have hg_im : g ((z.im : ℂ) * Complex.I) = α * deriv T0 ((z.im : ℂ) * Complex.I) := by
        have him1 : ((z.im : ℂ) * Complex.I) + 1 ∈ {w : ℂ | -2 < w.re} := by simp; norm_num
        have hev1 : Tk =ᶠ[𝓝 (((z.im : ℂ) * Complex.I) + 1)] T0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds him1) hTk_base
        have hd_eq : deriv Tk (((z.im : ℂ) * Complex.I) + 1) = deriv T0 (((z.im : ℂ) * Complex.I) + 1) := hev1.deriv_eq
        have hval_eq : Tk (((z.im : ℂ) * Complex.I) + 1) = T0 (((z.im : ℂ) * Complex.I) + 1) := hTk_base _ him1
        -- Differentiate T0 (w + 1) = exp (α * T0 w) at w = z.im * I
        have hT0_1 : HasDerivAt (fun w => T0 (w + 1)) (deriv T0 (((z.im : ℂ) * Complex.I) + 1)) ((z.im : ℂ) * Complex.I) := by
          have hd1 := (hT0_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds him1)).hasDerivAt
          simpa [Function.comp_def] using hd1.comp ((z.im : ℂ) * Complex.I) ((hasDerivAt_id _).add_const (1 : ℂ))
        have hT0_2 : HasDerivAt (fun w => Complex.exp (α * T0 w))
            (Complex.exp (α * T0 ((z.im : ℂ) * Complex.I)) * (α * deriv T0 ((z.im : ℂ) * Complex.I)))
            ((z.im : ℂ) * Complex.I) := (hT0_at.const_mul α).cexp
        have hev2 : (fun w => T0 (w + 1)) =ᶠ[𝓝 ((z.im : ℂ) * Complex.I)] (fun w => Complex.exp (α * T0 w)) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds him_mem) hT0_func
        have hdu := (hT0_1.congr_of_eventuallyEq hev2.symm).unique hT0_2
        simp only [g, hd_eq, hval_eq, hdu, hT0_func _ him_mem]
        exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
      have hval : α * (Complex.I • deriv T0 ((z.im : ℂ) * Complex.I)) = Complex.I * g ((z.im : ℂ) * Complex.I) := by
        rw [hg_im, smul_eq_mul]; ring
      rw [hval] at hcomp
      exact hcomp
  have hTk1_diff : DifferentiableOn ℂ Tk1 (slitHalf q (k + 1)) := fun z hz =>
    ((hF_deriv z hz).const_mul α⁻¹).differentiableAt.differentiableWithinAt
  -- Functional equation: exp (F z) = Tk (z + 1) on slitHalf q (k + 1)
  have hF_exp : ∀ z ∈ slitHalf q (k + 1), Complex.exp (F z) = Tk (z + 1) := by
    intro z hz
    -- Integrate along horizontal segment s ∈ uIcc 0 z.re
    let ψ : ℝ → ℂ := fun s => Tk ((s : ℂ) + (z.im : ℂ) * Complex.I + 1) * Complex.exp (-F ((s : ℂ) + (z.im : ℂ) * Complex.I))
    have hψ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) z.re, HasDerivAt ψ 0 s := by
      intro s hs
      have hseg := slitHalf_seg_mem hq0 hq1 k hz hs
      have hseg1 := (slitHalf_add_one hq0 hq1 k hseg).1
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (z.im : ℂ) * Complex.I) 1 s := by
        simpa using Complex.ofRealCLM.hasDerivAt.add_const ((z.im : ℂ) * Complex.I)
      have hlin1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (z.im : ℂ) * Complex.I + 1) 1 s := by
        simpa using hlin.add_const 1
      have hTk_d : HasDerivAt (fun t : ℝ => Tk ((t : ℂ) + (z.im : ℂ) * Complex.I + 1))
          (deriv Tk ((s : ℂ) + (z.im : ℂ) * Complex.I + 1)) s := by
        have hd := (hTk_diff.differentiableAt ((slitHalf_isOpen hq0 hq1 k).mem_nhds hseg1)).hasDerivAt
        simpa [Function.comp_def, smul_eq_mul] using hd.scomp s hlin1
      have hF_d : HasDerivAt (fun t : ℝ => F ((t : ℂ) + (z.im : ℂ) * Complex.I))
          (g ((s : ℂ) + (z.im : ℂ) * Complex.I)) s := by
        simpa [Function.comp_def, smul_eq_mul] using (hF_deriv _ hseg).scomp s hlin
      have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp (-F ((t : ℂ) + (z.im : ℂ) * Complex.I)))
          (Complex.exp (-F ((s : ℂ) + (z.im : ℂ) * Complex.I)) * (-g ((s : ℂ) + (z.im : ℂ) * Complex.I))) s :=
        (hF_d.neg).cexp
      have hmul := hTk_d.mul hexp_d
      have hzero_val : deriv Tk ((s : ℂ) + (z.im : ℂ) * Complex.I + 1) * Complex.exp (-F ((s : ℂ) + (z.im : ℂ) * Complex.I)) +
          Tk ((s : ℂ) + (z.im : ℂ) * Complex.I + 1) *
            (Complex.exp (-F ((s : ℂ) + (z.im : ℂ) * Complex.I)) * (-g ((s : ℂ) + (z.im : ℂ) * Complex.I))) = 0 := by
        have hne := hTk_ne _ hseg
        simp only [g]
        field_simp [hne]
        ring
      rwa [hzero_val] at hmul
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    have hψz : ψ z.re = ψ 0 := sub_eq_zero.mp hftc.symm
    have hψ0 : ψ 0 = 1 := by
      simp only [ψ, F, Complex.ofReal_zero, zero_add, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero,
        Complex.mul_im, zero_add, intervalIntegral.integral_same, add_zero]
      have him1 : ((z.im : ℂ) * Complex.I) + 1 ∈ {w : ℂ | -2 < w.re} := by simp; norm_num
      have him0 : (z.im : ℂ) * Complex.I ∈ {w : ℂ | -2 < w.re} := by simp
      rw [hTk_base _ him1, show H ((q : ℂ) ^ ((z.im : ℂ) * Complex.I + 1)) = T0 (((z.im : ℂ) * Complex.I) + 1) from rfl,
        hT0_func _ him0, Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    rw [hψ0] at hψz
    simp only [ψ, Complex.re_add_im] at hψz
    have hmul := congrArg (· * Complex.exp (F z)) hψz
    simp only [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at hmul
    exact hmul.symm
  -- Tk1 agrees with Tk on slitHalf q k
  have hTk1_eq_Tk : ∀ z ∈ slitHalf q k, Tk1 z = Tk z := by
    intro z hz
    -- Along horizontal segment s ∈ uIcc 0 z.re, Tk1 (s + i y) - Tk (s + i y) has deriv 0 and vanishes at s = 0
    let δ : ℝ → ℂ := fun s => Tk1 ((s : ℂ) + (z.im : ℂ) * Complex.I) - Tk ((s : ℂ) + (z.im : ℂ) * Complex.I)
    have hseg_k : ∀ s ∈ Set.uIcc (0 : ℝ) z.re, (s : ℂ) + (z.im : ℂ) * Complex.I ∈ slitHalf q k := by
      intro s hs
      obtain ⟨hzs, hzre⟩ := hz
      rw [mem_slitPlane_iff hq0 hq1] at hzs
      rw [Set.mem_uIcc] at hs
      refine ⟨?_, ?_⟩
      · rw [mem_slitPlane_iff hq0 hq1]
        intro n him
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero] at him
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
        rcases hs with ⟨h0s, _⟩ | ⟨hsz, _⟩ <;> linarith [hzs n him]
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
        rcases hs with ⟨h0s, _⟩ | ⟨hsz, _⟩ <;> linarith
    have hsub_k : slitHalf q k ⊆ slitHalf q (k + 1) := fun w ⟨hws, hwre⟩ =>
      ⟨hws, by simp only [Nat.cast_add, Nat.cast_one]; linarith⟩
    have hδ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) z.re, HasDerivAt δ 0 s := by
      intro s hs
      have hsk := hseg_k s hs
      have hsk1 := hsub_k hsk
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (z.im : ℂ) * Complex.I) 1 s := by
        simpa using Complex.ofRealCLM.hasDerivAt.add_const ((z.im : ℂ) * Complex.I)
      have h1 : HasDerivAt (fun t : ℝ => Tk1 ((t : ℂ) + (z.im : ℂ) * Complex.I))
          (α⁻¹ * g ((s : ℂ) + (z.im : ℂ) * Complex.I)) s := by
        simpa [Function.comp_def, smul_eq_mul] using ((hF_deriv _ hsk1).const_mul α⁻¹).scomp s hlin
      have h2 : HasDerivAt (fun t : ℝ => Tk ((t : ℂ) + (z.im : ℂ) * Complex.I))
          (deriv Tk ((s : ℂ) + (z.im : ℂ) * Complex.I)) s := by
        have hd := (hTk_diff.differentiableAt ((slitHalf_isOpen hq0 hq1 k).mem_nhds hsk)).hasDerivAt
        simpa [Function.comp_def, smul_eq_mul] using hd.scomp s hlin
      -- Differentiate Tk (w + 1) = exp (α * Tk w) at w = s + i y to get g w = α * deriv Tk w
      have hgw : α⁻¹ * g ((s : ℂ) + (z.im : ℂ) * Complex.I) = deriv Tk ((s : ℂ) + (z.im : ℂ) * Complex.I) := by
        have hsk_add := (slitHalf_add_one hq0 hq1 k hsk1).1
        have hd1 : HasDerivAt (fun w => Tk (w + 1)) (deriv Tk ((s : ℂ) + (z.im : ℂ) * Complex.I + 1))
            ((s : ℂ) + (z.im : ℂ) * Complex.I) := by
          have hd := (hTk_diff.differentiableAt ((slitHalf_isOpen hq0 hq1 k).mem_nhds hsk_add)).hasDerivAt
          simpa [Function.comp_def] using hd.comp ((s : ℂ) + (z.im : ℂ) * Complex.I) ((hasDerivAt_id _).add_const (1 : ℂ))
        have hd_self := (hTk_diff.differentiableAt ((slitHalf_isOpen hq0 hq1 k).mem_nhds hsk)).hasDerivAt
        have hd2 : HasDerivAt (fun w => Complex.exp (α * Tk w))
            (Complex.exp (α * Tk ((s : ℂ) + (z.im : ℂ) * Complex.I)) * (α * deriv Tk ((s : ℂ) + (z.im : ℂ) * Complex.I)))
            ((s : ℂ) + (z.im : ℂ) * Complex.I) := (hd_self.const_mul α).cexp
        have hev : (fun w => Tk (w + 1)) =ᶠ[𝓝 ((s : ℂ) + (z.im : ℂ) * Complex.I)] (fun w => Complex.exp (α * Tk w)) :=
          Filter.eventually_of_mem ((slitHalf_isOpen hq0 hq1 k).mem_nhds hsk) hTk_func
        have hdu := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
        simp only [g, hdu, hTk_func _ hsk]
        rw [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), inv_mul_cancel_left₀ hα_ne]
      have hsub := h1.sub h2
      rw [hgw, sub_self] at hsub
      exact hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hδ_deriv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    have hδz : δ z.re = δ 0 := sub_eq_zero.mp hftc.symm
    have hδ0 : δ 0 = 0 := by
      simp only [δ, Tk1, F, Complex.ofReal_zero, zero_add, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero,
        Complex.mul_im, zero_add, intervalIntegral.integral_same, add_zero, inv_mul_cancel_left₀ hα_ne]
      rw [hTk_base _ (by simp), show T0 ((z.im : ℂ) * Complex.I) = H ((q : ℂ) ^ ((z.im : ℂ) * Complex.I)) from rfl,
        sub_self]
    rw [hδ0] at hδz
    simpa [δ, Complex.re_add_im] using sub_eq_zero.mp hδz
  -- Periodicity of Tk1
  have hTk1_per : ∀ z ∈ slitHalf q (k + 1), Tk1 (z + period q) = Tk1 z := by
    intro z hz
    have hre : (z + period q).re = z.re := by simp [period_re]
    have him : ((z + period q).im : ℂ) * Complex.I = (z.im : ℂ) * Complex.I + period q := by
      apply Complex.ext <;> simp [period_re, period_im]
    have hT0_per : T0 ((z.im : ℂ) * Complex.I + period q) = T0 ((z.im : ℂ) * Complex.I) := by
      simp only [T0, cpow_period hq0 hq1]
    have hg_per : ∀ s ∈ Set.uIcc (0 : ℝ) z.re,
        g ((s : ℂ) + ((z.im : ℂ) * Complex.I + period q)) = g ((s : ℂ) + (z.im : ℂ) * Complex.I) := by
      intro s hs
      have hseg := slitHalf_seg_mem hq0 hq1 k hz hs
      have hseg1 := (slitHalf_add_one hq0 hq1 k hseg).1
      have hev : (fun w => Tk (w + period q)) =ᶠ[𝓝 ((s : ℂ) + (z.im : ℂ) * Complex.I + 1)] Tk :=
        Filter.eventually_of_mem ((slitHalf_isOpen hq0 hq1 k).mem_nhds hseg1) hTk_per
      have hd_shift : deriv Tk ((s : ℂ) + ((z.im : ℂ) * Complex.I + period q) + 1) =
          deriv Tk ((s : ℂ) + (z.im : ℂ) * Complex.I + 1) := by
        have hcomp : deriv (fun w => Tk (w + period q)) ((s : ℂ) + (z.im : ℂ) * Complex.I + 1) =
            deriv Tk (((s : ℂ) + (z.im : ℂ) * Complex.I + 1) + period q) := deriv_comp_add_const _ _ _
        rw [← show ((s : ℂ) + (z.im : ℂ) * Complex.I + 1) + period q =
            (s : ℂ) + ((z.im : ℂ) * Complex.I + period q) + 1 by ring, ← hcomp, hev.deriv_eq]
      have hv_shift : Tk ((s : ℂ) + ((z.im : ℂ) * Complex.I + period q) + 1) =
          Tk ((s : ℂ) + (z.im : ℂ) * Complex.I + 1) := by
        rw [← show ((s : ℂ) + (z.im : ℂ) * Complex.I + 1) + period q =
            (s : ℂ) + ((z.im : ℂ) * Complex.I + period q) + 1 by ring]
        exact hTk_per _ hseg1
      simp only [g, hd_shift, hv_shift]
    simp only [Tk1, F, hre, him, hT0_per]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs; exact hg_per s hs
  -- Functional equation for Tk1
  have hTk1_func : ∀ z ∈ slitHalf q (k + 1), Tk1 (z + 1) = Complex.exp (α * Tk1 z) := by
    intro z hz
    have hz1 := (slitHalf_add_one hq0 hq1 k hz).1
    rw [hTk1_eq_Tk (z + 1) hz1]
    simp only [Tk1, mul_inv_cancel_left₀ hα_ne]
    exact (hF_exp z hz).symm
  -- Base agreement
  have hTk1_base : ∀ z : ℂ, -2 < z.re → Tk1 z = H ((q : ℂ) ^ z) := by
    intro z hz
    have hz_k : z ∈ slitHalf q k := ⟨(mem_slitPlane_iff hq0 hq1 z).mpr (fun _ _ => hz), by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith⟩
    rw [hTk1_eq_Tk z hz_k, hTk_base z hz]
  -- Zero uniqueness on slitHalf q (k + 1)
  have hTk1_zero : ∀ z ∈ slitHalf q (k + 1), Tk1 z = 0 → ∃ n : ℤ, z = (-1 : ℂ) + (n : ℂ) * period q := by
    intro z hz h0
    have hz1_mem : z + 1 ∈ slitHalf q k := (slitHalf_add_one hq0 hq1 k hz).1
    have hz1_val : Tk (z + 1) = (tower q 0 : ℂ) := by
      have hfe := hTk1_func z hz
      rw [hTk1_eq_Tk (z + 1) hz1_mem, h0, mul_zero, Complex.exp_zero] at hfe
      simpa [tower] using hfe
    have hiter : ∀ j : ℕ, (z + 1) + (j : ℂ) ∈ slitHalf q k ∧ Tk ((z + 1) + (j : ℂ)) = (tower q j : ℂ) := by
      intro j
      induction j with
      | zero => simpa using And.intro hz1_mem hz1_val
      | succ j ih =>
        have hmem_succ : (z + 1) + ((j + 1 : ℕ) : ℂ) ∈ slitHalf q k := by
          obtain ⟨hjs, hjre⟩ := ih.1
          rw [mem_slitPlane_iff hq0 hq1] at hjs
          refine ⟨(mem_slitPlane_iff hq0 hq1 _).mpr fun n him => ?_, ?_⟩
          · have him' : ((z + 1) + (j : ℂ)).im = (n : ℝ) * (2 * Real.pi / Real.log q) := by
              simpa using him
            have := hjs n him'
            simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one] at this ⊢
            linarith
          · simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one] at hjre ⊢
            linarith
        refine ⟨hmem_succ, ?_⟩
        have hadd : (z + 1) + ((j + 1 : ℕ) : ℂ) = ((z + 1) + (j : ℂ)) + 1 := by push_cast; ring
        rw [hadd, hTk_func _ ih.1, ih.2, tower, base_rpow_eq_exp, Complex.ofReal_exp, Complex.ofReal_mul]
    -- Pick j large enough that -2 < ((z + 1) + j).re
    obtain ⟨j, hj⟩ := exists_nat_gt (-(z.re + 1) - 1)
    have hre_gt : -2 < ((z + 1) + (j : ℂ)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]; linarith
    have hH_eq : H ((q : ℂ) ^ ((z + 1) + (j : ℂ))) = (tower q j : ℂ) := by
      rw [← hTk_base _ hre_gt, (hiter j).2]
    have hball : (q : ℂ) ^ ((z + 1) + (j : ℂ)) ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hre_gt
    have hpow_eq := hH_val j _ hball hH_eq
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq0.ne'), Complex.cpow_natCast] at hpow_eq
    have hqz1 : (q : ℂ) ^ (z + 1) = 1 :=
      mul_right_cancel₀ (pow_ne_zero j (Complex.ofReal_ne_zero.mpr hq0.ne')) (by simpa [one_mul] using hpow_eq)
    obtain ⟨n, hn⟩ := (cpow_eq_one_iff hq0 hq1 (z + 1)).mp hqz1
    exact ⟨n, by linear_combination hn⟩
  exact ⟨Tk1, hTk1_diff, hTk1_per, hTk1_func, hTk1_eq_Tk, hTk1_base, hTk1_zero⟩

/-! Section 6: Complete monotonicity and Uniqueness (Conjectures 3 & 4) -/

lemma contDiffOn_iteratedDeriv_Ioi {g : ℝ → ℝ} (hg : ContDiffOn ℝ ⊤ g (Set.Ioi (-2))) (k : ℕ) :
    ContDiffOn ℝ ⊤ (iteratedDeriv k g) (Set.Ioi (-2)) := by
  intro x hx
  have h1 : ContDiffWithinAt ℝ ⊤ (iteratedFDerivWithin ℝ k g (Set.Ioi (-2))) (Set.Ioi (-2)) x :=
    (hg x hx).iteratedFDerivWithin_right isOpen_Ioi.uniqueDiffOn (by simp) hx
  have h2 : ContDiffAt ℝ ⊤ (fun y => iteratedFDerivWithin ℝ k g (Set.Ioi (-2)) y (fun _ => (1 : ℝ))) x :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => (1 : ℝ))).contDiff.contDiffAt).comp x
      (h1.contDiffAt (isOpen_Ioi.mem_nhds hx))
  have hev : iteratedDeriv k g =ᶠ[𝓝 x] (fun y => iteratedFDerivWithin ℝ k g (Set.Ioi (-2)) y (fun _ => (1 : ℝ))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have hEq := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) (s := Set.Ioi (-2)) k isOpen_Ioi hy
    rw [hEq]
  exact (h2.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Taylor expansion with integral remainder for a smooth real function on `Ioi (-2)`,
    written in alternating-sign form at `x ≤ R`. -/
lemma taylor_alt_integral {g : ℝ → ℝ} (hg : ContDiffOn ℝ ⊤ g (Set.Ioi (-2)))
    {x R : ℝ} (hx : -2 < x) (hxR : x ≤ R) :
    ∀ m : ℕ, 1 ≤ m →
      g x = (∑ k ∈ Finset.range m,
          ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R - x) ^ k) +
        ∫ t in x..R, ((t - x) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) *
          ((-1 : ℝ) ^ m * iteratedDeriv m g t) := by
  have hsub : Set.uIcc x R ⊆ Set.Ioi (-2) := by
    rw [Set.uIcc_of_le hxR]
    intro t ht; exact Set.mem_Ioi.mpr (lt_of_lt_of_le hx ht.1)
  have hcd : ∀ k : ℕ, ContDiffOn ℝ ⊤ (iteratedDeriv k g) (Set.Ioi (-2)) :=
    contDiffOn_iteratedDeriv_Ioi hg
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g) (f' := deriv g) (a := x) (b := R)
        (fun t ht => ((hcd 0).differentiableOn (by simp) t (hsub ht)).differentiableAt
          (isOpen_Ioi.mem_nhds (hsub ht)) |>.hasDerivAt)
        (by
          have h1 := (hcd 1).continuousOn.mono hsub
          rw [iteratedDeriv_one] at h1
          exact h1.intervalIntegrable)
      have hsum1 : (∑ k ∈ Finset.range 1,
          ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R - x) ^ k) = g R := by
        simp
      have hint1 : (∫ t in x..R, ((t - x) ^ 0 / (Nat.factorial 0 : ℝ)) *
          ((-1 : ℝ) ^ 1 * iteratedDeriv 1 g t)) = -(∫ t in x..R, deriv g t) := by
        rw [← intervalIntegral.integral_neg]
        congr 1; ext t; simp [iteratedDeriv_one]
      change g x = (∑ k ∈ Finset.range 1,
          ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R - x) ^ k) +
        ∫ t in x..R, ((t - x) ^ 0 / (Nat.factorial 0 : ℝ)) *
          ((-1 : ℝ) ^ 1 * iteratedDeriv 1 g t)
      rw [hsum1, hint1, hftc]
      ring
    | succ m =>
      have hprev := ih (Nat.succ_pos m)
      rw [Finset.sum_range_succ, add_assoc]
      rw [hprev]
      congr 1
      let φ : ℝ → ℝ := fun t =>
        ((t - x) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
          ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)
      let ψ1 : ℝ → ℝ := fun t =>
        ((t - x) ^ m / (Nat.factorial m : ℝ)) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)
      let ψ2 : ℝ → ℝ := fun t =>
        ((t - x) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
          ((-1 : ℝ) ^ (m + 2) * iteratedDeriv (m + 2) g t)
      have hφ_deriv : ∀ t ∈ Set.uIcc x R, HasDerivAt φ (ψ1 t - ψ2 t) t := by
        intro t ht
        have hd1 : HasDerivAt (fun s : ℝ => (s - x) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
            ((t - x) ^ m / (Nat.factorial m : ℝ)) t := by
          have h1 : HasDerivAt (fun s : ℝ => (s - x) ^ (m + 1))
              (((m + 1 : ℕ) : ℝ) * (t - x) ^ m) t := by
            have h0 := ((hasDerivAt_id t).sub_const x).pow (m + 1)
            rw [Nat.add_sub_cancel, mul_one] at h0
            exact h0
          have h2 := h1.div_const (Nat.factorial (m + 1) : ℝ)
          have heq : ((m + 1 : ℕ) : ℝ) * (t - x) ^ m / (Nat.factorial (m + 1) : ℝ) =
              (t - x) ^ m / (Nat.factorial m : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            field_simp [hm1, hfm]
          rwa [heq] at h2
        have hd2 : HasDerivAt (fun s => (-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g s)
            ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 2) g t) t := by
          have hdg : HasDerivAt (iteratedDeriv (m + 1) g) (deriv (iteratedDeriv (m + 1) g) t) t :=
            ((hcd (m + 1)).differentiableOn (by simp) t (hsub ht)).differentiableAt
              (isOpen_Ioi.mem_nhds (hsub ht)) |>.hasDerivAt
          have hsucc : deriv (iteratedDeriv (m + 1) g) t = iteratedDeriv (m + 2) g t := by
            rw [← iteratedDeriv_succ]
          rw [hsucc] at hdg
          exact hdg.const_mul _
        have hmul := hd1.mul hd2
        have heq_d : (t - x) ^ m / (Nat.factorial m : ℝ) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t) +
            (t - x) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 2) g t) =
            ψ1 t - ψ2 t := by
          simp only [ψ1, ψ2, pow_succ (-1 : ℝ) (m + 1)]
          ring
        rwa [heq_d] at hmul
      have hψ1_int : IntervalIntegrable ψ1 MeasureTheory.volume x R :=
        (((continuousOn_id.sub continuousOn_const).pow m |>.div_const _).mul
          (continuousOn_const.mul ((hcd (m + 1)).continuousOn.mono hsub))).intervalIntegrable
      have hψ2_int : IntervalIntegrable ψ2 MeasureTheory.volume x R :=
        (((continuousOn_id.sub continuousOn_const).pow (m + 1) |>.div_const _).mul
          (continuousOn_const.mul ((hcd (m + 2)).continuousOn.mono hsub))).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv (hψ1_int.sub hψ2_int)
      rw [intervalIntegral.integral_sub hψ1_int hψ2_int] at hftc
      have hφx : φ x = 0 := by simp [φ, zero_pow (Nat.succ_ne_zero m)]
      rw [hφx, sub_zero] at hftc
      have hφR : φ R = ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g R / (Nat.factorial (m + 1) : ℝ)) *
          (R - x) ^ (m + 1) := by
        simp only [φ]; ring
      have hgoal : (∫ t in x..R, ψ1 t) = φ R + ∫ t in x..R, ψ2 t := by linarith
      simpa only [Nat.add_sub_cancel, ψ1, ψ2, hφR] using hgoal

/-- A completely monotone function `g` on `Ioi (-2)` extends holomorphically to `{z | -1 < z.re}`
    with uniform bound `‖G z‖ ≤ g (-1)`. -/
lemma holomorphic_extension_of_completelyMonotone {g : ℝ → ℝ}
    (hg : CompletelyMonotoneOn g (Set.Ioi (-2))) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z : ℂ | -1 < z.re} ∧
      (∀ z : ℂ, -1 < z.re → ‖G z‖ ≤ g (-1)) ∧
      (∀ x : ℝ, -1 < x → G (x : ℂ) = (g x : ℂ)) := by
  -- For any R > -1, define the Taylor series around R on ball (R : ℂ) (R + 1)
  have hterm_nonneg : ∀ (R : ℝ), -1 < R → ∀ k : ℕ,
      0 ≤ ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R + 1) ^ k := by
    intro R hR k
    have h1 := hg.2 k R (Set.mem_Ioi.mpr (by linarith))
    have h2 : (0 : ℝ) ≤ (R + 1) ^ k := pow_nonneg (by linarith) k
    have h3 : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hrem_nonneg : ∀ {x R : ℝ}, -2 < x → x ≤ R → ∀ m : ℕ, 1 ≤ m →
      0 ≤ ∫ t in x..R, ((t - x) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) *
        ((-1 : ℝ) ^ m * iteratedDeriv m g t) := by
    intro x R hx hxR m _
    apply intervalIntegral.integral_nonneg hxR
    intro t ht
    have h1 := hg.2 m t (Set.mem_Ioi.mpr (by linarith [ht.1]))
    have h2 : 0 ≤ t - x := by linarith [ht.1]
    positivity
  have hsum_le : ∀ (R : ℝ), -1 < R →
      Summable (fun k : ℕ => ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R + 1) ^ k) ∧
      (∑' k : ℕ, ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R + 1) ^ k) ≤ g (-1) := by
    intro R hR
    have hpart : ∀ m : ℕ,
        (∑ k ∈ Finset.range m,
          ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R + 1) ^ k) ≤ g (-1) := by
      intro m
      cases m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have := hg.2 0 (-1) (by norm_num)
        simpa using this
      | succ m =>
        have htay := taylor_alt_integral hg.1 (x := -1) (R := R) (by norm_num) hR.le (m + 1) (Nat.succ_pos m)
        have hrem := hrem_nonneg (x := -1) (R := R) (by norm_num) hR.le (m + 1) (Nat.succ_pos m)
        have hr1 : R - (-1 : ℝ) = R + 1 := by ring
        rw [hr1] at htay
        linarith
    exact ⟨summable_of_sum_range_le (hterm_nonneg R hR) hpart,
      Real.tsum_le_of_sum_range_le (hterm_nonneg R hR) hpart⟩
  -- Local Taylor series function G_R
  let GR : ℝ → ℂ → ℂ := fun R z =>
    ∑' k : ℕ, (((iteratedDeriv k g R / (Nat.factorial k : ℝ)) : ℝ) : ℂ) * (z - (R : ℂ)) ^ k
  have hGR_norm : ∀ (R : ℝ), -1 < R → ∀ z : ℂ, ‖z - (R : ℂ)‖ ≤ R + 1 → ‖GR R z‖ ≤ g (-1) := by
    intro R hR z hz
    have hsumm := (hsum_le R hR).1
    have hbd : ∀ k : ℕ,
        ‖(((iteratedDeriv k g R / (Nat.factorial k : ℝ)) : ℝ) : ℂ) * (z - (R : ℂ)) ^ k‖ ≤
        ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R + 1) ^ k := by
      intro k
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hnonneg : 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ) := by
        have := hg.2 k R (Set.mem_Ioi.mpr (by linarith)); positivity
      have habs : |iteratedDeriv k g R / (Nat.factorial k : ℝ)| =
          (-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ) := by
        rw [← abs_of_nonneg hnonneg, abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [habs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz k) hnonneg
    have hsn : Summable (fun k : ℕ =>
        ‖(((iteratedDeriv k g R / (Nat.factorial k : ℝ)) : ℝ) : ℂ) * (z - (R : ℂ)) ^ k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hsumm
    calc ‖GR R z‖ ≤ ∑' k : ℕ,
          ‖(((iteratedDeriv k g R / (Nat.factorial k : ℝ)) : ℝ) : ℂ) * (z - (R : ℂ)) ^ k‖ :=
          norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k : ℕ, ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R + 1) ^ k :=
          Summable.tsum_le_tsum hbd hsn hsumm
      _ ≤ g (-1) := (hsum_le R hR).2
  have hGR_eq_real : ∀ (R x : ℝ), -1 < x → x ≤ R → GR R (x : ℂ) = (g x : ℂ) := by
    intro R x hx hxR
    have hR : -1 < R := lt_of_lt_of_le hx hxR
    -- Show remainder R_m(x) -> 0 as m -> ∞
    have hrem_lim : Tendsto (fun m : ℕ =>
        ∫ t in x..R, ((t - x) ^ m / (Nat.factorial m : ℝ)) *
          ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)) atTop (𝓝 0) := by
      set ρ := (R - x) / (R + 1)
      have hρ_nonneg : 0 ≤ ρ := div_nonneg (by linarith) (by linarith)
      have hρ_lt1 : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hbd : ∀ m : ℕ,
          0 ≤ (∫ t in x..R, ((t - x) ^ m / (Nat.factorial m : ℝ)) *
              ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)) ∧
          (∫ t in x..R, ((t - x) ^ m / (Nat.factorial m : ℝ)) *
              ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)) ≤ ρ ^ m * g (-1) := by
        intro m
        refine ⟨hrem_nonneg (by linarith) hxR (m + 1) (Nat.succ_pos m), ?_⟩
        -- Pointwise on [x, R]: t - x ≤ ρ * (t + 1)
        have hpt : ∀ t ∈ Set.Icc x R,
            ((t - x) ^ m / (Nat.factorial m : ℝ)) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t) ≤
            ρ ^ m * (((t - (-1 : ℝ)) ^ m / (Nat.factorial m : ℝ)) *
              ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)) := by
          intro t ht
          have hlin : t - x ≤ ρ * (t - (-1 : ℝ)) := by
            simp only [ρ, sub_neg_eq_add]
            rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
            nlinarith [ht.1, ht.2]
          have hpow : (t - x) ^ m ≤ ρ ^ m * (t - (-1 : ℝ)) ^ m := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [ht.1]) hlin m
          have hg_nn := hg.2 (m + 1) t (Set.mem_Ioi.mpr (by linarith [ht.1]))
          have hstep : (t - x) ^ m / (Nat.factorial m : ℝ) ≤
              ρ ^ m * ((t - (-1 : ℝ)) ^ m / (Nat.factorial m : ℝ)) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
          have hmul := mul_le_mul_of_nonneg_right hstep hg_nn
          simpa [mul_assoc] using hmul
        have hcd := contDiffOn_iteratedDeriv_Ioi hg.1 (m + 1)
        have hcont1 : ContinuousOn (fun t : ℝ => ((t - x) ^ m / (Nat.factorial m : ℝ)) *
            ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)) (Set.uIcc x R) :=
          (((continuousOn_id.sub continuousOn_const).pow m |>.div_const _).mul
            (continuousOn_const.mul (hcd.continuousOn.mono (by
              rw [Set.uIcc_of_le hxR]; intro t ht; exact Set.mem_Ioi.mpr (by linarith [ht.1])))))
        have hcont2 : ContinuousOn (fun t : ℝ => ((t - (-1 : ℝ)) ^ m / (Nat.factorial m : ℝ)) *
            ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)) (Set.uIcc (-1) R) :=
          (((continuousOn_id.sub continuousOn_const).pow m |>.div_const _).mul
            (continuousOn_const.mul (hcd.continuousOn.mono (by
              rw [Set.uIcc_of_le hR.le]; intro t ht; exact Set.mem_Ioi.mpr (by linarith [ht.1])))))
        have hle1 : (∫ t in x..R, ((t - x) ^ m / (Nat.factorial m : ℝ)) *
              ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)) ≤
            ρ ^ m * ∫ t in x..R, ((t - (-1 : ℝ)) ^ m / (Nat.factorial m : ℝ)) *
              ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hxR hcont1.intervalIntegrable
            ((continuousOn_const.mul (hcont2.mono (by
              rw [Set.uIcc_of_le hxR, Set.uIcc_of_le hR.le]
              intro t ht; exact ⟨by linarith [ht.1], ht.2⟩))).intervalIntegrable) hpt
        have hle2 : (∫ t in x..R, ((t - (-1 : ℝ)) ^ m / (Nat.factorial m : ℝ)) *
              ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)) ≤
            ∫ t in (-1 : ℝ)..R, ((t - (-1 : ℝ)) ^ m / (Nat.factorial m : ℝ)) *
              ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t) := by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            ((hcont2.mono (by rw [Set.uIcc_of_le hx.le, Set.uIcc_of_le hR.le]; intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable (μ := MeasureTheory.volume))
            ((hcont2.mono (by rw [Set.uIcc_of_le hxR, Set.uIcc_of_le hR.le]; intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable (μ := MeasureTheory.volume))
          have hnn : 0 ≤ ∫ t in (-1 : ℝ)..x, ((t - (-1 : ℝ)) ^ m / (Nat.factorial m : ℝ)) *
              ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t) :=
            intervalIntegral.integral_nonneg hx.le (fun t ht => by
              have h1 := hg.2 (m + 1) t (Set.mem_Ioi.mpr (by linarith [ht.1]))
              have h2 : 0 ≤ t - (-1 : ℝ) := by linarith [ht.1]
              exact mul_nonneg (div_nonneg (pow_nonneg h2 m) (Nat.cast_nonneg _)) h1)
          linarith
        have hle3 : (∫ t in (-1 : ℝ)..R, ((t - (-1 : ℝ)) ^ m / (Nat.factorial m : ℝ)) *
              ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)) ≤ g (-1) := by
          have htay := taylor_alt_integral hg.1 (x := -1) (R := R) (by norm_num) hR.le (m + 1) (Nat.succ_pos m)
          have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R - (-1 : ℝ)) ^ k :=
            Finset.sum_nonneg fun k _ => by
              have hr1 : R - (-1 : ℝ) = R + 1 := by ring
              rw [hr1]; exact hterm_nonneg R hR k
          simp only [Nat.add_sub_cancel] at htay
          linarith
        exact hle1.trans (mul_le_mul_of_nonneg_left (hle2.trans hle3) (pow_nonneg hρ_nonneg m))
      have htop : Tendsto (fun m : ℕ => ρ ^ m * g (-1)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt1).mul_const (g (-1))
      exact squeeze_zero (fun m => (hbd m).1) (fun m => (hbd m).2) htop
    -- Therefore the real Taylor series sums to g x
    have hreal_sum : HasSum (fun k : ℕ => (iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (x - R) ^ k) (g x) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hshift : Tendsto (fun m : ℕ =>
            ∑ k ∈ Finset.range (m + 1), (iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (x - R) ^ k)
            atTop (𝓝 (g x)) := by
          have heq : (fun m : ℕ =>
              ∑ k ∈ Finset.range (m + 1), (iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (x - R) ^ k) =
              (fun m : ℕ => g x - ∫ t in x..R, ((t - x) ^ m / (Nat.factorial m : ℝ)) *
                ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) g t)) := by
            ext m
            have htay := taylor_alt_integral hg.1 (by linarith) hxR (m + 1) (Nat.succ_pos m)
            simp only [Nat.add_sub_cancel] at htay
            have hsum_eq : ∑ k ∈ Finset.range (m + 1),
                  ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R - x) ^ k =
                ∑ k ∈ Finset.range (m + 1),
                  (iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (x - R) ^ k := by
              apply Finset.sum_congr rfl; intro k _
              rw [show x - R = (-1 : ℝ) * (R - x) by ring, mul_pow]; ring
            linarith
          rw [heq]
          simpa using tendsto_const_nhds.sub hrem_lim
        exact (tendsto_add_atTop_iff_nat 1).mp hshift
      · intro k
        have h1 : (iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (x - R) ^ k =
            ((-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ)) * (R - x) ^ k := by
          rw [show x - R = (-1 : ℝ) * (R - x) by ring, mul_pow]; ring
        rw [h1]
        have := hg.2 k R (Set.mem_Ioi.mpr (by linarith))
        have : 0 ≤ R - x := by linarith
        positivity
    have hcomplex_sum : HasSum (fun k : ℕ =>
        (((iteratedDeriv k g R / (Nat.factorial k : ℝ)) : ℝ) : ℂ) * ((x : ℂ) - (R : ℂ)) ^ k) (g x : ℂ) := by
      have := Complex.ofRealCLM.hasSum hreal_sum
      simpa using this
    exact hcomplex_sum.tsum_eq
  -- Each GR R is differentiable on ball (R : ℂ) (R + 1)
  have hGR_diff : ∀ (R : ℝ), -1 < R → DifferentiableOn ℂ (GR R) (Metric.ball (R : ℂ) (R + 1)) := by
    intro R hR z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    obtain ⟨r, hzr, hrR⟩ := exists_between hz
    obtain ⟨r', hrr', hr'R⟩ := exists_between hrR
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hzr
    have hr'_pos : 0 < r' := lt_trans hr_pos hrr'
    have hratio : r / r' < 1 := (div_lt_one hr'_pos).mpr hrr'
    have htend : Tendsto (fun n : ℕ => (n : ℝ) * (r / r') ^ n) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one (div_nonneg hr_pos.le hr'_pos.le) hratio
    obtain ⟨C, hC⟩ := htend.bddAbove_range
    let a : ℕ → ℂ := fun k => (((iteratedDeriv k g R / (Nat.factorial k : ℝ)) : ℝ) : ℂ)
    have hsumm_r' : Summable (fun k : ℕ => ‖a k‖ * r' ^ k) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hsum_le R hR).1
      simp only [a, Complex.norm_real, Real.norm_eq_abs]
      have hnn : 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ) := by
        have := hg.2 k R (Set.mem_Ioi.mpr (by linarith)); positivity
      have habs : |iteratedDeriv k g R / (Nat.factorial k : ℝ)| =
          (-1 : ℝ) ^ k * iteratedDeriv k g R / (Nat.factorial k : ℝ) := by
        rw [← abs_of_nonneg hnn, abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [habs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'_pos.le hr'R.le k) hnn
    let u : ℕ → ℝ := fun k => (C / r) * (‖a k‖ * r' ^ k)
    have hu : Summable u := hsumm_r'.mul_left (C / r)
    have hC0 : 0 ≤ C := by
      have := hC ⟨0, rfl⟩
      simpa using this
    have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) r) hu Metric.isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected
      (g := fun k w => a k * w ^ k)
      (g' := fun k w => a k * ((k : ℂ) * w ^ (k - 1)))
      (fun k w _ => (hasDerivAt_pow k w).const_mul (a k))
      (fun k w hw => by
        rw [Metric.mem_ball, dist_zero_right] at hw
        cases k with
        | zero => simp only [Nat.cast_zero, zero_mul, mul_zero, norm_zero, u]; positivity
        | succ m =>
          simp only [Nat.add_sub_cancel, norm_mul, norm_pow, Complex.norm_natCast]
          have hwm : ‖w‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg _) hw.le m
          calc ‖a (m + 1)‖ * (((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m)
              ≤ ‖a (m + 1)‖ * (((m + 1 : ℕ) : ℝ) * r ^ m) := by gcongr
            _ = ((((m + 1 : ℕ) : ℝ) * (r / r') ^ (m + 1)) / r) * (‖a (m + 1)‖ * r' ^ (m + 1)) := by
                  rw [div_pow, pow_succ r, pow_succ r']; field_simp [hr_pos.ne', hr'_pos.ne']
            _ ≤ u (m + 1) := by dsimp [u]; gcongr; exact hC ⟨m + 1, rfl⟩)
      (Metric.mem_ball_self hr_pos)
      (by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsumm_r'
        cases k with
        | zero => simp
        | succ m => simp [zero_pow (Nat.succ_ne_zero m)]; positivity)
      (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hzr))
    have hcomp := hd.comp z ((hasDerivAt_id z).sub_const (R : ℂ))
    exact hcomp.differentiableAt.differentiableWithinAt
  -- Overlap lemma: GR R1 and GR R2 agree on ball R1 (R1 + 1) ∩ ball R2 (R2 + 1)
  have hGR_overlap : ∀ (R1 R2 : ℝ), -1 < R1 → -1 < R2 →
      ∀ z ∈ Metric.ball (R1 : ℂ) (R1 + 1) ∩ Metric.ball (R2 : ℂ) (R2 + 1), GR R1 z = GR R2 z := by
    intro R1 R2 hR1 hR2 z hz
    let U := Metric.ball (R1 : ℂ) (R1 + 1) ∩ Metric.ball (R2 : ℂ) (R2 + 1)
    have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hU_conn : IsPreconnected U :=
      ((convex_ball (R1 : ℂ) (R1 + 1)).inter (convex_ball (R2 : ℂ) (R2 + 1))).isPreconnected
    -- Pick a real point x0 = (-1 + min R1 R2) / 2 in U
    set x0 := (-1 + min R1 R2) / 2 with hx0_def
    have hx0_gt : -1 < x0 := by
      have : -1 < min R1 R2 := lt_min hR1 hR2
      linarith
    have hx0_lt1 : x0 < R1 := by have := min_le_left R1 R2; linarith
    have hx0_lt2 : x0 < R2 := by have := min_le_right R1 R2; linarith
    have hx0_mem : (x0 : ℂ) ∈ U := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith)]; linarith
      · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith)]; linarith
    have han1 : AnalyticOnNhd ℂ (GR R1) U := (hGR_diff R1 hR1).mono Set.inter_subset_left |>.analyticOnNhd hU_open
    have han2 : AnalyticOnNhd ℂ (GR R2) U := (hGR_diff R2 hR2).mono Set.inter_subset_right |>.analyticOnNhd hU_open
    -- Use identity theorem from frequent equality along real points approaching x0
    have hfreq : ∃ᶠ w in 𝓝[≠] (x0 : ℂ), GR R1 w = GR R2 w := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      obtain ⟨W, hW_open, hx0W, hWV⟩ := hV
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hW_open (x0 : ℂ) hx0W
      set t := x0 + min (δ / 2) ((min R1 R2 - x0) / 2) with ht_def
      have ht_gt : x0 < t := by
        have : 0 < min (δ / 2) ((min R1 R2 - x0) / 2) := lt_min (half_pos hδ_pos) (by
          have : x0 < min R1 R2 := by have : -1 < min R1 R2 := lt_min hR1 hR2; linarith
          linarith)
        linarith
      have ht_le1 : t ≤ R1 := by
        have h1 : t ≤ min R1 R2 := by
          have : min (δ / 2) ((min R1 R2 - x0) / 2) ≤ (min R1 R2 - x0) / 2 := min_le_right _ _
          have : x0 < min R1 R2 := by have : -1 < min R1 R2 := lt_min hR1 hR2; linarith
          linarith
        exact h1.trans (min_le_left _ _)
      have ht_le2 : t ≤ R2 := by
        have h1 : t ≤ min R1 R2 := by
          have : min (δ / 2) ((min R1 R2 - x0) / 2) ≤ (min R1 R2 - x0) / 2 := min_le_right _ _
          have : x0 < min R1 R2 := by have : -1 < min R1 R2 := lt_min hR1 hR2; linarith
          linarith
        exact h1.trans (min_le_right _ _)
      have ht_in_W : (t : ℂ) ∈ W := by
        apply hδ
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        have : min (δ / 2) ((min R1 R2 - x0) / 2) ≤ δ / 2 := min_le_left _ _
        linarith
      have ht_ne : (t : ℂ) ≠ (x0 : ℂ) := by
        intro h; have := Complex.ofReal_injective h; linarith
      refine ⟨(t : ℂ), hWV ⟨ht_in_W, ht_ne⟩, ?_⟩
      rw [hGR_eq_real R1 t (by linarith) ht_le1, hGR_eq_real R2 t (by linarith) ht_le2]
    exact han1.eqOn_of_preconnected_of_frequently_eq han2 hU_conn hx0_mem hfreq hz
  -- Patch GR using R(z) = max (z.re + 1) (((z.re + 1)^2 + z.im^2) / (2 * (z.re + 1)) + 1)
  let Rof : ℂ → ℝ := fun z => max (z.re + 1) (((z.re + 1) ^ 2 + z.im ^ 2) / (2 * (z.re + 1)) + 1)
  have hmem_Rof : ∀ z : ℂ, -1 < z.re → -1 < Rof z ∧ z ∈ Metric.ball (Rof z : ℂ) (Rof z + 1) := by
    intro z hz
    have hpos : 0 < z.re + 1 := by linarith
    have hge1 : ((z.re + 1) ^ 2 + z.im ^ 2) / (2 * (z.re + 1)) + 1 ≤ Rof z := le_max_right _ _
    have hRgt : -1 < Rof z := by
      have : 0 ≤ ((z.re + 1) ^ 2 + z.im ^ 2) / (2 * (z.re + 1)) := by positivity
      linarith
    refine ⟨hRgt, ?_⟩
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsq : ‖z - (Rof z : ℂ)‖ ^ 2 < (Rof z + 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      have hcalc : (z.re + 1) ^ 2 + z.im ^ 2 ≤ 2 * (z.re + 1) * (Rof z - 1) := by
        have h1 : ((z.re + 1) ^ 2 + z.im ^ 2) / (2 * (z.re + 1)) ≤ Rof z - 1 := by linarith
        exact (div_le_iff₀ (by linarith)).mp h1 |> fun h => by linarith
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
  let G : ℂ → ℂ := fun z => GR (Rof z) z
  refine ⟨G, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hRgt, hz_ball⟩ := hmem_Rof z hz
    have hdiff_at : DifferentiableAt ℂ (GR (Rof z)) z :=
      (hGR_diff (Rof z) hRgt).differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)
    have hev : G =ᶠ[𝓝 z] GR (Rof z) := by
      have hopen : IsOpen ({w : ℂ | -1 < w.re} ∩ Metric.ball (Rof z : ℂ) (Rof z + 1)) :=
        (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
      filter_upwards [hopen.mem_nhds ⟨hz, hz_ball⟩] with w ⟨hw_re, hw_ball⟩
      obtain ⟨hRw, hw_own⟩ := hmem_Rof w hw_re
      exact hGR_overlap (Rof w) (Rof z) hRw hRgt w ⟨hw_own, hw_ball⟩
    exact (hdiff_at.congr_of_eventuallyEq hev).differentiableWithinAt
  · intro z hz
    obtain ⟨hRgt, hz_ball⟩ := hmem_Rof z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz_ball
    exact hGR_norm (Rof z) hRgt z hz_ball.le
  · intro x hx
    have hRx : x ≤ Rof (x : ℂ) := by
      have : x + 1 ≤ Rof (x : ℂ) := by simpa [Rof] using le_max_left (x + 1) _
      linarith
    exact hGR_eq_real (Rof (x : ℂ)) x hx hRx

/-- Carlson-type uniqueness via Blaschke products and Maximum Modulus Principle:
    a holomorphic function on `{z | -1 < z.re}` bounded on `{z | 0 ≤ z.re}` vanishing on `ℕ` is `0`. -/
lemma carlson_bounded {D : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ D {z : ℂ | -1 < z.re})
    (hbdd : ∀ z : ℂ, 0 ≤ z.re → ‖D z‖ ≤ M)
    (hzero : ∀ n : ℕ, D (n : ℂ) = 0) :
    ∀ z : ℂ, -1 < z.re → D z = 0 := by
  -- Step 1: For any N, construct Q_N differentiable on {z | -1 < z.re} with
  -- Q_N z * ∏_{n=1}^N ((z - n) / (z + n)) = D z
  have hQ_exists : ∀ N : ℕ, ∃ Q : ℂ → ℂ,
      DifferentiableOn ℂ Q {z : ℂ | -1 < z.re} ∧
      ∀ z : ℂ, -1 < z.re →
        Q z * (∏ n ∈ Finset.Icc 1 N, (z - (n : ℂ)) / (z + (n : ℂ))) = D z := by
    intro N
    induction N with
    | zero =>
      exact ⟨D, hdiff, fun z _ => by simp⟩
    | succ N ih =>
      obtain ⟨Q, hQ_diff, hQ_eq⟩ := ih
      have hQN1 : Q ((N + 1 : ℕ) : ℂ) = 0 := by
        have hmem : -1 < (((N + 1 : ℕ) : ℂ)).re := by simp; linarith
        have heq := hQ_eq ((N + 1 : ℕ) : ℂ) hmem
        rw [hzero (N + 1)] at heq
        have hprod_ne : (∏ n ∈ Finset.Icc 1 N, (((N + 1 : ℕ) : ℂ) - (n : ℂ)) / (((N + 1 : ℕ) : ℂ) + (n : ℂ))) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro n hn
          rw [Finset.mem_Icc] at hn
          apply div_ne_zero
          · intro h
            have h1 := congrArg Complex.re h
            simp at h1
            have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn.2
            linarith
          · intro h
            have h1 := congrArg Complex.re h
            simp at h1
            have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            linarith
        exact (mul_eq_zero.mp heq).resolve_right hprod_ne
      let Q' : ℂ → ℂ := fun z => dslope Q ((N + 1 : ℕ) : ℂ) z * (z + ((N + 1 : ℕ) : ℂ))
      have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hmem_N1 : ((N + 1 : ℕ) : ℂ) ∈ {z : ℂ | -1 < z.re} := by simp; linarith
      have hdslope_diff : DifferentiableOn ℂ (dslope Q ((N + 1 : ℕ) : ℂ)) {z : ℂ | -1 < z.re} :=
        (Complex.differentiableOn_dslope (hopen.mem_nhds hmem_N1)).mpr hQ_diff
      refine ⟨Q', hdslope_diff.mul (differentiableOn_id.add (differentiableOn_const _)), ?_⟩
      intro z hz
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotin : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc, Finset.prod_insert hnotin]
      have hadd_ne : z + ((N + 1 : ℕ) : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hds : (z - ((N + 1 : ℕ) : ℂ)) * dslope Q ((N + 1 : ℕ) : ℂ) z = Q z := by
        have h1 := sub_smul_dslope Q ((N + 1 : ℕ) : ℂ) z
        rw [smul_eq_mul, hQN1, sub_zero] at h1
        exact h1
      calc Q' z * (((z - ((N + 1 : ℕ) : ℂ)) / (z + ((N + 1 : ℕ) : ℂ))) *
              ∏ n ∈ Finset.Icc 1 N, (z - (n : ℂ)) / (z + (n : ℂ)))
          = ((z - ((N + 1 : ℕ) : ℂ)) * dslope Q ((N + 1 : ℕ) : ℂ) z) *
              ∏ n ∈ Finset.Icc 1 N, (z - (n : ℂ)) / (z + (n : ℂ)) := by
            dsimp [Q']; field_simp [hadd_ne]
        _ = Q z * ∏ n ∈ Finset.Icc 1 N, (z - (n : ℂ)) / (z + (n : ℂ)) := by rw [hds]
        _ = D z := hQ_eq z hz
  -- Step 2: For any z with 0 < z.re and any N, ‖D z‖ ≤ M * ∏_{n=1}^N ‖(z - n) / (z + n)‖
  have hD_bound : ∀ (N : ℕ) (z : ℂ), 0 < z.re →
      ‖D z‖ ≤ M * ∏ n ∈ Finset.Icc 1 N, ‖(z - (n : ℂ)) / (z + (n : ℂ))‖ := by
    intro N z hz
    obtain ⟨Q, hQ_diff, hQ_eq⟩ := hQ_exists N
    -- Prove ‖Q z‖ ≤ M using Maximum Modulus Principle on U_R = {w | 0 < w.re ∧ ‖w‖ < R} as R → ∞
    have hQz_le : ‖Q z‖ ≤ M := by
      have hR_bound : ∀ R : ℝ, max ‖z‖ (N : ℝ) + 1 < R →
          ‖Q z‖ ≤ M * ((R + N) / (R - N)) ^ N := by
        intro R hR
        have hR_gt_z : ‖z‖ < R := lt_of_le_of_lt ((le_max_left _ _).trans (by linarith)) hR
        have hR_gt_N : (N : ℝ) < R := lt_of_le_of_lt ((le_max_right _ _).trans (by linarith)) hR
        have hR_pos : 0 < R := lt_of_le_of_lt (Nat.cast_nonneg N) hR_gt_N
        let U : Set ℂ := {w : ℂ | 0 < w.re ∧ ‖w‖ < R}
        have hU_bdd : Bornology.IsBounded U :=
          (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)).subset
            (fun w hw => by simpa [Metric.mem_ball, dist_zero_right] using hw.2)
        have hU_cl_sub : closure U ⊆ {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ R} := by
          apply closure_minimal
          · intro w hw; exact ⟨hw.1.le, hw.2.le⟩
          · exact (isClosed_le continuous_const Complex.continuous_re).inter
              (isClosed_le continuous_norm continuous_const)
        have hQ_dcl : DiffContOnCl ℂ Q U := by
          have hsub : closure U ⊆ {w : ℂ | -1 < w.re} :=
            hU_cl_sub.trans (fun w hw => show -1 < w.re by linarith [hw.1])
          exact ⟨hQ_diff.mono (subset_closure.trans hsub), (hQ_diff.mono hsub).continuousOn⟩
        have hfront : ∀ w ∈ frontier U, ‖Q w‖ ≤ M * ((R + N) / (R - N)) ^ N := by
          intro w hw
          have hw_cl : 0 ≤ w.re ∧ ‖w‖ ≤ R := hU_cl_sub hw.1
          have hU_open : IsOpen U :=
            (isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt continuous_norm continuous_const)
          have hw_notU : w ∉ U := by rw [frontier, hU_open.interior_eq] at hw; exact hw.2
          have hcases : w.re = 0 ∨ ‖w‖ = R := by
            by_contra h
            push_neg at h
            exact hw_notU ⟨lt_of_le_of_ne hw_cl.1 h.1.symm, lt_of_le_of_ne hw_cl.2 h.2⟩
          have heq := hQ_eq w (by linarith [hw_cl.1])
          have hnorm_eq : ‖Q w‖ * (∏ n ∈ Finset.Icc 1 N, ‖(w - (n : ℂ)) / (w + (n : ℂ))‖) = ‖D w‖ := by
            rw [← norm_prod, ← norm_mul, heq]
          rcases hcases with hre0 | hnormR
          · -- On imaginary axis: each Blaschke factor has norm 1!
            have hprod1 : (∏ n ∈ Finset.Icc 1 N, ‖(w - (n : ℂ)) / (w + (n : ℂ))‖) = 1 := by
              apply Finset.prod_eq_one
              intro n hn
              rw [Finset.mem_Icc] at hn
              rw [norm_div]
              have hsq : ‖w - (n : ℂ)‖ ^ 2 = ‖w + (n : ℂ)‖ ^ 2 := by
                rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
                simp [hre0]
              have hneq : ‖w - (n : ℂ)‖ = ‖w + (n : ℂ)‖ := by
                nlinarith [norm_nonneg (w - (n : ℂ)), norm_nonneg (w + (n : ℂ))]
              have hpos : ‖w + (n : ℂ)‖ ≠ 0 := by
                intro h0
                have h1 : w + (n : ℂ) = 0 := norm_eq_zero.mp h0
                have h2 := congrArg Complex.re h1
                simp [hre0] at h2
                omega
              rw [hneq, div_self hpos]
            rw [hprod1, mul_one] at hnorm_eq
            have hge1 : (1 : ℝ) ≤ ((R + N) / (R - N)) ^ N :=
              one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith))
            calc ‖Q w‖ = ‖D w‖ := hnorm_eq
              _ ≤ M := hbdd w hw_cl.1
              _ = M * 1 := (mul_one M).symm
              _ ≤ M * ((R + N) / (R - N)) ^ N := by gcongr
          · -- On semicircle ‖w‖ = R: each Blaschke factor has norm ≥ (R - N) / (R + N)
            have hprod_ge : ((R - N) / (R + N)) ^ N ≤
                ∏ n ∈ Finset.Icc 1 N, ‖(w - (n : ℂ)) / (w + (n : ℂ))‖ := by
              have hconst : ((R - N) / (R + N)) ^ N = ∏ _n ∈ Finset.Icc 1 N, (R - N) / (R + N) := by
                rw [Finset.prod_const, Nat.card_Icc]; simp
              rw [hconst]
              apply Finset.prod_le_prod (fun _ _ => div_nonneg (by linarith) (by linarith))
              intro n hn
              rw [Finset.mem_Icc] at hn
              rw [norm_div]
              have hn_le : (n : ℝ) ≤ N := Nat.cast_le.mpr hn.2
              have hnum : R - N ≤ ‖w - (n : ℂ)‖ := by
                have := norm_sub_norm_le w (n : ℂ)
                rw [hnormR, Complex.norm_natCast] at this
                linarith
              have hden : ‖w + (n : ℂ)‖ ≤ R + N := by
                have := norm_add_le w (n : ℂ)
                rw [hnormR, Complex.norm_natCast] at this
                linarith
              have hden_pos : 0 < ‖w + (n : ℂ)‖ := by
                rw [norm_pos_iff]
                intro h0
                have h1 := congrArg Complex.re h0
                simp at h1; linarith [hw_cl.1, show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn.1]
              exact div_le_div₀ (by linarith) hnum hden_pos hden
            have hpos_prod : 0 < ((R - N) / (R + N)) ^ N := pow_pos (div_pos (by linarith) (by linarith)) N
            have hmul : ‖Q w‖ * ((R - N) / (R + N)) ^ N ≤ M := by
              calc ‖Q w‖ * ((R - N) / (R + N)) ^ N
                  ≤ ‖Q w‖ * (∏ n ∈ Finset.Icc 1 N, ‖(w - (n : ℂ)) / (w + (n : ℂ))‖) :=
                    mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg _)
                _ = ‖D w‖ := hnorm_eq
                _ ≤ M := hbdd w hw_cl.1
            have hinv : ((R - N) / (R + N)) ^ N * ((R + N) / (R - N)) ^ N = 1 := by
              rw [← mul_pow]
              have h1 : (R - N) / (R + N) * ((R + N) / (R - N)) = 1 := by
                field_simp [show R - N ≠ 0 by linarith, show R + N ≠ 0 by linarith]
              rw [h1, one_pow]
            calc ‖Q w‖ = ‖Q w‖ * (((R - N) / (R + N)) ^ N * ((R + N) / (R - N)) ^ N) := by rw [hinv, mul_one]
              _ = (‖Q w‖ * ((R - N) / (R + N)) ^ N) * ((R + N) / (R - N)) ^ N := by ring
              _ ≤ M * ((R + N) / (R - N)) ^ N := by gcongr
        exact Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hQ_dcl hfront
          (subset_closure ⟨hz, hR_gt_z⟩)
      -- Take R → ∞
      have hlim : Tendsto (fun R : ℝ => M * ((R + N) / (R - N)) ^ N) atTop (𝓝 M) := by
        have h1 : Tendsto (fun R : ℝ => (1 + (N : ℝ) / R) / (1 - (N : ℝ) / R)) atTop (𝓝 ((1 + 0) / (1 - 0))) := by
          have hdiv : Tendsto (fun R : ℝ => (N : ℝ) / R) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          exact (tendsto_const_nhds.add hdiv).div (tendsto_const_nhds.sub hdiv) (by norm_num)
        have h2 : Tendsto (fun R : ℝ => (R + N) / (R - N)) atTop (𝓝 1) := by
          have h1' : Tendsto (fun R : ℝ => (1 + (N : ℝ) / R) / (1 - (N : ℝ) / R)) atTop (𝓝 1) := by
            simpa using h1
          refine h1'.congr' ?_
          filter_upwards [eventually_gt_atTop (max (N : ℝ) 1)] with R hR
          have hRpos : R ≠ 0 := by linarith [le_max_right (N : ℝ) 1]
          have hRN : R - N ≠ 0 := by linarith [le_max_left (N : ℝ) 1]
          field_simp [hRpos, hRN]
        simpa using (h2.pow N).const_mul M
      exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨max ‖z‖ (N : ℝ) + 2, fun R hR => hR_bound R (by linarith)⟩)
    have heq := hQ_eq z (by linarith)
    rw [← heq, norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_right hQz_le (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  -- Step 3: For real x ∈ (0, 1), ∏_{n=1}^N |(x - n) / (x + n)| → 0, so D x = 0
  have hD_zero_Ioo : ∀ x : ℝ, 0 < x → x < 1 → D (x : ℂ) = 0 := by
    intro x hx0 hx1
    have hprod_le : ∀ N : ℕ,
        (∏ n ∈ Finset.Icc 1 N, ‖((x : ℂ) - (n : ℂ)) / ((x : ℂ) + (n : ℂ))‖) ≤
        Real.exp (- x * ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      intro N
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          ‖((x : ℂ) - (n : ℂ)) / ((x : ℂ) + (n : ℂ))‖ ≤ Real.exp (- x / (n : ℝ)) := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        rw [norm_div, ← Complex.ofReal_natCast n, ← Complex.ofReal_sub, ← Complex.ofReal_add,
          Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith), abs_of_pos (by linarith)]
        have h1 : (-(x - (n : ℝ))) / (x + (n : ℝ)) = 1 - 2 * x / (x + (n : ℝ)) := by
          field_simp [show x + (n : ℝ) ≠ 0 by linarith]; ring
        rw [h1]
        have h2 : 1 - 2 * x / (x + (n : ℝ)) ≤ 1 - x / (n : ℝ) := by
          have : x / (n : ℝ) ≤ 2 * x / (x + (n : ℝ)) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith
          linarith
        have h3 : 1 - x / (n : ℝ) ≤ Real.exp (-x / (n : ℝ)) := by
          have := Real.add_one_le_exp (-x / (n : ℝ))
          rw [neg_div] at this ⊢
          linarith
        exact h2.trans h3
      calc ∏ n ∈ Finset.Icc 1 N, ‖((x : ℂ) - (n : ℂ)) / ((x : ℂ) + (n : ℂ))‖
          ≤ ∏ n ∈ Finset.Icc 1 N, Real.exp (- x / (n : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) hterm
        _ = Real.exp (∑ n ∈ Finset.Icc 1 N, (- x / (n : ℝ))) := (Real.exp_sum _ _).symm
        _ = Real.exp (- x * ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_nbij (fun n => n - 1)
            · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
            · intro a ha b hb hab; dsimp at hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
            · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
              exact ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp⟩
            · intro n hn
              rw [Finset.mem_Icc] at hn
              have hn1 : n - 1 + 1 = n := by omega
              rw [hn1]; ring
    have hharm : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop atTop := by
      simpa [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hexp_lim : Tendsto (fun N : ℕ => M * Real.exp (- x * ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hneg : Tendsto (fun N : ℕ => - x * ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) hharm
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul M
    have hle : ‖D (x : ℂ)‖ ≤ 0 := by
      apply ge_of_tendsto hexp_lim
      filter_upwards with N
      exact (hD_bound N (x : ℂ) (by simpa using hx0)).trans (mul_le_mul_of_nonneg_left (hprod_le N) hM)
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  -- Step 4: Identity theorem on {z | -1 < z.re}
  have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | -1 < z.re} := by
    have hconv : Convex ℝ {z : ℂ | -1 < z.re} := by
      intro x hx y hy a b ha hb hab
      change -1 < (a • x + b • y).re
      change -1 < x.re at hx
      change -1 < y.re at hy
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    exact hconv.isPreconnected
  have han : AnalyticOnNhd ℂ D {z : ℂ | -1 < z.re} := hdiff.analyticOnNhd hopen
  have hfreq : ∃ᶠ w in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), D w = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, hhalfW, hWV⟩ := hV
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hW_open ((1 / 2 : ℝ) : ℂ) hhalfW
    set t := (1 / 2 : ℝ) + min (δ / 2) (1 / 4) with ht_def
    have ht0 : 0 < t := by have : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ_pos) (by norm_num); linarith
    have ht1 : t < 1 := by have : min (δ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _; linarith
    have htW : (t : ℂ) ∈ W := by
      apply hδ
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by have : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ_pos) (by norm_num); linarith)]
      have : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
      linarith
    have ht_ne : (t : ℂ) ≠ ((1 / 2 : ℝ) : ℂ) := by
      intro h; have := Complex.ofReal_injective h
      have : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ_pos) (by norm_num)
      linarith
    exact ⟨(t : ℂ), hWV ⟨htW, ht_ne⟩, hD_zero_Ioo t ht0 ht1⟩
  have heq := han.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const (v := (0 : ℂ)))
    hconn (by simp; norm_num) hfreq
  intro z hz
  exact heq hz

lemma conj1_convergence {q : ℝ} {H : ℂ → ℂ} (hq0 : 0 < q) (hq1 : q < 1)
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (q ^ (-2 : ℝ))))
    (hH_interp : ∀ m : ℕ, H ((q : ℂ) ^ m) = (tower q m : ℂ)) :
    (∀ z : ℂ, -2 < z.re → HasSum (seriesTerm q z) (H ((q : ℂ) ^ z))) ∧
    TendstoLocallyUniformlyOn (partialSum q) (fun z => H ((q : ℂ) ^ z)) atTop {z : ℂ | -2 < z.re} := by
  have hpow_norm : ∀ z : ℂ, ‖(q : ℂ) ^ z‖ = q ^ z.re := fun z =>
    Complex.norm_cpow_eq_rpow_re_of_pos hq0 z
  have hpt : ∀ z : ℂ, -2 < z.re → HasSum (seriesTerm q z) (H ((q : ℂ) ^ z)) := by
    intro z hz
    set w := (q : ℂ) ^ z
    have hw_lt : ‖w‖ < q ^ (-2 : ℝ) := by
      rw [hpow_norm]; exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hz
    obtain ⟨C, ρ, hC, hρ0, hρ1, hbd⟩ := hermite_cauchy_bound hq0 hq1 (norm_nonneg w) hw_lt hH_diff hH_interp
    have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, seriesTerm q z n) atTop (𝓝 (H w)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htend : Tendsto (fun N : ℕ => C * ρ ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
      refine ⟨N0, fun N hN => ?_⟩
      rw [Complex.dist_eq, norm_sub_rev]
      have hle : ‖H w - finiteSumW q N w‖ ≤ C * ρ ^ N := hbd N w le_rfl
      have heq : ∑ n ∈ Finset.range N, seriesTerm q z n = finiteSumW q N w := rfl
      rw [heq]
      exact lt_of_le_of_lt hle (hN0 N hN)
    have hsumm : Summable (seriesTerm q z) := by
      have hgeom : Summable (fun n : ℕ => (C * (ρ + 1)) * ρ ^ n) :=
        (summable_geometric_of_lt_one hρ0 hρ1).mul_left (C * (ρ + 1))
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
      have hdiff_eq : seriesTerm q z n = (H w - finiteSumW q n w) - (H w - finiteSumW q (n + 1) w) := by
        have hsucc : finiteSumW q (n + 1) w = finiteSumW q n w + seriesTerm q z n :=
          Finset.sum_range_succ _ n
        linear_combination -hsucc
      rw [hdiff_eq]
      calc ‖(H w - finiteSumW q n w) - (H w - finiteSumW q (n + 1) w)‖
          ≤ ‖H w - finiteSumW q n w‖ + ‖H w - finiteSumW q (n + 1) w‖ := norm_sub_le _ _
        _ ≤ C * ρ ^ n + C * ρ ^ (n + 1) := add_le_add (hbd n w le_rfl) (hbd (n + 1) w le_rfl)
        _ = (C * (ρ + 1)) * ρ ^ n := by rw [pow_succ]; ring
    exact hsumm.hasSum_iff_tendsto_nat.mpr hlim
  refine ⟨hpt, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_lt continuous_const Complex.continuous_re)]
  intro K hK_sub hK_comp
  by_cases hKne : K.Nonempty
  · have hre_cont : ContinuousOn Complex.re K := Complex.continuous_re.continuousOn
    obtain ⟨zmin, hzmin_K, hzmin⟩ := hK_comp.exists_isMinOn hKne hre_cont
    have hzmin_gt : -2 < zmin.re := hK_sub hzmin_K
    set r := q ^ zmin.re
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hq0.le _
    have hr_lt : r < q ^ (-2 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hzmin_gt
    obtain ⟨C, ρ, hC, hρ0, hρ1, hbd⟩ := hermite_cauchy_bound hq0 hq1 hr_nonneg hr_lt hH_diff hH_interp
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun N : ℕ => C * ρ ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with N hN z hz
    rw [Complex.dist_eq]
    have hnorm_le : ‖(q : ℂ) ^ z‖ ≤ r := by
      rw [hpow_norm]
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (hzmin hz)
    have hle : ‖H ((q : ℂ) ^ z) - partialSum q N z‖ ≤ C * ρ ^ N := hbd N ((q : ℂ) ^ z) hnorm_le
    exact lt_of_le_of_lt hle hN
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    simp [TendstoUniformlyOn]

lemma T_full_exists {q : ℝ} {H : ℂ → ℂ} (hq0 : 0 < q) (hq1 : q < 1)
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (q ^ (-2 : ℝ))))
    (hH_func : ∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)),
      H ((q : ℂ) * w) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * H w))
    (hH_inv : H ((q : ℂ)⁻¹) = 0)
    (hH_zero : ∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)), H w = 0 → w = (q : ℂ)⁻¹)
    (hH_val : ∀ m : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)), H w = (tower q m : ℂ) → w = (q : ℂ) ^ m) :
    ∃ T : ℂ → ℂ,
      (∀ z : ℂ, -2 < z.re → T z = H ((q : ℂ) ^ z)) ∧
      DifferentiableOn ℂ T (slitPlane q) ∧
      (∀ z ∈ slitPlane q, T (z + period q) = T z) ∧
      (∀ z ∈ slitPlane q, T (z + 1) = (base q : ℂ) ^ T z) ∧
      (∀ m n : ℤ, m ≤ -2 →
        Tendsto (fun z => ‖T z‖) (𝓝[slitPlane q] ((m : ℂ) + (n : ℂ) * period q)) atTop) := by
  -- Build a coherent sequence Tseq : ℕ → ℂ → ℂ on slitHalf q k
  let P : ℕ → (ℂ → ℂ) → Prop := fun k F =>
    DifferentiableOn ℂ F (slitHalf q k) ∧
    (∀ z ∈ slitHalf q k, F (z + period q) = F z) ∧
    (∀ z ∈ slitHalf q k, F (z + 1) = Complex.exp (((q / Real.exp q : ℝ) : ℂ) * F z)) ∧
    (∀ z : ℂ, -2 < z.re → F z = H ((q : ℂ) ^ z)) ∧
    (∀ z ∈ slitHalf q k, F z = 0 → ∃ n : ℤ, z = (-1 : ℂ) + (n : ℂ) * period q)
  have hP0 : P 0 (fun z => H ((q : ℂ) ^ z)) := by
    have h0_eq : ∀ z, z ∈ slitHalf q 0 → -2 < z.re := fun z hz => by simpa [slitHalf] using hz.2
    refine ⟨?_, ?_, ?_, fun _ _ => rfl, ?_⟩
    · intro z hz
      have hre := h0_eq z hz
      have hqz : (q : ℂ) ^ z ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
        exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hre
      have hH_at := hH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hqz)
      have hpow_at : DifferentiableAt ℂ (fun w : ℂ => (q : ℂ) ^ w) z :=
        DifferentiableAt.const_cpow differentiableAt_id (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne'))
      exact (hH_at.comp z hpow_at).differentiableWithinAt
    · intro z _; dsimp only; rw [cpow_period hq0 hq1]
    · intro z hz
      have hre := h0_eq z hz
      have hqz : (q : ℂ) ^ z ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
        exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hre
      have hqadd : (q : ℂ) ^ (z + 1) = (q : ℂ) * (q : ℂ) ^ z := by
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq0.ne'), Complex.cpow_one, mul_comm]
      dsimp only
      rw [hqadd, hH_func _ hqz]
    · intro z hz h0
      have hre := h0_eq z hz
      have hqz : (q : ℂ) ^ z ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
        exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hre
      have hinv := hH_zero _ hqz h0
      have hqz1 : (q : ℂ) ^ (z + 1) = 1 := by
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq0.ne'), Complex.cpow_one, hinv,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hq0.ne')]
      obtain ⟨n, hn⟩ := (cpow_eq_one_iff hq0 hq1 (z + 1)).mp hqz1
      exact ⟨n, by linear_combination hn⟩
  have hstep : ∀ k (F : ℂ → ℂ), P k F → ∃ F', P (k + 1) F' ∧ ∀ z ∈ slitHalf q k, F' z = F z := by
    intro k F hF
    obtain ⟨F', h1, h2, h3, h4, h5, h6⟩ :=
      slitHalf_step hq0 hq1 hH_diff hH_func hH_val hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2
    exact ⟨F', ⟨h1, h2, h3, h5, h6⟩, h4⟩
  -- Build dependent sequence via Nat.rec with Classical.choose
  let seq : ∀ k : ℕ, {F : ℂ → ℂ // P k F} := Nat.rec
    ⟨fun z => H ((q : ℂ) ^ z), hP0⟩
    (fun k prev =>
      ⟨Classical.choose (hstep k prev.1 prev.2), (Classical.choose_spec (hstep k prev.1 prev.2)).1⟩)
  have hseq_agree : ∀ k : ℕ, ∀ z ∈ slitHalf q k, (seq (k + 1)).1 z = (seq k).1 z := by
    intro k z hz
    exact (Classical.choose_spec (hstep k (seq k).1 (seq k).2)).2 z hz
  have hseq_mono : ∀ {j k : ℕ}, j ≤ k → ∀ z ∈ slitHalf q j, (seq k).1 z = (seq j).1 z := by
    intro j k hjk
    induction hjk with
    | refl => intro _ _; rfl
    | @step m hjm ih =>
      intro z hz
      have hzm : z ∈ slitHalf q m := ⟨hz.1, by
        have : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hjm
        linarith [hz.2]⟩
      rw [hseq_agree m z hzm, ih z hz]
  let idx : ℂ → ℕ := fun z => Nat.ceil (max 0 (-z.re))
  have hmem_idx : ∀ z ∈ slitPlane q, z ∈ slitHalf q (idx z) := by
    intro z hz
    refine ⟨hz, ?_⟩
    have h1 : -z.re ≤ (idx z : ℝ) := (le_max_right 0 (-z.re)).trans (Nat.le_ceil _)
    linarith
  let T : ℂ → ℂ := fun z => (seq (idx z)).1 z
  have hT_eq_seq : ∀ k : ℕ, ∀ z ∈ slitHalf q k, T z = (seq k).1 z := by
    intro k z hz
    have hzi := hmem_idx z hz.1
    rcases le_total (idx z) k with h | h
    · exact (hseq_mono h z hzi).symm
    · exact hseq_mono h z hz
  have hT_base : ∀ z : ℂ, -2 < z.re → T z = H ((q : ℂ) ^ z) := by
    intro z hz
    have hz0 : z ∈ slitHalf q 0 := ⟨(mem_slitPlane_iff hq0 hq1 z).mpr (fun _ _ => hz), by simpa using hz⟩
    rw [hT_eq_seq 0 z hz0]
    exact (seq 0).2.2.2.2.1 z hz
  have hT_diff : DifferentiableOn ℂ T (slitPlane q) := by
    intro z hz
    have hzk := hmem_idx z hz
    have hdiff_at : DifferentiableAt ℂ (seq (idx z)).1 z :=
      (seq (idx z)).2.1.differentiableAt ((slitHalf_isOpen hq0 hq1 (idx z)).mem_nhds hzk)
    have hev : T =ᶠ[𝓝 z] (seq (idx z)).1 :=
      Filter.eventually_of_mem ((slitHalf_isOpen hq0 hq1 (idx z)).mem_nhds hzk) (hT_eq_seq (idx z))
    exact (hdiff_at.congr_of_eventuallyEq hev).differentiableWithinAt
  have hT_per : ∀ z ∈ slitPlane q, T (z + period q) = T z := by
    intro z hz
    have hzk := hmem_idx z hz
    have hzpk : z + period q ∈ slitHalf q (idx z) := by
      refine ⟨?_, by simp [period_re]; exact hzk.2⟩
      rw [mem_slitPlane_iff hq0 hq1]
      intro n him
      have hzs := (mem_slitPlane_iff hq0 hq1 z).mp hz
      have him' : z.im = ((n - 1 : ℤ) : ℝ) * (2 * Real.pi / Real.log q) := by
        simp only [Complex.add_im, period_im] at him
        push_cast; linarith
      simpa [period_re] using hzs (n - 1) him'
    rw [hT_eq_seq (idx z) (z + period q) hzpk, hT_eq_seq (idx z) z hzk]
    exact (seq (idx z)).2.2.1 z hzk
  have hT_func : ∀ z ∈ slitPlane q, T (z + 1) = (base q : ℂ) ^ T z := by
    intro z hz
    rw [base_cpow_eq_exp]
    have hzk := hmem_idx z hz
    have hz1k : z + 1 ∈ slitHalf q (idx z) := by
      refine ⟨?_, by simp; linarith [hzk.2]⟩
      rw [mem_slitPlane_iff hq0 hq1]
      intro n him
      have hzs := (mem_slitPlane_iff hq0 hq1 z).mp hz
      simp only [Complex.add_im, Complex.one_im, add_zero] at him
      simp only [Complex.add_re, Complex.one_re]
      linarith [hzs n him]
    rw [hT_eq_seq (idx z) (z + 1) hz1k, hT_eq_seq (idx z) z hzk]
    exact (seq (idx z)).2.2.2.1 z hzk
  -- Singularities: ‖T z‖ → ∞ as z → m + n * period q within slitPlane q, for all m ≤ -2
  have hT_sing : ∀ m n : ℤ, m ≤ -2 →
      Tendsto (fun z => ‖T z‖) (𝓝[slitPlane q] ((m : ℂ) + (n : ℂ) * period q)) atTop := by
    intro m n hm
    have hα_pos : 0 < q / Real.exp q := alpha_pos hq0
    have hind : ∀ d : ℕ,
        Tendsto (fun z => ‖T z‖) (𝓝[slitPlane q] (((-2 - (d : ℤ) : ℤ) : ℂ) + (n : ℂ) * period q)) atTop := by
      intro d
      induction d with
      | zero =>
        simp only [Nat.cast_zero, sub_zero]
        have hcont_shift : Tendsto (fun z : ℂ => ‖T (z + 1)‖)
            (𝓝[slitPlane q] (((-2 : ℤ) : ℂ) + (n : ℂ) * period q)) (𝓝 0) := by
          have hmem_at : ((-1 : ℂ) + (n : ℂ) * period q) ∈ {w : ℂ | -2 < w.re} := by
            simp [period_re]
          have hcont_H : ContinuousAt (fun w : ℂ => H ((q : ℂ) ^ w)) ((-1 : ℂ) + (n : ℂ) * period q) :=
            ((seq 0).2.1.differentiableAt ((slitHalf_isOpen hq0 hq1 0).mem_nhds
              ⟨(mem_slitPlane_iff hq0 hq1 _).mpr (fun _ _ => hmem_at), by simpa using hmem_at⟩)).continuousAt
          have hval0 : H ((q : ℂ) ^ ((-1 : ℂ) + (n : ℂ) * period q)) = 0 := by
            have hper_n : (q : ℂ) ^ ((-1 : ℂ) + (n : ℂ) * period q) = (q : ℂ)⁻¹ := by
              rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq0.ne'),
                (cpow_eq_one_iff hq0 hq1 ((n : ℂ) * period q)).mpr ⟨n, rfl⟩, mul_one,
                Complex.cpow_neg, Complex.cpow_one]
            rw [hper_n, hH_inv]
          have hadd_lim : Tendsto (fun z : ℂ => z + 1)
              (𝓝[slitPlane q] (((-2 : ℤ) : ℂ) + (n : ℂ) * period q)) (𝓝 ((-1 : ℂ) + (n : ℂ) * period q)) := by
            have h1 : Tendsto (fun z : ℂ => z + (1 : ℂ))
                (𝓝[slitPlane q] (((-2 : ℤ) : ℂ) + (n : ℂ) * period q))
                (𝓝 ((((-2 : ℤ) : ℂ) + (n : ℂ) * period q) + 1)) :=
              ((continuous_id.add continuous_const).tendsto (((-2 : ℤ) : ℂ) + (n : ℂ) * period q)).mono_left nhdsWithin_le_nhds
            have heq : (((-2 : ℤ) : ℂ) + (n : ℂ) * period q) + 1 = (-1 : ℂ) + (n : ℂ) * period q := by
              push_cast; ring
            rwa [heq] at h1
          have hT_lim : Tendsto (fun z : ℂ => T (z + 1))
              (𝓝[slitPlane q] (((-2 : ℤ) : ℂ) + (n : ℂ) * period q)) (𝓝 0) := by
            have h1 : Tendsto (fun z : ℂ => H ((q : ℂ) ^ (z + 1)))
                (𝓝[slitPlane q] (((-2 : ℤ) : ℂ) + (n : ℂ) * period q)) (𝓝 0) := by
              rw [← hval0]
              exact hcont_H.tendsto.comp hadd_lim
            refine h1.congr' ?_
            have hopen_re : {w : ℂ | -2 < w.re} ∈ 𝓝 ((-1 : ℂ) + (n : ℂ) * period q) :=
              (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem_at
            filter_upwards [hadd_lim.eventually hopen_re] with z hz
            exact (hT_base (z + 1) hz).symm
          simpa [Function.comp_def] using (continuous_norm.tendsto 0).comp hT_lim
        rw [Filter.tendsto_atTop]
        intro M
        have hpos_eps : 0 < Real.exp (-(q / Real.exp q) * max M 0) := Real.exp_pos _
        filter_upwards [hcont_shift.eventually (gt_mem_nhds hpos_eps), self_mem_nhdsWithin] with z hz hzs
        have hfe := hT_func z hzs
        rw [base_cpow_eq_exp] at hfe
        have hnorm_fe : ‖T (z + 1)‖ = Real.exp ((q / Real.exp q) * (T z).re) := by
          rw [hfe, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hnorm_fe] at hz
        have hre_lt : (q / Real.exp q) * (T z).re < -(q / Real.exp q) * max M 0 := Real.exp_lt_exp.mp hz
        have hre_neg : (T z).re < -(max M 0) := by nlinarith
        have habs : max M 0 ≤ |(T z).re| := by
          have : 0 ≤ max M 0 := le_max_right M 0
          rw [abs_of_neg (by linarith)]; linarith
        exact (le_max_left M 0).trans (habs.trans (Complex.abs_re_le_norm (T z)))
      | succ d ih =>
        have hadd_map : Tendsto (fun z : ℂ => z + 1)
            (𝓝[slitPlane q] (((-2 - ((d + 1 : ℕ) : ℤ) : ℤ) : ℂ) + (n : ℂ) * period q))
            (𝓝[slitPlane q] (((-2 - (d : ℤ) : ℤ) : ℂ) + (n : ℂ) * period q)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have h1 : Tendsto (fun z : ℂ => z + (1 : ℂ))
                (𝓝[slitPlane q] (((-2 - ((d + 1 : ℕ) : ℤ) : ℤ) : ℂ) + (n : ℂ) * period q))
                (𝓝 ((((-2 - ((d + 1 : ℕ) : ℤ) : ℤ) : ℂ) + (n : ℂ) * period q) + 1)) :=
              ((continuous_id.add continuous_const).tendsto
                (((-2 - ((d + 1 : ℕ) : ℤ) : ℤ) : ℂ) + (n : ℂ) * period q)).mono_left nhdsWithin_le_nhds
            have heq : (((-2 - ((d + 1 : ℕ) : ℤ) : ℤ) : ℂ) + (n : ℂ) * period q) + 1 =
                (((-2 - (d : ℤ) : ℤ) : ℂ) + (n : ℂ) * period q) := by push_cast; ring
            rwa [heq] at h1
          · filter_upwards [self_mem_nhdsWithin] with z hz
            rw [mem_slitPlane_iff hq0 hq1] at hz ⊢
            intro k hk
            simp only [Complex.add_im, Complex.one_im, add_zero] at hk
            simp only [Complex.add_re, Complex.one_re]
            linarith [hz k hk]
        have hshift_top : Tendsto (fun z : ℂ => ‖T (z + 1)‖)
            (𝓝[slitPlane q] (((-2 - ((d + 1 : ℕ) : ℤ) : ℤ) : ℂ) + (n : ℂ) * period q)) atTop :=
          ih.comp hadd_map
        rw [Filter.tendsto_atTop]
        intro M
        filter_upwards [hshift_top.eventually_ge_atTop (Real.exp ((q / Real.exp q) * max M 0)),
          self_mem_nhdsWithin] with z hz hzs
        have hfe := hT_func z hzs
        rw [base_cpow_eq_exp] at hfe
        have hnorm_fe : ‖T (z + 1)‖ = Real.exp ((q / Real.exp q) * (T z).re) := by
          rw [hfe, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hnorm_fe] at hz
        have hre_ge : (q / Real.exp q) * max M 0 ≤ (q / Real.exp q) * (T z).re := Real.exp_le_exp.mp hz
        have hre_ge' : max M 0 ≤ (T z).re := by nlinarith
        exact (le_max_left M 0).trans (hre_ge'.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (T z))))
    have hmeq : m = -2 - ((-2 - m).toNat : ℤ) := by omega
    rw [hmeq]
    exact hind (-2 - m).toNat
  exact ⟨T, hT_base, hT_diff, hT_per, hT_func, hT_sing⟩

/-! Glue D: Conjecture 3 (complete monotonicity) and Conjecture 4 (uniqueness) -/

lemma conj3_completelyMonotone {q c : ℝ} {H T : ℂ → ℂ} (hq0 : 0 < q) (hq1 : q < 1) (hc_pos : 0 < c)
    (hT_diff : DifferentiableOn ℂ T {z : ℂ | -2 < z.re})
    (hT_base : ∀ z : ℂ, -2 < z.re → T z = H ((q : ℂ) ^ z))
    (hH_conj : ∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)), H (star w) = star (H w))
    (hH_sum : ∀ r : ℝ, 0 ≤ r → r < q ^ (-2 : ℝ) →
      Summable (fun n : ℕ => coeffB q (n + 1) * c ^ (n + 1) * r ^ (n + 1)))
    (hH_tsum : ∀ w ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)),
      H w = (Real.exp q : ℂ) - ∑' n : ℕ, ((coeffB q (n + 1) * c ^ (n + 1) : ℝ) : ℂ) * w ^ (n + 1)) :
    (∀ x : ℝ, -2 < x → (T (x : ℂ)).im = 0) ∧
    CompletelyMonotoneOn (deriv (fun x : ℝ => (T (x : ℂ)).re)) (Set.Ioi (-2)) := by
  let tR : ℝ → ℝ := fun x => (T (x : ℂ)).re
  let a : ℕ → ℝ := fun n => coeffB q (n + 1) * c ^ (n + 1)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n =>
    mul_pos (coeffB_pos hq0 hq1 (n + 1) (by omega)) (pow_pos hc_pos (n + 1))
  have him : ∀ x : ℝ, -2 < x → (T (x : ℂ)).im = 0 := by
    intro x hx
    rw [hT_base (x : ℂ) (by simpa using hx)]
    have hpow_eq : (q : ℂ) ^ (x : ℂ) = ((q ^ x : ℝ) : ℂ) := (Complex.ofReal_cpow hq0.le x).symm
    rw [hpow_eq]
    have hmem : ((q ^ x : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq0.le x)]
      exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hx
    have hcj := hH_conj _ hmem
    have hsr : star ((q ^ x : ℝ) : ℂ) = ((q ^ x : ℝ) : ℂ) := by simp [Complex.star_def]
    rw [hsr] at hcj
    have := congrArg Complex.im hcj
    simp [Complex.star_def] at this
    linarith
  have htR_eq : ∀ x : ℝ, -2 < x →
      tR x = Real.exp q - ∑' n : ℕ, a n * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x) := by
    intro x hx
    have hpow_eq : (q : ℂ) ^ (x : ℂ) = ((q ^ x : ℝ) : ℂ) := (Complex.ofReal_cpow hq0.le x).symm
    have hmem : ((q ^ x : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq0.le x)]
      exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hx
    have hts := hH_tsum _ hmem
    have hsumm : Summable (fun n : ℕ => a n * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x)) := by
      have hs := hH_sum (q ^ x) (Real.rpow_nonneg hq0.le x) (Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hx)
      refine hs.congr fun n => ?_
      simp only [a]
      congr 1
      rw [Real.rpow_def_of_pos hq0, ← Real.exp_nat_mul]
      congr 1; ring
    have hts_c : (∑' n : ℕ, ((a n : ℝ) : ℂ) * ((q ^ x : ℝ) : ℂ) ^ (n + 1)) =
        ((∑' n : ℕ, a n * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      congr 1; ext n
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 2
      rw [Real.rpow_def_of_pos hq0, ← Real.exp_nat_mul]
      congr 1; ring
    simp only [tR, hT_base (x : ℂ) (by simpa using hx), hpow_eq, hts]
    change ((Real.exp q : ℂ) - ∑' n : ℕ, ((a n : ℝ) : ℂ) * ((q ^ x : ℝ) : ℂ) ^ (n + 1)).re = _
    rw [hts_c]
    simp [Complex.exp_ofReal_re]
  -- ContDiffOn ℝ ⊤ (deriv tR) (Ioi (-2))
  have htR_smooth : ContDiffOn ℝ ⊤ tR (Set.Ioi (-2)) := by
    have hopen_re : IsOpen {z : ℂ | -2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hT_cd : ContDiffOn ℂ ⊤ T {z : ℂ | -2 < z.re} :=
      (hT_diff.analyticOnNhd hopen_re).contDiffOn hopen_re.uniqueDiffOn
    have hT_cdR : ContDiffOn ℝ ⊤ T {z : ℂ | -2 < z.re} := hT_cd.restrict_scalars ℝ
    have hcomp : ContDiffOn ℝ ⊤ (fun x : ℝ => T (x : ℂ)) (Set.Ioi (-2)) :=
      hT_cdR.comp Complex.ofRealCLM.contDiff.contDiffOn (fun x hx => by simpa using hx)
    exact Complex.reCLM.contDiff.comp_contDiffOn hcomp
  have hderiv_smooth : ContDiffOn ℝ ⊤ (deriv tR) (Set.Ioi (-2)) := by
    have := contDiffOn_iteratedDeriv_Ioi htR_smooth 1
    rwa [iteratedDeriv_one] at this
  -- Term-by-term differentiation of tR on (Ioi (-2))
  have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hneg_log : 0 < -Real.log q := neg_pos.mpr hlog_neg
  have hsumm_deriv : ∀ (k : ℕ) (x0 : ℝ), -2 < x0 →
      Summable (fun n : ℕ => a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ k *
        Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x0)) := by
    intro k x0 hx0
    obtain ⟨x1, hx1_gt, hx1_lt⟩ := exists_between hx0
    have hq_r : Real.exp (Real.log q * (x0 - x1)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos hlog_neg (by linarith)
    set ρ := Real.exp (Real.log q * (x0 - x1))
    have hρ_pos : 0 < ρ := Real.exp_pos _
    have hbdd : ∃ C : ℝ, ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ k * ρ ^ (n + 1) ≤ C := by
      have htend : Tendsto (fun n : ℕ => ((n : ℝ) ^ k * ρ ^ n)) atTop (𝓝 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one k hρ_pos.le hq_r
      have htend2 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ k * ρ ^ (n + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (-Real.log q) ^ k * (((n + 1 : ℕ) : ℝ) ^ k * ρ ^ (n + 1))) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (htend.comp (tendsto_add_atTop_nat 1)).const_mul ((-Real.log q) ^ k)
        refine h1.congr fun n => ?_
        rw [mul_pow]; ring
      obtain ⟨C, hC⟩ := htend2.bddAbove_range
      exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
    obtain ⟨C, hC⟩ := hbdd
    have hbase_s : Summable (fun n : ℕ => a n * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x1)) := by
      have hs := hH_sum (q ^ x1) (Real.rpow_nonneg hq0.le x1) (Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hx1_gt)
      refine hs.congr fun n => ?_
      simp only [a]; congr 1
      rw [Real.rpow_def_of_pos hq0, ← Real.exp_nat_mul]; congr 1; ring
    refine Summable.of_nonneg_of_le (fun n => by have := ha_pos n; positivity) (fun n => ?_) (hbase_s.mul_left C)
    have hexp_split : Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x0) =
        ρ ^ (n + 1) * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    calc a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ k * (ρ ^ (n + 1) * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x1))
        = ((((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ k * ρ ^ (n + 1)) * (a n * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x1)) := by ring
      _ ≤ C * (a n * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x1)) :=
          mul_le_mul_of_nonneg_right (hC n) (mul_nonneg (ha_pos n).le (Real.exp_pos _).le)
  have hiter_eq : ∀ j : ℕ, ∀ x : ℝ, -2 < x →
      iteratedDeriv (j + 1) tR x =
        (-1 : ℝ) ^ j * ∑' n : ℕ, a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ (j + 1) *
          Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      rw [iteratedDeriv_one, pow_zero, one_mul]
      obtain ⟨x0, hx0_gt, hx0_lt⟩ := exists_between hx
      have hu := hsumm_deriv 1 x0 hx0_gt
      have hd := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi x0) hu isOpen_Ioi
        (convex_Ioi x0).isPreconnected
        (g := fun n y => a n * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y))
        (g' := fun n y => a n * (((n + 1 : ℕ) : ℝ) * Real.log q) *
          Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y))
        (fun n y _ => by
          have h1 := ((hasDerivAt_id y).const_mul (((n + 1 : ℕ) : ℝ) * Real.log q)).exp.const_mul (a n)
          simp only [id_eq] at h1
          have heq : a n * (Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y) * ((((n + 1 : ℕ) : ℝ) * Real.log q) * 1)) =
              a n * (((n + 1 : ℕ) : ℝ) * Real.log q) * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y) := by ring
          rwa [heq] at h1)
        (fun n y hy => by
          rw [Set.mem_Ioi] at hy
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (ha_pos n), abs_of_pos (Real.exp_pos _)]
          have habs : |((n + 1 : ℕ) : ℝ) * Real.log q| = ((n + 1 : ℕ) : ℝ) * (-Real.log q) := by
            rw [abs_of_neg (mul_neg_of_pos_of_neg (by positivity) hlog_neg)]; ring
          rw [habs, pow_one]
          have hexp_le : Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y) ≤
              Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x0) := by
            apply Real.exp_le_exp.mpr
            have hneg_c : ((n + 1 : ℕ) : ℝ) * Real.log q < 0 := mul_neg_of_pos_of_neg (by positivity) hlog_neg
            nlinarith
          exact mul_le_mul_of_nonneg_left hexp_le (by have := ha_pos n; positivity))
        (Set.mem_Ioi.mpr hx0_lt)
        (by
          have hs := hsumm_deriv 0 x hx
          simpa using hs)
        (Set.mem_Ioi.mpr hx0_lt)
      have hev : tR =ᶠ[𝓝 x] (fun y => Real.exp q - ∑' n : ℕ, a n * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y)) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) htR_eq
      have hsub : HasDerivAt (fun y : ℝ => Real.exp q - ∑' n : ℕ, a n * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y))
          (0 - ∑' n : ℕ, a n * (((n + 1 : ℕ) : ℝ) * Real.log q) * Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x)) x :=
        (hasDerivAt_const x (Real.exp q)).sub hd
      rw [hev.deriv_eq, hsub.deriv, zero_sub, ← tsum_neg]
      congr 1; ext n; rw [pow_one]; ring
    | succ j ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      obtain ⟨x0, hx0_gt, hx0_lt⟩ := exists_between hx
      have hu := hsumm_deriv (j + 2) x0 hx0_gt
      have hd := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi x0) hu isOpen_Ioi
        (convex_Ioi x0).isPreconnected
        (g := fun n y => a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ (j + 1) *
          Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y))
        (g' := fun n y => -(a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ (j + 2) *
          Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y)))
        (fun n y _ => by
          have h1 := ((hasDerivAt_id y).const_mul (((n + 1 : ℕ) : ℝ) * Real.log q)).exp.const_mul
            (a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ (j + 1))
          simp only [id_eq] at h1
          have heq : a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ (j + 1) *
              (Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y) * ((((n + 1 : ℕ) : ℝ) * Real.log q) * 1)) =
              -(a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ (j + 2) *
                Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y)) := by
            rw [pow_succ _ (j + 1)]; ring
          rwa [heq] at h1)
        (fun n y hy => by
          rw [Set.mem_Ioi] at hy
          rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by have := ha_pos n; positivity)]
          have hexp_le : Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y) ≤
              Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x0) := by
            apply Real.exp_le_exp.mpr
            have hneg_c : ((n + 1 : ℕ) : ℝ) * Real.log q < 0 := mul_neg_of_pos_of_neg (by positivity) hlog_neg
            nlinarith
          exact mul_le_mul_of_nonneg_left hexp_le (by have := ha_pos n; positivity))
        (Set.mem_Ioi.mpr hx0_lt)
        (hsumm_deriv (j + 1) x hx)
        (Set.mem_Ioi.mpr hx0_lt)
      have hev : iteratedDeriv (j + 1) tR =ᶠ[𝓝 x]
          (fun y => (-1 : ℝ) ^ j * ∑' n : ℕ, a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ (j + 1) *
            Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y)) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) ih
      have hmul_d : HasDerivAt
          (fun y => (-1 : ℝ) ^ j * ∑' n : ℕ, a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ (j + 1) *
            Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * y))
          ((-1 : ℝ) ^ j * ∑' n : ℕ, -(a n * (((n + 1 : ℕ) : ℝ) * (-Real.log q)) ^ (j + 2) *
            Real.exp (((n + 1 : ℕ) : ℝ) * Real.log q * x))) x :=
        hd.const_mul ((-1 : ℝ) ^ j)
      rw [hev.deriv_eq, hmul_d.deriv, tsum_neg, mul_neg, pow_succ]
      ring
  refine ⟨him, hderiv_smooth, ?_⟩
  intro j x hx
  rw [← iteratedDeriv_succ', hiter_eq j x hx]
  have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [← mul_assoc, hsq, one_mul]
  exact tsum_nonneg fun n => by have := ha_pos n; positivity

lemma conj4_uniqueness {q : ℝ} {H T : ℂ → ℂ} (hq0 : 0 < q) (hq1 : q < 1)
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (q ^ (-2 : ℝ))))
    (hH_tower : ∀ m : ℕ, H ((q : ℂ) ^ m) = (tower q m : ℂ))
    (hT_base : ∀ z : ℂ, -2 < z.re → T z = H ((q : ℂ) ^ z))
    (hT_func : ∀ z ∈ slitPlane q, T (z + 1) = (base q : ℂ) ^ T z)
    (hT_im : ∀ x : ℝ, -2 < x → (T (x : ℂ)).im = 0)
    (f : ℝ → ℝ)
    (hf_smooth : ContDiffOn ℝ ⊤ f (Set.Ioi (-2)))
    (hf_neg1 : f (-1) = 0)
    (hf_func : ∀ x : ℝ, -2 < x → f (x + 1) = base q ^ f x)
    (hf_cm : CompletelyMonotoneOn (deriv f) (Set.Ioi (-2))) :
    ∀ x : ℝ, -2 < x → f x = (T (x : ℂ)).re := by
  -- Step 1: f m = tower q m for all m : ℕ
  have hf_tower : ∀ m : ℕ, f (m : ℝ) = tower q m := by
    intro m
    induction m with
    | zero =>
      have h := hf_func (-1) (by norm_num)
      rw [show (-1 : ℝ) + 1 = 0 by ring, hf_neg1, Real.rpow_zero] at h
      simpa [tower] using h
    | succ m ih =>
      have h := hf_func (m : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      simpa [tower, ih] using h
  -- Step 2: f is monotone on Ioi (-2) and bounded above by exp q
  have hf_mono : MonotoneOn f (Set.Ioi (-2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (-2)) hf_smooth.continuousOn
      (hf_smooth.differentiableOn (by simp) |>.mono interior_subset)
    intro x hx
    rw [interior_Ioi] at hx
    have h0 := hf_cm.2 0 x hx
    simpa using h0
  have hf_le : ∀ x : ℝ, -2 < x → f x ≤ Real.exp q := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_gt x
    have h1 : f x ≤ f (m : ℝ) := hf_mono hx (Set.mem_Ioi.mpr (by linarith)) hm.le
    rw [hf_tower m] at h1
    exact h1.trans (tower_bounds hq0 hq1 m).2.le
  -- Step 3: g(x) = exp q - f(x) is completely monotone on Ioi (-2)
  let g : ℝ → ℝ := fun x => Real.exp q - f x
  have hg_cm : CompletelyMonotoneOn g (Set.Ioi (-2)) := by
    refine ⟨contDiffOn_const.sub hf_smooth, ?_⟩
    intro k x hx
    cases k with
    | zero =>
      simp only [pow_zero, one_mul, iteratedDeriv_zero, g]
      linarith [hf_le x hx]
    | succ j =>
      have hev : deriv g =ᶠ[𝓝 x] (fun y => -deriv f y) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        have hd : HasDerivAt f (deriv f y) y :=
          (hf_smooth.differentiableOn (by simp) y hy).differentiableAt (isOpen_Ioi.mem_nhds hy) |>.hasDerivAt
        have hdg := (hasDerivAt_const y (Real.exp q)).sub hd
        rw [zero_sub] at hdg
        exact hdg.deriv
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq j]
      change 0 ≤ (-1 : ℝ) ^ (j + 1) * iteratedDeriv j (-deriv f) x
      rw [iteratedDeriv_neg]
      have h1 := hf_cm.2 j x hx
      rw [pow_succ]
      linarith
  -- Step 4: Holomorphic extension G of g to {z | -1 < z.re} with ‖G z‖ ≤ g (-1) = exp q
  obtain ⟨G, hG_diff, hG_bdd, hG_real⟩ := holomorphic_extension_of_completelyMonotone hg_cm
  -- Step 5: Apply Carlson to D(z) = (exp q - G z) - H (q ^ z) on {z | -1 < z.re}
  let D : ℂ → ℂ := fun z => ((Real.exp q : ℂ) - G z) - H ((q : ℂ) ^ z)
  have hD_diff : DifferentiableOn ℂ D {z : ℂ | -1 < z.re} := by
    refine (differentiableOn_const _ |>.sub hG_diff).sub ?_
    intro z hz
    have hz_re : -1 < z.re := hz
    have hqz : (q : ℂ) ^ z ∈ Metric.ball (0 : ℂ) (q ^ (-2 : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      exact Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 (by linarith)
    have hH_at := hH_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hqz)
    have hpow_at : DifferentiableAt ℂ (fun w : ℂ => (q : ℂ) ^ w) z :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl (Complex.ofReal_ne_zero.mpr hq0.ne'))
    exact (hH_at.comp z hpow_at).differentiableWithinAt
  have hH_ball_bdd : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖H w‖ ≤ M1 := by
    have h1_lt : (1 : ℝ) < q ^ (-2 : ℝ) := by
      have : q ^ (-2 : ℝ) = (q ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hq0.le, Real.rpow_natCast]
      rw [this]
      exact one_lt_inv₀ (pow_pos hq0 2) |>.mpr (pow_lt_one₀ hq0.le hq1 (by norm_num))
    have hcont := (hH_diff.mono (Metric.closedBall_subset_ball h1_lt)).continuousOn
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
    exact ⟨max M1 0, le_max_right _ _, fun w hw => (hM1 w hw).trans (le_max_left _ _)⟩
  obtain ⟨M1, hM1_nn, hM1⟩ := hH_ball_bdd
  have hD_bdd : ∀ z : ℂ, 0 ≤ z.re → ‖D z‖ ≤ 2 * Real.exp q + M1 := by
    intro z hz
    have hG_le : ‖G z‖ ≤ Real.exp q := by
      have := hG_bdd z (by linarith)
      simpa [g, hf_neg1] using this
    have hH_le : ‖H ((q : ℂ) ^ z)‖ ≤ M1 := by
      apply hM1
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      exact Real.rpow_le_one hq0.le hq1.le hz
    have hexp_norm : ‖(Real.exp q : ℂ)‖ = Real.exp q := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos q).le]
    calc ‖D z‖ ≤ ‖(Real.exp q : ℂ) - G z‖ + ‖H ((q : ℂ) ^ z)‖ := norm_sub_le _ _
      _ ≤ (‖(Real.exp q : ℂ)‖ + ‖G z‖) + ‖H ((q : ℂ) ^ z)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (Real.exp q + Real.exp q) + M1 := by rw [hexp_norm]; linarith
      _ = 2 * Real.exp q + M1 := by ring
  have hD_zero : ∀ n : ℕ, D (n : ℂ) = 0 := by
    intro n
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [D]
    rw [← Complex.ofReal_natCast n, hG_real (n : ℝ) hn_gt]
    simp only [g, Complex.ofReal_sub, sub_sub_cancel, hf_tower n, Complex.ofReal_natCast,
      Complex.cpow_natCast, hH_tower n, sub_self]
  have hD_all := carlson_bounded (by positivity) hD_diff hD_bdd hD_zero
  -- Step 6: Deduce f x = (T x).re for x > -1, then step backwards to x > -2
  have heq_gt_neg1 : ∀ x : ℝ, -1 < x → f x = (T (x : ℂ)).re := by
    intro x hx
    have h0 := hD_all (x : ℂ) (by simpa using hx)
    simp only [D] at h0
    rw [hG_real x hx, ← hT_base (x : ℂ) (by simpa using (by linarith : -2 < x))] at h0
    have hre := congrArg Complex.re h0
    simp only [g, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  intro x hx
  have hstep : f (x + 1) = (T ((x + 1 : ℝ) : ℂ)).re := heq_gt_neg1 (x + 1) (by linarith)
  rw [hf_func x hx] at hstep
  have hx_slit : (x : ℂ) ∈ slitPlane q := (mem_slitPlane_iff hq0 hq1 (x : ℂ)).mpr (fun _ _ => by simpa using hx)
  have hT_step := hT_func (x : ℂ) hx_slit
  rw [base_cpow_eq_exp] at hT_step
  have hT_eq_real : T (x : ℂ) = ((T (x : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [hT_im x hx]
  have hT_add : T ((x + 1 : ℝ) : ℂ) = ((base q ^ (T (x : ℂ)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, hT_step, base_rpow_eq_exp,
      Complex.ofReal_exp, Complex.ofReal_mul, ← hT_eq_real]
  rw [hT_add, Complex.ofReal_re] at hstep
  rw [base_rpow_eq_exp, base_rpow_eq_exp] at hstep
  exact mul_left_cancel₀ (alpha_pos hq0).ne' (Real.exp_injective hstep)

end OMA.P_mo_259278_c3

theorem OMA.solution : type_of% @OMA.S_mo_259278_c3.main := by
  refine ⟨OMA.P_mo_259278_c3.base_bijection, ?_⟩
  intro q hq0 hq1
  refine ⟨OMA.P_mo_259278_c3.tower_tendsto hq0 hq1, ?_⟩
  obtain ⟨H, c, hc_pos, hH_diff, hH_func, hH_conj, hH_tower, hH_inv, hH_zero, hH_val, hH_sum, hH_tsum⟩ :=
    OMA.P_mo_259278_c3.H_exists hq0 hq1
  obtain ⟨hpt, hloc⟩ := OMA.P_mo_259278_c3.conj1_convergence hq0 hq1 hH_diff hH_tower
  obtain ⟨T, hT_base, hT_diff_slit, hT_per, hT_func, hT_sing⟩ :=
    OMA.P_mo_259278_c3.T_full_exists hq0 hq1 hH_diff hH_func hH_inv hH_zero hH_val
  have hT_diff_half : DifferentiableOn ℂ T {z : ℂ | -2 < z.re} :=
    hT_diff_slit.mono (fun z hz => (OMA.P_mo_259278_c3.mem_slitPlane_iff hq0 hq1 z).mpr (fun _ _ => hz))
  obtain ⟨hT_im, hT_cm⟩ :=
    OMA.P_mo_259278_c3.conj3_completelyMonotone hq0 hq1 hc_pos hT_diff_half hT_base hH_conj hH_sum hH_tsum
  refine ⟨T, ?_, ?_, hT_diff_half, ?_, ?_, hT_diff_slit, hT_per, hT_func, hT_sing, hT_im, hT_cm, ?_⟩
  · intro z hz
    rw [hT_base z hz]
    exact hpt z hz
  · exact hloc.congr_right (fun z hz => (hT_base z hz).symm)
  · intro m
    rw [hT_base (m : ℂ) (by simp; linarith [Nat.cast_nonneg (α := ℝ) m]), Complex.cpow_natCast, hH_tower m]
  · rw [hT_base (-1 : ℂ) (by simp), Complex.cpow_neg, Complex.cpow_one, hH_inv]
  · intro f hf_smooth hf_neg1 hf_func hf_cm
    exact OMA.P_mo_259278_c3.conj4_uniqueness hq0 hq1 hH_diff hH_tower hT_base hT_func hT_im f
      hf_smooth hf_neg1 hf_func hf_cm
