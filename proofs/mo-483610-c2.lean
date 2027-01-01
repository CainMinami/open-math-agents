import OMAStatements.S_mo_483610_c2

open OMA.S_mo_483610_c2

namespace DelayProof

private theorem jetCriterion (n : ℕ) (C : ℝ) (α β γ : ℝ → ℝ → ℝ) :
    (∃ F : ℝ × (Fin (n + 1) → ℝ) → ℝ, Continuous F ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ n f → f 0 = C →
        (delay α β γ f ↔ ∀ x, F (jet n f x) = 0)) ↔
    (∀ f : ℝ → ℝ, ContDiff ℝ n f → f 0 = C →
      (∀ x, jet n f x ∈ closure (dataSet n C α β γ)) → delay α β γ f) := by
  constructor
  · rintro ⟨F, hc, he⟩ f hf hC hj
    apply (he f hf hC).mpr
    have hs : dataSet n C α β γ ⊆ {p | F p = 0} := by
      rintro _ ⟨g, hg, h0, hd, x, rfl⟩
      exact (he g hg h0).mp hd x
    exact fun x => closure_minimal hs (isClosed_eq hc continuous_const) (hj x)
  · intro h
    by_cases hs : (dataSet n C α β γ).Nonempty
    · refine ⟨fun p => Metric.infDist p (dataSet n C α β γ),
        Metric.continuous_infDist_pt _, ?_⟩
      intro f hf hC
      exact ⟨fun hd x => Metric.infDist_zero_of_mem ⟨f, hf, hC, hd, x, rfl⟩,
        fun hz => h f hf hC fun x => (Metric.mem_closure_iff_infDist_zero hs).mpr (hz x)⟩
    · refine ⟨fun _ => 1, continuous_const, ?_⟩
      intro f hf hC
      exact ⟨fun hd => (hs ⟨jet n f 0, f, hf, hC, hd, 0, rfl⟩).elim,
        fun hz => (one_ne_zero (hz 0)).elim⟩

private theorem analyticZero {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    f = 0 ↔ ∀ k, iteratedDeriv k f 0 = 0 := by
  constructor
  · rintro rfl k
    simp [Pi.zero_def]
  · intro h
    apply hf.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (z₀ := 0)
    apply analyticOrderAt_eq_top.mp
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (hf 0 (Set.mem_univ _))).mpr fun i _ => h i

private noncomputable def R (a b c d e : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * a * deriv f x + x * b * deriv f (x / 2) + (c * f x + d * f (x / 2)) + e

private theorem diffR (a b c d e : ℝ) {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    deriv (R a b c d e f) = R a (b / 2) (c + a) (d / 2 + b) 0 (deriv f) := by
  funext x
  have hp (y : ℝ) := (hf y (Set.mem_univ _)).differentiableAt.hasDerivAt
  have hq (y : ℝ) := (hf y (Set.mem_univ _)).deriv.differentiableAt.hasDerivAt
  have hx := hasDerivAt_id' x
  have hy := hx.div_const 2
  have ht := ((((hx.mul_const a).mul (hq x)).add
    ((hx.mul_const b).mul ((hq (x / 2)).comp x hy))).add
    (((hp x).const_mul c).add (((hp (x / 2)).comp x hy).const_mul d))).add_const e
  unfold R
  rw [show deriv (fun z => z * a * deriv f z + z * b * deriv f (z / 2) +
    (c * f z + d * f (z / 2)) + e) x = _ from ht.deriv]
  simp only [Function.comp_apply]
  ring

private theorem mode (k : ℕ) (a b c d e : ℝ) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    iteratedDeriv k (R a b c d e f) 0 =
      symbol a b c d k * iteratedDeriv k f 0 + (if k = 0 then e else 0) := by
  induction k generalizing b c d e f with
  | zero => simp [R, symbol]; ring
  | succ k ih =>
    rw [iteratedDeriv_succ', diffR a b c d e hf, ih _ _ _ _ (fun x hx => (hf x hx).deriv),
      iteratedDeriv_succ']
    simp only [symbol, pow_succ, Nat.cast_succ, ite_self, if_neg (Nat.succ_ne_zero k)]
    ring

private theorem delayModes (a b c d C : ℝ) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hC : f 0 = C) :
    linearDelay a b c d C f ↔ ∀ k : ℕ, 0 < k →
      symbol a b c d k * iteratedDeriv k f 0 = 0 := by
  have hr : AnalyticOnNhd ℝ (R a b c d (-(c + d) * C) f) Set.univ := by
    intro x _
    have h (y : ℝ) := hf y (Set.mem_univ _)
    have hs : AnalyticAt ℝ (fun z : ℝ => z / 2) x := by fun_prop
    exact ((((analyticAt_id.mul analyticAt_const).mul (h x).deriv).add
      ((analyticAt_id.mul analyticAt_const).mul ((h (x / 2)).deriv.comp (f := fun z : ℝ => z / 2) hs))).add
      ((analyticAt_const.mul (h x)).add (analyticAt_const.mul ((h (x / 2)).comp (f := fun z : ℝ => z / 2) hs)))).add
      analyticAt_const
  have he : linearDelay a b c d C f ↔ R a b c d (-(c + d) * C) f = 0 := by
    unfold linearDelay delay
    rw [funext_iff]
    apply forall_congr'
    intro x
    simp only [R, Pi.zero_apply]
    constructor <;> intro h <;> linarith
  rw [he, analyticZero hr]
  constructor
  · intro h k hk
    simpa only [mode k a b c d _ hf, if_neg hk.ne', add_zero] using h k
  · intro h k
    rw [mode k a b c d _ hf]
    by_cases hk : k = 0
    · subst k
      simp [symbol, hC]
      ring
    · rw [if_neg hk, add_zero, h k (Nat.pos_of_ne_zero hk)]

private theorem odeModes (n : ℕ) {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    iteratedDeriv n f = 0 ↔ ∀ k : ℕ, n ≤ k → iteratedDeriv k f 0 = 0 := by
  have ha : AnalyticOnNhd ℝ (iteratedDeriv n f) Set.univ := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact fun x hx => (ih x hx).deriv
  have he (k : ℕ) : iteratedDeriv k (iteratedDeriv n f) = iteratedDeriv (n + k) f := by
    rw [Nat.add_comm, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [analyticZero ha]
  simp_rw [he]
  constructor
  · intro h k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact h m
  · exact fun h k => h _ (Nat.le_add_right _ _)

private theorem linearCriterion (n : ℕ) (hn : 2 ≤ n) (a b c d C : ℝ) :
    (∀ f : ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ → f 0 = C →
      (linearDelay a b c d C f ↔ iteratedDeriv n f = 0)) ↔
    (∀ k : ℕ, 0 < k → (symbol a b c d k = 0 ↔ k < n)) := by
  constructor
  · intro h k hk
    let g := fun x : ℝ => C + x ^ k
    have hg : AnalyticOnNhd ℝ g Set.univ := by
      intro x _
      exact analyticAt_const.add (analyticAt_id.pow _)
    have h0 : g 0 = C := by simp [g, hk.ne']
    have hj (i : ℕ) (hi : 0 < i) :
        iteratedDeriv i g 0 = if i = k then (k.factorial : ℝ) else 0 := by
      unfold g
      rw [iteratedDeriv_const_add hi, iteratedDeriv_fun_pow_zero]
      split <;> simp
    have he := h g hg h0
    rw [delayModes a b c d C hg h0, odeModes n hg] at he
    constructor
    · intro hz
      by_contra! hnk
      have hh := he.mp (by
        intro i hi
        rw [hj i hi]
        by_cases e : i = k
        · subst i
          rw [hz, zero_mul]
        · rw [if_neg e, mul_zero]) k hnk
      rw [hj k hk, if_pos rfl] at hh
      exact (by positivity : (k.factorial : ℝ) ≠ 0) hh
    · intro hkn
      have hh := he.mpr (by
        intro i hi
        rw [hj i (by omega), if_neg (by omega)]) k hk
      rw [hj k hk, if_pos rfl] at hh
      exact (mul_eq_zero.mp hh).resolve_right (by positivity)
  · intro h f hf h0
    rw [delayModes a b c d C hf h0, odeModes n hf]
    constructor
    · intro hd k hk
      have hp : 0 < k := by omega
      exact (mul_eq_zero.mp (hd k hp)).resolve_left (mt (h k hp).mp (not_lt.mpr hk))
    · intro ho k hk
      rcases lt_or_ge k n with hl | hl
      · rw [(h k hk).mpr hl, zero_mul]
      · rw [ho k hl, mul_zero]

private theorem simpson (k : ℕ) (hk : 0 < k) :
    symbol 1 2 (-5) 4 k = 0 ↔ k < 4 := by
  by_cases h : k ≤ 4
  · interval_cases k <;> norm_num [symbol]
  · have h5 : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    have hp : 0 < symbol 1 2 (-5) 4 k := by
      unfold symbol
      exact add_pos_of_nonneg_of_pos (by linarith) (by positivity)
    exact iff_of_false hp.ne' (by omega)

end DelayProof

open DelayProof

theorem OMA.solution : type_of% @OMA.S_mo_483610_c2.main := by
  refine ⟨fun n _ => jetCriterion n, linearCriterion, ?_⟩
  intro C f hf h0
  rw [← (linearCriterion 4 (by decide) 1 2 (-5) 4 C).mpr simpson f hf h0]
  unfold linearDelay delay
  apply forall_congr'
  intro x
  constructor <;> intro h <;> linarith
