import OMAStatements.S_mo_294241_c2

open OMA.S_mo_294241_c2 Filter Topology

private lemma termBound (a x y e : ℝ) (h : |x - y| ≤ e) :
    a * x ≤ a * y + |a| * e := by
  have t := (le_abs_self (a * (x - y))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h (abs_nonneg a)))
  linarith

private lemma coord {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem OMA.solution : type_of% @OMA.S_mo_294241_c2.main := by
  intro n N M b A
  constructor
  · rintro ⟨u, hu, hb, ha⟩ k hk
    let c := ‖u‖⁻¹
    let x := c • u
    have hc : 0 ≤ c := by unfold c; positivity
    have hx : ‖x‖ = 1 := by
      rw [show x = c • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)
    have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hp : (0 : ℝ) < k := by linarith
    let z : Fin n → ℤ := fun i => ⌊x i * k⌋
    let y := grid k z
    have he (i : Fin n) : |x i - y i| ≤ 1 / (k : ℝ) := by
      change |x i - (↑⌊x i * k⌋ : ℝ) / k| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Int.floor_le _))),
        le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
      linarith [Int.lt_floor_add_one (x i * k)]
    have hd : ‖x - y‖ ≤ 1/2 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact (he i).trans (one_div_le_one_div_of_le (by norm_num) hK)
    have hdist := abs_le.mp ((abs_norm_sub_norm_le x y).trans hd)
    have hy : ‖y‖ ≤ 2 := by linarith
    refine ⟨z, show 1/2 ≤ ‖y‖ by linarith, hy, ?_, ?_⟩
    · intro r
      have hl : lin (b r) x = c * lin (b r) u := by
        simp only [lin, x, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      apply le_trans (show 0 ≤ lin (b r) x by rw [hl]; exact mul_nonneg hc (hb r))
      unfold lin
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => termBound _ _ _ _ (he i)
    · intro s
      have hq : quad (A s) x = c^2 * quad (A s) u := by
        simp only [quad, x, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      apply le_trans (show 0 ≤ quad (A s) x by rw [hq]; exact mul_nonneg (sq_nonneg _) (ha s))
      unfold quad
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => termBound _ _ _ _ ?_
      change |x i * x j - y i * y j| ≤ _
      rw [show x i * x j - y i * y j =
        x i * (x j - y j) + (x i - y i) * y j by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      have t := mul_le_mul ((coord x i).trans hx.le) (he j) (abs_nonneg _) zero_le_one
      have v := mul_le_mul (he i) ((coord y j).trans hy) (abs_nonneg _) (by positivity)
      exact (add_le_add t v).trans (by apply le_of_eq; ring)
  · intro h
    choose z hz using fun m : ℕ => h (m + 2) (by omega)
    let y := fun m => grid (m + 2) (z m)
    have hmem (m : ℕ) : y m ∈ Metric.closedBall (0 : Fin n → ℝ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hz m).2.1
    obtain ⟨x, _, φ, hφ, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hmem
    have hx : 1/2 ≤ ‖x‖ := ge_of_tendsto ht.norm (Eventually.of_forall fun m => (hz (φ m)).1)
    have lim (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (a d : ℝ)
        (hh : ∀ m : ℕ, 0 ≤ f (y m) + a * (d / (↑(m + 2 : ℕ) : ℝ))) : 0 ≤ f x := by
      have hk : Tendsto (fun m => (↑(φ m + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (show StrictMono (fun m => φ m + 2) from
          fun _ _ hlt => Nat.add_lt_add_right (hφ hlt) 2).tendsto_atTop
      have hl := (hf.continuousAt.tendsto.comp ht).add
        ((tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := d)).div_atTop hk))
      simpa using ge_of_tendsto hl (Eventually.of_forall fun m => hh (φ m))
    refine ⟨x, ?_, fun r => lim (lin (b r)) ?_ (∑ i, |b r i|) 1
      (fun m => (hz m).2.2.1 r), fun s => lim (quad (A s)) ?_
      (∑ i, ∑ j, |A s i j|) 3 (fun m => (hz m).2.2.2 s)⟩
    · intro e
      rw [e, norm_zero] at hx
      norm_num at hx
    · unfold lin
      fun_prop
    · unfold quad
      fun_prop
