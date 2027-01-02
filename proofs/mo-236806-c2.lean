import OMAStatements.S_mo_236806_c2
open OMA.S_mo_236806_c2 Filter Topology Polynomial
noncomputable section

private lemma rat (k : ℕ) (p q : ℂ[X]) (z : ℂ) (h : q.eval z ≠ 0) :
    iteratedDeriv k (fun x => p.eval x / q.eval x) z = value k p q z := by
  induction k generalizing p q with
  | zero => simp [value]
  | succ k ih =>
    rw [iteratedDeriv_succ', value, ← ih _ _ (by simp [h])]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [((q.hasDerivAt z).continuousAt.eventually_ne h)] with x hx
    simp only [eval_sub, eval_mul, eval_pow]
    exact ((p.hasDerivAt x).div (q.hasDerivAt x) hx).deriv

private lemma formula (N k : ℕ) (z : ℂ) (h : (den N).eval z ≠ 0) :
    iteratedDeriv k (F N) z = value k 1 (den N) z := by
  have e : F N = fun x => (1 : ℂ[X]).eval x / (den N).eval x := by
    funext x
    simp [F, den, eval_prod]
  rw [e]
  exact rat k _ _ z h

private lemma lower (i : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    1 ≤ ‖2 - x^(i+1)‖ := by
  have h := norm_sub_norm_le (2 : ℂ) (x^(i+1))
  rw [Complex.norm_ofNat, norm_pow] at h
  linarith [pow_le_one₀ (norm_nonneg x) hx.le (n := i+1)]

private lemma nz (i : ℕ) {x : ℂ} (hx : ‖x‖ < 1) : 2 - x^(i+1) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (lower i hx))

private def a (i : ℕ) (x : ℂ) := x^(i+1) / (2 - x^(i+1))
private def G (N : ℕ) (x : ℂ) := ∏ i ∈ Finset.range N, (1 + a i x)

private lemma conv (k : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    ∃ L : ℂ, Tendsto (fun N => iteratedDeriv k (G N) z) atTop (𝓝 L) := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hr0 := (norm_nonneg z).trans hzr.le
  let U := {x : ℂ | ‖x‖ < r}
  have ho : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hd (i : ℕ) : DifferentiableOn ℂ (a i) U := by
    have hp : DifferentiableOn ℂ (fun x : ℂ => x^(i+1)) U :=
      differentiableOn_id.pow _
    exact hp.div ((differentiableOn_const (2 : ℂ)).sub hp) (fun x hx => nz i (lt_trans hx hr))
  have hp := Summable.hasProdLocallyUniformlyOn_nat_one_add (f := a) ho
    (summable_geometric_of_lt_one hr0 hr) (by
      refine Eventually.of_forall fun i x hx => ?_
      change ‖x‖ < r at hx
      unfold a
      rw [norm_div, norm_pow]
      exact (div_le_self (by positivity) (lower i (hx.trans hr))).trans
        ((pow_le_pow_left₀ (norm_nonneg x) hx.le _).trans
          (pow_le_pow_of_le_one hr0 hr.le (Nat.le_succ i))))
    (fun i => (hd i).continuousOn)
  let g := fun x => ∏' i, (1 + a i x)
  have aux (j : ℕ) :
      TendstoLocallyUniformlyOn (fun N => iteratedDeriv j (G N)) (iteratedDeriv j g) atTop U ∧
      ∀ N, DifferentiableOn ℂ (iteratedDeriv j (G N)) U := by
    induction j with
    | zero =>
      simp only [iteratedDeriv_zero]
      exact ⟨hp.tendstoLocallyUniformlyOn_finsetRange, fun N =>
        DifferentiableOn.fun_finsetProd (u := Finset.range N) (f := fun i x => 1 + a i x) (fun i _ => (differentiableOn_const (1 : ℂ)).add (hd i))⟩
    | succ j ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨ih.1.deriv (Eventually.of_forall ih.2) ho, fun N => (ih.2 N).deriv ho⟩
  exact ⟨_, (aux k).1.tendsto_at (a := z) hzr⟩

private lemma scale (N k : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    iteratedDeriv k (G N) z = 2^N * iteratedDeriv k (F N) z := by
  have e : G N =ᶠ[𝓝 z] fun x => (2 : ℂ)^N * F N x := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with x hx
    unfold G F
    have hc : (2 : ℂ)^N = ∏ _i ∈ Finset.range N, (2 : ℂ) := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold a
    field_simp [nz i hx]
    ring
  rw [e.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]

theorem OMA.solution : type_of% @OMA.S_mo_236806_c2.main := by
  refine ⟨formula, ?_⟩
  intro k z hz m hm
  obtain ⟨L, h⟩ := conv k z hz
  have t := h.sub (h.comp hm)
  rw [sub_self] at t
  refine t.congr' (Eventually.of_forall fun N => ?_)
  have hn : (den (m N)).eval z ≠ 0 := by
    simp only [den, eval_prod, eval_sub, eval_ofNat, eval_pow, eval_X]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => nz i hz
  simp only [Function.comp_apply, scale _ _ z hz, ← formula _ _ _ hn]
  field_simp
