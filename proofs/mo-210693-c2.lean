import OMAStatements.S_mo_210693_c2

open OMA.S_mo_210693_c2 Filter Topology
open scoped RealInnerProductSpace

private theorem project_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b e v : E) (h : ℝ) (hp : ⟪a + h • v - b, e - b⟫ ≤ 0) :
    ‖b - e‖ ^ 2 ≤ ‖a - e‖ ^ 2 + 2 * h * ⟪a - e, v⟫ + h ^ 2 * ‖v‖ ^ 2 := by
  have aux : ‖b - e‖ ^ 2 ≤ ‖a + h • v - e‖ ^ 2 := by
    rw [show a + h • v - e = (a + h • v - b) + (b - e) by abel,
      norm_add_sq_real]
    rw [← neg_sub b e, inner_neg_right] at hp
    linarith [sq_nonneg ‖a + h • v - b‖]
  rw [show a + h • v - e = (a - e) + h • v by abel,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at aux
  linarith

private theorem trap (V D G h : ℕ → ℝ) (ε c : ℝ) (hc : 0 < c)
    (hv : ∀ k, 0 ≤ V k) (hd : ∀ k, D k ≤ 0)
    (gap : ∀ k, ε / 2 ≤ V k → D k ≤ -c)
    (hh : ∀ k, 0 < h k) (small : ∀ k, h k * G k ≤ c)
    (jump : ∀ k, h k * c ≤ ε / 2)
    (divg : ∀ B : ℝ, ∃ m : ℕ, B < ∑ k ∈ Finset.range m, h k)
    (step : ∀ k, V (k+1) ≤ V k + 2 * h k * D k + h k ^ 2 * G k) :
    ∃ N : ℕ, ∀ k ≥ N, V k < ε := by
  have dec (k) (hk : ε / 2 ≤ V k) : V (k+1) ≤ V k - h k * c := by
    linarith [step k, mul_le_mul_of_nonneg_left (gap k hk) (hh k).le,
      mul_le_mul_of_nonneg_left (small k) (hh k).le]
  have hit : ∃ k, V k < ε / 2 := by
    by_contra! bad
    have bound (m : ℕ) : V m ≤ V 0 - (∑ k ∈ Finset.range m, h k) * c := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        linarith [dec m (bad m)]
    obtain ⟨m, hm⟩ := divg (V 0 / c)
    linarith [(div_lt_iff₀ hc).mp hm, bound m, hv m]
  obtain ⟨N,hN⟩ := hit
  refine ⟨N, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => linarith [hv N]
  | succ k _ ih =>
    by_cases big : ε / 2 ≤ V k
    · linarith [dec k big, mul_pos (hh k) hc]
    · linarith [step k, jump k, mul_nonpos_of_nonneg_of_nonpos (hh k).le (hd k),
        mul_le_mul_of_nonneg_left (small k) (hh k).le]

theorem OMA.solution : type_of% @OMA.S_mo_210693_c2.main := by
  intro n d S u g w e hS hw _ _ hg deriv dsc ne _ ε hε
  have compact : IsCompact (Feasible S) := isCompact_pi_infinite (fun i => (hS i).1)
  have opt (x) (hx : x ∈ Feasible S) (i) : ⟪x i - e i, g e i⟫ ≤ 0 := by
    apply le_of_tendsto (deriv e ne.1 i (x i - e i)).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
    have ht0 : 0 < t := ht
    have ht1 : t < 1 := ht'
    simp only [zero_add, zero_smul, add_zero, Function.update_eq_self, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le)
      (sub_nonpos.mpr (ne.2 i _ ((hS i).2.add_smul_sub_mem (ne.1 i) (hx i) ⟨ht0.le,ht1.le⟩)))
  let V (x : Profile d) := ∑ i, w i * ‖x i - e i‖ ^ 2
  let D (x : Profile d) := ∑ i, w i * ⟪x i - e i, g x i⟫
  let G (x : Profile d) := ∑ i, w i * ‖g x i‖ ^ 2
  have neg (x) (hx : x ∈ Feasible S) (hne : x ≠ e) : D x < 0 := by
    have H := dsc x hx e ne.1 hne
    simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib] at H
    exact lt_of_lt_of_le (sub_neg.mp H) (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw i).le (opt x hx i))
  have cv : ContinuousOn V (Feasible S) := by unfold V; fun_prop
  have cd : ContinuousOn D (Feasible S) := by unfold D; fun_prop
  have cg : ContinuousOn G (Feasible S) := by unfold G; fun_prop
  -- 在均衡处由误差余量保证正值，在其余点由严格凹性保证正值。
  let F (x : Profile d) := max (-D x) (ε / 2 - V x)
  have cf : ContinuousOn F (Feasible S) := by unfold F; fun_prop
  obtain ⟨a,ha,hmin⟩ := compact.exists_isMinOn ⟨e,ne.1⟩ cf
  obtain ⟨b,hb,hmax⟩ := compact.exists_isMaxOn ⟨e,ne.1⟩ cg
  have hc : 0 < F a := by
    by_cases he : a = e
    · subst a
      exact lt_max_of_lt_right (by simpa [V] using half_pos hε)
    · exact lt_max_of_lt_left (neg_pos.mpr (neg a ha he))
  have gb : 0 < G b + 1 := by
    have : 0 ≤ G b := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hw i).le (sq_nonneg _)
    linarith
  refine ⟨min (F a / (G b + 1)) (ε / 2 / F a), by positivity, ?_⟩
  intro h hh divg x hx hp
  apply trap (fun k => V (x k)) (fun k => D (x k)) (fun k => G (x k)) h ε (F a) hc
  · exact fun k => Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  · intro k
    by_cases he : x k = e
    · simp [he,D]
    · exact (neg _ (hx k) he).le
  · intro k hk
    have low : F a ≤ max (-D (x k)) (ε / 2 - V (x k)) := hmin (hx k)
    rcases le_max_iff.mp low with h1 | h2 <;> linarith
  · exact fun k => (hh k).1
  · intro k
    have high : G (x k) ≤ G b := hmax (hx k)
    exact (mul_le_mul_of_nonneg_left (show G (x k) ≤ G b + 1 by linarith)
      (hh k).1.le).trans ((le_div_iff₀ gb).mp (le_min_iff.mp (hh k).2).1)
  · exact fun k => (le_div_iff₀ hc).mp (le_min_iff.mp (hh k).2).2
  · exact divg
  · intro k
    unfold V D G
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left
      (project_bound _ _ _ _ _ (hp k i (e i) (ne.1 i))) (hw i).le).trans (le_of_eq (by ring))
