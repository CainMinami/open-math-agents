import OMAStatements.S_mo_279281_c2

open MeasureTheory Set Filter Topology OMA.S_mo_279281_c2

private lemma phi_le {x y : ℝ} (h : x ≤ y) :
    |Phi y - Phi x| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * |y - x| := by
  let g := fun u : ℝ => Real.exp (-(u ^ 2) / 2)
  have hi : Integrable g volume := by
    convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1
    funext u
    dsimp [g]
    ring_nf
  have hd : Disjoint (Iic x) (Ioc x y) :=
    disjoint_left.mpr fun _ ha hb => (not_lt.mpr ha) hb.1
  have he := setIntegral_union hd measurableSet_Ioc
    (hi.integrableOn (s := Iic x)) (hi.integrableOn (s := Ioc x y))
  rw [Iic_union_Ioc_eq_Iic h] at he
  have hu : (∫ u in Ioc x y, g u) ≤ y - x := by
    have hb : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc x y) volume :=
      integrableOn_const (by simp)
    have ht := setIntegral_mono_on (hi.integrableOn) hb measurableSet_Ioc
      (fun u _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
    simpa [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr h)] using ht
  have hn : 0 ≤ ∫ u in Ioc x y, g u :=
    integral_nonneg fun u => (Real.exp_pos _).le
  unfold Phi
  rw [he, ← mul_sub, add_sub_cancel_left, abs_mul, abs_of_nonneg hn,
    abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

private lemma phi_bound (x y : ℝ) :
    |Phi x - Phi y| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * |x - y| := by
  rcases le_total y x with h | h
  · exact phi_le h
  rw [abs_sub_comm, abs_sub_comm x y]
  exact phi_le h

private lemma normalResidual (a b c d σ τ x y : ℝ) :
    |f a b c d σ τ x - f a b c d σ τ y| ≤ bound a b c d τ * |x - y| := by
  let s := σ * Real.sqrt τ
  let B := b + c * Real.exp (-d * τ)
  have h (t : ℝ) : |Phi (-x + t) - Phi (-y + t)| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * |x - y| := by
    have e := phi_bound (-x + t) (-y + t)
    rwa [show -x + t - (-y + t) = y - x by ring, abs_sub_comm y x] at e
  have h0 := h 0
  simp only [add_zero] at h0
  rw [show f a b c d σ τ x - f a b c d σ τ y =
      a * (Phi (-x + s) - Phi (-y + s)) - B * (Phi (-x) - Phi (-y)) by
        unfold f; dsimp [s, B]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, bound, mul_assoc, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h s) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))

theorem OMA.solution : type_of% @OMA.S_mo_279281_c2.main := by
  intro a b c d σ τ _hτ
  let F := f a b c d σ τ
  let L := bound a b c d τ
  have hL : 0 ≤ L := by unfold L bound; positivity
  constructor
  · intro x hx hz n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    let k := ⌊(x + 5) * (n : ℝ)⌋₊
    have hk : k ≤ 10 * n := by
      apply Nat.floor_le_of_le
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) hp.le
    have hlo : (k : ℝ) ≤ (x + 5) * n :=
      Nat.floor_le (mul_nonneg (by linarith [hx.1]) hp.le)
    have hhi : (x + 5) * n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    let y := (k : ℝ) / n - 5
    have hy : |y - x| ≤ 1 / (n : ℝ) := by
      rw [abs_le]
      unfold y
      constructor <;> field_simp <;> linarith
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩, ?_⟩, hy⟩
    have he := normalResidual a b c d σ τ y x
    rw [hz, sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left hy hL)
  · intro ε hε
    have hc : Continuous F := by
      apply LipschitzWith.continuous (K := ⟨L, hL⟩)
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, Real.dist_eq]
      exact normalResidual a b c d σ τ x y
    let Z := {x : ℝ | x ∈ Icc (-5 : ℝ) 5 ∧ F x = 0}
    let D := Icc (-5 : ℝ) 5 ∩ ⋂ x : Z, {y : ℝ | ε ≤ |y - x.val|}
    have hD : IsCompact D := by
      apply isCompact_Icc.inter_right
      exact isClosed_iInter fun x =>
        isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    have gap : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ D, δ ≤ |F y| := by
      by_cases h : D.Nonempty
      · obtain ⟨z, hz, hm⟩ := hD.exists_isMinOn h hc.abs.continuousOn
        refine ⟨|F z|, abs_pos.mpr ?_, fun y hy => hm hy⟩
        intro he
        have hh : ε ≤ |z - z| := mem_iInter.mp hz.2 (⟨z, hz.1, he⟩ : Z)
        simp [hε.not_ge] at hh
      · exact ⟨1, one_pos, fun y hy => (h ⟨y, hy⟩).elim⟩
    obtain ⟨δ, hd, hgap⟩ := gap
    have ht : Tendsto (fun n : ℕ => L * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
    filter_upwards [ht.eventually (gt_mem_nhds hd), eventually_gt_atTop 0] with n hn hnpos
    intro y hy
    obtain ⟨hg, hr⟩ := Finset.mem_filter.mp hy
    have hbox : y ∈ Icc (-5 : ℝ) 5 := by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
      have hp : (0 : ℝ) < n := by exact_mod_cast hnpos
      have hk' : k ≤ 10 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hu : (k : ℝ) / n ≤ 10 := (div_le_iff₀ hp).mpr (by exact_mod_cast hk')
      have hl : 0 ≤ (k : ℝ) / n := by positivity
      constructor <;> linarith
    by_contra he
    have hyD : y ∈ D := by
      refine ⟨hbox, mem_iInter.mpr fun x => ?_⟩
      exact le_of_not_gt fun h => he ⟨x.val, x.property.1, x.property.2, h⟩
    exact (not_lt_of_ge (hgap y hyD)) (lt_of_le_of_lt hr hn)
