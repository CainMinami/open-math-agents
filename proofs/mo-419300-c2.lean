import OMAStatements.S_mo_419300_c2

-- Upstream: lefttosolve statements/mo-419300-c2.lean (declaration OMA.S_mo_419300_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof (integrating factor; the route of the report #352273): with a = (N-1)/(1+γ) and K = M/(N+γ),
-- H(s) = s^a (v(s) - K s) has H'(s) = s^a (f(s) - M)/(1+γ) ≤ 0 on (0, R), and H(s) → 0 as s → 0+
-- because v is continuous at 0. Hence H ≤ 0, i.e. v(r) ≤ M r/(N+γ); the same for -v gives
-- |v(r)| ≤ (R/(N+γ)) M.

namespace OMA.S_mo_419300_c2.Pf

open Set Filter Topology

lemma upper (n γ R M : ℝ) (hn : 0 < n - 1) (hg : 0 < 1 + γ) (hR : 0 < R) (v w f : ℝ → ℝ)
    (hv : ContinuousOn v (Ico 0 R))
    (hd : ∀ r ∈ Ioo 0 R, HasDerivAt v (w r) r ∧ (1 + γ) * w r + (n - 1) * v r / r = f r)
    (hf : ∀ r ∈ Ioo 0 R, f r ≤ M) : ∀ r ∈ Ioo 0 R, v r ≤ M * r / (n + γ) := by
  have hng : 0 < n + γ := by linarith
  set a : ℝ := (n - 1) / (1 + γ) with ha_def
  have ha : 0 < a := div_pos hn hg
  set K : ℝ := M / (n + γ) with hK
  set H : ℝ → ℝ := fun s => s ^ a * (v s - K * s) with hH
  set H' : ℝ → ℝ := fun s => a * s ^ (a - 1) * (v s - K * s) + s ^ a * (w s - K * 1) with hH'
  have hderiv : ∀ s ∈ Ioo 0 R, HasDerivAt H (H' s) s := by
    intro s hs
    exact (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).mul
      (((hd s hs).1).sub ((hasDerivAt_id s).const_mul K))
  have hneg : ∀ s ∈ Ioo 0 R, H' s ≤ 0 := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have e := (hd s hs).2
    have hw : w s = (f s - (n - 1) * v s / s) / (1 + γ) := by
      rw [eq_div_iff hg.ne']; linarith
    have key : H' s = s ^ a * (f s - M) / (1 + γ) := by
      simp only [hH']
      rw [Real.rpow_sub_one hs0.ne', hw, ha_def, hK]
      field_simp
      ring
    rw [key]
    apply div_nonpos_of_nonpos_of_nonneg _ hg.le
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hs0 a).le (by linarith [hf s hs])
  have hanti : AntitoneOn H (Ioo 0 R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 R)
    · intro s hs; exact (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Ioo] at hs; exact (hderiv s hs).hasDerivWithinAt
    · intro s hs; rw [interior_Ioo] at hs; exact hneg s hs
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have t1 : Tendsto (fun s : ℝ => s ^ a) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
      rw [Real.zero_rpow ha.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hmem : Ico 0 R ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsGT hR) Ioo_subset_Ico_self
    have t2 : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) :=
      (hv 0 ⟨le_rfl, hR⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)
    have t3 : Tendsto (fun s : ℝ => K * s) (𝓝[>] 0) (𝓝 (K * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have := t1.mul (t2.sub t3)
    simpa using this
  intro r hr
  have hHr : H r ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
    exact hanti ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2.le
  have hpos : 0 < r ^ a := Real.rpow_pos_of_pos hr.1 a
  have h2 : v r - K * r ≤ 0 := by
    by_contra hc
    push_neg at hc
    have := mul_pos hpos hc
    simp only [hH] at hHr
    linarith
  have : K * r = M * r / (n + γ) := by rw [hK]; ring
  linarith

end OMA.S_mo_419300_c2.Pf

open OMA.S_mo_419300_c2.Pf Set in
theorem OMA.solution : type_of% @OMA.S_mo_419300_c2.main := by
  intro N hN R hR γ hg
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N : ℝ) - 1 := by linarith
  have hng : 0 < (N : ℝ) + γ := by linarith
  refine ⟨R / ((N : ℝ) + γ), div_nonneg hR.le hng.le, ?_⟩
  intro u v w f _ _ _ hv hd M hM hf r hr
  have hfu : ∀ s ∈ Ioo 0 R, f s ≤ M := fun s hs =>
    (abs_le.mp (hf s (Ioo_subset_Icc_self hs))).2
  have hfl : ∀ s ∈ Ioo 0 R, -f s ≤ M := fun s hs => by
    have := (abs_le.mp (hf s (Ioo_subset_Icc_self hs))).1; linarith
  have up := upper (N : ℝ) γ R M hn hg hR v w f hv
    (fun s hs => ⟨(hd s hs).2.1, (hd s hs).2.2⟩) hfu r hr
  have lo := upper (N : ℝ) γ R M hn hg hR (fun x => -v x) (fun x => -w x) (fun x => -f x) hv.neg
    (fun s hs => ⟨(hd s hs).2.1.neg, by
      have e := (hd s hs).2.2
      rw [mul_neg, mul_neg, neg_div]; linarith⟩) hfl r hr
  have hb : M * r / ((N : ℝ) + γ) ≤ R / ((N : ℝ) + γ) * M := by
    rw [div_mul_eq_mul_div, mul_comm R M]
    apply div_le_div_of_nonneg_right _ hng.le
    exact mul_le_mul_of_nonneg_left hr.2.le hM
  rw [abs_le]; constructor <;> linarith
