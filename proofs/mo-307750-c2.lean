import OMAStatements.S_mo_307750_c2

open OMA.S_mo_307750_c2 Set Filter
open scoped Topology

namespace SegmentApprox
noncomputable section
variable {T : ℝ} {A : Coeff} {J : Jet} {ρ : Gauge} {M : ℝ}
  {g : ℕ → Sample T} {z : Strip T}

def controlled (ρ : Gauge) (M : ℝ) : Set Jet :=
  {J | (∀ k, |J k 0| ≤ M) ∧ ∀ k p q, |J k p - J k q| ≤ ρ (p,q)}

lemma hasBound (h : ∀ k, Continuous (J k)) :
    ∃ ρ M, Valid ρ ∧ J ∈ controlled ρ M := by
  let F : Point → Fin 8 → ℝ := fun p k => J k p
  have hc : Continuous F := continuous_pi h
  let d : Gauge := ⟨fun w => dist (F w.1) (F w.2), by fun_prop⟩
  refine ⟨d, ‖F 0‖, ⟨fun p => dist_self (F p), fun p q => dist_comm (F p) (F q),
    fun p q r => dist_triangle (F p) (F q) (F r)⟩, ?_, ?_⟩
  · intro k
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F 0) k
  · intro k p q
    change _ ≤ dist (F p) (F q)
    rw [dist_eq_norm]
    simpa only [Real.norm_eq_abs, Pi.sub_apply, F] using norm_le_pi_norm (F p - F q) k

lemma continuousJet (hv : Valid ρ) (hc : J ∈ controlled ρ M) (k : Fin 8) :
    Continuous (J k) := by
  rw [continuous_iff_continuousAt]
  intro p
  have ht : Tendsto (fun q => ρ (q,p)) (𝓝 p) (𝓝 (ρ (p,p))) :=
    (show Continuous (fun q => ρ (q,p)) by fun_prop).tendsto _
  rw [hv.1] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun q => by rw [Real.dist_eq]; exact hc.2 k q p) ht

lemma compact_controlled (ρ : Gauge) (M : ℝ) : IsCompact (controlled ρ M) := by
  let B := fun p : Point => ρ (p,0) + M
  have hbox : IsCompact {J : Jet | ∀ k p, J k p ∈ Icc (-(B p)) (B p)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  apply hbox.of_isClosed_subset
  · unfold controlled
    simp only [ofPred_and, ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun k => isClosed_le ?_ ?_)
      (isClosed_iInter fun k => isClosed_iInter fun p => isClosed_iInter fun q =>
        isClosed_le ?_ ?_) <;> fun_prop
  · intro K hK k p
    apply abs_le.mp
    calc
      |K k p| = |K k p - K k 0 + K k 0| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hK.2 k p 0) (hK.1 k))

lemma tests_of_solution (hs : Solves T A J) (hc : J ∈ controlled ρ M)
    (w : Sample T) : Test A ρ J w := by
  refine ⟨(hs.2.2 w.2).1, (hs.2.2 w.2).2, ?_⟩
  intro i
  let p := w.1.1
  let h := w.1.2
  let f := fun r : ℝ => J (parent i) (along p i (r * h))
  let f' := fun r : ℝ => J i.succ (along p i (r * h)) * h
  have hd : ∀ r, HasDerivAt f (f' r) r := by
    intro r
    have hh : HasDerivAt (fun s : ℝ => s * h) h r := by
      simpa using (hasDerivAt_id' r).mul_const h
    exact (hs.2.1 p i (r * h)).comp r hh
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have eq : J i.succ (along p i (r*h)) * h =
      J (parent i) (along p i h) - J (parent i) p := by
    simpa [f, f', along] using he
  have hb : |J i.succ (along p i (r*h)) - J i.succ p| ≤ errorBound ρ i w.1 := by
    have e := ((variation ρ i).curry w.1).norm_coe_le_norm ⟨r, hr.1.le, hr.2.le⟩
    rw [Real.norm_eq_abs] at e
    rw [abs_sub_comm]
    exact (hc.2 i.succ p _).trans ((le_abs_self _).trans e)
  change |J (parent i) (along p i h) - J (parent i) p - h * J i.succ p| ≤ _
  rw [← eq, mul_comm (J i.succ _), ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

lemma coeff_cont (a : MvPolynomial (Fin 2) ℝ) : Continuous (coeffAt a) := by
  apply (MvPolynomial.continuous_eval a).comp
    (f := fun x : ℝ => fun i : Fin 2 => if i = 0 then x else 1 - x)
  apply continuous_pi
  intro i
  by_cases hi : i = 0 <;> simp only [hi, if_true, if_false] <;> fun_prop

lemma closed_tests (A : Coeff) (ρ : Gauge) (w : Sample T) :
    IsClosed {K : Jet | Test A ρ K w} := by
  unfold Test OMA.S_mo_307750_c2.residual
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_eq ?_ ?_) (IsClosed.inter (isClosed_eq ?_ ?_)
    (isClosed_iInter fun i => isClosed_le ?_ ?_)) <;> fun_prop

lemma closed_samples (A : Coeff) (ρ : Gauge) (hj : ∀ k, Continuous (J k)) :
    IsClosed {w : Sample T | Test A ρ J w} := by
  have ha := coeff_cont
  unfold Test OMA.S_mo_307750_c2.residual loc terminal along errorBound
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_eq ?_ ?_) (IsClosed.inter (isClosed_eq ?_ ?_)
    (isClosed_iInter fun i => isClosed_le ?_ ?_)) <;> fun_prop

lemma bound_zero (hv : Valid ρ) (p : Point) (i : Fin 7) :
    errorBound ρ i (p, 0) = 0 := by
  apply norm_eq_zero.mpr
  ext s
  change ρ (p, along p i (s.val * 0)) = 0
  simp [along, hv.1]

lemma solves_of_tests (hv : Valid ρ) (hc : J ∈ controlled ρ M)
    (hg : DenseRange g) (ht : ∀ j, Test A ρ J (g j)) (z : Strip T) :
    Solves T A J := by
  have hj := continuousJet hv hc
  have allTests : ∀ w : Sample T, Test A ρ J w :=
    fun w => hg.induction_on (p := Test A ρ J) w (closed_samples A ρ hj) ht
  refine ⟨hj, ?_, fun w => ⟨(allTests ((0,0),w)).1, (allTests ((0,0),w)).2.1⟩⟩
  intro p i r
  let q := along p i r
  have lim : Tendsto (fun h => errorBound ρ i (q,h)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have c : Continuous (fun h => errorBound ρ i (q,h)) := by unfold errorBound; fun_prop
    simpa only [bound_zero hv] using (c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  have step : along p i (r + h) = along q i h := by
    simp [along, q, add_smul, add_assoc]
  rw [Real.dist_eq, smul_eq_mul, step]
  have e := (allTests ((q,h),z)).2.2 i
  change |h⁻¹ * (J (parent i) (along q i h) - J (parent i) q) - J i.succ q| ≤ _
  rw [← mul_le_mul_iff_right₀ (abs_pos.mpr hn), ← abs_mul, mul_sub,
    mul_inv_cancel_left₀ hn]
  exact e

/-- 对每个分量使用 McShane 延拓。延拓在采样点之外无须满足微分方程。 -/
lemma extend_nodes (hv : Valid ρ) {n : ℕ} (hf : Fits A g z ρ M n J) :
    ∃ K ∈ controlled ρ M, ∀ k, ∀ p ∈ nodes g z n, K k p = J k p := by
  classical
  let S := nodes g z n
  have h0 : (0 : Point) ∈ S := by simp [S, nodes]
  have hn : S.Nonempty := ⟨0, h0⟩
  let K : Jet := fun k p => S.inf' hn (fun r => J k r + ρ (p,r))
  have he : ∀ k, ∀ p ∈ S, K k p = J k p := by
    intro k p hp
    apply le_antisymm
    · exact (Finset.inf'_le (fun r => J k r + ρ (p,r)) hp).trans
        (by simp [hv.1])
    · apply Finset.le_inf'
      intro r hr
      have e := (le_abs_self _).trans (hf.2.1 k p hp r hr)
      exact (sub_le_iff_le_add'.mp e)
  have upper (k : Fin 8) (p q : Point) : K k p - K k q ≤ ρ (p,q) := by
    obtain ⟨r, hr, hrq⟩ := Finset.exists_mem_eq_inf' hn (fun r => J k r + ρ (q,r))
    change K k q = _ at hrq
    have hrp : K k p ≤ J k r + ρ (p,r) :=
      Finset.inf'_le (fun r => J k r + ρ (p,r)) hr
    rw [hrq]
    linarith only [hrp, hv.2.2 p q r]
  refine ⟨K, ⟨fun k => ?_, fun k p q => ?_⟩, he⟩
  · rw [he k 0 h0]
    exact hf.1 k
  · rw [abs_sub_le_iff]
    exact ⟨upper k p q, (upper k q p).trans_eq (hv.2.1 q p)⟩

lemma test_transfer {K : Jet} {w : Sample T} (ht : Test A ρ J w)
    (he : ∀ k, ∀ p ∈ stencil w, K k p = J k p) : Test A ρ K w := by
  classical
  have hl (k) := he k (loc w.2) (by simp [stencil])
  have ht' := he 0 (terminal w.2) (by simp [stencil])
  have hp (k) := he k w.1.1 (by simp [stencil])
  refine ⟨?_, ht'.trans ht.2.1, ?_⟩
  · unfold OMA.S_mo_307750_c2.residual
    simp only [hl]
    exact ht.1
  · intro i
    have hm : along w.1.1 i w.1.2 ∈ stencil w := by
      unfold stencil
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    rw [he _ _ hm, hp, hp]
    exact ht.2.2 i

lemma extend_grid (hv : Valid ρ) {n : ℕ} (hf : Fits A g z ρ M n J) :
    ∃ K ∈ controlled ρ M, (∀ j < n, Test A ρ K (g j)) ∧ K 0 (loc z) = J 0 (loc z) := by
  classical
  obtain ⟨K, hc, he⟩ := extend_nodes hv hf
  refine ⟨K, hc, ?_, he _ _ (by simp [nodes])⟩
  intro j hj
  apply test_transfer (hf.2.2 j hj)
  intro k p hp
  apply he
  unfold nodes
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hp⟩))

lemma compact_values (A : Coeff) (g : ℕ → Sample T) (z : Strip T)
    (hv : Valid ρ) (M : ℝ) (n : ℕ) : IsCompact (values A g z ρ M n) := by
  let S := {K : Jet | ∀ j < n, Test A ρ K (g j)}
  have hs : IsClosed S := by
    unfold S
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => closed_tests A ρ (g j)
  have heq : values A g z ρ M n =
      (fun K : Jet => K 0 (loc z)) '' (controlled ρ M ∩ S) := by
    ext x
    constructor
    · rintro ⟨L, hl, hx⟩
      obtain ⟨K, hc, ht, he⟩ := extend_grid hv hl
      exact ⟨K, ⟨hc, ht⟩, he.trans hx⟩
    · rintro ⟨K, ⟨hc, ht⟩, hx⟩
      exact ⟨K, ⟨hc.1, fun k p _ q _ => hc.2 k p q, ht⟩, hx⟩
  rw [heq]
  exact ((compact_controlled ρ M).inter_right hs).image (by fun_prop)

/-- 任意闭的查询值约束只要能在任意大的网格上实现，就能由一个真解实现。 -/
lemma realize (hg : DenseRange g) (hv : Valid ρ) {s : Set ℝ} (hs : IsClosed s)
    (hf : ∀ N : ℕ, ∃ n ≥ N, ∃ J, Fits A g z ρ M n J ∧ J 0 (loc z) ∈ s) :
    ∃ K, Solves T A K ∧ K ∈ controlled ρ M ∧ K 0 (loc z) ∈ s := by
  classical
  have hcompact : IsCompact (controlled ρ M ∩ {K : Jet | K 0 (loc z) ∈ s}) :=
    (compact_controlled ρ M).inter_right
      (hs.preimage (show Continuous (fun K : Jet => K 0 (loc z)) by fun_prop))
  let C := fun j => {K : Jet | Test A ρ K (g j)}
  have hfin : ∀ u : Finset ℕ, ((controlled ρ M ∩ {K : Jet | K 0 (loc z) ∈ s}) ∩
      ⋂ j ∈ u, C j).Nonempty := by
    intro u
    obtain ⟨n, hn, L, hL, hsL⟩ := hf (u.sup id + 1)
    obtain ⟨K, hc, ht, he⟩ := extend_grid hv hL
    refine ⟨K, ⟨hc, show K 0 (loc z) ∈ s from he.symm ▸ hsL⟩, mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_⟩
    have hjn : j < n := lt_of_le_of_lt (Finset.le_sup (f := id) hj) hn
    exact ht j hjn
  obtain ⟨K, ⟨hc, hK⟩, ht⟩ := hcompact.inter_iInter_nonempty C
    (fun j => closed_tests A ρ (g j)) hfin
  exact ⟨K, solves_of_tests hv hc hg (mem_iInter.mp ht) z, hc, hK⟩

lemma attainable (hg : DenseRange g) (hv : Valid ρ)
    (hf : ∀ n, ∃ J, Fits A g z ρ M n J) : ∃ K, Solves T A K ∧ K ∈ controlled ρ M := by
  obtain ⟨K, hk, hc, _⟩ := realize (A := A) (M := M) (z := z) hg hv
    (isClosed_univ : IsClosed (univ : Set ℝ)) (by
      intro N
      obtain ⟨J, hJ⟩ := hf N
      exact ⟨N, le_rfl, J, hJ, mem_univ _⟩)
  exact ⟨K, hk, hc⟩

lemma fits_of_solution (hs : Solves T A J) (hc : J ∈ controlled ρ M)
    (g : ℕ → Sample T) (z : Strip T) (n : ℕ) : Fits A g z ρ M n J :=
  ⟨hc.1, fun k p _ q _ => hc.2 k p q, fun j _ => tests_of_solution hs hc (g j)⟩

lemma convergence (hg : DenseRange g) (hv : Valid ρ) {U : Jet}
    (hu : ∀ V, Solves T A V → ∀ w : Strip T, V 0 (loc w) = U 0 (loc w))
    (u : ℕ → ℝ) (hf : ∀ n, u n ∈ values A g z ρ M n) :
    Tendsto u atTop (𝓝 (U 0 (loc z))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! bad
  have cs : IsClosed {x : ℝ | ε ≤ dist x (U 0 (loc z))} :=
    isClosed_le continuous_const (by fun_prop)
  obtain ⟨K, hk, _, he⟩ := realize (A := A) (M := M) (z := z) hg hv cs (by
    intro N
    obtain ⟨n, hn, hbad⟩ := bad N
    obtain ⟨L, hl, hx⟩ := hf n
    exact ⟨n, hn, L, hl, show ε ≤ dist (L 0 (loc z)) (U 0 (loc z)) from hx.symm ▸ hbad⟩)
  change ε ≤ dist (K 0 (loc z)) (U 0 (loc z)) at he
  rw [hu K hk z, dist_self] at he
  exact hε.not_ge he

end
end SegmentApprox

open SegmentApprox

theorem OMA.solution : type_of% @OMA.S_mo_307750_c2.main := by
  intro T _ A g hg z
  constructor
  · constructor
    · rintro ⟨J, hs⟩
      obtain ⟨ρ, M, hv, hc⟩ := hasBound hs.1
      exact ⟨ρ, M, hv, fun n => ⟨J, fits_of_solution hs hc g z n⟩⟩
    · rintro ⟨ρ, M, hv, hf⟩
      obtain ⟨K, hk, _⟩ := attainable hg hv hf
      exact ⟨K, hk⟩
  · intro U _ hu ρ M hv hf
    obtain ⟨K, hk, hc⟩ := attainable hg hv hf
    have hm (n : ℕ) : U 0 (loc z) ∈ values A g z ρ M n :=
      ⟨K, fits_of_solution hk hc g z n, hu K hk z⟩
    have cp := compact_values A g z hv M
    exact ⟨fun n => ⟨cp n, hm n⟩,
      convergence hg hv hu _ (fun n => (cp n).sInf_mem ⟨_, hm n⟩),
      convergence hg hv hu _ (fun n => (cp n).sSup_mem ⟨_, hm n⟩)⟩
