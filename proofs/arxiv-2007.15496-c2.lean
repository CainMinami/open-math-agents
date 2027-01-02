import OMAStatements.S_arxiv_2007_15496_c2

open OMA.S_arxiv_2007_15496_c2
open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace

private noncomputable abbrev cost {n d : ℕ} (g z : Fin n → Point d) (p : Equiv.Perm (Fin n)) :=
  ∑ i, dist (z i) (g (p i)) ^ 2

private def winner {n d : ℕ} (g : Fin n → Point d) (p : Equiv.Perm (Fin n)) :=
  {z | IsAssignment g z p}

private theorem winner_measurable {n d : ℕ} (g : Fin n → Point d) (p : Equiv.Perm (Fin n)) :
    MeasurableSet (winner g p) := by
  have hc (q : Equiv.Perm (Fin n)) : Continuous (fun z => cost g z q) :=
    continuous_finset_sum _ fun i _ => ((continuous_apply i).dist continuous_const).pow 2
  change MeasurableSet {z | ∀ q, cost g z p ≤ cost g z q}
  rw [show {z | ∀ q, cost g z p ≤ cost g z q} =
    ⋂ q, {z | cost g z p ≤ cost g z q} by ext; simp]
  exact MeasurableSet.iInter fun q => isClosed_le (hc p) (hc q) |>.measurableSet

private theorem tie_null {n d : ℕ} (g : Fin n → Point d)
    (hg : Function.Injective g) (p q : Equiv.Perm (Fin n)) (hpq : p ≠ q) :
    (volume : Measure (Fin n → Point d)) {z | cost g z p = cost g z q} = 0 := by
  classical
  let a : Fin n → Point d := fun i => g (p i) - g (q i)
  let L : (Fin n → Point d) →L[ℝ] ℝ :=
    ∑ i, (innerSL ℝ (a i)).comp (ContinuousLinearMap.proj i)
  have hL : ∀ z, L z = ∑ i, ⟪z i, a i⟫ := by
    intro z
    simp only [L, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      innerSL_apply_apply]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  obtain ⟨j, hj⟩ : (∃ j, p j ≠ q j) := by
    by_contra! h
    exact hpq (Equiv.ext h)
  have ha : a j ≠ 0 := sub_ne_zero.mpr (fun h => hj (hg h))
  have hne : L ≠ 0 := by
    intro h
    have hz := hL (Function.update 0 j (a j))
    rw [h] at hz
    rw [Finset.sum_eq_single j] at hz
    · simp only [ContinuousLinearMap.zero_apply, Function.update_self] at hz
      exact ha ((inner_self_eq_zero (𝕜 := ℝ)).mp hz.symm)
    · intro i _ hi
      simp [Function.update_of_ne hi]
    · simp
  have hexpand (z) (r : Equiv.Perm (Fin n)) :
      cost g z r = (∑ i, ‖z i‖ ^ 2) + (∑ i, ‖g (r i)‖ ^ 2)
        - 2 * ∑ i, ⟪z i, g (r i)⟫ := by
    simp only [cost, dist_eq_norm, norm_sub_sq_real, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hperm (r : Equiv.Perm (Fin n)) :
      (∑ i, ‖g (r i)‖ ^ 2) = ∑ i, ‖g i‖ ^ 2 :=
    Equiv.sum_comp r fun i => ‖g i‖ ^ 2
  have hsub : {z | cost g z p = cost g z q} ⊆ (L.ker : Set _) := by
    intro z hz
    change cost g z p = cost g z q at hz
    rw [hexpand, hexpand, hperm, hperm] at hz
    change L z = 0
    rw [hL]
    simp only [a, inner_sub_right, Finset.sum_sub_distrib]
    linarith
  exact measure_mono_null hsub (Measure.addHaar_submodule volume _ (by
    intro h
    apply hne
    ext z
    have hz : z ∈ L.ker := h ▸ Submodule.mem_top
    exact hz))

private theorem pi_ac {d : ℕ} (P : Measure (Point d)) [IsProbabilityMeasure P]
    (h : P ≪ volume) (n : ℕ) :
    (Measure.pi fun _ : Fin n => P) ≪ (Measure.pi fun _ : Fin n => volume) := by
  induction n with
  | zero =>
    have he : (Measure.pi fun _ : Fin 0 => P) = Measure.pi (fun _ : Fin 0 => volume) := by
      congr 1
      funext i
      exact Fin.elim0 i
    rw [he]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Point d) 0
    have hP := MeasurePreserving.symm e (measurePreserving_piFinSuccAbove (fun _ => P) 0)
    have hv := MeasurePreserving.symm e
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure (Point d))) 0)
    rw [← hP.map_eq, ← hv.map_eq]
    exact e.symm.measurableEmbedding.absolutelyContinuous_map (h.prod ih)

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15496_c2.main := by
  classical
  intro n d g hg P hprob hac
  let μ := Measure.pi fun _ : Fin n => P
  have hμ : μ ≪ (volume : Measure (Fin n → Point d)) := by
    rw [volume_pi]
    exact pi_ac P hac n
  have hcover (z : Fin n → Point d) : ∃ p, IsAssignment g z p := by
    obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ (cost g z) Finset.univ_nonempty
    exact ⟨p, fun q => hp q (Finset.mem_univ q)⟩
  have huniq : ∀ᵐ z ∂μ, ∃! p, IsAssignment g z p := by
    have ht (p q : Equiv.Perm (Fin n)) :
        ∀ᵐ z ∂μ, p ≠ q → cost g z p ≠ cost g z q := by
      by_cases hpq : p = q
      · exact Filter.Eventually.of_forall (fun _ h => (h hpq).elim)
      · have ht' : ∀ᵐ z ∂μ, cost g z p ≠ cost g z q := by
          exact ae_iff.mpr (by simpa only [not_ne_iff] using hμ (tie_null g hg p q hpq))
        filter_upwards [ht'] with z hz
        exact fun _ => hz
    filter_upwards [ae_all_iff.mpr (fun p => ae_all_iff.mpr (ht p))] with z hz
    obtain ⟨p, hp⟩ := hcover z
    exact ⟨p, hp, fun q hq => by
      by_contra hne
      exact hz q p hne (le_antisymm (hq p) (hp q))⟩
  refine ⟨huniq, fun C => ?_⟩
  have hsame (p : Equiv.Perm (Fin n)) : μ (winner g p) = μ (winner g 1) := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point d) p
    have hm : MeasurePreserving e μ μ := measurePreserving_piCongrLeft (fun _ => P) p
    have he (z : Fin n → Point d) (i : Fin n) : e z i = z (p.symm i) := by
      change Equiv.piCongrLeft (fun _ : Fin n => Point d) p z i = _
      rw [Equiv.piCongrLeft_apply_eq_cast]
      rfl
    have heq : e ⁻¹' winner g 1 = winner g p := by
      ext z
      change IsAssignment g (e z) 1 ↔ IsAssignment g z p
      have hc (r : Equiv.Perm (Fin n)) : cost g (e z) r = cost g z (p.trans r) := by
        unfold cost
        rw [← Equiv.sum_comp p (fun i => dist (e z i) (g (r i)) ^ 2)]
        simp only [he, Equiv.symm_apply_apply, Equiv.trans_apply]
      have hid : p.trans (1 : Equiv.Perm (Fin n)) = p := by ext; rfl
      change (∀ r, cost g (e z) 1 ≤ cost g (e z) r) ↔ (∀ r, cost g z p ≤ cost g z r)
      simp only [hc, hid]
      constructor
      · intro h r
        have hr : p.trans (p.symm.trans r) = r := by
          ext i
          simp
        rw [← hr]
        exact h _
      · intro h r
        exact h _
    rw [← heq]
    exact hm.measure_preimage (winner_measurable g 1).nullMeasurableSet
  have hdis : Set.Pairwise (↑(Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun p q =>
      AEDisjoint μ (winner g p) (winner g q)) := by
    intro p _ q _ hpq
    have hd : ∀ᵐ z ∂μ, z ∉ winner g p ∩ winner g q := by
      filter_upwards [huniq] with z hz h
      exact hpq (hz.unique h.1 h.2)
    change μ (winner g p ∩ winner g q) = 0
    simpa only [not_not, Set.setOf_mem_eq] using ae_iff.mp hd
  have hsum (D : Finset (Equiv.Perm (Fin n))) :
      μ {z | ∃ p ∈ D, IsAssignment g z p} = (D.card : ENNReal) * μ (winner g 1) := by
    rw [show {z | ∃ p ∈ D, IsAssignment g z p} = ⋃ p ∈ D, winner g p by ext; simp [winner]]
    rw [measure_biUnion_finset₀
      (fun p _ q _ hpq => hdis (Finset.mem_univ p) (Finset.mem_univ q) hpq)
      (fun p _ => (winner_measurable g p).nullMeasurableSet)]
    simp [hsame]
  have hone := hsum (Finset.univ : Finset (Equiv.Perm (Fin n)))
  have hu : {z | ∃ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), IsAssignment g z p} = Set.univ := by
    ext z
    simp [hcover z]
  rw [hu, measure_univ, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hone
  have hval : μ (winner g 1) = 1 / (n.factorial : ENNReal) := by
    apply (ENNReal.eq_div_iff (by positivity) (by simp)).mpr
    exact hone.symm
  rw [hsum, hval, div_eq_mul_inv, div_eq_mul_inv, one_mul]
