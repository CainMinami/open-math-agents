import OMAStatements.S_mo_172798_c2

open MeasureTheory Matrix Filter OMA.S_mo_172798_c2
open scoped ENNReal Topology Matrix
noncomputable section
variable {d : ℕ}

private theorem rankUpdate (A : Mat d) (u v : V d) :
    (A + vecMulVec u v).det = A.det + u ⬝ᵥ (Aᵀ.adjugate *ᵥ v) := by
  rw [← cramer_eq_adjugate_mulVec, dotProduct]
  simp_rw [cramer_transpose_apply]
  suffices h : ∀ (s : Finset (Fin d)) (c : V d), (∀ i, i ∉ s → c i = 0) →
      (A + vecMulVec c v).det = A.det + ∑ i ∈ s, c i * (A.updateRow i v).det from
    h Finset.univ u (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c hc
    have : c = 0 := funext fun i => hc i (by simp)
    simp [this]
  | insert i s hi ih =>
    intro c hc
    let w := Function.update c i 0
    let M := A + vecMulVec w v
    have wi : w i = 0 := by simp [w]
    have wh : ∀ j, j ∉ s → w j = 0 := by
      intro j hj
      by_cases e : j = i
      · exact e.symm ▸ wi
      · simpa [w, e] using hc j (by simp [e, hj])
    have he : A + vecMulVec c v = M.updateRow i (M i + c i • v) := by
      ext j l
      by_cases e : j = i
      · subst j
        simp [M, vecMulVec_apply, wi]
      · simp [M, vecMulVec_apply, w, e]
    have hd : (M.updateRow i v).det = (A.updateRow i v).det := by
      apply det_eq_of_forall_row_eq_smul_add_const w i wi
      intro j l
      by_cases e : j = i
      · subst j
        simp [wi]
      · simp [updateRow_ne e, M, vecMulVec_apply]
    rw [he, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, hd,
      show M.det = _ from ih w wh, Finset.sum_insert hi]
    rw [Finset.sum_congr (s₁ := s) (s₂ := s) (f := fun j => w j * (A.updateRow j v).det)
      (g := fun j => c j * (A.updateRow j v).det) rfl (fun j hj => by
        simp [w, show j ≠ i from by rintro rfl; contradiction])]
    ring

private theorem quadrature (f : V d → ℝ≥0∞) (hf : Continuous f) :
    (∫⁻ x, f x) = ⨆ m : ℕ, ENNReal.ofReal (limUnder atTop (sample f m)) := by
  let S := fun m : ℕ => Metric.closedBall (0 : V d) ((m : ℝ) + 1)
  let g := fun (m : ℕ) (x : V d) => min (f x) ((m : ℝ≥0∞) + 1)
  let F := fun m => (S m).indicator (g m)
  have hs (m) : MeasurableSet (S m) := measurableSet_closedBall
  have hg (m) : Continuous (g m) := hf.min continuous_const
  have hm : Monotone F := by
    intro m n h x
    have sub : S m ⊆ S n := Metric.closedBall_subset_closedBall (by gcongr)
    by_cases hx : x ∈ S m
    · simp only [F, Set.indicator_of_mem hx, Set.indicator_of_mem (sub hx), g]
      gcongr
    · simp [F, hx]
  have he : f = fun x => ⨆ m, F m x := by
    funext x
    apply le_antisymm
    · obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
      suffices f x ⊓ (⨆ n : ℕ, (n : ℝ≥0∞)) ≤ ⨆ m, F m x by
        simpa [ENNReal.iSup_natCast] using this
      rw [inf_iSup_eq]
      apply iSup_le
      intro n
      have hx : x ∈ S (max k n) := by
        have h : (k : ℝ) ≤ ↑(max k n) := by exact_mod_cast le_max_left k n
        simp only [S, Metric.mem_closedBall, dist_zero_right]
        linarith
      apply le_iSup_of_le (max k n)
      rw [show F (max k n) x = _ from Set.indicator_of_mem hx (g (max k n))]
      exact inf_le_inf_left _ ((Nat.cast_le.mpr (le_max_right k n)).trans le_self_add)
    · exact iSup_le fun m => Set.indicator_le_self' (fun _ _ => bot_le) x |>.trans
        (min_le_left (f x) ((m : ℝ≥0∞) + 1))
  conv_lhs => rw [he]
  rw [lintegral_iSup (fun m => (hg m).measurable.indicator (hs m)) hm]
  apply iSup_congr
  intro m
  have hn (x) : g m x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by finiteness))
  let G := fun x => (g m x).toReal
  have hG : Continuous G := ENNReal.continuousOn_toReal.comp_continuous (hg m) hn
  have hz : volume (frontier (S m)) = 0 := by
    apply measure_mono_null Metric.frontier_closedBall_subset_sphere
    rcases subsingleton_or_nontrivial (V d) with h|h
    · have hem : Metric.sphere (0 : V d) ((m : ℝ) + 1) = ∅ := by
        ext x
        simp [Subsingleton.elim x (0 : V d), ne_of_lt (show 0 < (m : ℝ) + 1 by positivity)]
      rw [hem, measure_empty]
    · exact Measure.addHaar_sphere _ _ _
  have ht : Tendsto (sample f m) atTop (𝓝 (∫ x in S m, G x)) := by
    simpa only [Fintype.card_fin] using!
      tendsto_tsum_div_pow_atTop_integral (S m) G hG Metric.isBounded_closedBall (hs m) hz
  rw [ht.limUnder_eq, ofReal_integral_eq_lintegral_ofReal
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (Eventually.of_forall fun x => ENNReal.toReal_nonneg)]
  rw [lintegral_indicator (hs m)]
  simp only [S, G, ENNReal.ofReal_toReal (hn _)]

theorem OMA.solution : type_of% @OMA.S_mo_172798_c2.main := by
  intro d n A B hA hB k a b hk ha hb y₀ y
  have h (C : Mat d) (t : ℝ) (v : V d) :
      (C + t • vecMulVec v v).det = quad C t v := by
    rw [show t • vecMulVec v v = vecMulVec (t • v) v by
      ext i j; simp [vecMulVec_apply, mul_assoc]]
    exact rankUpdate _ _ _
  have h' (v : V d) : (B + vecMulVec v v).det = quad B 1 v := by
    simpa using h B 1 v
  simp_rw [h, h']
  apply quadrature
  have hc (C : Mat d) (t : ℝ) (z : V d) : Continuous (fun x => quad C t (x - z)) := by
    unfold quad dotProduct mulVec
    fun_prop
  unfold weight
  apply Continuous.inv
  apply ENNReal.continuous_ofReal.comp
  exact ((hc A k y₀).rpow_const (fun _ => Or.inr ha.le)).mul
    (continuous_finsetProd _ fun i _ => (hc B 1 (y i)).rpow_const (fun _ => Or.inr hb.le))
