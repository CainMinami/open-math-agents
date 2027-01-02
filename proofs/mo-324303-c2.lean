import OMAStatements.S_mo_324303_c2

open OMA.S_mo_324303_c2 Set Metric Filter Topology

noncomputable section

private def e : E := EuclideanSpace.single 0 1

private lemma unit_e : ‖e‖ = 1 := by
  simp [e]

private def shift (t : ℝ) (x : E) := x + t • e

private lemma emb (t : ℝ) (ht : |t| ≤ 3/4) : SympEmb (1/4) (shift t) := by
  refine ⟨?_, ?_, (contDiff_id.add contDiff_const).contDiffOn, ?_⟩
  · intro x hx
    simp only [B, mem_ball, dist_zero_right] at hx ⊢
    refine lt_of_le_of_lt (norm_add_le x (t • e)) ?_
    rw [norm_smul, unit_e, Real.norm_eq_abs]
    linarith
  · exact (Homeomorph.addRight (t • e)).isEmbedding.comp
      (IsEmbedding.subtypeVal (p := fun x : E => x ∈ B (1/4)))
  · intro x _ u v
    have hd : HasFDerivAt (shift t) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).add_const (t • e)
    rw [hd.fderiv]
    rfl

private lemma impossible (φ : E → E) (h : AmbientDiff φ)
    (he : EqOn (φ ∘ shift 0) (shift (3/4)) (B (1/4))) : False := by
  obtain ⟨_, hm, _, _, _, hs, _⟩ := h
  let p : E := (1/4 : ℝ) • e
  have hp : ‖p‖ = 1/4 := by
    simp [p, norm_smul, unit_e]
  have hi : p ∈ B 1 := by
    simp only [B, mem_ball, dist_zero_right, hp]
    norm_num
  have hc : p ∈ closure (B (1/4)) := by
    unfold B
    rw [closure_ball _ (by norm_num), mem_closedBall, dist_zero_right, hp]
  have := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hφ : ContinuousAt φ p :=
    (hs.continuousOn p hi).continuousAt (isOpen_ball.mem_nhds hi)
  have ht : ContinuousAt (shift (3/4)) p := continuousAt_id.add continuousAt_const
  have eq : φ p = shift (3/4) p := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (hφ.continuousWithinAt (s := B (1/4))).tendsto
      (ht.continuousWithinAt (s := B (1/4))).tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa [Function.comp, shift] using he hx
  have hh := hm hi
  rw [eq, shift, show p + (3/4 : ℝ) • e = e by
    unfold p
    rw [← add_smul]
    norm_num] at hh
  simp [B, unit_e] at hh

private def duo (t : ℝ) : Fin 2 → E → E := ![shift t, shift (-1/2)]

private lemma pack (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 3/4) : Packing (1/4) (duo t) := by
  have hd : Disjoint (shift t '' B (1/4)) (shift (-1/2) '' B (1/4)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    simp only [B, mem_ball, dist_zero_right] at hx hy
    have heq : y - x = (t - (-1/2 : ℝ)) • e := by
      unfold shift at he
      rw [sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
    have hn := norm_sub_le y x
    rw [heq, norm_smul, unit_e, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hn
    linarith
  constructor
  · intro i
    fin_cases i
    · exact emb t (by rw [abs_of_nonneg ht]; exact hu)
    · exact emb (-1/2) (by norm_num)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim

theorem OMA.solution : type_of% @OMA.S_mo_324303_c2.main := by
  constructor
  · intro h
    obtain ⟨φ, hφ, he⟩ := h (1/4) (by norm_num) (by norm_num) _ _
      (emb 0 (by norm_num)) (emb (3/4) (by norm_num))
    exact impossible φ hφ he
  · intro h
    obtain ⟨φ, hφ, he⟩ := h 2 le_rfl (1/4) (by norm_num) (by norm_num) _ _
      (pack 0 le_rfl (by norm_num)) (pack (3/4) (by norm_num) le_rfl)
    exact impossible φ hφ (he 0)

end
