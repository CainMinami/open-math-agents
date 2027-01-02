import OMAStatements.S_oeis_a001187_c2

open MeasureTheory SimpleGraph Finset
open scoped ENNReal

namespace OMA.S_oeis_a001187_c2

noncomputable section

/- 沿首坐标切片。允许上界 b 变化，便于对维数归纳。 -/
private def W : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, b => ∫ x in (1 : ℝ)..b, W n (2 * x)

private lemma continuous_W (n : ℕ) : Continuous (W n) := by
  induction n with
  | zero => simp [show W 0 = fun _ => 1 by funext x; rfl, continuous_const]
  | succ n ih =>
    have hc : Continuous (fun x : ℝ => W n (2 * x)) := ih.comp (continuous_const.mul continuous_id)
    exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 1

private lemma W_nonneg (n : ℕ) (b : ℝ) (hb : 1 ≤ b) : 0 ≤ W n b := by
  induction n generalizing b with
  | zero => simp [W]
  | succ n ih =>
    exact intervalIntegral.integral_nonneg hb fun x hx => ih _ (by linarith [hx.1])

private lemma measurable_cayley {α : Type} [MeasurableSpace α] (n : ℕ)
    (b : α → ℝ) (x : α → Fin n → ℝ) (hb : Measurable b) (hx : ∀ i, Measurable (fun a => x a i)) :
    MeasurableSet {a | x a ∈ cayley n (b a)} := by
  induction n generalizing b with
  | zero => simp [cayley]
  | succ n ih =>
    exact ((measurableSet_le measurable_const (hx 0)).inter (measurableSet_le (hx 0) hb)).inter
      (ih (fun a => 2 * x a 0) (fun a i => x a i.succ)
        (measurable_const.mul (hx 0)) (fun i => hx i.succ))

private lemma volume_W (n : ℕ) (b : ℝ) (hb : 1 ≤ b) :
    volume (cayley n b) = ENNReal.ofReal (W n b) := by
  induction n generalizing b with
  | zero => simp [cayley, W, volume_pi]
  | succ n ih =>
    let s : Set (ℝ × (Fin n → ℝ)) :=
      {p | p.1 ∈ Set.Icc 1 b ∧ p.2 ∈ cayley n (2 * p.1)}
    have hs : MeasurableSet s :=
      (measurableSet_Icc.preimage measurable_fst).inter
        (measurable_cayley n (fun p => 2 * p.1) Prod.snd
          (by fun_prop) (fun i => (measurable_pi_apply i).comp measurable_snd))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : cayley (n+1) b = e ⁻¹' s := by
      ext x
      change (x 0 ∈ Set.Icc 1 b ∧ (fun i => x i.succ) ∈ cayley n (2 * x 0)) ↔
        (x 0 ∈ Set.Icc 1 b ∧ (fun i => x ((0 : Fin (n+1)).succAbove i)) ∈ cayley n (2 * x 0))
      simp only [Fin.zero_succAbove]
    have hm : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    rw [he, hm.measure_preimage hs.nullMeasurableSet]
    change (volume.prod volume) s = _
    have hc : Continuous (fun x : ℝ => W n (2 * x)) :=
      (continuous_W n).comp (continuous_const.mul continuous_id)
    have hpos : 0 ≤ᵐ[volume.restrict (Set.Icc 1 b)] (fun x : ℝ => W n (2 * x)) :=
      ae_restrict_of_forall_mem measurableSet_Icc fun x hx => W_nonneg _ _ (by linarith [hx.1])
    rw [Measure.prod_apply hs, W, intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc) hpos,
      ← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Set.Icc 1 b
    · have hslice : Prod.mk x ⁻¹' s = cayley n (2 * x) := by
        ext y
        simp only [Set.mem_preimage, s, Set.mem_ofPred_eq, hx, true_and]
      rw [hslice, Set.indicator_of_mem hx]
      exact ih _ (by linarith [hx.1])
    · have hslice : Prod.mk x ⁻¹' s = ∅ := by
        ext y
        simp only [Set.mem_preimage, s, Set.mem_ofPred_eq, hx, false_and, Set.notMem_empty]
      rw [hslice, measure_empty, Set.indicator_of_notMem hx]

private def V (n : ℕ) (b : ℝ) : ℝ := n.factorial * W n b
private def A (n : ℕ) : ℝ := 2 ^ (n.choose 2)

private lemma A_succ (n : ℕ) : A (n+1) = 2 ^ n * A n := by
  unfold A
  rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, pow_add]

private lemma V_succ (n : ℕ) (b : ℝ) :
    V (n+1) b = (n + 1 : ℝ) * ∫ x in (1 : ℝ)..b, V n (2 * x) := by
  simp only [V, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, W,
    intervalIntegral.integral_const_mul, mul_assoc]

/- 卷积将原多面体的切片积分化为单项式的积分。 -/
private lemma volume_sum (n : ℕ) (b : ℝ) :
    ∑ k ∈ range (n+1), ((n.choose k : ℝ) * A (n-k)) * V k b = A n * b ^ n := by
  induction n generalizing b with
  | zero => simp [V, W]
  | succ n ih =>
    have hi : ∀ k ∈ range (n+1), IntervalIntegrable
        (fun x : ℝ => ((n.choose k : ℝ) * A (n-k)) * V k (2*x)) volume 1 b := by
      intro k _
      exact (continuous_const.mul (continuous_const.mul
        ((continuous_W k).comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have he : (∑ k ∈ range (n+1), ((n.choose k : ℝ) * A (n-k)) *
        (∫ x in (1 : ℝ)..b, V k (2*x))) =
        A (n+1) * ((b ^ (n+1) - 1) / (n+1 : ℝ)) := by
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum hi]
      simp_rw [ih, mul_pow, ← mul_assoc, mul_comm (A n) (2 ^ n), ← A_succ]
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow]
    rw [sum_range_succ']
    have ht : (∑ k ∈ range (n+1), (((n+1).choose (k+1) : ℝ) * A (n+1-(k+1))) *
        V (k+1) b) = (n + 1 : ℝ) * (A (n+1) * ((b ^ (n+1) - 1) / (n+1 : ℝ))) := by
      rw [← he, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [V_succ, Nat.add_sub_add_right]
      have hc : (n + 1 : ℝ) * n.choose k = ((n+1).choose (k+1) : ℝ) * (k+1 : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n k
      linear_combination -(A (n-k) * (∫ x in (1 : ℝ)..b, V k (2*x))) * hc
    rw [ht]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      show V 0 b = 1 by simp [V, W], mul_one]
    have hn : (n+1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/- 将简单图看作完全图边集的任意子集。 -/
private lemma all_graphs (α : Type) [Fintype α] :
    (Nat.card (SimpleGraph α) : ℝ) = A (Fintype.card α) := by
  classical
  let E : Set (Sym2 α) := Sym2.diagSetᶜ
  let e : SimpleGraph α ≃ ↥(𝒫 E) :=
    { toFun := fun G => ⟨G.edgeSet, fun _ h => G.not_isDiag_of_mem_edgeSet h⟩
      invFun := fun s => fromEdgeSet s.val
      left_inv := fun G => fromEdgeSet_edgeSet G
      right_inv := by
        intro s
        apply Subtype.ext
        change (fromEdgeSet s.val).edgeSet = s.val
        rw [edgeSet_fromEdgeSet]
        exact Set.Subset.antisymm (fun _ h => h.1) (fun _ h => ⟨h, s.property h⟩) }
  rw [Nat.card_congr (e.trans (Equiv.Set.powerset E)), Nat.card_eq_fintype_card,
    Fintype.card_set]
  have hE : Fintype.card E = (Fintype.card α).choose 2 := Sym2.card_diagSet_compl
  rw [hE, Nat.cast_pow, Nat.cast_ofNat]
  rfl

private def C (n : ℕ) : ℝ :=
  Nat.card {G : SimpleGraph (Fin (n+1)) // G.Connected}

private lemma connected_count (α : Type) [Fintype α] (k : ℕ) (h : Fintype.card α = k+1) :
    (Nat.card {G : SimpleGraph α // G.Connected} : ℝ) = C k := by
  let e := Fintype.equivFinOfCardEq h
  have he : ∀ G : SimpleGraph α, G.Connected ↔ (e.simpleGraph G).Connected :=
    fun G => (SimpleGraph.Iso.comap e.symm G).connected_iff.symm
  exact congrArg Nat.cast (Nat.card_congr (e.simpleGraph.subtypeEquiv he))

variable {α : Type}

/- 在给定集合及其补集上独立选图，两个集合之间没有边。 -/
private def glue (s : Set α) (G : SimpleGraph s) (H : SimpleGraph (↥sᶜ : Type)) :
    SimpleGraph α := by
  classical
  exact {
    Adj := fun x y =>
      if hx : x ∈ s then
        if hy : y ∈ s then G.Adj ⟨x,hx⟩ ⟨y,hy⟩ else False
      else
        if hy : y ∈ s then False else H.Adj ⟨x,hx⟩ ⟨y,hy⟩
    symm := ⟨by
      intro x y
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx, hy, adj_comm]⟩
    loopless := ⟨by intro x; by_cases hx : x ∈ s <;> simp [hx]⟩ }

private lemma glue_left (s : Set α) (G : SimpleGraph s) (H : SimpleGraph (↥sᶜ : Type)) :
    (glue s G H).induce s = G := by
  ext x y
  change (glue s G H).Adj x.val y.val ↔ _
  simp [glue, x.property, y.property]

private lemma glue_right (s : Set α) (G : SimpleGraph s) (H : SimpleGraph (↥sᶜ : Type)) :
    (glue s G H).induce sᶜ = H := by
  ext x y
  change (glue s G H).Adj x.val y.val ↔ _
  have hx : x.val ∉ s := x.property
  have hy : y.val ∉ s := y.property
  simp [glue, hx, hy]

private lemma glue_component (r : α) (s : Set α) (hr : r ∈ s)
    (G : SimpleGraph s) (hc : G.Connected) (H : SimpleGraph (↥sᶜ : Type)) :
    ((glue s G H).connectedComponentMk r).supp = s := by
  ext x
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hr
    | @tail y z _ ha ih =>
      by_contra hz
      simp [glue, ih, hz] at ha
  · intro hx
    have h : ((glue s G H).induce s).Connected := (glue_left s G H).symm ▸ hc
    exact (h.preconnected ⟨r,hr⟩ ⟨x,hx⟩).map (SimpleGraph.Embedding.induce s).toHom

private def componentEquiv (r : α) (s : Set α) (hr : r ∈ s) :
    {K : SimpleGraph α // (K.connectedComponentMk r).supp = s} ≃
      {G : SimpleGraph s // G.Connected} × SimpleGraph (↥sᶜ : Type) where
  toFun K := (⟨K.val.induce s, by
    apply (congrArg (fun t : Set α => (K.val.induce t).Connected) K.property).mp
    exact (K.val.connectedComponentMk r).connected_toSimpleGraph⟩, K.val.induce sᶜ)
  invFun p := ⟨glue s p.1.val p.2, glue_component r s hr _ p.1.property _⟩
  left_inv := by
    intro K
    apply Subtype.ext
    change glue s (K.val.induce s) (K.val.induce sᶜ) = K.val
    ext x y
    have h : K.val.Adj x y → (x ∈ s ↔ y ∈ s) := by
      intro ha
      rw [← K.property]
      exact (K.val.connectedComponentMk r).mem_supp_congr_adj ha
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simp [glue, hx, hy]
    · simp [glue, hx, hy, show ¬ K.val.Adj x y from fun a => hy ((h a).mp hx)]
    · simp [glue, hx, hy, show ¬ K.val.Adj x y from fun a => hx ((h a).mpr hy)]
    · simp [glue, hx, hy]
  right_inv := by
    intro p
    exact Prod.ext (Subtype.ext (glue_left s p.1.val p.2)) (glue_right s p.1.val p.2)

/- 固定标号 0，将它的连通分量中其余 k 个顶点组成的集合记作 t。
给定 t 后，分量内有 C k 种选择，分量外有 A (n-k) 种选择。 -/
private lemma graph_sum (n : ℕ) :
    ∑ k ∈ range (n+1), ((n.choose k : ℝ) * A (n-k)) * C k = A (n+1) := by
  classical
  let r : Fin (n+1) := 0
  let U : Finset (Fin (n+1)) := univ.erase r
  let f : SimpleGraph (Fin (n+1)) → Finset (Fin (n+1)) :=
    fun G => (G.connectedComponentMk r).supp.toFinset.erase r
  have hf : Set.MapsTo f (↑(univ : Finset (SimpleGraph (Fin (n+1))))) (↑U.powerset) := by
    intro G _
    exact mem_powerset.mpr (erase_subset_erase _ (subset_univ _))
  have count := card_eq_sum_card_fiberwise hf
  rw [card_univ] at count
  have hU : U.card = n := by simp [U]
  have fibers : ∀ t ∈ U.powerset,
      (#{G : SimpleGraph (Fin (n+1)) | f G = t} : ℝ) = A (n-t.card) * C t.card := by
    intro t ht
    have hr : r ∉ t := fun hr => (mem_erase.mp (mem_powerset.mp ht hr)).1 rfl
    let s : Set (Fin (n+1)) := ↑(insert r t)
    have hrs : r ∈ s := mem_insert_self _ _
    have hs : Fintype.card s = t.card + 1 := by
      change Fintype.card ↥(insert r t) = _
      rw [Fintype.card_coe, card_insert_of_notMem hr]
    have hsc : Fintype.card (↥sᶜ : Type) = n - t.card := by
      rw [Fintype.card_compl_set, Fintype.card_fin, hs, Nat.add_sub_add_right]
    have hiff (G : SimpleGraph (Fin (n+1))) :
        f G = t ↔ (G.connectedComponentMk r).supp = s := by
      have hm : r ∈ (G.connectedComponentMk r).supp.toFinset := Set.mem_toFinset.mpr rfl
      constructor
      · intro he
        have he' : insert r (f G) = insert r t := congrArg (insert r) he
        unfold f at he'
        rw [insert_erase hm] at he'
        exact (Set.coe_toFinset _).symm.trans (Finset.coe_inj.mpr he')
      · intro he
        unfold f
        have he' : (G.connectedComponentMk r).supp.toFinset = insert r t :=
          Finset.coe_inj.mp ((Set.coe_toFinset _).trans he)
        rw [he', erase_insert hr]
    let e := (Equiv.subtypeEquiv (Equiv.refl _) hiff).trans (componentEquiv r s hrs)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod,
      Nat.cast_mul, connected_count _ t.card hs, all_graphs, hsc, mul_comm]
  have htotal : (Fintype.card (SimpleGraph (Fin (n+1))) : ℝ) = A (n+1) := by
    rw [← Nat.card_eq_fintype_card, all_graphs, Fintype.card_fin]
  rw [← htotal, count, Nat.cast_sum, sum_congr rfl fibers,
    sum_powerset_apply_card (fun k => A (n-k) * C k), hU]
  simp only [nsmul_eq_mul, mul_assoc]

private lemma volume_count (n : ℕ) : V n 2 = C n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := volume_sum n 2
    rw [mul_comm (A n), ← A_succ, ← graph_sum n, sum_range_succ, sum_range_succ] at h
    have he : (∑ k ∈ range n, ((n.choose k : ℝ) * A (n-k)) * V k 2) =
        ∑ k ∈ range n, ((n.choose k : ℝ) * A (n-k)) * C k := by
      exact sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk)]
    rw [he] at h
    simpa [A] using add_left_cancel h

end
end OMA.S_oeis_a001187_c2

open OMA.S_oeis_a001187_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001187_c2.main := by
  intro j hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [Nat.succ_sub_one, volume_W n 2 (by norm_num), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (V n 2) = _
  rw [volume_count, C, ENNReal.ofReal_natCast]
