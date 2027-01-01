import OMAStatements.S_mo_314397_c2

open MeasureTheory Filter Set OMA.S_mo_314397_c2
open scoped Function Topology ENNReal Asymptotics

namespace Counting
noncomputable section

variable {m n : ℕ}

def box (W : Set (Base m)) (B : ℝ) := window (univ ×ˢ W) B

private lemma shift_bound (x y : Point m) {B C : ℝ}
    (hx : ∀ i, |x.1 i| ≤ B) (hy : ∀ i, |y.1 i| ≤ C) :
    ∀ i, |(x + y).1 i| ≤ B + C :=
  fun i ↦ (abs_add_le _ _).trans (add_le_add (hx i) (hy i))

private lemma bounds {W : Set (Base m)} {E : Set (Point m)}
    (hE : MeasurableSet E) (t : Fin n → Lattice m)
    (cover : (⋃ j, (fun x ↦ x + diag (t j)) ⁻¹' E) = univ ×ˢ W)
    (sep : Pairwise (Disjoint on fun j ↦ (fun x ↦ x + diag (t j)) ⁻¹' E))
    {C : ℝ} (hc : ∀ j i, |(diag (t j)).1 i| ≤ C)
    {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddRightInvariant]
    (f : G →+ Point m) (hf : Measurable f)
    (s : Fin n → G) (hs : ∀ j, f (s j) = diag (t j))
    (B : ℝ) (fin : μ (f ⁻¹' box W (B + C)) ≠ ⊤) :
    μ.real (f ⁻¹' box W (B - C)) ≤ n * μ.real (f ⁻¹' window E B) ∧
    n * μ.real (f ⁻¹' window E B) ≤ μ.real (f ⁻¹' box W (B + C)) := by
  let A := fun j ↦ (fun x ↦ x + s j) ⁻¹' (f ⁻¹' window E B)
  have mem (j) (x : G) : x ∈ A j ↔ f x + diag (t j) ∈ window E B := by
    change f (x + s j) ∈ window E B ↔ _
    rw [map_add, hs]
  have lo : f ⁻¹' box W (B - C) ⊆ ⋃ j, A j := by
    intro x hx
    obtain ⟨hw, hb⟩ := (show f x ∈ window (univ ×ˢ W) (B - C) from hx)
    rw [← cover] at hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨j, (mem j x).mpr ⟨hj, by
      simpa using shift_bound (f x) _ hb (hc j)⟩⟩
  have hi : (⋃ j, A j) ⊆ f ⁻¹' box W (B + C) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨he,hb⟩ := (mem j x).mp hj
    change f x ∈ window (univ ×ˢ W) _
    refine ⟨by rw [← cover]; exact mem_iUnion.mpr ⟨j, he⟩, ?_⟩
    have hn : ∀ i, |(-diag (t j)).1 i| ≤ C := by simpa using hc j
    simpa using shift_bound _ _ hb hn
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy ↦
      Set.disjoint_left.mp (sep hij) (show f x ∈ (fun y ↦ y + diag (t i)) ⁻¹' E from ((mem i x).mp hx).1) ((mem j x).mp hy).1
  have hw : MeasurableSet (window E B) := by
    have eq : window E B = E ∩ ⋂ i : Fin m, {x : Point m | |x.1 i| ≤ B} := by
      ext x
      simp [window]
    rw [eq]
    exact hE.inter (MeasurableSet.iInter fun i ↦
      measurableSet_le ((measurable_pi_apply i).comp measurable_fst).abs measurable_const)
  have ha : ∀ j, MeasurableSet (A j) :=
    fun j ↦ (hw.preimage hf).preimage (measurable_add_const _)
  have hu := measure_ne_top_of_subset hi fin
  have heq : μ.real (⋃ j, A j) = n * μ.real (f ⁻¹' window E B) := by
    rw [measureReal_iUnion_fintype hd ha (fun j ↦
      measure_ne_top_of_subset (subset_iUnion A j) hu)]
    simp [A, measureReal_def, measure_preimage_add_right]
  rw [← heq]
  exact ⟨measureReal_mono lo hu, measureReal_mono hi fin⟩

private lemma volBox (ν : Measure (Base m)) [SFinite ν] (W : Set (Base m))
    (hW : ν W = 1) (B : ℝ) :
    (volume.prod ν) (box W B) = ENNReal.ofReal (2 * B) ^ m := by
  have eq : box W B = (Set.pi univ fun _ : Fin m ↦ Icc (-B) B) ×ˢ W := by
    ext x
    simp only [box, window, mem_ofPred_eq, mem_prod, mem_univ, true_and, Set.mem_pi, mem_Icc, abs_le, true_implies, and_comm]
  rw [eq, Measure.prod_prod, hW, mul_one, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc, two_mul]

private lemma countBox (W : Set (Base m)) (hw : ∀ z : Lattice m, (diag z).2 ∈ W)
    (B : ℝ) :
    Measure.count (diag ⁻¹' box W B) =
      (↑(⌊B⌋ + 1 - -⌊B⌋).toNat : ℝ≥0∞) ^ m := by
  have eq : diag ⁻¹' box W B =
      (↑(Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-⌊B⌋) ⌊B⌋) : Set (Lattice m)) := by
    ext z
    change (diag z ∈ window (univ ×ˢ W) B) ↔ _
    simp only [window, mem_ofPred_eq, mem_prod, mem_univ, hw z, true_and,
      Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    apply forall_congr'
    intro i
    change |(z i : ℝ)| ≤ B ↔ _
    rw [abs_le, neg_le, neg_le (a := ⌊B⌋), ← Int.cast_neg, Int.le_floor, Int.le_floor]
  rw [eq, Measure.count_apply_finset, Fintype.card_piFinset]
  simp [Int.card_Icc]

scoped instance : MeasurableAdd (Point m) where
  measurable_add_const c :=
    (measurable_fst.add_const c.1).prodMk (measurable_snd.add_const c.2)
  measurable_const_add c :=
    (measurable_fst.const_add c.1).prodMk (measurable_snd.const_add c.2)

private lemma limit_aux (k : ℝ) :
    Tendsto (fun B : ℝ ↦ (2 * B + k) ^ m / (2 * B) ^ m) atTop (𝓝 1) := by
  have h : Tendsto (fun B : ℝ ↦ 1 + (k / 2) / B) atTop (𝓝 (1 + (0 : ℝ))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hp := h.pow m
  simp only [add_zero, one_pow] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hb
  rw [← div_pow]
  congr 1
  field_simp


private lemma squeeze (F : ℝ → ℝ) (C : ℝ)
    (h : ∀ᶠ B in atTop, (2 * B + (-2 * C - 1)) ^ m ≤ n * F B ∧
      n * F B ≤ (2 * B + (2 * C + 1)) ^ m) :
    Tendsto (fun B ↦ n * F B / (2 * B) ^ m) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (limit_aux (m := m) (-2 * C - 1)) (limit_aux (2 * C + 1))
  · filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with B hb hB
    exact div_le_div_of_nonneg_right hb.1 (by positivity)
  · filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with B hb hB
    exact div_le_div_of_nonneg_right hb.2 (by positivity)

private lemma realCount (S : Set (Lattice m)) :
    Measure.count.real S = (S.ncard : ℝ) := by
  rw [measureReal_def, Measure.count_apply (Set.to_countable S).measurableSet, Set.ncard_def]
  cases S.encard <;> simp

private lemma countRealBox (W : Set (Base m)) (hw : ∀ z : Lattice m, (diag z).2 ∈ W)
    (B : ℝ) (hb : 0 ≤ B) :
    Measure.count.real (diag ⁻¹' box W B) = (2 * (⌊B⌋ : ℝ) + 1) ^ m := by
  have h := Int.floor_nonneg.mpr hb
  rw [measureReal_def, countBox W hw, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ ⌊B⌋ + 1 - -⌊B⌋)]
  push_cast
  ring

private lemma finish (hn : 0 < n) (F H : ℝ → ℝ)
    (hf : Tendsto (fun B ↦ n * F B / (2 * B) ^ m) atTop (𝓝 1))
    (hh : Tendsto (fun B ↦ n * H B / (2 * B) ^ m) atTop (𝓝 1)) :
    (fun B ↦ F B - H B) =o[atTop] H := by
  have hpos : ∀ᶠ B in atTop, H B ≠ 0 := by
    filter_upwards [hh.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with B hb
    intro he
    simp [he] at hb
  rw [Asymptotics.isLittleO_iff_tendsto' (hpos.mono fun _ h e ↦ (h e).elim)]
  have h := (hf.div hh one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [div_one, sub_self] at h
  refine h.congr' ?_
  filter_upwards [hpos, eventually_gt_atTop (0 : ℝ)] with B hB hb
  dsimp
  field_simp

end
end Counting

open Counting

theorem OMA.solution : type_of% @OMA.S_mo_314397_c2.main := by
  intro m _ ν _ _ W _ hW hw E hE n hn t cover sep
  obtain ⟨R, hR⟩ := Finite.bddAbove_range
    (fun p : Fin n × Fin m ↦ |(diag (t p.1)).1 p.2|)
  let C := max R 0
  have hc : ∀ j i, |(diag (t j)).1 i| ≤ C :=
    fun j i ↦ le_trans (hR (mem_range_self (j,i))) (le_max_left _ _)
  have hC : 0 ≤ C := le_max_right _ _
  apply finish (m := m) hn
  · apply squeeze _ C
    filter_upwards [eventually_ge_atTop (C + 1)] with B hb
    have h := bounds hE t cover sep hc Measure.count diag (measurable_of_countable _)
      t (fun _ ↦ rfl) B (by rw [countBox W hw]; finiteness)
    rw [countRealBox W hw _ (by linarith), countRealBox W hw (B + C) (by linarith),
      realCount] at h
    have hf := Int.floor_nonneg.mpr (show 0 ≤ B + C by linarith)
    exact ⟨le_trans (pow_le_pow_left₀ (by linarith)
      (by linarith [Int.lt_floor_add_one (B - C)]) m) h.1,
      le_trans h.2 (pow_le_pow_left₀ (by positivity)
        (by linarith [Int.floor_le (B + C)]) m)⟩
  · apply squeeze _ C
    filter_upwards [eventually_ge_atTop (C + 1)] with B hb
    have h := bounds hE t cover sep hc (volume.prod ν) (AddMonoidHom.id (Point m))
      measurable_id (fun j ↦ diag (t j)) (fun _ ↦ rfl) B (by
        change (volume.prod ν) (box W (B + C)) ≠ ⊤
        rw [volBox ν W hW]
        finiteness)
    change (volume.prod ν).real (box W (B - C)) ≤ n * (volume.prod ν).real (window E B) ∧
      n * (volume.prod ν).real (window E B) ≤ (volume.prod ν).real (box W (B + C)) at h
    have hv (D : ℝ) (hd : 0 ≤ D) : (volume.prod ν).real (box W D) = (2 * D) ^ m := by
      rw [measureReal_def, volBox ν W hW, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    rw [hv _ (by linarith), hv (B + C) (by linarith)] at h
    exact ⟨le_trans (pow_le_pow_left₀ (by linarith) (by linarith) m) h.1,
      le_trans h.2 (pow_le_pow_left₀ (by linarith) (by linarith) m)⟩

