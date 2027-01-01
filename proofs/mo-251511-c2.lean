import OMAStatements.S_mo_251511_c2

open MeasureTheory ProbabilityTheory Set OMA.S_mo_251511_c2
open scoped ENNReal

private lemma top_le {m : ℕ} (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    x i ≤ x (topIndex x) :=
  (Finset.exists_max_image Finset.univ x Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ _)

private lemma gap_iff {n : ℕ} (x : Fin (n + 2) → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    d < largest x - secondLargest x ↔
      ∃ i, ∀ j, j ≠ i → x j < x i - d := by
  let y := fun j : Fin (n + 1) => x ((topIndex x).succAbove j)
  change d < x (topIndex x) - y (topIndex y) ↔ _
  constructor
  · intro h
    refine ⟨topIndex x, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact (top_le y k).trans_lt (by linarith)
  · rintro ⟨i, hi⟩
    have he : topIndex x = i := by
      by_contra h
      linarith [hi _ h, top_le x i]
    subst i
    have h := hi _ (Fin.succAbove_ne (topIndex x) (topIndex y))
    change y (topIndex y) < _ at h
    linarith

private lemma split_prob (n : ℕ) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (d : ℝ) (i : Fin (n + 2)) :
    MeasurableSet {z : Fin (n + 2) → ℝ | ∀ j, j ≠ i → logSq (z j) < logSq (z i) - d} ∧
    (Measure.pi (fun _ : Fin (n + 2) => γ))
      {z | ∀ j, j ≠ i → logSq (z j) < logSq (z i) - d} =
      ∫⁻ u, (γ {v | logSq v < logSq u - d}) ^ (n + 1) ∂γ := by
  let s := {p : ℝ × (Fin (n + 1) → ℝ) | ∀ j, logSq (p.2 j) < logSq p.1 - d}
  have hs : MeasurableSet s := by
    unfold s logSq
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i
  have hp : MeasurePreserving e (Measure.pi (fun _ => γ))
      (γ.prod (Measure.pi (fun _ => γ))) :=
    measurePreserving_piFinSuccAbove (fun _ => γ) i
  have he : {z : Fin (n + 2) → ℝ | ∀ j, j ≠ i → logSq (z j) < logSq (z i) - d} =
      e ⁻¹' s := by
    ext z
    change (∀ j, j ≠ i → logSq (z j) < logSq (z i) - d) ↔
      ∀ k, logSq (z (i.succAbove k)) < logSq (z i) - d
    constructor
    · exact fun h k => h _ (Fin.succAbove_ne i k)
    · intro h j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      exact h k
  rw [he]
  refine ⟨hp.measurable hs, ?_⟩
  rw [← Measure.map_apply hp.measurable hs, hp.map_eq, Measure.prod_apply hs]
  apply lintegral_congr
  intro u
  have hu : Prod.mk u ⁻¹' s =
      Set.univ.pi (fun _ : Fin (n + 1) => {v | logSq v < logSq u - d}) := by
    ext z
    simp [s, Set.mem_pi]
  rw [hu, Measure.pi_pi]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_251511_c2.main := by
  intro n t γ d
  split_ifs with ht
  · have hd : d < 0 := div_neg_of_neg_of_pos ht (by positivity)
    have h : {z : Fin (n + 2) → ℝ |
        largest (logSq ∘ z) - secondLargest (logSq ∘ z) ≤ d} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      have hle : secondLargest (logSq ∘ z) ≤ largest (logSq ∘ z) := by
        unfold secondLargest largest
        exact top_le (logSq ∘ z) _
      exact hd.not_ge ((sub_nonneg.mpr hle).trans hz)
    rw [h, measure_empty]
  · have hd : 0 ≤ d := div_nonneg (le_of_not_gt ht) (by positivity)
    let A := fun i : Fin (n + 2) => {z : Fin (n + 2) → ℝ |
      ∀ j, j ≠ i → logSq (z j) < logSq (z i) - d}
    have hm : ∀ i, MeasurableSet (A i) := fun i => (split_prob n γ d i).1
    have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hi hj
      linarith [hi j hij.symm, hj i hij]
    have he : {z : Fin (n + 2) → ℝ |
        largest (logSq ∘ z) - secondLargest (logSq ∘ z) ≤ d} = (⋃ i, A i)ᶜ := by
      ext z
      rw [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, ← not_lt, gap_iff _ hd]
      rfl
    rw [he, prob_compl_eq_one_sub (MeasurableSet.iUnion hm), measure_iUnion hdis hm,
      tsum_fintype]
    have hv := fun i => (split_prob n γ d i).2
    simp only [A, hv, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
