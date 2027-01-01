import OMAStatements.S_mo_222905_c2

section
open MeasureTheory OMA.S_mo_222905_c2
open scoped BigOperators
open Classical

private theorem excess {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → ℕ} {p : ℝ} (h : geometric μ W p) (k : ℕ) :
    Integrable (fun ω => ((W ω - k : ℕ) : ℝ)) μ ∧
    (∫ ω, ((W ω - k : ℕ) : ℝ) ∂μ) = (1 - p) ^ k / p := by
  obtain ⟨hp, _, hw, hi, law⟩ := h
  induction k with
  | zero =>
    simp only [Nat.sub_zero, pow_zero]
    refine ⟨hi, ?_⟩
    have a := law (fun n => (n : ℝ)) (by simp) hi
    simp only [Nat.cast_sub (hw _), Nat.cast_one, integral_sub hi (integrable_const (1 : ℝ)),
      integral_const, probReal_univ, one_smul] at a
    apply (eq_div_iff hp.ne').2
    linarith
  | succ k ih =>
    constructor
    · have eq : (fun ω => ((W ω - (k+1) : ℕ) : ℝ)) =
          (fun ω => max ((W ω : ℝ) - ((k+1 : ℕ) : ℝ)) 0) := by
        funext ω
        rcases le_total (k+1) (W ω) with hle | hle
        · rw [Nat.cast_sub hle, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hle))]
        · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero,
            max_eq_right (sub_nonpos.mpr (by exact_mod_cast hle))]
      rw [eq]
      exact (hi.sub (integrable_const _)).sup (integrable_const _)
    · have a := law (fun n => ((n - k : ℕ) : ℝ)) (by simp) ih.1
      simp only [Nat.sub_sub, Nat.add_comm 1 k, ih.2] at a
      rw [a, pow_succ]
      ring

private theorem intMin {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset I) (hs : s.Nonempty) (f : I → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => s.inf' hs (fun i => f i ω)) μ := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    have ia := hf a (by simp)
    by_cases h : s.Nonempty
    · simp only [Finset.inf'_insert h]
      exact ia.inf (ih h (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp h, ia]

private theorem splitCost {I : Type} [DecidableEq I] (A B : Finset I) (f : I → ℝ) :
    ∑ i ∈ A, f i = (∑ i ∈ A \ B, f i) + ∑ i ∈ A ∩ B, f i := by
  have h : Disjoint (A \ B) (A ∩ B) := by
    simp [Finset.disjoint_left]; grind
  rw [← Finset.sum_union h]
  congr 1
  ext i
  simp
  tauto

theorem OMA.solution : type_of% @OMA.S_mo_222905_c2.main := by
  intro V Ω _ _ μ _ G x y W p hw P hP k budget
  let S := paths G x y
  have hs : S.Nonempty := ⟨P, hP⟩
  let w := fun e ω => (W e ω : ℝ)
  let r := fun e ω => ((W e ω - k e : ℕ) : ℝ)
  let cost := fun (Q : Finset (Sym2 V)) ω => ∑ e ∈ Q, w e ω
  let avg := fun (Q : Finset (Sym2 V)) => ∑ e ∈ Q, 1 / p e
  let best := fun ω => S.inf' hs (fun Q => cost Q ω)
  have law : ∀ Q ∈ S, ∀ e ∈ Q, geometric μ (W e) (p e) := by
    intro Q hQ e he
    obtain ⟨a, _, rfl⟩ := (Finset.mem_filter.mp hQ).2
    exact hw e (a.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have iw : ∀ Q ∈ S, ∀ e ∈ Q, Integrable (w e) μ :=
    fun Q hQ e he => (law Q hQ e he).2.2.2.1
  have ic : ∀ Q ∈ S, Integrable (cost Q) μ :=
    fun Q hQ => integrable_finsetSum _ (iw Q hQ)
  have ib : Integrable best μ := intMin S hs cost ic
  have mean : ∀ Q ∈ S, (∫ ω, cost Q ω ∂μ) = avg Q := by
    intro Q hQ
    unfold cost avg
    rw [integral_finsetSum Q (iw Q hQ)]
    exact Finset.sum_congr rfl fun e he => by
      simpa [w] using (excess (law Q hQ e he) 0).2
  change 0 ≤ S.inf' hs avg - (∫ ω, best ω ∂μ) ∧
    S.inf' hs avg - (∫ ω, best ω ∂μ) ≤ _
  constructor
  · apply sub_nonneg.mpr
    apply Finset.le_inf'
    intro Q hQ
    rw [← mean Q hQ]
    exact integral_mono ib (ic Q hQ) fun ω => Finset.inf'_le _ hQ
  have ir : ∀ e ∈ P, Integrable (r e) μ :=
    fun e he => (excess (law P hP e he) (k e)).1
  have cmp : ∀ ω, cost P ω - best ω ≤ ∑ e ∈ P, r e ω := by
    intro ω
    obtain ⟨Q, hQ, eq⟩ := Finset.exists_mem_eq_inf' hs (fun Q => cost Q ω)
    change cost P ω - S.inf' hs (fun Q => cost Q ω) ≤ _
    rw [eq]
    have b : (∑ e ∈ P \ Q, (k e : ℝ)) ≤ ∑ e ∈ Q \ P, w e ω := by
      calc
        _ ≤ ((Q \ P).card : ℝ) := by exact_mod_cast budget Q hQ
        _ = ∑ _e ∈ Q \ P, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun e he => by
          unfold w
          exact_mod_cast (law Q hQ e (Finset.mem_sdiff.mp he).1).2.2.1 ω
    have a : (∑ e ∈ P \ Q, w e ω) ≤
        (∑ e ∈ P \ Q, (k e : ℝ)) + ∑ e ∈ P, r e ω := by
      calc
        _ ≤ ∑ e ∈ P \ Q, ((k e : ℝ) + r e ω) := by
          apply Finset.sum_le_sum
          intro e _
          unfold w r
          exact_mod_cast (show W e ω ≤ k e + (W e ω - k e) by omega)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
            Finset.sdiff_subset (fun e _ _ => by unfold r; positivity))
    unfold cost
    rw [splitCost P Q, splitCost Q P, Finset.inter_comm Q P]
    linarith
  have u := integral_mono ((ic P hP).sub ib) (integrable_finsetSum P ir) cmp
  rw [show (cost P - best) = (fun ω => cost P ω - best ω) from rfl, integral_sub (ic P hP) ib, mean P hP, integral_finsetSum P ir] at u
  exact (sub_le_sub (Finset.inf'_le avg hP) le_rfl).trans (u.trans_eq
    (Finset.sum_congr rfl fun e he => (excess (law P hP e he) (k e)).2))

end
