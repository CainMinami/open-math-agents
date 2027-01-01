import OMAStatements.S_mo_210671_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_210671_c2

theorem OMA.solution : type_of% @OMA.S_mo_210671_c2.main := by
  classical
  intro Ω _ μ _ G T f ν _ hG hT hp ht hi hw hF hν x
  have step (n : ℕ) : arrival G (n+1) = arrival G n + G n :=
    Finset.sum_range_succ G n
  have hm (n : ℕ) : Measurable (arrival G n) := by
    induction n with
    | zero => simp [arrival]; exact measurable_const
    | succ n ih => rw [step]; exact ih.add (hG n)
  have law (n : ℕ) : μ.map (arrival G n) = powers (volume.withDensity f) n := by
    induction n with
    | zero =>
      have hz : arrival G 0 = fun _ => 0 := by ext; simp [arrival]
      rw [hz, Measure.map_const, measure_univ, one_smul, powers]
    | succ n ih =>
      have hind : IndepFun (arrival G n) (G n) μ := hi.indepFun_sum_range_succ hG n
      rw [step, hind.map_add_eq_map_conv_map (hm n) (hG n), ih, hF, powers]
  let E (n : ℕ) := {ω | arrival G n ω ≤ T ω ∧
    T ω < arrival G (n+1) ω ∧ arrival G (n+1) ω ≤ x}
  have me (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_le (hm n) hT).inter ((measurableSet_lt hT (hm _)).inter
      (measurableSet_le (hm _) measurable_const))
  have mono : ∀ᵐ ω ∂μ, Monotone (fun n => arrival G n ω) := by
    filter_upwards [ae_all_iff.mpr hp] with ω h
    apply monotone_nat_of_le_succ
    intro n
    simp only [step, Pi.add_apply]
    exact le_add_of_nonneg_right (h n).le
  have hd : Pairwise (fun i j => AEDisjoint μ (E i) (E j)) := by
    intro i j hij
    change μ (E i ∩ E j) = 0
    have h : ∀ᵐ ω ∂μ, ω ∉ E i ∩ E j := by
      filter_upwards [mono] with ω hmω
      rintro ⟨a, b⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact a.2.1.not_ge ((hmω hlt).trans b.1)
      · exact b.2.1.not_ge ((hmω hgt).trans a.1)
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using h
  trans μ (⋃ n, E n)
  · apply measure_congr
    filter_upwards [ht, mono] with ω h0 hmono
    apply propext
    change (∃ k, T ω < arrival G (k+1) ω ∧ arrival G (k+1) ω ≤ x) ↔ ω ∈ ⋃ n, E n
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk, hx⟩
      have ex : ∃ n, T ω < arrival G (n+1) ω := ⟨k, hk⟩
      refine ⟨Nat.find ex, ?_, Nat.find_spec ex,
        (hmono (Nat.succ_le_succ (Nat.find_min' ex hk))).trans hx⟩
      cases hn : Nat.find ex with
      | zero => simpa [arrival] using h0
      | succ n => exact le_of_not_gt (Nat.find_min ex (show n < Nat.find ex by omega))
    · rintro ⟨k, _, hk, hx⟩
      exact ⟨k, hk, hx⟩
  rw [measure_iUnion₀ hd (fun i => (me i).nullMeasurableSet)]
  apply tsum_congr
  intro n
  have hind : IndepFun (arrival G n) (G n) μ := hi.indepFun_sum_range_succ hG n
  have hw' : IndepFun T (fun ω => (arrival G n ω, G n ω)) μ := by
    let b := fun g : ℕ → ℝ => ((∑ j ∈ Finset.range n, g j), g n)
    have hb : Measurable b := by unfold b; fun_prop
    simpa only [Function.comp_def, id_eq, b, arrival, Finset.sum_apply] using
      hw.comp measurable_id hb
  have mp := (hm n).prodMk (hG n)
  rw [← hν, ← law n, ← hF n, ← hind.map_prod_eq_prod_map_map
    (hm n).aemeasurable (hG n).aemeasurable,
    ← hw'.map_prod_eq_prod_map_map hT.aemeasurable mp.aemeasurable,
    Measure.map_apply (hT.prodMk mp) (by
      have hs : Measurable (fun p : ℝ × ℝ × ℝ => p.2.1 + p.2.2) := by fun_prop
      exact (measurableSet_le measurable_snd.fst measurable_fst).inter
        ((measurableSet_lt measurable_fst hs).inter
          (measurableSet_le hs measurable_const)))]
  unfold E
  rw [step]
  rfl
