import OMAStatements.S_mo_471673_c2

open OMA.S_mo_471673_c2 Set Metric

private theorem finiteCover {X : Type} [TopologicalSpace X] [CompactSpace X]
    {g : X → Plane} (hg : Continuous g) {r : ℝ} (hr : 0 < r) :
    (feasible g r univ).Nonempty := by
  classical
  obtain ⟨s, hs⟩ := (isCompact_range hg).elim_finite_subcover
    (fun z : Plane => ball z r) (fun _ => isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z, mem_ball_self hr⟩)
  refine ⟨Fintype.card s, fun j => ((Fintype.equivFin s).symm j).val, ?_⟩
  intro x _
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hs (mem_range_self x))
  obtain ⟨h, hd⟩ := mem_iUnion.mp hz
  refine ⟨Fintype.equivFin s ⟨z, h⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using (mem_ball.mp hd).le

private theorem closedHit {Y : Type} [TopologicalSpace Y] {k : ℕ}
    {p : Y → Plane} {c : Y → Fin k → Plane} (hp : Continuous p)
    (hc : ∀ j, Continuous fun y => c y j) (r : ℝ) :
    IsClosed {y | ∃ j, dist (p y) (c y j) ≤ r} := by
  simp only [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun j => isClosed_le (hp.dist (hc j)) continuous_const

private theorem extendCover {X : Type} [TopologicalSpace X] [CompactSpace X]
    {g : X → Plane} (hg : Continuous g) {r : ℝ} (hr : 0 < r)
    {u : ℕ → X} (hu : DenseRange u) {k : ℕ}
    (h : ∀ m : ℕ, k ∈ feasible g r (u '' Iio m)) :
    k ∈ feasible g r univ := by
  classical
  obtain ⟨R, hR⟩ := (isCompact_range hg).isBounded.subset_closedBall (0 : Plane)
  let B := closedBall (0 : Plane) (r + R)
  have hb : g (u 0) ∈ B :=
    closedBall_subset_closedBall (le_add_of_nonneg_left hr.le) (hR (mem_range_self _))
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := Fin k → B
  let A : ℕ → Set T := fun i => {c | ∃ j, dist (g (u i)) (c j).val ≤ r}
  have ha (i : ℕ) : IsClosed (A i) :=
    closedHit (p := fun _ : T => g (u i)) (c := fun c j => (c j).val)
      continuous_const (fun j => continuous_subtype_val.comp (continuous_apply j)) r
  let F : ℕ → Set T := fun m => ⋂ i < m, A i
  have hf (m : ℕ) : IsClosed (F m) := isClosed_iInter fun i => isClosed_iInter fun _ => ha i
  have hn (m : ℕ) : (F m).Nonempty := by
    obtain ⟨c, hc⟩ := h m
    let d : T := fun j => if e : c j ∈ B then ⟨c j, e⟩ else ⟨g (u 0), hb⟩
    refine ⟨d, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    obtain ⟨j, hj⟩ := hc _ ⟨i, hi, rfl⟩
    have he : c j ∈ B := mem_closedBall.mpr <|
      (dist_triangle _ (g (u i)) _).trans (add_le_add ((dist_comm (c j) (g (u i))).le.trans hj)
        (mem_closedBall.mp (hR (mem_range_self _))))
    exact ⟨j, by simpa only [d, dif_pos he] using hj⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun m z hz => mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
      mem_iInter.mp (mem_iInter.mp hz i) (Nat.lt_succ_of_lt hi)) hn (hf 0).isCompact hf
  refine ⟨fun j => (c j).val, fun x _ => ?_⟩
  exact hu.induction_on (p := fun y => ∃ j, dist (g y) (c j).val ≤ r) x
    (closedHit (c := fun _ j => (c j).val) hg (fun _ => continuous_const) r)
    fun i => mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hc (i+1)) i) (Nat.lt_succ_self i)

private theorem formula {X : Type} [TopologicalSpace X] [CompactSpace X]
    {g : X → Plane} (hg : Continuous g) {r : ℝ} (hr : 0 < r)
    {u : ℕ → X} (hu : DenseRange u) :
    let p := prefixCount g r u
    let N := sSup (range p)
    IsLeast (feasible g r univ) N ∧ ∃ M : ℕ, ∀ m ≥ M, p m = N := by
  let p := prefixCount g r u
  let N := sSup (range p)
  have restrict {k : ℕ} (hk : k ∈ feasible g r univ) (m : ℕ) :
      k ∈ feasible g r (u '' Iio m) := by
    obtain ⟨c, hc⟩ := hk
    exact ⟨c, fun x _ => hc x trivial⟩
  obtain ⟨K, hK⟩ := finiteCover hg hr
  have opt (m : ℕ) : p m ∈ feasible g r (u '' Iio m) :=
    Nat.sInf_mem ⟨K, restrict hK m⟩
  have bound {k : ℕ} (hk : k ∈ feasible g r univ) : k ∈ upperBounds (range p) := by
    rintro _ ⟨m, rfl⟩
    exact Nat.sInf_le (restrict hk m)
  have bdd : BddAbove (range p) := ⟨K, bound hK⟩
  have mono : Monotone p := by
    intro m n hmn
    obtain ⟨c, hc⟩ := opt n
    apply Nat.sInf_le
    exact ⟨c, fun x hx => hc x (image_mono (Iio_subset_Iio hmn) hx)⟩
  obtain ⟨M, hM⟩ := Nat.sSup_mem (range_nonempty p) bdd
  have stable (m : ℕ) (hm : M ≤ m) : p m = N :=
    le_antisymm (le_csSup bdd (mem_range_self m)) (hM.ge.trans (mono hm))
  refine ⟨⟨extendCover hg hr hu ?_, fun k hk => csSup_le (range_nonempty p) (bound hk)⟩,
    M, stable⟩
  intro m
  have h := opt (max M m)
  rw [stable _ (le_max_left _ _)] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x hx => hc x (image_mono (Iio_subset_Iio (le_max_right M m)) hx)⟩

theorem OMA.solution : type_of% @OMA.S_mo_471673_c2.main := by
  intro a b r f _ hf hr u hu
  apply formula (g := fun x : Icc a b => !₂[(x : ℝ), f x]) _ hr hu
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun x : Icc a b => ![(x : ℝ), f x]) ?_
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val
  · exact hf
