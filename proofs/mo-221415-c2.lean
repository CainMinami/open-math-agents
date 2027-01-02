import OMAStatements.S_mo_221415_c2

open OMA.S_mo_221415_c2 Set TopologicalSpace

private lemma fullMem (f : Curve) (p : Mesh) (n : ℕ) :
    polygon f.val p n ∈ sums f.val 0 1 :=
  ⟨p, n, (p.val 0).property.1, (p.val n).property.2, rfl⟩

private lemma nonemptySums (f : Curve) : (sums f.val 0 1).Nonempty :=
  ⟨_, fullMem f ⟨fun _ => 0, monotone_const⟩ 0⟩

private lemma chordEq (r : ℝ) : chordBall r = arclength ⁻¹' Iio r := by
  ext f
  change _ ↔ arclength f < r
  constructor
  · rintro ⟨K, hK, h⟩
    have hk : 0 ≤ K := by
      simpa using (dist_nonneg.trans (h 0 1 (by norm_num)))
    refine lt_of_le_of_lt (csSup_le (nonemptySums f) ?_) hK
    rintro _ ⟨p, n, _, _, rfl⟩
    calc
      polygon f.val p n ≤ ∑ i ∈ Finset.range n,
          K * ((p.val (i+1)).val - (p.val i).val) :=
        Finset.sum_le_sum fun i _ => h _ _ (p.property (Nat.le_succ i))
      _ = K * ((p.val n).val - (p.val 0).val) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => (p.val j).val)]
      _ ≤ K := mul_le_of_le_one_right hk
        (sub_le_self _ (p.val 0).property.1 |>.trans (p.val n).property.2)
  · intro hf
    refine ⟨arclength f, hf, ?_⟩
    intro a b hab
    change _ ≤ lengthOf f.val * _
    rw [← f.property.2.2 a b hab]
    apply le_csSup
    · exact f.property.2.1.mono fun x hx => by
        obtain ⟨p, n, _, _, rfl⟩ := hx
        exact fullMem f p n
    · let p : Mesh := ⟨fun i => if i = 0 then a else b, by
        intro i j hij
        dsimp
        split_ifs <;> first | exact le_rfl | exact hab | omega⟩
      exact ⟨p, 1, le_rfl, le_rfl, by simp [polygon, p]⟩

private lemma upperOpen (r : ℝ) : IsOpen (arclength ⁻¹' Ioi r) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro f hf
  obtain ⟨_, ⟨p, n, _, _, rfl⟩, hp⟩ := exists_lt_of_lt_csSup (nonemptySums f) hf
  have hc : Continuous (fun g : Curve => polygon g.val p n) := by
    unfold polygon
    apply continuous_finsetSum
    intro i _
    exact ((continuous_eval_const _).comp continuous_subtype_val).dist
      ((continuous_eval_const _).comp continuous_subtype_val)
  refine ⟨_, ?_, isOpen_Ioi.preimage hc, hp⟩
  intro g hg
  exact lt_of_lt_of_le hg (le_csSup g.property.2.1 (fullMem g p n))

private lemma viaRays {X : Type} [TopologicalSpace X] (f : X → ℝ)
    (lo : ∀ r, IsOpen (f ⁻¹' Ioi r)) (hi : ∀ r, IsOpen (f ⁻¹' Iio r)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.mpr
  exact ⟨fun r hr => (lo r).mem_nhds hr, fun r hr => (hi r).mem_nhds hr⟩

theorem OMA.solution : type_of% @OMA.S_mo_221415_c2.main := by
  refine ⟨⟨by unfold chordTopology; exact inf_le_left, ?_⟩, ?_⟩
  · refine @viaRays Curve chordTopology arclength ?_ ?_
    · intro r
      exact TopologicalSpace.le_def.mp (show chordTopology ≤ uniformTopology
        from by unfold chordTopology; exact inf_le_left) _ (upperOpen r)
    · intro r
      rw [← chordEq]
      exact TopologicalSpace.le_def.mp (show chordTopology ≤ generateFrom (range chordBall)
        from by unfold chordTopology; exact inf_le_right) _ (@isOpen_generateFrom_of_mem Curve (range chordBall) (chordBall r) ⟨r, rfl⟩)
  · rintro τ ⟨ht, hc⟩
    refine le_inf ht (@le_generateFrom Curve τ (range chordBall) ?_)
    rintro _ ⟨r, rfl⟩
    rw [chordEq]
    exact isOpen_Iio.preimage hc
