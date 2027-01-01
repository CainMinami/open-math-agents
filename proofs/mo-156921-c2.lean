import OMAStatements.S_mo_156921_c2

open MeasureTheory OMA.S_mo_156921_c2

private theorem pullDisjoint {B C I : Type} (f : B → C) {D : I → Set C}
    (hd : Pairwise (Function.onFun Disjoint D)) :
    Pairwise (Function.onFun Disjoint (fun i => f ⁻¹' D i)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hd h) hi hj

theorem OMA.solution : type_of% @OMA.S_mo_156921_c2.main := by
  classical
  intro Ω A B mΩ mA mB μ hp X Y hX hY
  unfold packing entropy
  apply le_antisymm
  · refine iSup_le fun C => iSup_le fun m => iSup_le fun f => iSup_le fun hf =>
      iSup_le fun hi => iSup_le fun n => iSup_le fun D => iSup_le fun hm => iSup_le fun hd => ?_
    exact le_iSup_of_le n (le_iSup_of_le (fun i => f ⁻¹' D i)
      (le_iSup_of_le (fun i => hf (hm i)) (le_iSup_of_le (pullDisjoint f hd)
        (le_iSup_of_le (fun i => hi _ (hm i)) le_rfl))))
  refine iSup_le fun n => iSup_le fun D => iSup_le fun hm => iSup_le fun hd =>
    iSup_le fun hb => ?_
  let f : B → Set (Fin n) := fun y => {i | y ∈ D i}
  have one (y : B) (i : Fin n) (hy : y ∈ D i) : f y = {i} := by
    ext j
    change y ∈ D j ↔ j = i
    exact ⟨fun hj => by_contra fun h => Set.disjoint_left.mp (hd h) hj hy,
      fun h => h.symm ▸ hy⟩
  have small (T : Set (Set (Fin n))) (ht : ∅ ∉ T) :
      MeasurableSet (f ⁻¹' T) ∧ balanced μ X (Y ⁻¹' (f ⁻¹' T)) := by
    let I := {i : Fin n // ({i} : Set (Fin n)) ∈ T}
    have eq : f ⁻¹' T = ⋃ i : I, D i.val := by
      ext y
      rw [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hy
        obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr (show f y ≠ ∅ from
          fun e => ht (e ▸ hy))
        exact ⟨⟨i, (one y i hi) ▸ hy⟩, hi⟩
      · rintro ⟨i, hi⟩
        rw [one y i.val hi]
        exact i.property
    rw [eq, Set.preimage_iUnion]
    refine ⟨MeasurableSet.iUnion fun i => hm _, ?_⟩
    intro S hs
    have dis : Pairwise (Function.onFun Disjoint (fun i : I => Y ⁻¹' D i.val)) :=
      pullDisjoint Y (D := fun i : I => D i.val) (fun _ _ h => hd (Subtype.val_injective.ne h))
    rw [Set.inter_iUnion, measure_iUnion (fun i j h =>
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right (dis h))
      (fun i => (hX hs).inter (hY (hm i.val))), measure_iUnion dis (fun i => hY (hm i.val)),
      tsum_fintype, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hb i.val S hs
  have allT (T : Set (Set (Fin n))) :
      MeasurableSet (f ⁻¹' T) ∧ balanced μ X (Y ⁻¹' (f ⁻¹' T)) := by
    by_cases ht : ∅ ∈ T
    · obtain ⟨hm', hb'⟩ := small Tᶜ (by simpa using ht)
      generalize he : f ⁻¹' Tᶜ = U at hm' hb'
      have e : f ⁻¹' T = Uᶜ := by rw [← he, Set.preimage_compl, compl_compl]
      rw [e, Set.preimage_compl]
      refine ⟨hm'.compl, ?_⟩
      intro S hs
      let V := X ⁻¹' S
      let E := Y ⁻¹' U
      have eq : V ∩ Eᶜ = V \ (V ∩ E) := by ext; simp
      change μ (V ∩ Eᶜ) = μ V * μ Eᶜ
      rw [eq, measure_sdiff Set.inter_subset_left ((hX hs).inter (hY hm')).nullMeasurableSet
        (measure_ne_top _ _), measure_compl (hY hm') (measure_ne_top _ _),
        measure_univ, ENNReal.mul_sub (fun _ _ => measure_ne_top _ _), mul_one]
      exact congrArg (fun t => μ V - t) (hb' S hs)
    exact small T ht
  let : MeasurableSpace (Set (Fin n)) := ⊤
  have hf : Measurable f := fun T _ => (allT T).1
  have hi : independent μ X (f ∘ Y) := fun T _ => (allT T).2
  let G : Fin n → Set (Set (Fin n)) := fun i => {{i}}
  have hg : ∀ i, MeasurableSet (G i) := fun _ => trivial
  have dg : Pairwise (Function.onFun Disjoint G) := by
    intro i j hij
    change Disjoint (G i) (G j)
    simp [G, hij]
  refine le_iSup_of_le (Set (Fin n)) (le_iSup_of_le (⊤ : MeasurableSpace (Set (Fin n)))
    (le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hi (le_iSup_of_le n
      (le_iSup_of_le G (le_iSup_of_le hg (le_iSup_of_le dg ?_))))))))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext w
  change Y w ∈ D i ↔ f (Y w) = {i}
  exact ⟨one _ _, fun e => show i ∈ f (Y w) by rw [e]; simp⟩
