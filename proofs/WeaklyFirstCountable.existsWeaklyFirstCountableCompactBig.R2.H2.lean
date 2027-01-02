import OMAReductions.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R2

/-!
# Free sequences in subsets with compact countable closures

The open-cover argument follows the idea of David R. MacIver and Codex,
Topology by Example, `compact_of_no_free` (Apache-2.0):
https://topologybyexample.com/lean/Theorems/OrdinalContractionCompact.html
Here the entire recursion takes place in the ambient space.
-/

open Set Cardinal

private theorem selectAlongOrder {I A : Type} [LinearOrder I] [WellFoundedLT I]
    (P : ∀ i : I, (Iio i → A) → A → Prop)
    (step : ∀ i g, ∃ a, P i g a) :
    ∃ f : I → A, ∀ i, P i (fun j => f j.val) (f i) := by
  choose pick hpick using step
  let F (i : I) (rec : ∀ j : I, j < i → A) := pick i fun j => rec j.val j.property
  let f : I → A := wellFounded_lt.fix (C := fun _ => A) F
  refine ⟨f, fun i => ?_⟩
  have heq : f i = pick i (fun j => f j.val) := WellFounded.fix_eq wellFounded_lt F i
  rw [heq]
  exact hpick _ _

private theorem countablePredecessors (i : (Cardinal.aleph.{0} 1).ord.ToType) :
    (Iio i).Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  apply Cardinal.lt_aleph_one_iff.mp
  simpa using Cardinal.mk_Iio_lt i (by simp)

private theorem countablyCompactOfClosures {X : Type} [TopologicalSpace X] {S : Set X}
    (h : ∀ C : Set X, C ⊆ S → C.Countable → IsCompact (closure C) ∧ closure C ⊆ S) :
    IsCountablyCompact S := by
  apply IsCountablyCompact.of_seq_clusterPt
  intro x hx
  obtain ⟨hc, hs⟩ := h (x '' {n | x n ∈ S}) (by rintro _ ⟨n, hn, rfl⟩; exact hn)
    ((to_countable _).image _)
  obtain ⟨a, ha, hax⟩ := hc.isCountablyCompact.seq_clusterPt x
    (hx.mono fun n hn => subset_closure ⟨n, hn, rfl⟩)
  exact ⟨a, hs ha, hax⟩

theorem OMA.solution :
    OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R2.H2 := by
  classical
  intro X _ _ S hS hn
  rw [isCompact_iff_finite_subcover] at hn
  push Not at hn
  obtain ⟨ι, U, hopen, hcover, hbad⟩ := hn
  have hcc := countablyCompactOfClosures hS
  have avoid (b : Set ι) (hb : b.Countable) : ∃ x : S, x.val ∉ ⋃ k ∈ b, U k := by
    by_contra! hall
    obtain ⟨t, _, ht, hsub⟩ := hcc.elim_finite_subcover_image hb
      (fun k _ => hopen k) (fun x hx => hall ⟨x, hx⟩)
    apply hbad ht.toFinset
    simpa only [ht.mem_toFinset] using hsub
  let I := (Cardinal.aleph.{0} 1).ord.ToType
  -- A stage remembers its point and a finite cover of the closure of all earlier points.
  let P (i : I) (g : Iio i → S × Finset ι) (a : S × Finset ι) : Prop :=
    closure (range fun j => (g j).1.val) ⊆ ⋃ k ∈ a.2, U k ∧
    a.1.val ∉ ⋃ k ∈ a.2, U k ∧
    ∀ j, a.1.val ∉ ⋃ k ∈ (g j).2, U k
  have step (i : I) (g : Iio i → S × Finset ι) : ∃ a, P i g a := by
    have : Countable (Iio i) := (countablePredecessors i).to_subtype
    let y : Iio i → X := fun j => (g j).1.val
    have hy : range y ⊆ S := by
      rintro _ ⟨j, rfl⟩
      exact (g j).1.property
    obtain ⟨hc, hs⟩ := hS (range y) hy (countable_range _)
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hopen (hs.trans hcover)
    let b : Set ι := (t : Set ι) ∪ ⋃ j, ((g j).2 : Set ι)
    have hb : b.Countable :=
      t.finite_toSet.countable.union (countable_iUnion fun j => (g j).2.finite_toSet.countable)
    obtain ⟨x, hx⟩ := avoid b hb
    refine ⟨(x, t), ht, ?_, ?_⟩
    · exact fun h => hx (biUnion_subset_biUnion_left subset_union_left h)
    · exact fun j h => hx (biUnion_subset_biUnion_left
        (subset_union_of_subset_right (subset_iUnion _ j) _) h)
  obtain ⟨f, hf⟩ := selectAlongOrder P step
  let x : I → X := fun i => (f i).1.val
  refine ⟨x, fun i => (f i).1.property, ?_⟩
  intro i
  let V := ⋃ k ∈ (f i).2, U k
  have hleft : closure (x '' Iio i) ⊆ V := by
    rw [image_eq_range]
    exact (hf i).1
  have hright : x '' Ici i ⊆ Vᶜ := by
    rintro _ ⟨j, hj, rfl⟩
    rcases (mem_Ici.mp hj).eq_or_lt with rfl | hij
    · exact (hf i).2.1
    · exact (hf j).2.2 ⟨i, hij⟩
  have hv : IsOpen V := isOpen_biUnion fun k _ => hopen k
  rintro ⟨z, hz, hz'⟩
  exact closure_minimal hright hv.isClosed_compl hz' (hleft hz)

