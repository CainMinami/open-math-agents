import OMAStatements.S_mo_393423_c2

open Set OMA.S_mo_393423_c2

namespace Filtration

variable {Y : Type} [TopologicalSpace Y] [T1Space Y]
  {L : Ordinal.{0}} {X : Ordinal.{0} → Set Y}

/-- A set with at most one point of each entry rank is closed. -/
private theorem thin_closed (top : X L = univ)
    (hc : ∀ i < L, IsClosed (Subtype.val ⁻¹' X i : Set (X (Order.succ i))))
    (hl : LimitStages L X) (r : Y → Ordinal.{0})
    (hr : ∀ x i, x ∈ X i ↔ r x ≤ i)
    (S : Set Y) (hs : InjOn r S) : IsClosed S := by
  have aux : ∀ i ≤ L, IsClosed (Subtype.val ⁻¹' S : Set (X i)) := by
    intro i
    induction i using Ordinal.limitRecOn with
    | zero =>
      intro _
      apply Set.Subsingleton.isClosed
      intro a ha b hb
      apply Subtype.ext
      apply hs ha hb
      exact le_antisymm (((hr _ _).mp a.property).trans bot_le)
        (((hr _ _).mp b.property).trans bot_le)
    | add_one i ih =>
      rw [← Order.succ_eq_add_one]
      intro hi
      have hil := Order.succ_le_iff.mp hi
      obtain ⟨T, ht, he⟩ := isClosed_induced_iff.mp (ih hil.le)
      let V := X (Order.succ i)
      have old : IsClosed (Subtype.val ⁻¹' (S ∩ X i) : Set V) := by
        have eq : (Subtype.val ⁻¹' (S ∩ X i) : Set V) =
            (Subtype.val ⁻¹' T : Set V) ∩ (Subtype.val ⁻¹' X i : Set V) := by
          ext x
          change (x.val ∈ S ∧ x.val ∈ X i) ↔ (x.val ∈ T ∧ x.val ∈ X i)
          by_cases hx : x.val ∈ X i
          · have e : x.val ∈ T ↔ x.val ∈ S :=
              Set.ext_iff.mp he (⟨x.val,hx⟩ : X i)
            rw [e]
          · simp [hx]
        rw [eq]
        exact (ht.preimage continuous_subtype_val).inter (hc i hil)
      have fresh : IsClosed (Subtype.val ⁻¹' (S \ X i) : Set V) := by
        have entry (x : V) (hx : x.val ∉ X i) : r x.val = Order.succ i :=
          le_antisymm ((hr _ _).mp x.property)
            (Order.succ_le_iff.mpr (lt_of_not_ge (mt (hr _ _).mpr hx)))
        apply Set.Subsingleton.isClosed
        intro a ha b hb
        exact Subtype.ext (hs ha.1 hb.1 ((entry a ha.2).trans (entry b hb.2).symm))
      have eq : S ∩ X i ∪ (S \ X i) = S := by ext; simp
      rw [← eq, preimage_union]
      exact old.union fresh
    | limit i hlim ih =>
      intro hi
      exact ((hl i hi hlim).2 S).mpr fun j hj => ih j hj (hj.le.trans hi)
  obtain ⟨T, ht, he⟩ := isClosed_induced_iff.mp (aux L le_rfl)
  have eq : T = S := by
    ext x
    exact Set.ext_iff.mp he (⟨x, by rw [top]; trivial⟩ : X L)
  exact eq ▸ ht

private theorem bounded (hL : Order.IsSuccLimit L) (hm : Monotone X)
    (top : X L = univ)
    (hc : ∀ i < L, IsClosed (Subtype.val ⁻¹' X i : Set (X (Order.succ i))))
    (hl : LimitStages L X) {K : Set Y} (hk : IsCompact K) :
    ∃ i < L, K ⊆ X i := by
  classical
  have ne (x : Y) : {i | x ∈ X i}.Nonempty := ⟨L, by simp [top]⟩
  let r (x : Y) := wellFounded_lt.min _ (ne x)
  have hr (x : Y) (i : Ordinal.{0}) : x ∈ X i ↔ r x ≤ i := by
    constructor
    · exact fun hx => wellFounded_lt.min_le (s := {j | x ∈ X j}) hx
    · exact fun hi => hm hi (wellFounded_lt.min_mem _ (ne x))
  have below (x : Y) : r x < L := by
    have hx : x ∈ X L := by simp [top]
    rw [(hl L le_rfl hL).1] at hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact lt_of_le_of_lt ((hr x i).mp hxi) hi
  -- Choose one representative of every rank attained on K.
  have pick (i : ↥(r '' K)) : ∃ x ∈ K, r x = i.val := i.property
  choose f hf he using pick
  let R := range f
  have inj : InjOn r R := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
    rw [he, he] at e
    exact congrArg f (Subtype.ext e)
  have closed (S : Set Y) (hs : S ⊆ R) : IsClosed S :=
    thin_closed top hc hl r hr S (inj.mono hs)
  have compact : IsCompact R := hk.of_isClosed_subset (closed R (Subset.rfl)) (by
    rintro _ ⟨i,rfl⟩
    exact hf i)
  have disc : IsDiscrete R := by
    refine ⟨discreteTopology_iff_forall_isOpen.mpr ?_⟩
    intro s
    apply isClosed_compl_iff.mp
    have h := closed (Subtype.val '' sᶜ) (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      h.preimage (continuous_subtype_val (p := fun x => x ∈ R))
  have fin : (r '' K).Finite := ((compact.finite disc).image r).subset (by
    intro i hi
    exact ⟨f ⟨i,hi⟩, mem_range_self _, he ⟨i,hi⟩⟩)
  by_cases h : fin.toFinset.Nonempty
  · obtain ⟨i, hi, hmax⟩ := fin.toFinset.exists_max_image id h
    obtain ⟨x, _, rfl⟩ := fin.mem_toFinset.mp hi
    exact ⟨r x, below x, fun y hy => (hr y _).mpr
      (hmax (r y) (fin.mem_toFinset.mpr (mem_image_of_mem r hy)))⟩
  · exact ⟨0, hL.bot_lt, fun y hy => False.elim
      (h ⟨r y, fin.mem_toFinset.mpr (mem_image_of_mem r hy)⟩)⟩

end Filtration

theorem OMA.solution : type_of% @OMA.S_mo_393423_c2.main := by
  intro E Y _ _ _ hY p L hL X hm top hc hl hq
  let : T1Space Y := ⟨fun y => by
    have h := hY.2 Unit (ContinuousMap.const Unit y)
    change IsClosed (range (fun _ : Unit => y)) at h
    rwa [Set.range_const] at h⟩
  intro y _ n a b _ h0 h1 hb
  obtain ⟨i, hi, sub⟩ := Filtration.bounded hL hm top (fun j hj => (hc j hj).1)
    hl (isCompact_range b.continuous)
  have hy : y ∈ X i := by
    let x : D n := ⟨0, by simp⟩
    exact sub ⟨(x,1), h1 x⟩
  obtain ⟨A,B,_,rest⟩ := hq i hi y hy n a b
    (fun x t => sub (mem_range_self _)) h0 h1 hb
  exact ⟨A,B,fun _ _ _ => mem_univ _,rest⟩
