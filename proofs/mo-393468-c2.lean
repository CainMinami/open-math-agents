import OMAStatements.S_mo_393468_c2

open Finset

private theorem countPrefixes {K : Type} [DecidableEq K] {d : ℕ}
    (S : Finset (Fin d → K)) (B : Fin d → ℕ)
    (T : Fin d → (Fin d → K) → Finset K)
    (mem : ∀ i, ∀ x ∈ S, x i ∈ T i x)
    (bound : ∀ i, ∀ x ∈ S, (T i x).card ≤ B i)
    (stable : ∀ i x y, (∀ j < i, x j = y j) → T i x = T i y) :
    S.card ≤ ∏ i, B i := by
  classical
  let rank (s : Finset K) (a : K) (ha : a ∈ s) : ℕ :=
    (Fintype.equivFin ↥s ⟨a, ha⟩).val
  have unique (s t : Finset K) (a b : K) (ha : a ∈ s) (hb : b ∈ t)
      (hst : s = t) (he : rank s a ha = rank t b hb) : a = b := by
    subst t
    exact congrArg Subtype.val ((Fintype.equivFin ↥s).injective (Fin.ext he))
  let code (x : ↥S) (i : Fin d) : Fin (B i) :=
    ⟨rank (T i x.val) (x.val i) (mem i x.val x.property), by
      apply lt_of_lt_of_le (Fintype.equivFin ↥(T i x.val)
        ⟨x.val i, mem i x.val x.property⟩).isLt
      rw [Fintype.card_coe]
      exact bound i x.val x.property⟩
  have inj : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      exact unique _ _ _ _ (mem i x.val x.property) (mem i y.val y.property)
        (stable i x.val y.val ih) (congrArg Fin.val (congrFun h i))
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective code inj

theorem OMA.solution : type_of% @OMA.S_mo_393468_c2.main := by
  intro K inst dec d A Q I D S h
  classical
  let T (i : Fin d) (x : Fin d → K) :=
    (S.filter (fun y => ∀ j < i, y j = x j)).image (fun y => y i)
  apply countPrefixes S (fun i => if i ∈ I then min (A i).card (D i) else (A i).card) T
  · intro i x hx
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, fun _ _ => rfl⟩, rfl⟩
  · intro i x hx
    have ha : (T i x).card ≤ (A i).card := by
      apply card_le_card
      intro a ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
      exact Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hy).1).1 i
    split
    · rename_i hi
      refine le_min ha ?_
      obtain ⟨q, hq, p, hp, hd, he⟩ := h i hi x hx
      have sub : T i x ⊆ p.roots.toFinset := by
        intro a ha
        obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
        obtain ⟨hs, hpre⟩ := mem_filter.mp hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact (he y hpre).symm.trans ((mem_filter.mp hs).2 q hq)
      exact (card_le_card sub).trans (p.roots.toFinset_card_le.trans
        ((Polynomial.card_roots' p).trans hd))
    · exact ha
  · intro i x y hxy
    have eq : (fun z : Fin d → K => ∀ j < i, z j = x j) =
        (fun z : Fin d → K => ∀ j < i, z j = y j) := by
      funext z
      exact propext ⟨fun h j hj => (h j hj).trans (hxy j hj),
        fun h j hj => (h j hj).trans (hxy j hj).symm⟩
    unfold T
    simp only [eq]
