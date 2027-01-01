import OMAStatements.S_mo_460685_c2

open OMA.S_mo_460685_c2

theorem OMA.solution : type_of% @OMA.S_mo_460685_c2.main := by
  classical
  intro F W _ _ m
  constructor
  · rintro ⟨a, b, matchB, ir, _, stable⟩
    let o : F → Offer m := fun f => ⟨(f, b f), by
      intro w hw
      exact (matchB f w |>.mp hw) ▸ ir w⟩
    refine ⟨Set.range o, ?_, ?_⟩
    · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ (⟨e, h⟩ | ⟨w, hw, hv, h⟩)
      · change f = g at e
        subst g
        exact lt_irrefl _ h
      · have e := ((matchB f w).mp hw).symm.trans ((matchB g w).mp hv)
        cases Option.some.inj e
        exact lt_irrefl _ h
    · rintro x hx
      by_cases h : m.firm x.val.1 x.val.2 < m.firm x.val.1 (b x.val.1)
      · exact ⟨o x.val.1, ⟨_, rfl⟩, .inl ⟨rfl, h⟩⟩
      have ne : b x.val.1 ≠ x.val.2 := by
        intro e
        exact hx ⟨x.val.1, Subtype.ext (Prod.ext rfl e)⟩
      have lt := lt_of_le_of_ne (le_of_not_gt h) (fun e => ne ((m.firm _).injective e))
      by_contra hn
      apply stable
      refine ⟨x.val.1, x.val.2, lt, ?_⟩
      intro w hw
      cases ha : a w with
      | none => exact x.property w hw
      | some g =>
        exact le_of_not_gt fun hg =>
          hn ⟨o g, ⟨_, rfl⟩, .inr ⟨w, hw, (matchB g w).mpr ha, hg⟩⟩
  · rintro ⟨K, ind, absorb⟩
    have existsB : ∀ f : F, ∃ S : Finset W, ∃ x ∈ K, x.val = (f, S) := by
      intro f
      let z : Offer m := ⟨(f, ∅), by simp⟩
      by_cases hz : z ∈ K
      · exact ⟨∅, z, hz, rfl⟩
      obtain ⟨y, hy, ⟨e, _⟩ | ⟨w, hw, _⟩⟩ := absorb z hz
      · exact ⟨y.val.2, y, hy, Prod.ext e.symm rfl⟩
      · exact absurd hw (Finset.notMem_empty w)
    choose b o ho eq using existsB
    have unique : ∀ y ∈ K, y.val.2 = b y.val.1 := by
      intro y hy
      apply (m.firm y.val.1).injective
      apply le_antisymm
      · apply le_of_not_gt
        intro h
        apply ind _ (ho y.val.1) y hy
        left
        rw [eq]
        exact ⟨rfl, h⟩
      · apply le_of_not_gt
        intro h
        apply ind y hy _ (ho y.val.1)
        left
        rw [eq]
        exact ⟨rfl, h⟩
    have disj : ∀ w f g, w ∈ b f → w ∈ b g → f = g := by
      intro w f g hf hg
      have bound : ∀ i j, w ∈ b i → w ∈ b j →
          m.worker w (some i) ≤ m.worker w (some j) := by
        intro i j hi hj
        apply le_of_not_gt
        intro h
        apply ind _ (ho j) _ (ho i)
        right
        rw [eq, eq]
        exact ⟨w, hj, hi, h⟩
      exact Option.some.inj ((m.worker w).injective
        (le_antisymm (bound f g hf hg) (bound g f hg hf)))
    let a : W → Option F := fun w =>
      if h : ∃ f, w ∈ b f then some h.choose else none
    have matchB : ∀ f w, w ∈ b f ↔ a w = some f := by
      intro f w
      dsimp [a]
      split
      next h =>
        constructor
        · exact fun hw => congrArg some (disj w _ _ h.choose_spec hw)
        · intro e
          rw [← Option.some.inj e]
          exact h.choose_spec
      next h => exact iff_of_false (fun hw => h ⟨f, hw⟩) (by simp)
    have ir : ∀ w, m.worker w none ≤ m.worker w (a w) := by
      intro w
      cases h : a w with
      | none => exact le_rfl
      | some f =>
        have prop := (o f).property
        rw [eq] at prop
        exact prop w ((matchB f w).mpr h)
    have noBlock : ¬ ∃ f S, m.firm f (b f) < m.firm f S ∧
        ∀ w ∈ S, m.worker w (a w) ≤ m.worker w (some f) := by
      rintro ⟨f, S, better, willing⟩
      let x : Offer m := ⟨(f, S), fun w hw => (ir w).trans (willing w hw)⟩
      have hx : x ∉ K := fun h => (ne_of_lt better) (congrArg (m.firm f) (unique x h).symm)
      obtain ⟨y, hy, ⟨e, h⟩ | ⟨w, hw, hv, h⟩⟩ := absorb x hx
      · change f = y.val.1 at e
        change m.firm f S < m.firm f y.val.2 at h
        rw [unique y hy, ← e] at h
        exact (not_lt_of_ge better.le) h
      · rw [unique y hy] at hv
        have le := willing w hw
        rw [(matchB _ _).mp hv] at le
        exact (not_lt_of_ge le) h
    refine ⟨a, b, matchB, ir, ?_, noBlock⟩
    intro f S sub
    apply le_of_not_gt
    intro h
    apply noBlock
    refine ⟨f, S, h, ?_⟩
    intro w hw
    rw [(matchB f w).mp (sub hw)]
