import OMAStatements.S_mo_395373_c2

open Set Filter Topology OMA.S_mo_395373_c2

namespace TreeCategory
variable {X Y A : Type} [MetricSpace X] [MetricSpace Y]

/- Give each point to the first open set containing it, then take interiors.
Every nonempty open test set meets a first member, hence meets its piece. -/
private theorem refineOpen (U : A → Set X) (ho : ∀ a, IsOpen (U a))
    (hd : Dense (⋃ a, U a)) :
    ∃ V : A → Set X, (∀ a, IsOpen (V a)) ∧ Dense (⋃ a, V a) ∧
      (∀ a, V a ⊆ U a) ∧ (∀ x a b, x ∈ V a → x ∈ V b → a = b) := by
  let V := fun a => interior {x | x ∈ U a ∧ ∀ b, WellOrderingRel b a → x ∉ U b}
  refine ⟨V, fun _ => isOpen_interior, ?_, fun _ _ hx => (interior_subset hx).1, ?_⟩
  · rw [dense_iff_inter_open]
    intro W hw hn
    let S := {a | (W ∩ U a).Nonempty}
    have hs : S.Nonempty := by
      obtain ⟨x, hx, hx'⟩ := dense_iff_inter_open.mp hd W hw hn
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx'
      exact ⟨a, x, hx, ha⟩
    have wf : WellFounded (@WellOrderingRel A) := IsWellFounded.wf
    obtain ⟨a, ha, hmin⟩ := wf.has_min S hs
    obtain ⟨x, hx, hu⟩ := ha
    refine ⟨x, hx, mem_iUnion.mpr ⟨a, ?_⟩⟩
    apply interior_maximal _ (hw.inter (ho a)) (show x ∈ W ∩ U a from ⟨hx, hu⟩)
    exact fun y hy => ⟨hy.2, fun b hb h => hmin b ⟨y, hy.1, h⟩ hb⟩
  · intro x a b ha hb
    rcases trichotomous (r := WellOrderingRel) a b with h | h | h
    · exact ((interior_subset hb).2 a h (interior_subset ha).1).elim
    · exact h
    · exact ((interior_subset ha).2 b h (interior_subset hb).1).elim

private structure Level (G : A → Set X) where
  piece : A → Set X
  op : ∀ a, IsOpen (piece a)
  dense : Dense (⋃ a, piece a)
  sub : ∀ a, piece a ⊆ G a
  uniq : ∀ x a b, x ∈ piece a → x ∈ piece b → a = b

private theorem forward (f : X → Y) (ht : TreeContinuous f) :
    IsMeagre {x | ¬ ContinuousAt f x} := by
  classical
  obtain ⟨A, r, R, G, ho, hd, hc, hf⟩ := ht
  let root : Level G := {
    piece := fun a => G a ∩ { _x : X | a = r }
    op := by
      intro a
      by_cases h : a = r <;> simp [h, ho]
    dense := hd.mono (fun x hx => mem_iUnion.mpr ⟨r, hx, rfl⟩)
    sub := fun _ => inter_subset_left
    uniq := fun _ _ _ ha hb => Eq.trans ha.2 (Eq.symm hb.2) }
  have step (L : Level G) : ∃ M : Level G,
      ∀ x a b, x ∈ L.piece a → x ∈ M.piece b → R a b := by
    let U := fun b => G b ∩ ⋃ a, ⋃ (_ : R a b), L.piece a
    have op : ∀ b, IsOpen (U b) := fun b =>
      (ho b).inter (isOpen_iUnion fun a => isOpen_iUnion fun _ => L.op a)
    have den : Dense (⋃ b, U b) := by
      rw [dense_iff_inter_open]
      intro W hw hn
      obtain ⟨x, hx, hx'⟩ := dense_iff_inter_open.mp L.dense W hw hn
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx'
      obtain ⟨y, ⟨hy, hp⟩, hy'⟩ := mem_closure_iff.mp (hc a (L.sub a ha))
        (W ∩ L.piece a) (hw.inter (L.op a)) ⟨hx, ha⟩
      obtain ⟨b, hb⟩ := mem_iUnion.mp hy'
      obtain ⟨hab, hg⟩ := mem_iUnion.mp hb
      exact ⟨y, hy, mem_iUnion.mpr ⟨b, hg, mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨hab, hp⟩⟩⟩⟩
    obtain ⟨V, vo, vd, vs, vu⟩ := refineOpen U op den
    refine ⟨⟨V, vo, vd, fun b x hx => (vs b hx).1, vu⟩, ?_⟩
    intro x a b ha hb
    obtain ⟨c, h⟩ := mem_iUnion.mp (vs b hb).2
    obtain ⟨hcb, hxc⟩ := mem_iUnion.mp h
    exact (L.uniq x c a hxc ha) ▸ hcb
  choose nextLevel hn using step
  let L : ℕ → Level G := Nat.rec root (fun _ l => nextLevel l)
  let D := fun n => ⋃ a, (L n).piece a
  apply mem_residual_iff.mpr
  refine ⟨range D, ?_, ?_, countable_range D, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact isOpen_iUnion (L n).op
  · rintro _ ⟨n, rfl⟩
    exact (L n).dense
  intro x hx
  have hp (n : ℕ) : ∃ a, x ∈ (L n).piece a :=
    mem_iUnion.mp (mem_sInter.mp hx (D n) ⟨n, rfl⟩)
  choose p h using hp
  have h0 : p 0 = r := (h 0).2
  have hr : ∀ n, R (p n) (p (n+1)) := fun n => hn (L n) x _ _ (h n) (h (n+1))
  exact fun hbad => hbad (tendsto_nhds_iff_seq_tendsto.mpr
    (hf p h0 hr x fun n => subset_closure ((L n).sub _ (h n))))

private theorem backward (f : X → Y) (hm : IsMeagre {x | ¬ ContinuousAt f x}) :
    TreeContinuous f := by
  classical
  obtain ⟨S, ho, hd, hc, hs⟩ := mem_residual_iff.mp hm
  obtain ⟨D, hD⟩ := (hc.insert univ).exists_eq_range (insert_nonempty _ _)
  have hmem (n : ℕ) : D n ∈ insert univ S := by
    rw [hD]
    exact mem_range_self n
  have hop (n : ℕ) : IsOpen (D n) := by
    rcases hmem n with h | h
    · rw [h]; exact isOpen_univ
    · exact ho _ h
  have hden (n : ℕ) : Dense (D n) := by
    rcases hmem n with h | h
    · rw [h]; exact dense_univ
    · exact hd _ h
  let A := ℕ × {s : Set X // IsOpen s}
  let G := fun a : A => a.2.val
  let R := fun a b : A => b.1 = a.1 + 1 ∧ closure (G b) ⊆ G a ∩ D a.1
  refine ⟨A, (0, ⟨univ, isOpen_univ⟩), R, G, fun a => a.2.property, dense_univ, ?_, ?_⟩
  · intro a x hx
    apply mem_closure_iff.mpr
    intro W hw hwx
    obtain ⟨y, ⟨hy, ha⟩, hy'⟩ := dense_iff_inter_open.mp (hden a.1)
      (W ∩ G a) (hw.inter a.2.property) ⟨x, hwx, hx⟩
    obtain ⟨t, ht, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset
      ((a.2.property.inter (hop a.1)).mem_nhds (show y ∈ G a ∩ D a.1 from ⟨ha, hy'⟩))
    let b : A := (a.1 + 1, ⟨interior t, isOpen_interior⟩)
    have hab : R a b := ⟨rfl, (closure_minimal interior_subset hclosed).trans hsub⟩
    exact ⟨y, hy, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hab, mem_interior_iff_mem_nhds.mpr ht⟩⟩⟩
  · intro p hr hp x hx
    have level (n : ℕ) : (p n).1 = n := by
      induction n with
      | zero => rw [hr]
      | succ n ih => exact (hp n).1.trans (congrArg Nat.succ ih)
    have hall : x ∈ ⋂₀ S := by
      apply mem_sInter.mpr
      intro s h
      have h' : s ∈ insert univ S := mem_insert_of_mem _ h
      rw [hD] at h'
      obtain ⟨n, rfl⟩ := h'
      have hn := ((hp n).2 (hx (n+1))).2
      rwa [level n] at hn
    have hcont : ContinuousAt f x := Classical.byContradiction (hs hall)
    exact tendsto_nhds_iff_seq_tendsto.mp hcont

end TreeCategory

theorem OMA.solution : type_of% @OMA.S_mo_395373_c2.main := by
  intro X Y _ _ f
  exact ⟨TreeCategory.forward f, TreeCategory.backward f⟩

