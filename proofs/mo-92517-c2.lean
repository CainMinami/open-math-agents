import OMAStatements.S_mo_92517_c2

open Set Filter OMA.S_mo_92517_c2

namespace WallmanProof

variable {X : Type} [TopologicalSpace X]

private theorem extendFamily (F : Set (Set X)) (hF : centeredClosed X F) :
    ∃ p : Wallman X, F ⊆ p.val := by
  have hchain : ∀ c ⊆ {D | centeredClosed X D},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ D ∈ {D | centeredClosed X D}, ∀ E ∈ c, E ⊆ D := by
    intro c hc hd hn
    obtain ⟨D, hD⟩ := hn
    refine ⟨⋃₀ c, ?_, fun E hE => subset_sUnion_of_mem hE⟩
    refine ⟨mem_sUnion.mpr ⟨D, hD, (hc hD).1⟩, ?_, ?_⟩
    · intro A hA
      obtain ⟨E, hE, ha⟩ := mem_sUnion.mp hA
      exact (hc hE).2.1 A ha
    · intro A hA B hB
      obtain ⟨E, hE, ha⟩ := mem_sUnion.mp hA
      obtain ⟨L, hL, hb⟩ := mem_sUnion.mp hB
      obtain ⟨M, hM, he, hl⟩ := hd.directedOn E hE L hL
      exact mem_sUnion.mpr ⟨M, hM, (hc hM).2.2 A (he ha) B (hl hb)⟩
  obtain ⟨M, hsub, hmax⟩ := zorn_subset_nonempty _ hchain F hF
  exact ⟨⟨M, hmax⟩, hsub⟩

/-- Extend the family of closed sets seen by the ultrafilter to a Wallman point. -/
private theorem limitPoint {I : Type} (u : Ultrafilter I) (f : I → Wallman X) :
    ∃ p : Wallman X, ∀ U : Set (Wallman X), IsOpen U → p ∈ U →
      ∀ᶠ i in (u : Filter I), f i ∈ U := by
  let F : Set (Set X) := {A | ∀ᶠ i in (u : Filter I), A ∈ (f i).val}
  have hF : centeredClosed X F := by
    refine ⟨Eventually.of_forall fun i => (f i).property.1.1, ?_, ?_⟩
    · intro A hA
      obtain ⟨i, hi⟩ := (show ∀ᶠ i in (u : Filter I), A ∈ (f i).val from hA).exists
      exact (f i).property.1.2.1 A hi
    · intro A hA B hB
      exact Eventually.mono (Eventually.and hA hB) fun i hi =>
        (f i).property.1.2.2 A hi.1 B hi.2
  obtain ⟨p, hp⟩ := extendFamily F hF
  refine ⟨p, ?_⟩
  intro U hU
  change TopologicalSpace.GenerateOpen {V | ∃ A : Set X, IsClosed A ∧
    V = {q : Wallman X | A ∉ q.val}} U at hU
  induction hU with
  | basic V h =>
    obtain ⟨A, _, rfl⟩ := h
    intro hA
    have hn : {i | A ∈ (f i).val} ∉ u := fun h => hA (hp h)
    exact Ultrafilter.compl_mem_iff_notMem.mpr hn
  | univ => exact fun _ => Eventually.of_forall fun _ => mem_univ _
  | inter V W _ _ hv hw => exact fun h => (hv h.1).and (hw h.2)
  | sUnion C _ ih =>
    intro h
    obtain ⟨V, hV, hv⟩ := mem_sUnion.mp h
    exact (ih V hV hv).mono fun _ hi => mem_sUnion.mpr ⟨V, hV, hi⟩

private theorem propertyCore :
    commonNeighborProperty (coreGraph (nonSepGraph (Wallman X))) := by
  classical
  intro S hS hfin
  choose g hg using hfin
  let u := Ultrafilter.of (atTop : Filter (Finset S))
  obtain ⟨p, hp⟩ := limitPoint u (fun t => (g t).val)
  have hclose (x : S) : ¬ SeparatedNhds ({x.val.val} : Set (Wallman X)) {p} := by
    rintro ⟨U, V, hU, hV, hx, hy, hd⟩
    have he : ∀ᶠ t in (u : Filter (Finset S)), x ∈ t :=
      ((eventually_ge_atTop ({x} : Finset S)).mono fun t ht =>
        ht (Finset.mem_singleton_self x)).filter_mono (Ultrafilter.of_le _)
    obtain ⟨t, ht, hv⟩ := (he.and (hp V hV (hy rfl))).exists
    rcases hg t x ht with heq | hadj
    · exact Set.disjoint_left.mp hd (hx (by exact (congrArg Subtype.val heq).symm)) hv
    · exact hadj.2 ⟨U, V, hU, hV, hx, singleton_subset_iff.mpr hv, hd⟩
  have hcore : ∃ w, (nonSepGraph (Wallman X)).Adj p w := by
    obtain ⟨v, hv⟩ := hS
    by_cases e : v.val = p
    · rw [← e]
      exact v.property
    · exact ⟨v.val, ⟨Ne.symm e, fun hs => hclose ⟨v, hv⟩ hs.symm⟩⟩
  refine ⟨⟨p, hcore⟩, fun x => ?_⟩
  by_cases e : x.val.val = p
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr ⟨e, hclose x⟩

private theorem excluded : ¬ commonNeighborProperty exampleGraph := by
  intro h
  have hfin : ∀ t : Finset (univ : Set (ℕ × Bool)), ∃ y : ℕ × Bool,
      ∀ x ∈ t, x.val = y ∨ exampleGraph.Adj x.val y := by
    intro t
    obtain ⟨n, hn⟩ := (t.image fun x => x.val.1).exists_nat_subset_range
    refine ⟨(n, false), fun x hx => Or.inr ?_⟩
    exact ne_of_lt (Finset.mem_range.mp (hn (Finset.mem_image_of_mem _ hx)))
  obtain ⟨⟨n, b⟩, hy⟩ := h univ univ_nonempty hfin
  rcases hy ⟨(n, !b), mem_univ _⟩ with he | ha
  · have hb : (!b) = b := congrArg Prod.snd he
    cases b <;> contradiction
  · exact ha rfl

end WallmanProof

theorem OMA.solution : type_of% @OMA.S_mo_92517_c2.main := by
  refine ⟨fun Y _ _ _ => WallmanProof.propertyCore, ?_, WallmanProof.excluded⟩
  intro v
  exact ⟨(v.1 + 1, false), Nat.ne_of_lt (Nat.lt_succ_self _)⟩
