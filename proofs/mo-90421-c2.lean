import OMAStatements.S_mo_90421_c2

open CategoryTheory OMA.S_mo_90421_c2

theorem OMA.solution : type_of% @OMA.S_mo_90421_c2.main := by
  intro J inst A T F
  constructor
  · intro transfer
    let H : Set (Set A × A) := {q | ∀ X : J ⥤ Type, F (T.sets X) →
      q.1 ⊆ T.sets X → q.2 ∈ T.sets X}
    refine ⟨H, fun X good p a rule sub => rule X good sub, ?_⟩
    intro C iC D model
    suffices F (T.global D.flip) by exact this
    classical
    · let s := T.global D.flip
      have witness : ∀ b : {a // a ∉ s}, ∃ X : J ⥤ Type,
          F (T.sets X) ∧ s ⊆ T.sets X ∧ b.val ∉ T.sets X := by
        intro b
        by_contra h
        apply b.property
        apply model s b.val _ (Set.Subset.refl s)
        intro X hx hs
        exact Classical.byContradiction fun hn => h ⟨X, hx, hs, hn⟩
      choose X hx hs hn using witness
      let E := Discrete.functor X
      have eq : T.global E.flip = s := by
        ext a
        rw [T.detects]
        exact ⟨fun h => Classical.byContradiction fun ha =>
          hn ⟨a, ha⟩ (h ⟨⟨a, ha⟩⟩), fun h c => hs c.as h⟩
      rw [← show T.global E.flip = T.global D.flip from eq]
      exact transfer _ E (fun c => hx c.as)
  · rintro ⟨H, localH, globalH⟩ C iC D h
    apply globalH C D
    intro p a rule sub
    apply (T.detects D a).mpr
    intro c
    apply localH (D.obj c) (h c) p a rule
    exact fun b hb => (T.detects D b).mp (sub hb) c
