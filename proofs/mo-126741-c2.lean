import OMAStatements.S_mo_126741_c2

open CategoryTheory OMA.S_mo_126741_c2

private theorem comparison (G : Type) [Groupoid.{0} G] (x : G) :
    Contractible (Under x) ∧ (ComponentContractible x ↔ Subsingleton (x ⟶ x)) := by
  constructor
  · refine ⟨⟨Under.mk (𝟙 x)⟩, ?_⟩
    intro a b
    refine ⟨Under.homMk (inv a.hom ≫ b.hom) (by simp), trivial, ?_⟩
    intro p _
    apply Under.UnderMorphism.ext
    apply (cancel_epi a.hom).mp
    exact (Under.w p).trans (Under.w _).symm
  · constructor
    · intro h
      obtain ⟨u, _, hu⟩ := h x x ⟨𝟙 x⟩ ⟨𝟙 x⟩
      exact ⟨fun p q => (hu p trivial).trans (hu q trivial).symm⟩
    · rintro h a b ⟨p⟩ ⟨q⟩
      refine ⟨inv p ≫ q, trivial, ?_⟩
      intro f _
      apply (cancel_epi p).mp
      apply (cancel_mono (inv q)).mp
      exact h.elim _ _

theorem OMA.solution : type_of% @OMA.S_mo_126741_c2.main := by
  refine ⟨comparison, ?_⟩
  intro K A _ _ _ _ _
  let e := identity (0 : Op K A)
  have many : Infinite (e ⟶ e) := by
    let loop : K → Homotopy e e := fun c => ⟨LinearMap.lsmul K A c, by simp [e]⟩
    apply Infinite.of_injective loop
    intro c d h
    obtain ⟨v, hv⟩ := exists_ne (0 : A)
    have eq : c • v = d • v := congrArg (fun t : Homotopy e e => t.val v) h
    exact (smul_left_injective K hv) eq
  refine ⟨⟨Function.bijective_id, Function.bijective_id⟩, ?_, (comparison _ e).1,
    many, ?_⟩
  · intro f
    constructor
    · rintro ⟨p⟩
      change Homotopy e f at p
      have hl := p.property.1
      have hh := p.property.2
      simp [e, identity, sub_eq_zero] at hl hh
      cases f
      simp_all [identity]
    · rintro rfl
      exact ⟨𝟙 _⟩
  · intro h
    have := (comparison _ e).2.mp h
    exact many.false
