import OMAStatements.S_mo_119255_c2

open OMA.S_mo_119255_c2 QuotientGroup

namespace PartnerProof

variable {G H K : Type} [Group G] [Group H] [Group K]

lemma kerAfter (p : G →* H) (j : H →* K) (hj : Function.Injective j) :
    (j.comp p).ker = p.ker := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
  exact ⟨fun h => hj (h.trans (map_one j).symm), fun h => by rw [h, map_one]⟩

lemma restrictKer (f : G →* G) : f.ker = f.rangeRestrict.ker := by
  ext x
  exact ⟨fun h => Subtype.ext (MonoidHom.mem_ker.mp h),
    fun h => congrArg Subtype.val (MonoidHom.mem_ker.mp h)⟩

lemma sameQuotient (f : G →* G) (p : G →* H) (hp : Function.Surjective p)
    (h : f.ker = p.ker) : Nonempty (f.range ≃* H) := by
  have he : ∀ (N : Subgroup G) [N.Normal], N = p.ker → Nonempty ((G ⧸ N) ≃* H) := by
    intro N _ hn
    subst N
    exact ⟨quotientKerEquivOfSurjective p hp⟩
  obtain ⟨e⟩ := he f.ker h
  exact ⟨(quotientKerEquivRange f).symm.trans e⟩

lemma characterize : Partners G H ↔
    ∃ f : G →* G, Admissible f ∧ Nonempty (H ≃* f.range) := by
  constructor
  · rintro ⟨hne, ⟨p, hp⟩, ⟨q, hq⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩
    let f := j.comp p
    have hk : f.ker = p.ker := kerAfter p j hj
    obtain ⟨e⟩ := sameQuotient f p hp hk
    refine ⟨f, ⟨⟨j.comp i, hj.comp hi, ?_⟩, ⟨q.comp p, hq.comp hp, ?_⟩, ?_⟩, ⟨e.symm⟩⟩
    · rintro y ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := hp (i x)
      exact ⟨z, congrArg j hz⟩
    · rw [hk]
      intro x hx
      change q (p x) = 1
      rw [MonoidHom.mem_ker.mp hx, map_one]
    · intro t ht heq
      obtain ⟨d⟩ := sameQuotient f t ht heq
      exact hne.false (d.symm.trans e)
  · rintro ⟨f, ⟨⟨i, hi, hsub⟩, ⟨p, hp, hk⟩, hne⟩, ⟨e⟩⟩
    let d := e.trans (quotientKerEquivRange f).symm
    let a := i.codRestrict f.range (fun x => hsub ⟨x, rfl⟩)
    have ha : Function.Injective a := fun _ _ h => hi (congrArg Subtype.val h)
    refine ⟨⟨?_⟩, ⟨e.symm.toMonoidHom.comp f.rangeRestrict,
      e.symm.surjective.comp f.rangeRestrict_surjective⟩,
      ⟨(lift f.ker p hk).comp d.toMonoidHom,
        (lift_surjective_of_surjective f.ker p hp hk).comp d.surjective⟩,
      ⟨e.symm.toMonoidHom.comp a, e.symm.injective.comp ha⟩,
      ⟨f.range.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective⟩⟩
    intro b
    let c := e.symm.trans b.symm
    apply hne (c.toMonoidHom.comp f.rangeRestrict)
      (c.surjective.comp f.rangeRestrict_surjective)
    rw [kerAfter _ _ c.injective]
    exact restrictKer f

lemma compareRanges (f g : G →* G) : Nonempty (f.range ≃* g.range) ↔
    ∃ t : G →* G, t.ker = f.ker ∧ t.range = g.range := by
  constructor
  · rintro ⟨e⟩
    let j := g.range.subtype.comp e.toMonoidHom
    have hj : Function.Injective j := Subtype.val_injective.comp e.injective
    refine ⟨j.comp f.rangeRestrict, ?_, ?_⟩
    · rw [kerAfter _ _ hj]
      exact (restrictKer f).symm
    · ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact (e (f.rangeRestrict x)).property
      · intro hy
        obtain ⟨x, hx⟩ := (e.surjective.comp f.rangeRestrict_surjective) ⟨y, hy⟩
        exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨t, hk, hr⟩
    obtain ⟨e⟩ := sameQuotient f t.rangeRestrict t.rangeRestrict_surjective
      (hk.symm.trans (restrictKer t))
    exact ⟨e.trans (MulEquiv.subgroupCongr hr)⟩

end PartnerProof

theorem OMA.solution : type_of% @OMA.S_mo_119255_c2.main := by
  intro G inst
  exact ⟨fun H _ => PartnerProof.characterize, PartnerProof.compareRanges⟩
