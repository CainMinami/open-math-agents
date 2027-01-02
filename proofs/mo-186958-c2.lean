import OMAStatements.S_mo_186958_c2
open OMA.S_mo_186958_c2

theorem OMA.solution : type_of% @OMA.S_mo_186958_c2.main := by
  classical
  intro n w _ hp r
  let a := lastCell w r (hp r)
  refine ⟨?_, Fintype.card_subtype_le _⟩
  let D := Σ t : Standard w, ↥(Finset.Ioi (t.val a).castSucc)
  let insert : D → Almost w a := fun ⟨t, p⟩ =>
    ⟨(p.val, fun x => p.val.succAbove (t.val x)),
      (Fin.strictMono_succAbove p.val).injective.comp t.property.1,
      (Fin.strictMono_succAbove p.val).comp t.property.2,
      fun x => Fin.succAbove_ne _ _,
      (Fin.succAbove_lt_iff_castSucc_lt _ _).mpr (Finset.mem_Ioi.mp p.property)⟩
  have hinj : Function.Injective insert := by
    rintro ⟨t, ⟨p, hp'⟩⟩ ⟨u, ⟨q, hq⟩⟩ h
    have e : p = q := congrArg (fun z => z.val.1) h
    subst q
    have et : t = u := by
      apply Subtype.ext
      funext x
      apply (Fin.strictMono_succAbove p).injective
      exact congrArg (fun z : Almost w a => z.val.2 x) h
    subst u
    rfl
  have hsurj : Function.Surjective insert := by
    rintro ⟨⟨p, f⟩, hi, hm, hn, ha⟩
    change ∀ x, f x ≠ p at hn
    choose g hg using fun x => Fin.exists_succAbove_eq (hn x)
    have gi : Function.Injective g := by
      intro x y h
      apply hi
      exact (hg x).symm.trans ((congrArg p.succAbove h).trans (hg y))
    have gm : StrictMono g := by
      intro x y h
      apply (Fin.strictMono_succAbove p).lt_iff_lt.mp
      rw [hg, hg]
      exact hm h
    have hgap : p ∈ Finset.Ioi (g a).castSucc := by
      rw [Finset.mem_Ioi, ← Fin.succAbove_lt_iff_castSucc_lt, hg]
      exact ha
    refine ⟨⟨⟨g, gi, gm⟩, ⟨p, hgap⟩⟩, ?_⟩
    exact Subtype.ext (Prod.ext rfl (funext hg))
  calc
    Fintype.card (Almost w a) = Fintype.card D :=
      (Fintype.card_congr (Equiv.ofBijective insert ⟨hinj, hsurj⟩)).symm
    _ = _ := by
      unfold D
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.card_coe, Fin.card_Ioi]
      rfl
