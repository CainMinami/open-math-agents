import OMAReductions.R_mo_125540_c2_R1

-- Credit: @sashaMSU
-- A cofinal subsequence of initial ordinal type need not be injective.
-- Its image still has full size: the escape indices for its points are cofinal.

open Set Cardinal

theorem OMA.solution : OMA.R_mo_125540_c2_R1.H2 := by
  intro X p U I _ _ _ f self miss avoid
  obtain ⟨S, cofinal, ordS⟩ := Ordinal.exists_ord_cof_eq I
  have size : #S = Order.cof I := by
    simpa using congrArg Ordinal.card ordS
  let E := f '' S
  have hp : p ∉ E := by
    rintro ⟨i, _, hi⟩
    exact miss i hi
  have large : ℵ₀ < #E := by
    by_contra! h
    obtain ⟨i, hi⟩ := avoid E (countable_coe_iff.mp (mk_le_aleph0_iff.mp h)) hp
    obtain ⟨j, hj, hij⟩ := cofinal i
    exact hi j hij (f j) ⟨j, hj, rfl⟩ (self _)
  have escape (x : X) (hx : x ≠ p) : ∃ i, ∀ j, i ≤ j → f j ∉ U x := by
    obtain ⟨i, h⟩ := avoid {x} (countable_singleton x) (by simp [Ne.symm hx])
    exact ⟨i, fun j hij => h j hij x rfl⟩
  have sizeE : #E = Order.cof I := by
    refine le_antisymm (mk_image_le.trans size.le) ?_
    choose b hb using fun x : E => escape x.val (by
      intro e
      exact hp (e ▸ x.property))
    have hb' : IsCofinal (range b) := by
      intro i
      obtain ⟨j, hj, hij⟩ := cofinal i
      let x : E := ⟨f j, j, hj, rfl⟩
      exact ⟨b x, mem_range_self x, hij.trans (le_of_not_ge fun h => hb x j h (self _))⟩
    exact (Order.cof_le hb').trans mk_range_le
  refine ⟨E, hp, large, ⟨large.le, by rw [sizeE, Order.cof_ord_cof]⟩, ?_⟩
  intro t ht
  obtain ⟨i, hi⟩ := escape t ht
  obtain ⟨j, hj, hij⟩ := cofinal i
  let z : S := ⟨j, hj⟩
  let g : S → X := fun u => f u.val
  have sub : E ∩ U t ⊆ g '' Iio z := by
    rintro _ ⟨⟨k, hk, rfl⟩, hkt⟩
    exact ⟨⟨k, hk⟩, show k < j from lt_of_not_ge fun h => hi k (hij.trans h) hkt, rfl⟩
  refine (mk_le_mk_of_subset sub).trans_lt (mk_image_le.trans_lt ?_)
  rw [sizeE]
  have lt := Ordinal.typein_lt_type (@LT.lt S _) z
  exact Cardinal.lt_ord.mp (lt.trans_eq ordS)
