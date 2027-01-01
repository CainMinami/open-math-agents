import OMAReductions.R_mo_125540_c2_R1

-- Credit: @sashaMSU
-- Credit: @charlesbreeze for the cofinal union proof.
-- Credit: @PythonProgrammer77 for the reduction, @romius for the statement.
-- Source: https://mathoverflow.net/questions/125540
-- Original proof: https://github.com/lefttosolve2/open-math-agents/pull/426416

open Set Cardinal

-- No single cone has cofinal preimage. The preimages of the image-indexed
-- cones cover S, so cofinality gives the lower bound on the size of the image.
theorem OMA.solution : OMA.R_mo_125540_c2_R1.H2 := by
  intro X p U I _ _ _ f self miss avoid
  obtain ⟨S, hs, ho⟩ := Ordinal.exists_ord_cof_eq I
  have size : #S = Order.cof I := by simpa using congrArg Ordinal.card ho
  let g : S → X := fun i => f i
  let E := range g
  have hp : p ∉ E := by rintro ⟨i,h⟩; exact miss i h
  have large : ℵ₀ < #E := by
    by_contra! h
    obtain ⟨i,hi⟩ := avoid E (le_aleph0_iff_set_countable.mp h) hp
    obtain ⟨j,hj,hij⟩ := hs i
    exact hi j hij (f j) ⟨⟨j,hj⟩,rfl⟩ (self _)
  have esc (x : X) (h : x ≠ p) :=
    avoid {x} (countable_singleton x) (by simpa using h.symm)
  have eq : #E = Order.cof I := by
    refine le_antisymm ((mk_range_le (f := g)).trans size.le) ?_
    by_contra! h
    have cov : IsCofinal (⋃ x : E, f ⁻¹' U x.val) :=
      hs.mono fun j hj => mem_iUnion.mpr ⟨⟨f j, ⟨⟨j,hj⟩,rfl⟩⟩, self (f j)⟩
    obtain ⟨x,hx⟩ := isCofinal_of_isCofinal_iUnion cov h
    obtain ⟨i,hi⟩ := esc x (fun e => hp (e ▸ x.property))
    obtain ⟨j,hj,hij⟩ := hx i
    exact hi j hij x.val rfl hj
  refine ⟨E,hp,large,⟨large.le,by rw [eq, Order.cof_ord_cof]⟩,?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := esc t ht
  obtain ⟨j,hj,hij⟩ := hs i
  have sub : E ∩ U t ⊆ g '' Iio (⟨j,hj⟩ : S) := by
    rintro _ ⟨⟨k,rfl⟩,hk⟩
    exact ⟨k, show k.val < j from lt_of_not_ge fun h => hi k.val (hij.trans h) t rfl hk, rfl⟩
  rw [eq, ← size]
  exact ((mk_le_mk_of_subset sub).trans mk_image_le).trans_lt (mk_Iio_lt (⟨j,hj⟩ : S) (by rw [size,ho]))
