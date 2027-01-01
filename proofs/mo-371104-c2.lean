import OMAStatements.S_mo_371104_c2

open OMA.S_mo_371104_c2 Set

theorem OMA.solution : type_of% @OMA.S_mo_371104_c2.main := by
  intro X _ _ _ F hF f g
  let e := toWeakSpace ℝ X
  let T : WeakSpace ℝ X → (X →L[ℝ] ℝ) → ℝ := fun x l => l (e.symm x)
  have hT : Continuous T := WeakBilin.coeFn_continuous (topDualPairing ℝ X).flip
  have below : g ≤ f := by
    intro x
    apply sSup_le
    rintro a ⟨D, U, hx, hb⟩
    exact hb (e.symm x) fun l hl => (hx l hl).2
  have lower : LowerSemicontinuous g := by
    apply lowerSemicontinuous_iff_isOpen_preimage.mpr
    intro a
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change a < sSup (levels F (e.symm x)) at hx
    obtain ⟨b, ⟨D, U, hxU, hb⟩, hab⟩ := lt_sSup_iff.mp hx
    have ho := (isOpen_set_pi D.finite_toSet (s := U) fun l hl => (hxU l hl).1).preimage hT
    refine Filter.mem_of_superset (ho.mem_nhds (x := x) (fun l hl => (hxU l hl).2)) ?_
    intro z hz
    change a < sSup (levels F (e.symm z))
    exact hab.trans_le (le_sSup ⟨D, U, fun l hl => ⟨(hxU l hl).1, hz l hl⟩, hb⟩)
  have maximal : ∀ h : WeakSpace ℝ X → EReal, LowerSemicontinuous h → h ≤ f → h ≤ g := by
    intro h hh hf x
    by_contra! hlt
    obtain ⟨a, hga, ha⟩ := exists_between hlt
    apply hga.not_ge
    obtain ⟨V, hV, heq⟩ := (isOpen_induced_iff (f := T)).mp (hh.isOpen_preimage a)
    have hx : x ∈ T ⁻¹' V := by rw [heq]; exact ha
    obtain ⟨D, U, hxU, hsub⟩ := isOpen_pi_iff.mp hV (T x) hx
    change a ≤ sSup (levels F (e.symm x))
    refine le_sSup ⟨D, U, hxU, ?_⟩
    intro y hy
    have hyV : e y ∈ T ⁻¹' V := hsub (show T (e y) ∈ (D : Set _).pi U from hy)
    rw [heq] at hyV
    exact le_trans (show a ≤ h (e y) from le_of_lt hyV) (hf (e y))
  refine ⟨⟨⟨lower, below⟩, fun h hh => maximal h hh.1 hh.2⟩, ?_⟩
  intro hc
  refine le_antisymm below (maximal f ?_ le_rfl)
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  have heq : f ⁻¹' Iic a = e '' (F ⁻¹' Iic a) := by
    exact (e.toEquiv.image_eq_preimage_symm (F ⁻¹' Iic a)).symm
  have cv : Convex ℝ (F ⁻¹' Iic a) := hc a
  rw [heq, ← closure_eq_iff_isClosed]
  exact (cv.toWeakSpace_closure ℝ).symm.trans
    (congrArg (fun s : Set X => e '' s) (hF.isClosed_preimage a).closure_eq)
