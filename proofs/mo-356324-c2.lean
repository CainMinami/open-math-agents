import OMAStatements.S_mo_356324_c2

open OMA.S_mo_356324_c2

theorem OMA.solution : type_of% @OMA.S_mo_356324_c2.main := by
  intro p hp K hK alg fin ord π hπ _ hunit q _ χ hχ
  dsimp only
  have factor (x : Kˣ) : χ π ^ (ord x).toAdd = χ x := by
    have hu : (ord (x / π ^ (ord x).toAdd)).toAdd = 0 := by
      rw [map_div, map_zpow, div_eq_one.mpr (show ord x = ord π ^ (ord x).toAdd by
        apply Multiplicative.toAdd.injective
        simp [hπ])]
      rfl
    have he := hχ _ ((hunit _).mp hu)
    rw [map_div, map_zpow, div_eq_one] at he
    exact he.symm
  have negParam (a : DualTorus) :
      parameter χ (fun x => -(ord x).toAdd) a ↔ a = (χ π)⁻¹ := by
    constructor
    · intro h
      have e := h π
      simp only [hπ, zpow_neg, zpow_one] at e
      exact inv_eq_iff_eq_inv.mp e
    · rintro rfl x
      rw [zpow_neg, inv_zpow, inv_inv, factor]
  have posParam (a : DualTorus) :
      parameter χ (fun x => (ord x).toAdd) a ↔ a = χ π := by
    constructor
    · intro h
      simpa only [hπ, zpow_one] using h π
    · rintro rfl
      exact factor
  refine ⟨negParam, posParam, ?_⟩
  intro a b ha hb s
  rw [(negParam a).mp ha, (posParam b).mp hb]
  simp [localL, dualId]
