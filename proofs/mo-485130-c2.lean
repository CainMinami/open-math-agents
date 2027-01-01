import OMAStatements.S_mo_485130_c2

open OMA.S_mo_485130_c2

theorem OMA.solution : type_of% @OMA.S_mo_485130_c2.main := by
  intro A _ _ _ _ _ _ _ _ r E p
  let d := coboundary E p
  constructor
  · intro x
    change (∀ f, f ∈ LinearMap.ker d → x f = 0) ↔ x ∈ LinearMap.range d.dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  · intro f
    change (∀ y, y ∈ LinearMap.ker d.dualMap → y f = 0) ↔ f ∈ LinearMap.range d
    rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range]
    exact Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _
