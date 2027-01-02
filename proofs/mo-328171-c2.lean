import OMAStatements.S_mo_328171_c2

open OMA.S_mo_328171_c2

theorem OMA.solution : type_of% @OMA.S_mo_328171_c2.main := by
  intro p hp G inst fin dec hG X A S T hX hA hS hT
  have fixed (x : G) : x ∈ fixedList X T ↔ x ∈ absCenter G := by
    simp only [fixedList, List.mem_filter, hX, true_and, List.all_eq_true,
      decide_eq_true_eq]
    constructor
    · intro h a
      have ha : a ∈ Subgroup.closure {t | t ∈ T} := by rw [hT]; trivial
      induction ha using Subgroup.closure_induction with
      | mem t ht => exact h t ht
      | one => rfl
      | mul a b _ _ ia ib => change a (b x) = x; rw [ib, ia]
      | inv a _ ia =>
        apply a.injective
        exact (a.apply_symm_apply x).trans ia.symm
    · exact fun h t _ => h t
  have varMem (a : MulAut G) : a ∈ varList X A T ↔ a ∈ absCentralAut G := by
    simp only [varList, List.mem_filter, hA, true_and, List.all_eq_true,
      decide_eq_true_eq, fixed, hX, forall_const, absCentralAut, Set.mem_ofPred_eq]
  have comm (a b : MulAut G) :
      (∀ s ∈ S, a (b s) = b (a s)) ↔ a * b = b * a := by
    constructor
    · intro h
      apply MulEquiv.ext
      intro x
      have hx : x ∈ Subgroup.closure {s | s ∈ S} := by rw [hS]; trivial
      induction hx using Subgroup.closure_induction with
      | mem s hs => exact h s hs
      | one => rw [map_one, map_one]
      | mul x y _ _ ix iy => rw [map_mul, map_mul, ix, iy]
      | inv x _ ix => rw [map_inv, map_inv, ix]
    · intro h s _
      exact DFunLike.congr_fun h s
  have central (a : MulAut G) : a ∈ centralList X A S T ↔ a ∈ centVar G := by
    simp only [centralList, List.mem_filter, hA, true_and, List.all_eq_true,
      decide_eq_true_eq, varMem, comm, centVar, Set.mem_ofPred_eq]
  unfold E
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, gapGenerators, List.mem_flatMap, List.mem_map, central]
  constructor
  · rintro ⟨a, ha, x, _, rfl⟩
    exact ⟨x, a, ha, rfl⟩
  · rintro ⟨x, a, ha, rfl⟩
    exact ⟨a, ha, x, hX x, rfl⟩
