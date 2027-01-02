import OMAStatements.S_mo_89658_c2

open OMA.S_mo_89658_c2

private theorem binary (a : ZMod 2) : a ≠ 0 → a = 1 := by
  revert a
  decide

theorem OMA.solution : type_of% @OMA.S_mo_89658_c2.main := by
  intro m n N
  let supp := fun x : Fin n → ZMod 2 => Finset.univ.filter (fun j => x j ≠ 0)
  have nz (x : Fin n → ZMod 2) : x ≠ 0 ↔ (supp x).Nonempty := by
    simp [supp, Finset.Nonempty, funext_iff]
  have kernel (x : Fin n → ZMod 2) :
      (checkMatrix N).mulVec x = 0 ↔ ∀ i, Even (N i ∩ supp x).card := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    have row : (checkMatrix N).mulVec x i = ((N i ∩ supp x).card : ZMod 2) := by
      change (∑ j, checkMatrix N i j * x j) = _
      have h : N i ∩ supp x = Finset.univ.filter (fun j => j ∈ N i ∧ x j ≠ 0) := by
        ext j
        simp [supp]
      rw [h, ← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : x j = 0
      · simp [checkMatrix, hj]
      · simp [checkMatrix, binary _ hj]
    rw [row, Pi.zero_apply, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  have eq : weights N = sizes N := by
    ext d
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨supp x, (nz x).mp hx, (kernel x).mp hk, rfl⟩
    · rintro ⟨S, hs, he, rfl⟩
      let x : Fin n → ZMod 2 := fun j => if j ∈ S then 1 else 0
      have h : supp x = S := by
        ext j
        simp [supp, x]
      refine ⟨x, (nz x).mpr ?_, (kernel x).mpr ?_, congrArg Finset.card h⟩
      · rwa [h]
      · rwa [h]
  exact ⟨eq, fun d => by rw [eq]⟩
