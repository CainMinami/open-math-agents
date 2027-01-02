import OMAStatements.S_mo_358623_c2

namespace OMA.S_mo_358623_c2

private theorem constant_lift :
    boson (Finsupp.single (0, 0) 1) = 0 := by
  funext p
  simp [boson, basisLift, currentCoeff, mode]

private theorem creation_lift :
    boson (Finsupp.single (0, 1) 1) ≠ 0 := by
  intro h
  have e := congrFun h (1 : Fock)
  norm_num [boson, basisLift, currentCoeff, mode] at e
  change MvPolynomial.X (1 : ℕ+) = (0 : Fock) at e
  exact MvPolynomial.X_ne_zero _ e

private theorem unit_comp (b : Diff) :
    composeRight b (Finsupp.single (0, 0) 1) = b := by
  simp only [composeRight, Finsupp.linearCombination_single, one_smul]
  induction b using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy]
  | single v c =>
    rw [Finsupp.linearCombination_single]
    have h : basisComp (0, 0) v = Finsupp.single v 1 := by
      unfold basisComp
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr
        rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hr) : 0 ∈ Finset.range r)
          (by simp)]
        simp
      · simp
    rw [h]
    ext i
    by_cases hi : v = i <;> simp [hi]

/-- The ambiguity persists at every differential order and for every
right factor with nonzero lift. -/
private theorem ambiguity (a b : Diff) (hb : boson b ≠ 0) :
    ∃ a' : Diff, boson a' = boson a ∧
      boson (composeRight b a') ≠ boson (composeRight b a) := by
  refine ⟨a + Finsupp.single (0, 0) 1, ?_, ?_⟩
  · rw [map_add, constant_lift, add_zero]
  · rw [map_add, unit_comp, map_add]
    exact fun h => hb (add_left_cancel (h.trans (add_zero _).symm))

end OMA.S_mo_358623_c2

open OMA.S_mo_358623_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358623_c2.main) := by
  rintro ⟨formula, hf⟩
  let b : Diff := Finsupp.single (0, 1) 1
  let a : Diff := Finsupp.single (1, 0) 1
  obtain ⟨a', he, hn⟩ := ambiguity a b creation_lift
  apply hn
  rw [← hf, ← hf, he]
