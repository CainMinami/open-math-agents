import OMAStatements.S_mo_155162_c2
open OMA.S_mo_155162_c2
theorem OMA.solution : type_of% @OMA.S_mo_155162_c2.main := by
  classical
  intro n hn α ha J h
  have hw : weight α (column n) = α ^ n * n.factorial := by
    have hn' : n ≠ 0 := by omega
    simp [weight, column, hn']
  have hc (i : Nat.Partition n) :
      J.repr (pOnePow n) i * pairing α (J i) (J i) = α ^ n * n.factorial := by
    let L : SymDegree n →ₗ[ℂ] ℂ :=
      { toFun := fun x => pairing α x (J i)
        map_add' := by intros; simp [pairing, add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [pairing, Finset.mul_sum, mul_assoc] }
    have e := congrArg L (J.sum_repr (pOnePow n))
    rw [map_sum, Finset.sum_eq_single i] at e
    · rw [map_smul, smul_eq_mul] at e
      refine e.trans ?_
      change pairing α (pOnePow n) (J i) = _
      simp [pairing, pOnePow, Pi.single_apply, h.normalized, hw]
    · intro j _ hji
      rw [map_smul]
      change _ • pairing α (J j) (J i) = _
      rw [h.orthogonal j i hji, smul_zero]
    · simp
  refine (J.sum_repr (pOnePow n)).symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  have nz : pairing α (J i) (J i) ≠ 0 := by
    intro hz
    have e := hc i
    rw [hz, mul_zero] at e
    exact (mul_ne_zero (pow_ne_zero n ha) (by exact_mod_cast Nat.factorial_ne_zero n)) e.symm
  rw [(eq_div_iff nz).mpr (hc i)]
