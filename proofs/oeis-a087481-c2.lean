import OMAStatements.S_oeis_a087481_c2

open Polynomial OMA.S_oeis_a087481_c2

/- 模 2 约化与计数步骤改编自原题证明
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a087481.lean -/
theorem OMA.solution : type_of% @OMA.S_oeis_a087481_c2.main := by
  intro n _hn h
  have signs : ∀ b : Bool, ((if b then 1 else -1 : ℤ) : ZMod 2) = 1 := by
    intro b
    cases b <;> simp <;> decide
  have hall : ∀ s : Fin n → Bool, Irreducible (littlewood n s) := by
    intro s
    have hm : (littlewood n s).Monic := monic_X_pow_add (degree_sum_fin_lt _)
    refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ hm ?_
    convert h using 1
    rw [littlewood, Finset.sum_range_succ, Polynomial.map_add, Polynomial.map_pow,
      map_X, add_comm (X ^ n), Polynomial.map_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => (X : (ZMod 2)[X]) ^ i)]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
      Int.coe_castRingHom, signs, C_1, one_mul]
  unfold count
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  simp [Nat.card_eq_fintype_card]
