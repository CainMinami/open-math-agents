import OMAStatements.S_mo_436687_c2
open OMA.S_mo_436687_c2 MvPolynomial Module

private theorem lower {F : Type} [Field F] {n k : ℕ} (c : Col F n k) (d w : ℕ)
    (hi : LinearIndependent F (fun i => axis F k (c i 0)))
    (hf : Fits c d w) : n ≤ w * (d+1) := by
  classical
  obtain ⟨r, hr, a, b, rfl, ha⟩ := hf
  let v : Fin r × Fin (d+1) → Polynomial F :=
    fun t => Polynomial.X ^ t.2.val * axis F k (b t.1 0)
  let S := Submodule.span F (Set.range v)
  have incl : Submodule.span F (Set.range (fun i => axis F k ((a * b) i 0))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change axis F k ((a * b) i 0) ∈ S
    rw [Matrix.mul_apply, map_sum]
    apply S.sum_mem
    intro j _
    rw [map_mul]
    let p := axis F k (a i j)
    have hp : p.natDegree < d+1 := by
      apply Nat.lt_succ_of_le
      change (Polynomial.map (eval (fun _ : Fin k => (0 : F))) (finSuccEquiv F k (a i j))).natDegree ≤ d
      refine Polynomial.natDegree_map_le.trans ?_
      rw [natDegree_finSuccEquiv]
      exact (degreeOf_le_totalDegree _ _).trans (ha i j)
    change p * _ ∈ S
    rw [p.as_sum_range_C_mul_X_pow' hp, Finset.sum_mul]
    apply S.sum_mem
    intro l hl
    rw [mul_assoc, ← Polynomial.smul_eq_C_mul]
    exact S.smul_mem _ (Submodule.subset_span ⟨(j, ⟨l, Finset.mem_range.mp hl⟩), rfl⟩)
  have : Module.Finite F S := Module.Finite.span_of_finite F (Set.finite_range v)
  have h := (Submodule.finrank_mono incl).trans (finrank_range_le_card (R := F) v)
  rw [finrank_span_eq_card hi, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ hr)

theorem OMA.solution : type_of% @OMA.S_mo_436687_c2.main := by
  intro F inst n k _
  have hi : LinearIndependent F (fun i => axis F k (powers F n k i 0)) := by
    have hx : axis F k (X 0) = Polynomial.X := by
      change Polynomial.map (eval (fun _ : Fin k => (0 : F))) (finSuccEquiv F k (X 0)) = _
      rw [finSuccEquiv_X_zero, Polynomial.map_X]
    simpa only [powers, Matrix.of_apply, map_pow, hx, Polynomial.X_pow_eq_monomial,
      Function.comp_def, Polynomial.coe_basisMonomials] using
      (Polynomial.basisMonomials F).linearIndependent.comp (Fin.val : Fin n → ℕ) Fin.val_injective
  refine ⟨lower, ?_, ?_, ?_⟩
  · intro i j
    apply lt_of_le_of_lt (degreeOf_le_totalDegree _ _)
    simpa only [powers, Matrix.of_apply, totalDegree_X_pow] using i.isLt
  · intro d w
    refine ⟨lower _ _ _ hi, fun h => ?_⟩
    let q : Fin n → Fin w := fun i =>
      ⟨i.val / (d+1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mpr (i.isLt.trans_le h)⟩
    refine ⟨w, le_rfl, Matrix.of (fun i j => if j = q i then X 0 ^ (i.val % (d+1)) else 0),
      Matrix.of (fun j _ => X 0 ^ ((d+1) * j.val)), ?_, ?_⟩
    · ext i l : 2
      simp [Matrix.mul_apply, powers, ite_mul, q, ← pow_add, Nat.mod_add_div]
    · intro i j
      rw [Matrix.of_apply]
      split
      · rw [totalDegree_X_pow]
        exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos d))
      · simp
  · intro h hf
    have := lower _ _ _ hi hf
    omega
