import OMAStatements.S_mo_235107_c2

open OMA.S_mo_235107_c2 AlgebraicGeometry

private theorem multiples_distinct {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (x : R) (hx : x ≠ 0) : Function.Injective (fun n : ℕ => n • x) := by
  intro m n h
  change m • x = n • x at h
  rw [← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, smul_eq_mul] at h
  exact Nat.cast_injective (R := R) (mul_right_cancel₀ hx h)

theorem OMA.solution : type_of% @OMA.S_mo_235107_c2.main := by
  intro k _ _ X _ f _ I r hr F hfin A hA hnil
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨a, b, hab⟩ : ∃ a b, A i a b ≠ 0 := by
    by_contra! h
    exact hi (Matrix.ext h)
  let : Nonempty (F.U i) := F.inhabitedChart i
  let : CharZero Γ(X, F.U i) := F.charZero i
  let B : ℕ → LocalMatrices F := fun n j => n • A j
  have inj : Function.Injective B := by
    intro m n e
    exact multiples_distinct _ hab (congrArg (fun D : LocalMatrices F => D i a b) e)
  have sub : Set.range B ⊆ {D : LocalMatrices F | IsHiggsField F D ∧
      hitchin F D = fun j => (Polynomial.X : Polynomial Γ(X, F.U j)) ^ r} := by
    rintro _ ⟨n, rfl⟩
    constructor
    · intro j l V hj hl
      dsimp only [B]
      rw [map_nsmul, map_nsmul, smul_mul_assoc, mul_smul_comm, hA j l V hj hl]
    · funext j
      change (n • A j).charpoly = Polynomial.X ^ r
      have hn : IsNilpotent (n • A j) := ⟨r, by rw [smul_pow, hnil j, smul_zero]⟩
      let : Nonempty (F.U j) := F.inhabitedChart j
      have he := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero
      simpa using sub_eq_zero.mp he
  exact (Set.infinite_range_of_injective inj) ((hfin _).subset sub)
