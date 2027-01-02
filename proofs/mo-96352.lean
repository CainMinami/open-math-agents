import OMAStatements.S_mo_96352

-- Problem: mo-96352
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Elementary direct proof. Part 1: write x = u * π ^ n with n = v x and v u = 1.
-- Part 2: evaluate f and its derivative at 0, and use that π maps to 0 modulo the ideal (π).

/-- A homomorphism out of `K` is determined by its values on `ker v` and at a uniformizer `π`. -/
theorem OMA.hom_ext_of_uniformizer {K G : Type*} [CommGroup K] [Group G]
    (v : K →* Multiplicative ℤ) (π : K) (hπ : v π = Multiplicative.ofAdd 1) (r₁ r₂ : K →* G)
    (hu : ∀ u : K, v u = 1 → r₁ u = r₂ u) (hr : r₁ π = r₂ π) : r₁ = r₂ := by
  ext x
  obtain ⟨n, hn⟩ : ∃ n : ℤ, v x = v (π ^ n) :=
    ⟨Multiplicative.toAdd (v x), by rw [map_zpow, hπ, ← ofAdd_zsmul]; simp⟩
  have h := hu (x * (π ^ n)⁻¹) (by rw [map_mul, map_inv, hn, mul_inv_cancel])
  rw [map_mul, map_mul, map_inv, map_inv, map_zpow, map_zpow, hr] at h
  exact mul_right_cancel h

theorem OMA.solution : type_of% @OMA.S_mo_96352.main := by
  refine ⟨fun K G _ _ v π hπ r₁ r₂ hu hr => OMA.hom_ext_of_uniformizer v π hπ r₁ r₂ hu hr, ?_⟩
  intro R _ π q hq f
  have hπ : Ideal.Quotient.mk (Ideal.span {π}) π = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π)
  refine ⟨?_, ?_, ?_⟩
  · simp [f, show q ≠ 0 by omega]
  · simp [f, Polynomial.derivative_X_pow, show q - 1 ≠ 0 by omega]
  · simp [f, hπ]
