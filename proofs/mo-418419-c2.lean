import OMAStatements.S_mo_418419_c2

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418419_c2.main) := by
  -- counterexample: t ↦ x y from ℚ[t] into ℚ[x,y] with P = (t), so P S = (x y); ψ (x ↦ t, y ↦ 1) is a retraction
  intro h
  let φ : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := Polynomial.aeval (X 0 * X 1)
  let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ := aeval ![Polynomial.X, 1]
  let := φ.toRingHom.toAlgebra
  have hψ : ∀ r, ψ (φ r) = r := fun r => by simp [φ, ψ, ← Polynomial.aeval_algHom_apply]
  have inj : Function.Injective (algebraMap (Polynomial ℚ) (MvPolynomial (Fin 2) ℚ)) :=
    Function.LeftInverse.injective hψ
  -- integral closedness: f - φ (ψ f) is integral and lies in ker ψ, which meets ℚ[t] only in 0
  have := h _ _ inj (isIntegrallyClosedIn_iff.2 ⟨inj, fun {f} hf => ⟨ψ f, by_contra fun ne =>
      Ideal.comap_ne_bot_of_integral_mem (I := RingHom.ker ψ) (sub_ne_zero.2 (Ne.symm ne))
        (by simp [hψ, RingHom.algebraMap_toAlgebra]) (hf.sub isIntegral_algebraMap)
        (by ext; simp [hψ, RingHom.algebraMap_toAlgebra])⟩⟩)
    _ ((Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X)
  rw [Ideal.map_span, Set.image_singleton,
    show algebraMap _ _ Polynomial.X = (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) from Polynomial.aeval_X _] at this
  replace this := this fun ht => by simpa using (Ideal.span_singleton_eq_top.1 ht).map (eval 0)
  rcases ((Ideal.span_singleton_prime (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))).1
    this).irreducible.isUnit_or_isUnit rfl with h | h <;> simpa using h.map (eval 0)
