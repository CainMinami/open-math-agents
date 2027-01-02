import OMAStatements.S_mo_392549_c2

open OMA.S_mo_392549_c2
open AlgebraicGeometry CategoryTheory Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_392549_c2.main := by
  have transfer {V : Scheme.{0}} (w : V ⟶ Spec (.of ℚ))
      {K F : Type} [Field K] [Field F] [Algebra ℚ K] [Algebra ℚ F]
      (e : K →ₐ[ℚ] F) (h : HasPoint w K) : HasPoint w F := by
    obtain ⟨f, hf⟩ := h
    refine ⟨Spec.map (CommRingCat.ofHom e.toRingHom) ≫ f, ?_⟩
    rw [Category.assoc, hf, ← Spec.map_comp]
    congr 1
    ext q
    exact e.commutes q
  have quadratic (p : ℕ) [Fact p.Prime] :
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
        Module.finrank ℚ K = 2 ∧ IsGalois ℚ K ∧
        Nonempty (K →ₐ[ℚ] ℚ_[p]) ∧ Nonempty (K →ₐ[ℚ] ℝ) := by
    let n : ℕ := 4 * p
    let d : ℚ := (n : ℚ)^2 + 1
    let f : ℚ[X] := X^2 - C d
    have hn : 0 < n := by
      dsimp [n]
      exact Nat.mul_pos (by decide) (Fact.out : p.Prime).pos
    have hd : ¬ IsSquare d := by
      intro ⟨q, hq⟩
      have hsq : q^2 = d := by rw [pow_two, ← hq]
      have hden := congrArg Rat.den hsq
      have hdDen : d.den = 1 := by
        rw [show d = ((n^2 + 1 : ℕ) : ℚ) by push_cast [d]; rfl]
        exact Rat.den_natCast _
      rw [Rat.den_pow, hdDen] at hden
      have hz : (q.num : ℚ) = q :=
        Rat.coe_int_num_of_den_eq_one (by nlinarith [q.den_pos])
      have hzi : q.num^2 = (n : ℤ)^2 + 1 := by
        exact_mod_cast (show (q.num : ℚ)^2 = (n : ℚ)^2 + 1 by rw [hz, hsq])
      have hnz : 0 < (n : ℤ) := by exact_mod_cast hn
      have hlow : (n : ℤ) < |q.num| := by
        by_contra! h
        nlinarith [abs_nonneg q.num, sq_abs q.num,
          mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (n : ℤ) + |q.num| by positivity)]
      have hhigh : (n : ℤ) + 1 ≤ |q.num| := by omega
      nlinarith [sq_abs q.num,
        mul_nonneg (sub_nonneg.mpr hhigh)
          (show 0 ≤ |q.num| + ((n : ℤ) + 1) by positivity)]
    have hdeg : f.natDegree = 2 := by
      dsimp [f]
      compute_degree <;> norm_num
    have hirr : Irreducible f := by
      refine irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) ?_
      intro x hx
      apply hd
      refine ⟨x, ?_⟩
      have hx' : x^2 - d = 0 := by simpa [IsRoot, f] using hx
      simpa [pow_two] using (sub_eq_zero.mp hx').symm
    letI : Fact (Irreducible f) := ⟨hirr⟩
    let K := AdjoinRoot f
    have hdim : Module.finrank ℚ K = 2 :=
      (finrank_quotient_span_eq_natDegree (f := f)).trans hdeg
    letI : Algebra.IsQuadraticExtension ℚ K := ⟨hdim⟩
    haveI : IsGalois ℚ K := inferInstance
    have hp : ∃ x : ℚ_[p], x^2 = algebraMap ℚ ℚ_[p] d := by
      let g : ℤ_[p][X] := X^2 - C ((n : ℤ_[p])^2 + 1)
      have hnlt : ‖(n : ℤ_[p])‖ < ‖(2 : ℤ_[p])‖ := by
        have hp' : ‖((2 : ℤ_[p]) * (p : ℤ_[p]))‖ < 1 := by
          rw [← show ((2 * p : ℕ) : ℤ_[p]) = 2 * (p : ℤ_[p]) by push_cast; rfl]
          exact PadicInt.norm_natCast_lt_one_iff.mpr (dvd_mul_left p 2)
        have h2 : 0 < ‖(2 : ℤ_[p])‖ := by
          rw [norm_pos_iff]
          norm_num
        rw [show (n : ℤ_[p]) = 2 * (2 * (p : ℤ_[p])) by push_cast [n]; ring,
          norm_mul]
        simpa using mul_lt_mul_of_pos_left hp' h2
      have hg : ‖g.aeval (1 : ℤ_[p])‖ < ‖g.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
        rw [show g.aeval (1 : ℤ_[p]) = -((n : ℤ_[p])^2) by simp [g],
          show g.derivative.aeval (1 : ℤ_[p]) = 2 by simp [g, derivative_pow],
          norm_neg, norm_pow]
        nlinarith [norm_nonneg (n : ℤ_[p]), norm_nonneg (2 : ℤ_[p])]
      obtain ⟨z, hz, _⟩ := hensels_lemma hg
      have hz' : z^2 = (n : ℤ_[p])^2 + 1 :=
        sub_eq_zero.mp (by simpa [g] using hz)
      refine ⟨(z : ℚ_[p]), ?_⟩
      simpa [d] using congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz'
    have hr : ∃ x : ℝ, x^2 = algebraMap ℚ ℝ d := by
      refine ⟨Real.sqrt (algebraMap ℚ ℝ d), Real.sq_sqrt ?_⟩
      push_cast [d]
      positivity
    refine ⟨K, inferInstance, inferInstance, hdim, inferInstance, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hp
      exact ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℚ_[p]) x (by simp [f, hx])⟩
    · obtain ⟨x, hx⟩ := hr
      exact ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℝ) x (by simp [f, hx])⟩
  refine ⟨?_, quadratic⟩
  intro V w h
  have liftPoint (p : ℕ) [Fact p.Prime] : HasPoint w ℚ_[p] ∧ HasPoint w ℝ := by
    obtain ⟨K, kf, ka, hdim, kg, ⟨ep⟩, ⟨er⟩⟩ := quadratic p
    letI : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℚ K)
    have hn : ¬ Function.Bijective (algebraMap ℚ K) := by
      intro hb
      have he := (AlgEquiv.ofBijective (Algebra.ofId ℚ K) hb).toLinearEquiv.finrank_eq
      rw [hdim, Module.finrank_self] at he
      omega
    exact ⟨transfer w ep (h K hn), transfer w er (h K hn)⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨fun p _ => (liftPoint p).1, (liftPoint 2).2⟩
