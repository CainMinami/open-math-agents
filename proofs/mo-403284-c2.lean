import OMAStatements.S_mo_403284_c2

-- Upstream: lefttosolve statements/mo-403284-c2.lean (declaration OMA.S_mo_403284_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof (the substitution x_j ↦ x_j + f^2 named in the review report #347803, a variant of Joachim
-- König's x_1 ↦ x_1 + f from the question's comments). Pick j with e = deg_{x_j} f ≥ 1 and view
-- polynomials in x_j over the other variables (Φ). Substitution becomes composition with
-- q = X + F^2, of degree 2e ≥ 2, so it is injective (u is algebraically independent) and
-- deg f(u) = 2e^2. Since u ≡ x mod f, f divides f(u) = f h, with deg_{x_j} h = 2e^2 - e ≥ 1. Over
-- the algebraic closure neither factor is a unit (both are nonconstant), so f(u) is reducible there.

namespace OMA.S_mo_403284_c2.Pf

open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

lemma exists_var (f : MvPolynomial (Fin n) K) (hf : ∀ c : K, f ≠ C c) :
    ∃ j, 0 < degreeOf j f := by
  by_contra h
  simp only [not_exists, not_lt, Nat.le_zero] at h
  apply hf (coeff 0 f)
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · by_contra hne
    have hmem : m ∈ f.support := mem_support_iff.2 hne
    apply hm
    ext i
    have := monomial_le_degreeOf i hmem
    rw [h i] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega

/-- `f` as a polynomial in `X j` over the other variables. -/
noncomputable def Φ (j : Fin n) :
    MvPolynomial (Fin n) K ≃ₐ[K] Polynomial (MvPolynomial {b // b ≠ j} K) :=
  (renameEquiv K (Equiv.optionSubtypeNe j).symm).trans (optionEquivLeft K {b // b ≠ j})

lemma Φ_apply (j : Fin n) (P : MvPolynomial (Fin n) K) :
    Φ j P = optionEquivLeft K {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm P) := rfl

lemma natDegree_Φ (j : Fin n) (P : MvPolynomial (Fin n) K) :
    (Φ j P).natDegree = degreeOf j P := by
  rw [Φ_apply, degreeOf_eq_natDegree]

lemma Φ_X_self (j : Fin n) : Φ j (X j : MvPolynomial (Fin n) K) = Polynomial.X := by
  rw [Φ_apply, rename_X, Equiv.optionSubtypeNe_symm_self, optionEquivLeft_X_none]

lemma Φ_X_ne (j i : Fin n) (h : i ≠ j) :
    Φ j (X i : MvPolynomial (Fin n) K) = Polynomial.C (X ⟨i, h⟩) := by
  rw [Φ_apply, rename_X, Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

lemma Φ_C (j : Fin n) (c : K) :
    Φ j (C c : MvPolynomial (Fin n) K) = Polynomial.C (C c) := by
  rw [Φ_apply, rename_C, optionEquivLeft_C]

/-- the substitution `X j ↦ X j + f ^ 2` -/
noncomputable def u (f : MvPolynomial (Fin n) K) (j : Fin n) : Fin n → MvPolynomial (Fin n) K :=
  fun i => if i = j then X j + f ^ 2 else X i

lemma Φ_aeval (f : MvPolynomial (Fin n) K) (j : Fin n) (P : MvPolynomial (Fin n) K) :
    Φ j (aeval (u f j) P) = (Φ j P).comp (Polynomial.X + (Φ j f) ^ 2) := by
  have : ((Φ j).toAlgHom.comp (aeval (u f j))) =
      ((Polynomial.aeval (Polynomial.X + (Φ j f) ^ 2)).restrictScalars K).comp
        (Φ j).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change Φ j (aeval (u f j) (X i)) =
      Polynomial.aeval (Polynomial.X + (Φ j f) ^ 2) (Φ j (X i))
    rw [aeval_X]
    by_cases h : i = j
    · subst h
      rw [u, if_pos rfl, map_add, map_pow, Φ_X_self, Polynomial.aeval_X]
    · rw [u, if_neg h, Φ_X_ne j i h, Polynomial.aeval_C]
      rfl
  have h2 : Φ j (aeval (u f j) P) = Polynomial.aeval (Polynomial.X + (Φ j f) ^ 2) (Φ j P) :=
    congrArg (fun φ => φ P) this
  rw [h2, Polynomial.comp_eq_aeval]

lemma dvd_aeval (f : MvPolynomial (Fin n) K) (j : Fin n) : f ∣ aeval (u f j) f := by
  set I := Ideal.span {f}
  have hext : (Ideal.Quotient.mkₐ K I).comp (aeval (u f j)) = Ideal.Quotient.mkₐ K I := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, u]
    split_ifs with h
    · subst h
      rw [map_add, map_pow, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)]
      ring
    · rfl
  have h1 := congrArg (fun φ => φ f) hext
  simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
  have h2 : Ideal.Quotient.mk I (aeval (u f j) f) = 0 := by
    rw [h1]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)

lemma not_isUnit_map {L : Type*} [Field L] [Algebra K L] (g : MvPolynomial (Fin n) K)
    (hg : ∀ c : K, g ≠ C c) : ¬ IsUnit (map (algebraMap K L) g) := by
  intro hu
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
  apply hg (coeff 0 g)
  apply map_injective (algebraMap K L) (algebraMap K L).injective
  rw [hr, map_C]
  congr 1
  have := congrArg (coeff 0) hr
  rw [coeff_map, coeff_C, if_pos rfl] at this
  exact this.symm

theorem solution' (L : Type*) [Field L] [Algebra K L] (f : MvPolynomial (Fin n) K)
    (hf : ∀ c : K, f ≠ C c) :
    ∃ w : Fin n → MvPolynomial (Fin n) K, AlgebraicIndependent K w ∧
      let v := map (algebraMap K L) (eval₂Hom C w f)
      v ≠ 0 ∧ ¬ IsUnit v ∧ ¬ Irreducible v := by
  obtain ⟨j, hj⟩ := exists_var f hf
  set e := degreeOf j f with he
  set F := Φ j f with hF
  set q : Polynomial (MvPolynomial {b // b ≠ j} K) := Polynomial.X + F ^ 2 with hq
  have hFdeg : F.natDegree = e := natDegree_Φ j f
  have hF0 : F ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hFdeg; omega
  have hqdeg : q.natDegree = 2 * e := by
    have h2 : (F ^ 2).natDegree = 2 * e := by rw [Polynomial.natDegree_pow, hFdeg]
    rw [hq, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [h2, Polynomial.natDegree_X]; omega), h2]
  have hqC : q ≠ Polynomial.C (q.coeff 0) := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_C, hqdeg] at this
    omega
  have hcomp_ne : ∀ P : Polynomial (MvPolynomial {b // b ≠ j} K), P ≠ 0 → P.comp q ≠ 0 := by
    intro P hP h
    rcases Polynomial.comp_eq_zero_iff.1 h with h | h
    · exact hP h
    · exact hqC h.2
  have hinj : Function.Injective (aeval (u f j) : MvPolynomial (Fin n) K →ₐ[K] _) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    have hΦ : Φ j P ≠ 0 := by
      intro h; exact hP0 ((Φ j).injective (h.trans (map_zero _).symm))
    apply hcomp_ne _ hΦ
    rw [← Φ_aeval, hP, map_zero]
  refine ⟨u f j, (algebraicIndependent_iff_injective_aeval).2 hinj, ?_⟩
  have hev : eval₂Hom C (u f j) f = aeval (u f j) f := by
    rw [aeval_def, algebraMap_eq]; rfl
  obtain ⟨h, hh⟩ := dvd_aeval f j
  have hf0 : f ≠ 0 := by have := hf 0; rwa [C_0] at this
  -- `h` is not constant
  have hhC : ∀ c : K, h ≠ C c := by
    intro c hc
    have h1 := Φ_aeval f j f
    rw [hh, map_mul, hc, Φ_C] at h1
    have h3 := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_comp, hqdeg, ← hF] at h3
    have hc0 : c ≠ 0 := by
      intro hc0
      rw [hc0, C_0] at hc
      rw [hc, mul_zero] at hh
      exact (hcomp_ne F hF0) (by rw [hq, hF, ← Φ_aeval, hh, map_zero])
    rw [Polynomial.natDegree_mul_C (by simpa using hc0), hFdeg] at h3
    have : e * (2 * e) = e * 1 := by rw [← h3]; ring
    have := Nat.eq_of_mul_eq_mul_left hj this
    omega
  simp only
  rw [hev, hh, map_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [← map_mul, ← hh] at h0
    have : aeval (u f j) f = 0 :=
      map_injective (algebraMap K L) (algebraMap K L).injective (h0.trans (map_zero _).symm)
    exact hf0 (hinj (this.trans (map_zero _).symm))
  · intro hu
    exact not_isUnit_map f hf (isUnit_of_mul_isUnit_left hu)
  · intro hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · exact not_isUnit_map f hf hu
    · exact not_isUnit_map h hhC hu

end OMA.S_mo_403284_c2.Pf

open OMA.S_mo_403284_c2.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_403284_c2.main := by
  intro K _ _ n _ f hf
  exact solution' (AlgebraicClosure K) f hf
