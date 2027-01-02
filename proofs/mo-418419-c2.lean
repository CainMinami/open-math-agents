import OMAStatements.S_mo_418419_c2

namespace OMA.S_mo_418419_c2_proof

open Polynomial MvPolynomial

abbrev R : Type := Polynomial ℚ
abbrev S : Type := MvPolynomial (Fin 2) ℚ

noncomputable def algHom : R →ₐ[ℚ] S :=
  Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1 : S)

noncomputable local instance instAlgRS : Algebra R S := algHom.toRingHom.toAlgebra

lemma algebraMap_eq (p : R) : algebraMap R S p = algHom p := rfl

lemma algebraMap_injective : Function.Injective (algebraMap R S) := by
  let leftInv : S →ₐ[ℚ] R := MvPolynomial.aeval ![Polynomial.X, (1 : R)]
  have hleft : ∀ p : R, leftInv (algHom p) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      simp [algHom, leftInv, Polynomial.aeval_monomial, MvPolynomial.aeval_X,
        Polynomial.C_mul_X_pow_eq_monomial]
  intro p q hpq
  have := congrArg leftInv hpq
  rw [algebraMap_eq, algebraMap_eq] at this
  rwa [hleft, hleft] at this

noncomputable def scaleHom (q : ℚ) (hq : q ≠ 0) : S →ₐ[ℚ] S :=
  MvPolynomial.aeval ![MvPolynomial.C q * MvPolynomial.X 0, MvPolynomial.C q⁻¹ * MvPolynomial.X 1]

lemma scaleHom_fixes_R (q : ℚ) (hq : q ≠ 0) (p : R) :
    scaleHom q hq (algebraMap R S p) = algebraMap R S p := by
  rw [algebraMap_eq]
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial n c =>
    have hmul : scaleHom q hq (MvPolynomial.X 0 * MvPolynomial.X 1) =
        MvPolynomial.X 0 * MvPolynomial.X 1 := by
      simp only [scaleHom, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hC : (MvPolynomial.C q : S) * (MvPolynomial.C q⁻¹ : S) = (1 : S) := by
        rw [← map_mul, mul_inv_cancel₀ hq, map_one]
      calc ((MvPolynomial.C q : S) * MvPolynomial.X 0) * ((MvPolynomial.C q⁻¹ : S) * MvPolynomial.X 1)
          = ((MvPolynomial.C q : S) * (MvPolynomial.C q⁻¹ : S)) * (MvPolynomial.X 0 * MvPolynomial.X 1) := by ring
        _ = MvPolynomial.X 0 * MvPolynomial.X 1 := by rw [hC, one_mul]
    simp [algHom, Polynomial.aeval_monomial, map_mul, map_pow, hmul]

lemma coeff_scaleHom (q : ℚ) (hq : q ≠ 0) (f : S) (m : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff m (scaleHom q hq f) = q ^ ((m 0 : ℤ) - (m 1 : ℤ)) * MvPolynomial.coeff m f := by
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb, mul_add]
  | monomial d c =>
    have hmon : scaleHom q hq (MvPolynomial.monomial d c) =
        MvPolynomial.monomial d (q ^ ((d 0 : ℤ) - (d 1 : ℤ)) * c) := by
      rw [MvPolynomial.monomial_eq, map_mul, scaleHom, MvPolynomial.aeval_C,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul, map_pow, map_pow]
      simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_pow, ← map_pow, MvPolynomial.algebraMap_eq]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        zpow_sub₀ hq, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow,
        map_mul, map_mul, map_pow, map_pow]
      ring
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

lemma isIntegrallyClosedIn_RS : IsIntegrallyClosedIn R S := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨algebraMap_injective, ?_⟩
  intro f ⟨p, hp_monic, hp_eval⟩
  have hp_ne : p.map (algebraMap R S) ≠ 0 := by
    have hmon : (p.map (algebraMap R S)).Monic := hp_monic.map (algebraMap R S)
    exact hmon.ne_zero
  have hroot : ∀ k : ℕ, (scaleHom ((2 : ℚ) ^ k) (by positivity) f) ∈ (p.map (algebraMap R S)).roots := by
    intro k
    rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
    have h1 : Polynomial.eval (scaleHom ((2 : ℚ) ^ k) (by positivity) f) (p.map (algebraMap R S)) =
        scaleHom ((2 : ℚ) ^ k) (by positivity) (Polynomial.eval₂ (algebraMap R S) f p) := by
      have hmap : p.map (algebraMap R S) =
          (p.map (algebraMap R S)).map (scaleHom ((2 : ℚ) ^ k) (by positivity)).toRingHom := by
        rw [Polynomial.map_map]
        congr 1
        exact RingHom.ext fun r => (scaleHom_fixes_R ((2 : ℚ) ^ k) (by positivity) r).symm
      rw [Polynomial.eval₂_eq_eval_map]
      conv_lhs => rw [hmap]
      exact Polynomial.eval_map_apply (scaleHom ((2 : ℚ) ^ k) (by positivity)).toRingHom f
    rw [h1, hp_eval, map_zero]
  have hbal : ∀ m : Fin 2 →₀ ℕ, m 0 ≠ m 1 → MvPolynomial.coeff m f = 0 := by
    intro m hm
    by_contra hcm
    have hinj : Function.Injective (fun k : ℕ => scaleHom ((2 : ℚ) ^ k) (by positivity) f) := by
      intro k1 k2 heq
      have hc := congrArg (MvPolynomial.coeff m) heq
      rw [coeff_scaleHom, coeff_scaleHom] at hc
      have hpow : ((2 : ℚ) ^ k1) ^ ((m 0 : ℤ) - (m 1 : ℤ)) = ((2 : ℚ) ^ k2) ^ ((m 0 : ℤ) - (m 1 : ℤ)) :=
        mul_right_cancel₀ hcm hc
      have h2 : (2 : ℚ) ^ ((k1 : ℤ) * ((m 0 : ℤ) - (m 1 : ℤ))) =
          (2 : ℚ) ^ ((k2 : ℤ) * ((m 0 : ℤ) - (m 1 : ℤ))) := by
        simpa [← zpow_natCast, ← zpow_mul] using hpow
      have hexp : (k1 : ℤ) * ((m 0 : ℤ) - (m 1 : ℤ)) = (k2 : ℤ) * ((m 0 : ℤ) - (m 1 : ℤ)) := by
        have hlt : ∀ a b : ℤ, a < b → (2 : ℚ) ^ a < (2 : ℚ) ^ b := fun a b hab =>
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℚ) < 2) hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact ne_of_lt (hlt _ _ h) h2
        · exact ne_of_gt (hlt _ _ h) h2
      have hdiff : (m 0 : ℤ) - (m 1 : ℤ) ≠ 0 := by omega
      have hk : (k1 : ℤ) = (k2 : ℤ) := mul_right_cancel₀ hdiff hexp
      exact_mod_cast hk
    have hfin : (Set.range (fun k : ℕ => scaleHom ((2 : ℚ) ^ k) (by positivity) f)).Finite :=
      (p.map (algebraMap R S)).roots.toFinset.finite_toSet.subset (by
        rintro _ ⟨k, rfl⟩
        exact Multiset.mem_toFinset.mpr (hroot k))
    exact Set.infinite_range_of_injective hinj hfin
  refine ⟨∑ k ∈ Finset.range (f.totalDegree + 1),
    Polynomial.C (MvPolynomial.coeff (Finsupp.single 0 k + Finsupp.single 1 k) f) * Polynomial.X ^ k, ?_⟩
  rw [algebraMap_eq]
  ext m
  simp only [algHom, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  by_cases hm : m 0 = m 1
  · have hmeq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 0) := by
      ext i; fin_cases i <;> simp [hm]
    rw [MvPolynomial.coeff_sum]
    by_cases hcm : MvPolynomial.coeff m f = 0
    · rw [hcm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hX : (MvPolynomial.X 0 * MvPolynomial.X 1 : S) ^ k =
          MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 k) (1 : ℚ) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
          Fin.prod_univ_two]
        simp [mul_pow]
      rw [MvPolynomial.algebraMap_eq, hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      split_ifs with h
      · rw [h]; exact hcm
      · rfl
    · have hle : m 0 ≤ f.totalDegree := by
        have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hcm
        have htot := MvPolynomial.le_totalDegree hmem
        have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
          rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
        omega
      rw [Finset.sum_eq_single (m 0)]
      · have hX : (MvPolynomial.X 0 * MvPolynomial.X 1 : S) ^ (m 0) =
            MvPolynomial.monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 0)) (1 : ℚ) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
            Fin.prod_univ_two]
          simp [mul_pow]
        rw [MvPolynomial.algebraMap_eq, hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
          if_pos hmeq.symm, ← hmeq]
      · intro k _ hkm
        have hX : (MvPolynomial.X 0 * MvPolynomial.X 1 : S) ^ k =
            MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 k) (1 : ℚ) := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
            Fin.prod_univ_two]
          simp [mul_pow]
        rw [MvPolynomial.algebraMap_eq, hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
        intro heq
        have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) heq
        simp at this
        exact hkm this
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
  · rw [hbal m hm, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hX : (MvPolynomial.X 0 * MvPolynomial.X 1 : S) ^ k =
        MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 k) (1 : ℚ) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_two]
      simp [mul_pow]
    rw [MvPolynomial.algebraMap_eq, hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
    intro heq
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) heq
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) heq
    simp at h0 h1
    omega

end OMA.S_mo_418419_c2_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418419_c2.main) := by
  open OMA.S_mo_418419_c2_proof in
  intro h
  let : Algebra R S := instAlgRS
  let P : Ideal R := Ideal.span {Polynomial.X}
  have hP : P.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hmap : P.map (algebraMap R S) = Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} := by
    rw [Ideal.map_span, Set.image_singleton, algebraMap_eq]
    simp [algHom]
  have hne_top : P.map (algebraMap R S) ≠ ⊤ := by
    rw [hmap]
    intro htop
    have h1 : (1 : S) ∈ Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨g, hg⟩
    have := congrArg (MvPolynomial.eval ![0, 0]) hg
    simp at this
  have hprime := h R S algebraMap_injective isIntegrallyClosedIn_RS P hP hne_top
  rw [hmap] at hprime
  have hmul : (MvPolynomial.X 0 * MvPolynomial.X 1 : S) ∈ Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1} :=
    Ideal.subset_span (Set.mem_singleton _)
  rcases hprime.mem_or_mem hmul with h0 | h1
  · rw [Ideal.mem_span_singleton] at h0
    rcases h0 with ⟨g, hg⟩
    have := congrArg (MvPolynomial.eval ![1, 0]) hg
    simp at this
  · rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨g, hg⟩
    have := congrArg (MvPolynomial.eval ![0, 1]) hg
    simp at this
