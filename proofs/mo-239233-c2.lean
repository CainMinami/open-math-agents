import OMAStatements.S_mo_239233_c2

open Polynomial Ideal UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors

namespace OMA.S_mo_239233_c2.Proof

private lemma torsionFree_of_tower {A K L : Type} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] :
    Module.IsTorsionFree A (integralClosure A L) :=
  ⟨fun a ha b₁ b₂ h =>
    mul_left_cancel₀ (a := algebraMap A (integralClosure A L) a) (fun h0 => by
      have ha0 : a = 0 := IsFractionRing.injective A K (a₁ := a) (a₂ := 0) <| by
        rw [map_zero]
        exact (map_eq_zero (algebraMap K L)).mp <| by
          rw [← IsScalarTower.algebraMap_apply A K L,
            IsScalarTower.algebraMap_apply A (integralClosure A L) L]
          simpa using congrArg (algebraMap (integralClosure A L) L) h0
      exact one_ne_zero (ha.1 (show a * (1 : A) = a * 0 by simp [ha0])))
    (by simpa [Algebra.smul_def] using h)⟩

/-! ### Part 0: Parent illustrative example -/

private lemma parent_example :
    (∀ r : ℝ, r ^ 2 = 5 → ((1 + r) / 2) ^ 2 - ((1 + r) / 2) - 1 = 0 ∧
      2 * ((1 + r) / 2) - 1 = r) ∧
    (∀ x : ZMod 2, x ^ 2 - 5 = (x + 1) ^ 2) ∧
    ((1 : ZMod 2) ^ 2 - 5 = 0 ∧ 2 * (1 : ZMod 2) = 0) ∧
    (∀ x : ZMod 2, x ^ 2 - x - 1 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr; constructor <;> linarith [sq_nonneg r]
  · intro x; fin_cases x <;> decide
  · decide
  · intro x; fin_cases x <;> decide

/-! ### Part 1: Clearing denominators for a primitive element -/

private lemma clear_denom {A K L : Type} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra A L] [IsScalarTower A K L]
    (t : L) (ht_gen : Algebra.adjoin K ({t} : Set L) = ⊤) :
    ∃ a : A, a ≠ 0 ∧ IsIntegral A (algebraMap A L a * t) ∧
      Algebra.adjoin K ({algebraMap A L a * t} : Set L) = ⊤ := by
  have htK : IsIntegral K t := Algebra.IsIntegral.isIntegral t
  obtain ⟨⟨a, ha_mem⟩, haint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization A⁰ t htK
  have ha_ne : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha_mem
  have haK_ne : algebraMap A K a ≠ 0 := by
    intro h0; exact ha_ne (IsFractionRing.injective A K (by simpa using h0))
  refine ⟨a, ha_ne, by simpa [Algebra.smul_def] using haint, ?_⟩
  rw [eq_top_iff, ← ht_gen]
  refine Algebra.adjoin_le ?_
  rintro _ hmem
  rw [Set.mem_singleton_iff.mp hmem]
  have hy_mem : algebraMap A L a * t ∈ Algebra.adjoin K ({algebraMap A L a * t} : Set L) :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have hmem_s : (algebraMap A K a)⁻¹ • (algebraMap A L a * t) ∈
      Algebra.adjoin K ({algebraMap A L a * t} : Set L) :=
    Subalgebra.smul_mem _ hy_mem _
  have hteq : (algebraMap A K a)⁻¹ • (algebraMap A L a * t) = t := by
    rw [Algebra.smul_def, ← mul_assoc,
      IsScalarTower.algebraMap_apply A K L, ← map_mul, inv_mul_cancel₀ haK_ne,
      map_one, one_mul]
  exact (congrArg (· ∈ (Algebra.adjoin K ({algebraMap A L a * t} : Set L) : Set L)) hteq).mp hmem_s

/-! ### Part 2: Power basis discriminant compatibility & base change -/

private lemma algebraMap_discr_powerBasis_eq {A K L : Type}
    [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L]
    [Module.IsTorsionFree A (integralClosure A L)]
    (t : L) (ht : IsIntegral A t) (ht_gen : Algebra.adjoin K ({t} : Set L) = ⊤) :
    let B := integralClosure A L
    let tB : B := ⟨t, ht⟩
    let htB : IsIntegral A tB :=
      (isIntegral_algebraMap_iff Subtype.val_injective).mp ht
    let pbA : PowerBasis A (Algebra.adjoin A ({tB} : Set B)) :=
      Algebra.adjoin.powerBasis' htB
    ∃ pbL : PowerBasis K L,
      pbL.gen = t ∧ pbL.dim = pbA.dim ∧
      algebraMap A K (Algebra.discr A pbA.basis) = Algebra.discr K pbL.basis := by
  intro B tB htB pbA
  have htK : IsIntegral K t := Algebra.IsIntegral.isIntegral t
  let pbK : PowerBasis K (Algebra.adjoin K ({t} : Set L)) :=
    Algebra.adjoin.powerBasis' htK
  let eKL : Algebra.adjoin K ({t} : Set L) ≃ₐ[K] L :=
    (Subalgebra.equivOfEq _ _ ht_gen).trans Subalgebra.topEquiv
  let pbL : PowerBasis K L := pbK.map eKL
  have hgenL : pbL.gen = t := by
    simp [pbL, pbK, eKL, Algebra.adjoin.powerBasis'_gen]
  have hmp_tB : minpoly A tB = minpoly A t :=
    (minpoly.algebraMap_eq Subtype.val_injective tB).symm
  have hmp_map : (minpoly A tB).map (algebraMap A K) = minpoly K t := by
    rw [hmp_tB]
    exact (minpoly.isIntegrallyClosed_eq_field_fractions K L ht).symm
  have hdim_eq : pbL.dim = pbA.dim := by
    have hL : pbL.dim = (minpoly K t).natDegree := by
      simp [pbL, pbK, Algebra.adjoin.powerBasis'_dim]
    have hA : pbA.dim = (minpoly A tB).natDegree := by
      simp [pbA, Algebra.adjoin.powerBasis'_dim]
    rw [hL, hA, ← hmp_map, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A K)]
  refine ⟨pbL, hgenL, hdim_eq, ?_⟩
  let f : A[X] := minpoly A tB
  have hf_mon : f.Monic := minpoly.monic htB
  have hpow_repr : ∀ (x : Algebra.adjoin A ({tB} : Set B)),
      algebraMap A K (Algebra.trace A (Algebra.adjoin A ({tB} : Set B)) x) =
      Algebra.trace K L ((x : B) : L) := by
    intro x
    let eIdx : Fin pbA.dim ≃ Fin pbL.dim := finCongr hdim_eq.symm
    let M : Matrix (Fin pbA.dim) (Fin pbA.dim) A := Algebra.leftMulMatrix pbA.basis x
    let ML : Matrix (Fin pbL.dim) (Fin pbL.dim) K := Algebra.leftMulMatrix pbL.basis ((x : B) : L)
    have hmat_eq : ∀ i j : Fin pbA.dim,
        algebraMap A K (M i j) = ML (eIdx i) (eIdx j) := by
      intro i j
      have hmulA : x * pbA.basis j = ∑ k : Fin pbA.dim, (M k j) • pbA.basis k := by
        have hsr := (pbA.basis.sum_repr (x * pbA.basis j)).symm
        refine hsr.trans (Finset.sum_congr rfl fun k _ => ?_)
        congr 1
        dsimp only [M]
        rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl
      have hvalA := congrArg (fun z : Algebra.adjoin A ({tB} : Set B) => ((z : B) : L)) hmulA
      have hpb_val : ∀ k : Fin pbA.dim, ((pbA.basis k : B) : L) = pbL.basis (eIdx k) := by
        intro k
        rw [pbA.basis_eq_pow, pbL.basis_eq_pow, hgenL]
        have hgA : ((pbA.gen : B) : L) = t := by
          have h1 : pbA.gen = ⟨tB, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :=
            Algebra.adjoin.powerBasis'_gen htB
          rw [h1]
        change ((pbA.gen : B) : L) ^ k.val = t ^ k.val
        rw [hgA]
      have hmulL : ((x : B) : L) * pbL.basis (eIdx j) =
          ∑ k : Fin pbA.dim, algebraMap A K (M k j) • pbL.basis (eIdx k) := by
        rw [← hpb_val j]
        change (((x * pbA.basis j : Algebra.adjoin A ({tB} : Set B)) : B) : L) = _
        rw [hvalA]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hpb_val]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply A K L]
      have hrepr := congrArg (fun v => pbL.basis.repr v (eIdx i)) hmulL
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hrepr
      have hRHS : (∑ k : Fin pbA.dim, algebraMap A K (M k j) *
          if eIdx k = eIdx i then 1 else 0) = algebraMap A K (M i j) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [eIdx.injective.ne hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hLHS : pbL.basis.repr (((x : B) : L) * pbL.basis (eIdx j)) (eIdx i) =
          ML (eIdx i) (eIdx j) := by
        dsimp only [ML]
        rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl
      exact hLHS.symm.trans (hrepr.trans hRHS) |>.symm
    rw [Algebra.trace_eq_matrix_trace pbA.basis x,
      Algebra.trace_eq_matrix_trace pbL.basis ((x : B) : L),
      Matrix.trace, Matrix.trace, map_sum, ← Equiv.sum_comp eIdx]
    exact Finset.sum_congr rfl fun i _ => hmat_eq i i
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  let eIdx : Fin pbA.dim ≃ Fin pbL.dim := finCongr hdim_eq.symm
  have hdet_reindex :
      (Matrix.of fun i j : Fin pbA.dim =>
        algebraMap A K (Algebra.traceMatrix A pbA.basis i j)).det =
      (Algebra.traceMatrix K pbL.basis).det := by
    have hsub : (Matrix.of fun i j : Fin pbA.dim =>
        algebraMap A K (Algebra.traceMatrix A pbA.basis i j)) =
        (Algebra.traceMatrix K pbL.basis).submatrix eIdx eIdx := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply]
      rw [hpow_repr]
      congr 1
      change ((pbA.basis i * pbA.basis j : Algebra.adjoin A ({tB} : Set B)) : B).val =
        pbL.basis (eIdx i) * pbL.basis (eIdx j)
      have hgA : ((pbA.gen : B) : L) = t := by
        have h1 : pbA.gen = ⟨tB, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :=
          Algebra.adjoin.powerBasis'_gen htB
        rw [h1]
      rw [pbA.basis_eq_pow, pbA.basis_eq_pow, pbL.basis_eq_pow, pbL.basis_eq_pow, hgenL]
      change ((pbA.gen : B) : L) ^ i.val * ((pbA.gen : B) : L) ^ j.val = t ^ i.val * t ^ j.val
      rw [hgA]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  exact hdet_reindex

private lemma discr_map_field_eq_zero_of_not_separable {A : Type} [CommRing A]
    (I : Ideal A) [I.IsMaximal] {f : A[X]} (hf : f.Monic)
    (R : Type) [CommRing R] [Algebra A R] (pbA : PowerBasis A R)
    (hgen_mp : minpoly A pbA.gen = f)
    (hd_not_mem : Algebra.discr A pbA.basis ∉ I) :
    letI : Field (A ⧸ I) := Ideal.Quotient.field I
    (f.map (Ideal.Quotient.mk I)).Separable := by
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  let k := A ⧸ I
  let kbar := AlgebraicClosure k
  let φ : A →+* kbar := (algebraMap k kbar).comp (Ideal.Quotient.mk I)
  let fbar : k[X] := f.map (Ideal.Quotient.mk I)
  let fK : kbar[X] := f.map φ
  have hfbar_eq : fK = fbar.map (algebraMap k kbar) := by
    simp [fK, fbar, φ, Polynomial.map_map]
  haveI : Nontrivial A :=
    ⟨⟨0, 1, fun h => (inferInstance : I.IsMaximal).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem I (h ▸ I.zero_mem) isUnit_one)⟩⟩
  have hfK_mon : fK.Monic := hf.map φ
  have hfK_deg : fK.natDegree = pbA.dim := by
    rw [hf.natDegree_map φ, ← hgen_mp, pbA.natDegree_minpoly]
  have hfK_ne : fK ≠ 0 := hfK_mon.ne_zero
  let S := AdjoinRoot fK
  letI : Algebra A S := ((algebraMap kbar S).comp φ).toAlgebra
  let pbS : PowerBasis kbar S := AdjoinRoot.powerBasis hfK_ne
  have hedim : pbA.dim = pbS.dim := by
    rw [AdjoinRoot.powerBasis_dim, hfK_deg]
  let eIdx : Fin pbA.dim ≃ Fin pbS.dim := finCongr hedim
  -- Ring homomorphism ψ : R →+* S compatible with φ and sending pbA.gen ↦ AdjoinRoot.root fK
  have heval_root : Polynomial.aeval (AdjoinRoot.root fK) (minpoly A pbA.gen) = 0 := by
    rw [hgen_mp, Polynomial.aeval_def]
    change Polynomial.eval₂ ((algebraMap kbar S).comp φ) (AdjoinRoot.root fK) f = 0
    rw [← Polynomial.eval₂_map]
    change Polynomial.eval₂ (AdjoinRoot.of fK) (AdjoinRoot.root fK) fK = 0
    exact AdjoinRoot.eval₂_root fK
  let ψ : R →+* S := (pbA.lift (AdjoinRoot.root fK) heval_root).toRingHom
  have hψ_alg : ∀ a : A, ψ (algebraMap A R a) = algebraMap kbar S (φ a) := fun a =>
    (pbA.lift (AdjoinRoot.root fK) heval_root).commutes a
  have hψ_gen : ψ pbA.gen = AdjoinRoot.root fK := pbA.lift_gen _ _
  have hψ_basis : ∀ j : Fin pbA.dim, ψ (pbA.basis j) = pbS.basis (eIdx j) := fun j => by
    rw [pbA.basis_eq_pow, pbS.basis_eq_pow, map_pow, hψ_gen]
    simp [pbS, eIdx]
  have htrace_ψ : ∀ x : R, φ (Algebra.trace A R x) = Algebra.trace kbar S (ψ x) := by
    intro x
    let M : Matrix (Fin pbA.dim) (Fin pbA.dim) A := Algebra.leftMulMatrix pbA.basis x
    let MS : Matrix (Fin pbS.dim) (Fin pbS.dim) kbar := Algebra.leftMulMatrix pbS.basis (ψ x)
    have hmat_eq : ∀ i j : Fin pbA.dim, φ (M i j) = MS (eIdx i) (eIdx j) := by
      intro i j
      have hmulA : x * pbA.basis j = ∑ l : Fin pbA.dim, (M l j) • pbA.basis l := by
        have hsr := (pbA.basis.sum_repr (x * pbA.basis j)).symm
        refine hsr.trans (Finset.sum_congr rfl fun l _ => ?_)
        congr 1
        dsimp only [M]
        rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl
      have hmulS := congrArg ψ hmulA
      rw [map_mul, map_sum, hψ_basis j] at hmulS
      have hRHS : (∑ l : Fin pbA.dim, ψ (M l j • pbA.basis l)) =
          ∑ l : Fin pbA.dim, φ (M l j) • pbS.basis (eIdx l) :=
        Finset.sum_congr rfl fun l _ => by
          rw [Algebra.smul_def, map_mul, hψ_alg, hψ_basis l, ← Algebra.smul_def]
      rw [hRHS] at hmulS
      have hrepr := congrArg (fun v => pbS.basis.repr v (eIdx i)) hmulS
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hrepr
      have hsum : (∑ l : Fin pbA.dim, φ (M l j) * if eIdx l = eIdx i then 1 else 0) = φ (M i j) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [eIdx.injective.ne hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at hrepr
      exact hrepr.symm.trans (by
        dsimp only [MS]
        rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl)
    rw [Algebra.trace_eq_matrix_trace pbA.basis x, Algebra.trace_eq_matrix_trace pbS.basis (ψ x),
      Matrix.trace, Matrix.trace, map_sum, ← Equiv.sum_comp eIdx]
    exact Finset.sum_congr rfl fun i _ => hmat_eq i i
  have htrace_map : ∀ i j : Fin pbA.dim,
      φ (Algebra.traceMatrix A pbA.basis i j) =
      Algebra.traceMatrix kbar pbS.basis (eIdx i) (eIdx j) := by
    intro i j
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, htrace_ψ, map_mul, hψ_basis]
  by_contra hns
  have hnsK : ¬ fK.Separable := by
    intro hsep
    rw [hfbar_eq] at hsep
    exact hns ((Polynomial.separable_map (algebraMap k kbar)).mp hsep)
  have hsqf : ¬ Squarefree fK := fun hsq =>
    hnsK (PerfectField.separable_iff_squarefree.mpr hsq)
  obtain ⟨g, hgdvd, hgn⟩ : ∃ g : kbar[X], g * g ∣ fK ∧ ¬ IsUnit g := by
    rw [Squarefree] at hsqf
    push Not at hsqf
    exact hsqf
  obtain ⟨h, hh⟩ := hgdvd
  have hg_ne : g ≠ 0 := fun hg0 => hfK_ne (by rw [hh, hg0, zero_mul, zero_mul])
  have hh_ne : h ≠ 0 := fun h0 => hfK_ne (by rw [hh, h0, mul_zero])
  have hdeg_g : 0 < g.natDegree := by
    by_contra h0; push Not at h0
    have hgc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)
    have hc0 : g.coeff 0 ≠ 0 := fun hc => hg_ne (by rw [hgc, hc, map_zero])
    exact hgn (by rw [hgc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  let q : kbar[X] := g * h
  have hq_ne : q ≠ 0 := mul_ne_zero hg_ne hh_ne
  have hq_deg : q.natDegree < fK.natDegree := by
    have hdeg_fK : fK.natDegree = g.natDegree + g.natDegree + h.natDegree := by
      rw [hh, Polynomial.natDegree_mul (mul_ne_zero hg_ne hg_ne) hh_ne,
        Polynomial.natDegree_mul hg_ne hg_ne]
    have hq_d : q.natDegree = g.natDegree + h.natDegree := Polynomial.natDegree_mul hg_ne hh_ne
    omega
  let z : S := AdjoinRoot.mk fK q
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hdvd : fK ∣ q := AdjoinRoot.mk_eq_zero.mp hz0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hq_ne
    omega
  have hz_sq : z ^ 2 = 0 := by
    change AdjoinRoot.mk fK (q ^ 2) = 0
    rw [AdjoinRoot.mk_eq_zero]
    exact ⟨h, by dsimp [q]; rw [hh]; ring⟩
  have htr_zero : ∀ y : S, Algebra.trace kbar S (z * y) = 0 := by
    intro y
    have hnil : IsNilpotent (z * y) := ⟨2, by rw [mul_pow, hz_sq, zero_mul]⟩
    have hnilM : IsNilpotent (Algebra.leftMulMatrix pbS.basis (z * y)) := by
      obtain ⟨m, hm⟩ := hnil
      exact ⟨m, by rw [← map_pow, hm, map_zero]⟩
    rw [Algebra.trace_eq_matrix_trace pbS.basis]
    exact (Matrix.isNilpotent_trace_of_isNilpotent hnilM).eq_zero
  have hdet0 : (Algebra.traceMatrix kbar pbS.basis).det = 0 := by
    have hvec_ne : (pbS.basis.equivFun z : Fin pbS.dim → kbar) ≠ 0 := by
      intro h0
      apply hz_ne
      exact pbS.basis.equivFun.injective (by ext i; simpa using congrFun h0 i)
    have hmul0 : (Algebra.traceMatrix kbar pbS.basis).mulVec (pbS.basis.equivFun z) = 0 := by
      rw [Algebra.traceMatrix_of_basis_mulVec]
      ext i
      exact htr_zero (pbS.basis i)
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hvec_ne, hmul0⟩
  have hd_eq : φ (Algebra.discr A pbA.basis) = (Algebra.traceMatrix kbar pbS.basis).det := by
    rw [Algebra.discr_def, RingHom.map_det]
    have hsub : φ.mapMatrix (Algebra.traceMatrix A pbA.basis) =
        (Algebra.traceMatrix kbar pbS.basis).submatrix eIdx eIdx := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
      exact htrace_map i j
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [hdet0] at hd_eq
  have hmk0 : Ideal.Quotient.mk I (Algebra.discr A pbA.basis) = 0 :=
    (map_eq_zero (algebraMap k kbar)).mp hd_eq
  exact hd_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)

/-! ### Part 3: Sharp `p^2 ∤ disc` conductor criterion via DVR localization -/

private lemma conductor_sup_eq_top_of_not_le_sq {A K L : Type}
    [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L]
    [IsDedekindDomain (integralClosure A L)]
    [Module.IsTorsionFree A (integralClosure A L)]
    (t : L) (ht : IsIntegral A t) (ht_gen : Algebra.adjoin K ({t} : Set L) = ⊤)
    (I : Ideal A) [I.IsMaximal] (hI_ne : I ≠ ⊥) :
    let B := integralClosure A L
    let tB : B := ⟨t, ht⟩
    let htB : IsIntegral A tB := (isIntegral_algebraMap_iff Subtype.val_injective).mp ht
    let pbA : PowerBasis A (Algebra.adjoin A ({tB} : Set B)) := Algebra.adjoin.powerBasis' htB
    let d : A := Algebra.discr A pbA.basis
    ¬ Ideal.span {d} ≤ I ^ 2 →
    (conductor A tB).comap (algebraMap A B) ⊔ I = ⊤ := by
  intro B tB htB pbA d hnot_sq
  haveI : Module.Finite A B := IsIntegralClosure.finite A K L B
  obtain ⟨pbL, hgenL, hdim_eq, hdiscr_eq⟩ := algebraMap_discr_powerBasis_eq t ht ht_gen
  -- Localize A at I to obtain a DVR R inside K
  let R := Localization.AtPrime I
  haveI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hI_ne R
  letI : Algebra R K :=
    (IsLocalization.lift (M := I.primeCompl) (g := algebraMap A K) (fun u =>
      isUnit_iff_ne_zero.mpr (fun h0 => mem_primeCompl_iff.mp u.2 <| by
        have : u.1 = 0 := IsFractionRing.injective A K (by rw [map_zero]; exact h0)
        rw [this]; exact I.zero_mem))).toAlgebra
  letI : IsScalarTower A R K :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq _ a).symm
  letI : IsFractionRing R K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization I.primeCompl R K
  letI : Algebra R L := RingHom.toAlgebra ((algebraMap K L).comp (algebraMap R K))
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r => rfl
  letI : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A L a = algebraMap K L (algebraMap R K (algebraMap A R a))
    rw [← IsScalarTower.algebraMap_apply A R K, ← IsScalarTower.algebraMap_apply A K L]
  -- Span the finite A-generating set of B over R inside L
  obtain ⟨gens, hgens⟩ := Module.Finite.fg_top (R := A) (M := B)
  let T : Submodule R L := Submodule.span R ((fun b : B => (b : L)) '' (gens : Set B))
  have hB_mem_T : ∀ b : B, (b : L) ∈ T := by
    intro b
    have hb : b ∈ Submodule.span A (gens : Set B) := by rw [hgens]; trivial
    induction hb using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => exact T.zero_mem
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | smul a x _ hx =>
      rw [SetLike.val_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply A R L,
        ← Algebra.smul_def]
      exact T.smul_mem (algebraMap A R a) hx
  have hT_int : ∀ x : L, x ∈ T → IsIntegral R x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨b, _, rfl⟩
      exact b.2.tower_top
    | zero => exact isIntegral_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul r x _ hx =>
      rw [Algebra.smul_def]
      exact (isIntegral_algebraMap).mul hx
  haveI : Module.Finite R T := Module.Finite.span_of_finite R (gens.finite_toSet.image _)
  haveI : Module.IsTorsionFree R T :=
    ⟨fun r hr x₁ x₂ h => Subtype.ext <| by
      have hval := congrArg Subtype.val h
      change algebraMap R L r * x₁.1 = algebraMap R L r * x₂.1 at hval
      have hr0 : algebraMap R L r ≠ 0 := by
        intro h0
        have hrz : r = 0 := IsFractionRing.injective R K (a₁ := r) (a₂ := 0) <| by
          rw [map_zero]
          exact (map_eq_zero (algebraMap K L)).mp (by simpa [IsScalarTower.algebraMap_apply R K L] using h0)
        exact one_ne_zero (hr.1 (show r * (1 : R) = r * 0 by simp [hrz]))
      exact mul_left_cancel₀ hr0 hval⟩
  haveI : Module.Free R T := Module.free_of_finite_type_torsion_free'
  let e : Module.Basis _ R T := Module.finBasis R T
  have he_li : LinearIndependent K (fun i => (e i : L)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨⟨s, hs_mem⟩, hsg⟩ := IsLocalization.exist_integer_multiples R⁰ Finset.univ g
    have hs_ne : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs_mem
    have hsK_ne : algebraMap R K s ≠ 0 := by
      intro h0; exact hs_ne (IsFractionRing.injective R K (by simpa using h0))
    choose c hc using fun i => hsg i (Finset.mem_univ i)
    have hsumT : (∑ i, c i • e i : T) = 0 := Subtype.ext <| by
      have hsL := congrArg (fun z : L => algebraMap R K s • z) hg
      rw [smul_zero, Finset.smul_sum] at hsL
      refine Eq.trans ?_ hsL
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hci : algebraMap R K (c i) = algebraMap R K s * g i := by
        simpa [Algebra.smul_def] using hc i
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        IsScalarTower.algebraMap_apply R K L, ← mul_assoc, ← map_mul, hci]
    have hc0 : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp e.linearIndependent c hsumT
    intro i
    have := hc i
    rw [hc0 i, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hsK_ne
  have he_span : ⊤ ≤ Submodule.span K (Set.range (fun i => (e i : L))) := by
    intro x _
    obtain ⟨⟨a, ha_mem⟩, hax⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization A⁰ x
        (Algebra.IsIntegral.isIntegral (R := K) x)
    have ha_ne : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha_mem
    have haK_ne : algebraMap A K a ≠ 0 := by
      intro h0; exact ha_ne (IsFractionRing.injective A K (by simpa using h0))
    have hmemT : (a • x : L) ∈ T := hB_mem_T ⟨a • x, hax⟩
    have hmemK : (a • x : L) ∈ Submodule.span K (Set.range (fun i => (e i : L))) := by
      have hrepr : (∑ i, e.repr ⟨a • x, hmemT⟩ i • (e i : L)) = (a • x : L) := by
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
          congrArg Subtype.val (e.sum_repr ⟨a • x, hmemT⟩)
      rw [← hrepr]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R K L, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hxeq : x = (algebraMap A K a)⁻¹ • (a • x) := by
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
        IsScalarTower.algebraMap_apply A K L, ← map_mul, inv_mul_cancel₀ haK_ne,
        map_one, one_mul]
    rw [hxeq]
    exact Submodule.smul_mem _ _ hmemK
  let eK := Module.Basis.mk he_li he_span
  have hrank_eq : Module.finrank R T = pbL.dim := by
    have h1 := Module.finrank_eq_card_basis eK
    have h2 := PowerBasis.finrank pbL
    simp only [Fintype.card_fin] at h1
    omega
  let eIdx : Fin pbL.dim ≃ Fin (Module.finrank R T) := finCongr hrank_eq.symm
  let eKR : Fin pbL.dim → L := fun i => (e (eIdx i) : L)
  let bK : Module.Basis (Fin pbL.dim) K L := eK.reindex eIdx.symm
  have hbK_apply : ∀ i, bK i = eKR i := fun i => by simp [bK, eK, eKR]
  -- Transition matrix P over R expressing pbL.basis in terms of eKR
  have hpbL_mem_B : ∀ i : Fin pbL.dim, pbL.basis i ∈ B := fun i => by
    rw [pbL.basis_eq_pow, hgenL]; exact ht.pow i.val
  let P : Matrix (Fin pbL.dim) (Fin pbL.dim) R :=
    fun i j => e.repr ⟨pbL.basis i, hB_mem_T ⟨pbL.basis i, hpbL_mem_B i⟩⟩ (eIdx j)
  have hpb_expr : ∀ i : Fin pbL.dim, pbL.basis i = ∑ j : Fin pbL.dim, P i j • bK j := by
    intro i
    have hrepr : (∑ j, e.repr ⟨pbL.basis i, hB_mem_T ⟨pbL.basis i, hpbL_mem_B i⟩⟩ j • (e j : L)) =
        pbL.basis i := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
        congrArg Subtype.val (e.sum_repr ⟨pbL.basis i, hB_mem_T ⟨pbL.basis i, hpbL_mem_B i⟩⟩)
    rw [← hrepr, ← Equiv.sum_comp eIdx]
    exact Finset.sum_congr rfl fun j _ => by simp [P, hbK_apply, eKR]
  have hpb_vecMul : ∀ i : Fin pbL.dim,
      pbL.basis i = ∑ j : Fin pbL.dim, algebraMap R K (P i j) • bK j := by
    intro i
    rw [hpb_expr i]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply R K L]
  -- Discriminant relation: algebraMap A R d = P.det^2 * c for some c : R
  have hdiscr_mul :
      Algebra.discr K pbL.basis =
      (algebraMap R K P.det) ^ 2 * Algebra.discr K bK := by
    have h1 := Algebra.discr_of_matrix_mulVec bK (P.map (algebraMap R K))
    have hvec : Matrix.mulVec ((P.map (algebraMap R K)).map (algebraMap K L)) bK = pbL.basis := by
      funext i
      rw [hpb_vecMul i]
      simp [Matrix.mulVec, dotProduct, Algebra.smul_def]
    rw [hvec] at h1
    change Algebra.discr K pbL.basis =
      ((algebraMap R K).mapMatrix P).det ^ 2 * Algebra.discr K bK at h1
    rw [← RingHom.map_det (algebraMap R K) P] at h1
    exact h1
  have hdiscr_int : IsIntegral R (Algebra.discr K bK) :=
    Algebra.discr_isIntegral K (fun i => by rw [hbK_apply]; exact hT_int _ (e (eIdx i)).2)
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdiscr_int
  have hdisc_R : algebraMap A R d = P.det ^ 2 * c := by
    apply IsFractionRing.injective R K
    rw [← IsScalarTower.algebraMap_apply A R K, hdiscr_eq, hdiscr_mul, ← hc,
      map_mul, map_pow]
  -- Since ¬ span {d} ≤ I^2, P.det is a unit in the DVR R
  have hdet_unit : IsUnit P.det := by
    by_contra hnu
    have hmem_max : P.det ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
    have hsq_mem : algebraMap A R d ∈ (IsLocalRing.maximalIdeal R) ^ 2 := by
      rw [hdisc_R]
      refine Ideal.mul_mem_right c (IsLocalRing.maximalIdeal R ^ 2) ?_
      have h2 : P.det * P.det ∈ IsLocalRing.maximalIdeal R * IsLocalRing.maximalIdeal R :=
        Ideal.mul_mem_mul hmem_max hmem_max
      rwa [← sq, ← sq] at h2
    have hd_mem : d ∈ I ^ 2 := by
      rw [← IsLocalization.AtPrime.under_maximalIdeal_pow I R 2]
      exact hsq_mem
    exact hnot_sq ((Ideal.span_singleton_le_iff_mem _).mpr hd_mem)
  -- Invert P over R: every e (eIdx j) is an R-linear combination of 1, t, ..., t^{n-1}
  let Pinv : Matrix (Fin pbL.dim) (Fin pbL.dim) R := P⁻¹
  have hPinv_mul : Pinv * P = 1 := Matrix.nonsing_inv_mul P hdet_unit
  have he_in_adjoinR : ∀ j : Fin pbL.dim,
      ∃ r : Fin pbL.dim → R, eKR j = ∑ i : Fin pbL.dim, r i • pbL.basis i := by
    intro j
    refine ⟨fun i => Pinv j i, ?_⟩
    simp_rw [hpb_expr, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hterm : ∀ l : Fin pbL.dim,
        (∑ i : Fin pbL.dim, (Pinv j i * P i l) • bK l) = if j = l then bK l else 0 := by
      intro l
      rw [← Finset.sum_smul]
      have hmul := congrFun (congrFun hPinv_mul j) l
      simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
      rw [hmul]
      split_ifs <;> simp
    simp_rw [hterm]
    simp [hbK_apply]
  -- Every generator b ∈ gens is an R-linear combination of powers of t
  have hgen_in_R : ∀ b ∈ gens, ∃ r : Fin pbL.dim → R, (b : L) = ∑ i : Fin pbL.dim, r i • t ^ i.val := by
    intro b _
    have hrepr : (∑ j, e.repr ⟨(b : L), hB_mem_T b⟩ j • (e j : L)) = (b : L) := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
        congrArg Subtype.val (e.sum_repr ⟨(b : L), hB_mem_T b⟩)
    choose rf hrf using he_in_adjoinR
    refine ⟨fun i => ∑ j : Fin pbL.dim, e.repr ⟨(b : L), hB_mem_T b⟩ (eIdx j) * rf j i, ?_⟩
    conv_lhs => rw [← hrepr]
    rw [← Equiv.sum_comp eIdx]
    simp_rw [show ∀ j, (e (eIdx j) : L) = eKR j from fun _ => rfl, hrf,
      pbL.basis_eq_pow, hgenL, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
  choose rgen hrgen using fun b : gens => hgen_in_R b.1 b.2
  -- Clear all finitely many I.primeCompl denominators
  obtain ⟨⟨u, hu_mem⟩, hu_clear⟩ :=
    IsLocalization.exist_integer_multiples I.primeCompl Finset.univ
      (fun p : gens × Fin pbL.dim => rgen p.1 p.2)
  have hu_in_adjoin : ∀ b ∈ gens, u • b ∈ Algebra.adjoin A ({tB} : Set B) := by
    intro b hb
    choose a ha using fun i : Fin pbL.dim => hu_clear (⟨b, hb⟩, i) (Finset.mem_univ _)
    have heqL : ((u • b : B) : L) = ((∑ i : Fin pbL.dim, a i • tB ^ i.val : B) : L) := by
      rw [SetLike.val_smul, Algebra.smul_def, hrgen ⟨b, hb⟩, Finset.mul_sum]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, SubmonoidClass.coe_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hai : algebraMap A R (a i) = algebraMap A R u * rgen ⟨b, hb⟩ i := by
        simpa [Algebra.smul_def] using ha i
      rw [Algebra.smul_def, Algebra.smul_def,
        IsScalarTower.algebraMap_apply A R L, IsScalarTower.algebraMap_apply A R L,
        ← mul_assoc, ← map_mul, ← hai]
    have heqB : u • b = ∑ i : Fin pbL.dim, a i • tB ^ i.val := Subtype.ext heqL
    rw [heqB]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _) _
  have hu_cond : u ∈ (conductor A tB).comap (algebraMap A B) := by
    rw [Ideal.mem_comap, mem_conductor_iff]
    intro b
    rw [← Algebra.smul_def]
    have hb : b ∈ Submodule.span A (gens : Set B) := by rw [hgens]; trivial
    induction hb using Submodule.span_induction with
    | mem x hx => exact hu_in_adjoin x hx
    | zero => rw [smul_zero]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact Subalgebra.add_mem _ hx hy
    | smul a x _ hx =>
      rw [smul_comm]
      exact Subalgebra.smul_mem _ hx a
  have hu_not_I : u ∉ I := mem_primeCompl_iff.mp hu_mem
  by_contra hne_top
  have hle := IsMaximal.eq_of_le (inferInstance : I.IsMaximal) hne_top le_sup_right
  exact hu_not_I (hle ▸ Ideal.mem_sup_left hu_cond)

/-! ### Part 4: Wrapping Mathlib's Kummer-Dedekind theorem & simpler `p ∤ disc` criterion -/

private lemma kummer_dedekind_of_not_le_sq {A K L : Type}
    [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L]
    [IsDedekindDomain (integralClosure A L)]
    [Module.IsTorsionFree A (integralClosure A L)]
    (t : L) (ht : IsIntegral A t) (ht_gen : Algebra.adjoin K ({t} : Set L) = ⊤)
    (I : Ideal A) [I.IsMaximal] (hI_ne : I ≠ ⊥) :
    let B := integralClosure A L
    let tB : B := ⟨t, ht⟩
    let htB : IsIntegral A tB := (isIntegral_algebraMap_iff Subtype.val_injective).mp ht
    let d : A := Algebra.discr A (Algebra.adjoin.powerBasis' htB).basis
    ¬ Ideal.span {d} ≤ I ^ 2 →
    letI : Field (A ⧸ I) := Ideal.Quotient.field I
    let fbar : (A ⧸ I)[X] := (minpoly A tB).map (Ideal.Quotient.mk I)
    (conductor A tB).comap (algebraMap A B) ⊔ I = ⊤ ∧
    Nonempty (B ⧸ I.map (algebraMap A B) ≃+* (A ⧸ I)[X] ⧸ Ideal.span {fbar}) ∧
    (∃ e : {J : Ideal B | J ∈ normalizedFactors (I.map (algebraMap A B))} ≃
        {q : (A ⧸ I)[X] | q ∈ normalizedFactors fbar},
      (∀ q : {q : (A ⧸ I)[X] | q ∈ normalizedFactors fbar},
        emultiplicity (e.symm q).val (I.map (algebraMap A B)) =
          emultiplicity q.val fbar) ∧
      (∀ (q : (A ⧸ I)[X]) (hq : q ∈ normalizedFactors fbar) (Q : A[X]),
        Q.map (Ideal.Quotient.mk I) = q →
        (e.symm ⟨q, hq⟩).val =
          Ideal.span (I.map (algebraMap A B) ∪ {Polynomial.aeval tB Q}))) := by
  intro B tB htB d hnot_sq fbar
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  have hcop : (conductor A tB).comap (algebraMap A B) ⊔ I = ⊤ :=
    conductor_sup_eq_top_of_not_le_sq t ht ht_gen I hI_ne hnot_sq
  refine ⟨hcop, ⟨KummerDedekind.quotMapEquivQuotQuotMap hcop htB⟩, ?_⟩
  let e := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
    (inferInstance : I.IsMaximal) hI_ne hcop htB
  refine ⟨e, ?_, ?_⟩
  · intro q
    have h := KummerDedekind.emultiplicity_factors_map_eq_emultiplicity
      (inferInstance : I.IsMaximal) hI_ne hcop htB (e.symm q).2
    simpa [e] using h
  · intro q hq Q hQ
    have hQ' : Q.map (Ideal.Quotient.mk I) ∈
        normalizedFactors ((minpoly A tB).map (Ideal.Quotient.mk I)) := by rwa [hQ]
    have hres := KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk_symm_apply_eq_span
      (inferInstance : I.IsMaximal) hQ' hI_ne hcop htB
    simpa [e, hQ] using hres

private lemma mem_conductor_and_separable_of_not_mem {A K L : Type}
    [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L]
    [Module.IsTorsionFree A (integralClosure A L)]
    (t : L) (ht : IsIntegral A t) (ht_gen : Algebra.adjoin K ({t} : Set L) = ⊤)
    (I : Ideal A) [I.IsMaximal] :
    let B := integralClosure A L
    let tB : B := ⟨t, ht⟩
    let htB : IsIntegral A tB := (isIntegral_algebraMap_iff Subtype.val_injective).mp ht
    let pbA := Algebra.adjoin.powerBasis' htB
    let d : A := Algebra.discr A pbA.basis
    d ∉ I →
    letI : Field (A ⧸ I) := Ideal.Quotient.field I
    d ∈ (conductor A tB).comap (algebraMap A B) ∧
    ((minpoly A tB).map (Ideal.Quotient.mk I)).Separable := by
  intro B tB htB pbA d hd_not_mem
  obtain ⟨pbL, hgenL, _, hdiscr_eq⟩ := algebraMap_discr_powerBasis_eq t ht ht_gen
  refine ⟨?_, ?_⟩
  · rw [Ideal.mem_comap, mem_conductor_iff]
    intro b
    have hmemL : d • (b : L) ∈ Algebra.adjoin A ({t} : Set L) := by
      have h := Algebra.discr_mul_isIntegral_mem_adjoin (R := A) (K := K) (L := L)
        (B := pbL) (by rwa [hgenL]) b.2
      rw [← hdiscr_eq, hgenL, algebraMap_smul] at h
      exact h
    -- Transfer membership from Algebra.adjoin A {t} ⊆ L to Algebra.adjoin A {tB} ⊆ B
    have hsub : Algebra.adjoin A ({t} : Set L) ≤
        (Algebra.adjoin A ({tB} : Set B)).map (B.val) := by
      refine Algebra.adjoin_le ?_
      rintro _ rfl
      exact ⟨tB, Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩
    obtain ⟨w, hw, hweq⟩ := hsub hmemL
    have heqB : algebraMap A B d * b = w := Subtype.ext (by
      have hL : (algebraMap A B d * b : B).val = d • (b : L) := by
        change algebraMap A L d * (b : L) = d • (b : L)
        exact (Algebra.smul_def d (b : L)).symm
      exact hL.trans hweq.symm)
    rw [heqB]
    exact hw
  · exact discr_map_field_eq_zero_of_not_separable I (minpoly.monic htB)
      (Algebra.adjoin A ({tB} : Set B)) pbA (Algebra.adjoin.powerBasis'_minpoly_gen htB).symm hd_not_mem

private lemma main_general (A K L : Type) [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L] :
    let B := integralClosure A L
    letI : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
    letI : Module.IsTorsionFree A B :=
      ⟨fun a ha b₁ b₂ h =>
        mul_left_cancel₀ (a := algebraMap A B a) (fun h0 => by
          have ha0 : a = 0 := IsFractionRing.injective A K (a₁ := a) (a₂ := 0) <| by
            rw [map_zero]
            exact (map_eq_zero (algebraMap K L)).mp <| by
              rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A B L]
              simpa using congrArg (algebraMap B L) h0
          exact one_ne_zero (ha.1 (show a * (1 : A) = a * 0 by simp [ha0])))
        (by simpa [Algebra.smul_def] using h)⟩
    (∀ t : L, Algebra.adjoin K ({t} : Set L) = ⊤ →
      ∃ a : A, a ≠ 0 ∧ IsIntegral A (algebraMap A L a * t) ∧
        Algebra.adjoin K ({algebraMap A L a * t} : Set L) = ⊤) ∧
    (∀ (t : L) (ht : IsIntegral A t), Algebra.adjoin K ({t} : Set L) = ⊤ →
      let tB : B := ⟨t, ht⟩
      let htB : IsIntegral A tB :=
        (isIntegral_algebraMap_iff Subtype.val_injective).mp ht
      let d : A := Algebra.discr A (Algebra.adjoin.powerBasis' htB).basis
      let S2 : Set (Ideal A) := {I | I.IsMaximal ∧ Ideal.span {d} ≤ I ^ 2}
      let S1 : Set (Ideal A) := {I | I.IsMaximal ∧ d ∈ I}
      d ≠ 0 ∧ S2.Finite ∧ S1.Finite ∧ S2 ⊆ S1 ∧
      (∀ I : Ideal A, ∀ [I.IsMaximal], I ≠ ⊥ → ¬ Ideal.span {d} ≤ I ^ 2 →
        letI : Field (A ⧸ I) := Ideal.Quotient.field I
        let fbar : (A ⧸ I)[X] := (minpoly A tB).map (Ideal.Quotient.mk I)
        (conductor A tB).comap (algebraMap A B) ⊔ I = ⊤ ∧
        Nonempty (B ⧸ I.map (algebraMap A B) ≃+* (A ⧸ I)[X] ⧸ Ideal.span {fbar}) ∧
        (∃ e : {J : Ideal B | J ∈ normalizedFactors (I.map (algebraMap A B))} ≃
            {q : (A ⧸ I)[X] | q ∈ normalizedFactors fbar},
          (∀ q : {q : (A ⧸ I)[X] | q ∈ normalizedFactors fbar},
            emultiplicity (e.symm q).val (I.map (algebraMap A B)) =
              emultiplicity q.val fbar) ∧
          (∀ (q : (A ⧸ I)[X]) (hq : q ∈ normalizedFactors fbar) (Q : A[X]),
            Q.map (Ideal.Quotient.mk I) = q →
            (e.symm ⟨q, hq⟩).val =
              Ideal.span (I.map (algebraMap A B) ∪ {Polynomial.aeval tB Q})))) ∧
      (∀ I : Ideal A, ∀ [I.IsMaximal], I ≠ ⊥ → d ∉ I →
        letI : Field (A ⧸ I) := Ideal.Quotient.field I
        d ∈ (conductor A tB).comap (algebraMap A B) ∧
        ((minpoly A tB).map (Ideal.Quotient.mk I)).Separable)) := by
  refine ⟨fun t ht_gen => clear_denom t ht_gen, ?_⟩
  haveI : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  haveI : Module.IsTorsionFree A (integralClosure A L) :=
    torsionFree_of_tower (A := A) (K := K) (L := L)
  intro t ht ht_gen tB htB d S2 S1
  obtain ⟨pbL, _, _, hdiscr_eq⟩ := algebraMap_discr_powerBasis_eq t ht ht_gen
  have hd_ne : d ≠ 0 := by
    intro h0
    have := Algebra.discr_not_zero_of_basis K pbL.basis
    rw [← hdiscr_eq, show Algebra.discr A (Algebra.adjoin.powerBasis' htB).basis = 0 from h0,
      map_zero] at this
    exact this rfl
  have hS2_sub_S1 : S2 ⊆ S1 := by
    rintro I ⟨hmax, hle⟩
    refine ⟨hmax, ?_⟩
    exact (Ideal.pow_le_self (by norm_num : 2 ≠ 0)) (hle (Ideal.subset_span (Set.mem_singleton d)))
  have hS1_fin : S1.Finite := by
    have hsp_ne : (Ideal.span {d} : Ideal A) ≠ 0 := by
      intro h0; exact hd_ne (Ideal.span_singleton_eq_bot.mp h0)
    refine (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {d})).toFinset.finite_toSet.subset ?_
    rintro I ⟨hmax, hdI⟩
    have hI_prime : I.IsPrime := hmax.isPrime
    have hI_ne : I ≠ ⊥ := fun hbot => hd_ne (by simpa [hbot] using hdI)
    have hdvd : I ∣ Ideal.span {d} := Ideal.dvd_span_singleton.mpr hdI
    have hPrime : Prime I := Ideal.prime_of_isPrime hI_ne hI_prime
    have hmem : I ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {d}) :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hsp_ne).mpr ⟨hPrime, hdvd⟩
    exact Multiset.mem_toFinset.mpr hmem
  refine ⟨hd_ne, hS1_fin.subset hS2_sub_S1, hS1_fin, hS2_sub_S1, ?_, ?_⟩
  · intro I hmax hI_ne hnot_sq
    exact kummer_dedekind_of_not_le_sq t ht ht_gen I hI_ne hnot_sq
  · intro I hmax _ hd_not_mem
    exact mem_conductor_and_separable_of_not_mem t ht ht_gen I hd_not_mem

end OMA.S_mo_239233_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_239233_c2.main :=
  ⟨OMA.S_mo_239233_c2.Proof.parent_example,
   fun A K L _ _ _ _ _ _ _ _ _ _ _ =>
     OMA.S_mo_239233_c2.Proof.main_general A K L⟩

