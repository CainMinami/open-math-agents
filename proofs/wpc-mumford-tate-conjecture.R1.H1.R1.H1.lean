import OMAReductions.R_wpc_mumford_tate_conjecture_R1_H1_R1

-- Step wpc-mumford-tate-conjecture.R1.H1.R1.H1: hypothesis H1 of reduction wpc-mumford-tate-conjecture.R1.H1.R1
-- Credit: @walterreade

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture Matrix
open scoped AlgebraicGeometry CategoryTheory.MonObj IntermediateField

namespace OMA.Proof_wpc_mumford_tate_conjecture_R1_H1_R1_H1

noncomputable section

/-! ## Section 1: Period Lattice and Hodge Matrix for g = 1 -/

private lemma hodgeMatrix_mulVec {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z : ℂ) (x : Fin (2 * g) → ℝ) :
    (hodgeMatrix periods z).mulVec x =
      periods.symm (fun a => z * periods x a) := by
  have hcols :
      (hodgeMatrix periods z).mulVec x =
        ∑ j : Fin (2 * g), x j • periods.symm (fun a => z * periods (Pi.single j 1) a) := by
    funext i
    simp only [mulVec, dotProduct, hodgeMatrix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hx : x = ∑ j : Fin (2 * g), x j • Pi.single j (1 : ℝ) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hper :
      (fun a => z * periods x a) =
        ∑ j : Fin (2 * g), (x j : ℝ) • (fun a => z * periods (Pi.single j 1) a) := by
    have hx' : periods x = ∑ j : Fin (2 * g), (x j : ℝ) • periods (Pi.single j 1) := by
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul periods _ _
    funext a
    have ha : periods x a = ∑ j : Fin (2 * g), (x j : ℝ) * periods (Pi.single j 1) a := by
      rw [hx']
      simp [Finset.sum_apply, Pi.smul_apply]
    rw [ha, Finset.mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hcols, hper, map_sum]
  exact (Finset.sum_congr rfl fun j _ => map_smul periods.symm _ _).symm

private lemma hodgeMatrix_one {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) :
    hodgeMatrix periods 1 = 1 := by
  ext i j
  unfold hodgeMatrix
  have h := periods.symm_apply_apply (Pi.single j (1 : ℝ))
  simpa [one_mul, Matrix.one_apply, Pi.single_apply] using congrArg (fun v => v i) h

private lemma hodgeMatrix_add {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z w : ℂ) :
    hodgeMatrix periods (z + w) = hodgeMatrix periods z + hodgeMatrix periods w := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [add_mulVec, hodgeMatrix_mulVec, hodgeMatrix_mulVec, hodgeMatrix_mulVec, ← map_add]
  congr 1
  funext a
  simp [add_mul]

private lemma hodgeMatrix_smul_real {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (r : ℝ) (z : ℂ) :
    hodgeMatrix periods ((r : ℂ) * z) = r • hodgeMatrix periods z := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [smul_mulVec, hodgeMatrix_mulVec, hodgeMatrix_mulVec, ← map_smul]
  congr 1
  funext a
  simp [Complex.real_smul, mul_assoc]

private def period0 (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) : ℂ :=
  periods (Pi.single 0 1) 0

private def period1 (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) : ℂ :=
  periods (Pi.single 1 1) 0

private lemma period0_ne_zero (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    period0 periods ≠ 0 := by
  intro h
  have hvec : periods (Pi.single 0 1) = 0 := by
    funext a
    fin_cases a
    exact h
  have h0 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) = 0 := periods.injective (by simpa using hvec)
  have := congrArg (fun v => v 0) h0
  norm_num at this

private def periodTau (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) : ℂ :=
  period1 periods / period0 periods

private lemma periodTau_im_ne_zero (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    (periodTau periods).im ≠ 0 := by
  intro him
  have hreal : periodTau periods = ((periodTau periods).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  set r : ℝ := (periodTau periods).re
  have h1 : period1 periods = (r : ℂ) * period0 periods := by
    have h0 := period0_ne_zero periods
    unfold periodTau at hreal
    exact (div_eq_iff h0).mp hreal
  have hlin : periods (Pi.single 1 1 - r • Pi.single 0 1) = 0 := by
    rw [map_sub, map_smul]
    funext a
    fin_cases a
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul]
    exact sub_eq_zero.mpr h1
  have h0 : (Pi.single 1 (1 : ℝ) - r • Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) = 0 :=
    periods.injective (by simpa using hlin)
  have := congrArg (fun v => v 1) h0
  norm_num at this

private def periodT (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) : ℝ :=
  2 * (periodTau periods).re

private def periodD (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) : ℝ :=
  Complex.normSq (periodTau periods)

private lemma periodD_pos (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    0 < periodD periods := by
  unfold periodD
  rw [Complex.normSq_apply]
  have him := periodTau_im_ne_zero periods
  nlinarith [sq_nonneg (periodTau periods).re, sq_pos_of_ne_zero him]

private lemma periodT_sq_lt_four_mul_D (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    (periodT periods) ^ 2 < 4 * periodD periods := by
  unfold periodT periodD
  rw [Complex.normSq_apply]
  have him := periodTau_im_ne_zero periods
  nlinarith [sq_pos_of_ne_zero him]

private lemma periodTau_add_conj (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    periodTau periods + starRingEnd ℂ (periodTau periods) = (periodT periods : ℂ) := by
  unfold periodT
  apply Complex.ext <;> simp [two_mul]

private lemma periodTau_mul_conj (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    periodTau periods * starRingEnd ℂ (periodTau periods) = (periodD periods : ℂ) := by
  unfold periodD
  exact Complex.mul_conj (periodTau periods)

private lemma periodTau_sq (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    (periodTau periods) ^ 2 = (periodT periods : ℂ) * periodTau periods - (periodD periods : ℂ) := by
  have h1 := periodTau_add_conj periods
  have h2 := periodTau_mul_conj periods
  linear_combination periodTau periods * h1 - h2

private def periodJ (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -periodD periods; 1, periodT periods]

private lemma hodgeMatrix_tau (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    (hodgeMatrix (g := 1) periods (periodTau periods) : Matrix (Fin 2) (Fin 2) ℝ) =
      periodJ periods := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [hodgeMatrix_mulVec]
  apply periods.injective
  rw [periods.apply_symm_apply]
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hpx : periods x 0 = (x 0 : ℂ) * period0 periods + (x 1 : ℂ) * period1 periods := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]
    simp [period0, period1, Complex.real_smul]
  have hJmul : (periodJ periods).mulVec x =
      (-(periodD periods) * x 1) • Pi.single 0 1 + (x 0 + periodT periods * x 1) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [periodJ, mulVec, dotProduct, Fin.sum_univ_two]
  funext a
  fin_cases a
  change periodTau periods * periods x 0 = periods ((periodJ periods).mulVec x) 0
  rw [hpx, hJmul, map_add, map_smul, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  have h1 : period1 periods = periodTau periods * period0 periods := by
    unfold periodTau
    exact (div_mul_cancel₀ _ (period0_ne_zero periods)).symm
  have hsq := periodTau_sq periods
  change periodTau periods * ((x 0 : ℂ) * period0 periods + (x 1 : ℂ) * period1 periods) =
    (-(periodD periods) * x 1 : ℝ) * period0 periods +
      ((x 0 + periodT periods * x 1 : ℝ) : ℂ) * period1 periods
  push_cast
  rw [h1]
  linear_combination (x 1 : ℂ) * period0 periods * hsq

private lemma hodgeMatrix_real_linear (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) (u v : ℝ) :
    (hodgeMatrix (g := 1) periods ((u : ℂ) + (v : ℂ) * periodTau periods) : Matrix (Fin 2) (Fin 2) ℝ) =
      u • (1 : Matrix (Fin 2) (Fin 2) ℝ) + v • periodJ periods := by
  change hodgeMatrix (g := 1) periods ((u : ℂ) + (v : ℂ) * periodTau periods) =
    u • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) + v • periodJ periods
  rw [hodgeMatrix_add, hodgeMatrix_smul_real, show (u : ℂ) = (u : ℂ) * 1 by ring,
    hodgeMatrix_smul_real, hodgeMatrix_one, hodgeMatrix_tau]

/-! ## Section 2: Automorphisms of ℂ over Subfields -/

private def fractionRingEquivOfRingEquiv {R P : Type*} [CommRing R] [IsDomain R]
    [CommRing P] [IsDomain P] (e : R ≃+* P) : FractionRing R ≃+* FractionRing P :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors R) (T := nonZeroDivisors P)
    (FractionRing R) (FractionRing P) e (by
    ext x
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (map_ne_zero_iff e e.injective).mpr ha
    · intro hx
      exact ⟨e.symm x, (map_ne_zero_iff e.symm e.symm.injective).mpr hx, e.apply_symm_apply x⟩)

private lemma fractionRingEquivOfRingEquiv_algebraMap {R P : Type*} [CommRing R] [IsDomain R]
    [CommRing P] [IsDomain P] (e : R ≃+* P) (x : R) :
    fractionRingEquivOfRingEquiv e (algebraMap R (FractionRing R) x) =
      algebraMap P (FractionRing P) (e x) :=
  IsLocalization.ringEquivOfRingEquiv_eq (S := FractionRing R) (Q := FractionRing P) _ x

private lemma exists_algEquiv_complex_of_not_algebraic
    (K : Type*) [Field K] [Algebra K ℂ] {x : ℂ} (hx : ¬ IsAlgebraic K x) (n : ℕ) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, σ x = x + (n : ℂ) := by
  have hind : AlgebraicIndependent K ((↑) : ({x} : Set ℂ) → ℂ) := by
    have h1 : AlgebraicIndependent K (fun _ : Unit => x) :=
      algebraicIndependent_unique_type_iff.mpr hx
    have heq : ((↑) : ({x} : Set ℂ) → ℂ) = (fun _ : Unit => x) ∘ (fun _ : ({x} : Set ℂ) => ()) := by
      funext ⟨y, hy⟩; exact Set.mem_singleton_iff.mp hy
    rw [heq]
    exact h1.comp (fun _ : ({x} : Set ℂ) => ()) (fun a b _ => Subtype.ext (by
      rw [Set.mem_singleton_iff.mp a.2, Set.mem_singleton_iff.mp b.2]))
  obtain ⟨s, hxs, htb⟩ := exists_isTranscendenceBasis_superset hind
  have hxmem : x ∈ s := hxs (Set.mem_singleton x)
  have hs_ind : AlgebraicIndependent K ((↑) : s → ℂ) := htb.1
  let L : IntermediateField K ℂ := IntermediateField.adjoin K s
  haveI : Algebra.IsAlgebraic L ℂ := by
    have h : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → ℂ))) ℂ :=
      htb.isAlgebraic_field
    have hr : Set.range ((↑) : s → ℂ) = s := by ext z; simp
    change Algebra.IsAlgebraic (IntermediateField.adjoin K s) ℂ
    rwa [← hr]
  haveI : IsAlgClosure L ℂ :=
    { isAlgClosed := inferInstance
      isAlgebraic := inferInstance }
  -- Define K-algebra automorphism of MvPolynomial s K sending x ↦ x + n
  let x0 : s := ⟨x, hxmem⟩
  let f1 : s → MvPolynomial s K := fun y =>
    if y = x0 then MvPolynomial.X y + MvPolynomial.C (n : K) else MvPolynomial.X y
  let f2 : s → MvPolynomial s K := fun y =>
    if y = x0 then MvPolynomial.X y - MvPolynomial.C (n : K) else MvPolynomial.X y
  let φ1 : MvPolynomial s K →ₐ[K] MvPolynomial s K := MvPolynomial.aeval f1
  let φ2 : MvPolynomial s K →ₐ[K] MvPolynomial s K := MvPolynomial.aeval f2
  have h12 : φ1.comp φ2 = AlgHom.id K (MvPolynomial s K) := by
    apply MvPolynomial.algHom_ext
    intro y
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ1, φ2, MvPolynomial.aeval_X, f2]
    split_ifs with hy
    · subst hy
      simp [f1]
    · simp [f1, hy]
  have h21 : φ2.comp φ1 = AlgHom.id K (MvPolynomial s K) := by
    apply MvPolynomial.algHom_ext
    intro y
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ1, φ2, MvPolynomial.aeval_X, f1]
    split_ifs with hy
    · subst hy
      simp [f2]
    · simp [f2, hy]
  let ePoly : MvPolynomial s K ≃ₐ[K] MvPolynomial s K :=
    AlgEquiv.ofAlgHom φ1 φ2 h12 h21
  let eFrac : FractionRing (MvPolynomial s K) ≃+* FractionRing (MvPolynomial s K) :=
    fractionRingEquivOfRingEquiv ePoly.toRingEquiv
  have heq_range : Set.range ((↑) : s → ℂ) = s := by
    ext z; simp
  let eField : FractionRing (MvPolynomial s K) ≃ₐ[K] L :=
    hs_ind.aevalEquivField.trans (IntermediateField.equivOfEq (by rw [heq_range]))
  let eL : L ≃+* L := eField.symm.toRingEquiv.trans (eFrac.trans eField.toRingEquiv)
  let σ0 : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ eL
  have hσ0_L : ∀ a : L, σ0 (a : ℂ) = ((eL a : L) : ℂ) := fun a =>
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ eL a
  have heL_K : ∀ k : K, eL (algebraMap K L k) = algebraMap K L k := by
    intro k
    have h1 : eField.symm (algebraMap K L k) = algebraMap K _ k := AlgEquiv.commutes eField.symm k
    have h2 : eFrac (algebraMap K (FractionRing (MvPolynomial s K)) k) =
        algebraMap K (FractionRing (MvPolynomial s K)) k := by
      change eFrac (algebraMap (MvPolynomial s K) (FractionRing (MvPolynomial s K))
        (MvPolynomial.C k)) = _
      rw [fractionRingEquivOfRingEquiv_algebraMap]
      change algebraMap _ _ (ePoly (algebraMap K (MvPolynomial s K) k)) = _
      rw [AlgEquiv.commutes]
      rfl
    have h3 : eField (algebraMap K _ k) = algebraMap K L k := AlgEquiv.commutes eField k
    change eField (eFrac (eField.symm (algebraMap K L k))) = algebraMap K L k
    rw [h1, h2, h3]
  let σ : ℂ ≃ₐ[K] ℂ :=
    { σ0 with
      commutes' := fun k => by
        change σ0 ((algebraMap K L k : L) : ℂ) = ((algebraMap K L k : L) : ℂ)
        rw [hσ0_L, heL_K] }
  refine ⟨σ, ?_⟩
  let xL : L := ⟨x, IntermediateField.subset_adjoin K s hxmem⟩
  have hx_eq : eField (algebraMap (MvPolynomial s K) (FractionRing (MvPolynomial s K))
      (MvPolynomial.X x0)) = xL := by
    apply Subtype.ext
    change (hs_ind.aevalEquivField (algebraMap _ _ (MvPolynomial.X x0)) : ℂ) = x
    rw [hs_ind.aevalEquivField_algebraMap_apply_coe]
    simp [x0]
  have hx_symm : eField.symm xL =
      algebraMap (MvPolynomial s K) (FractionRing (MvPolynomial s K)) (MvPolynomial.X x0) :=
    eField.symm_apply_eq.mpr hx_eq.symm
  have heL_x : ((eL xL : L) : ℂ) = x + (n : ℂ) := by
    change (eField (eFrac (eField.symm xL)) : ℂ) = x + (n : ℂ)
    rw [hx_symm]
    change (eField (eFrac (algebraMap (MvPolynomial s K) _ (MvPolynomial.X x0))) : ℂ) = _
    rw [fractionRingEquivOfRingEquiv_algebraMap]
    change (hs_ind.aevalEquivField (algebraMap _ _ (ePoly (MvPolynomial.X x0))) : ℂ) = _
    rw [hs_ind.aevalEquivField_algebraMap_apply_coe]
    simp [ePoly, φ1, f1, x0]
  change σ0 (xL : ℂ) = x + (n : ℂ)
  rw [hσ0_L, heL_x]

private lemma isAlgebraic_of_finite_orbit
    (K : Type*) [Field K] [Algebra K ℂ] {x : ℂ}
    (hfin : Set.Finite (Set.range (fun σ : ℂ ≃ₐ[K] ℂ => σ x))) :
    IsAlgebraic K x := by
  by_contra hnot
  have hsub : Set.range (fun n : ℕ => x + (n : ℂ)) ⊆
      Set.range (fun σ : ℂ ≃ₐ[K] ℂ => σ x) := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_algEquiv_complex_of_not_algebraic K hnot n
    exact ⟨σ, hσ⟩
  have hinf : Set.Infinite (Set.range (fun n : ℕ => x + (n : ℂ))) := by
    apply Set.infinite_range_of_injective
    intro a b hab
    exact Nat.cast_injective (add_left_cancel hab)
  exact hinf (hfin.subset hsub)

private lemma exists_ringEquiv_complex_of_root_minpoly
    {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : Polynomial.aeval y (minpoly ℚ x) = 0) :
    ∃ σ : ℂ ≃+* ℂ, σ x = y := by
  have hxint : IsIntegral ℚ x := hx.isIntegral
  have hmin_eq : minpoly ℚ y = minpoly ℚ x := by
    have hdvd : minpoly ℚ y ∣ minpoly ℚ x := minpoly.dvd ℚ y hy
    have hirr : Irreducible (minpoly ℚ x) := minpoly.irreducible hxint
    have hne : ¬ IsUnit (minpoly ℚ y) := by
      have hyint : IsIntegral ℚ y := ⟨minpoly ℚ x, minpoly.monic hxint, hy⟩
      exact (minpoly.irreducible hyint).not_isUnit
    rcases hirr.dvd_iff.mp hdvd with hu | hassoc
    · exact (hne hu).elim
    · exact Polynomial.eq_of_monic_of_associated
        (minpoly.monic ⟨minpoly ℚ x, minpoly.monic hxint, hy⟩)
        (minpoly.monic hxint) hassoc.symm
  have hyint : IsIntegral ℚ y := ⟨minpoly ℚ x, minpoly.monic hxint, hy⟩
  let px := IntermediateField.adjoin.powerBasis hxint
  let py := IntermediateField.adjoin.powerBasis hyint
  have hpx_py : minpoly ℚ px.gen = minpoly ℚ py.gen := by
    have hgx : minpoly ℚ px.gen = minpoly ℚ x := by
      rw [IntermediateField.adjoin.powerBasis_gen]
      exact IntermediateField.minpoly_gen ℚ x
    have hgy : minpoly ℚ py.gen = minpoly ℚ y := by
      rw [IntermediateField.adjoin.powerBasis_gen]
      exact IntermediateField.minpoly_gen ℚ y
    rw [hgx, hgy, hmin_eq]
  let e0 : (ℚ⟮x⟯ : IntermediateField ℚ ℂ) ≃ₐ[ℚ] (ℚ⟮y⟯ : IntermediateField ℚ ℂ) :=
    px.equivOfMinpoly py hpx_py
  have he0_x : (e0 ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ : ℂ) = y := by
    have h := px.equivOfMinpoly_gen py hpx_py
    exact congrArg Subtype.val h
  obtain ⟨s, htbQ⟩ := exists_isTranscendenceBasis ℚ ℂ
  haveI : Algebra.IsAlgebraic ℚ (ℚ⟮x⟯ : IntermediateField ℚ ℂ) :=
    IntermediateField.isAlgebraic_adjoin (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hxint)
  haveI : Algebra.IsAlgebraic ℚ (ℚ⟮y⟯ : IntermediateField ℚ ℂ) :=
    IntermediateField.isAlgebraic_adjoin (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hyint)
  have htbX : IsTranscendenceBasis (ℚ⟮x⟯ : IntermediateField ℚ ℂ) ((↑) : s → ℂ) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ ℚ⟮x⟯).mp htbQ
  have htbY : IsTranscendenceBasis (ℚ⟮y⟯ : IntermediateField ℚ ℂ) ((↑) : s → ℂ) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ ℚ⟮y⟯).mp htbQ
  let LX : IntermediateField ℚ⟮x⟯ ℂ := IntermediateField.adjoin ℚ⟮x⟯ s
  let LY : IntermediateField ℚ⟮y⟯ ℂ := IntermediateField.adjoin ℚ⟮y⟯ s
  haveI : Algebra.IsAlgebraic LX ℂ := by
    have h : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ⟮x⟯ (Set.range ((↑) : s → ℂ))) ℂ :=
      htbX.isAlgebraic_field
    have hr : Set.range ((↑) : s → ℂ) = s := by ext z; simp
    change Algebra.IsAlgebraic (IntermediateField.adjoin ℚ⟮x⟯ s) ℂ
    rwa [← hr]
  haveI : Algebra.IsAlgebraic LY ℂ := by
    have h : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ⟮y⟯ (Set.range ((↑) : s → ℂ))) ℂ :=
      htbY.isAlgebraic_field
    have hr : Set.range ((↑) : s → ℂ) = s := by ext z; simp
    change Algebra.IsAlgebraic (IntermediateField.adjoin ℚ⟮y⟯ s) ℂ
    rwa [← hr]
  haveI : IsAlgClosure LX ℂ := ⟨inferInstance, inferInstance⟩
  haveI : IsAlgClosure LY ℂ := ⟨inferInstance, inferInstance⟩
  have heq_range : Set.range ((↑) : s → ℂ) = s := by ext z; simp
  let ePoly : MvPolynomial s ℚ⟮x⟯ ≃+* MvPolynomial s ℚ⟮y⟯ :=
    MvPolynomial.mapEquiv s e0.toRingEquiv
  let eFrac : FractionRing (MvPolynomial s ℚ⟮x⟯) ≃+* FractionRing (MvPolynomial s ℚ⟮y⟯) :=
    fractionRingEquivOfRingEquiv ePoly
  let eFX : FractionRing (MvPolynomial s ℚ⟮x⟯) ≃ₐ[ℚ⟮x⟯] LX :=
    htbX.1.aevalEquivField.trans (IntermediateField.equivOfEq (by rw [heq_range]))
  let eFY : FractionRing (MvPolynomial s ℚ⟮y⟯) ≃ₐ[ℚ⟮y⟯] LY :=
    htbY.1.aevalEquivField.trans (IntermediateField.equivOfEq (by rw [heq_range]))
  let eL : LX ≃+* LY := eFX.symm.toRingEquiv.trans (eFrac.trans eFY.toRingEquiv)
  let σ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ eL
  refine ⟨σ, ?_⟩
  let xQ : ℚ⟮x⟯ := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have h1 : eFX.symm (algebraMap ℚ⟮x⟯ LX xQ) = algebraMap ℚ⟮x⟯ _ xQ :=
    AlgEquiv.commutes eFX.symm xQ
  have h2 : eFrac (algebraMap ℚ⟮x⟯ (FractionRing (MvPolynomial s ℚ⟮x⟯)) xQ) =
      algebraMap ℚ⟮y⟯ (FractionRing (MvPolynomial s ℚ⟮y⟯)) (e0 xQ) := by
    change eFrac (algebraMap (MvPolynomial s ℚ⟮x⟯) _ (MvPolynomial.C xQ)) = _
    rw [fractionRingEquivOfRingEquiv_algebraMap]
    change algebraMap (MvPolynomial s ℚ⟮y⟯) _ (MvPolynomial.map e0.toRingHom (MvPolynomial.C xQ)) = _
    rw [MvPolynomial.map_C]
    rfl
  have h3 : eFY (algebraMap ℚ⟮y⟯ _ (e0 xQ)) = algebraMap ℚ⟮y⟯ LY (e0 xQ) :=
    AlgEquiv.commutes eFY (e0 xQ)
  have hσL := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ eL (algebraMap ℚ⟮x⟯ LX xQ)
  have hLHS : algebraMap LX ℂ (algebraMap ℚ⟮x⟯ LX xQ) = x := rfl
  have hRHS : algebraMap LY ℂ (eL (algebraMap ℚ⟮x⟯ LX xQ)) = y := by
    change ((eFY (eFrac (eFX.symm (algebraMap ℚ⟮x⟯ LX xQ))) : LY) : ℂ) = y
    rw [h1, h2, h3]
    exact he0_x
  rw [← hLHS, hσL, hRHS]

/-! ## Section 3: Non-CM Case (t ∉ ℚ or d ∉ ℚ) -/

private lemma mvPoly_zero_of_eval_eq_zero_of_ne_zero
    {α : Type*} [Finite α] (p q : MvPolynomial α ℂ) (hq : q ≠ 0)
    (h : ∀ v : α → ℂ, MvPolynomial.eval v q ≠ 0 → MvPolynomial.eval v p = 0) :
    p = 0 := by
  have hpq : p * q = 0 := by
    apply MvPolynomial.funext
    intro v
    simp only [map_mul, map_zero]
    by_cases hv : MvPolynomial.eval v q = 0
    · simp [hv]
    · simp [h v hv]
  exact (mul_eq_zero.mp hpq).resolve_right hq

private lemma poly_two_zero_of_real_nonzero (g : MvPolynomial (Fin 2) ℂ)
    (h : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → MvPolynomial.eval ![(u : ℂ), (v : ℂ)] g = 0) :
    g = 0 := by
  let e := MvPolynomial.finSuccEquiv ℂ 1
  suffices h0 : e g = 0 by exact e.injective (by simpa using h0)
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinf : Set.Infinite {z : MvPolynomial (Fin 1) ℂ | ∃ u : ℝ, u ≠ 0 ∧ z = MvPolynomial.C (u : ℂ)} := by
    have hinj : Function.Injective (fun n : ℕ => (MvPolynomial.C (((n + 1 : ℕ) : ℝ) : ℂ) : MvPolynomial (Fin 1) ℂ)) := by
      intro a b hab
      have := Complex.ofReal_injective (MvPolynomial.C_injective (Fin 1) ℂ hab)
      exact Nat.succ.inj (Nat.cast_injective this)
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨n, rfl⟩
      exact ⟨(n + 1 : ℕ), Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n), rfl⟩)
  refine hinf.mono ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [Set.mem_setOf_eq, Polynomial.IsRoot.def]
  -- Now (e g).eval (C u) is in MvPolynomial (Fin 1) ℂ, vanishing on all real v
  let p1 : MvPolynomial (Fin 1) ℂ := (e g).eval (MvPolynomial.C (u : ℂ))
  have hp1 : ∀ v : ℝ, MvPolynomial.eval ![ (v : ℂ) ] p1 = 0 := by
    intro v
    have hev := h u v (Or.inl hu)
    have hcomp : MvPolynomial.eval ![ (v : ℂ) ] p1 = MvPolynomial.eval ![(u : ℂ), (v : ℂ)] g := by
      have hvec : ![(u : ℂ), (v : ℂ)] = Fin.cons (u : ℂ) ![(v : ℂ)] := by
        ext i; fin_cases i <;> rfl
      rw [hvec, MvPolynomial.eval_eq_eval_mv_eval']
      dsimp only [p1, e]
      rw [← Polynomial.eval_map_apply, MvPolynomial.eval_C]
    rw [hcomp, hev]
  let e1 := MvPolynomial.finSuccEquiv ℂ 0
  suffices h1 : e1 p1 = 0 by exact e1.injective (by simpa using h1)
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinf2 : Set.Infinite {z : MvPolynomial (Fin 0) ℂ | ∃ v : ℝ, z = MvPolynomial.C (v : ℂ)} := by
    have hinj : Function.Injective (fun n : ℕ => (MvPolynomial.C ((n : ℝ) : ℂ) : MvPolynomial (Fin 0) ℂ)) := by
      intro a b hab
      have := MvPolynomial.C_injective (Fin 0) ℂ hab
      exact Nat.cast_injective (Complex.ofReal_injective this)
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨n, rfl⟩; exact ⟨(n : ℝ), rfl⟩)
  refine hinf2.mono ?_
  rintro _ ⟨v, rfl⟩
  rw [Set.mem_setOf_eq, Polynomial.IsRoot.def]
  have hfin0 : ∀ c : MvPolynomial (Fin 0) ℂ, MvPolynomial.eval Fin.elim0 c = 0 → c = 0 := by
    intro c hc
    apply MvPolynomial.funext
    intro w
    have hw : w = Fin.elim0 := funext fun i => i.elim0
    rw [hw, hc, map_zero]
  apply hfin0
  have hcomp2 : MvPolynomial.eval Fin.elim0 ((e1 p1).eval (MvPolynomial.C (v : ℂ))) =
      MvPolynomial.eval ![(v : ℂ)] p1 := by
    have hvec : ![(v : ℂ)] = Fin.cons (v : ℂ) Fin.elim0 := by
      ext i; fin_cases i; rfl
    rw [hvec, MvPolynomial.eval_eq_eval_mv_eval']
    dsimp only [e1]
    rw [← Polynomial.eval_map_apply, MvPolynomial.eval_C]
  rw [hcomp2]
  exact hp1 v

private lemma satisfiesEquations_map_ringEquiv {n : ℕ}
    (equations : Set (EntryPolynomial n ℚ)) (σ : ℂ ≃+* ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    satisfiesEquations equations (M.map σ) ↔ satisfiesEquations equations M := by
  have hσQ : ∀ q : ℚ, σ (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q := fun q => map_ratCast σ q
  have h1 : ∀ f : EntryPolynomial n ℚ,
      MvPolynomial.aeval (fun ij : Fin n × Fin n => σ (M ij.1 ij.2)) f =
        σ (MvPolynomial.aeval (fun ij : Fin n × Fin n => M ij.1 ij.2) f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C q => simp [hσQ]
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X p ij ih => simp [ih]
  constructor <;> intro h f hf
  · have := h f hf
    unfold zeroAtMatrix at this ⊢
    change MvPolynomial.aeval (fun ij : Fin n × Fin n => σ (M ij.1 ij.2)) f = 0 at this
    rw [h1] at this
    exact σ.injective (by simpa using this)
  · unfold zeroAtMatrix
    change MvPolynomial.aeval (fun ij : Fin n × Fin n => σ (M ij.1 ij.2)) f = 0
    rw [h1, h f hf, map_zero]

private lemma zeroAtMatrix_of_entryPoly_zero {n : ℕ} {F : Type*} [Field F] [Algebra ℚ F]
    {f : EntryPolynomial n ℚ} (hf : f = 0) (M : Matrix (Fin n) (Fin n) F) :
    zeroAtMatrix f M := by
  subst hf
  simp [zeroAtMatrix]

private lemma entryPoly_eq_zero_of_complex_eval_zero {n : ℕ} (f : EntryPolynomial n ℚ)
    (h : ∀ M : Matrix (Fin n) (Fin n) ℂ, zeroAtMatrix f M) : f = 0 := by
  have hmap : MvPolynomial.map (algebraMap ℚ ℂ) f = 0 := by
    apply MvPolynomial.funext
    intro v
    have hM := h (fun i j => v (i, j))
    unfold zeroAtMatrix at hM
    rw [MvPolynomial.eval_map]
    simpa [MvPolynomial.aeval_def] using hM
  exact MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective (by simpa using hmap)

private lemma exists_three_conjugates_of_not_quad (τ : ℂ) (him : τ.im ≠ 0)
    (hnot : ¬ (∃ qt : ℚ, (qt : ℝ) = 2 * τ.re) ∨ ¬ (∃ qd : ℚ, (qd : ℝ) = Complex.normSq τ)) :
    ∃ w : ℂ, w ≠ τ ∧ w ≠ starRingEnd ℂ τ ∧ ∃ σ : ℂ ≃+* ℂ, σ τ = w := by
  by_cases halg : IsAlgebraic ℚ τ
  · have hint : IsIntegral ℚ τ := halg.isIntegral
    set p := minpoly ℚ τ
    have hdeg3 : 3 ≤ p.natDegree := by
      by_contra hlt
      push Not at hlt
      have hpos : 1 ≤ p.natDegree := minpoly.natDegree_pos hint
      have hne1 : p.natDegree ≠ 1 := by
        intro h1
        have hmon : p.Monic := minpoly.monic hint
        have hlin : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · change p.coeff 1 = (Polynomial.X + Polynomial.C (p.coeff 0)).coeff 1
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
            rw [← h1]
            exact hmon.leadingCoeff
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
            have hX : (Polynomial.X : Polynomial ℚ).coeff (k + 2) = 0 := by
              rw [Polynomial.coeff_X]; simp
            rw [hX, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2)]
        have hroot : Polynomial.aeval τ p = 0 := minpoly.aeval ℚ τ
        rw [hlin] at hroot
        simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
        have hτ : τ = ((-(p.coeff 0 : ℝ)) : ℂ) := by
          have : τ = -(algebraMap ℚ ℂ (p.coeff 0)) := eq_neg_of_add_eq_zero_left hroot
          simpa using this
        have : τ.im = 0 := by rw [hτ]; simp
        exact him this
      have hdeg2 : p.natDegree = 2 := by omega
      have hmon : p.Monic := minpoly.monic hint
      let b : ℚ := p.coeff 1
      let c : ℚ := p.coeff 0
      have hquad : p = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
        ext k
        rcases k with _ | _ | _ | k
        · simp [c]
        · simp [b, Polynomial.coeff_X_pow]
        · change p.coeff 2 = (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).coeff 2
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero]
          have h12 : (1 : ℕ) ≠ 2 := by decide
          rw [if_neg h12, mul_zero, add_zero, ← hdeg2]
          exact hmon.leadingCoeff
        · change p.coeff (k + 3) =
            (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).coeff (k + 3)
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
            Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero]
          have hne2 : k + 3 ≠ 2 := by omega
          have hne1 : 1 ≠ k + 3 := by omega
          rw [if_neg hne2, if_neg hne1, mul_zero, add_zero,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 3)]
      have hroot : τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 := by
        have hr : Polynomial.aeval τ p = 0 := minpoly.aeval ℚ τ
        rw [hquad] at hr
        simpa using hr
      have hroot_conj : (starRingEnd ℂ τ) ^ 2 + (b : ℂ) * starRingEnd ℂ τ + (c : ℂ) = 0 := by
        have := congrArg (starRingEnd ℂ) hroot
        simpa using this
      have hne_conj : τ ≠ starRingEnd ℂ τ := by
        intro heq
        have h1 := congrArg Complex.im heq
        simp only [Complex.conj_im] at h1
        exact him (by linarith)
      have hdiff : (τ - starRingEnd ℂ τ) * (τ + starRingEnd ℂ τ + (b : ℂ)) = 0 := by
        linear_combination hroot - hroot_conj
      have hsum : τ + starRingEnd ℂ τ = -(b : ℂ) := by
        have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_conj)
        linear_combination this
      have hprod : τ * starRingEnd ℂ τ = (c : ℂ) := by
        linear_combination -hroot + τ * hsum
      have ht : ((-b : ℚ) : ℝ) = 2 * τ.re := by
        have := congrArg Complex.re hsum
        simp [two_mul] at this ⊢
        linarith
      have hd : (c : ℝ) = Complex.normSq τ := by
        have := congrArg Complex.re hprod
        rw [Complex.mul_conj] at this
        simpa using this.symm
      rcases hnot with ht' | hd'
      · exact ht' ⟨-b, ht⟩
      · exact hd' ⟨c, hd⟩
    have hsep : (p.map (algebraMap ℚ ℂ)).Separable :=
      (minpoly.irreducible hint).separable.map
    have hsplits : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
    have hcard : (p.map (algebraMap ℚ ℂ)).roots.toFinset.card = p.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        Polynomial.splits_iff_card_roots.mp hsplits, Polynomial.natDegree_map]
    have hgt2 : 2 < (p.map (algebraMap ℚ ℂ)).roots.toFinset.card := by omega
    have hex : ∃ w ∈ (p.map (algebraMap ℚ ℂ)).roots.toFinset, w ∉ ({τ, starRingEnd ℂ τ} : Finset ℂ) := by
      by_contra hall
      push Not at hall
      have hle := Finset.card_le_card hall
      have h2 : ({τ, starRingEnd ℂ τ} : Finset ℂ).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨w, hw_mem, hw_not⟩ := hex
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hw_mem
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_complex_of_root_minpoly halg hw_mem
    exact ⟨w, hw_not.1, hw_not.2, σ, hσ⟩
  · -- Transcendental case: τ + 1, τ + 2 are conjugates; at least one ≠ τ̄
    obtain ⟨σ1, hσ1⟩ := exists_algEquiv_complex_of_not_algebraic ℚ halg 1
    obtain ⟨σ2, hσ2⟩ := exists_algEquiv_complex_of_not_algebraic ℚ halg 2
    by_cases h1 : τ + 1 = starRingEnd ℂ τ
    · refine ⟨τ + 2, by intro h; norm_num at h, ?_, σ2.toRingEquiv, by simpa using hσ2⟩
      intro h2
      have : (1 : ℂ) = 2 := by linear_combination -h2 + h1
      norm_num at this
    · refine ⟨τ + 1, by intro h; norm_num at h, h1, σ1.toRingEquiv, by simpa using hσ1⟩

private lemma exists_distinct_td_conjugate (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ))
    (hnot : ¬ (∃ qt : ℚ, (qt : ℝ) = periodT periods) ∨
      ¬ (∃ qd : ℚ, (qd : ℝ) = periodD periods)) :
    ∃ σ : ℂ ≃+* ℂ,
      σ (periodT periods : ℂ) ≠ (periodT periods : ℂ) ∨
        σ (periodD periods : ℂ) ≠ (periodD periods : ℂ) := by
  have hmove : ∀ r : ℝ, ¬ (∃ q : ℚ, (q : ℝ) = r) → ∃ σ : ℂ ≃+* ℂ, σ (r : ℂ) ≠ (r : ℂ) := by
    intro r hr
    by_cases halg : IsAlgebraic ℚ (r : ℂ)
    · have hint : IsIntegral ℚ (r : ℂ) := halg.isIntegral
      set p := minpoly ℚ (r : ℂ)
      have hdeg2 : 2 ≤ p.natDegree := by
        by_contra hlt
        push Not at hlt
        have hpos : 1 ≤ p.natDegree := minpoly.natDegree_pos hint
        have h1 : p.natDegree = 1 := by omega
        have hmon : p.Monic := minpoly.monic hint
        have hlin : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · change p.coeff 1 = (Polynomial.X + Polynomial.C (p.coeff 0)).coeff 1
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
            rw [← h1]
            exact hmon.leadingCoeff
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
            have hX : (Polynomial.X : Polynomial ℚ).coeff (k + 2) = 0 := by
              rw [Polynomial.coeff_X]; simp
            rw [hX, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2)]
        have hroot : Polynomial.aeval (r : ℂ) p = 0 := minpoly.aeval ℚ (r : ℂ)
        rw [hlin] at hroot
        simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
        have : (r : ℂ) = ((-(p.coeff 0) : ℚ) : ℝ) := by
          have h := eq_neg_of_add_eq_zero_left hroot
          simpa using h
        exact hr ⟨-p.coeff 0, (Complex.ofReal_injective this).symm⟩
      have hsep : (p.map (algebraMap ℚ ℂ)).Separable :=
        (minpoly.irreducible hint).separable.map
      have hsplits : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
      have hcard : (p.map (algebraMap ℚ ℂ)).roots.toFinset.card = p.natDegree := by
        rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
          Polynomial.splits_iff_card_roots.mp hsplits, Polynomial.natDegree_map]
      have hgt1 : 1 < (p.map (algebraMap ℚ ℂ)).roots.toFinset.card := by omega
      obtain ⟨w, hw_mem, hw_ne⟩ :
          ∃ w ∈ (p.map (algebraMap ℚ ℂ)).roots.toFinset, w ≠ (r : ℂ) := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card (show (p.map (algebraMap ℚ ℂ)).roots.toFinset ⊆ {(r : ℂ)} from
          fun z hz => Finset.mem_singleton.mpr (hall z hz))
        simp at hle
        omega
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hw_mem
      obtain ⟨σ, hσ⟩ := exists_ringEquiv_complex_of_root_minpoly halg hw_mem
      exact ⟨σ, by rw [hσ]; exact hw_ne⟩
    · obtain ⟨σ, hσ⟩ := exists_algEquiv_complex_of_not_algebraic ℚ halg 1
      refine ⟨σ.toRingEquiv, ?_⟩
      change σ (r : ℂ) ≠ (r : ℂ)
      rw [hσ]
      intro h; norm_num at h
  rcases hnot with ht | hd
  · obtain ⟨σ, hσ⟩ := hmove _ ht
    exact ⟨σ, Or.inl hσ⟩
  · obtain ⟨σ, hσ⟩ := hmove _ hd
    exact ⟨σ, Or.inr hσ⟩

private lemma bruhat_upper_eq (G A : Matrix (Fin 2) (Fin 2) ℂ)
    (hG10 : G 1 0 ≠ 0) (hGdet : G.det ≠ 0) (hA10 : A 1 0 ≠ 0) :
    let a : ℂ := A 1 0 / G 1 0
    let b : ℂ := (A 0 0 * A 1 1 - A 0 1 * A 1 0) / (a * G.det)
    let y' : ℂ := (A 1 1 - b * G 1 1) / G 1 0
    let x : ℂ := (A 0 0 / a - G 0 0) / G 1 0
    !![(1 : ℂ), x; 0, 1] * G * !![a, y'; 0, b] = A := by
  intro a b y' x
  have hGd : G.det = G 0 0 * G 1 1 - G 0 1 * G 1 0 := Matrix.det_fin_two G
  have ha : a ≠ 0 := div_ne_zero hA10 hG10
  have haG : a * G 1 0 = A 1 0 := div_mul_cancel₀ _ hG10
  have hbG : b * (a * G.det) = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
    div_mul_cancel₀ _ (mul_ne_zero ha hGdet)
  have hyG : y' * G 1 0 = A 1 1 - b * G 1 1 := div_mul_cancel₀ _ hG10
  have hxG : x * G 1 0 = A 0 0 / a - G 0 0 := div_mul_cancel₀ _ hG10
  have hxGa : x * G 1 0 * a = A 0 0 - G 0 0 * a := by
    rw [hxG, sub_mul, div_mul_cancel₀ _ ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp only; simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one])
  · linear_combination hxGa
  · apply mul_right_cancel₀ (mul_ne_zero ha hG10)
    linear_combination (a * G 0 0 + x * G 1 0 * a) * hyG + A 1 1 * hxGa +
      a * b * hGd - hbG - A 0 1 * haG
  · linear_combination haG
  · linear_combination hyG

private lemma bruhat_lower_eq (G A : Matrix (Fin 2) (Fin 2) ℂ)
    (hG01 : G 0 1 ≠ 0) (hGdet : G.det ≠ 0) (hA01 : A 0 1 ≠ 0) :
    let b : ℂ := A 0 1 / G 0 1
    let a : ℂ := (A 0 0 * A 1 1 - A 0 1 * A 1 0) / (b * G.det)
    let y' : ℂ := (A 0 0 - a * G 0 0) / G 0 1
    let x : ℂ := (A 1 1 / b - G 1 1) / G 0 1
    !![(1 : ℂ), 0; x, 1] * G * !![a, 0; y', b] = A := by
  intro b a y' x
  have hGd : G.det = G 0 0 * G 1 1 - G 0 1 * G 1 0 := Matrix.det_fin_two G
  have hb : b ≠ 0 := div_ne_zero hA01 hG01
  have hbG : b * G 0 1 = A 0 1 := div_mul_cancel₀ _ hG01
  have haG : a * (b * G.det) = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
    div_mul_cancel₀ _ (mul_ne_zero hb hGdet)
  have hyG : y' * G 0 1 = A 0 0 - a * G 0 0 := div_mul_cancel₀ _ hG01
  have hxG : x * G 0 1 = A 1 1 / b - G 1 1 := div_mul_cancel₀ _ hG01
  have hxGb : x * G 0 1 * b = A 1 1 - G 1 1 * b := by
    rw [hxG, sub_mul, div_mul_cancel₀ _ hb]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp only; simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one])
  · linear_combination hyG
  · linear_combination hbG
  · apply mul_right_cancel₀ (mul_ne_zero hb hG01)
    linear_combination (b * G 1 1 + x * G 0 1 * b) * hyG + A 0 0 * hxGb +
      a * b * hGd - haG - A 1 0 * hbG
  · linear_combination hxGb

set_option maxHeartbeats 600000 in
private lemma nonCM_isMTPoint (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ))
    (ℓ : ℕ) [Fact ℓ.Prime]
    (hnot : ¬ (∃ qt : ℚ, (qt : ℝ) = periodT periods) ∨
      ¬ (∃ qd : ℚ, (qd : ℝ) = periodD periods))
    (M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ])) :
    isMTPoint (2 * 1) (hodgeMatrix periods) ℓ M := by
  intro equations ⟨H, hH⟩ hhod f hf
  -- Step 1: Every invertible complex linear combination u*I + v*J lies in H
  set τ : ℂ := periodTau periods
  set τb : ℂ := starRingEnd ℂ τ
  set t : ℝ := periodT periods
  set d : ℝ := periodD periods
  let JC : Matrix (Fin 2) (Fin 2) ℂ := (periodJ periods).map Complex.ofReal
  have hJC_eq : JC = !![(0 : ℂ), -(d : ℂ); (1 : ℂ), (t : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [JC, periodJ, t, d]
  have hmem_T : ∀ (u v : ℂ) (hdet : (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + v • JC).det ≠ 0),
      Matrix.GeneralLinearGroup.mkOfDetNeZero (u • 1 + v • JC) hdet ∈ H := by
    intro u v hdet
    rw [hH]
    intro p hp
    -- Build 2-variable complex polynomial g(U, V) = p(U*1 + V*JC)
    let entryUV : Fin 2 × Fin 2 → MvPolynomial (Fin 2) ℂ := fun ij =>
      match ij with
      | (0, 0) => MvPolynomial.X 0
      | (0, 1) => MvPolynomial.C (-(d : ℂ)) * MvPolynomial.X 1
      | (1, 0) => MvPolynomial.X 1
      | (1, 1) => MvPolynomial.X 0 + MvPolynomial.C (t : ℂ) * MvPolynomial.X 1
    let g : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval entryUV (MvPolynomial.map (algebraMap ℚ ℂ) p)
    have hgeval_gen : ∀ (q : EntryPolynomial 2 ℚ) (a b : ℂ),
        MvPolynomial.eval ![a, b] (MvPolynomial.aeval entryUV (MvPolynomial.map (algebraMap ℚ ℂ) q)) =
        MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 => (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • JC) ij.1 ij.2) q := by
      intro q a b
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p₁ ij ih =>
        rw [map_mul, map_mul, map_mul, map_mul, ih]
        congr 1
        rcases ij with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [entryUV, hJC_eq] <;> ring
    have hgeval : ∀ a b : ℂ, MvPolynomial.eval ![a, b] g =
        MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 => (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • JC) ij.1 ij.2) p :=
      hgeval_gen p
    have hg0 : g = 0 := by
      apply poly_two_zero_of_real_nonzero
      intro a b hab
      rw [hgeval]
      have hz : (a : ℂ) + (b : ℂ) * τ ≠ 0 := by
        intro hz0
        have him := congrArg Complex.im hz0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_add, zero_mul, add_zero, Complex.zero_im] at him
        have hb0 : b = 0 := (mul_eq_zero.mp him).resolve_right (periodTau_im_ne_zero periods)
        subst hb0
        simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_eq_zero] at hz0
        exact hab.elim (fun ha => ha hz0) (fun hb => hb rfl)
      have hreal := (hhod _ hz).2 p hp
      rw [hodgeMatrix_real_linear] at hreal
      unfold zeroAtMatrix at hreal
      have hmap_gen : ∀ q : EntryPolynomial 2 ℚ,
          MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 =>
            ((a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (b : ℂ) • JC) ij.1 ij.2) q =
          Complex.ofReal (MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 =>
            (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • periodJ periods) ij.1 ij.2) q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C r => simp
        | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, Complex.ofReal_add, ih₁, ih₂]
        | mul_X p₁ ij ih =>
          rw [map_mul, map_mul, Complex.ofReal_mul, ih]
          congr 1
          rcases ij with ⟨i, j⟩
          fin_cases i <;> fin_cases j <;> simp [JC, hJC_eq, periodJ, t, d]
      rw [hmap_gen p, hreal, Complex.ofReal_zero]
    unfold zeroAtMatrix
    change MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 =>
      (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + v • JC) ij.1 ij.2) p = 0
    rw [← hgeval, hg0, map_zero]
  -- Step 2: H is invariant under Aut(ℂ/ℚ)
  have hH_map : ∀ (σ : ℂ ≃+* ℂ) (g : Matrix.GeneralLinearGroup (Fin 2) ℂ),
      g ∈ H → Matrix.GeneralLinearGroup.map σ.toRingHom g ∈ H := by
    intro σ g hg
    rw [hH] at hg ⊢
    exact (satisfiesEquations_map_ringEquiv equations σ g.val).mpr hg
  -- Step 3: Conjugate by eigenbasis P = !![-τb, -τ; 1, 1]
  have hτ_ne : τ ≠ τb := by
    intro heq
    have := congrArg Complex.im heq
    simp [τb] at this
    exact periodTau_im_ne_zero periods (by linarith)
  let Pmat : Matrix (Fin 2) (Fin 2) ℂ := !![-τb, -τ; 1, 1]
  have hPdet : Pmat.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [Pmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.head_fin_const]
    intro h
    apply hτ_ne
    linear_combination h
  let Pgl : Matrix.GeneralLinearGroup (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPdet
  -- Conjugate subgroup K0 = Pgl⁻¹ * H * Pgl contains all invertible diagonal matrices
  let inK : Matrix (Fin 2) (Fin 2) ℂ → Prop := fun A =>
    ∃ hA : A.det ≠ 0, Pgl * Matrix.GeneralLinearGroup.mkOfDetNeZero A hA * Pgl⁻¹ ∈ H
  have hK_mul : ∀ {A B : Matrix (Fin 2) (Fin 2) ℂ}, inK A → inK B → inK (A * B) := by
    rintro A B ⟨hA, hAH⟩ ⟨hB, hBH⟩
    have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
    refine ⟨hAB, ?_⟩
    have heq : Pgl * Matrix.GeneralLinearGroup.mkOfDetNeZero (A * B) hAB * Pgl⁻¹ =
        (Pgl * Matrix.GeneralLinearGroup.mkOfDetNeZero A hA * Pgl⁻¹) *
        (Pgl * Matrix.GeneralLinearGroup.mkOfDetNeZero B hB * Pgl⁻¹) := by
      apply Units.ext
      simp [Matrix.mul_assoc]
    rw [heq]
    exact H.mul_mem hAH hBH
  have hK_inv : ∀ {A : Matrix (Fin 2) (Fin 2) ℂ}, inK A → inK A⁻¹ := by
    rintro A ⟨hA, hAH⟩
    have hAi : A⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hA
    refine ⟨hAi, ?_⟩
    have hmul : (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)⁻¹ =
        Matrix.GeneralLinearGroup.mkOfDetNeZero A⁻¹ hAi := by
      apply Units.ext
      change (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)⁻¹.val = A⁻¹
      have h1 : A * (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)⁻¹.val = 1 :=
        congrArg Units.val (mul_inv_cancel (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA))
      have h2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
      calc (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)⁻¹.val
          = (A⁻¹ * A) * (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)⁻¹.val := by rw [h2, Matrix.one_mul]
        _ = A⁻¹ * (A * (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)⁻¹.val) := by rw [Matrix.mul_assoc]
        _ = A⁻¹ := by rw [h1, Matrix.mul_one]
    have heq : Pgl * Matrix.GeneralLinearGroup.mkOfDetNeZero A⁻¹ hAi * Pgl⁻¹ =
        (Pgl * Matrix.GeneralLinearGroup.mkOfDetNeZero A hA * Pgl⁻¹)⁻¹ := by
      rw [← hmul]
      group
    rw [heq]
    exact H.inv_mem hAH
  have hK_conj : ∀ (σ : ℂ ≃+* ℂ) (u v : ℂ),
      (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + v • JC.map σ).det ≠ 0 →
      inK (Pmat⁻¹ * (u • 1 + v • JC.map σ) * Pmat) := by
    intro σ u v hdet
    have hpre : (σ.symm u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + σ.symm v • JC).det ≠ 0 := by
      intro h0
      apply hdet
      have hm : (σ.symm u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + σ.symm v • JC).map σ =
          u • 1 + v • JC.map σ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hmd : ((σ.symm u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + σ.symm v • JC).map σ).det =
          σ (σ.symm u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + σ.symm v • JC).det :=
        (RingHom.map_det σ.toRingHom _).symm
      rw [← hm, hmd, h0, map_zero]
    have hmem := hH_map σ _ (hmem_T (σ.symm u) (σ.symm v) hpre)
    have hdet' : (Pmat⁻¹ * (u • 1 + v • JC.map σ) * Pmat).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hPdet) hdet) hPdet
    refine ⟨hdet', ?_⟩
    have heq : Pgl * Matrix.GeneralLinearGroup.mkOfDetNeZero
        (Pmat⁻¹ * (u • 1 + v • JC.map σ) * Pmat) hdet' * Pgl⁻¹ =
        Matrix.GeneralLinearGroup.map σ.toRingHom
          (Matrix.GeneralLinearGroup.mkOfDetNeZero (σ.symm u • 1 + σ.symm v • JC) hpre) := by
      apply Units.ext
      have hPinv : Pgl⁻¹.val = Pmat⁻¹ := by
        have h1 : Pmat * Pgl⁻¹.val = 1 := congrArg Units.val (mul_inv_cancel Pgl)
        have h2 : Pmat⁻¹ * Pmat = 1 := Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
        calc Pgl⁻¹.val = (Pmat⁻¹ * Pmat) * Pgl⁻¹.val := by rw [h2, Matrix.one_mul]
          _ = Pmat⁻¹ * (Pmat * Pgl⁻¹.val) := by rw [Matrix.mul_assoc]
          _ = Pmat⁻¹ := by rw [h1, Matrix.mul_one]
      change Pmat * (Pmat⁻¹ * (u • 1 + v • JC.map σ) * Pmat) * Pgl⁻¹.val =
        (σ.symm u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + σ.symm v • JC).map σ
      rw [hPinv]
      have hP1 : Pmat * Pmat⁻¹ = 1 := Matrix.mul_nonsing_inv Pmat (isUnit_iff_ne_zero.mpr hPdet)
      calc Pmat * (Pmat⁻¹ * (u • 1 + v • JC.map σ) * Pmat) * Pmat⁻¹
          = (Pmat * Pmat⁻¹) * (u • 1 + v • JC.map σ) * (Pmat * Pmat⁻¹) := by simp [Matrix.mul_assoc]
        _ = u • 1 + v • JC.map σ := by rw [hP1, Matrix.one_mul, Matrix.mul_one]
        _ = (σ.symm u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + σ.symm v • JC).map σ := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [heq]
    exact hmem
  -- Compute Pmat⁻¹ * JC * Pmat = diag(τ, τb)
  have hP_JC : JC * Pmat = Pmat * !![τ, 0; 0, τb] := by
    have htC : (t : ℂ) = τ + τb := (periodTau_add_conj periods).symm
    have hdC : (d : ℂ) = τ * τb := (periodTau_mul_conj periods).symm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hJC_eq, Pmat, Matrix.mul_apply, Fin.sum_univ_two, htC, hdC] <;> ring
  have hK_diag : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → inK !![a, 0; 0, b] := by
    intro a b ha hb
    let v : ℂ := (a - b) / (τ - τb)
    let u : ℂ := a - v * τ
    have huv1 : u + v * τ = a := by ring
    have huv2 : u + v * τb = b := by
      dsimp only [u, v]
      field_simp [sub_ne_zero.mpr hτ_ne]
      ring
    have hconj : Pmat⁻¹ * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + v • JC) * Pmat = !![a, 0; 0, b] := by
      have hP2 : Pmat⁻¹ * Pmat = 1 := Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
      have hmul : (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + v • JC) * Pmat = Pmat * !![a, 0; 0, b] := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hP_JC]
        ext i j
        fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [Pmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
            Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one])
        · linear_combination -τb * huv1
        · linear_combination -τ * huv2
        · linear_combination huv1
        · linear_combination huv2
      rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
    have hdet : (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + v • JC.map (RingEquiv.refl ℂ)).det ≠ 0 := by
      have hsame : JC.map (RingEquiv.refl ℂ) = JC := by ext i j; rfl
      rw [hsame]
      have hd1 : (Pmat⁻¹ * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + v • JC) * Pmat).det = a * b := by
        rw [hconj, Matrix.det_fin_two]; simp
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv] at hd1
      intro h0
      rw [h0, mul_zero, zero_mul] at hd1
      exact mul_ne_zero ha hb hd1.symm
    have hk := hK_conj (RingEquiv.refl ℂ) u v hdet
    have hsame : JC.map (RingEquiv.refl ℂ) = JC := by ext i j; rfl
    rwa [hsame, hconj] at hk
  -- Helper: if inK contains all matrices in a Zariski-open set {M | q(M) ≠ 0}, then f = 0!
  have finish_from_open :
      ∀ (q : MvPolynomial (Fin 2 × Fin 2) ℂ), q ≠ 0 →
        (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
          MvPolynomial.eval (fun ij => A ij.1 ij.2) q ≠ 0 → inK A) →
        zeroAtMatrix f (M : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ_[ℓ])) := by
    intro q hq hopen
    -- Transfer to f via conjugation: f(P * A * P⁻¹) = 0 whenever q(A) ≠ 0
    let entryConj : Fin 2 × Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℂ := fun ij =>
      ∑ r : Fin 2, ∑ s : Fin 2,
        MvPolynomial.C (Pmat ij.1 r * Pmat⁻¹ s ij.2) * MvPolynomial.X (r, s)
    let fp : MvPolynomial (Fin 2 × Fin 2) ℂ :=
      MvPolynomial.aeval entryConj (MvPolynomial.map (algebraMap ℚ ℂ) f)
    have hfeval_gen : ∀ (p : EntryPolynomial 2 ℚ) (A : Matrix (Fin 2) (Fin 2) ℂ),
        MvPolynomial.eval (fun ij => A ij.1 ij.2)
          (MvPolynomial.aeval entryConj (MvPolynomial.map (algebraMap ℚ ℂ) p)) =
          MvPolynomial.aeval (fun ij => (Pmat * A * Pmat⁻¹) ij.1 ij.2) p := by
      intro p A
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p₁ ij ih =>
        rw [map_mul, map_mul, map_mul, map_mul, ih]
        congr 1
        rcases ij with ⟨i, j⟩
        simp only [MvPolynomial.map_X, MvPolynomial.aeval_X, entryConj, map_sum, map_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.mul_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have hfeval : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        MvPolynomial.eval (fun ij => A ij.1 ij.2) fp =
          MvPolynomial.aeval (fun ij => (Pmat * A * Pmat⁻¹) ij.1 ij.2) f :=
      hfeval_gen f
    have hfp0 : fp = 0 := by
      apply mvPoly_zero_of_eval_eq_zero_of_ne_zero fp q hq
      intro v hv
      let A : Matrix (Fin 2) (Fin 2) ℂ := fun i j => v (i, j)
      have hA := hopen A hv
      rcases hA with ⟨hAdet, hAH⟩
      have hsat := (hH _).mp hAH f hf
      have hPinv : Pgl⁻¹.val = Pmat⁻¹ := by
        have h1 : Pmat * Pgl⁻¹.val = 1 := congrArg Units.val (mul_inv_cancel Pgl)
        have h2 : Pmat⁻¹ * Pmat = 1 := Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
        calc Pgl⁻¹.val = (Pmat⁻¹ * Pmat) * Pgl⁻¹.val := by rw [h2, Matrix.one_mul]
          _ = Pmat⁻¹ * (Pmat * Pgl⁻¹.val) := by rw [Matrix.mul_assoc]
          _ = Pmat⁻¹ := by rw [h1, Matrix.mul_one]
      have hval : (Pgl * Matrix.GeneralLinearGroup.mkOfDetNeZero A hAdet * Pgl⁻¹).val =
          Pmat * A * Pmat⁻¹ := by
        change Pmat * A * Pgl⁻¹.val = Pmat * A * Pmat⁻¹
        rw [hPinv]
      rw [hfeval A]
      unfold zeroAtMatrix at hsat
      rwa [hval] at hsat
    have hf0 : f = 0 := by
      apply entryPoly_eq_zero_of_complex_eval_zero
      intro B
      let A := Pmat⁻¹ * B * Pmat
      have hPAB : Pmat * A * Pmat⁻¹ = B := by
        have hP1 : Pmat * Pmat⁻¹ = 1 := Matrix.mul_nonsing_inv Pmat (isUnit_iff_ne_zero.mpr hPdet)
        calc Pmat * (Pmat⁻¹ * B * Pmat) * Pmat⁻¹
            = (Pmat * Pmat⁻¹) * B * (Pmat * Pmat⁻¹) := by simp [Matrix.mul_assoc]
          _ = B := by rw [hP1, Matrix.one_mul, Matrix.mul_one]
      have := hfeval A
      rw [hfp0, map_zero, hPAB] at this
      exact this.symm
    exact zeroAtMatrix_of_entryPoly_zero hf0 _
  -- Step 4: Pick σ : ℂ ≃+* ℂ moving (t, d)
  obtain ⟨σ, hσ⟩ := exists_distinct_td_conjugate periods hnot
  let J' : Matrix (Fin 2) (Fin 2) ℂ := JC.map σ
  let Jt : Matrix (Fin 2) (Fin 2) ℂ := Pmat⁻¹ * J' * Pmat
  -- Compute off-diagonal entries of Jt explicitly
  have hPinv_eq : Pmat⁻¹ = (τ - τb)⁻¹ • !![(1 : ℂ), τ; -1, -τb] := by
    have hP2 : Pmat * ((τ - τb)⁻¹ • !![(1 : ℂ), τ; -1, -τb]) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Pmat, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [sub_ne_zero.mpr hτ_ne] <;> ring
    have hinv := Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
    calc Pmat⁻¹ = Pmat⁻¹ * (Pmat * ((τ - τb)⁻¹ • !![(1 : ℂ), τ; -1, -τb])) := by rw [hP2, Matrix.mul_one]
      _ = (Pmat⁻¹ * Pmat) * ((τ - τb)⁻¹ • !![(1 : ℂ), τ; -1, -τb]) := by rw [Matrix.mul_assoc]
      _ = (τ - τb)⁻¹ • !![(1 : ℂ), τ; -1, -τb] := by rw [hinv, Matrix.one_mul]
  let t' : ℂ := σ (t : ℂ)
  let d' : ℂ := σ (d : ℂ)
  have hJ'_eq : J' = !![(0 : ℂ), -d'; 1, t'] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J', hJC_eq, t', d']
  have hJt01 : Jt 0 1 = (τ - τb)⁻¹ * (τ ^ 2 - t' * τ + d') * (-1) := by
    dsimp only [Jt]
    rw [hPinv_eq, hJ'_eq]
    simp [Pmat, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hJt10 : Jt 1 0 = (τ - τb)⁻¹ * (τb ^ 2 - t' * τb + d') := by
    dsimp only [Jt]
    rw [hPinv_eq, hJ'_eq]
    simp [Pmat, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  -- Check that Jt 0 1 and Jt 1 0 cannot BOTH be zero!
  have hnot_both_zero : Jt 0 1 ≠ 0 ∨ Jt 1 0 ≠ 0 := by
    by_contra hboth
    push_neg at hboth
    rcases hboth with ⟨h01, h10⟩
    rw [hJt01] at h01
    rw [hJt10] at h10
    have hinv_ne : (τ - τb)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hτ_ne)
    have hq1 : τ ^ 2 - t' * τ + d' = 0 := by
      have := (mul_eq_zero.mp h01).resolve_right (by norm_num : (-1 : ℂ) ≠ 0)
      exact (mul_eq_zero.mp this).resolve_left hinv_ne
    have hq2 : τb ^ 2 - t' * τb + d' = 0 := (mul_eq_zero.mp h10).resolve_left hinv_ne
    have ht_eq : t' = (t : ℂ) := by
      have hdiff : (τ - τb) * (τ + τb - t') = 0 := by linear_combination hq1 - hq2
      have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hτ_ne)
      have hsum : τ + τb = (t : ℂ) := periodTau_add_conj periods
      linear_combination -this + hsum
    have hd_eq : d' = (d : ℂ) := by
      have hprod : τ * τb = (d : ℂ) := periodTau_mul_conj periods
      have hsum : τ + τb = (t : ℂ) := periodTau_add_conj periods
      linear_combination hq1 + τ * (ht_eq - hsum) + hprod
    exact hσ.elim (fun h => h ht_eq) (fun h => h hd_eq)
  -- Subcase A: BOTH Jt 0 1 ≠ 0 and Jt 1 0 ≠ 0!
  by_cases hA : Jt 0 1 ≠ 0 ∧ Jt 1 0 ≠ 0
  · rcases hA with ⟨hq_ne, hr_ne⟩
    let qPoly : MvPolynomial (Fin 2 × Fin 2) ℂ :=
      MvPolynomial.X (0, 0) * MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) *
      MvPolynomial.X (1, 1) * (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0))
    have hq_ne0 : qPoly ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun ij : Fin 2 × Fin 2 =>
        (!![(2 : ℂ), 1; 1, 1]) ij.1 ij.2)) h0
      norm_num [qPoly] at hev
    apply finish_from_open qPoly hq_ne0
    intro A hAq
    simp only [qPoly, map_mul, map_sub, MvPolynomial.eval_X, mul_ne_zero_iff] at hAq
    rcases hAq with ⟨⟨⟨⟨hA00, hA01⟩, hA10⟩, hA11⟩, hAdet⟩
    -- Solve (u + Jt 0 0) * (u + Jt 1 1) = (Jt 0 1 * Jt 1 0) * (A 0 0 * A 1 1) / (A 0 1 * A 1 0)
    let rhs : ℂ := (Jt 0 1 * Jt 1 0) * (A 0 0 * A 1 1) / (A 0 1 * A 1 0)
    let quad : Polynomial ℂ :=
      Polynomial.X ^ 2 + Polynomial.C (Jt 0 0 + Jt 1 1) * Polynomial.X +
        Polynomial.C (Jt 0 0 * Jt 1 1 - rhs)
    have hdeg_q : quad.degree ≠ 0 := by
      have hnd : quad.natDegree = 2 := by
        dsimp only [quad]
        have h1 : (Polynomial.X ^ 2 : Polynomial ℂ).natDegree = 2 := Polynomial.natDegree_X_pow 2
        have h2 : (Polynomial.C (Jt 0 0 + Jt 1 1) * Polynomial.X +
            Polynomial.C (Jt 0 0 * Jt 1 1 - rhs)).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])
          · rw [Polynomial.natDegree_C]; omega
        rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
        exact h1
      rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at hnd; simp at hnd), hnd]
      decide
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root quad hdeg_q
    rw [Polynomial.IsRoot.def] at hu
    have hprod : (u + Jt 0 0) * (u + Jt 1 1) = rhs := by
      simp only [quad, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C] at hu
      linear_combination hu
    have hrhs_ne : rhs ≠ 0 := by
      dsimp only [rhs]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hq_ne hr_ne) (mul_ne_zero hA00 hA11))
        (mul_ne_zero hA01 hA10)
    have hup_ne : u + Jt 0 0 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact hrhs_ne hprod.symm
    have hdetU : (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ).det ≠ 0 := by
      have hd_eq : (Pmat⁻¹ * (u • 1 + (1 : ℂ) • JC.map σ) * Pmat).det =
          (u + Jt 0 0) * (u + Jt 1 1) - Jt 0 1 * Jt 1 0 := by
        have hmat : Pmat⁻¹ * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ) * Pmat =
            u • 1 + Jt := by
          have hP2 : Pmat⁻¹ * Pmat = 1 := Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
          calc Pmat⁻¹ * (u • 1 + (1 : ℂ) • JC.map σ) * Pmat
              = u • (Pmat⁻¹ * Pmat) + Pmat⁻¹ * J' * Pmat := by
                  simp [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, J']
            _ = u • 1 + Jt := by rw [hP2]
        rw [hmat, Matrix.det_fin_two]
        simp
      have hnz : (u + Jt 0 0) * (u + Jt 1 1) - Jt 0 1 * Jt 1 0 ≠ 0 := by
        rw [hprod]
        dsimp only [rhs]
        have : (Jt 0 1 * Jt 1 0) * (A 0 0 * A 1 1) / (A 0 1 * A 1 0) - Jt 0 1 * Jt 1 0 =
            (Jt 0 1 * Jt 1 0) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) / (A 0 1 * A 1 0) := by
          field_simp [mul_ne_zero hA01 hA10]
        rw [this]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero hq_ne hr_ne) hAdet) (mul_ne_zero hA01 hA10)
      intro h0
      rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul] at hd_eq
      exact hnz hd_eq.symm
    have hK_U : inK (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Jt) := by
      have hk := hK_conj σ u 1 hdetU
      have hmat : Pmat⁻¹ * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ) * Pmat =
          u • 1 + Jt := by
        have hP2 : Pmat⁻¹ * Pmat = 1 := Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
        calc Pmat⁻¹ * (u • 1 + (1 : ℂ) • JC.map σ) * Pmat
            = u • (Pmat⁻¹ * Pmat) + Pmat⁻¹ * J' * Pmat := by
                simp [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, J']
          _ = u • 1 + Jt := by rw [hP2]
      rwa [hmat] at hk
    let x : ℂ := A 0 0 / (u + Jt 0 0)
    let y : ℂ := A 1 0 / Jt 1 0
    let z : ℂ := A 0 1 / (x * Jt 0 1)
    have hx_ne : x ≠ 0 := div_ne_zero hA00 hup_ne
    have hy_ne : y ≠ 0 := div_ne_zero hA10 hr_ne
    have hz_ne : z ≠ 0 := div_ne_zero hA01 (mul_ne_zero hx_ne hq_ne)
    have hA_eq : !![x, 0; 0, y] * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Jt) * !![1, 0; 0, z] = A := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · dsimp only [x]; field_simp [hup_ne]
      · dsimp only [z]; field_simp [hx_ne, hq_ne]
      · dsimp only [y]; field_simp [hr_ne]
      · dsimp only [y, z, x]
        have : A 1 0 / Jt 1 0 * (u + Jt 1 1) * (A 0 1 / (A 0 0 / (u + Jt 0 0) * Jt 0 1)) =
            (A 1 0 * A 0 1 / (A 0 0 * Jt 0 1 * Jt 1 0)) * ((u + Jt 0 0) * (u + Jt 1 1)) := by
          field_simp [hA00, hup_ne, hq_ne, hr_ne]
        rw [this, hprod]
        dsimp only [rhs]
        field_simp [hA00, hA01, hA10, hq_ne, hr_ne]
    rw [← hA_eq]
    exact hK_mul (hK_mul (hK_diag x y hx_ne hy_ne) hK_U) (hK_diag 1 z one_ne_zero hz_ne)
  -- Subcase B: Exactly one of Jt 0 1, Jt 1 0 is nonzero!
  · -- Pick third conjugate σ'' whose matrix Jt'' has opposite corner nonzero
    obtain ⟨w, hw1, hw2, ρ, hρ⟩ := exists_three_conjugates_of_not_quad τ (periodTau_im_ne_zero periods) hnot
    -- Note: ρ τ = w ∉ {τ, τb}; also ρb := conj ∘ ρ ∘ conj sends τb ↦ conj w ∉ {τ, τb}
    rcases hnot_both_zero with h01_ne | h10_ne
    · -- Case B1: Jt 0 1 ≠ 0, Jt 1 0 = 0 (upper triangular!)
      have h10_eq : Jt 1 0 = 0 := by
        by_contra h; exact hA ⟨h01_ne, h⟩
      -- Show inK contains ALL upper-triangular invertible matrices !![a, c; 0, b]
      have hK_upper : ∀ (a b c : ℂ), a ≠ 0 → b ≠ 0 → inK !![a, c; 0, b] := by
        intro a b c ha hb
        by_cases hc : c = 0
        · subst hc; exact hK_diag a b ha hb
        · -- Pick u = 1 - Jt 0 0? Wait: we want (u + Jt 0 0) ≠ 0 and (u + Jt 1 1) ≠ 0!
          -- Note Jt 0 0 ≠ Jt 1 1 because Jt is conjugate to J' which has distinct eigenvalues σ(τ) ≠ σ(τb)!
          have hJt_diag_ne : Jt 0 0 ≠ Jt 1 1 := by
            have htr : Jt 0 0 + Jt 1 1 = t' := by
              have h1 : (Pmat⁻¹ * J' * Pmat).trace = J'.trace := by
                rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
                  Matrix.mul_nonsing_inv Pmat (isUnit_iff_ne_zero.mpr hPdet), Matrix.one_mul]
              simpa [Jt, Matrix.trace, Matrix.diag, Fin.sum_univ_two, hJ'_eq] using h1
            have hdet : Jt 0 0 * Jt 1 1 = d' := by
              have h1 : (Pmat⁻¹ * J' * Pmat).det = J'.det := by
                rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
                field_simp [hPdet]
              have h2 : Jt.det = Jt 0 0 * Jt 1 1 := by
                rw [Matrix.det_fin_two, h10_eq, mul_zero, sub_zero]
              rw [← h2]
              simpa [Jt, Matrix.det_fin_two, hJ'_eq] using h1
            intro heq
            have hdisc : t' ^ 2 - 4 * d' = 0 := by
              rw [← htr, ← hdet, heq]; ring
            have hdisc0 : ((t : ℂ) ^ 2 - 4 * (d : ℂ)) = 0 := by
              apply σ.injective
              rw [map_sub, map_pow, map_mul, map_ofNat, map_zero]
              exact hdisc
            have hdiscR : t ^ 2 - 4 * d = 0 := by
              have hre := congrArg Complex.re hdisc0
              have : ((t : ℂ) ^ 2 - 4 * (d : ℂ)) = ((t ^ 2 - 4 * d : ℝ) : ℂ) := by push_cast; rfl
              rw [this, Complex.ofReal_re, Complex.zero_re] at hre
              exact hre
            linarith [periodT_sq_lt_four_mul_D periods]
          -- Take u = 1 - Jt 0 0? No, take u so u + Jt 0 0 ≠ 0 and u + Jt 1 1 ≠ 0!
          -- Specifically pick u = -(Jt 0 0 + Jt 1 1) / 2 (then u + Jt 0 0 = (Jt 0 0 - Jt 1 1)/2 ≠ 0, u + Jt 1 1 = -(Jt 0 0 - Jt 1 1)/2 ≠ 0!)
          let u : ℂ := -(Jt 0 0 + Jt 1 1) / 2
          have hu0 : u + Jt 0 0 ≠ 0 := by
            have : u + Jt 0 0 = (Jt 0 0 - Jt 1 1) / 2 := by dsimp only [u]; ring
            rw [this]; exact div_ne_zero (sub_ne_zero.mpr hJt_diag_ne) two_ne_zero
          have hu1 : u + Jt 1 1 ≠ 0 := by
            have : u + Jt 1 1 = -(Jt 0 0 - Jt 1 1) / 2 := by dsimp only [u]; ring
            rw [this]; exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hJt_diag_ne)) two_ne_zero
          have hdetU : (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ).det ≠ 0 := by
            have hmat : Pmat⁻¹ * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ) * Pmat =
                u • 1 + Jt := by
              have hP2 : Pmat⁻¹ * Pmat = 1 := Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
              calc Pmat⁻¹ * (u • 1 + (1 : ℂ) • JC.map σ) * Pmat
                  = u • (Pmat⁻¹ * Pmat) + Pmat⁻¹ * J' * Pmat := by
                      simp [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, J']
                _ = u • 1 + Jt := by rw [hP2]
            have hd1 : (Pmat⁻¹ * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ) * Pmat).det =
                (u + Jt 0 0) * (u + Jt 1 1) := by
              rw [hmat, Matrix.det_fin_two]; simp [h10_eq]
            intro h0
            rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul] at hd1
            exact mul_ne_zero hu0 hu1 hd1.symm
          have hK_U : inK (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Jt) := by
            have hk := hK_conj σ u 1 hdetU
            have hmat : Pmat⁻¹ * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ) * Pmat =
                u • 1 + Jt := by
              have hP2 : Pmat⁻¹ * Pmat = 1 := Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
              calc Pmat⁻¹ * (u • 1 + (1 : ℂ) • JC.map σ) * Pmat
                  = u • (Pmat⁻¹ * Pmat) + Pmat⁻¹ * J' * Pmat := by
                      simp [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, J']
                _ = u • 1 + Jt := by rw [hP2]
            rwa [hmat] at hk
          -- diag(x, y) * (u*1 + Jt) * diag(1, z) = !![a, c; 0, b]
          let x : ℂ := a / (u + Jt 0 0)
          let z : ℂ := c / (x * Jt 0 1)
          let y : ℂ := b / (z * (u + Jt 1 1))
          have hx_ne : x ≠ 0 := div_ne_zero ha hu0
          have hz_ne : z ≠ 0 := div_ne_zero hc (mul_ne_zero hx_ne h01_ne)
          have hy_ne : y ≠ 0 := div_ne_zero hb (mul_ne_zero hz_ne hu1)
          have hEq : !![x, 0; 0, y] * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Jt) * !![1, 0; 0, z] =
              !![a, c; 0, b] := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h10_eq]
            · dsimp only [x]; field_simp [hu0]
            · dsimp only [z]; field_simp [hx_ne, h01_ne]
            · dsimp only [y]; field_simp [hz_ne, hu1]
          rw [← hEq]
          exact hK_mul (hK_mul (hK_diag x y hx_ne hy_ne) hK_U) (hK_diag 1 z one_ne_zero hz_ne)
      let conjEquiv : ℂ ≃+* ℂ :=
        { toFun := starRingEnd ℂ
          invFun := starRingEnd ℂ
          left_inv := Complex.conj_conj
          right_inv := Complex.conj_conj
          map_mul' := map_mul (starRingEnd ℂ)
          map_add' := map_add (starRingEnd ℂ) }
      let σ'' : ℂ ≃+* ℂ := (conjEquiv.trans (ρ.trans conjEquiv)).symm
      have hσ''_inv : σ''.symm τb = starRingEnd ℂ w := by
        change conjEquiv (ρ (conjEquiv τb)) = starRingEnd ℂ w
        have hcb : conjEquiv τb = τ := Complex.conj_conj τ
        rw [hcb, hρ]
        rfl
      have hne_1 : τb ≠ σ'' τ := by
        intro heq
        have h1 : σ''.symm τb = τ := by rw [heq, σ''.symm_apply_apply]
        rw [hσ''_inv] at h1
        have h2 := congrArg (starRingEnd ℂ) h1
        rw [Complex.conj_conj] at h2
        exact hw2 h2
      have hne_2 : τb ≠ σ'' τb := by
        intro heq
        have h1 : σ''.symm τb = τb := by
          conv_lhs => rw [heq]
          exact σ''.symm_apply_apply τb
        rw [hσ''_inv] at h1
        have h2 : starRingEnd ℂ (starRingEnd ℂ w) = starRingEnd ℂ τb := congrArg (starRingEnd ℂ) h1
        have h3 : starRingEnd ℂ (starRingEnd ℂ w) = w := Complex.conj_conj w
        have h4 : starRingEnd ℂ τb = τ := Complex.conj_conj τ
        rw [h3, h4] at h2
        exact hw1 h2
      let G : Matrix (Fin 2) (Fin 2) ℂ := Pmat⁻¹ * JC.map σ'' * Pmat
      have hG_inK : inK G := by
        have hdet : ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ'').det ≠ 0 := by
          simp only [zero_smul, zero_add, one_smul]
          have hmd : (JC.map σ'').det = σ'' JC.det := (RingHom.map_det σ''.toRingHom JC).symm
          rw [hmd]
          have hdJC : JC.det = (d : ℂ) := by rw [hJC_eq, Matrix.det_fin_two]; simp
          rw [hdJC]
          exact (map_ne_zero_iff σ'' σ''.injective).mpr (Complex.ofReal_ne_zero.mpr (periodD_pos periods).ne')
        have hk := hK_conj σ'' 0 1 hdet
        have h01 : (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ'' = JC.map σ'' := by simp
        rwa [h01] at hk
      have hG10 : G 1 0 ≠ 0 := by
        have hval : G 1 0 = (τ - τb)⁻¹ * ((τb - σ'' τ) * (τb - σ'' τb)) := by
          have ht'' : σ'' (t : ℂ) = σ'' τ + σ'' τb := by
            have := congrArg σ'' (periodTau_add_conj periods)
            simpa [t, τ, τb] using this.symm
          have hd'' : σ'' (d : ℂ) = σ'' τ * σ'' τb := by
            have := congrArg σ'' (periodTau_mul_conj periods)
            simpa [d, τ, τb] using this.symm
          have hJ'' : JC.map σ'' = !![(0 : ℂ), -σ'' (d : ℂ); 1, σ'' (t : ℂ)] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hJC_eq]
          dsimp only [G]
          rw [hPinv_eq, hJ'']
          simp only [Pmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.head_fin_const]
          rw [ht'', hd'']
          ring
        rw [hval]
        exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hτ_ne))
          (mul_ne_zero (sub_ne_zero.mpr hne_1) (sub_ne_zero.mpr hne_2))
      have hGdet : G.det ≠ 0 := hG_inK.1
      -- Bruhat cell B * G * B covers all A with A 1 0 ≠ 0 and det A ≠ 0!
      let qPoly : MvPolynomial (Fin 2 × Fin 2) ℂ :=
        MvPolynomial.X (1, 0) * (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
          MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0))
      have hq_ne0 : qPoly ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval (fun ij : Fin 2 × Fin 2 =>
          (!![(0 : ℂ), 1; 1, 0]) ij.1 ij.2)) h0
        norm_num [qPoly] at hev
      apply finish_from_open qPoly hq_ne0
      intro A hAq
      simp only [qPoly, map_mul, map_sub, MvPolynomial.eval_X, mul_ne_zero_iff] at hAq
      rcases hAq with ⟨hA10, hAdet⟩
      -- Explicit Bruhat factorization: !![1, x; 0, 1] * G * !![a, y; 0, b] = A
      let a : ℂ := A 1 0 / G 1 0
      let b : ℂ := (A 0 0 * A 1 1 - A 0 1 * A 1 0) / (a * G.det)
      let y' : ℂ := (A 1 1 - b * G 1 1) / G 1 0
      let x : ℂ := (A 0 0 / a - G 0 0) / G 1 0
      have ha_ne : a ≠ 0 := div_ne_zero hA10 hG10
      have hb_ne : b ≠ 0 := div_ne_zero hAdet (mul_ne_zero ha_ne hGdet)
      have hBruhat : !![(1 : ℂ), x; 0, 1] * G * !![a, y'; 0, b] = A :=
        bruhat_upper_eq G A hG10 hGdet hA10
      rw [← hBruhat]
      exact hK_mul (hK_mul (hK_upper 1 1 x one_ne_zero one_ne_zero) hG_inK)
        (hK_upper a b y' ha_ne hb_ne)
    · -- Case B2: Jt 1 0 ≠ 0, Jt 0 1 = 0 (lower triangular — symmetric!)
      have h01_eq : Jt 0 1 = 0 := by
        by_contra h; exact hA ⟨h, h10_ne⟩
      have hK_lower : ∀ (a b c : ℂ), a ≠ 0 → b ≠ 0 → inK !![a, 0; c, b] := by
        intro a b c ha hb
        by_cases hc : c = 0
        · subst hc; exact hK_diag a b ha hb
        · have hJt_diag_ne : Jt 0 0 ≠ Jt 1 1 := by
            have htr : Jt 0 0 + Jt 1 1 = t' := by
              have h1 : (Pmat⁻¹ * J' * Pmat).trace = J'.trace := by
                rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
                  Matrix.mul_nonsing_inv Pmat (isUnit_iff_ne_zero.mpr hPdet), Matrix.one_mul]
              simpa [Jt, Matrix.trace, Matrix.diag, Fin.sum_univ_two, hJ'_eq] using h1
            have hdet : Jt 0 0 * Jt 1 1 = d' := by
              have h1 : (Pmat⁻¹ * J' * Pmat).det = J'.det := by
                rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
                field_simp [hPdet]
              have h2 : Jt.det = Jt 0 0 * Jt 1 1 := by
                rw [Matrix.det_fin_two, h01_eq, zero_mul, sub_zero]
              rw [← h2]
              simpa [Jt, Matrix.det_fin_two, hJ'_eq] using h1
            intro heq
            have hdisc : t' ^ 2 - 4 * d' = 0 := by
              rw [← htr, ← hdet, heq]; ring
            have hdisc0 : ((t : ℂ) ^ 2 - 4 * (d : ℂ)) = 0 := by
              apply σ.injective
              rw [map_sub, map_pow, map_mul, map_ofNat, map_zero]
              exact hdisc
            have hdiscR : t ^ 2 - 4 * d = 0 := by
              have hre := congrArg Complex.re hdisc0
              have : ((t : ℂ) ^ 2 - 4 * (d : ℂ)) = ((t ^ 2 - 4 * d : ℝ) : ℂ) := by push_cast; rfl
              rw [this, Complex.ofReal_re, Complex.zero_re] at hre
              exact hre
            linarith [periodT_sq_lt_four_mul_D periods]
          let u : ℂ := -(Jt 0 0 + Jt 1 1) / 2
          have hu0 : u + Jt 0 0 ≠ 0 := by
            have : u + Jt 0 0 = (Jt 0 0 - Jt 1 1) / 2 := by dsimp only [u]; ring
            rw [this]; exact div_ne_zero (sub_ne_zero.mpr hJt_diag_ne) two_ne_zero
          have hu1 : u + Jt 1 1 ≠ 0 := by
            have : u + Jt 1 1 = -(Jt 0 0 - Jt 1 1) / 2 := by dsimp only [u]; ring
            rw [this]; exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hJt_diag_ne)) two_ne_zero
          have hdetU : (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ).det ≠ 0 := by
            have hmat : Pmat⁻¹ * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ) * Pmat =
                u • 1 + Jt := by
              have hP2 : Pmat⁻¹ * Pmat = 1 := Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
              calc Pmat⁻¹ * (u • 1 + (1 : ℂ) • JC.map σ) * Pmat
                  = u • (Pmat⁻¹ * Pmat) + Pmat⁻¹ * J' * Pmat := by
                      simp [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, J']
                _ = u • 1 + Jt := by rw [hP2]
            have hd1 : (Pmat⁻¹ * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ) * Pmat).det =
                (u + Jt 0 0) * (u + Jt 1 1) := by
              rw [hmat, Matrix.det_fin_two]; simp [h01_eq]
            intro h0
            rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul] at hd1
            exact mul_ne_zero hu0 hu1 hd1.symm
          have hK_U : inK (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Jt) := by
            have hk := hK_conj σ u 1 hdetU
            have hmat : Pmat⁻¹ * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ) * Pmat =
                u • 1 + Jt := by
              have hP2 : Pmat⁻¹ * Pmat = 1 := Matrix.nonsing_inv_mul Pmat (isUnit_iff_ne_zero.mpr hPdet)
              calc Pmat⁻¹ * (u • 1 + (1 : ℂ) • JC.map σ) * Pmat
                  = u • (Pmat⁻¹ * Pmat) + Pmat⁻¹ * J' * Pmat := by
                      simp [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, J']
                _ = u • 1 + Jt := by rw [hP2]
            rwa [hmat] at hk
          let x : ℂ := a / (u + Jt 0 0)
          let y : ℂ := c / Jt 1 0
          let z : ℂ := b / (y * (u + Jt 1 1))
          have hx_ne : x ≠ 0 := div_ne_zero ha hu0
          have hy_ne : y ≠ 0 := div_ne_zero hc h10_ne
          have hz_ne : z ≠ 0 := div_ne_zero hb (mul_ne_zero hy_ne hu1)
          have hEq : !![x, 0; 0, y] * (u • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Jt) * !![1, 0; 0, z] =
              !![a, 0; c, b] := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01_eq]
            · dsimp only [x]; field_simp [hu0]
            · dsimp only [y]; field_simp [h10_ne]
            · dsimp only [z]; field_simp [hy_ne, hu1]
          rw [← hEq]
          exact hK_mul (hK_mul (hK_diag x y hx_ne hy_ne) hK_U) (hK_diag 1 z one_ne_zero hz_ne)
      let σ'' : ℂ ≃+* ℂ := ρ.symm
      have hne_1 : τ ≠ σ'' τ := by
        intro heq
        have h1 : ρ τ = τ := by
          have h := congrArg ρ heq
          simp only [σ'', RingEquiv.apply_symm_apply] at h
          exact h
        exact hw1 (hρ.symm.trans h1)
      have hne_2 : τ ≠ σ'' τb := by
        intro heq
        have h1 : ρ τ = τb := by
          have h := congrArg ρ heq
          simp only [σ'', RingEquiv.apply_symm_apply] at h
          exact h
        exact hw2 (hρ.symm.trans h1)
      let G : Matrix (Fin 2) (Fin 2) ℂ := Pmat⁻¹ * JC.map σ'' * Pmat
      have hG_inK : inK G := by
        have hdet : ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ'').det ≠ 0 := by
          simp only [zero_smul, zero_add, one_smul]
          have hmd : (JC.map σ'').det = σ'' JC.det := (RingHom.map_det σ''.toRingHom JC).symm
          rw [hmd]
          have hdJC : JC.det = (d : ℂ) := by rw [hJC_eq, Matrix.det_fin_two]; simp
          rw [hdJC]
          exact (map_ne_zero_iff σ'' σ''.injective).mpr (Complex.ofReal_ne_zero.mpr (periodD_pos periods).ne')
        have hk := hK_conj σ'' 0 1 hdet
        have h01 : (0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • JC.map σ'' = JC.map σ'' := by simp
        rwa [h01] at hk
      have hG01 : G 0 1 ≠ 0 := by
        have hval : G 0 1 = (τ - τb)⁻¹ * ((τ - σ'' τ) * (τ - σ'' τb)) * (-1) := by
          have ht'' : σ'' (t : ℂ) = σ'' τ + σ'' τb := by
            have := congrArg σ'' (periodTau_add_conj periods)
            simpa [t, τ, τb] using this.symm
          have hd'' : σ'' (d : ℂ) = σ'' τ * σ'' τb := by
            have := congrArg σ'' (periodTau_mul_conj periods)
            simpa [d, τ, τb] using this.symm
          have hJ'' : JC.map σ'' = !![(0 : ℂ), -σ'' (d : ℂ); 1, σ'' (t : ℂ)] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hJC_eq]
          dsimp only [G]
          rw [hPinv_eq, hJ'']
          simp only [Pmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.head_fin_const]
          rw [ht'', hd'']
          ring
        rw [hval]
        exact mul_ne_zero
          (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hτ_ne))
            (mul_ne_zero (sub_ne_zero.mpr hne_1) (sub_ne_zero.mpr hne_2)))
          (by norm_num)
      have hGdet : G.det ≠ 0 := hG_inK.1
      let qPoly : MvPolynomial (Fin 2 × Fin 2) ℂ :=
        MvPolynomial.X (0, 1) * (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
          MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0))
      have hq_ne0 : qPoly ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval (fun ij : Fin 2 × Fin 2 =>
          (!![(0 : ℂ), 1; 1, 0]) ij.1 ij.2)) h0
        norm_num [qPoly] at hev
      apply finish_from_open qPoly hq_ne0
      intro A hAq
      simp only [qPoly, map_mul, map_sub, MvPolynomial.eval_X, mul_ne_zero_iff] at hAq
      rcases hAq with ⟨hA01, hAdet⟩
      -- Lower Bruhat factorization: !![1, 0; x, 1] * G * !![a, 0; y', b] = A
      let b : ℂ := A 0 1 / G 0 1
      let a : ℂ := (A 0 0 * A 1 1 - A 0 1 * A 1 0) / (b * G.det)
      let y' : ℂ := (A 0 0 - a * G 0 0) / G 0 1
      let x : ℂ := (A 1 1 / b - G 1 1) / G 0 1
      have hb_ne : b ≠ 0 := div_ne_zero hA01 hG01
      have ha_ne : a ≠ 0 := div_ne_zero hAdet (mul_ne_zero hb_ne hGdet)
      have hBruhat : !![(1 : ℂ), 0; x, 1] * G * !![a, 0; y', b] = A :=
        bruhat_lower_eq G A hG01 hGdet hA01
      rw [← hBruhat]
      exact hK_mul (hK_mul (hK_lower 1 1 x one_ne_zero one_ne_zero) hG_inK)
        (hK_lower a b y' ha_ne hb_ne)

/-! ## Section 4: Scheme, sectionValue, actOnPoint, and Nullstellensatz Foundations -/

private def actOnPointHom {K : Type} [Field K] [Algebra K ℂ] (σ : ℂ ≃ₐ[K] ℂ) :
    complexBase K ⟶ complexBase K :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap K ℂ))
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a)

private lemma actOnPoint_eq_comp {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (σ : ℂ ≃ₐ[K] ℂ) (x : ComplexPoint K A) :
    actOnPoint σ x = actOnPointHom σ ≫ x := rfl

private lemma actOnPoint_mul {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (σ : ℂ ≃ₐ[K] ℂ) (x y : ComplexPoint K A) :
    actOnPoint σ (x * y) = actOnPoint σ x * actOnPoint σ y := by
  rw [actOnPoint_eq_comp, actOnPoint_eq_comp, actOnPoint_eq_comp, MonObj.comp_mul]

private lemma actOnPoint_one {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] (σ : ℂ ≃ₐ[K] ℂ) :
    actOnPoint σ (1 : ComplexPoint K A) = 1 := by
  rw [actOnPoint_eq_comp, MonObj.comp_one]

private lemma actOnPoint_inv {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (σ : ℂ ≃ₐ[K] ℂ) (x : ComplexPoint K A) :
    actOnPoint σ x⁻¹ = (actOnPoint σ x)⁻¹ := by
  rw [actOnPoint_eq_comp, actOnPoint_eq_comp, GrpObj.comp_inv]

private lemma actOnPoint_comp {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (σ τ : ℂ ≃ₐ[K] ℂ) (x : ComplexPoint K A) :
    actOnPoint σ (actOnPoint τ x) = actOnPoint (τ.trans σ) x := by
  apply Over.OverMorphism.ext
  unfold actOnPoint
  simp only [Over.comp_left, Over.homMk_left, ← Category.assoc, ← Spec.map_comp]
  rfl

private lemma actOnPoint_refl' {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (x : ComplexPoint K A) :
    actOnPoint (AlgEquiv.refl : ℂ ≃ₐ[K] ℂ) x = x := by
  apply Over.OverMorphism.ext
  unfold actOnPoint
  simp only [Over.comp_left, Over.homMk_left]
  change Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ x.left = x.left
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

private lemma actOnPoint_symm_apply {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (σ : ℂ ≃ₐ[K] ℂ) (x : ComplexPoint K A) :
    actOnPoint σ (actOnPoint σ.symm x) = x := by
  rw [actOnPoint_comp, AlgEquiv.symm_trans_self, actOnPoint_refl']

private lemma actOnPoint_apply_symm {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (σ : ℂ ≃ₐ[K] ℂ) (x : ComplexPoint K A) :
    actOnPoint σ.symm (actOnPoint σ x) = x := by
  rw [actOnPoint_comp, AlgEquiv.self_trans_symm, actOnPoint_refl']

private lemma pointSupport_eq {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (x : ComplexPoint K A) :
    pointSupport x = x.left (IsLocalRing.closedPoint ℂ) := rfl

private lemma pointSupport_actOnPoint {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (σ : ℂ ≃ₐ[K] ℂ) (x : ComplexPoint K A) :
    pointSupport (actOnPoint σ x) = pointSupport x := by
  rw [pointSupport_eq, pointSupport_eq]
  change x.left ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (IsLocalRing.closedPoint ℂ)) =
    x.left (IsLocalRing.closedPoint ℂ)
  congr 1
  exact @Subsingleton.elim (Spec (.of ℂ)) inferInstance _ _

private lemma evaluation_residueFieldCongr {X : Scheme} (U : X.Opens) {x y : X} (h : x = y)
    (hx : x ∈ U) (hy : y ∈ U) (s : Γ(X, U)) :
    (X.residueFieldCongr h).hom (X.evaluation U x hx s) = X.evaluation U y hy s := by
  subst h; rfl

private lemma sectionValue_actOnPoint {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (σ : ℂ ≃ₐ[K] ℂ) (x : ComplexPoint K A) (U : A.left.Opens) (s : Γ(A.left, U)) :
    sectionValue (actOnPoint σ x) U s = σ (sectionValue x U s) := by
  unfold sectionValue
  by_cases h : pointSupport x ∈ U
  · have h' : pointSupport (actOnPoint σ x) ∈ U := by rw [pointSupport_actOnPoint]; exact h
    rw [dif_pos h', dif_pos h]
    have hSpec_eq :
        (Scheme.SpecToEquivOfField ℂ A.left (actOnPoint σ x).left).2 =
          (A.left.residueFieldCongr (pointSupport_actOnPoint σ x)).hom ≫
            (Scheme.SpecToEquivOfField ℂ A.left x.left).2 ≫
              CommRingCat.ofHom σ.toRingHom := by
      have hleft :
          Spec.map ((Scheme.SpecToEquivOfField ℂ A.left (actOnPoint σ x).left).2) ≫
            A.left.fromSpecResidueField (pointSupport (actOnPoint σ x)) =
          Spec.map ((A.left.residueFieldCongr (pointSupport_actOnPoint σ x)).hom ≫
            (Scheme.SpecToEquivOfField ℂ A.left x.left).2 ≫
              CommRingCat.ofHom σ.toRingHom) ≫
            A.left.fromSpecResidueField (pointSupport (actOnPoint σ x)) := by
        let gx : A.left.residueField (pointSupport x) ⟶ .of ℂ :=
          (Scheme.SpecToEquivOfField ℂ A.left x.left).2
        have h1 : Spec.map ((Scheme.SpecToEquivOfField ℂ A.left (actOnPoint σ x).left).2) ≫
            A.left.fromSpecResidueField (pointSupport (actOnPoint σ x)) = (actOnPoint σ x).left :=
          (Scheme.SpecToEquivOfField ℂ A.left).left_inv (actOnPoint σ x).left
        have h2 : Spec.map gx ≫ A.left.fromSpecResidueField (pointSupport x) = x.left :=
          (Scheme.SpecToEquivOfField ℂ A.left).left_inv x.left
        have hmc1 : Spec.map ((A.left.residueFieldCongr (pointSupport_actOnPoint σ x)).hom ≫
            gx ≫ CommRingCat.ofHom σ.toRingHom) =
            Spec.map (gx ≫ CommRingCat.ofHom σ.toRingHom) ≫
              Spec.map (A.left.residueFieldCongr (pointSupport_actOnPoint σ x)).hom :=
          Spec.map_comp _ _
        have hmc2 : Spec.map (gx ≫ CommRingCat.ofHom σ.toRingHom) =
            Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map gx :=
          Spec.map_comp _ _
        have hcongr : Spec.map (A.left.residueFieldCongr (pointSupport_actOnPoint σ x)).hom ≫
            A.left.fromSpecResidueField (pointSupport (actOnPoint σ x)) =
            A.left.fromSpecResidueField (pointSupport x) :=
          Scheme.residueFieldCongr_fromSpecResidueField (pointSupport_actOnPoint σ x)
        change Spec.map ((Scheme.SpecToEquivOfField ℂ A.left (actOnPoint σ x).left).2) ≫
            A.left.fromSpecResidueField (pointSupport (actOnPoint σ x)) =
          Spec.map ((A.left.residueFieldCongr (pointSupport_actOnPoint σ x)).hom ≫
              gx ≫ CommRingCat.ofHom σ.toRingHom) ≫
            A.left.fromSpecResidueField (pointSupport (actOnPoint σ x))
        rw [h1, hmc1, hmc2, Category.assoc, Category.assoc, hcongr, h2]
        rfl
      exact Spec.map_inj.mp
        ((cancel_mono (A.left.fromSpecResidueField (pointSupport (actOnPoint σ x)))).mp hleft)
    have heval := evaluation_residueFieldCongr U (pointSupport_actOnPoint σ x) h' h s
    have h2 := congrArg (fun f : A.left.residueField (pointSupport (actOnPoint σ x)) ⟶ .of ℂ =>
      f (A.left.evaluation U (pointSupport (actOnPoint σ x)) h' s)) hSpec_eq
    refine h2.trans ?_
    change σ ((Scheme.SpecToEquivOfField ℂ A.left x.left).2
      ((A.left.residueFieldCongr (pointSupport_actOnPoint σ x)).hom
        (A.left.evaluation U (pointSupport (actOnPoint σ x)) h' s))) = _
    rw [heval]
  · have h' : pointSupport (actOnPoint σ x) ∉ U := by rw [pointSupport_actOnPoint]; exact h
    rw [dif_neg h', dif_neg h, map_zero]

private def sectionValueHom {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (x : ComplexPoint K A) (U : A.left.Opens) (hx : pointSupport x ∈ U) :
    Γ(A.left, U) ⟶ .of ℂ :=
  A.left.evaluation U (pointSupport x) hx ≫ (Scheme.SpecToEquivOfField ℂ A.left x.left).2

private lemma sectionValue_eq_hom {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (x : ComplexPoint K A) (U : A.left.Opens) (hx : pointSupport x ∈ U) (s : Γ(A.left, U)) :
    sectionValue x U s = sectionValueHom x U hx s := by
  unfold sectionValue sectionValueHom
  rw [dif_pos hx]
  rfl

private lemma sectionValue_restrict {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (.of K))}
    (x : ComplexPoint K A) {U V : A.left.Opens} (hUV : U ≤ V)
    (hx : pointSupport x ∈ U) (s : Γ(A.left, V)) :
    sectionValue x U (A.left.presheaf.map (homOfLE hUV).op s) = sectionValue x V s := by
  rw [sectionValue_eq_hom x U hx, sectionValue_eq_hom x V (hUV hx)]
  unfold sectionValueHom Scheme.evaluation
  change ((Scheme.SpecToEquivOfField ℂ A.left x.left).2)
    ((A.left.residue (pointSupport x))
      ((A.left.presheaf.map (homOfLE hUV).op ≫ A.left.presheaf.germ U (pointSupport x) hx) s)) = _
  rw [A.left.presheaf.germ_res]
  rfl

private lemma specMap_sectionValueHom_fromSpec {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} (x : ComplexPoint K A)
    {U : A.left.Opens} (hU : IsAffineOpen U) (hx : pointSupport x ∈ U) :
    Spec.map (sectionValueHom x U hx) ≫ hU.fromSpec = x.left := by
  let gx : A.left.residueField (pointSupport x) ⟶ .of ℂ :=
    (Scheme.SpecToEquivOfField ℂ A.left x.left).2
  have hmc1 : Spec.map (sectionValueHom x U hx) =
      Spec.map gx ≫ Spec.map (A.left.evaluation U (pointSupport x) hx) :=
    Spec.map_comp (A.left.evaluation U (pointSupport x) hx) gx
  have hmc2 : Spec.map (A.left.evaluation U (pointSupport x) hx) =
      Spec.map (A.left.residue (pointSupport x)) ≫
        Spec.map (A.left.presheaf.germ U (pointSupport x) hx) :=
    Spec.map_comp (A.left.presheaf.germ U (pointSupport x) hx) (A.left.residue (pointSupport x))
  have hst : Spec.map (A.left.presheaf.germ U (pointSupport x) hx) ≫ hU.fromSpec =
      A.left.fromSpecStalk (pointSupport x) := by
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hx]
    rfl
  calc Spec.map (sectionValueHom x U hx) ≫ hU.fromSpec
      = (Spec.map gx ≫ Spec.map (A.left.evaluation U (pointSupport x) hx)) ≫ hU.fromSpec := by
          rw [hmc1]
    _ = Spec.map gx ≫
          ((Spec.map (A.left.residue (pointSupport x)) ≫
            Spec.map (A.left.presheaf.germ U (pointSupport x) hx)) ≫ hU.fromSpec) := by
          rw [Category.assoc, hmc2]
    _ = Spec.map gx ≫
          (Spec.map (A.left.residue (pointSupport x)) ≫ A.left.fromSpecStalk (pointSupport x)) := by
          rw [Category.assoc, hst]
    _ = Spec.map gx ≫ A.left.fromSpecResidueField (pointSupport x) := rfl
    _ = x.left := (Scheme.SpecToEquivOfField ℂ A.left).left_inv x.left

private lemma eq_of_sectionValue_eq {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} {U : A.left.Opens} (hU : IsAffineOpen U)
    {x y : ComplexPoint K A} (hx : pointSupport x ∈ U) (hy : pointSupport y ∈ U)
    (heq : ∀ s : Γ(A.left, U), sectionValue x U s = sectionValue y U s) :
    x = y := by
  apply Over.OverMorphism.ext
  rw [← specMap_sectionValueHom_fromSpec x hU hx, ← specMap_sectionValueHom_fromSpec y hU hy]
  congr 2
  ext s
  rw [← sectionValue_eq_hom x U hx, ← sectionValue_eq_hom y U hy]
  exact heq s

local instance isIntegral_of_geometricallyIntegral_over_field
    {K : Type} [Field K] (A : Over (Spec (.of K))) [GeometricallyIntegral A.hom] :
    IsIntegral A.left := by
  haveI : Subsingleton (Spec (.of K)) := inferInstance
  haveI : IsIntegral (Spec (.of K)) := inferInstance
  exact GeometricallyIntegral.isIntegral_of_subsingleton A.hom

/-! ## Section 5A: Field of Elliptic Functions and Principal-Parts / Liouville Bound -/

private def latticePt (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) (m : Fin 2 → ℤ) : ℂ :=
  (m 0 : ℂ) * period0 periods + (m 1 : ℂ) * period1 periods

private lemma latticePt_eq_periods (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) (m : Fin 2 → ℤ) :
    latticePt periods m = periods (fun i => (m i : ℝ)) 0 := by
  have hvec : (fun i : Fin 2 => (m i : ℝ)) =
      (m 0 : ℝ) • Pi.single 0 1 + (m 1 : ℝ) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hvec, map_add, map_smul, map_smul]
  simp [latticePt, period0, period1, Complex.real_smul]

private lemma latticePt_add (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) (m n : Fin 2 → ℤ) :
    latticePt periods (m + n) = latticePt periods m + latticePt periods n := by
  simp only [latticePt, Pi.add_apply, Int.cast_add]
  ring

private lemma latticePt_neg (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) (m : Fin 2 → ℤ) :
    latticePt periods (-m) = -latticePt periods m := by
  simp only [latticePt, Pi.neg_apply, Int.cast_neg]
  ring

private lemma latticePt_zero (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    latticePt periods 0 = 0 := by
  simp [latticePt]

private def isPeriodic (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) (h : ℂ → ℂ) : Prop :=
  ∀ (z : ℂ) (m : Fin 2 → ℤ), h (z + latticePt periods m) = h z

private def fundPara (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) : Set ℂ :=
  (fun p : ℝ × ℝ => (p.1 : ℂ) * period0 periods + (p.2 : ℂ) * period1 periods) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

private def fundParaHalf (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) : Set ℂ :=
  (fun p : ℝ × ℝ => (p.1 : ℂ) * period0 periods + (p.2 : ℂ) * period1 periods) ''
    (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)

private lemma fundParaHalf_subset_fundPara (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    fundParaHalf periods ⊆ fundPara periods := by
  apply Set.image_mono
  exact Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

private lemma isCompact_fundPara (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    IsCompact (fundPara periods) := by
  apply IsCompact.image (isCompact_Icc.prod isCompact_Icc)
  fun_prop

private lemma exists_fundParaHalf_rep (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) (z : ℂ) :
    ∃ w ∈ fundParaHalf periods, ∃ m : Fin 2 → ℤ, z = w + latticePt periods m := by
  let c : Fin 2 → ℝ := periods.symm (fun _ => z)
  let m : Fin 2 → ℤ := fun i => ⌊c i⌋
  let r : Fin 2 → ℝ := fun i => c i - (m i : ℝ)
  have hr0 : r 0 ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le (c 0)),
    sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (c 0))⟩
  have hr1 : r 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le (c 1)),
    sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (c 1))⟩
  let w : ℂ := (r 0 : ℂ) * period0 periods + (r 1 : ℂ) * period1 periods
  refine ⟨w, ⟨(r 0, r 1), ⟨hr0, hr1⟩, rfl⟩, m, ?_⟩
  have hc : periods c 0 = z := congrArg (fun f => f 0) (periods.apply_symm_apply (fun _ => z))
  have hc_sum : c = (c 0) • Pi.single 0 1 + (c 1) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hpc : periods c 0 = (c 0 : ℂ) * period0 periods + (c 1 : ℂ) * period1 periods := by
    conv_lhs => rw [hc_sum]
    rw [map_add, map_smul, map_smul]
    simp [period0, period1, Complex.real_smul]
  rw [← hc, hpc]
  simp only [w, latticePt, r]
  push_cast
  ring

private lemma fundParaHalf_unique (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ))
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ fundParaHalf periods) (hw₂ : w₂ ∈ fundParaHalf periods)
    {m : Fin 2 → ℤ} (heq : w₁ = w₂ + latticePt periods m) :
    w₁ = w₂ ∧ m = 0 := by
  rcases hw₁ with ⟨⟨a₁, b₁⟩, ⟨⟨ha₁0, ha₁1⟩, ⟨hb₁0, hb₁1⟩⟩, rfl⟩
  rcases hw₂ with ⟨⟨a₂, b₂⟩, ⟨⟨ha₂0, ha₂1⟩, ⟨hb₂0, hb₂1⟩⟩, rfl⟩
  have hlin : periods (fun i => if i = 0 then a₁ - a₂ - (m 0 : ℝ) else b₁ - b₂ - (m 1 : ℝ)) = 0 := by
    funext k
    fin_cases k
    have hdec : (fun i : Fin 2 => if i = 0 then a₁ - a₂ - (m 0 : ℝ) else b₁ - b₂ - (m 1 : ℝ)) =
        (a₁ - a₂ - (m 0 : ℝ)) • Pi.single 0 1 + (b₁ - b₂ - (m 1 : ℝ)) • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hdec, map_add, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Complex.real_smul]
    change ((a₁ - a₂ - (m 0 : ℝ) : ℝ) : ℂ) * period0 periods +
      ((b₁ - b₂ - (m 1 : ℝ) : ℝ) : ℂ) * period1 periods = 0
    simp only [latticePt] at heq
    push_cast
    linear_combination heq
  have hzero := periods.injective (by simpa using hlin)
  have h0 : a₁ - a₂ = (m 0 : ℝ) := by
    have := congrArg (fun v => v 0) hzero
    simp only [ite_true, Pi.zero_apply] at this
    linarith
  have h1 : b₁ - b₂ = (m 1 : ℝ) := by
    have := congrArg (fun v => v 1) hzero
    have hne10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne10, ite_false, Pi.zero_apply] at this
    linarith
  have hm0 : m 0 = 0 := by
    have hlt : -(1 : ℝ) < (m 0 : ℝ) := by linarith
    have hgt : (m 0 : ℝ) < 1 := by linarith
    have hlt' : (-1 : ℤ) < m 0 := by exact_mod_cast hlt
    have hgt' : m 0 < (1 : ℤ) := by exact_mod_cast hgt
    omega
  have hm1 : m 1 = 0 := by
    have hlt : -(1 : ℝ) < (m 1 : ℝ) := by linarith
    have hgt : (m 1 : ℝ) < 1 := by linarith
    have hlt' : (-1 : ℤ) < m 1 := by exact_mod_cast hlt
    have hgt' : m 1 < (1 : ℤ) := by exact_mod_cast hgt
    omega
  have hm : m = 0 := by ext i; fin_cases i <;> assumption
  refine ⟨?_, hm⟩
  rw [hm, latticePt_zero, add_zero] at heq
  exact heq

private lemma const_of_differentiable_periodic (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ))
    {h : ℂ → ℂ} (hdiff : Differentiable ℂ h) (hper : isPeriodic periods h) :
    ∀ z : ℂ, h z = h 0 := by
  have hsub : Set.range h ⊆ h '' fundPara periods := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m, rfl⟩ := exists_fundParaHalf_rep periods z
    exact ⟨w, fundParaHalf_subset_fundPara periods hw, (hper w m).symm⟩
  have hbdd : Bornology.IsBounded (Set.range h) :=
    ((isCompact_fundPara periods).image hdiff.continuous).isBounded.subset hsub
  intro z
  exact hdiff.apply_eq_apply_of_bounded hbdd z 0

private lemma accPt_univ_complex (x : ℂ) : AccPt x (Filter.principal Set.univ) := by
  rw [accPt_principal_iff_nhdsWithin, ← Set.compl_eq_univ_diff]
  infer_instance

private lemma meromorphicNFOn_eq_of_codiscrete {f g : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hg : MeromorphicNFOn g Set.univ)
    (heq : f =ᶠ[Filter.codiscreteWithin Set.univ] g) : f = g := by
  funext x
  have hne : f =ᶠ[nhdsWithin x {x}ᶜ] g :=
    (hf (Set.mem_univ x)).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
      (hg (Set.mem_univ x)).meromorphicAt (Set.mem_univ x) (accPt_univ_complex x) heq
  have hnhds : f =ᶠ[nhds x] g :=
    ((hf (Set.mem_univ x)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg (Set.mem_univ x))).mp hne
  exact hnhds.eq_of_nhds

private lemma meromorphicNFOn_order_ne_top_or_zero {f : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (hne : f ≠ 0) (z : ℂ) :
    meromorphicOrderAt f z ≠ ⊤ := by
  let S : Set ℂ := {w : ℂ | meromorphicOrderAt f w = ⊤}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have h0 : f =ᶠ[nhdsWithin w {w}ᶜ] 0 := meromorphicOrderAt_eq_top_iff.mp hw
    have h0' : f =ᶠ[nhds w] 0 :=
      ((hf (Set.mem_univ w)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        (analyticAt_const.meromorphicNFAt)).mp h0
    obtain ⟨U, hU0, hUo, hUw⟩ := eventually_nhds_iff.mp h0'
    filter_upwards [hUo.mem_nhds hUw] with y hy
    change meromorphicOrderAt f y = ⊤
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hy)] with u hu
    exact hU0 u hu
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hne_top : meromorphicOrderAt f w ≠ ⊤ := hw
    have hev : ∀ᶠ u in nhdsWithin w {w}ᶜ, f u ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf (Set.mem_univ w)).meromorphicAt).mp hne_top
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨U, hUne, hUo, hUw⟩ := eventually_nhds_iff.mp hev
    filter_upwards [hUo.mem_nhds hUw] with y hy
    intro htop
    have hy0 : f =ᶠ[nhdsWithin y {y}ᶜ] 0 := meromorphicOrderAt_eq_top_iff.mp htop
    have hboth : ∀ᶠ u in nhdsWithin y {y}ᶜ, f u = 0 ∧ (u ≠ w → f u ≠ 0) :=
      hy0.and (nhdsWithin_le_nhds (Filter.mem_of_superset (hUo.mem_nhds hy) (fun u hu => hUne u hu)))
    have hboth2 : ∀ᶠ u in nhdsWithin y {y}ᶜ, u = w :=
      hboth.mono fun u ⟨h1, h2⟩ => by by_contra huw; exact h2 huw h1
    have hne_w : ∀ᶠ u in nhdsWithin y {y}ᶜ, u ≠ w := by
      by_cases hyw : y = w
      · subst hyw; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hyw)
    have hfalse : ∀ᶠ u in nhdsWithin y {y}ᶜ, False :=
      (hboth2.and hne_w).mono fun u ⟨h1, h2⟩ => h2 h1
    have hbot : nhdsWithin y {y}ᶜ = ⊥ := Filter.eventually_false_iff_eq_bot.mp hfalse
    exact (Filter.NeBot.ne (inferInstance : (nhdsWithin y {y}ᶜ).NeBot)) hbot
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  rcases isClopen_iff.mp hclopen with hEmpty | hUniv
  · intro hz; exact (Set.eq_empty_iff_forall_notMem.mp hEmpty z) hz
  · exfalso
    apply hne
    funext w
    have hw : meromorphicOrderAt f w = ⊤ := by
      have : w ∈ S := by rw [hUniv]; trivial
      exact this
    have h0 : f =ᶠ[nhds w] 0 :=
      ((hf (Set.mem_univ w)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        analyticAt_const.meromorphicNFAt).mp (meromorphicOrderAt_eq_top_iff.mp hw)
    exact h0.eq_of_nhds

private lemma codiscreteWithin_univ_add_const (c : ℂ) {p : ℂ → Prop}
    (hp : ∀ᶠ z in Filter.codiscreteWithin Set.univ, p z) :
    ∀ᶠ z in Filter.codiscreteWithin Set.univ, p (z + c) := by
  rw [Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE] at hp ⊢
  intro z _
  have h1 := hp (z + c) (Set.mem_univ _)
  have hcont : Filter.Tendsto (fun w : ℂ => w + c) (nhdsWithin z {z}ᶜ) (nhdsWithin (z + c) {z + c}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_add_const c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    intro heq
    exact hw (add_right_cancel heq)
  exact hcont.eventually h1

private lemma toMeromorphicNFOn_periodic (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ))
    {g : ℂ → ℂ} (hg : MeromorphicOn g Set.univ) (hper : isPeriodic periods g) :
    isPeriodic periods (toMeromorphicNFOn g Set.univ) := by
  intro z m
  set ω := latticePt periods m
  let f1 : ℂ → ℂ := fun w => toMeromorphicNFOn g Set.univ (w + ω)
  let f2 : ℂ → ℂ := toMeromorphicNFOn g Set.univ
  have hf2 : MeromorphicNFOn f2 Set.univ := meromorphicNFOn_toMeromorphicNFOn g Set.univ
  have hf1 : MeromorphicNFOn f1 Set.univ := by
    have hrange : Set.range (fun x : ℂ => x + ω) = Set.univ :=
      Set.eq_univ_of_forall fun y => ⟨y - ω, sub_add_cancel y ω⟩
    have h := (meromorphicNFOn_comp_add_const_iff_meromorphicNFOn (c := ω) (U := Set.univ) (f := f2)).mpr
      (by simpa [hrange] using hf2)
    exact h
  have hcod : f1 =ᶠ[Filter.codiscreteWithin Set.univ] f2 := by
    have hA : f2 =ᶠ[Filter.codiscreteWithin Set.univ] g := (toMeromorphicNFOn_eqOn_codiscrete hg).symm
    have hB : f1 =ᶠ[Filter.codiscreteWithin Set.univ] (fun w => g (w + ω)) :=
      codiscreteWithin_univ_add_const ω hA
    filter_upwards [hA, hB] with w hwA hwB
    rw [hwB, hper w m, ← hwA]
  exact congrFun (meromorphicNFOn_eq_of_codiscrete hf1 hf2 hcod) z

private structure EllipticFn (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) where
  toFun : ℂ → ℂ
  nf : MeromorphicNFOn toFun Set.univ
  periodic : isPeriodic periods toFun

private lemma EllipticFn.ext {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    {f g : EllipticFn periods} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

private lemma EllipticFn.ext_codiscrete {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    {f g : EllipticFn periods} (h : f.toFun =ᶠ[Filter.codiscreteWithin Set.univ] g.toFun) :
    f = g :=
  EllipticFn.ext (meromorphicNFOn_eq_of_codiscrete f.nf g.nf h)

private def EllipticFn.mkOfMero {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (g : ℂ → ℂ) (hg : MeromorphicOn g Set.univ) (hper : isPeriodic periods g) :
    EllipticFn periods where
  toFun := toMeromorphicNFOn g Set.univ
  nf := meromorphicNFOn_toMeromorphicNFOn g Set.univ
  periodic := toMeromorphicNFOn_periodic periods hg hper

private lemma EllipticFn.mkOfMero_codiscrete {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (g : ℂ → ℂ) (hg : MeromorphicOn g Set.univ) (hper : isPeriodic periods g) :
    (EllipticFn.mkOfMero g hg hper).toFun =ᶠ[Filter.codiscreteWithin Set.univ] g :=
  (toMeromorphicNFOn_eqOn_codiscrete hg).symm

private def EllipticFn.const {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)} (c : ℂ) :
    EllipticFn periods where
  toFun := fun _ => c
  nf := (analyticOnNhd_const (v := c)).meromorphicNFOn
  periodic := fun _ _ => rfl

private instance instZeroEllipticFn (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    Zero (EllipticFn periods) := ⟨EllipticFn.const 0⟩

private instance instOneEllipticFn (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    One (EllipticFn periods) := ⟨EllipticFn.const 1⟩

private instance instAddEllipticFn (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    Add (EllipticFn periods) :=
  ⟨fun f g => EllipticFn.mkOfMero (fun z => f.toFun z + g.toFun z)
    (f.nf.meromorphicOn.add g.nf.meromorphicOn)
    (fun z m => by simp [f.periodic z m, g.periodic z m])⟩

private instance instNegEllipticFn (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    Neg (EllipticFn periods) :=
  ⟨fun f => EllipticFn.mkOfMero (fun z => -f.toFun z)
    f.nf.meromorphicOn.neg
    (fun z m => by simp [f.periodic z m])⟩

private instance instMulEllipticFn (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    Mul (EllipticFn periods) :=
  ⟨fun f g => EllipticFn.mkOfMero (fun z => f.toFun z * g.toFun z)
    (f.nf.meromorphicOn.mul g.nf.meromorphicOn)
    (fun z m => by simp [f.periodic z m, g.periodic z m])⟩

private instance instInvEllipticFn (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    Inv (EllipticFn periods) :=
  ⟨fun f => EllipticFn.mkOfMero (fun z => (f.toFun z)⁻¹)
    f.nf.meromorphicOn.inv
    (fun z m => by simp [f.periodic z m])⟩

private lemma EllipticFn.add_codiscrete {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f g : EllipticFn periods) :
    (f + g).toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun z => f.toFun z + g.toFun z :=
  EllipticFn.mkOfMero_codiscrete _ _ _

private lemma EllipticFn.mul_codiscrete {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f g : EllipticFn periods) :
    (f * g).toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun z => f.toFun z * g.toFun z :=
  EllipticFn.mkOfMero_codiscrete _ _ _

private lemma EllipticFn.neg_codiscrete {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) :
    (-f).toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun z => -f.toFun z :=
  EllipticFn.mkOfMero_codiscrete _ _ _

private lemma EllipticFn.inv_codiscrete {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) :
    f⁻¹.toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun z => (f.toFun z)⁻¹ :=
  EllipticFn.mkOfMero_codiscrete _ _ _

private instance instCommRingEllipticFn (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    CommRing (EllipticFn periods) :=
  { toAdd := instAddEllipticFn periods
    toZero := instZeroEllipticFn periods
    toNeg := instNegEllipticFn periods
    toMul := instMulEllipticFn periods
    toOne := instOneEllipticFn periods
    add_assoc := fun a b c => EllipticFn.ext_codiscrete <| by
      filter_upwards [a.add_codiscrete b, (a + b).add_codiscrete c,
        b.add_codiscrete c, a.add_codiscrete (b + c)] with z h1 h2 h3 h4
      rw [h2, h1, h4, h3, add_assoc]
    zero_add := fun a => EllipticFn.ext_codiscrete <| by
      filter_upwards [(0 : EllipticFn periods).add_codiscrete a] with z h
      rw [h]; change 0 + a.toFun z = a.toFun z; ring
    add_zero := fun a => EllipticFn.ext_codiscrete <| by
      filter_upwards [a.add_codiscrete 0] with z h
      rw [h]; change a.toFun z + 0 = a.toFun z; ring
    add_comm := fun a b => EllipticFn.ext_codiscrete <| by
      filter_upwards [a.add_codiscrete b, b.add_codiscrete a] with z h1 h2
      rw [h1, h2, add_comm]
    neg_add_cancel := fun a => EllipticFn.ext_codiscrete <| by
      filter_upwards [(-a).add_codiscrete a, a.neg_codiscrete] with z h1 h2
      rw [h1, h2]; change -a.toFun z + a.toFun z = 0; ring
    mul_assoc := fun a b c => EllipticFn.ext_codiscrete <| by
      filter_upwards [a.mul_codiscrete b, (a * b).mul_codiscrete c,
        b.mul_codiscrete c, a.mul_codiscrete (b * c)] with z h1 h2 h3 h4
      rw [h2, h1, h4, h3, mul_assoc]
    one_mul := fun a => EllipticFn.ext_codiscrete <| by
      filter_upwards [(1 : EllipticFn periods).mul_codiscrete a] with z h
      rw [h]; change 1 * a.toFun z = a.toFun z; ring
    mul_one := fun a => EllipticFn.ext_codiscrete <| by
      filter_upwards [a.mul_codiscrete 1] with z h
      rw [h]; change a.toFun z * 1 = a.toFun z; ring
    mul_comm := fun a b => EllipticFn.ext_codiscrete <| by
      filter_upwards [a.mul_codiscrete b, b.mul_codiscrete a] with z h1 h2
      rw [h1, h2, mul_comm]
    left_distrib := fun a b c => EllipticFn.ext_codiscrete <| by
      filter_upwards [b.add_codiscrete c, a.mul_codiscrete (b + c),
        a.mul_codiscrete b, a.mul_codiscrete c, (a * b).add_codiscrete (a * c)] with z h1 h2 h3 h4 h5
      rw [h2, h1, h5, h3, h4, mul_add]
    right_distrib := fun a b c => EllipticFn.ext_codiscrete <| by
      filter_upwards [a.add_codiscrete b, (a + b).mul_codiscrete c,
        a.mul_codiscrete c, b.mul_codiscrete c, (a * c).add_codiscrete (b * c)] with z h1 h2 h3 h4 h5
      rw [h2, h1, h5, h3, h4, add_mul]
    zero_mul := fun a => EllipticFn.ext_codiscrete <| by
      filter_upwards [(0 : EllipticFn periods).mul_codiscrete a] with z h
      rw [h]; change 0 * a.toFun z = 0; ring
    mul_zero := fun a => EllipticFn.ext_codiscrete <| by
      filter_upwards [a.mul_codiscrete 0] with z h
      rw [h]; change a.toFun z * 0 = 0; ring
    nsmul := nsmulRec
    zsmul := zsmulRec }

private instance instFieldEllipticFn (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    Field (EllipticFn periods) :=
  { instCommRingEllipticFn periods with
    inv := (instInvEllipticFn periods).inv
    exists_pair_ne := ⟨0, 1, fun h => by
      have h0 := congrFun (congrArg EllipticFn.toFun h) 0
      exact zero_ne_one h0⟩
    mul_inv_cancel := fun a ha => EllipticFn.ext_codiscrete <| by
      have ha_fun : a.toFun ≠ 0 := fun h0 => ha (EllipticFn.ext h0)
      have hord : ∀ u ∈ (Set.univ : Set ℂ), meromorphicOrderAt a.toFun u ≠ ⊤ :=
        fun u _ => meromorphicNFOn_order_ne_top_or_zero a.nf ha_fun u
      have hne : ∀ᶠ z in Filter.codiscreteWithin Set.univ, a.toFun z ≠ 0 :=
        a.nf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero hord
      filter_upwards [a.mul_codiscrete a⁻¹, a.inv_codiscrete, hne] with z h1 h2 h3
      rw [h1, h2]
      exact mul_inv_cancel₀ h3
    inv_zero := EllipticFn.ext_codiscrete <| by
      filter_upwards [(0 : EllipticFn periods).inv_codiscrete] with z h
      rw [h]; change (0 : ℂ)⁻¹ = 0; simp
    qsmul := _
    nnqsmul := _ }

private def EllipticFn.constHom (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    ℂ →+* EllipticFn periods where
  toFun := EllipticFn.const
  map_one' := rfl
  map_zero' := rfl
  map_mul' c d := EllipticFn.ext_codiscrete <| by
    filter_upwards [(EllipticFn.const c).mul_codiscrete (EllipticFn.const d)] with z h
    exact h.symm
  map_add' c d := EllipticFn.ext_codiscrete <| by
    filter_upwards [(EllipticFn.const c).add_codiscrete (EllipticFn.const d)] with z h
    exact h.symm

private instance instAlgebraComplexEllipticFn (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) :
    Algebra ℂ (EllipticFn periods) :=
  (EllipticFn.constHom periods).toAlgebra

private lemma EllipticFn.smul_codiscrete {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (c : ℂ) (f : EllipticFn periods) :
    (c • f).toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun z => c * f.toFun z := by
  change (EllipticFn.const c * f).toFun =ᶠ[_] _
  exact (EllipticFn.const c).mul_codiscrete f

private lemma EllipticFn.order_periodic {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (z : ℂ) (m : Fin 2 → ℤ) :
    meromorphicOrderAt f.toFun (z + latticePt periods m) = meromorphicOrderAt f.toFun z := by
  have hf1 : MeromorphicAt f.toFun (z + latticePt periods m) := (f.nf (Set.mem_univ _)).meromorphicAt
  have hf2 : MeromorphicAt f.toFun z := (f.nf (Set.mem_univ _)).meromorphicAt
  have hcont : Filter.Tendsto (fun w : ℂ => w - latticePt periods m)
      (nhdsWithin (z + latticePt periods m) {z + latticePt periods m}ᶜ) (nhdsWithin z {z}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (continuous_sub_right (latticePt periods m)).continuousAt (x := z + latticePt periods m)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hzw
      apply hw
      linear_combination hzw
  by_cases htop : meromorphicOrderAt f.toFun z = ⊤
  · rw [htop, meromorphicOrderAt_eq_top_iff]
    have h0 := meromorphicOrderAt_eq_top_iff.mp htop
    filter_upwards [hcont.eventually h0] with w hw
    have hper := f.periodic (w - latticePt periods m) m
    simpa [sub_add_cancel] using hper.trans hw
  · lift meromorphicOrderAt f.toFun z to ℤ using htop with n hn
    rw [meromorphicOrderAt_eq_int_iff hf1]
    obtain ⟨g, hga, hgnz, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf2).mp hn.symm
    refine ⟨fun w => g (w - latticePt periods m), ?_, by simpa using hgnz, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w => w - latticePt periods m) (z + latticePt periods m) := by fun_prop
      exact hga.comp_of_eq h1 (add_sub_cancel_right z (latticePt periods m))
    · filter_upwards [hcont.eventually hfg] with w hw
      have hper : f.toFun w = f.toFun (w - latticePt periods m) := by
        have hp := f.periodic (w - latticePt periods m) m
        rwa [sub_add_cancel] at hp
      rw [hper]
      simpa [sub_sub, add_comm (latticePt periods m) z] using hw

private lemma EllipticFn.order_add_ge {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f g : EllipticFn periods) (z : ℂ) {n : WithTop ℤ}
    (hf : n ≤ meromorphicOrderAt f.toFun z) (hg : n ≤ meromorphicOrderAt g.toFun z) :
    n ≤ meromorphicOrderAt (f + g).toFun z := by
  have heq : (f + g).toFun =ᶠ[nhdsWithin z {z}ᶜ] (fun w => f.toFun w + g.toFun w) :=
    ((f + g).nf (Set.mem_univ z)).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
      ((f.nf (Set.mem_univ z)).meromorphicAt.add (g.nf (Set.mem_univ z)).meromorphicAt)
      (Set.mem_univ z) (accPt_univ_complex z) (f.add_codiscrete g)
  rw [meromorphicOrderAt_congr heq]
  exact (le_min hf hg).trans (meromorphicOrderAt_add (f.nf (Set.mem_univ z)).meromorphicAt
    (g.nf (Set.mem_univ z)).meromorphicAt)

private lemma EllipticFn.order_mul {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f g : EllipticFn periods) (z : ℂ) :
    meromorphicOrderAt (f * g).toFun z = meromorphicOrderAt f.toFun z + meromorphicOrderAt g.toFun z := by
  have heq : (f * g).toFun =ᶠ[nhdsWithin z {z}ᶜ] (fun w => f.toFun w * g.toFun w) :=
    ((f * g).nf (Set.mem_univ z)).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
      ((f.nf (Set.mem_univ z)).meromorphicAt.mul (g.nf (Set.mem_univ z)).meromorphicAt)
      (Set.mem_univ z) (accPt_univ_complex z) (f.mul_codiscrete g)
  rw [meromorphicOrderAt_congr heq]
  exact meromorphicOrderAt_mul (f.nf (Set.mem_univ z)).meromorphicAt
    (g.nf (Set.mem_univ z)).meromorphicAt

private lemma EllipticFn.order_smul_ge {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (c : ℂ) (f : EllipticFn periods) (z : ℂ) :
    meromorphicOrderAt f.toFun z ≤ meromorphicOrderAt (c • f).toFun z := by
  change _ ≤ meromorphicOrderAt (EllipticFn.const c * f).toFun z
  rw [EllipticFn.order_mul]
  by_cases hc : c = 0
  · subst hc
    have h0 : meromorphicOrderAt (EllipticFn.const (periods := periods) 0).toFun z = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)
    rw [h0, WithTop.top_add]
    exact le_top
  · have h1 : meromorphicOrderAt (EllipticFn.const (periods := periods) c).toFun z = 0 := by
      change meromorphicOrderAt (fun _ : ℂ => c) z = 0
      rw [meromorphicOrderAt_const]; simp [hc]
    rw [h1, zero_add]

private lemma EllipticFn.poleSet_finite {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) :
    Set.Finite {s ∈ fundParaHalf periods | meromorphicOrderAt f.toFun s < 0} := by
  have hfin := MeromorphicOn.divisor_support_finite_of_subset
    (f := f.toFun) (U := fundPara periods) (V := fundParaHalf periods)
    (fun z _ => (f.nf (Set.mem_univ z)).meromorphicAt)
    (isCompact_fundPara periods) (fundParaHalf_subset_fundPara periods)
  refine hfin.subset ?_
  rintro s ⟨hs_mem, hs_neg⟩
  rw [Function.mem_support, MeromorphicOn.divisor_apply
    (fun z _ => (f.nf (Set.mem_univ z)).meromorphicAt) hs_mem]
  have hne_top : meromorphicOrderAt f.toFun s ≠ ⊤ := ne_of_lt (hs_neg.trans (WithTop.coe_lt_top 0))
  lift meromorphicOrderAt f.toFun s to ℤ using hne_top with n hn
  rw [WithTop.untop₀_coe]
  exact ne_of_lt (WithTop.coe_lt_zero.mp hs_neg)

private def EllipticFn.poleFinset {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) : Finset ℂ :=
  f.poleSet_finite.toFinset

private def EllipticFn.poleOrd {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (s : ℂ) : ℕ :=
  (-(meromorphicOrderAt f.toFun s).untop₀).toNat

private def EllipticFn.poleDeg {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) : ℕ :=
  ∑ s ∈ f.poleFinset, f.poleOrd s

private lemma EllipticFn.neg_poleOrd_le {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (s : ℂ) :
    (((-(f.poleOrd s : ℤ)) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f.toFun s := by
  by_cases htop : meromorphicOrderAt f.toFun s = ⊤
  · rw [htop]; exact le_top
  · lift meromorphicOrderAt f.toFun s to ℤ using htop with n hn
    rw [WithTop.coe_le_coe]
    unfold EllipticFn.poleOrd
    rw [← hn, WithTop.untop₀_coe]
    omega

private lemma EllipticFn.finrank_poleSpace_le {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (S : Finset ℂ) (hS : ∀ s ∈ S, s ∈ fundParaHalf periods) (n : ℂ → ℕ) :
    let L : Submodule ℂ (EllipticFn periods) :=
      { carrier := {h | (∀ s ∈ S, (((-(n s : ℤ)) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt h.toFun s) ∧
          (∀ z ∈ fundParaHalf periods, z ∉ S → (0 : WithTop ℤ) ≤ meromorphicOrderAt h.toFun z)}
        zero_mem' := ⟨fun s _ => by
          have h0 : meromorphicOrderAt (0 : EllipticFn periods).toFun s = ⊤ :=
            meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)
          rw [h0]; exact le_top,
          fun z _ _ => by
          have h0 : meromorphicOrderAt (0 : EllipticFn periods).toFun z = ⊤ :=
            meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)
          rw [h0]; exact le_top⟩
        add_mem' := fun {a b} ha hb =>
          ⟨fun s hs => EllipticFn.order_add_ge a b s (ha.1 s hs) (hb.1 s hs),
           fun z hz hzn => EllipticFn.order_add_ge a b z (ha.2 z hz hzn) (hb.2 z hz hzn)⟩
        smul_mem' := fun c {a} ha =>
          ⟨fun s hs => (ha.1 s hs).trans (EllipticFn.order_smul_ge c a s),
           fun z hz hzn => (ha.2 z hz hzn).trans (EllipticFn.order_smul_ge c a z)⟩ }
    Module.Finite ℂ L ∧ Module.finrank ℂ L ≤ 1 + ∑ s ∈ S, n s := by
  intro L
  let shiftFn (s : ℂ) (h : EllipticFn periods) : ℂ → ℂ :=
    toMeromorphicNFOn (fun z => (z - s) ^ (n s) * h.toFun z) Set.univ
  have hshift_mero : ∀ (s : ℂ) (h : EllipticFn periods),
      MeromorphicOn (fun z => (z - s) ^ (n s) * h.toFun z) Set.univ := by
    intro s h
    have h1 : AnalyticOnNhd ℂ (fun z => (z - s) ^ (n s)) Set.univ := fun z _ => by fun_prop
    exact h1.meromorphicOn.mul h.nf.meromorphicOn
  have hshift_analytic : ∀ (s : S) (h : L), AnalyticAt ℂ (shiftFn s.1 h.1) s.1 := by
    intro s h
    have hnf := meromorphicNFOn_toMeromorphicNFOn (fun z => (z - s.1) ^ (n s.1) * h.1.toFun z) Set.univ
    rw [← (hnf (Set.mem_univ s.1)).meromorphicOrderAt_nonneg_iff_analyticAt]
    rw [meromorphicOrderAt_toMeromorphicNFOn (hshift_mero s.1 h.1) (Set.mem_univ s.1)]
    have h1 : MeromorphicAt (fun z => (z - s.1) ^ (n s.1)) s.1 := by fun_prop
    change (0 : WithTop ℤ) ≤ meromorphicOrderAt ((fun z => (z - s.1) ^ (n s.1)) * h.1.toFun) s.1
    rw [meromorphicOrderAt_mul h1 (h.1.nf (Set.mem_univ s.1)).meromorphicAt]
    change (0 : WithTop ℤ) ≤ meromorphicOrderAt ((fun z => z - s.1) ^ (n s.1)) s.1 + meromorphicOrderAt h.1.toFun s.1
    rw [meromorphicOrderAt_pow_id_sub_const]
    have hle := h.2.1 s.1 s.2
    by_cases htop : meromorphicOrderAt h.1.toFun s.1 = ⊤
    · rw [htop, WithTop.add_top]; exact le_top
    · lift meromorphicOrderAt h.1.toFun s.1 to ℤ using htop with k hk
      rw [WithTop.coe_le_coe] at hle
      change ((0 : ℤ) : WithTop ℤ) ≤ ((n s.1 : ℤ) : WithTop ℤ) + (k : WithTop ℤ)
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      omega
  let T : L →ₗ[ℂ] ((s : S) → Fin (n s.1) → ℂ) :=
    { toFun := fun h s k => iteratedDeriv k.val (shiftFn s.1 h.1) s.1
      map_add' := fun h1 h2 => by
        funext s k
        have heq_cod : shiftFn s.1 (h1.1 + h2.1) =ᶠ[Filter.codiscreteWithin Set.univ]
            fun z => shiftFn s.1 h1.1 z + shiftFn s.1 h2.1 z := by
          filter_upwards [(toMeromorphicNFOn_eqOn_codiscrete (hshift_mero s.1 (h1.1 + h2.1))).symm,
            (toMeromorphicNFOn_eqOn_codiscrete (hshift_mero s.1 h1.1)).symm,
            (toMeromorphicNFOn_eqOn_codiscrete (hshift_mero s.1 h2.1)).symm,
            h1.1.add_codiscrete h2.1] with z hz12 hz1 hz2 hadd
          dsimp only [shiftFn] at hz12 hz1 hz2 ⊢
          rw [hz12, hz1, hz2, hadd, mul_add]
        have hnf12 := meromorphicNFOn_toMeromorphicNFOn
          (fun z => (z - s.1) ^ (n s.1) * (h1.1 + h2.1).toFun z) Set.univ
        have ha_sum : AnalyticAt ℂ (fun z => shiftFn s.1 h1.1 z + shiftFn s.1 h2.1 z) s.1 :=
          (hshift_analytic s h1).add (hshift_analytic s h2)
        have hne : shiftFn s.1 (h1.1 + h2.1) =ᶠ[nhdsWithin s.1 {s.1}ᶜ]
            fun z => shiftFn s.1 h1.1 z + shiftFn s.1 h2.1 z :=
          (hnf12 (Set.mem_univ s.1)).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
            ha_sum.meromorphicAt (Set.mem_univ s.1) (accPt_univ_complex s.1) heq_cod
        have hnhds : shiftFn s.1 (h1.1 + h2.1) =ᶠ[nhds s.1]
            fun z => shiftFn s.1 h1.1 z + shiftFn s.1 h2.1 z :=
          ((hnf12 (Set.mem_univ s.1)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
            ha_sum.meromorphicNFAt).mp hne
        change iteratedDeriv k.val (shiftFn s.1 (h1.1 + h2.1)) s.1 =
          iteratedDeriv k.val (shiftFn s.1 h1.1) s.1 + iteratedDeriv k.val (shiftFn s.1 h2.1) s.1
        rw [hnhds.iteratedDeriv_eq]
        exact iteratedDeriv_add ((hshift_analytic s h1).contDiffAt) ((hshift_analytic s h2).contDiffAt)
      map_smul' := fun c h1 => by
        funext s k
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        have heq_cod : shiftFn s.1 (c • h1.1) =ᶠ[Filter.codiscreteWithin Set.univ]
            fun z => c * shiftFn s.1 h1.1 z := by
          filter_upwards [(toMeromorphicNFOn_eqOn_codiscrete (hshift_mero s.1 (c • h1.1))).symm,
            (toMeromorphicNFOn_eqOn_codiscrete (hshift_mero s.1 h1.1)).symm,
            h1.1.smul_codiscrete c] with z hzc hz1 hsmul
          dsimp only [shiftFn] at hzc hz1 ⊢
          rw [hzc, hz1, hsmul]; ring
        have hnfc := meromorphicNFOn_toMeromorphicNFOn
          (fun z => (z - s.1) ^ (n s.1) * (c • h1.1).toFun z) Set.univ
        have ha_c : AnalyticAt ℂ (fun z => c * shiftFn s.1 h1.1 z) s.1 :=
          analyticAt_const.mul (hshift_analytic s h1)
        have hne : shiftFn s.1 (c • h1.1) =ᶠ[nhdsWithin s.1 {s.1}ᶜ]
            fun z => c * shiftFn s.1 h1.1 z :=
          (hnfc (Set.mem_univ s.1)).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
            ha_c.meromorphicAt (Set.mem_univ s.1) (accPt_univ_complex s.1) heq_cod
        have hnhds : shiftFn s.1 (c • h1.1) =ᶠ[nhds s.1]
            fun z => c * shiftFn s.1 h1.1 z :=
          ((hnfc (Set.mem_univ s.1)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
            ha_c.meromorphicNFAt).mp hne
        change iteratedDeriv k.val (shiftFn s.1 (c • h1.1)) s.1 =
          c * iteratedDeriv k.val (shiftFn s.1 h1.1) s.1
        rw [hnhds.iteratedDeriv_eq]
        exact iteratedDeriv_const_mul c ((hshift_analytic s h1).contDiffAt) }
  have hker_const : ∀ h : LinearMap.ker T, h.1.1 = EllipticFn.const (h.1.1.toFun 0) := by
    intro ⟨h, hker⟩
    have hnonneg : ∀ z : ℂ, (0 : WithTop ℤ) ≤ meromorphicOrderAt h.1.toFun z := by
      intro z
      obtain ⟨w, hw, m, rfl⟩ := exists_fundParaHalf_rep periods z
      rw [h.1.order_periodic]
      by_cases hwS : w ∈ S
      · have hzero : ∀ i < n w, iteratedDeriv i (shiftFn w h.1) w = 0 := by
          intro i hi
          have hT := congrFun (congrFun hker ⟨w, hwS⟩) ⟨i, hi⟩
          exact hT
        have hord_ge : (n w : ENat) ≤ analyticOrderAt (shiftFn w h.1) w :=
          (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hshift_analytic ⟨w, hwS⟩ h)).mpr hzero
        have hmero_shift : ((n w : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (shiftFn w h.1) w := by
          rw [(hshift_analytic ⟨w, hwS⟩ h).meromorphicOrderAt_eq]
          cases ha : analyticOrderAt (shiftFn w h.1) w with
          | top => exact le_top
          | coe k =>
            rw [ha, Nat.cast_le] at hord_ge
            exact WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr hord_ge)
        have hm1 : MeromorphicAt (fun z : ℂ => (z - w) ^ (n w)) w := by fun_prop
        rw [meromorphicOrderAt_toMeromorphicNFOn (hshift_mero w h.1) (Set.mem_univ w)] at hmero_shift
        change ((n w : ℤ) : WithTop ℤ) ≤
          meromorphicOrderAt ((fun z : ℂ => (z - w) ^ (n w)) * h.1.toFun) w at hmero_shift
        rw [meromorphicOrderAt_mul hm1 (h.1.nf (Set.mem_univ w)).meromorphicAt] at hmero_shift
        change ((n w : ℤ) : WithTop ℤ) ≤
          meromorphicOrderAt ((fun z : ℂ => z - w) ^ (n w)) w + meromorphicOrderAt h.1.toFun w at hmero_shift
        rw [meromorphicOrderAt_pow_id_sub_const] at hmero_shift
        by_cases htop : meromorphicOrderAt h.1.toFun w = ⊤
        · rw [htop]; exact le_top
        · lift meromorphicOrderAt h.1.toFun w to ℤ using htop with k hk
          change ((n w : ℤ) : WithTop ℤ) ≤ ((n w : ℤ) : WithTop ℤ) + (k : WithTop ℤ) at hmero_shift
          rw [← WithTop.coe_add, WithTop.coe_le_coe] at hmero_shift
          exact WithTop.coe_le_coe.mpr (by omega)
      · exact h.2.2 w hw hwS
    have hdiv : 0 ≤ MeromorphicOn.divisor h.1.toFun Set.univ := by
      intro z
      simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
        MeromorphicOn.divisor_apply h.1.nf.meromorphicOn (Set.mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr (hnonneg z)
    have hana : AnalyticOnNhd ℂ h.1.toFun Set.univ :=
      h.1.nf.divisor_nonneg_iff_analyticOnNhd.mp hdiv
    have hdiff : Differentiable ℂ h.1.toFun := fun z => (hana z (Set.mem_univ z)).differentiableAt
    apply EllipticFn.ext
    funext z
    exact const_of_differentiable_periodic periods hdiff h.1.periodic z
  let ev0 : LinearMap.ker T →ₗ[ℂ] ℂ :=
    { toFun := fun h => h.1.1.toFun 0
      map_add' := fun a b => by
        have ha := hker_const a
        have hb := hker_const b
        have hab := hker_const (a + b)
        have hsum : (a + b).1.1 = EllipticFn.const (a.1.1.toFun 0 + b.1.1.toFun 0) := by
          change a.1.1 + b.1.1 = _
          rw [ha, hb]
          exact ((EllipticFn.constHom periods).map_add _ _).symm
        exact congrFun (congrArg EllipticFn.toFun (hab.symm.trans hsum)) 0
      map_smul' := fun c a => by
        have ha := hker_const a
        have hca := hker_const (c • a)
        have hmul : (c • a).1.1 = EllipticFn.const (c * a.1.1.toFun 0) := by
          change EllipticFn.const c * a.1.1 = _
          rw [ha]
          exact ((EllipticFn.constHom periods).map_mul _ _).symm
        exact congrFun (congrArg EllipticFn.toFun (hca.symm.trans hmul)) 0 }
  have hev0_inj : Function.Injective ev0 := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    change a.1.1.toFun 0 = b.1.1.toFun 0 at hab
    rw [hker_const a, hker_const b, hab]
  haveI : Module.Finite ℂ (LinearMap.ker T) := Module.Finite.of_injective ev0 hev0_inj
  haveI : Module.Finite ℂ (LinearMap.range T) := inferInstance
  haveI : Module.Finite ℂ (L ⧸ LinearMap.ker T) := Module.Finite.equiv (T.quotKerEquivRange).symm
  haveI : Module.Finite ℂ L := Module.Finite.of_submodule_quotient (LinearMap.ker T)
  refine ⟨inferInstance, ?_⟩
  have hker_le : Module.finrank ℂ (LinearMap.ker T) ≤ 1 := by
    calc Module.finrank ℂ (LinearMap.ker T)
        ≤ Module.finrank ℂ ℂ := LinearMap.finrank_le_finrank_of_injective hev0_inj
      _ = 1 := Module.finrank_self ℂ
  have hrange_le : Module.finrank ℂ (LinearMap.range T) ≤ ∑ s ∈ S, n s := by
    calc Module.finrank ℂ (LinearMap.range T)
        ≤ Module.finrank ℂ ((s : S) → Fin (n s.1) → ℂ) := Submodule.finrank_le _
      _ = ∑ s : S, n s.1 := by simp [Module.finrank_pi, Module.finrank_pi_fintype]
      _ = ∑ s ∈ S, n s := Finset.sum_attach S n
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  omega

private lemma EllipticFn.exists_poly_rel_of_gt_poleDeg {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (hnc : ∀ c : ℂ, f ≠ EllipticFn.const c)
    (h : Fin (f.poleDeg + 1) → EllipticFn periods) :
    ∃ A : Fin (f.poleDeg + 1) → Polynomial ℂ,
      (∃ i, A i ≠ 0) ∧ ∑ i, Polynomial.aeval f (A i) * h i = 0 := by
  let d := f.poleDeg
  let S : Finset ℂ := f.poleFinset ∪ Finset.univ.biUnion (fun i => (h i).poleFinset)
  have hS : ∀ s ∈ S, s ∈ fundParaHalf periods := by
    intro s hs
    simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hs
    rcases hs with hf | ⟨i, hi⟩
    · exact (f.poleSet_finite.mem_toFinset.mp hf).1
    · exact ((h i).poleSet_finite.mem_toFinset.mp hi).1
  let n0 : ℂ → ℕ := fun s => Finset.univ.sup (fun i => (h i).poleOrd s)
  let M : ℕ := ∑ s ∈ S, n0 s
  let N : ℕ := M + 1
  let nN : ℂ → ℕ := fun s => n0 s + N * f.poleOrd s
  have hsum_f : ∑ s ∈ S, f.poleOrd s = d := by
    have hsub : f.poleFinset ⊆ S := Finset.subset_union_left
    rw [← Finset.sum_subset hsub]
    · rfl
    · intro s hs hs_not
      have hs_mem := hS s hs
      have hnonneg : ¬ meromorphicOrderAt f.toFun s < 0 := by
        intro hlt
        exact hs_not (f.poleSet_finite.mem_toFinset.mpr ⟨hs_mem, hlt⟩)
      push Not at hnonneg
      unfold EllipticFn.poleOrd
      have huntop : 0 ≤ (meromorphicOrderAt f.toFun s).untop₀ := WithTop.untop₀_nonneg.mpr hnonneg
      omega
  have hsum_nN : ∑ s ∈ S, nN s = M + N * d := by
    simp only [nN, M, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_f]
  let L : Submodule ℂ (EllipticFn periods) :=
    { carrier := {g | (∀ s ∈ S, (((-(nN s : ℤ)) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g.toFun s) ∧
        (∀ z ∈ fundParaHalf periods, z ∉ S → (0 : WithTop ℤ) ≤ meromorphicOrderAt g.toFun z)}
      zero_mem' := ⟨fun s _ => by
        have h0 : meromorphicOrderAt (0 : EllipticFn periods).toFun s = ⊤ :=
          meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)
        rw [h0]; exact le_top,
        fun z _ _ => by
        have h0 : meromorphicOrderAt (0 : EllipticFn periods).toFun z = ⊤ :=
          meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => rfl)
        rw [h0]; exact le_top⟩
      add_mem' := fun {a b} ha hb =>
        ⟨fun s hs => EllipticFn.order_add_ge a b s (ha.1 s hs) (hb.1 s hs),
         fun z hz hzn => EllipticFn.order_add_ge a b z (ha.2 z hz hzn) (hb.2 z hz hzn)⟩
      smul_mem' := fun c {a} ha =>
        ⟨fun s hs => (ha.1 s hs).trans (EllipticFn.order_smul_ge c a s),
         fun z hz hzn => (ha.2 z hz hzn).trans (EllipticFn.order_smul_ge c a z)⟩ }
  obtain ⟨hL_fin, hL_rank⟩ := EllipticFn.finrank_poleSpace_le S hS nN
  -- Show f^j * h i ∈ L for every (i, j) ∈ Fin (d+1) × Fin (N+1)
  have hpow_order : ∀ (k : ℕ) (z : ℂ),
      meromorphicOrderAt (f ^ k).toFun z = k • meromorphicOrderAt f.toFun z := by
    intro k z
    induction k with
    | zero =>
      simp only [pow_zero, zero_smul]
      change meromorphicOrderAt (fun _ : ℂ => (1 : ℂ)) z = 0
      rw [meromorphicOrderAt_const]; simp
    | succ k ih =>
      rw [pow_succ, EllipticFn.order_mul, ih, succ_nsmul]
  have hmem_L : ∀ (ij : Fin (d + 1) × Fin (N + 1)), f ^ ij.2.val * h ij.1 ∈ L := by
    rintro ⟨i, j⟩
    constructor
    · intro s hs
      rw [EllipticFn.order_mul, hpow_order]
      have hf_ge := f.neg_poleOrd_le s
      have hh_ge : (((-(n0 s : ℤ)) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (h i).toFun s := by
        have hle : (h i).poleOrd s ≤ n0 s := Finset.le_sup (f := fun i => (h i).poleOrd s) (Finset.mem_univ i)
        exact (WithTop.coe_le_coe.mpr (by omega)).trans ((h i).neg_poleOrd_le s)
      have hfk_ge : (((-( (N * f.poleOrd s : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ j.val • meromorphicOrderAt f.toFun s := by
        by_cases htop : meromorphicOrderAt f.toFun s = ⊤
        · rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
          · rw [hj0, zero_smul]
            exact WithTop.coe_le_coe.mpr (by omega)
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
            rw [htop, hk, succ_nsmul, WithTop.add_top]; exact le_top
        · lift meromorphicOrderAt f.toFun s to ℤ using htop with a ha
          rw [WithTop.coe_le_coe] at hf_ge
          change (((-( (N * f.poleOrd s : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ (((j.val : ℤ) * a : ℤ) : WithTop ℤ)
          rw [WithTop.coe_le_coe]
          have hjN : (j.val : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr (Nat.le_of_lt_succ j.isLt)
          have hfp : (0 : ℤ) ≤ (f.poleOrd s : ℤ) := Int.natCast_nonneg _
          have hj0 : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg _
          have hN0 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg _
          have hcast : ((N * f.poleOrd s : ℕ) : ℤ) = (N : ℤ) * (f.poleOrd s : ℤ) := Nat.cast_mul _ _
          rw [hcast]
          by_cases ha0 : 0 ≤ a
          · nlinarith
          · nlinarith
      calc (((-(nN s : ℤ)) : ℤ) : WithTop ℤ)
          = (((-( (N * f.poleOrd s : ℕ) : ℤ)) : ℤ) : WithTop ℤ) + (((-(n0 s : ℤ)) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]; congr 1; simp [nN]
        _ ≤ j.val • meromorphicOrderAt f.toFun s + meromorphicOrderAt (h i).toFun s :=
              add_le_add hfk_ge hh_ge
    · intro z hz hz_not
      rw [EllipticFn.order_mul, hpow_order]
      have hf_nn : (0 : WithTop ℤ) ≤ meromorphicOrderAt f.toFun z := by
        by_contra hlt; push Not at hlt
        exact hz_not (Finset.mem_union_left _ (f.poleSet_finite.mem_toFinset.mpr ⟨hz, hlt⟩))
      have hh_nn : (0 : WithTop ℤ) ≤ meromorphicOrderAt (h i).toFun z := by
        by_contra hlt; push Not at hlt
        exact hz_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, (h i).poleSet_finite.mem_toFinset.mpr ⟨hz, hlt⟩⟩))
      have hfk_nn : (0 : WithTop ℤ) ≤ j.val • meromorphicOrderAt f.toFun z := by
        cases ho : meromorphicOrderAt f.toFun z with
        | top =>
          rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
          · rw [hj0, zero_smul]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
            rw [hk, succ_nsmul, WithTop.add_top]; exact le_top
        | coe a =>
          rw [ho] at hf_nn
          change ((0 : ℤ) : WithTop ℤ) ≤ (a : WithTop ℤ) at hf_nn
          rw [WithTop.coe_le_coe] at hf_nn
          change ((0 : ℤ) : WithTop ℤ) ≤ ((j.val : ℤ) * a : ℤ)
          rw [WithTop.coe_le_coe]
          exact mul_nonneg (Int.natCast_nonneg _) hf_nn
      simpa using add_le_add hfk_nn hh_nn
  -- Pigeonhole: (d+1)*(N+1) > finrank ℂ L, so linearly dependent over ℂ!
  let vec : Fin (d + 1) × Fin (N + 1) → L := fun ij => ⟨f ^ ij.2.val * h ij.1, hmem_L ij⟩
  have hcard_gt : Module.finrank ℂ L < Fintype.card (Fin (d + 1) × Fin (N + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hrank : Module.finrank ℂ L ≤ 1 + (M + N * d) := by rwa [hsum_nN] at hL_rank
    have hgt : 1 + (M + N * d) < (d + 1) * (N + 1) := by
      dsimp only [N]
      nlinarith
    omega
  have hnot_ind : ¬ LinearIndependent ℂ vec := fun hind => by
    have hle := LinearIndependent.fintype_card_le_finrank hind
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_ind
  obtain ⟨c, hsum0, ⟨⟨i0, j0⟩, hne0⟩⟩ := hnot_ind
  let A : Fin (d + 1) → Polynomial ℂ := fun i =>
    ∑ j : Fin (N + 1), Polynomial.C (c (i, j)) * Polynomial.X ^ j.val
  refine ⟨A, ⟨i0, ?_⟩, ?_⟩
  · intro hA0
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff j0.val) hA0
    simp only [A, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single j0] at hcoeff
    · simp only [ite_true] at hcoeff
      exact hne0 hcoeff
    · intro j _ hne
      simp [Fin.val_ne_of_ne hne, Fin.val_ne_of_ne hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ j0) hmem
  · have hsum_val : ∑ ij : Fin (d + 1) × Fin (N + 1), c ij • (f ^ ij.2.val * h ij.1) = 0 := by
      have := congrArg Subtype.val hsum0
      simpa [vec] using this
    rw [Fintype.sum_prod_type] at hsum_val
    convert hsum_val using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Finset.sum_mul, Algebra.smul_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma EllipticFn.not_algebraic_of_nonconst {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (hnc : ∀ c : ℂ, f ≠ EllipticFn.const c) :
    ¬ IsAlgebraic ℂ f := by
  rintro ⟨p, hp_ne, hp_root⟩
  -- On a codiscrete set, f.toFun z is a root of p, so f.toFun takes finitely many values
  have hcod : ∀ᶠ z in Filter.codiscreteWithin Set.univ, p.eval (f.toFun z) = 0 := by
    have haeval : ∀ (q : Polynomial ℂ),
        (Polynomial.aeval f q).toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun z => q.eval (f.toFun z) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add]
        filter_upwards [(Polynomial.aeval f p₁).add_codiscrete (Polynomial.aeval f p₂), ih₁, ih₂] with z h1 h2 h3
        rw [h1, h2, h3, Polynomial.eval_add]
      | monomial k a =>
        rw [Polynomial.aeval_monomial]
        have hpow : ∀ m : ℕ, (f ^ m).toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun z => (f.toFun z) ^ m := by
          intro m
          induction m with
          | zero => exact Filter.Eventually.of_forall fun _ => by simp; rfl
          | succ m ihm =>
            rw [pow_succ]
            filter_upwards [(f ^ m).mul_codiscrete f, ihm] with z h1 h2
            rw [h1, h2, pow_succ]
        filter_upwards [(EllipticFn.const a).mul_codiscrete (f ^ k), hpow k] with z h1 h2
        change (EllipticFn.const a * f ^ k).toFun z = _
        rw [h1, h2]
        simp [EllipticFn.const, Polynomial.eval_monomial]
    filter_upwards [haeval p] with z hz
    rw [← hz, hp_root]
    rfl
  -- Pick one point z0 where f is analytic and p.eval (f z0) = 0
  have hana_cod : ∀ᶠ z in Filter.codiscreteWithin Set.univ, AnalyticAt ℂ f.toFun z :=
    f.nf.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hboth : ∀ᶠ z in Filter.codiscreteWithin Set.univ, AnalyticAt ℂ f.toFun z ∧ p.eval (f.toFun z) = 0 :=
    hana_cod.and hcod
  -- CodiscreteWithin univ is nonempty (in fact NeBot)
  have hne_bot : (Filter.codiscreteWithin (Set.univ : Set ℂ)).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hmem : (∅ : Set ℂ) ∈ Filter.codiscreteWithin Set.univ := by rw [hbot]; trivial
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE] at hmem
    exact Filter.NeBot.ne (inferInstance : (nhdsWithin (0 : ℂ) {0}ᶜ).NeBot)
      (Filter.empty_mem_iff_bot.mp (by simpa using hmem 0 (Set.mem_univ _)))
  obtain ⟨z0, hana0, hroot0⟩ := hboth.exists
  -- Since p.roots is finite, f.toFun is constant near z0, hence constant everywhere!
  let c0 : ℂ := f.toFun z0
  have hev_eq : f.toFun =ᶠ[nhds z0] fun _ => c0 := by
    have hfin_roots : Set.Finite {y : ℂ | p.eval y = 0} := by
      refine (p.roots.toFinset.finite_toSet).subset ?_
      intro y hy
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      exact hy
    -- Distance from c0 to all other roots is positive
    have hex_eps : ∃ ε > 0, ∀ y : ℂ, p.eval y = 0 → y ∈ Metric.ball c0 ε → y = c0 := by
      let others : Set ℂ := {y : ℂ | p.eval y = 0} \ {c0}
      have hfin_oth : others.Finite := hfin_roots.sdiff
      rcases others.eq_empty_or_nonempty with hemp | hne_oth
      · refine ⟨1, zero_lt_one, fun y hy _ => ?_⟩
        by_contra hyc
        exact Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hy, hyc⟩
      · obtain ⟨y_min, hy_min, hmin⟩ := Set.exists_min_image others (fun y => dist y c0) hfin_oth hne_oth
        have hpos : 0 < dist y_min c0 := dist_pos.mpr hy_min.2
        refine ⟨dist y_min c0, hpos, fun y hy hball => ?_⟩
        by_contra hyc
        have := hmin y ⟨hy, hyc⟩
        rw [Metric.mem_ball] at hball
        linarith
    obtain ⟨ε, hε, hball_eq⟩ := hex_eps
    have hcont := hana0.continuousAt
    have hpre : ∀ᶠ z in nhds z0, f.toFun z ∈ Metric.ball c0 ε :=
      hcont.eventually (Metric.ball_mem_nhds c0 hε)
    have hcod_nhds : ∀ᶠ z in nhdsWithin z0 {z0}ᶜ, p.eval (f.toFun z) = 0 := by
      have h1 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hcod z0 (Set.mem_univ _)
      simp only [Set.compl_univ, Set.union_empty] at h1
      exact h1
    have hne_c0 : f.toFun =ᶠ[nhdsWithin z0 {z0}ᶜ] fun _ => c0 := by
      filter_upwards [nhdsWithin_le_nhds hpre, hcod_nhds] with z hz1 hz2
      exact hball_eq (f.toFun z) hz2 hz1
    exact ((f.nf (Set.mem_univ z0)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      analyticAt_const.meromorphicNFAt).mp hne_c0
  -- So (f - const c0) has meromorphicOrderAt = ⊤ at z0, hence f - const c0 = 0!
  have hsub0 : f - EllipticFn.const c0 = 0 := by
    by_contra hne
    have hord := meromorphicNFOn_order_ne_top_or_zero (f - EllipticFn.const c0).nf
      (fun h => hne (EllipticFn.ext h)) z0
    apply hord
    rw [meromorphicOrderAt_eq_top_iff]
    have hsub_cod : (f - EllipticFn.const c0).toFun =ᶠ[Filter.codiscreteWithin Set.univ]
        fun z => f.toFun z - c0 := by
      change (f + -EllipticFn.const c0).toFun =ᶠ[_] _
      filter_upwards [f.add_codiscrete (-EllipticFn.const c0),
        (EllipticFn.const c0).neg_codiscrete] with z h1 h2
      rw [h1, h2]; change f.toFun z + -c0 = f.toFun z - c0; ring
    have hsub_ne : (f - EllipticFn.const c0).toFun =ᶠ[nhdsWithin z0 {z0}ᶜ] fun z => f.toFun z - c0 :=
      ((f - EllipticFn.const c0).nf (Set.mem_univ z0)).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
        (hana0.meromorphicAt.sub analyticAt_const.meromorphicAt) (Set.mem_univ z0)
        (accPt_univ_complex z0) hsub_cod
    filter_upwards [hsub_ne, nhdsWithin_le_nhds hev_eq] with z hz1 hz2
    rw [hz1, hz2, sub_self]
  exact hnc c0 (sub_eq_zero.mp hsub0)

private lemma EllipticFn.finrank_over_adjoin_le {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (hnc : ∀ c : ℂ, f ≠ EllipticFn.const c) :
    Module.Finite (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) (EllipticFn periods) ∧
      Module.finrank (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) (EllipticFn periods) ≤ f.poleDeg := by
  have hnot_alg := f.not_algebraic_of_nonconst hnc
  -- Every family of (poleDeg + 1) elements is linearly dependent over ℂ⟮f⟯
  have hdep : ∀ h : Fin (f.poleDeg + 1) → EllipticFn periods,
      ¬ LinearIndependent (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) h := by
    intro h hind
    obtain ⟨A, ⟨i0, hAi0⟩, hsum⟩ := f.exists_poly_rel_of_gt_poleDeg hnc h
    have haeval_mem : ∀ q : Polynomial ℂ, Polynomial.aeval f q ∈ (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add]
        exact add_mem ih₁ ih₂
      | monomial k a =>
        rw [Polynomial.aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ a)
          (pow_mem (IntermediateField.mem_adjoin_simple_self ℂ f) k)
    let coeff : Fin (f.poleDeg + 1) → ℂ⟮f⟯ := fun i =>
      ⟨Polynomial.aeval f (A i), haeval_mem (A i)⟩
    have hsum' : ∑ i, coeff i • h i = 0 := hsum
    have hc0 := Fintype.linearIndependent_iff.mp hind coeff hsum' i0
    have hval0 : Polynomial.aeval f (A i0) = 0 := congrArg Subtype.val hc0
    exact hnot_alg ⟨A i0, hAi0, hval0⟩
  -- Deduce Module.Finite and finrank ≤ f.poleDeg from no linear independent family of size d+1!
  have hfin : Module.Finite (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) (EllipticFn periods) := by
    by_contra hnot_fin
    -- Pick a basis; its index set is infinite, so injects Fin (d+1)
    let b := Module.Basis.ofVectorSpace (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) (EllipticFn periods)
    have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℂ⟮f⟯ (EllipticFn periods)) := by
      by_contra hfin_idx
      rw [not_infinite_iff_finite] at hfin_idx
      exact hnot_fin (Module.Finite.of_basis b)
    let emb : ℕ ↪ Module.Basis.ofVectorSpaceIndex ℂ⟮f⟯ (EllipticFn periods) :=
      Infinite.natEmbedding _
    let embFin : Fin (f.poleDeg + 1) ↪ _ := (Fin.valEmbedding).trans emb
    exact hdep (b ∘ embFin) (b.linearIndependent.comp embFin embFin.injective)
  refine ⟨hfin, ?_⟩
  by_contra hgt
  push Not at hgt
  let b := Module.finBasis (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) (EllipticFn periods)
  let embFin : Fin (f.poleDeg + 1) ↪ Fin (Module.finrank ℂ⟮f⟯ (EllipticFn periods)) :=
    Fin.castLEEmb (Nat.succ_le_of_lt hgt)
  exact hdep (b ∘ embFin) (b.linearIndependent.comp embFin embFin.injective)

/-! ## Section 5B: Function Field Embedding into Elliptic Functions and Primitive Generator -/

private lemma EllipticFn.eval_eq_of_codiscrete_and_analytic {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (g : EllipticFn periods) {h : ℂ → ℂ} {z : ℂ}
    (hcod : g.toFun =ᶠ[Filter.codiscreteWithin Set.univ] h) (hh : AnalyticAt ℂ h z) :
    AnalyticAt ℂ g.toFun z ∧ g.toFun z = h z := by
  have hne : g.toFun =ᶠ[nhdsWithin z {z}ᶜ] h :=
    (g.nf (Set.mem_univ z)).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
      hh.meromorphicAt (Set.mem_univ z) (accPt_univ_complex z) hcod
  have hnhds : g.toFun =ᶠ[nhds z] h :=
    ((g.nf (Set.mem_univ z)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hh.meromorphicNFAt).mp hne
  exact ⟨hh.congr hnhds.symm, hnhds.eq_of_nhds⟩

private lemma EllipticFn.add_analyticAt {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f g : EllipticFn periods) {z : ℂ}
    (hf : AnalyticAt ℂ f.toFun z) (hg : AnalyticAt ℂ g.toFun z) :
    AnalyticAt ℂ (f + g).toFun z ∧ (f + g).toFun z = f.toFun z + g.toFun z :=
  EllipticFn.eval_eq_of_codiscrete_and_analytic (f + g) (f.add_codiscrete g) (hf.add hg)

private lemma EllipticFn.mul_analyticAt {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f g : EllipticFn periods) {z : ℂ}
    (hf : AnalyticAt ℂ f.toFun z) (hg : AnalyticAt ℂ g.toFun z) :
    AnalyticAt ℂ (f * g).toFun z ∧ (f * g).toFun z = f.toFun z * g.toFun z :=
  EllipticFn.eval_eq_of_codiscrete_and_analytic (f * g) (f.mul_codiscrete g) (hf.mul hg)

private lemma EllipticFn.pow_analyticAt {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) {z : ℂ} (hf : AnalyticAt ℂ f.toFun z) (k : ℕ) :
    AnalyticAt ℂ (f ^ k).toFun z ∧ (f ^ k).toFun z = (f.toFun z) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨analyticAt_const, ?_⟩
    simp only [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨ha, he⟩ := EllipticFn.mul_analyticAt (f ^ k) f ih.1 hf
    exact ⟨ha, by rw [he, ih.2]⟩

private lemma EllipticFn.aeval_analyticAt {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) {z : ℂ} (hf : AnalyticAt ℂ f.toFun z) (p : Polynomial ℂ) :
    AnalyticAt ℂ (Polynomial.aeval f p).toFun z ∧ (Polynomial.aeval f p).toFun z = p.eval (f.toFun z) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.eval_add]
    obtain ⟨ha, he⟩ := EllipticFn.add_analyticAt _ _ ih₁.1 ih₂.1
    exact ⟨ha, by rw [he, ih₁.2, ih₂.2]⟩
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have hc : AnalyticAt ℂ (EllipticFn.const (periods := periods) a).toFun z := analyticAt_const
    obtain ⟨hpk, hpe⟩ := f.pow_analyticAt hf k
    obtain ⟨ha, he⟩ := EllipticFn.mul_analyticAt (EllipticFn.const a) (f ^ k) hc hpk
    refine ⟨ha, ?_⟩
    change (EllipticFn.const a * f ^ k).toFun z = _
    rw [he, hpe]; rfl

private lemma EllipticFn.sum_analyticAt {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    {α : Type*} (s : Finset α) (g : α → EllipticFn periods) {z : ℂ}
    (hg : ∀ i ∈ s, AnalyticAt ℂ (g i).toFun z) :
    AnalyticAt ℂ (∑ i ∈ s, g i).toFun z ∧ (∑ i ∈ s, g i).toFun z = ∑ i ∈ s, (g i).toFun z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨analyticAt_const, rfl⟩
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have ha := hg a (Finset.mem_insert_self a s)
    obtain ⟨hs_a, hs_e⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    obtain ⟨hsum_a, hsum_e⟩ := EllipticFn.add_analyticAt (g a) (∑ i ∈ s, g i) ha hs_a
    exact ⟨hsum_a, by rw [hsum_e, hs_e]⟩

private def toSectionRing {K : Type} [Field K]
    (A : Over (Spec (.of K))) (U : A.left.Opens) : CommRingCat.of K ⟶ Γ(A.left, U) :=
  (Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ U (fun _ _ => trivial)

private lemma toSectionRing_finiteType {K : Type} [Field K]
    (A : Over (Spec (.of K))) [IsProper A.hom] {U : A.left.Opens} (hU : IsAffineOpen U) :
    (toSectionRing A U).hom.FiniteType := by
  have htopK : IsAffineOpen (⊤ : (Spec (.of K)).Opens) := isAffineOpen_top (Spec (.of K))
  have hFT_app : (A.hom.appLE ⊤ U (fun _ _ => trivial)).hom.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE A.hom htopK hU (fun _ _ => trivial)
  have hFT_iso : ((Scheme.ΓSpecIso (.of K)).inv).hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
  exact hFT_app.comp hFT_iso

private lemma sectionValue_toSectionRing {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} (x : ComplexPoint K A)
    {U : A.left.Opens} (hU : IsAffineOpen U) (hx : pointSupport x ∈ U) (k : K) :
    sectionValue x U (toSectionRing A U k) = algebraMap K ℂ k := by
  rw [sectionValue_eq_hom x U hx]
  have htopK : IsAffineOpen (⊤ : (Spec (.of K)).Opens) := isAffineOpen_top (Spec (.of K))
  have hle : U ≤ A.hom ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) := fun _ _ => trivial
  have hspec : Spec.map (toSectionRing A U ≫ sectionValueHom x U hx) =
      Spec.map (CommRingCat.ofHom (algebraMap K ℂ)) := by
    calc Spec.map (toSectionRing A U ≫ sectionValueHom x U hx)
        = Spec.map (sectionValueHom x U hx) ≫ Spec.map (toSectionRing A U) :=
            Spec.map_comp _ _
      _ = Spec.map (sectionValueHom x U hx) ≫ hU.fromSpec ≫ A.hom := by
            congr 1
            rw [← IsAffineOpen.SpecMap_appLE_fromSpec A.hom htopK hU hle,
              IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
            rfl
      _ = (Spec.map (sectionValueHom x U hx) ≫ hU.fromSpec) ≫ A.hom := by
            rw [Category.assoc]
      _ = x.left ≫ A.hom := by rw [specMap_sectionValueHom_fromSpec x hU hx]
      _ = Spec.map (CommRingCat.ofHom (algebraMap K ℂ)) := x.w
  have heq := Spec.map_inj.mp hspec
  exact congrArg (fun f : CommRingCat.of K ⟶ .of ℂ => f k) heq

private lemma exists_functionField_embedding_complex
    (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [IsProper A.hom] [GeometricallyIntegral A.hom]
    (U : A.left.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    ∃ emb : A.left.functionField →+* ℂ,
      ∀ k : K, emb (algebraMap Γ(A.left, U) A.left.functionField (toSectionRing A U k)) =
        algebraMap K ℂ k := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  haveI : IsDomain Γ(A.left, U) := IsIntegral.component_integral U
  haveI : IsFractionRing Γ(A.left, U) A.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.left U hU
  letI : Algebra K Γ(A.left, U) := (toSectionRing A U).hom.toAlgebra
  haveI : Algebra.FiniteType K Γ(A.left, U) := toSectionRing_finiteType A hU
  let toFF : K →+* A.left.functionField :=
    (algebraMap Γ(A.left, U) A.left.functionField).comp (toSectionRing A U).hom
  letI : Algebra K A.left.functionField := toFF.toAlgebra
  -- Countability of K, Γ(A.left, U), and A.left.functionField
  haveI hcnt_K : Countable K := by
    let b := Module.finBasis ℚ K
    exact Function.Injective.countable b.repr.injective
  haveI hcnt_R : Countable Γ(A.left, U) := by
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := Γ(A.left, U))
    let φ : MvPolynomial s K →ₐ[K] Γ(A.left, U) := MvPolynomial.aeval Subtype.val
    have hsurj : Function.Surjective φ := by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
      convert hs using 1
      ext x; simp
    obtain ⟨g, hg⟩ := hsurj.hasRightInverse
    haveI : Countable (MvPolynomial s K) :=
      Function.Injective.countable (f := fun p : AddMonoidAlgebra K (s →₀ ℕ) => p.coeff)
        (fun a b h => by cases a; cases b; congr)
    exact Function.Injective.countable hg.injective
  haveI hcnt_FF : Countable A.left.functionField := by
    let divMap : Γ(A.left, U) × Γ(A.left, U) → A.left.functionField := fun p =>
      algebraMap Γ(A.left, U) A.left.functionField p.1 /
        algebraMap Γ(A.left, U) A.left.functionField p.2
    have hsurj : Function.Surjective divMap := fun x => by
      obtain ⟨a, b, _, hx⟩ := IsFractionRing.div_surjective (A := Γ(A.left, U)) x
      exact ⟨(a, b), hx⟩
    obtain ⟨g, hg⟩ := hsurj.hasRightInverse
    exact Function.Injective.countable hg.injective
  -- Transcendence bases of A.left.functionField / K and ℂ / K
  have hind0_F : AlgebraicIndependent K ((↑) : (∅ : Set A.left.functionField) → A.left.functionField) :=
    algebraicIndependent_empty_type
  obtain ⟨t, _, htb_F⟩ := exists_isTranscendenceBasis_superset hind0_F
  have hind0_C : AlgebraicIndependent K ((↑) : (∅ : Set ℂ) → ℂ) :=
    algebraicIndependent_empty_type
  obtain ⟨s, _, htb_C⟩ := exists_isTranscendenceBasis_superset hind0_C
  haveI hcnt_t : Countable t := inferInstance
  -- Show s is uncountable (otherwise ℂ would be countable)
  have hnot_cnt_s : ¬ Countable s := by
    intro hcnt_s
    let L : IntermediateField K ℂ := IntermediateField.adjoin K s
    haveI : Algebra.IsAlgebraic L ℂ := by
      have h := htb_C.isAlgebraic_field
      have hr : Set.range ((↑) : s → ℂ) = s := by ext z; simp
      change Algebra.IsAlgebraic (IntermediateField.adjoin K s) ℂ
      rwa [← hr]
    haveI : Countable (MvPolynomial s K) :=
      Function.Injective.countable (f := fun p : AddMonoidAlgebra K (s →₀ ℕ) => p.coeff)
        (fun a b h => by cases a; cases b; congr)
    haveI : Countable (FractionRing (MvPolynomial s K)) := by
      let dm : MvPolynomial s K × MvPolynomial s K → FractionRing (MvPolynomial s K) :=
        fun p => algebraMap _ _ p.1 / algebraMap _ _ p.2
      have hsurj : Function.Surjective dm := fun x => by
        obtain ⟨a, b, _, hx⟩ := IsFractionRing.div_surjective (A := MvPolynomial s K) x
        exact ⟨(a, b), hx⟩
      obtain ⟨g, hg⟩ := hsurj.hasRightInverse
      exact Function.Injective.countable hg.injective
    have hr : Set.range ((↑) : s → ℂ) = s := by ext z; simp
    let eL : FractionRing (MvPolynomial s K) ≃ₐ[K] L :=
      htb_C.1.aevalEquivField.trans (IntermediateField.equivOfEq (by rw [hr]))
    haveI hcnt_L : Countable L := Function.Injective.countable eL.symm.injective
    haveI : Countable (Polynomial L) := by
      haveI : Countable (AddMonoidAlgebra L ℕ) :=
        Function.Injective.countable (f := fun p : AddMonoidAlgebra L ℕ => p.coeff)
          (fun a b h => by cases a; cases b; congr)
      exact Function.Injective.countable Polynomial.toFinsupp_injective
    have huniv_sub : (Set.univ : Set ℂ) ⊆
        ⋃ p : {q : Polynomial L // q ≠ 0}, {z : ℂ | Polynomial.aeval z p.1 = 0} := by
      intro z _
      rw [Set.mem_iUnion]
      have hint : IsIntegral L z := Algebra.IsIntegral.isIntegral z
      exact ⟨⟨minpoly L z, minpoly.ne_zero hint⟩, minpoly.aeval L z⟩
    have hcnt_univ : (Set.univ : Set ℂ).Countable := by
      refine (Set.countable_iUnion fun p : {q : Polynomial L // q ≠ 0} => ?_).mono huniv_sub
      have hmap_ne : p.1.map (algebraMap L ℂ) ≠ 0 := Polynomial.map_ne_zero p.2
      refine ((p.1.map (algebraMap L ℂ)).roots.toFinset.finite_toSet.countable).mono ?_
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hz
    exact not_countable_complex hcnt_univ
  -- Construct injection t ↪ s via cardinality
  have hle_card : Cardinal.mk t ≤ Cardinal.mk s := by
    have ht_le : Cardinal.mk t ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcnt_t
    have hs_gt : Cardinal.aleph0 < Cardinal.mk s := by
      by_contra hle
      push Not at hle
      exact hnot_cnt_s (Cardinal.mk_le_aleph0_iff.mp hle)
    exact ht_le.trans hs_gt.le
  obtain ⟨e⟩ := (Cardinal.le_def t s).mp hle_card
  -- Embed L_F = K(t) into ℂ via e : t ↪ s, then extend via IsAlgClosed.lift
  let L_F : IntermediateField K A.left.functionField := IntermediateField.adjoin K t
  haveI : Algebra.IsAlgebraic L_F A.left.functionField := by
    have h := htb_F.isAlgebraic_field
    have hr : Set.range ((↑) : t → A.left.functionField) = t := by ext z; simp
    change Algebra.IsAlgebraic (IntermediateField.adjoin K t) A.left.functionField
    rwa [← hr]
  have hind_C_t : AlgebraicIndependent K (fun x : t => (e x : ℂ)) :=
    htb_C.1.comp e e.injective
  have hr_t : Set.range ((↑) : t → A.left.functionField) = t := by ext z; simp
  let eF : FractionRing (MvPolynomial t K) ≃ₐ[K] L_F :=
    htb_F.1.aevalEquivField.trans (IntermediateField.equivOfEq (by rw [hr_t]))
  let eC : FractionRing (MvPolynomial t K) ≃ₐ[K] IntermediateField.adjoin K (Set.range (fun x : t => (e x : ℂ))) :=
    hind_C_t.aevalEquivField
  let f₀ : L_F →ₐ[K] ℂ :=
    (IntermediateField.val _).comp (eC.toAlgHom.comp eF.symm.toAlgHom)
  letI : Algebra L_F ℂ := f₀.toRingHom.toAlgebra
  let embL : A.left.functionField →ₐ[L_F] ℂ :=
    IsAlgClosed.lift (R := L_F) (S := A.left.functionField) (M := ℂ)
  refine ⟨embL.toRingHom, fun k => ?_⟩
  change embL (algebraMap K A.left.functionField k) = algebraMap K ℂ k
  have hkL : algebraMap K A.left.functionField k = algebraMap L_F A.left.functionField (algebraMap K L_F k) := rfl
  rw [hkL, embL.commutes]
  exact f₀.commutes k

private def omegaSet {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (W : A.left.Opens) : Set ℂ :=
  {z : ℂ | pointSupport (P.uniformize (fun _ => z)) ∈ W}

private def evalSec {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (W : A.left.Opens) (a : Γ(A.left, W)) : ℂ → ℂ :=
  fun z => sectionValue (P.uniformize (fun _ => z)) W a

private lemma uniformize_add_latticePt {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (z : ℂ) (m : Fin 2 → ℤ) :
    P.uniformize (fun _ => z + latticePt P.periods m) = P.uniformize (fun _ => z) := by
  have hlat : P.uniformize (fun _ => latticePt P.periods m) = 1 := by
    rw [P.kernel_iff]
    refine ⟨m, ?_⟩
    funext a
    fin_cases a
    exact (latticePt_eq_periods P.periods m).symm
  have hadd : (fun _ : Fin 1 => z + latticePt P.periods m) =
      (fun _ : Fin 1 => z) + (fun _ : Fin 1 => latticePt P.periods m) := rfl
  rw [hadd, P.map_add, hlat, mul_one]

private lemma evalSec_periodic {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (W : A.left.Opens) (a : Γ(A.left, W)) :
    isPeriodic P.periods (evalSec P W a) := by
  intro z m
  simp only [evalSec, uniformize_add_latticePt]

private lemma omegaSet_isOpen {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) {W : A.left.Opens} (hW : IsAffineOpen W) :
    IsOpen (omegaSet P W) := by
  have h := (P.holomorphic W hW).1
  have hcont : Continuous (fun z : ℂ => (fun _ : Fin 1 => z)) := continuous_pi fun _ => continuous_id
  exact h.preimage hcont

private lemma evalSec_differentiableOn {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) {W : A.left.Opens} (hW : IsAffineOpen W) (a : Γ(A.left, W)) :
    DifferentiableOn ℂ (evalSec P W a) (omegaSet P W) := by
  have hd := (P.holomorphic W hW).2 a
  have hlin : Differentiable ℂ (fun z : ℂ => (fun _ : Fin 1 => z)) :=
    differentiable_pi.mpr fun _ => differentiable_id
  exact hd.comp hlin.differentiableOn fun z hz => hz

private lemma germToFunctionField_res {X : Scheme} [IsIntegral X]
    {U V : X.Opens} (hVU : V ≤ U) [Nonempty V] [Nonempty U] (a : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE hVU).op a) = X.germToFunctionField U a := by
  change (X.presheaf.map (homOfLE hVU).op ≫ X.presheaf.germ V (genericPoint X) _) a =
    X.presheaf.germ U (genericPoint X) _ a
  rw [X.presheaf.germ_res]

private lemma section_not_locally_zero {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    {W : A.left.Opens} (hW : IsAffineOpen W) {a : Γ(A.left, W)} (ha : a ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ omegaSet P W) :
    ¬ (evalSec P W a =ᶠ[nhds z₀] 0) := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  let Z : Set ℂ := {z : ℂ | ∃ (V : A.left.Opens) (_ : IsAffineOpen V),
    z ∈ omegaSet P V ∧ ∃ s : Γ(A.left, V), s ≠ 0 ∧ evalSec P V s =ᶠ[nhds z] 0}
  -- Z is open
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨V, hV, hzV, s, hs, hev⟩
    obtain ⟨S, hS0, hSo, hzS⟩ := eventually_nhds_iff.mp hev
    filter_upwards [(hSo.inter (omegaSet_isOpen P hV)).mem_nhds ⟨hzS, hzV⟩] with y ⟨hyS, hyV⟩
    refine ⟨V, hV, hyV, s, hs, ?_⟩
    filter_upwards [hSo.mem_nhds hyS] with u hu
    exact hS0 u hu
  -- Zᶜ is open via clearing denominators in functionField + identity principle on a connected ball
  have hZc_open : IsOpen Zᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨W₀, hW₀, hzW₀, _⟩ :=
      exists_isAffineOpen_mem_and_subset (x := pointSupport (P.uniformize (fun _ => z)))
        (U := ⊤) trivial
    have hΩ₀_open : IsOpen (omegaSet P W₀) := omegaSet_isOpen P hW₀
    obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hΩ₀_open z hzW₀
    filter_upwards [Metric.ball_mem_nhds z hr_pos] with z₁ hz₁
    rintro ⟨V, hV, hz₁V, s, hs, hev⟩
    have hz₁W₀ : z₁ ∈ omegaSet P W₀ := hball_sub hz₁
    let I : A.left.Opens := V ⊓ W₀
    have hz₁I : pointSupport (P.uniformize (fun _ => z₁)) ∈ I := ⟨hz₁V, hz₁W₀⟩
    haveI : Nonempty I := ⟨⟨_, hz₁I⟩⟩
    haveI : Nonempty V := ⟨⟨_, hz₁V⟩⟩
    haveI : Nonempty W₀ := ⟨⟨_, hz₁W₀⟩⟩
    haveI : IsDomain Γ(A.left, W₀) := IsIntegral.component_integral W₀
    haveI : IsFractionRing Γ(A.left, W₀) A.left.functionField :=
      functionField_isFractionRing_of_isAffineOpen A.left W₀ hW₀
    let s_I : Γ(A.left, I) := A.left.presheaf.map (homOfLE inf_le_left).op s
    have hs_I_ne : s_I ≠ 0 := fun h0 => hs (map_injective_of_isIntegral A.left (homOfLE inf_le_left)
      (by simpa [s_I] using h0))
    obtain ⟨c, d, hd_nzd, hcd⟩ :=
      IsFractionRing.div_surjective (A := Γ(A.left, W₀)) (A.left.germToFunctionField I s_I)
    have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_nzd
    have hff_eq : A.left.germToFunctionField W₀ c =
        A.left.germToFunctionField W₀ d * A.left.germToFunctionField I s_I := by
      have hd_ff : algebraMap Γ(A.left, W₀) A.left.functionField d ≠ 0 :=
        (map_ne_zero_iff _ (A.left.germToFunctionField_injective W₀)).mpr hd_ne
      exact ((div_eq_iff hd_ff).mp hcd).trans (mul_comm _ _)
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, map_zero] at hff_eq
      have hd_ff : A.left.germToFunctionField W₀ d ≠ 0 :=
        (map_ne_zero_iff _ (A.left.germToFunctionField_injective W₀)).mpr hd_ne
      have hs_ff : A.left.germToFunctionField I s_I ≠ 0 :=
        (map_ne_zero_iff _ (A.left.germToFunctionField_injective I)).mpr hs_I_ne
      exact mul_ne_zero hd_ff hs_ff hff_eq.symm
    have hI_eq : A.left.presheaf.map (homOfLE inf_le_right).op c =
        A.left.presheaf.map (homOfLE inf_le_right).op d * s_I := by
      apply A.left.germToFunctionField_injective I
      rw [map_mul, germToFunctionField_res, germToFunctionField_res]
      exact hff_eq
    have hc_ev0 : evalSec P W₀ c =ᶠ[nhds z₁] 0 := by
      have hI_open : IsOpen (omegaSet P V ∩ omegaSet P W₀) :=
        (omegaSet_isOpen P hV).inter hΩ₀_open
      filter_upwards [hI_open.mem_nhds ⟨hz₁V, hz₁W₀⟩, hev] with y ⟨hyV, hyW₀⟩ hsy0
      have hyI : pointSupport (P.uniformize (fun _ => y)) ∈ I := ⟨hyV, hyW₀⟩
      calc evalSec P W₀ c y
          = evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op c) y :=
              (sectionValue_restrict _ inf_le_right hyI c).symm
        _ = evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op d * s_I) y := by
              rw [hI_eq]
        _ = evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op d) y *
              evalSec P I s_I y := by
              simp only [evalSec, sectionValue_eq_hom _ I hyI, map_mul]
        _ = evalSec P W₀ d y * evalSec P V s y := by
              unfold evalSec
              rw [sectionValue_restrict _ inf_le_right hyI d,
                sectionValue_restrict _ inf_le_left hyI s]
        _ = 0 := by rw [hsy0]; simp
    have hana_ball : AnalyticOnNhd ℂ (evalSec P W₀ c) (Metric.ball z r) :=
      ((evalSec_differentiableOn P hW₀ c).mono hball_sub).analyticOnNhd Metric.isOpen_ball
    have hzero_ball : Set.EqOn (evalSec P W₀ c) 0 (Metric.ball z r) :=
      hana_ball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball z r).isPreconnected hz₁ hc_ev0
    have hz_in_Z : z ∈ Z := by
      refine ⟨W₀, hW₀, hzW₀, c, hc_ne, ?_⟩
      filter_upwards [Metric.ball_mem_nhds z hr_pos] with y hy
      exact hzero_ball hy
    exact hz hz_in_Z
  -- Zᶜ is nonempty via a generic complex point built from exists_functionField_embedding_complex
  have hZc_nonempty : Zᶜ.Nonempty := by
    obtain ⟨U, hU, h0U, _⟩ :=
      exists_isAffineOpen_mem_and_subset (x := pointSupport (P.uniformize (fun _ => 0)))
        (U := ⊤) trivial
    haveI : Nonempty U := ⟨⟨_, h0U⟩⟩
    haveI : IsDomain Γ(A.left, U) := IsIntegral.component_integral U
    haveI : IsFractionRing Γ(A.left, U) A.left.functionField :=
      functionField_isFractionRing_of_isAffineOpen A.left U hU
    obtain ⟨emb, hemb_K⟩ := exists_functionField_embedding_complex K A U hU
    let φ_ring : Γ(A.left, U) →+* ℂ := emb.comp (algebraMap Γ(A.left, U) A.left.functionField)
    let φ : Γ(A.left, U) ⟶ .of ℂ := CommRingCat.ofHom φ_ring
    have htopK : IsAffineOpen (⊤ : (Spec (.of K)).Opens) := isAffineOpen_top (Spec (.of K))
    have hle : U ≤ A.hom ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) := fun _ _ => trivial
    have hφ_comp : toSectionRing A U ≫ φ = CommRingCat.ofHom (algebraMap K ℂ) := by
      ext k; exact hemb_K k
    let x_left : Spec (.of ℂ) ⟶ A.left := Spec.map φ ≫ hU.fromSpec
    have hx_over : x_left ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K ℂ)) := by
      dsimp only [x_left]
      rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec A.hom htopK hU hle,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
        ← Spec.map_comp_assoc, ← Spec.map_comp]
      change Spec.map (toSectionRing A U ≫ φ) = _
      rw [hφ_comp]
    let x_gen : ComplexPoint K A := Over.homMk x_left hx_over
    have hx_mem : pointSupport x_gen ∈ U := by
      rw [pointSupport_eq]
      change hU.fromSpec ((Spec.map φ) (IsLocalRing.closedPoint ℂ)) ∈ (U : Set A.left)
      rw [← hU.range_fromSpec]
      exact Set.mem_range_self _
    have hhom_eq : sectionValueHom x_gen U hx_mem = φ := by
      have h1 := specMap_sectionValueHom_fromSpec x_gen hU hx_mem
      have h2 : Spec.map (sectionValueHom x_gen U hx_mem) ≫ hU.fromSpec =
          Spec.map φ ≫ hU.fromSpec := h1
      exact Spec.map_inj.mp ((cancel_mono hU.fromSpec).mp h2)
    obtain ⟨z_gen_vec, hz_gen_eq⟩ := P.surjective x_gen
    let z_gen : ℂ := z_gen_vec 0
    have hz_gen_uni : P.uniformize (fun _ => z_gen) = x_gen := by
      have : (fun _ : Fin 1 => z_gen) = z_gen_vec := by ext i; fin_cases i; rfl
      rw [this, hz_gen_eq]
    refine ⟨z_gen, ?_⟩
    rintro ⟨V, hV, hzV, s, hs, hev⟩
    have hval0 : sectionValue x_gen V s = 0 := by
      have h0 : evalSec P V s z_gen = 0 := hev.eq_of_nhds
      rwa [evalSec, hz_gen_uni] at h0
    have hxV : pointSupport x_gen ∈ V := by rwa [omegaSet, Set.mem_setOf_eq, hz_gen_uni] at hzV
    let I : A.left.Opens := U ⊓ V
    have hxI : pointSupport x_gen ∈ I := ⟨hx_mem, hxV⟩
    haveI : Nonempty I := ⟨⟨_, hxI⟩⟩
    haveI : Nonempty V := ⟨⟨_, hxV⟩⟩
    let s_I : Γ(A.left, I) := A.left.presheaf.map (homOfLE inf_le_right).op s
    have hs_I_ne : s_I ≠ 0 := fun h0 => hs (map_injective_of_isIntegral A.left (homOfLE inf_le_right)
      (by simpa [s_I] using h0))
    obtain ⟨c, d, hd_nzd, hcd⟩ :=
      IsFractionRing.div_surjective (A := Γ(A.left, U)) (A.left.germToFunctionField I s_I)
    have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_nzd
    have hff_eq : A.left.germToFunctionField U c =
        A.left.germToFunctionField U d * A.left.germToFunctionField I s_I := by
      have hd_ff : algebraMap Γ(A.left, U) A.left.functionField d ≠ 0 :=
        (map_ne_zero_iff _ (A.left.germToFunctionField_injective U)).mpr hd_ne
      exact ((div_eq_iff hd_ff).mp hcd).trans (mul_comm _ _)
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, map_zero] at hff_eq
      have hd_ff : A.left.germToFunctionField U d ≠ 0 :=
        (map_ne_zero_iff _ (A.left.germToFunctionField_injective U)).mpr hd_ne
      have hs_ff : A.left.germToFunctionField I s_I ≠ 0 :=
        (map_ne_zero_iff _ (A.left.germToFunctionField_injective I)).mpr hs_I_ne
      exact mul_ne_zero hd_ff hs_ff hff_eq.symm
    have hI_eq : A.left.presheaf.map (homOfLE inf_le_left).op c =
        A.left.presheaf.map (homOfLE inf_le_left).op d * s_I := by
      apply A.left.germToFunctionField_injective I
      rw [map_mul, germToFunctionField_res, germToFunctionField_res]
      exact hff_eq
    have hc_val0 : sectionValue x_gen U c = 0 := by
      calc sectionValue x_gen U c
          = sectionValue x_gen I (A.left.presheaf.map (homOfLE inf_le_left).op c) :=
              (sectionValue_restrict _ inf_le_left hxI c).symm
        _ = sectionValue x_gen I (A.left.presheaf.map (homOfLE inf_le_left).op d * s_I) := by
              rw [hI_eq]
        _ = sectionValue x_gen I (A.left.presheaf.map (homOfLE inf_le_left).op d) *
              sectionValue x_gen I s_I := by
              simp only [sectionValue_eq_hom _ I hxI, map_mul]
        _ = sectionValue x_gen U d * sectionValue x_gen V s := by
              rw [sectionValue_restrict _ inf_le_left hxI d,
                sectionValue_restrict _ inf_le_right hxI s]
        _ = 0 := by rw [hval0, mul_zero]
    rw [sectionValue_eq_hom x_gen U hx_mem, hhom_eq] at hc_val0
    have hc_ff_ne : algebraMap Γ(A.left, U) A.left.functionField c ≠ 0 :=
      (map_ne_zero_iff _ (A.left.germToFunctionField_injective U)).mpr hc_ne
    exact emb.injective.ne hc_ff_ne (by simpa [φ, φ_ring] using hc_val0)
  -- By connectedness of ℂ, Z = ∅
  have hclopen : IsClopen Z := ⟨isOpen_compl_iff.mp hZc_open, hZ_open⟩
  have hZ_empty : Z = ∅ := by
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exact hemp
    · obtain ⟨z_gen, hz_gen⟩ := hZc_nonempty
      rw [huniv] at hz_gen
      exact (hz_gen trivial).elim
  intro hev
  have : z₀ ∈ Z := ⟨W, hW, hz₀, a, ha, hev⟩
  rw [hZ_empty] at this
  exact this

private lemma evalSec_eventually_ne_zero {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    {W : A.left.Opens} (hW : IsAffineOpen W) {a : Γ(A.left, W)} (ha : a ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ omegaSet P W) :
    ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, evalSec P W a z ≠ 0 := by
  have hana : AnalyticAt ℂ (evalSec P W a) z₀ :=
    (evalSec_differentiableOn P hW a).analyticAt ((omegaSet_isOpen P hW).mem_nhds hz₀)
  rcases hana.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact (section_not_locally_zero P hW ha hz₀ h0).elim
  · exact hne

private lemma omegaSet_mem_nhdsNE {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    (U : A.left.Opens) [Nonempty U] (z₀ : ℂ) :
    omegaSet P U ∈ nhdsWithin z₀ {z₀}ᶜ := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  obtain ⟨W, hW, hzW, _⟩ :=
    exists_isAffineOpen_mem_and_subset (x := pointSupport (P.uniformize (fun _ => z₀)))
      (U := ⊤) trivial
  have hne_inter : (U.1 ∩ W.1).Nonempty := by
    obtain ⟨x, _, hx⟩ := PreirreducibleSpace.isPreirreducible_univ U.1 W.1 U.isOpen W.isOpen
      (by simpa using Set.nonempty_coe_sort.mp ‹Nonempty U›) ⟨_, trivial, hzW⟩
    exact ⟨x, hx⟩
  obtain ⟨y, hyU, hyW⟩ := hne_inter
  obtain ⟨d, hd_le, hyd⟩ := hW.exists_basicOpen_le ⟨y, hyU⟩ hyW
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0] at hyd
    have hbot : A.left.basicOpen (0 : Γ(A.left, W)) = ⊥ := by
      rw [Scheme.basicOpen_eq_bot_iff_forall_evaluation_eq_zero]
      intro _; exact map_zero _
    rw [hbot] at hyd
    exact hyd
  have hne_ev := evalSec_eventually_ne_zero P hW hd_ne hzW
  have hW_mem : omegaSet P W ∈ nhdsWithin z₀ {z₀}ᶜ :=
    nhdsWithin_le_nhds ((omegaSet_isOpen P hW).mem_nhds hzW)
  filter_upwards [hW_mem, hne_ev] with z hzW' hdz
  have hval_ne : A.left.evaluation W (pointSupport (P.uniformize (fun _ => z))) hzW' d ≠ 0 := by
    intro he0
    apply hdz
    simp only [evalSec, sectionValue_eq_hom _ W hzW', sectionValueHom]
    change ((Scheme.SpecToEquivOfField ℂ A.left _).2) (A.left.evaluation W _ hzW' d) = 0
    rw [he0]
    exact map_zero _
  exact hd_le ((A.left.evaluation_ne_zero_iff_mem_basicOpen _ hzW' d).mp hval_ne)

private lemma evalSec_eventually_ne_zero_everywhere {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    {U : A.left.Opens} (hU : IsAffineOpen U) [Nonempty U]
    {b₀ : Γ(A.left, U)} (hb₀ : b₀ ≠ 0) (z₀ : ℂ) :
    ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, evalSec P U b₀ z ≠ 0 := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  obtain ⟨W, hW, hzW, _⟩ :=
    exists_isAffineOpen_mem_and_subset (x := pointSupport (P.uniformize (fun _ => z₀)))
      (U := ⊤) trivial
  haveI : Nonempty W := ⟨⟨_, hzW⟩⟩
  haveI : IsDomain Γ(A.left, W) := IsIntegral.component_integral W
  haveI : IsFractionRing Γ(A.left, W) A.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.left W hW
  let I : A.left.Opens := U ⊓ W
  have hne_I : (U.1 ∩ W.1).Nonempty := by
    obtain ⟨x, _, hx⟩ := PreirreducibleSpace.isPreirreducible_univ U.1 W.1 U.isOpen W.isOpen
      (by simpa using Set.nonempty_coe_sort.mp ‹Nonempty U›) ⟨_, trivial, hzW⟩
    exact ⟨x, hx⟩
  haveI : Nonempty I := ⟨⟨hne_I.some, hne_I.some_mem⟩⟩
  let b₀_I : Γ(A.left, I) := A.left.presheaf.map (homOfLE inf_le_left).op b₀
  have hb₀_I_ne : b₀_I ≠ 0 := fun h0 => hb₀ (map_injective_of_isIntegral A.left
    (homOfLE inf_le_left) (by simpa [b₀_I] using h0))
  obtain ⟨c, d, hd_nzd, hcd⟩ :=
    IsFractionRing.div_surjective (A := Γ(A.left, W)) (A.left.germToFunctionField I b₀_I)
  have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_nzd
  have hff_eq : A.left.germToFunctionField W c =
      A.left.germToFunctionField W d * A.left.germToFunctionField I b₀_I := by
    have hd_ff : algebraMap Γ(A.left, W) A.left.functionField d ≠ 0 :=
      (map_ne_zero_iff _ (A.left.germToFunctionField_injective W)).mpr hd_ne
    exact ((div_eq_iff hd_ff).mp hcd).trans (mul_comm _ _)
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero] at hff_eq
    have hd_ff : A.left.germToFunctionField W d ≠ 0 :=
      (map_ne_zero_iff _ (A.left.germToFunctionField_injective W)).mpr hd_ne
    have hb_ff : A.left.germToFunctionField I b₀_I ≠ 0 :=
      (map_ne_zero_iff _ (A.left.germToFunctionField_injective I)).mpr hb₀_I_ne
    exact mul_ne_zero hd_ff hb_ff hff_eq.symm
  have hI_rel : A.left.presheaf.map (homOfLE inf_le_right).op c =
      A.left.presheaf.map (homOfLE inf_le_right).op d * b₀_I := by
    apply A.left.germToFunctionField_injective I
    rw [map_mul, germToFunctionField_res, germToFunctionField_res]
    exact hff_eq
  filter_upwards [omegaSet_mem_nhdsNE P U z₀,
    nhdsWithin_le_nhds ((omegaSet_isOpen P hW).mem_nhds hzW),
    evalSec_eventually_ne_zero P hW hc_ne hzW] with z hzU hzW' hcz
  have hzI : pointSupport (P.uniformize (fun _ => z)) ∈ I := ⟨hzU, hzW'⟩
  have hmul : evalSec P W c z = evalSec P W d z * evalSec P U b₀ z := by
    calc evalSec P W c z
        = evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op c) z :=
            (sectionValue_restrict _ inf_le_right hzI c).symm
      _ = evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op d * b₀_I) z := by
            rw [hI_rel]
      _ = evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op d) z *
            evalSec P I b₀_I z := by
            simp only [evalSec, sectionValue_eq_hom _ I hzI, map_mul]
      _ = evalSec P W d z * evalSec P U b₀ z := by
            unfold evalSec
            rw [sectionValue_restrict _ inf_le_right hzI d,
              sectionValue_restrict _ inf_le_left hzI b₀]
  intro h0
  rw [h0, mul_zero] at hmul
  exact hcz hmul

private lemma exists_local_meromorphic_evalFF {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    {U : A.left.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (a₀ b₀ : Γ(A.left, U)) (hb₀ : b₀ ≠ 0) (z₀ : ℂ) :
    ∃ (W : A.left.Opens) (_ : IsAffineOpen W) (_ : Nonempty W) (a b : Γ(A.left, W)),
      z₀ ∈ omegaSet P W ∧ b ≠ 0 ∧
      algebraMap Γ(A.left, U) A.left.functionField a₀ /
        algebraMap Γ(A.left, U) A.left.functionField b₀ =
      algebraMap Γ(A.left, W) A.left.functionField a /
        algebraMap Γ(A.left, W) A.left.functionField b ∧
      (fun z => evalSec P U a₀ z / evalSec P U b₀ z) =ᶠ[nhdsWithin z₀ {z₀}ᶜ]
        (fun z => evalSec P W a z / evalSec P W b z) := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  obtain ⟨W, hW, hzW, _⟩ :=
    exists_isAffineOpen_mem_and_subset (x := pointSupport (P.uniformize (fun _ => z₀)))
      (U := ⊤) trivial
  haveI : Nonempty W := ⟨⟨_, hzW⟩⟩
  haveI : IsDomain Γ(A.left, W) := IsIntegral.component_integral W
  haveI : IsFractionRing Γ(A.left, W) A.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.left W hW
  let ξ : A.left.functionField :=
    algebraMap Γ(A.left, U) A.left.functionField a₀ /
      algebraMap Γ(A.left, U) A.left.functionField b₀
  obtain ⟨a, b, hb_nzd, hab⟩ := IsFractionRing.div_surjective (A := Γ(A.left, W)) ξ
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_nzd
  let I : A.left.Opens := U ⊓ W
  have hne_I : (U.1 ∩ W.1).Nonempty := by
    obtain ⟨x, _, hx⟩ := PreirreducibleSpace.isPreirreducible_univ U.1 W.1 U.isOpen W.isOpen
      (by simpa using Set.nonempty_coe_sort.mp ‹Nonempty U›) ⟨_, trivial, hzW⟩
    exact ⟨x, hx⟩
  haveI : Nonempty I := ⟨⟨hne_I.some, hne_I.some_mem⟩⟩
  have hI_cross : A.left.presheaf.map (homOfLE inf_le_left).op a₀ *
        A.left.presheaf.map (homOfLE inf_le_right).op b =
      A.left.presheaf.map (homOfLE inf_le_right).op a *
        A.left.presheaf.map (homOfLE inf_le_left).op b₀ := by
    apply A.left.germToFunctionField_injective I
    simp only [map_mul, germToFunctionField_res]
    have hb₀_ff : A.left.germToFunctionField U b₀ ≠ 0 :=
      (map_ne_zero_iff _ (A.left.germToFunctionField_injective U)).mpr hb₀
    have hb_ff : A.left.germToFunctionField W b ≠ 0 :=
      (map_ne_zero_iff _ (A.left.germToFunctionField_injective W)).mpr hb_ne
    exact (div_eq_div_iff hb₀_ff hb_ff).mp hab.symm
  refine ⟨W, hW, inferInstance, a, b, hzW, hb_ne, hab.symm, ?_⟩
  filter_upwards [omegaSet_mem_nhdsNE P U z₀,
    nhdsWithin_le_nhds ((omegaSet_isOpen P hW).mem_nhds hzW),
    evalSec_eventually_ne_zero_everywhere P hU hb₀ z₀,
    evalSec_eventually_ne_zero P hW hb_ne hzW] with z hzU hzW' hb₀z hbz
  have hzI : pointSupport (P.uniformize (fun _ => z)) ∈ I := ⟨hzU, hzW'⟩
  have hmul : evalSec P U a₀ z * evalSec P W b z = evalSec P W a z * evalSec P U b₀ z := by
    calc evalSec P U a₀ z * evalSec P W b z
        = evalSec P I (A.left.presheaf.map (homOfLE inf_le_left).op a₀) z *
            evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op b) z := by
            unfold evalSec
            rw [sectionValue_restrict _ inf_le_left hzI a₀,
              sectionValue_restrict _ inf_le_right hzI b]
      _ = evalSec P I (A.left.presheaf.map (homOfLE inf_le_left).op a₀ *
            A.left.presheaf.map (homOfLE inf_le_right).op b) z := by
            simp only [evalSec, sectionValue_eq_hom _ I hzI, map_mul]
      _ = evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op a *
            A.left.presheaf.map (homOfLE inf_le_left).op b₀) z := by
            rw [hI_cross]
      _ = evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op a) z *
            evalSec P I (A.left.presheaf.map (homOfLE inf_le_left).op b₀) z := by
            simp only [evalSec, sectionValue_eq_hom _ I hzI, map_mul]
      _ = evalSec P W a z * evalSec P U b₀ z := by
            unfold evalSec
            rw [sectionValue_restrict _ inf_le_right hzI a,
              sectionValue_restrict _ inf_le_left hzI b₀]
  exact (div_eq_div_iff hb₀z hbz).mpr hmul

private lemma evalFF_raw_meromorphic {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    {U : A.left.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (a₀ b₀ : Γ(A.left, U)) (hb₀ : b₀ ≠ 0) :
    MeromorphicOn (fun z => evalSec P U a₀ z / evalSec P U b₀ z) Set.univ := by
  intro z₀ _
  obtain ⟨W, hW, _, a, b, hzW, _, _, hev⟩ :=
    exists_local_meromorphic_evalFF P hU a₀ b₀ hb₀ z₀
  have hana_a : AnalyticAt ℂ (evalSec P W a) z₀ :=
    (evalSec_differentiableOn P hW a).analyticAt ((omegaSet_isOpen P hW).mem_nhds hzW)
  have hana_b : AnalyticAt ℂ (evalSec P W b) z₀ :=
    (evalSec_differentiableOn P hW b).analyticAt ((omegaSet_isOpen P hW).mem_nhds hzW)
  have hmero_W : MeromorphicAt (fun z => evalSec P W a z / evalSec P W b z) z₀ :=
    hana_a.meromorphicAt.div hana_b.meromorphicAt
  exact hmero_W.congr hev.symm

private lemma exists_affineOpen_zero {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) :
    ∃ U : A.left.Opens, IsAffineOpen U ∧ pointSupport (P.uniformize (fun _ => 0)) ∈ U := by
  obtain ⟨U, hU, h0, _⟩ :=
    exists_isAffineOpen_mem_and_subset (x := pointSupport (P.uniformize (fun _ => 0)))
      (U := ⊤) trivial
  exact ⟨U, hU, h0⟩

private def evalFFFun {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1) (ξ : A.left.functionField) : EllipticFn P.periods := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  let U := (exists_affineOpen_zero P).choose
  have hU : IsAffineOpen U := (exists_affineOpen_zero P).choose_spec.1
  haveI : Nonempty U := ⟨⟨_, (exists_affineOpen_zero P).choose_spec.2⟩⟩
  haveI : IsDomain Γ(A.left, U) := IsIntegral.component_integral U
  haveI : IsFractionRing Γ(A.left, U) A.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.left U hU
  have hdiv := IsFractionRing.div_surjective (A := Γ(A.left, U)) ξ
  let a₀ : Γ(A.left, U) := hdiv.choose
  let b₀ : Γ(A.left, U) := hdiv.choose_spec.choose
  have hb₀ : b₀ ≠ 0 := nonZeroDivisors.ne_zero hdiv.choose_spec.choose_spec.1
  refine EllipticFn.mkOfMero (fun z => evalSec P U a₀ z / evalSec P U b₀ z)
    (evalFF_raw_meromorphic P hU a₀ b₀ hb₀) ?_
  intro z m
  dsimp only
  rw [evalSec_periodic P U a₀ z m, evalSec_periodic P U b₀ z m]

private lemma evalFFFun_eq_local_div {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1) (ξ : A.left.functionField)
    {W : A.left.Opens} (hW : IsAffineOpen W) [Nonempty W]
    (a b : Γ(A.left, W)) (hb : b ≠ 0)
    (hξ : algebraMap Γ(A.left, W) A.left.functionField a /
      algebraMap Γ(A.left, W) A.left.functionField b = ξ) :
    (evalFFFun P ξ).toFun =ᶠ[Filter.codiscreteWithin Set.univ]
      (fun z => evalSec P W a z / evalSec P W b z) := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  unfold evalFFFun
  let U := (exists_affineOpen_zero P).choose
  have hU : IsAffineOpen U := (exists_affineOpen_zero P).choose_spec.1
  haveI : Nonempty U := ⟨⟨_, (exists_affineOpen_zero P).choose_spec.2⟩⟩
  haveI : IsDomain Γ(A.left, U) := IsIntegral.component_integral U
  haveI : IsFractionRing Γ(A.left, U) A.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.left U hU
  let hdiv := IsFractionRing.div_surjective (A := Γ(A.left, U)) ξ
  let a₀ : Γ(A.left, U) := hdiv.choose
  let b₀ : Γ(A.left, U) := hdiv.choose_spec.choose
  have hb₀ : b₀ ≠ 0 := nonZeroDivisors.ne_zero hdiv.choose_spec.choose_spec.1
  have hξ₀ : algebraMap Γ(A.left, U) A.left.functionField a₀ /
      algebraMap Γ(A.left, U) A.left.functionField b₀ = ξ :=
    hdiv.choose_spec.choose_spec.2
  have hnf_cod : toMeromorphicNFOn (fun z => evalSec P U a₀ z / evalSec P U b₀ z) Set.univ
      =ᶠ[Filter.codiscreteWithin Set.univ]
      (fun z => evalSec P U a₀ z / evalSec P U b₀ z) :=
    (toMeromorphicNFOn_eqOn_codiscrete (evalFF_raw_meromorphic P hU a₀ b₀ hb₀)).symm
  have hquot_cod : (fun z => evalSec P U a₀ z / evalSec P U b₀ z) =ᶠ[Filter.codiscreteWithin Set.univ]
      (fun z => evalSec P W a z / evalSec P W b z) := by
    rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro z₀ _
    simp only [Set.compl_univ, Set.union_empty]
    let I : A.left.Opens := U ⊓ W
    have hne_I : (U.1 ∩ W.1).Nonempty := by
      obtain ⟨x, _, hx⟩ := PreirreducibleSpace.isPreirreducible_univ U.1 W.1 U.isOpen W.isOpen
        (by simpa using Set.nonempty_coe_sort.mp ‹Nonempty U›)
        (by simpa using Set.nonempty_coe_sort.mp ‹Nonempty W›)
      exact ⟨x, hx⟩
    haveI : Nonempty I := ⟨⟨hne_I.some, hne_I.some_mem⟩⟩
    have hI_cross : A.left.presheaf.map (homOfLE inf_le_left).op a₀ *
          A.left.presheaf.map (homOfLE inf_le_right).op b =
        A.left.presheaf.map (homOfLE inf_le_right).op a *
          A.left.presheaf.map (homOfLE inf_le_left).op b₀ := by
      apply A.left.germToFunctionField_injective I
      simp only [map_mul, germToFunctionField_res]
      have hb₀_ff : A.left.germToFunctionField U b₀ ≠ 0 :=
        (map_ne_zero_iff _ (A.left.germToFunctionField_injective U)).mpr hb₀
      have hb_ff : A.left.germToFunctionField W b ≠ 0 :=
        (map_ne_zero_iff _ (A.left.germToFunctionField_injective W)).mpr hb
      exact (div_eq_div_iff hb₀_ff hb_ff).mp (hξ₀.trans hξ.symm)
    filter_upwards [omegaSet_mem_nhdsNE P U z₀, omegaSet_mem_nhdsNE P W z₀,
      evalSec_eventually_ne_zero_everywhere P hU hb₀ z₀,
      evalSec_eventually_ne_zero_everywhere P hW hb z₀] with z hzU hzW hb₀z hbz
    have hzI : pointSupport (P.uniformize (fun _ => z)) ∈ I := ⟨hzU, hzW⟩
    have hmul : evalSec P U a₀ z * evalSec P W b z = evalSec P W a z * evalSec P U b₀ z := by
      calc evalSec P U a₀ z * evalSec P W b z
          = evalSec P I (A.left.presheaf.map (homOfLE inf_le_left).op a₀) z *
              evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op b) z := by
              unfold evalSec
              rw [sectionValue_restrict _ inf_le_left hzI a₀,
                sectionValue_restrict _ inf_le_right hzI b]
        _ = evalSec P I (A.left.presheaf.map (homOfLE inf_le_left).op a₀ *
              A.left.presheaf.map (homOfLE inf_le_right).op b) z := by
              simp only [evalSec, sectionValue_eq_hom _ I hzI, map_mul]
        _ = evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op a *
              A.left.presheaf.map (homOfLE inf_le_left).op b₀) z := by
              rw [hI_cross]
        _ = evalSec P I (A.left.presheaf.map (homOfLE inf_le_right).op a) z *
              evalSec P I (A.left.presheaf.map (homOfLE inf_le_left).op b₀) z := by
              simp only [evalSec, sectionValue_eq_hom _ I hzI, map_mul]
        _ = evalSec P W a z * evalSec P U b₀ z := by
              unfold evalSec
              rw [sectionValue_restrict _ inf_le_right hzI a,
                sectionValue_restrict _ inf_le_left hzI b₀]
    exact (div_eq_div_iff hb₀z hbz).mpr hmul
  exact hnf_cod.trans hquot_cod

private def evalFF {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1) :
    letI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
    A.left.functionField →+* EllipticFn P.periods := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  have hex : ∃ U : A.left.Opens, IsAffineOpen U ∧ pointSupport (P.uniformize (fun _ => 0)) ∈ U := by
    obtain ⟨U, hU, h0, _⟩ :=
      exists_isAffineOpen_mem_and_subset (x := pointSupport (P.uniformize (fun _ => 0)))
        (U := ⊤) trivial
    exact ⟨U, hU, h0⟩
  let U := hex.choose
  have hU : IsAffineOpen U := hex.choose_spec.1
  haveI : Nonempty U := ⟨⟨_, hex.choose_spec.2⟩⟩
  haveI : IsDomain Γ(A.left, U) := IsIntegral.component_integral U
  haveI : IsFractionRing Γ(A.left, U) A.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.left U hU
  have hΩ_cod : omegaSet P U ∈ Filter.codiscreteWithin Set.univ := by
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro z₀ _
    simp only [Set.compl_univ, Set.union_empty]
    exact omegaSet_mem_nhdsNE P U z₀
  refine
    { toFun := evalFFFun P
      map_one' := by
        apply EllipticFn.ext
        apply meromorphicNFOn_eq_of_codiscrete (evalFFFun P 1).nf (1 : EllipticFn P.periods).nf
        have h1 := evalFFFun_eq_local_div P 1 hU 1 1 one_ne_zero (by simp)
        filter_upwards [h1, hΩ_cod] with z hz hzU
        rw [hz]
        have he1 : evalSec P U 1 z = 1 := by
          simp only [evalSec, sectionValue_eq_hom _ U hzU, map_one]
        rw [he1, div_one]; rfl
      map_zero' := by
        apply EllipticFn.ext
        apply meromorphicNFOn_eq_of_codiscrete (evalFFFun P 0).nf (0 : EllipticFn P.periods).nf
        have h0 := evalFFFun_eq_local_div P 0 hU 0 1 one_ne_zero (by simp)
        filter_upwards [h0, hΩ_cod] with z hz hzU
        rw [hz]
        have he0 : evalSec P U 0 z = 0 := by
          simp only [evalSec, sectionValue_eq_hom _ U hzU, map_zero]
        rw [he0, zero_div]; rfl
      map_mul' := fun ξ₁ ξ₂ => by
        obtain ⟨a₁, b₁, hb₁_nzd, hξ₁⟩ := IsFractionRing.div_surjective (A := Γ(A.left, U)) ξ₁
        obtain ⟨a₂, b₂, hb₂_nzd, hξ₂⟩ := IsFractionRing.div_surjective (A := Γ(A.left, U)) ξ₂
        have hb₁ : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁_nzd
        have hb₂ : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂_nzd
        have hmul_eq : algebraMap Γ(A.left, U) A.left.functionField (a₁ * a₂) /
            algebraMap Γ(A.left, U) A.left.functionField (b₁ * b₂) = ξ₁ * ξ₂ := by
          rw [map_mul, map_mul, mul_div_mul_comm, hξ₁, hξ₂]
        have heq1 := evalFFFun_eq_local_div P ξ₁ hU a₁ b₁ hb₁ hξ₁
        have heq2 := evalFFFun_eq_local_div P ξ₂ hU a₂ b₂ hb₂ hξ₂
        have heq12 := evalFFFun_eq_local_div P (ξ₁ * ξ₂) hU (a₁ * a₂) (b₁ * b₂) (mul_ne_zero hb₁ hb₂) hmul_eq
        apply EllipticFn.ext
        apply meromorphicNFOn_eq_of_codiscrete (evalFFFun P (ξ₁ * ξ₂)).nf
          (evalFFFun P ξ₁ * evalFFFun P ξ₂).nf
        filter_upwards [heq12, heq1, heq2, (evalFFFun P ξ₁).mul_codiscrete (evalFFFun P ξ₂),
          hΩ_cod] with z h12 h1 h2 hm hzU
        rw [h12, hm, h1, h2]
        have hma : evalSec P U (a₁ * a₂) z = evalSec P U a₁ z * evalSec P U a₂ z := by
          simp only [evalSec, sectionValue_eq_hom _ U hzU, map_mul]
        have hmb : evalSec P U (b₁ * b₂) z = evalSec P U b₁ z * evalSec P U b₂ z := by
          simp only [evalSec, sectionValue_eq_hom _ U hzU, map_mul]
        rw [hma, hmb, mul_div_mul_comm]
      map_add' := fun ξ₁ ξ₂ => by
        obtain ⟨a₁, b₁, hb₁_nzd, hξ₁⟩ := IsFractionRing.div_surjective (A := Γ(A.left, U)) ξ₁
        obtain ⟨a₂, b₂, hb₂_nzd, hξ₂⟩ := IsFractionRing.div_surjective (A := Γ(A.left, U)) ξ₂
        have hb₁ : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁_nzd
        have hb₂ : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂_nzd
        have hb₁_ff : algebraMap Γ(A.left, U) A.left.functionField b₁ ≠ 0 :=
          (map_ne_zero_iff _ (A.left.germToFunctionField_injective U)).mpr hb₁
        have hb₂_ff : algebraMap Γ(A.left, U) A.left.functionField b₂ ≠ 0 :=
          (map_ne_zero_iff _ (A.left.germToFunctionField_injective U)).mpr hb₂
        have hadd_eq : algebraMap Γ(A.left, U) A.left.functionField (a₁ * b₂ + a₂ * b₁) /
            algebraMap Γ(A.left, U) A.left.functionField (b₁ * b₂) = ξ₁ + ξ₂ := by
          rw [map_add, map_mul, map_mul, map_mul, ← hξ₁, ← hξ₂, div_add_div _ _ hb₁_ff hb₂_ff]
          ring
        have heq1 := evalFFFun_eq_local_div P ξ₁ hU a₁ b₁ hb₁ hξ₁
        have heq2 := evalFFFun_eq_local_div P ξ₂ hU a₂ b₂ hb₂ hξ₂
        have heq12 := evalFFFun_eq_local_div P (ξ₁ + ξ₂) hU (a₁ * b₂ + a₂ * b₁) (b₁ * b₂)
          (mul_ne_zero hb₁ hb₂) hadd_eq
        have hb₁_cod : ∀ᶠ z in Filter.codiscreteWithin Set.univ, evalSec P U b₁ z ≠ 0 := by
          rw [Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
          intro z₀ _; simp only [Set.compl_univ, Set.union_empty]
          exact evalSec_eventually_ne_zero_everywhere P hU hb₁ z₀
        have hb₂_cod : ∀ᶠ z in Filter.codiscreteWithin Set.univ, evalSec P U b₂ z ≠ 0 := by
          rw [Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
          intro z₀ _; simp only [Set.compl_univ, Set.union_empty]
          exact evalSec_eventually_ne_zero_everywhere P hU hb₂ z₀
        apply EllipticFn.ext
        apply meromorphicNFOn_eq_of_codiscrete (evalFFFun P (ξ₁ + ξ₂)).nf
          (evalFFFun P ξ₁ + evalFFFun P ξ₂).nf
        filter_upwards [heq12, heq1, heq2, (evalFFFun P ξ₁).add_codiscrete (evalFFFun P ξ₂),
          hΩ_cod, hb₁_cod, hb₂_cod] with z h12 h1 h2 ha hzU hbz1 hbz2
        rw [h12, ha, h1, h2]
        have hnum : evalSec P U (a₁ * b₂ + a₂ * b₁) z =
            evalSec P U a₁ z * evalSec P U b₂ z + evalSec P U a₂ z * evalSec P U b₁ z := by
          simp only [evalSec, sectionValue_eq_hom _ U hzU, map_add, map_mul]
        have hden : evalSec P U (b₁ * b₂) z = evalSec P U b₁ z * evalSec P U b₂ z := by
          simp only [evalSec, sectionValue_eq_hom _ U hzU, map_mul]
        rw [hnum, hden, div_add_div _ _ hbz1 hbz2]; ring }

private lemma evalFF_apply_eq_evalSec {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    {W : A.left.Opens} (hW : IsAffineOpen W) [Nonempty W]
    (a : Γ(A.left, W)) {z : ℂ} (hz : z ∈ omegaSet P W) :
    letI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
    AnalyticAt ℂ (evalFF P (A.left.germToFunctionField W a)).toFun z ∧
      (evalFF P (A.left.germToFunctionField W a)).toFun z = evalSec P W a z := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  haveI : IsDomain Γ(A.left, W) := IsIntegral.component_integral W
  have hcod := evalFFFun_eq_local_div P (A.left.germToFunctionField W a) hW a 1 one_ne_zero
    (by rw [map_one, div_one]; rfl)
  have hne : (evalFF P (A.left.germToFunctionField W a)).toFun =ᶠ[nhdsWithin z {z}ᶜ] evalSec P W a := by
    have hcod_z : ∀ᶠ y in nhdsWithin z {z}ᶜ,
        (evalFF P (A.left.germToFunctionField W a)).toFun y = evalSec P W a y / evalSec P W 1 y := by
      have h1 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hcod z (Set.mem_univ _)
      simp only [Set.compl_univ, Set.union_empty] at h1
      exact h1
    filter_upwards [hcod_z, nhdsWithin_le_nhds ((omegaSet_isOpen P hW).mem_nhds hz)] with y hy hyW
    have h1 : evalSec P W 1 y = 1 := by
      simp only [evalSec, sectionValue_eq_hom _ W hyW, map_one]
    rw [hy, h1, div_one]
  have hana : AnalyticAt ℂ (evalSec P W a) z :=
    (evalSec_differentiableOn P hW a).analyticAt ((omegaSet_isOpen P hW).mem_nhds hz)
  have hnhds : (evalFF P (A.left.germToFunctionField W a)).toFun =ᶠ[nhds z] evalSec P W a :=
    (((evalFF P (A.left.germToFunctionField W a)).nf (Set.mem_univ z)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      hana.meromorphicNFAt).mp hne
  exact ⟨hana.congr hnhds.symm, hnhds.eq_of_nhds⟩

private lemma evalFF_toSectionRing {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    {W : A.left.Opens} (hW : IsAffineOpen W) [Nonempty W] (k : K) :
    letI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
    evalFF P (A.left.germToFunctionField W (toSectionRing A W k)) =
      EllipticFn.const (algebraMap K ℂ k) := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  apply EllipticFn.ext
  apply meromorphicNFOn_eq_of_codiscrete
    (evalFF P (A.left.germToFunctionField W (toSectionRing A W k))).nf
    (EllipticFn.const (periods := P.periods) (algebraMap K ℂ k)).nf
  rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  intro z₀ _
  simp only [Set.compl_univ, Set.union_empty]
  filter_upwards [omegaSet_mem_nhdsNE P W z₀] with z hzW
  rw [(evalFF_apply_eq_evalSec P hW (toSectionRing A W k) hzW).2]
  exact sectionValue_toSectionRing (P.uniformize (fun _ => z)) hW hzW k

private lemma exists_nonconst_section {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    {U : A.left.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    letI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
    ∃ f_sec : Γ(A.left, U),
      ∀ c : ℂ, evalFF P (A.left.germToFunctionField U f_sec) ≠ EllipticFn.const c := by
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  have hmem : omegaSet P U ∈ nhdsWithin (0 : ℂ) {0}ᶜ := omegaSet_mem_nhdsNE P U 0
  have hne : (omegaSet P U).Nonempty :=
    Filter.nonempty_of_mem (f := nhdsWithin (0 : ℂ) {0}ᶜ) hmem
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp (omegaSet_isOpen P hU) z₀ hz₀
  let t : ℝ := min (1 / 2) (r / (2 * (‖period0 P.periods‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z₁ : ℂ := z₀ + (t : ℂ) * period0 P.periods
  have hz₁_ball : z₁ ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z₁ - z₀ = (t : ℂ) * period0 P.periods := by ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ r / (2 * (‖period0 P.periods‖ + 1)) := min_le_right _ _
    have hden_pos : (0 : ℝ) < 2 * (‖period0 P.periods‖ + 1) := by positivity
    calc t * ‖period0 P.periods‖
        ≤ (r / (2 * (‖period0 P.periods‖ + 1))) * ‖period0 P.periods‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
      _ < (r / (2 * (‖period0 P.periods‖ + 1))) * (2 * (‖period0 P.periods‖ + 1)) := by
            apply mul_lt_mul_of_pos_left _ (div_pos hr_pos hden_pos)
            linarith [norm_nonneg (period0 P.periods)]
      _ = r := div_mul_cancel₀ r hden_pos.ne'
  have hz₁ : z₁ ∈ omegaSet P U := hball hz₁_ball
  have hne_pt : P.uniformize (fun _ => z₁) ≠ P.uniformize (fun _ => z₀) := by
    intro heq
    have hdiff : P.uniformize (fun _ => (t : ℂ) * period0 P.periods) = 1 := by
      have hadd : (fun _ : Fin 1 => z₁) = (fun _ : Fin 1 => z₀) + (fun _ : Fin 1 => (t : ℂ) * period0 P.periods) := rfl
      rw [hadd, P.map_add] at heq
      exact mul_left_cancel (a := P.uniformize (fun _ => z₀)) (by simpa [mul_one] using heq)
    rw [P.kernel_iff] at hdiff
    obtain ⟨m, hm⟩ := hdiff
    have hv : (fun _ : Fin 1 => (t : ℂ) * period0 P.periods) = P.periods (t • Pi.single 0 1) := by
      rw [map_smul]
      funext a; fin_cases a
      simp [period0, Complex.real_smul]
    rw [hv] at hm
    have hvec := P.periods.injective hm
    have h0 : (m 0 : ℝ) = t := by simpa using congrArg (fun v => v 0) hvec
    have hm0_pos : (0 : ℤ) < m 0 := by exact_mod_cast (h0.symm ▸ ht_pos)
    have hm0_lt : m 0 < (1 : ℤ) := by exact_mod_cast (h0.symm ▸ ht_lt_one)
    omega
  have hex_sec : ∃ f_sec : Γ(A.left, U), evalSec P U f_sec z₁ ≠ evalSec P U f_sec z₀ := by
    by_contra hall
    push Not at hall
    exact hne_pt (eq_of_sectionValue_eq hU hz₁ hz₀ hall)
  obtain ⟨f_sec, hf_ne⟩ := hex_sec
  refine ⟨f_sec, fun c hc => hf_ne ?_⟩
  have h1 := (evalFF_apply_eq_evalSec P hU f_sec hz₁).2
  have h0 := (evalFF_apply_eq_evalSec P hU f_sec hz₀).2
  rw [← h1, ← h0, hc]; rfl

private lemma EllipticFn.poleDeg_pos_of_nonconst {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (hnc : ∀ c : ℂ, f ≠ EllipticFn.const c) :
    0 < f.poleDeg := by
  by_contra h0
  push Not at h0
  have hd0 : f.poleDeg = 0 := Nat.eq_zero_of_le_zero h0
  have hemp : f.poleFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hle : f.poleOrd p ≤ f.poleDeg := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
    have hord_neg : meromorphicOrderAt f.toFun p < 0 := (f.poleSet_finite.mem_toFinset.mp hp).2
    have hord_ne_top : meromorphicOrderAt f.toFun p ≠ ⊤ := ne_of_lt (hord_neg.trans (WithTop.coe_lt_top 0))
    have hord_lt : (meromorphicOrderAt f.toFun p).untop₀ < 0 := by
      cases ho : meromorphicOrderAt f.toFun p with
      | top => exact absurd ho hord_ne_top
      | coe a =>
        rw [ho] at hord_neg
        simpa [WithTop.untop₀_coe] using WithTop.coe_lt_coe.mp hord_neg
    have hpos : 0 < f.poleOrd p := by unfold EllipticFn.poleOrd; omega
    omega
  have hdiff : Differentiable ℂ f.toFun := by
    intro z
    obtain ⟨w, hw, m, rfl⟩ := exists_fundParaHalf_rep periods z
    have hwnot : w ∉ f.poleFinset := by rw [hemp]; exact Finset.notMem_empty w
    have hnn_w : (0 : WithTop ℤ) ≤ meromorphicOrderAt f.toFun w := by
      by_contra hlt
      push Not at hlt
      exact hwnot (f.poleSet_finite.mem_toFinset.mpr ⟨hw, hlt⟩)
    have hnn : (0 : WithTop ℤ) ≤ meromorphicOrderAt f.toFun (w + latticePt periods m) := by
      rwa [f.order_periodic w m]
    have hana : AnalyticAt ℂ f.toFun (w + latticePt periods m) := by
      rcases (meromorphicNFAt_iff_analyticAt_or.mp (f.nf (Set.mem_univ _))) with ha | ⟨_, hneg, _⟩
      · exact ha
      · exact absurd hneg (not_lt.mpr hnn)
    exact hana.differentiableAt
  have hconst := const_of_differentiable_periodic periods hdiff f.periodic
  exact hnc (f.toFun 0) (EllipticFn.ext (funext hconst))

private lemma EllipticFn.exists_many_preimages_large
    {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (hnc : ∀ c : ℂ, f ≠ EllipticFn.const c)
    (U_open : Set ℂ) (hU_open : ∀ p ∈ f.poleFinset, U_open ∈ nhdsWithin p {p}ᶜ) :
    ∃ R : ℝ, ∀ c : ℂ, R < ‖c‖ →
      ∃ S : Finset ℂ, S.card = f.poleDeg ∧
        (∀ z ∈ S, z ∈ U_open ∧ f.toFun z = c ∧ AnalyticAt ℂ f.toFun z ∧ deriv f.toFun z ≠ 0) ∧
        (∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ m : Fin 2 → ℤ, z₁ = z₂ + latticePt periods m → z₁ = z₂) := by
  -- Step 1: Choose δ > 0 so that balls of radius δ around poles in fundParaHalf are disjoint mod Λ
  let toFin1 : ℂ ≃ₗ[ℝ] (Fin 1 → ℂ) :=
    { toFun := fun z _ => z
      invFun := fun v => v 0
      left_inv := fun _ => rfl
      right_inv := fun v => by ext i; fin_cases i; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let pinv : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) := toFin1.trans periods.symm
  have hpinv_lat : ∀ m : Fin 2 → ℤ, pinv (latticePt periods m) = fun i => (m i : ℝ) := by
    intro m
    change periods.symm (fun _ => latticePt periods m) = _
    have : (fun _ : Fin 1 => latticePt periods m) = periods (fun i => (m i : ℝ)) := by
      ext i; fin_cases i; exact latticePt_eq_periods periods m
    rw [this, periods.symm_apply_apply]
  have hpinv_fund : ∀ z ∈ fundParaHalf periods, ∀ i : Fin 2, 0 ≤ pinv z i ∧ pinv z i < 1 := by
    rintro z ⟨⟨a, b⟩, ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, rfl⟩ i
    have hvec : (fun _ : Fin 1 => (a : ℂ) * period0 periods + (b : ℂ) * period1 periods) =
        periods ![a, b] := by
      have hdecomp : (![a, b] : Fin 2 → ℝ) = a • Pi.single 0 1 + b • Pi.single 1 1 := by
        ext j; fin_cases j <;> simp
      rw [hdecomp, map_add, map_smul, map_smul]
      ext j; fin_cases j; simp [period0, period1, Complex.real_smul]
    have hp : pinv ((a : ℂ) * period0 periods + (b : ℂ) * period1 periods) = ![a, b] := by
      change periods.symm (fun _ => (a : ℂ) * period0 periods + (b : ℂ) * period1 periods) = ![a, b]
      rw [hvec, periods.symm_apply_apply]
    rw [hp]
    fin_cases i
    · exact ⟨ha0, ha1⟩
    · exact ⟨hb0, hb1⟩
  have hsep_pair : ∀ p ∈ f.poleFinset, ∀ q ∈ f.poleFinset, p ≠ q →
      ∃ ε > 0, ∀ m : Fin 2 → ℤ, ε ≤ ‖pinv (p - q) - fun i => (m i : ℝ)‖ := by
    intro p hp q hq hpq
    have hp_f := (f.poleSet_finite.mem_toFinset.mp hp).1
    have hq_f := (f.poleSet_finite.mem_toFinset.mp hq).1
    let smallZ : Finset (Fin 2 → ℤ) :=
      Fintype.piFinset fun _ : Fin 2 => ({-1, 0, 1} : Finset ℤ)
    have hsmall_ne : smallZ.Nonempty := ⟨0, by simp [smallZ]⟩
    have hne_m : ∀ m : Fin 2 → ℤ, pinv (p - q) ≠ fun i => (m i : ℝ) := by
      intro m heq
      have hlat : p - q = latticePt periods m := by
        apply pinv.injective
        rw [hpinv_lat, heq]
      have hpeq : p = q + latticePt periods m := by linear_combination hlat
      exact hpq (fundParaHalf_unique periods hp_f hq_f hpeq).1
    obtain ⟨m0, _, hm0_min⟩ := smallZ.exists_min_image
      (fun m => ‖pinv (p - q) - fun i => (m i : ℝ)‖) hsmall_ne
    have hpos0 : 0 < ‖pinv (p - q) - fun i => (m0 i : ℝ)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hne_m m0))
    refine ⟨min (1 / 2) ‖pinv (p - q) - fun i => (m0 i : ℝ)‖, lt_min (by norm_num) hpos0, fun m => ?_⟩
    by_cases hm : m ∈ smallZ
    · exact (min_le_right _ _).trans (hm0_min m hm)
    · refine (min_le_left _ _).trans ?_
      simp only [smallZ, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
        not_forall, not_or] at hm
      obtain ⟨i, hne1, hne0, hne2⟩ := hm
      have hge2 : (2 : ℝ) ≤ |(m i : ℝ)| := by
        have : (2 : ℤ) ≤ |m i| := by rcases abs_cases (m i) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        exact_mod_cast this
      have hp_i := hpinv_fund p hp_f i
      have hq_i := hpinv_fund q hq_f i
      have hpq_lt : |pinv (p - q) i| < 1 := by
        rw [map_sub, Pi.sub_apply, abs_lt]
        constructor <;> linarith
      have hcomp : (1 / 2 : ℝ) ≤ |(pinv (p - q) - fun j => (m j : ℝ)) i| := by
        rw [Pi.sub_apply]
        have htri := abs_sub_abs_le_abs_sub (m i : ℝ) (pinv (p - q) i)
        rw [abs_sub_comm] at htri
        linarith
      exact hcomp.trans (norm_le_pi_norm (pinv (p - q) - fun j => (m j : ℝ)) i)
  have hex_eps0 : ∃ ε₀ > 0, ε₀ ≤ 1 / 2 ∧
      ∀ p ∈ f.poleFinset, ∀ q ∈ f.poleFinset, p ≠ q →
        ∀ m : Fin 2 → ℤ, ε₀ ≤ ‖pinv (p - q) - fun i => (m i : ℝ)‖ := by
    let pairs : Finset (ℂ × ℂ) := (f.poleFinset ×ˢ f.poleFinset).filter fun pq => pq.1 ≠ pq.2
    have hch : ∀ pq : pairs, ∃ ε > 0, ∀ m : Fin 2 → ℤ, ε ≤ ‖pinv (pq.1.1 - pq.1.2) - fun i => (m i : ℝ)‖ := by
      rintro ⟨⟨p, q⟩, hpq⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_product] at hpq
      exact hsep_pair p hpq.1.1 q hpq.1.2 hpq.2
    choose ε hε_pos hε_le using hch
    rcases pairs.eq_empty_or_nonempty with hemp | hne_pairs
    · refine ⟨1 / 2, by norm_num, le_rfl, fun p hp q hq hpq => ?_⟩
      exfalso
      have : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    · have hattach_ne : pairs.attach.Nonempty := Finset.attach_nonempty_iff.mpr hne_pairs
      obtain ⟨pq0, _, hpq0_min⟩ := pairs.attach.exists_min_image ε hattach_ne
      refine ⟨min (1 / 2) (ε pq0), lt_min (by norm_num) (hε_pos pq0), min_le_left _ _,
        fun p hp q hq hpq m => ?_⟩
      let pq : pairs := ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩⟩
      exact ((min_le_right _ _).trans (hpq0_min pq (Finset.mem_attach _ _))).trans (hε_le pq m)
  obtain ⟨ε₀, hε₀_pos, hε₀_half, hε₀_sep⟩ := hex_eps0
  have hpinv_cont : Continuous pinv := LinearMap.continuous_of_finiteDimensional pinv.toLinearMap
  obtain ⟨δ2, hδ2_pos, hδ2_ball⟩ := Metric.continuousAt_iff.mp (hpinv_cont.continuousAt (x := 0)) (ε₀ / 2) (by linarith)
  let δ : ℝ := δ2 / 2
  have hδ_pos : 0 < δ := by positivity
  have hballs_disj : ∀ p ∈ f.poleFinset, ∀ q ∈ f.poleFinset,
      ∀ z₁ ∈ Metric.ball p δ, ∀ z₂ ∈ Metric.ball q δ, ∀ m : Fin 2 → ℤ,
      z₁ = z₂ + latticePt periods m → p = q ∧ m = 0 := by
    intro p hp q hq z₁ hz₁ z₂ hz₂ m heq
    have hw_norm : ‖(z₁ - p) - (z₂ - q)‖ < δ2 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
      calc ‖(z₁ - p) - (z₂ - q)‖
          ≤ ‖z₁ - p‖ + ‖z₂ - q‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add hz₁ hz₂
        _ = δ2 := by dsimp only [δ]; ring
    have hpinv_w : ‖pinv ((z₁ - p) - (z₂ - q))‖ < ε₀ / 2 := by
      have h := hδ2_ball (by simpa [dist_zero_right] using hw_norm)
      simpa [dist_zero_right, map_zero] using h
    have hdiff_eq : pinv (p - q) - (fun i => (m i : ℝ)) = -pinv ((z₁ - p) - (z₂ - q)) := by
      rw [← hpinv_lat m, ← map_sub, ← map_neg]
      congr 1; linear_combination heq
    have hdist_lt : ‖pinv (p - q) - (fun i => (m i : ℝ))‖ < ε₀ / 2 := by
      rw [hdiff_eq, norm_neg]; exact hpinv_w
    have hpq : p = q := by
      by_contra hne
      have hge := hε₀_sep p hp q hq hne m
      linarith
    refine ⟨hpq, ?_⟩
    subst hpq
    rw [sub_self, map_zero, zero_sub, norm_neg] at hdist_lt
    ext i
    have hi : |(m i : ℝ)| < ε₀ / 2 :=
      lt_of_le_of_lt (norm_le_pi_norm (fun j => (m j : ℝ)) i) hdist_lt
    have hi1 : |(m i : ℝ)| < 1 := by linarith
    have hm1 : |m i| < 1 := by exact_mod_cast hi1
    rw [Pi.zero_apply]
    rcases abs_cases (m i) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  -- Step 2: Near each pole p ∈ f.poleFinset, construct f.poleOrd p distinct preimages inside ball p δ ∩ U_open
  have hlocal : ∀ p ∈ f.poleFinset, ∃ R_p : ℝ, ∀ c : ℂ, R_p < ‖c‖ →
      ∃ S_p : Finset ℂ, S_p.card = f.poleOrd p ∧
        ∀ z ∈ S_p, z ∈ Metric.ball p δ ∧ z ∈ U_open ∧ f.toFun z = c ∧
          AnalyticAt ℂ f.toFun z ∧ deriv f.toFun z ≠ 0 := by
    intro p hp
    have hf_ne0 : f ≠ 0 := fun h0 => hnc 0 (by rw [h0]; rfl)
    have hord_neg : meromorphicOrderAt f.toFun p < 0 := (f.poleSet_finite.mem_toFinset.mp hp).2
    have hord_ne_top : meromorphicOrderAt f.toFun p ≠ ⊤ :=
      ne_of_lt (hord_neg.trans (WithTop.coe_lt_top 0))
    let m : ℕ := f.poleOrd p
    have hm_pos : 0 < m := by
      cases ho : meromorphicOrderAt f.toFun p with
      | top => exact absurd ho hord_ne_top
      | coe a =>
        rw [ho] at hord_neg
        have ha : a < 0 := WithTop.coe_lt_coe.mp hord_neg
        change 0 < (-(meromorphicOrderAt f.toFun p).untop₀).toNat
        rw [ho, WithTop.untop₀_coe]; omega
    have hord_f : meromorphicOrderAt f.toFun p = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
      cases ho : meromorphicOrderAt f.toFun p with
      | top => exact absurd ho hord_ne_top
      | coe a =>
        rw [ho] at hord_neg
        have ha : a < 0 := WithTop.coe_lt_coe.mp hord_neg
        have hmeq : (m : ℤ) = -a := by
          change (((-(meromorphicOrderAt f.toFun p).untop₀).toNat : ℤ)) = -a
          rw [ho, WithTop.untop₀_coe]; omega
        rw [WithTop.coe_eq_coe]; omega
    -- Invert f to get g = f⁻¹ with zero of order m at p
    let g : EllipticFn periods := f⁻¹
    have hord_g : meromorphicOrderAt g.toFun p = ((m : ℤ) : WithTop ℤ) := by
      have h1 : g.toFun =ᶠ[nhdsWithin p {p}ᶜ] fun z => (f.toFun z)⁻¹ :=
        (g.nf (Set.mem_univ p)).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
          (f.nf (Set.mem_univ p)).meromorphicAt.inv (Set.mem_univ p) (accPt_univ_complex p)
          f.inv_codiscrete
      rw [meromorphicOrderAt_congr h1]
      change meromorphicOrderAt (f.toFun)⁻¹ p = _
      rw [meromorphicOrderAt_inv, hord_f]
      change (((-(-(m : ℤ))) : ℤ) : WithTop ℤ) = ((m : ℤ) : WithTop ℤ)
      rw [neg_neg]
    obtain ⟨u, hu_ana, hu_ne, hg_eq⟩ :=
      (meromorphicOrderAt_eq_int_iff (g.nf (Set.mem_univ p)).meromorphicAt).mp hord_g
    -- Take analytic m-th root v of u near p
    let v : ℂ → ℂ := fun z =>
      Complex.exp ((1 / (m : ℂ)) * Complex.log (u z / u p)) *
        Complex.exp ((1 / (m : ℂ)) * Complex.log (u p))
    have hv_ana : AnalyticAt ℂ v p := by
      have h1 : AnalyticAt ℂ (fun z => u z / u p) p := hu_ana.div analyticAt_const hu_ne
      have h1_slit : (u p / u p) ∈ Complex.slitPlane := by
        rw [div_self hu_ne]; exact Complex.one_mem_slitPlane
      have hlog : AnalyticAt ℂ (fun z => Complex.log (u z / u p)) p := h1.clog h1_slit
      exact ((analyticAt_const.mul hlog).cexp).mul analyticAt_const
    have hv_ne : v p ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hv_pow : ∀ᶠ z in nhds p, (v z) ^ m = u z := by
      have hu_ev_ne : ∀ᶠ z in nhds p, u z ≠ 0 := hu_ana.continuousAt.eventually_ne hu_ne
      filter_upwards [hu_ev_ne] with z huz
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      dsimp only [v]
      rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have h1 : (m : ℂ) * ((1 / (m : ℂ)) * Complex.log (u z / u p)) = Complex.log (u z / u p) := by
        field_simp
      have h2 : (m : ℂ) * ((1 / (m : ℂ)) * Complex.log (u p)) = Complex.log (u p) := by
        field_simp
      rw [h1, h2, Complex.exp_log (div_ne_zero huz hu_ne), Complex.exp_log hu_ne,
        div_mul_cancel₀ _ hu_ne]
    -- Define local coordinate w(z) = (z - p) * v(z) with strict derivative v p ≠ 0 at p
    let w : ℂ → ℂ := fun z => (z - p) * v z
    have hw_ana : AnalyticAt ℂ w p := (analyticAt_id.sub analyticAt_const).mul hv_ana
    have hw_deriv : HasStrictDerivAt w (v p) p := by
      have hsub : HasStrictDerivAt (fun z => z - p) 1 p := (hasStrictDerivAt_id p).sub_const p
      have hv_sd : HasStrictDerivAt v (deriv v p) p :=
        hv_ana.contDiffAt.hasStrictDerivAt one_ne_zero
      have hmul : HasStrictDerivAt w (1 * v p + (p - p) * deriv v p) p := hsub.mul hv_sd
      have hval : (1 : ℂ) * v p + (p - p) * deriv v p = v p := by ring
      rwa [hval] at hmul
    have hw_p : w p = 0 := by simp [w]
    let locInv : ℂ → ℂ := hw_deriv.localInverse w (v p) p hv_ne
    have hι_sd : HasStrictDerivAt locInv (v p)⁻¹ 0 := by
      simpa [hw_p] using hw_deriv.to_localInverse (f' := v p) (hf' := hv_ne)
    have hι_zero : locInv 0 = p := by
      have h := hw_deriv.eventually_left_inverse (f' := v p) (hf' := hv_ne)
      simpa [hw_p] using h.self_of_nhds
    have hι_right : ∀ᶠ ζ in nhds (0 : ℂ), w (locInv ζ) = ζ := by
      simpa [hw_p] using hw_deriv.eventually_right_inverse (f' := v p) (hf' := hv_ne)
    -- Gather all punctured-neighborhood conditions near p into a single ball Metric.ball p δ₁
    have hfg_ne : f.toFun =ᶠ[nhdsWithin p {p}ᶜ] fun z => ((z - p) ^ m * u z)⁻¹ := by
      have hfinv : f.toFun =ᶠ[nhdsWithin p {p}ᶜ] fun z => (g.toFun z)⁻¹ := by
        have hcod : f.toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun z => (g.toFun z)⁻¹ := by
          have := g.inv_codiscrete
          rwa [inv_inv] at this
        exact (f.nf (Set.mem_univ p)).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
          (g.nf (Set.mem_univ p)).meromorphicAt.inv (Set.mem_univ p) (accPt_univ_complex p) hcod
      filter_upwards [hfinv, hg_eq] with z hz1 hz2
      rw [hz1, hz2]; simp
    obtain ⟨δu, hδu_pos, hu_ana_ball⟩ := hu_ana.exists_ball_analyticOnNhd
    obtain ⟨δw, hδw_pos, hw_ana_ball⟩ := hw_ana.exists_ball_analyticOnNhd
    have hdw_ne : ∀ᶠ z in nhds p, deriv w z ≠ 0 := by
      have hdw_cont : ContinuousAt (deriv w) p := hw_ana.deriv.continuousAt
      have hdw_p : deriv w p = v p := hw_deriv.hasDerivAt.deriv
      exact hdw_cont.eventually_ne (by rwa [hdw_p])
    have hev_p : ∀ᶠ z in nhdsWithin p {p}ᶜ,
        z ∈ Metric.ball p δ ∧ z ∈ Metric.ball p δu ∧ z ∈ Metric.ball p δw ∧ z ∈ U_open ∧
        u z ≠ 0 ∧ (v z) ^ m = u z ∧ deriv w z ≠ 0 ∧ f.toFun z = ((z - p) ^ m * u z)⁻¹ := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ_pos),
        nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδu_pos),
        nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδw_pos),
        hU_open p hp,
        nhdsWithin_le_nhds (hu_ana.continuousAt.eventually_ne hu_ne),
        nhdsWithin_le_nhds hv_pow,
        nhdsWithin_le_nhds hdw_ne, hfg_ne] with z h1 h2 h2w h3 h4 h5 hdw h6
      exact ⟨h1, h2, h2w, h3, h4, h5, hdw, h6⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_p
    obtain ⟨δ₁, hδ₁_pos, hδ₁_prop⟩ := hev_p
    -- Pick ρ > 0 so that for ζ ∈ Metric.ball 0 ρ, locInv ζ ∈ Metric.ball p δ₁ and w (locInv ζ) = ζ
    have hι_cont : ContinuousAt locInv 0 := hι_sd.hasDerivAt.continuousAt
    have hι_ball : ∀ᶠ ζ in nhds (0 : ℂ), locInv ζ ∈ Metric.ball p δ₁ := by
      have : Metric.ball p δ₁ ∈ nhds (locInv 0) := by rw [hι_zero]; exact Metric.ball_mem_nhds p hδ₁_pos
      exact hι_cont.eventually this
    obtain ⟨ρ, hρ_pos, hρ_prop⟩ := Metric.eventually_nhds_iff.mp (hι_ball.and hι_right)
    -- For ‖c‖ > (ρ^m)⁻¹, take the m distinct m-th roots of c⁻¹ in Metric.ball 0 ρ
    refine ⟨(ρ ^ m)⁻¹, fun c hc => ?_⟩
    have hρm_pos : 0 < ρ ^ m := pow_pos hρ_pos m
    have hc_pos : 0 < ‖c‖ := lt_trans (inv_pos.mpr hρm_pos) hc
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
    have hc_inv_lt : ‖c⁻¹‖ < ρ ^ m := by
      rw [norm_inv]
      exact (inv_lt_comm₀ hρm_pos hc_pos).mp hc
    let c₀ : ℂ := Complex.exp ((1 / (m : ℂ)) * Complex.log c⁻¹)
    have hc₀_pow : c₀ ^ m = c⁻¹ := by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      dsimp only [c₀]
      rw [← Complex.exp_nat_mul]
      have : (m : ℂ) * ((1 / (m : ℂ)) * Complex.log c⁻¹) = Complex.log c⁻¹ := by field_simp
      rw [this, Complex.exp_log (inv_ne_zero hc_ne)]
    have hc₀_norm : ‖c₀‖ < ρ := by
      have hpow_lt : ‖c₀‖ ^ m < ρ ^ m := by
        rw [← norm_pow, hc₀_pow]; exact hc_inv_lt
      by_contra hge
      push Not at hge
      exact not_le.mpr hpow_lt (pow_le_pow_left₀ hρ_pos.le hge m)
    have hc₀_ne : c₀ ≠ 0 := Complex.exp_ne_zero _
    let ζ : Fin m → ℂ := fun k =>
      c₀ * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ))
    have hζ_norm : ∀ k : Fin m, ‖ζ k‖ < ρ := by
      intro k
      dsimp only [ζ]
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ))‖ = 1 := by
        have harg : (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (m : ℂ)) =
            (((2 * Real.pi * (k.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
      exact hc₀_norm
    have hζ_ne0 : ∀ k : Fin m, ζ k ≠ 0 := fun k => mul_ne_zero hc₀_ne (Complex.exp_ne_zero _)
    have hζ_pow : ∀ k : Fin m, (ζ k) ^ m = c⁻¹ := by
      intro k
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      dsimp only [ζ]
      rw [mul_pow, hc₀_pow, ← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ)) =
          (k.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    have hζ_inj : Function.Injective ζ := by
      intro j k hjk
      have heq : Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ)) :=
        mul_left_cancel₀ hc₀_ne hjk
      rw [Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨n, hn⟩ := heq
      have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hfrac : ((j.val : ℂ) - (k.val : ℂ)) / (m : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi_ne
        linear_combination hn
      have hint_c : ((((j.val : ℤ) - (k.val : ℤ)) : ℤ) : ℂ) = ((n * (m : ℤ) : ℤ) : ℂ) := by
        push_cast
        have := (div_eq_iff hm_ne).mp hfrac
        linear_combination this
      have hint : (j.val : ℤ) - (k.val : ℤ) = n * (m : ℤ) := Int.cast_injective hint_c
      have hj : (j.val : ℤ) < m := by exact_mod_cast j.isLt
      have hk : (k.val : ℤ) < m := by exact_mod_cast k.isLt
      have hn0 : n = 0 := by nlinarith
      rw [hn0, zero_mul] at hint
      exact Fin.ext (by omega)
    let pts : Fin m → ℂ := fun k => locInv (ζ k)
    have hpts_inj : Function.Injective pts := by
      intro j k hjk
      have hj := (hρ_prop (by simpa [dist_zero_right] using hζ_norm j)).2
      have hk := (hρ_prop (by simpa [dist_zero_right] using hζ_norm k)).2
      change locInv (ζ j) = locInv (ζ k) at hjk
      apply hζ_inj
      rw [← hj, ← hk, hjk]
    refine ⟨Finset.univ.image pts, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
    · intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      have hρk := hρ_prop (by simpa [dist_zero_right] using hζ_norm k)
      have hne_p : locInv (ζ k) ≠ p := by
        intro hp_eq
        have : ζ k = 0 := by rw [← hρk.2, hp_eq, hw_p]
        exact hζ_ne0 k this
      have hdist_lt : dist (locInv (ζ k)) p < δ₁ := Metric.mem_ball.mp hρk.1
      obtain ⟨hball_δ, hball_δu, hball_δw, hmem_U, hu_nz, hv_eq_u, hdw_nz, hf_eq⟩ :=
        hδ₁_prop hdist_lt hne_p
      have hval_c : f.toFun (locInv (ζ k)) = c := by
        rw [hf_eq]
        have hpow_w : (locInv (ζ k) - p) ^ m * u (locInv (ζ k)) = (w (locInv (ζ k))) ^ m := by
          rw [← hv_eq_u, ← mul_pow]
        rw [hpow_w, hρk.2, hζ_pow k, inv_inv]
      have hopen_punc : IsOpen (Metric.ball p δ₁ \ {p}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hmem_punc : locInv (ζ k) ∈ Metric.ball p δ₁ \ {p} := ⟨hρk.1, hne_p⟩
      have hloc_w : f.toFun =ᶠ[nhds (locInv (ζ k))] fun y => (w y ^ m)⁻¹ := by
        filter_upwards [hopen_punc.mem_nhds hmem_punc] with y ⟨hy_ball, hy_ne⟩
        have hpr := hδ₁_prop (Metric.mem_ball.mp hy_ball) hy_ne
        rw [hpr.2.2.2.2.2.2.2, ← hpr.2.2.2.2.2.1, ← mul_pow]
      have hana_z : AnalyticAt ℂ f.toFun (locInv (ζ k)) := by
        have hw_at : AnalyticAt ℂ w (locInv (ζ k)) := hw_ana_ball (locInv (ζ k)) hball_δw
        have hw_ne0 : w (locInv (ζ k)) ≠ 0 := by rw [hρk.2]; exact hζ_ne0 k
        exact ((hw_at.pow m).inv (pow_ne_zero m hw_ne0)).congr hloc_w.symm
      have hderiv_ne : deriv f.toFun (locInv (ζ k)) ≠ 0 := by
        have hw_ne0 : w (locInv (ζ k)) ≠ 0 := by rw [hρk.2]; exact hζ_ne0 k
        have hw_hd : HasDerivAt w (deriv w (locInv (ζ k))) (locInv (ζ k)) :=
          (hw_ana_ball (locInv (ζ k)) hball_δw).differentiableAt.hasDerivAt
        have hpow_hd : HasDerivAt (fun y => w y ^ m)
            ((m : ℂ) * w (locInv (ζ k)) ^ (m - 1) * deriv w (locInv (ζ k))) (locInv (ζ k)) :=
          hw_hd.pow m
        have hinv_hd := hpow_hd.inv (pow_ne_zero m hw_ne0)
        rw [hloc_w.deriv_eq]
        change deriv (fun y => w y ^ m)⁻¹ (locInv (ζ k)) ≠ 0
        rw [hinv_hd.deriv]
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        exact div_ne_zero
          (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm_ne (pow_ne_zero _ hw_ne0)) hdw_nz))
          (pow_ne_zero 2 (pow_ne_zero m hw_ne0))
      exact ⟨hball_δ, hmem_U, hval_c, hana_z, hderiv_ne⟩
  -- Step 3: Combine over all p ∈ f.poleFinset
  choose R_p hR_p using hlocal
  have hne_poles : f.poleFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hd0 : f.poleDeg = 0 := by unfold EllipticFn.poleDeg; rw [hemp, Finset.sum_empty]
    exact (f.poleDeg_pos_of_nonconst hnc).ne' hd0
  let R : ℝ := f.poleFinset.attach.sup' (Finset.attach_nonempty_iff.mpr hne_poles) fun p => R_p p.1 p.2
  refine ⟨R, fun c hc => ?_⟩
  have hS_each : ∀ p : f.poleFinset, ∃ S_p : Finset ℂ, S_p.card = f.poleOrd p.1 ∧
      ∀ z ∈ S_p, z ∈ Metric.ball p.1 δ ∧ z ∈ U_open ∧ f.toFun z = c ∧
        AnalyticAt ℂ f.toFun z ∧ deriv f.toFun z ≠ 0 := by
    intro p
    have hle : R_p p.1 p.2 ≤ R :=
      Finset.le_sup' (f := fun q : f.poleFinset => R_p q.1 q.2) (Finset.mem_attach _ p)
    exact hR_p p.1 p.2 c (lt_of_le_of_lt hle hc)
  choose S_p hS_card hS_prop using hS_each
  let S : Finset ℂ := f.poleFinset.attach.biUnion S_p
  have hdisj : Set.PairwiseDisjoint (f.poleFinset.attach : Set f.poleFinset) S_p := by
    intro p _ q _ hpq
    change Disjoint (S_p p) (S_p q)
    rw [Finset.disjoint_left]
    intro z hzp hzq
    have hp_eq := (hballs_disj p.1 p.2 q.1 q.2 z (hS_prop p z hzp).1 z (hS_prop q z hzq).1 0
      (by simp [latticePt_zero])).1
    exact hpq (Subtype.ext hp_eq)
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [Finset.card_biUnion hdisj]
    calc ∑ p ∈ f.poleFinset.attach, (S_p p).card
        = ∑ p ∈ f.poleFinset.attach, f.poleOrd p.1 := Finset.sum_congr rfl fun p _ => hS_card p
      _ = ∑ p ∈ f.poleFinset, f.poleOrd p := Finset.sum_attach f.poleFinset f.poleOrd
  · intro z hz
    obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hz
    exact (hS_prop p z hzp).2
  · intro z₁ hz₁ z₂ hz₂ m heq
    obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hz₁
    obtain ⟨q, _, hzq⟩ := Finset.mem_biUnion.mp hz₂
    have hm0 := (hballs_disj p.1 p.2 q.1 q.2 z₁ (hS_prop p z₁ hzp).1 z₂ (hS_prop q z₂ hzq).1 m heq).2
    rw [hm0, latticePt_zero, add_zero] at heq
    exact heq

private lemma mem_adjoin_simple_iff_poly_div {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (hnc : ∀ c : ℂ, f ≠ EllipticFn.const c)
    (x : EllipticFn periods) (hx : x ∈ (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods))) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧ x = Polynomial.aeval f p / Polynomial.aeval f q := by
  have hnot_alg := f.not_algebraic_of_nonconst hnc
  have haeval_ne : ∀ q : Polynomial ℂ, q ≠ 0 → Polynomial.aeval f q ≠ 0 :=
    fun q hq h0 => hnot_alg ⟨q, hq, h0⟩
  let S : IntermediateField ℂ (EllipticFn periods) :=
    { carrier := {y | ∃ p q : Polynomial ℂ, q ≠ 0 ∧ y = Polynomial.aeval f p / Polynomial.aeval f q}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul,
          div_add_div _ _ (haeval_ne q₁ hq₁) (haeval_ne q₂ hq₂)]; ring
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_mul, map_mul, mul_div_mul_comm]
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hle : (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) ≤ S := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  exact hle hx

private lemma exists_primitive_generator_elliptic
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1) :
    letI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
    ∃ (U : A.left.Opens) (_ : IsAffineOpen U) (_ : Nonempty U)
      (f_sec h₀ : Γ(A.left, U)),
      let f_ell := evalFF P (A.left.germToFunctionField U f_sec)
      let h₀_ell := evalFF P (A.left.germToFunctionField U h₀)
      (∀ c : ℂ, f_ell ≠ EllipticFn.const c) ∧
      (ℂ⟮f_ell⟯⟮h₀_ell⟯ : IntermediateField ℂ⟮f_ell⟯ (EllipticFn P.periods)) = ⊤ ∧
      Module.finrank (ℂ⟮f_ell⟯ : IntermediateField ℂ (EllipticFn P.periods))
        (EllipticFn P.periods) = f_ell.poleDeg := by
  classical
  haveI : IsIntegral A.left := isIntegral_of_geometricallyIntegral_over_field A
  obtain ⟨U, hU, h0U, _⟩ :=
    exists_isAffineOpen_mem_and_subset (x := pointSupport (P.uniformize (fun _ => 0)))
      (U := ⊤) trivial
  haveI : Nonempty U := ⟨⟨_, h0U⟩⟩
  haveI : IsDomain Γ(A.left, U) := IsIntegral.component_integral U
  letI : Algebra K Γ(A.left, U) := (toSectionRing A U).hom.toAlgebra
  haveI : Algebra.FiniteType K Γ(A.left, U) := toSectionRing_finiteType A hU
  obtain ⟨S₀, hS₀⟩ := Algebra.FiniteType.out (R := K) (A := Γ(A.left, U))
  obtain ⟨f_sec, hf_nc⟩ := exists_nonconst_section P hU
  let f_ell : EllipticFn P.periods := evalFF P (A.left.germToFunctionField U f_sec)
  let L := (ℂ⟮f_ell⟯ : IntermediateField ℂ (EllipticFn P.periods))
  obtain ⟨hfin_L, hrank_le⟩ := f_ell.finrank_over_adjoin_le hf_nc
  haveI : Module.Finite L (EllipticFn P.periods) := hfin_L
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  haveI : Algebra.IsAlgebraic L (EllipticFn P.periods) := Algebra.IsAlgebraic.of_finite L _
  haveI : Algebra.IsSeparable L (EllipticFn P.periods) := inferInstance
  have hprim_L := Field.exists_primitive_element L (EllipticFn P.periods)
  haveI : Finite (IntermediateField L (EllipticFn P.periods)) :=
    Field.finite_intermediateField_of_exists_primitive_element L (EllipticFn P.periods) hprim_L
  -- Helper: two elements of Γ(A.left, U) can be combined by a ℚ-linear combination inside Γ(A.left, U)
  have hcomb : ∀ a b : Γ(A.left, U), ∃ c : Γ(A.left, U),
      (L⟮evalFF P (A.left.germToFunctionField U a), evalFF P (A.left.germToFunctionField U b)⟯ :
        IntermediateField L (EllipticFn P.periods)) =
      L⟮evalFF P (A.left.germToFunctionField U c)⟯ := by
    intro a b
    let α : EllipticFn P.periods := evalFF P (A.left.germToFunctionField U a)
    let β : EllipticFn P.periods := evalFF P (A.left.germToFunctionField U b)
    let fQ : ℚ → IntermediateField L (EllipticFn P.periods) := fun q =>
      L⟮α + (q : ℂ) • β⟯
    obtain ⟨q₁, q₂, hq_ne, hq_eq⟩ := Finite.exists_ne_map_eq_of_infinite fQ
    let c : Γ(A.left, U) := a + toSectionRing A U (algebraMap ℚ K q₁) * b
    have hc_val : evalFF P (A.left.germToFunctionField U c) = α + (q₁ : ℂ) • β := by
      simp only [c, map_add, map_mul]
      rw [evalFF_toSectionRing P hU]
      have hqC : algebraMap K ℂ (algebraMap ℚ K q₁) = (q₁ : ℂ) := by
        rw [← IsScalarTower.algebraMap_apply ℚ K ℂ]; rfl
      rw [hqC]; rfl
    refine ⟨c, ?_⟩
    rw [hc_val]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      have h1 : α + (q₁ : ℂ) • β ∈ L⟮α + (q₁ : ℂ) • β⟯ :=
        IntermediateField.mem_adjoin_simple_self L _
      have h2 : α + (q₂ : ℂ) • β ∈ L⟮α + (q₁ : ℂ) • β⟯ := by
        change α + (q₂ : ℂ) • β ∈ fQ q₁
        rw [hq_eq]
        exact IntermediateField.mem_adjoin_simple_self L _
      have hdiff : ((q₁ - q₂ : ℂ)) • β ∈ L⟮α + (q₁ : ℂ) • β⟯ := by
        have := sub_mem h1 h2
        convert this using 1
        rw [sub_smul]; abel
      have hq_ne_C : (q₁ : ℂ) - (q₂ : ℂ) ≠ 0 := by
        intro h0
        apply hq_ne
        exact Rat.cast_injective (sub_eq_zero.mp h0)
      have hβ : β ∈ L⟮α + (q₁ : ℂ) • β⟯ := by
        let invL : L := algebraMap ℂ L ((q₁ : ℂ) - (q₂ : ℂ))⁻¹
        have hsm := IntermediateField.smul_mem (L⟮α + (q₁ : ℂ) • β⟯) (x := invL) hdiff
        convert hsm using 1
        change β = ((q₁ : ℂ) - (q₂ : ℂ))⁻¹ • (((q₁ : ℂ) - (q₂ : ℂ)) • β)
        rw [smul_smul, inv_mul_cancel₀ hq_ne_C, one_smul]
      have hα : α ∈ L⟮α + (q₁ : ℂ) • β⟯ := by
        let q1L : L := algebraMap ℂ L (q₁ : ℂ)
        have hq1β := IntermediateField.smul_mem (L⟮α + (q₁ : ℂ) • β⟯) (x := q1L) hβ
        have := sub_mem h1 hq1β
        convert this using 1
        change α = α + (q₁ : ℂ) • β - (q₁ : ℂ) • β
        abel
      rintro y (rfl | rfl) <;> assumption
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hα : α ∈ L⟮α, β⟯ := IntermediateField.subset_adjoin L {α, β} (Set.mem_insert α {β})
      have hβ : β ∈ L⟮α, β⟯ := IntermediateField.subset_adjoin L {α, β} (Set.mem_insert_of_mem α rfl)
      let q1L : L := algebraMap ℂ L (q₁ : ℂ)
      exact add_mem hα (IntermediateField.smul_mem (L⟮α, β⟯) (x := q1L) hβ)
  -- Induct on S₀ to find h₀ ∈ Γ(A.left, U) generating all of S₀ over L
  have hex_h₀ : ∀ T : Finset Γ(A.left, U), ∃ h : Γ(A.left, U),
      ∀ s ∈ T, evalFF P (A.left.germToFunctionField U s) ∈
        (L⟮evalFF P (A.left.germToFunctionField U h)⟯ : IntermediateField L (EllipticFn P.periods)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, fun _ hs => (Finset.notMem_empty _ hs).elim⟩
    | @insert a T ha ih =>
      obtain ⟨h_T, hh_T⟩ := ih
      obtain ⟨h_new, hh_new⟩ := hcomb a h_T
      refine ⟨h_new, fun s hs => ?_⟩
      rw [← hh_new]
      rcases Finset.mem_insert.mp hs with rfl | hsT
      · exact IntermediateField.subset_adjoin L _ (Set.mem_insert _ _)
      · have hle : L⟮evalFF P (A.left.germToFunctionField U h_T)⟯ ≤
            L⟮evalFF P (A.left.germToFunctionField U a), evalFF P (A.left.germToFunctionField U h_T)⟯ := by
          rw [IntermediateField.adjoin_simple_le_iff]
          exact IntermediateField.subset_adjoin L _ (Set.mem_insert_of_mem _ rfl)
        exact hle (hh_T s hsT)
  obtain ⟨h₀, hh₀_gen⟩ := hex_h₀ S₀
  let h₀_ell : EllipticFn P.periods := evalFF P (A.left.germToFunctionField U h₀)
  let F : IntermediateField L (EllipticFn P.periods) := L⟮h₀_ell⟯
  -- Now prove finrank L F = f_ell.poleDeg by contradiction using exists_many_preimages_large!
  let m := Module.finrank L F
  have hm_le : m ≤ f_ell.poleDeg := by
    calc m = Module.finrank L F := rfl
      _ ≤ Module.finrank L (EllipticFn P.periods) := Submodule.finrank_le F.toSubmodule
      _ ≤ f_ell.poleDeg := hrank_le
  have hm_eq : m = f_ell.poleDeg := by
    by_contra hne_d
    have hm_lt : m < f_ell.poleDeg := lt_of_le_of_ne hm_le hne_d
    -- Minimal polynomial of h₀_ell over L has degree m
    have hint_h₀ : IsIntegral L h₀_ell := Algebra.IsIntegral.isIntegral h₀_ell
    let mp : Polynomial L := minpoly L h₀_ell
    have hmp_deg : mp.natDegree = m := by
      have := IntermediateField.adjoin.finrank hint_h₀
      exact this.symm
    have hmp_monic : mp.Monic := minpoly.monic hint_h₀
    -- Write each coefficient of mp as P_k / Q_k in ℂ[X], then clear denominators
    have hcoeff_rat : ∀ k : Fin (m + 1), ∃ p q : Polynomial ℂ, q ≠ 0 ∧
        (mp.coeff k.val).val = Polynomial.aeval f_ell p / Polynomial.aeval f_ell q :=
      fun k => mem_adjoin_simple_iff_poly_div f_ell hf_nc (mp.coeff k.val).val (mp.coeff k.val).2
    choose P_mp Q_mp hQ_mp_ne hmp_coeff_eq using hcoeff_rat
    let D_mp : Polynomial ℂ := ∏ k : Fin (m + 1), Q_mp k
    have hD_mp_ne : D_mp ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ_mp_ne k
    let A_mp : Fin (m + 1) → Polynomial ℂ := fun k =>
      P_mp k * ∏ j ∈ Finset.univ.erase k, Q_mp j
    have hA_mp_rel : ∀ k : Fin (m + 1),
        Polynomial.aeval f_ell (A_mp k) = Polynomial.aeval f_ell D_mp * (mp.coeff k.val).val := by
      intro k
      have hprod : D_mp = Q_mp k * ∏ j ∈ Finset.univ.erase k, Q_mp j :=
        (Finset.mul_prod_erase Finset.univ Q_mp (Finset.mem_univ k)).symm
      have hQ_ne : Polynomial.aeval f_ell (Q_mp k) ≠ 0 :=
        fun h0 => f_ell.not_algebraic_of_nonconst hf_nc ⟨Q_mp k, hQ_mp_ne k, h0⟩
      rw [hmp_coeff_eq k, hprod]
      dsimp only [A_mp]
      rw [map_mul, map_mul]
      field_simp [hQ_ne]
    have hA_mp_lead : A_mp ⟨m, Nat.lt_succ_self m⟩ = D_mp := by
      have hlead : mp.coeff m = 1 := by rw [← hmp_deg]; exact hmp_monic.leadingCoeff
      have hval1 : (mp.coeff m).val = 1 := by rw [hlead]; rfl
      have h1 := hA_mp_rel ⟨m, Nat.lt_succ_self m⟩
      rw [hval1, mul_one] at h1
      by_contra hne
      exact f_ell.not_algebraic_of_nonconst hf_nc
        ⟨A_mp ⟨m, Nat.lt_succ_self m⟩ - D_mp, sub_ne_zero.mpr hne, by rw [map_sub, h1, sub_self]⟩
    have hmp_sum : ∑ k : Fin (m + 1), Polynomial.aeval f_ell (A_mp k) * h₀_ell ^ k.val = 0 := by
      have hroot : Polynomial.aeval h₀_ell mp = 0 := minpoly.aeval L h₀_ell
      have hsum_mp : ∑ k : Fin (m + 1), (mp.coeff k.val).val * h₀_ell ^ k.val = 0 := by
        rw [Polynomial.aeval_eq_sum_range' (n := m + 1) (by omega)] at hroot
        rw [← Fin.sum_univ_eq_sum_range] at hroot
        exact hroot
      calc ∑ k : Fin (m + 1), Polynomial.aeval f_ell (A_mp k) * h₀_ell ^ k.val
          = ∑ k : Fin (m + 1), Polynomial.aeval f_ell D_mp * ((mp.coeff k.val).val * h₀_ell ^ k.val) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hA_mp_rel k, mul_assoc]
        _ = Polynomial.aeval f_ell D_mp * ∑ k : Fin (m + 1), (mp.coeff k.val).val * h₀_ell ^ k.val := by
              rw [← Finset.mul_sum]
        _ = 0 := by rw [hsum_mp, mul_zero]
    -- Also express each s ∈ S₀ as a polynomial in h₀_ell of degree < m over L, and clear denominators
    let pb := IntermediateField.adjoin.powerBasis hint_h₀
    have hpb_dim : pb.dim = m := by
      change (minpoly L h₀_ell).natDegree = m; exact hmp_deg
    have hS₀_expr : ∀ s ∈ S₀, ∃ (D_s : Polynomial ℂ) (R_s : Fin m → Polynomial ℂ),
        D_s ≠ 0 ∧ Polynomial.aeval f_ell D_s * evalFF P (A.left.germToFunctionField U s) =
          ∑ k : Fin m, Polynomial.aeval f_ell (R_s k) * h₀_ell ^ k.val := by
      intro s hs
      let xF : F := ⟨evalFF P (A.left.germToFunctionField U s), hh₀_gen s hs⟩
      let c_s : Fin m → L := fun k => pb.basis.repr xF (Fin.cast hpb_dim.symm k)
      have hxF_eq : evalFF P (A.left.germToFunctionField U s) =
          ∑ k : Fin m, (c_s k).val * h₀_ell ^ k.val := by
        have hsum := pb.basis.sum_repr xF
        have hval := congrArg Subtype.val hsum
        simp only [AddSubmonoidClass.coe_finset_sum] at hval
        change xF.val = _
        rw [← hval]
        refine Finset.sum_equiv (finCongr hpb_dim) (fun _ => by simp) fun k _ => ?_
        have hbk : (pb.basis k : EllipticFn P.periods) = h₀_ell ^ k.val := by
          rw [PowerBasis.coe_basis]
          change (pb.gen.val) ^ k.val = h₀_ell ^ k.val
          rw [IntermediateField.adjoin.powerBasis_gen]; rfl
        change (pb.basis.repr xF k).val * (pb.basis k : EllipticFn P.periods) = _
        rw [hbk]
        simp [c_s]
      have hc_rat : ∀ k : Fin m, ∃ p q : Polynomial ℂ, q ≠ 0 ∧
          (c_s k).val = Polynomial.aeval f_ell p / Polynomial.aeval f_ell q :=
        fun k => mem_adjoin_simple_iff_poly_div f_ell hf_nc (c_s k).val (c_s k).2
      choose P_s Q_s hQ_s_ne hcs_eq using hc_rat
      let D_s : Polynomial ℂ := ∏ k : Fin m, Q_s k
      have hD_s_ne : D_s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ_s_ne k
      let R_s : Fin m → Polynomial ℂ := fun k => P_s k * ∏ j ∈ Finset.univ.erase k, Q_s j
      refine ⟨D_s, R_s, hD_s_ne, ?_⟩
      rw [hxF_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hprod : D_s = Q_s k * ∏ j ∈ Finset.univ.erase k, Q_s j :=
        (Finset.mul_prod_erase Finset.univ Q_s (Finset.mem_univ k)).symm
      have hQ_ne : Polynomial.aeval f_ell (Q_s k) ≠ 0 :=
        fun h0 => f_ell.not_algebraic_of_nonconst hf_nc ⟨Q_s k, hQ_s_ne k, h0⟩
      rw [hcs_eq k, hprod]
      dsimp only [R_s]
      rw [map_mul, map_mul]
      field_simp [hQ_ne]
    choose D_s R_s hD_s_ne hS₀_rel using hS₀_expr
    -- Pick a single large c ∈ ℂ avoiding roots of D_mp and all D_s (s ∈ S₀)
    let badPoly : Polynomial ℂ := D_mp * ∏ s : S₀, D_s s.1 s.2
    have hbad_ne : badPoly ≠ 0 :=
      mul_ne_zero hD_mp_ne (Finset.prod_ne_zero_iff.mpr fun s _ => hD_s_ne s.1 s.2)
    obtain ⟨R₀, hR₀⟩ := f_ell.exists_many_preimages_large hf_nc (omegaSet P U)
      (fun p _ => omegaSet_mem_nhdsNE P U p)
    let rootBound : ℝ :=
      if hne : badPoly.roots.toFinset.Nonempty then
        badPoly.roots.toFinset.sup' hne (fun r => ‖r‖)
      else 0
    have hrootBound_nn : 0 ≤ rootBound := by
      dsimp only [rootBound]
      split_ifs with hne
      · obtain ⟨r0, hr0⟩ := hne
        exact (norm_nonneg r0).trans (Finset.le_sup' (fun r => ‖r‖) hr0)
      · exact le_rfl
    let c : ℂ := ((max R₀ rootBound + 1 : ℝ) : ℂ)
    have hc_gt_R₀ : R₀ < ‖c‖ := by
      have hpos : 0 ≤ max R₀ rootBound + 1 := by linarith [le_max_right R₀ rootBound]
      rw [Complex.norm_real, Real.norm_of_nonneg hpos]
      linarith [le_max_left R₀ rootBound]
    have hbad_c_ne : badPoly.eval c ≠ 0 := by
      intro h0
      have hmem : c ∈ badPoly.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbad_ne).mpr h0)
      have hle : ‖c‖ ≤ rootBound := by
        dsimp only [rootBound]
        rw [dif_pos ⟨c, hmem⟩]
        exact Finset.le_sup' (fun r => ‖r‖) hmem
      have hpos : 0 ≤ max R₀ rootBound + 1 := by linarith [le_max_right R₀ rootBound]
      rw [Complex.norm_real, Real.norm_of_nonneg hpos] at hle
      linarith [le_max_right R₀ rootBound]
    have hD_mp_c_ne : D_mp.eval c ≠ 0 := by
      intro h0; apply hbad_c_ne
      simp [badPoly, h0]
    have hD_s_c_ne : ∀ s (hs : s ∈ S₀), (D_s s hs).eval c ≠ 0 := by
      intro s hs h0; apply hbad_c_ne
      simp only [badPoly, Polynomial.eval_mul, Polynomial.eval_prod]
      have hprod0 : ∏ x : S₀, (D_s x.1 x.2).eval c = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨s, hs⟩) h0
      rw [hprod0, mul_zero]
    -- Get f_ell.poleDeg distinct preimages S ⊆ omegaSet P U of c
    obtain ⟨S, hS_card, hS_prop, hS_modΛ⟩ := hR₀ c hc_gt_R₀
    -- Every z ∈ S sends h₀_ell.toFun z into the roots of a nonzero polynomial of degree ≤ m
    let q_c : Polynomial ℂ := ∑ k : Fin (m + 1), Polynomial.C ((A_mp k).eval c) * Polynomial.X ^ k.val
    have hqc_ne : q_c ≠ 0 := by
      intro h0
      have hcm := congrArg (fun p : Polynomial ℂ => p.coeff m) h0
      simp only [q_c, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcm
      rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩] at hcm
      · simp only [ite_true, hA_mp_lead] at hcm
        exact hD_mp_c_ne hcm
      · intro k _ hne
        have : k.val ≠ m := fun heq => hne (Fin.ext heq)
        simp [this, this.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hqc_deg : q_c.natDegree ≤ m := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      calc (Polynomial.C ((A_mp k).eval c) * Polynomial.X ^ k.val).natDegree
          ≤ (Polynomial.C ((A_mp k).eval c)).natDegree + (Polynomial.X ^ k.val).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 0 + k.val := by simp [Polynomial.natDegree_X_pow]
        _ ≤ m := by omega
    have hmaps : ∀ z ∈ S, h₀_ell.toFun z ∈ q_c.roots.toFinset := by
      intro z hz
      obtain ⟨hzU, hfz, hf_ana, _⟩ := hS_prop z hz
      have hh₀_ana : AnalyticAt ℂ h₀_ell.toFun z := (evalFF_apply_eq_evalSec P hU h₀ hzU).1
      have hterm_ana : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
          AnalyticAt ℂ (Polynomial.aeval f_ell (A_mp k) * h₀_ell ^ k.val).toFun z := by
        intro k _
        exact (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hf_ana (A_mp k)).1
          (h₀_ell.pow_analyticAt hh₀_ana k.val).1).1
      have hsum_eval := (EllipticFn.sum_analyticAt Finset.univ
        (fun k : Fin (m + 1) => Polynomial.aeval f_ell (A_mp k) * h₀_ell ^ k.val) hterm_ana).2
      have h0_eval : ∑ k : Fin (m + 1), (A_mp k).eval c * (h₀_ell.toFun z) ^ k.val = 0 := by
        have hLHS : (∑ k : Fin (m + 1), Polynomial.aeval f_ell (A_mp k) * h₀_ell ^ k.val).toFun z = 0 := by
          rw [hmp_sum]; rfl
        rw [hsum_eval] at hLHS
        rw [← hLHS]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmul := (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hf_ana (A_mp k)).1
          (h₀_ell.pow_analyticAt hh₀_ana k.val).1).2
        rw [hmul, (f_ell.aeval_analyticAt hf_ana (A_mp k)).2, (h₀_ell.pow_analyticAt hh₀_ana k.val).2, hfz]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hqc_ne]
      simpa [q_c, Polynomial.eval_finset_sum] using h0_eval
    have hcard_lt : q_c.roots.toFinset.card < S.card := by
      calc q_c.roots.toFinset.card
          ≤ q_c.roots.card := Multiset.toFinset_card_le _
        _ ≤ q_c.natDegree := Polynomial.card_roots' q_c
        _ ≤ m := hqc_deg
        _ < f_ell.poleDeg := hm_lt
        _ = S.card := hS_card.symm
    obtain ⟨z₁, hz₁, z₂, hz₂, hz_ne, hh₀_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
    obtain ⟨hz₁U, hfz₁, hf₁_ana, _⟩ := hS_prop z₁ hz₁
    obtain ⟨hz₂U, hfz₂, hf₂_ana, _⟩ := hS_prop z₂ hz₂
    have hh₀_ana1 : AnalyticAt ℂ h₀_ell.toFun z₁ := (evalFF_apply_eq_evalSec P hU h₀ hz₁U).1
    have hh₀_ana2 : AnalyticAt ℂ h₀_ell.toFun z₂ := (evalFF_apply_eq_evalSec P hU h₀ hz₂U).1
    -- Hence evalSec agrees at z₁ and z₂ on every generator s ∈ S₀
    have hgen_eq : ∀ s ∈ S₀, evalSec P U s z₁ = evalSec P U s z₂ := by
      intro s hs
      have hs_ana1 := evalFF_apply_eq_evalSec P hU s hz₁U
      have hs_ana2 := evalFF_apply_eq_evalSec P hU s hz₂U
      have heval_z : ∀ (z : ℂ) (hzU : z ∈ omegaSet P U)
          (hfz : f_ell.toFun z = c) (hf_ana : AnalyticAt ℂ f_ell.toFun z)
          (hh₀_ana : AnalyticAt ℂ h₀_ell.toFun z)
          (hs_ana : AnalyticAt ℂ (evalFF P (A.left.germToFunctionField U s)).toFun z ∧
            (evalFF P (A.left.germToFunctionField U s)).toFun z = evalSec P U s z),
          (D_s s hs).eval c * evalSec P U s z =
            ∑ k : Fin m, (R_s s hs k).eval c * (h₀_ell.toFun z) ^ k.val := by
        intro z _ hfz hf_ana hh₀_ana hs_ana
        have hLHS := (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hf_ana (D_s s hs)).1
          hs_ana.1).2
        have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
            AnalyticAt ℂ (Polynomial.aeval f_ell (R_s s hs k) * h₀_ell ^ k.val).toFun z := by
          intro k _
          exact (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hf_ana (R_s s hs k)).1
            (h₀_ell.pow_analyticAt hh₀_ana k.val).1).1
        have hRHS := (EllipticFn.sum_analyticAt Finset.univ
          (fun k : Fin m => Polynomial.aeval f_ell (R_s s hs k) * h₀_ell ^ k.val) hterm).2
        have hrel_z := congrArg (fun g : EllipticFn P.periods => g.toFun z) (hS₀_rel s hs)
        rw [hLHS, (f_ell.aeval_analyticAt hf_ana (D_s s hs)).2, hfz, hs_ana.2, hRHS] at hrel_z
        rw [hrel_z]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hm := (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hf_ana (R_s s hs k)).1
          (h₀_ell.pow_analyticAt hh₀_ana k.val).1).2
        rw [hm, (f_ell.aeval_analyticAt hf_ana (R_s s hs k)).2, (h₀_ell.pow_analyticAt hh₀_ana k.val).2, hfz]
      have h1 := heval_z z₁ hz₁U hfz₁ hf₁_ana hh₀_ana1 hs_ana1
      have h2 := heval_z z₂ hz₂U hfz₂ hf₂_ana hh₀_ana2 hs_ana2
      apply mul_left_cancel₀ (hD_s_c_ne s hs)
      rw [h1, h2, hh₀_eq]
    -- Since S₀ generates Γ(A.left, U) over K, evalSec agrees on ALL of Γ(A.left, U)!
    have hall_eq : ∀ s : Γ(A.left, U), evalSec P U s z₁ = evalSec P U s z₂ := by
      let φ₁ : Γ(A.left, U) →ₐ[K] ℂ :=
        { toRingHom := (sectionValueHom (P.uniformize (fun _ => z₁)) U hz₁U).hom
          commutes' := fun k => by
            change sectionValueHom (P.uniformize (fun _ => z₁)) U hz₁U (toSectionRing A U k) = _
            rw [← sectionValue_eq_hom _ U hz₁U]
            exact sectionValue_toSectionRing _ hU hz₁U k }
      let φ₂ : Γ(A.left, U) →ₐ[K] ℂ :=
        { toRingHom := (sectionValueHom (P.uniformize (fun _ => z₂)) U hz₂U).hom
          commutes' := fun k => by
            change sectionValueHom (P.uniformize (fun _ => z₂)) U hz₂U (toSectionRing A U k) = _
            rw [← sectionValue_eq_hom _ U hz₂U]
            exact sectionValue_toSectionRing _ hU hz₂U k }
      have heq_hom : φ₁ = φ₂ := by
        apply AlgHom.ext
        have hmem_eq : ∀ s ∈ Algebra.adjoin K (S₀ : Set Γ(A.left, U)), φ₁ s = φ₂ s := by
          intro s hs
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hs
          · intro x hx
            change sectionValueHom _ U hz₁U x = sectionValueHom _ U hz₂U x
            rw [← sectionValue_eq_hom _ U hz₁U, ← sectionValue_eq_hom _ U hz₂U]
            exact hgen_eq x hx
          · intro k; rw [φ₁.commutes, φ₂.commutes]
          · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
          · intro x y _ _ hx hy; rw [map_mul, map_mul, hx, hy]
        intro s
        exact hmem_eq s (by rw [hS₀]; trivial)
      intro s
      rw [evalSec, evalSec, sectionValue_eq_hom _ U hz₁U, sectionValue_eq_hom _ U hz₂U]
      exact congrArg (fun f : Γ(A.left, U) →ₐ[K] ℂ => f s) heq_hom
    -- By eq_of_sectionValue_eq, P.uniformize z₁ = P.uniformize z₂, contradicting hS_modΛ!
    have huni_eq : P.uniformize (fun _ => z₁) = P.uniformize (fun _ => z₂) :=
      eq_of_sectionValue_eq hU hz₁U hz₂U hall_eq
    have hdiff : P.uniformize (fun _ => z₁ - z₂) = 1 := by
      have hadd : (fun _ : Fin 1 => z₁) = (fun _ : Fin 1 => z₂) + (fun _ : Fin 1 => z₁ - z₂) := by
        ext _; simp
      rw [hadd, P.map_add] at huni_eq
      exact mul_left_cancel (a := P.uniformize (fun _ => z₂)) (by simpa [mul_one] using huni_eq)
    rw [P.kernel_iff] at hdiff
    obtain ⟨mv, hmv⟩ := hdiff
    have hz_lat : z₁ = z₂ + latticePt P.periods mv := by
      have h0 : P.periods (fun i => (mv i : ℝ)) 0 = z₁ - z₂ := congrArg (fun v => v 0) hmv
      rw [← latticePt_eq_periods] at h0
      linear_combination -h0
    exact hz_ne (hS_modΛ z₁ hz₁ z₂ hz₂ mv hz_lat)
  -- Since m = f_ell.poleDeg and finrank L (EllipticFn) ≤ f_ell.poleDeg, F = ⊤!
  have hrank_eq : Module.finrank L (EllipticFn P.periods) = f_ell.poleDeg := by
    have hge : m ≤ Module.finrank L (EllipticFn P.periods) := Submodule.finrank_le F.toSubmodule
    have hle : Module.finrank L (EllipticFn P.periods) ≤ f_ell.poleDeg := hrank_le
    omega
  have hF_top : F = ⊤ := by
    have hsub : F.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrank_eq]; exact hm_eq)
    ext x
    constructor
    · intro _; trivial
    · intro _; change x ∈ F.toSubmodule; rw [hsub]; trivial
  exact ⟨U, hU, inferInstance, f_sec, h₀, hf_nc, hF_top, hrank_eq⟩

/-! ## Section 6: CM Case (t ∈ ℚ and d ∈ ℚ) -/

private def EllipticFn.pullback {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (β : ℂ) (hβ : β ≠ 0)
    (hβ_lat : ∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, β * latticePt periods m = latticePt periods m') :
    EllipticFn periods := by
  have hmero : MeromorphicOn (fun z => f.toFun (β * z)) Set.univ := by
    intro z₀ _
    obtain ⟨n, hana⟩ := (f.nf (Set.mem_univ (β * z₀))).meromorphicAt
    refine ⟨n, ?_⟩
    have hmul_ana : AnalyticAt ℂ (fun z : ℂ => β * z) z₀ := analyticAt_const.mul analyticAt_id
    have hcomp : AnalyticAt ℂ (fun z : ℂ => (β * z - β * z₀) ^ n • f.toFun (β * z)) z₀ :=
      hana.comp hmul_ana
    have hscale : AnalyticAt ℂ (fun z : ℂ => (β ^ n)⁻¹ * ((β * z - β * z₀) ^ n • f.toFun (β * z))) z₀ :=
      analyticAt_const.mul hcomp
    refine hscale.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul]
    have hfac : (β * z - β * z₀) ^ n = β ^ n * (z - z₀) ^ n := by
      rw [← mul_pow]; congr 1; ring
    rw [hfac, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hβ), one_mul]
  have hper : isPeriodic periods (fun z => f.toFun (β * z)) := by
    intro z m
    obtain ⟨m', hm'⟩ := hβ_lat m
    dsimp only
    rw [mul_add, hm', f.periodic]
  exact EllipticFn.mkOfMero (fun z => f.toFun (β * z)) hmero hper

private lemma EllipticFn.pullback_codiscrete {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (β : ℂ) (hβ : β ≠ 0)
    (hβ_lat : ∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, β * latticePt periods m = latticePt periods m') :
    (f.pullback β hβ hβ_lat).toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun z => f.toFun (β * z) := by
  unfold EllipticFn.pullback
  exact EllipticFn.mkOfMero_codiscrete _ _ _

private lemma EllipticFn.pullback_eq_of_analyticAt {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (β : ℂ) (hβ : β ≠ 0)
    (hβ_lat : ∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, β * latticePt periods m = latticePt periods m')
    {z : ℂ} (hf : AnalyticAt ℂ f.toFun (β * z)) :
    AnalyticAt ℂ (f.pullback β hβ hβ_lat).toFun z ∧
      (f.pullback β hβ hβ_lat).toFun z = f.toFun (β * z) := by
  have hcomp : AnalyticAt ℂ (fun w => f.toFun (β * w)) z :=
    hf.comp (analyticAt_const.mul analyticAt_id)
  exact EllipticFn.eval_eq_of_codiscrete_and_analytic (f.pullback β hβ hβ_lat)
    (f.pullback_codiscrete β hβ hβ_lat) hcomp

private def EllipticFn.fromRatFunc {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (hnc : ∀ c : ℂ, f ≠ EllipticFn.const c) :
    RatFunc ℂ →ₐ[ℂ] (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) := by
  let fL : (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) :=
    ⟨f, IntermediateField.mem_adjoin_simple_self ℂ f⟩
  let toL : Polynomial ℂ →ₐ[ℂ] (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) :=
    Polynomial.aeval fL
  have htoL_val : ∀ p : Polynomial ℂ, (toL p).val = Polynomial.aeval f p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, IntermediateField.coe_add, ih₁, ih₂]
    | monomial k a =>
      simp only [toL, Polynomial.aeval_monomial, IntermediateField.coe_mul,
        IntermediateField.coe_pow, fL]
      rfl
  have htoL_inj : Function.Injective toL := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp_ne
    have hp0 : Polynomial.aeval f p = 0 := by rw [← htoL_val p, hp]; rfl
    exact f.not_algebraic_of_nonconst hnc ⟨p, hp_ne, hp0⟩
  exact IsFractionRing.liftAlgHom (K := RatFunc ℂ) htoL_inj

private lemma EllipticFn.fromRatFunc_algebraMap {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (hnc : ∀ c : ℂ, f ≠ EllipticFn.const c) (p : Polynomial ℂ) :
    (EllipticFn.fromRatFunc f hnc (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)).val =
      Polynomial.aeval f p := by
  unfold EllipticFn.fromRatFunc
  dsimp only
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, IntermediateField.coe_add, ih₁, ih₂]
  | monomial k a =>
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      IntermediateField.coe_mul, IntermediateField.coe_pow]
    rfl

private def EllipticFn.ratFuncEquiv {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (hnc : ∀ c : ℂ, f ≠ EllipticFn.const c) :
    (ℂ⟮f⟯ : IntermediateField ℂ (EllipticFn periods)) ≃ₐ[ℂ] RatFunc ℂ := by
  have hsurj : Function.Surjective (EllipticFn.fromRatFunc f hnc) := by
    intro x
    obtain ⟨p, q, hq, hx⟩ := mem_adjoin_simple_iff_poly_div f hnc x.val x.2
    refine ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q, ?_⟩
    apply Subtype.ext
    rw [map_div₀]
    change (EllipticFn.fromRatFunc f hnc (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)).val /
      (EllipticFn.fromRatFunc f hnc (algebraMap (Polynomial ℂ) (RatFunc ℂ) q)).val = x.val
    rw [EllipticFn.fromRatFunc_algebraMap, EllipticFn.fromRatFunc_algebraMap, ← hx]
  exact (AlgEquiv.ofBijective (EllipticFn.fromRatFunc f hnc)
    ⟨(EllipticFn.fromRatFunc f hnc).injective, hsurj⟩).symm

private lemma EllipticFn.ratFuncEquiv_symm_apply {periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)}
    (f : EllipticFn periods) (hnc : ∀ c : ℂ, f ≠ EllipticFn.const c) (r : RatFunc ℂ) :
    ((EllipticFn.ratFuncEquiv f hnc).symm r).val =
      Polynomial.aeval f r.num / Polynomial.aeval f r.denom := by
  have hsymm : (EllipticFn.ratFuncEquiv f hnc).symm r = EllipticFn.fromRatFunc f hnc r := rfl
  conv_lhs => rw [hsymm, ← RatFunc.num_div_denom r, map_div₀]
  change (EllipticFn.fromRatFunc f hnc (algebraMap (Polynomial ℂ) (RatFunc ℂ) r.num)).val /
    (EllipticFn.fromRatFunc f hnc (algebraMap (Polynomial ℂ) (RatFunc ℂ) r.denom)).val = _
  rw [EllipticFn.fromRatFunc_algebraMap, EllipticFn.fromRatFunc_algebraMap]

private def ratMap {K : Type} [Field K] [Algebra K ℂ] (σ : ℂ ≃ₐ[K] ℂ) (r : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap (Polynomial ℂ) (RatFunc ℂ) (r.num.map σ.toRingHom) /
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (r.denom.map σ.toRingHom)

private lemma ratMap_denom_and_num {K : Type} [Field K] [Algebra K ℂ]
    (σ : ℂ ≃ₐ[K] ℂ) (r : RatFunc ℂ) :
    (ratMap σ r).denom = r.denom.map σ.toRingHom ∧ (ratMap σ r).num = r.num.map σ.toRingHom := by
  let P := r.num.map σ.toRingHom
  let Q := r.denom.map σ.toRingHom
  have hQ_monic : Q.Monic := (RatFunc.monic_denom r).map σ.toRingHom
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hcop : IsCoprime P Q := (RatFunc.isCoprime_num_denom r).map (Polynomial.mapRingHom σ.toRingHom)
  have hdiv : algebraMap (Polynomial ℂ) (RatFunc ℂ) (ratMap σ r).num /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (ratMap σ r).denom =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q :=
    RatFunc.num_div_denom (ratMap σ r)
  have hQ_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hQ_ne
  have hd_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) (ratMap σ r).denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr
      (RatFunc.denom_ne_zero (ratMap σ r))
  have hcross : (ratMap σ r).num * Q = P * (ratMap σ r).denom := by
    apply IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hd_rf hQ_rf).mp hdiv
  have hdvd1 : Q ∣ (ratMap σ r).denom :=
    hcop.symm.dvd_of_dvd_mul_left ⟨(ratMap σ r).num, by rw [← hcross, mul_comm]⟩
  have hdvd2 : (ratMap σ r).denom ∣ Q :=
    (RatFunc.isCoprime_num_denom (ratMap σ r)).symm.dvd_of_dvd_mul_left ⟨P, hcross.trans (mul_comm _ _)⟩
  have hden_eq : (ratMap σ r).denom = Q :=
    Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _) hQ_monic
      (associated_of_dvd_dvd hdvd2 hdvd1)
  refine ⟨hden_eq, ?_⟩
  rw [hden_eq] at hcross
  exact mul_right_cancel₀ hQ_ne hcross

private lemma finite_cm_multipliers (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ))
    (D_exp : ℕ) (hD_pos : 0 < D_exp) :
    Set.Finite {β : ℂ | β ≠ 0 ∧
      (∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, β * latticePt periods m = latticePt periods m') ∧
      (∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ,
        (D_exp : ℂ) * β⁻¹ * latticePt periods m = latticePt periods m')} := by
  -- Helper: any α with α * Λ ⊆ Λ gives an integer 2x2 matrix representing hodgeMatrix periods α
  have hint_mat : ∀ α : ℂ,
      (∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, α * latticePt periods m = latticePt periods m') →
      ∃ B : Matrix (Fin 2) (Fin 2) ℤ,
        hodgeMatrix (g := 1) periods α = B.map (Int.cast : ℤ → ℝ) := by
    intro α hα
    obtain ⟨m0, hm0⟩ := hα (Pi.single 0 1)
    obtain ⟨m1, hm1⟩ := hα (Pi.single 1 1)
    let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j => Fin.cases (m0 i) (fun _ => m1 i) j
    refine ⟨B, ?_⟩
    ext i j
    have hcol : ∀ (k : Fin 2) (mk : Fin 2 → ℤ),
        α * latticePt periods (Pi.single k 1) = latticePt periods mk →
        ∀ i : Fin 2, hodgeMatrix (g := 1) periods α i k = (mk i : ℝ) := by
      intro k mk hmk i
      have hlp : latticePt periods (Pi.single k 1) = periods (Pi.single k 1) 0 := by
        have hv : (fun r : Fin 2 => ((Pi.single k 1 : Fin 2 → ℤ) r : ℝ)) = Pi.single k 1 := by
          ext r; by_cases hr : r = k <;> simp [hr]
        rw [latticePt_eq_periods, hv]
      have hvec : (fun a : Fin 1 => α * periods (Pi.single k 1) a) =
          periods (fun r => (mk r : ℝ)) := by
        ext a; fin_cases a
        change α * periods (Pi.single k 1) 0 = periods (fun r => (mk r : ℝ)) 0
        rw [← hlp, hmk, latticePt_eq_periods]
      unfold hodgeMatrix
      rw [hvec, periods.symm_apply_apply]
    fin_cases j
    · simp only [B, Matrix.map_apply, Fin.zero_eta, Fin.cases_zero]; exact hcol 0 m0 hm0 i
    · simp only [B, Matrix.map_apply, Fin.mk_one, Fin.cases_succ]; exact hcol 1 m1 hm1 i
  -- Also hodgeMatrix is multiplicative
  have hhod_mul : ∀ z w : ℂ,
      hodgeMatrix (g := 1) periods (z * w) =
        hodgeMatrix (g := 1) periods z * hodgeMatrix (g := 1) periods w := by
    intro z w
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← Matrix.mulVec_mulVec, hodgeMatrix_mulVec, hodgeMatrix_mulVec, hodgeMatrix_mulVec]
    congr 1; ext a
    simp [periods.apply_symm_apply, mul_assoc]
  -- Bound integer coordinates (a, c) of β = a + c * τ
  let τ : ℂ := periodTau periods
  have hτ_im_pos : 0 < |τ.im| := abs_pos.mpr (periodTau_im_ne_zero periods)
  let C_bound : ℤ := ⌈(D_exp : ℝ) / |τ.im|⌉ + 1
  let A_bound : ℤ := ⌈(D_exp : ℝ) + |τ.re| * (C_bound : ℝ)⌉ + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-A_bound) A_bound ×ˢ Finset.Icc (-C_bound) C_bound
  refine (box.image (fun p : ℤ × ℤ => (p.1 : ℂ) + (p.2 : ℂ) * τ)).finite_toSet.subset ?_
  rintro β ⟨hβ_ne, hβ_lat, hβ_inv_lat⟩
  obtain ⟨B, hB⟩ := hint_mat β hβ_lat
  obtain ⟨C, hC⟩ := hint_mat ((D_exp : ℂ) * β⁻¹) hβ_inv_lat
  have hprod : C.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) =
      (D_exp : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← hC, ← hB, ← hhod_mul, mul_assoc, inv_mul_cancel₀ hβ_ne, mul_one]
    have hD : ((D_exp : ℂ)) = ((D_exp : ℝ) : ℂ) * 1 := by simp
    rw [hD, hodgeMatrix_smul_real, hodgeMatrix_one]
  -- Express β = a + c * τ from β * ω₀ ∈ Λ
  obtain ⟨m0, hm0⟩ := hβ_lat (Pi.single 0 1)
  have hβ_ac : β = (m0 0 : ℂ) + (m0 1 : ℂ) * τ := by
    have hlp0 : latticePt periods (Pi.single 0 1) = period0 periods := by simp [latticePt]
    rw [hlp0] at hm0
    have h1 : period1 periods = τ * period0 periods := (div_mul_cancel₀ _ (period0_ne_zero periods)).symm
    simp only [latticePt, h1] at hm0
    apply mul_right_cancel₀ (period0_ne_zero periods)
    linear_combination hm0
  -- Compute det B = Complex.normSq β > 0
  have hB_det_real : (B.det : ℝ) = Complex.normSq β := by
    have h1 : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) B).symm
    rw [← h1, ← hB]
    have hβ_real : β = ((m0 0 : ℝ) : ℂ) + ((m0 1 : ℝ) : ℂ) * τ := by
      simpa using hβ_ac
    rw [hβ_real, hodgeMatrix_real_linear periods (m0 0 : ℝ) (m0 1 : ℝ)]
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      periodJ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq, ite_false, mul_zero, add_zero, mul_one, zero_add]
    have hns : Complex.normSq (((m0 0 : ℝ) : ℂ) + ((m0 1 : ℝ) : ℂ) * τ) =
        ((m0 0 : ℝ) + (m0 1 : ℝ) * τ.re) ^ 2 + ((m0 1 : ℝ) * τ.im) ^ 2 := by
      simp [Complex.normSq_apply]; ring
    have htd : periodT periods = 2 * τ.re ∧ periodD periods = τ.re ^ 2 + τ.im ^ 2 := by
      exact ⟨rfl, by simp [periodD, τ, Complex.normSq_apply]; ring⟩
    rw [hns, htd.1, htd.2]
    ring
  have hB_det_pos : 0 < B.det := by
    have hns_pos : 0 < Complex.normSq β := Complex.normSq_pos.mpr hβ_ne
    have : (0 : ℝ) < (B.det : ℝ) := by rw [hB_det_real]; exact hns_pos
    exact_mod_cast this
  have hprod_det : C.det * B.det = (D_exp : ℤ) ^ 2 := by
    have hreal : (C.det : ℝ) * (B.det : ℝ) = ((D_exp : ℝ)) ^ 2 := by
      have hC_det : (C.map (Int.cast : ℤ → ℝ)).det = (C.det : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) C).symm
      have hB_det : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) B).symm
      have h1 : (C.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ)).det =
          (C.det : ℝ) * (B.det : ℝ) := by
        rw [Matrix.det_mul, hC_det, hB_det]
      rw [← h1, hprod, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hcast : ((C.det * B.det : ℤ) : ℝ) = (((D_exp : ℤ) ^ 2 : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]; exact hreal
    exact Int.cast_injective hcast
  have hC_det_pos : 0 < C.det := by
    have hD2_pos : (0 : ℤ) < (D_exp : ℤ) ^ 2 := pow_pos (Int.natCast_pos.mpr hD_pos) 2
    nlinarith
  have hB_det_le : B.det ≤ (D_exp : ℤ) ^ 2 := by nlinarith
  have hns_le : Complex.normSq β ≤ (D_exp : ℝ) ^ 2 := by
    rw [← hB_det_real]; exact_mod_cast hB_det_le
  have hns_exp : ((m0 0 : ℝ) + (m0 1 : ℝ) * τ.re) ^ 2 + ((m0 1 : ℝ) * τ.im) ^ 2 ≤ (D_exp : ℝ) ^ 2 := by
    have hns : Complex.normSq β =
        ((m0 0 : ℝ) + (m0 1 : ℝ) * τ.re) ^ 2 + ((m0 1 : ℝ) * τ.im) ^ 2 := by
      rw [hβ_ac]; simp [Complex.normSq_apply]; ring
    linarith
  have hc_abs : |(m0 1 : ℝ)| ≤ (D_exp : ℝ) / |τ.im| := by
    have hsq : ((m0 1 : ℝ) * τ.im) ^ 2 ≤ (D_exp : ℝ) ^ 2 := by nlinarith [sq_nonneg ((m0 0 : ℝ) + (m0 1 : ℝ) * τ.re)]
    have habs : |(m0 1 : ℝ) * τ.im| ≤ (D_exp : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (Nat.cast_nonneg D_exp)]
      exact Real.sqrt_le_sqrt hsq
    rw [abs_mul] at habs
    exact (le_div_iff₀ hτ_im_pos).mpr habs
  have hc_le : |m0 1| ≤ C_bound := by
    have h1 : |(m0 1 : ℝ)| ≤ (C_bound : ℝ) := by
      have := Int.le_ceil ((D_exp : ℝ) / |τ.im|)
      dsimp only [C_bound]; push_cast; linarith
    exact_mod_cast h1
  have ha_abs : |(m0 0 : ℝ)| ≤ (D_exp : ℝ) + |τ.re| * (C_bound : ℝ) := by
    have hsq : ((m0 0 : ℝ) + (m0 1 : ℝ) * τ.re) ^ 2 ≤ (D_exp : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((m0 1 : ℝ) * τ.im)]
    have habs : |(m0 0 : ℝ) + (m0 1 : ℝ) * τ.re| ≤ (D_exp : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (Nat.cast_nonneg D_exp)]
      exact Real.sqrt_le_sqrt hsq
    have htri := abs_sub_abs_le_abs_sub ((m0 0 : ℝ) + (m0 1 : ℝ) * τ.re) ((m0 1 : ℝ) * τ.re)
    have hsub : (m0 0 : ℝ) + (m0 1 : ℝ) * τ.re - (m0 1 : ℝ) * τ.re = (m0 0 : ℝ) := by ring
    rw [hsub] at htri
    have hc_r : |(m0 1 : ℝ)| ≤ (C_bound : ℝ) := by exact_mod_cast hc_le
    have hmul : |(m0 1 : ℝ) * τ.re| ≤ |τ.re| * (C_bound : ℝ) := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hc_r (abs_nonneg _)
    have htri2 : |(m0 0 : ℝ)| ≤ |(m0 0 : ℝ) + (m0 1 : ℝ) * τ.re| + |(m0 1 : ℝ) * τ.re| := by
      have := abs_sub ((m0 0 : ℝ) + (m0 1 : ℝ) * τ.re) ((m0 1 : ℝ) * τ.re)
      rwa [hsub] at this
    linarith
  have ha_le : |m0 0| ≤ A_bound := by
    have h1 : |(m0 0 : ℝ)| ≤ (A_bound : ℝ) := by
      have := Int.le_ceil ((D_exp : ℝ) + |τ.re| * (C_bound : ℝ))
      dsimp only [A_bound]; push_cast; linarith
    exact_mod_cast h1
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(m0 0, m0 1), ?_, hβ_ac.symm⟩
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  exact ⟨abs_le.mp ha_le, abs_le.mp hc_le⟩

private lemma finite_fundParaHalf_compl_of_open_nhdsNE
    (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ))
    {G : Set ℂ} (hG_open : IsOpen G) (hG_ne : ∀ z : ℂ, G ∈ nhdsWithin z {z}ᶜ) :
    (fundParaHalf periods \ G).Finite := by
  have hcomp : IsCompact (fundPara periods \ G) :=
    (isCompact_fundPara periods).diff hG_open
  have hcov : ∀ z : ℂ, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V \ {z} ⊆ G := by
    intro z
    have h := hG_ne z
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at h
    obtain ⟨T, hT_nhds, hT_sub⟩ := h
    obtain ⟨V, hVT, hVo, hzV⟩ := mem_nhds_iff.mp hT_nhds
    refine ⟨V, hVo, hzV, fun y ⟨hyV, hyne⟩ => hT_sub ⟨hVT hyV, hyne⟩⟩
  choose V hVo hzV hVsub using hcov
  have hsub_cov : fundPara periods \ G ⊆ ⋃ z ∈ fundPara periods \ G, V z :=
    fun z hz => Set.mem_biUnion hz (hzV z)
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
    hcomp.elim_finite_subcover_image (fun z _ => hVo z) hsub_cov
  have hsub_F : fundPara periods \ G ⊆ F := by
    intro y hy
    have hyU := hF_cov hy
    simp only [Set.mem_iUnion] at hyU
    obtain ⟨z, hzF, hyVz⟩ := hyU
    by_contra hy_notF
    have hy_ne_z : y ≠ z := fun heq => hy_notF (heq ▸ hzF)
    exact hy.2 (hVsub z ⟨hyVz, hy_ne_z⟩)
  exact (hF_fin.subset hsub_F).subset
    (Set.diff_subset_diff_left (fundParaHalf_subset_fundPara periods))

private lemma continuous_ball_eq_zero_of_lattice
    (periods : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℂ)) {ρ : ℝ} (hρ : 0 < ρ)
    {h : ℂ → ℂ} (hcont : ContinuousOn h (Metric.ball 0 ρ)) (h0 : h 0 = 0)
    (hlat : ∀ v ∈ Metric.ball (0 : ℂ) ρ, ∃ m : Fin 2 → ℤ, h v = latticePt periods m) :
    ∀ v ∈ Metric.ball (0 : ℂ) ρ, h v = 0 := by
  let toFin1 : ℂ ≃ₗ[ℝ] (Fin 1 → ℂ) :=
    { toFun := fun z _ => z
      invFun := fun v => v 0
      left_inv := fun _ => rfl
      right_inv := fun v => by ext i; fin_cases i; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let pinv : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) := toFin1.trans periods.symm
  have hpinv_lat : ∀ m : Fin 2 → ℤ, pinv (latticePt periods m) = fun i => (m i : ℝ) := by
    intro m
    change periods.symm (fun _ => latticePt periods m) = _
    have : (fun _ : Fin 1 => latticePt periods m) = periods (fun i => (m i : ℝ)) := by
      ext i; fin_cases i; exact latticePt_eq_periods periods m
    rw [this, periods.symm_apply_apply]
  have hpinv_cont : Continuous pinv := LinearMap.continuous_of_finiteDimensional pinv.toLinearMap
  have hcoord0 : ∀ i : Fin 2, ∀ v ∈ Metric.ball (0 : ℂ) ρ, pinv (h v) i = 0 := by
    intro i
    let f : ℂ → ℝ := fun v => pinv (h v) i
    have hf_cont : ContinuousOn f (Metric.ball 0 ρ) :=
      ((continuous_apply i).comp hpinv_cont).comp_continuousOn hcont
    have hf_int : ∀ v ∈ Metric.ball (0 : ℂ) ρ, ∃ n : ℤ, f v = (n : ℝ) := by
      intro v hv
      obtain ⟨m, hm⟩ := hlat v hv
      exact ⟨m i, by simp only [f, hm, hpinv_lat]⟩
    have hf0 : f 0 = 0 := by simp [f, h0]
    let U₁ : Set ℂ := {v | |f v| < 1 / 2}
    let U₂ : Set ℂ := {v | 1 / 2 < |f v|}
    have hU₁_open : IsOpen (U₁ ∩ Metric.ball 0 ρ) := by
      have h1 := hf_cont.abs.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Iio (a := (1 / 2 : ℝ)))
      have heq : U₁ ∩ Metric.ball 0 ρ = Metric.ball 0 ρ ∩ (fun x => |f x|) ⁻¹' Set.Iio (1 / 2 : ℝ) := by
        ext v; simp [U₁, and_comm]
      rw [heq]; exact h1
    have hU₂_open : IsOpen (U₂ ∩ Metric.ball 0 ρ) := by
      have h2 := hf_cont.abs.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Ioi (a := (1 / 2 : ℝ)))
      have heq : U₂ ∩ Metric.ball 0 ρ = Metric.ball 0 ρ ∩ (fun x => |f x|) ⁻¹' Set.Ioi (1 / 2 : ℝ) := by
        ext v; simp [U₂, and_comm]
      rw [heq]; exact h2
    have hcov : Metric.ball (0 : ℂ) ρ ⊆ (U₁ ∩ Metric.ball 0 ρ) ∪ (U₂ ∩ Metric.ball 0 ρ) := by
      intro v hv
      obtain ⟨n, hn⟩ := hf_int v hv
      by_cases hn0 : n = 0
      · left; refine ⟨?_, hv⟩; simp [U₁, hn, hn0]
      · right; refine ⟨?_, hv⟩
        have h1 : (1 : ℤ) ≤ |n| := by rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have h1r : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
        change 1 / 2 < |f v|; rw [hn]; linarith
    have hdisj : Disjoint (U₁ ∩ Metric.ball 0 ρ) (U₂ ∩ Metric.ball 0 ρ) := by
      rw [Set.disjoint_left]
      rintro v ⟨hv1, _⟩ ⟨hv2, _⟩
      change |f v| < 1 / 2 at hv1
      change 1 / 2 < |f v| at hv2
      linarith
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
    have h0_U₁ : (0 : ℂ) ∈ U₁ ∩ Metric.ball 0 ρ := ⟨by simp [U₁, hf0], h0_mem⟩
    have hsub1 : Metric.ball (0 : ℂ) ρ ⊆ U₁ ∩ Metric.ball 0 ρ := by
      have hpre := (convex_ball (0 : ℂ) ρ).isPreconnected
      by_contra hnot
      rw [Set.not_subset] at hnot
      obtain ⟨v, hv_ball, hv_not1⟩ := hnot
      have hv_U₂ : v ∈ U₂ ∩ Metric.ball 0 ρ := (hcov hv_ball).resolve_left hv_not1
      obtain ⟨w, _, hw1, hw2⟩ := hpre (U₁ ∩ Metric.ball 0 ρ) (U₂ ∩ Metric.ball 0 ρ)
        hU₁_open hU₂_open hcov ⟨0, h0_mem, h0_U₁⟩ ⟨v, hv_ball, hv_U₂⟩
      exact Set.disjoint_left.mp hdisj hw1 hw2
    intro v hv
    have hv1 : |f v| < 1 / 2 := (hsub1 hv).1
    obtain ⟨n, hn⟩ := hf_int v hv
    change f v = 0
    rw [hn] at hv1 ⊢
    have hn_lt : |(n : ℝ)| < 1 := by linarith
    have hn_int : |n| < 1 := by exact_mod_cast hn_lt
    have hn0 : n = 0 := by rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    simp [hn0]
  intro v hv
  apply pinv.injective
  rw [map_zero]
  ext i
  exact hcoord0 i v hv

private lemma fiber_separation_and_bound
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    {U : A.left.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (f_sec h₀ : Γ(A.left, U))
    (hf_nc : ∀ c : ℂ, evalFF P (A.left.germToFunctionField U f_sec) ≠ EllipticFn.const c)
    (hF_top : (ℂ⟮evalFF P (A.left.germToFunctionField U f_sec)⟯⟮evalFF P (A.left.germToFunctionField U h₀)⟯ :
      IntermediateField ℂ⟮evalFF P (A.left.germToFunctionField U f_sec)⟯ (EllipticFn P.periods)) = ⊤)
    (hrank : Module.finrank (ℂ⟮evalFF P (A.left.germToFunctionField U f_sec)⟯ :
      IntermediateField ℂ (EllipticFn P.periods)) (EllipticFn P.periods) =
      (evalFF P (A.left.germToFunctionField U f_sec)).poleDeg) :
    ∃ badPoly : Polynomial ℂ, badPoly ≠ 0 ∧
      ∀ c : ℂ, badPoly.eval c ≠ 0 →
        (∀ x₁ x₂ : ComplexPoint K A, pointSupport x₁ ∈ U → pointSupport x₂ ∈ U →
          sectionValue x₁ U f_sec = c → sectionValue x₂ U f_sec = c →
          sectionValue x₁ U h₀ = sectionValue x₂ U h₀ → x₁ = x₂) ∧
        (∃ q : Polynomial ℂ, q ≠ 0 ∧
          q.natDegree ≤ (evalFF P (A.left.germToFunctionField U f_sec)).poleDeg ∧
          ∀ x : ComplexPoint K A, pointSupport x ∈ U → sectionValue x U f_sec = c →
            q.eval (sectionValue x U h₀) = 0) := by
  classical
  let f_ell : EllipticFn P.periods := evalFF P (A.left.germToFunctionField U f_sec)
  let h₀_ell : EllipticFn P.periods := evalFF P (A.left.germToFunctionField U h₀)
  let L := (ℂ⟮f_ell⟯ : IntermediateField ℂ (EllipticFn P.periods))
  let d : ℕ := f_ell.poleDeg
  haveI : Module.Finite L (EllipticFn P.periods) := (f_ell.finrank_over_adjoin_le hf_nc).1
  haveI : Algebra.IsAlgebraic L (EllipticFn P.periods) := Algebra.IsAlgebraic.of_finite L _
  letI : Algebra K Γ(A.left, U) := (toSectionRing A U).hom.toAlgebra
  haveI : Algebra.FiniteType K Γ(A.left, U) := toSectionRing_finiteType A hU
  obtain ⟨S₀, hS₀⟩ := Algebra.FiniteType.out (R := K) (A := Γ(A.left, U))
  have hint_h₀ : IsIntegral L h₀_ell := Algebra.IsIntegral.isIntegral h₀_ell
  let mp : Polynomial L := minpoly L h₀_ell
  have hmp_deg : mp.natDegree = d := by
    have h1 : (minpoly L h₀_ell).natDegree = Module.finrank L (L⟮h₀_ell⟯ : IntermediateField L (EllipticFn P.periods)) :=
      (IntermediateField.adjoin.finrank hint_h₀).symm
    have h2 : Module.finrank L (L⟮h₀_ell⟯ : IntermediateField L (EllipticFn P.periods)) =
        Module.finrank L (EllipticFn P.periods) := by
      have e : (L⟮h₀_ell⟯ : IntermediateField L (EllipticFn P.periods)) ≃ₗ[L] EllipticFn P.periods :=
        ((IntermediateField.equivOfEq hF_top).trans IntermediateField.topEquiv).toLinearEquiv
      exact e.finrank_eq
    exact h1.trans (h2.trans hrank)
  have hmp_monic : mp.Monic := minpoly.monic hint_h₀
  have hcoeff_rat : ∀ k : Fin (d + 1), ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      (mp.coeff k.val).val = Polynomial.aeval f_ell p / Polynomial.aeval f_ell q :=
    fun k => mem_adjoin_simple_iff_poly_div f_ell hf_nc (mp.coeff k.val).val (mp.coeff k.val).2
  choose P_mp Q_mp hQ_mp_ne hmp_coeff_eq using hcoeff_rat
  let D_mp : Polynomial ℂ := ∏ k : Fin (d + 1), Q_mp k
  have hD_mp_ne : D_mp ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ_mp_ne k
  let A_mp : Fin (d + 1) → Polynomial ℂ := fun k => P_mp k * ∏ j ∈ Finset.univ.erase k, Q_mp j
  have hA_mp_rel : ∀ k : Fin (d + 1),
      Polynomial.aeval f_ell (A_mp k) = Polynomial.aeval f_ell D_mp * (mp.coeff k.val).val := by
    intro k
    have hprod : D_mp = Q_mp k * ∏ j ∈ Finset.univ.erase k, Q_mp j :=
      (Finset.mul_prod_erase Finset.univ Q_mp (Finset.mem_univ k)).symm
    have hQ_ne : Polynomial.aeval f_ell (Q_mp k) ≠ 0 :=
      fun h0 => f_ell.not_algebraic_of_nonconst hf_nc ⟨Q_mp k, hQ_mp_ne k, h0⟩
    rw [hmp_coeff_eq k, hprod]
    dsimp only [A_mp]
    rw [map_mul, map_mul]; field_simp [hQ_ne]
  have hA_mp_lead : A_mp ⟨d, Nat.lt_succ_self d⟩ = D_mp := by
    have hlead : mp.coeff d = 1 := by rw [← hmp_deg]; exact hmp_monic.leadingCoeff
    have hval1 : (mp.coeff d).val = 1 := by rw [hlead]; rfl
    have h1 := hA_mp_rel ⟨d, Nat.lt_succ_self d⟩
    rw [hval1, mul_one] at h1
    by_contra hne
    exact f_ell.not_algebraic_of_nonconst hf_nc
      ⟨A_mp ⟨d, Nat.lt_succ_self d⟩ - D_mp, sub_ne_zero.mpr hne, by rw [map_sub, h1, sub_self]⟩
  have hmp_sum : ∑ k : Fin (d + 1), Polynomial.aeval f_ell (A_mp k) * h₀_ell ^ k.val = 0 := by
    have hroot : Polynomial.aeval h₀_ell mp = 0 := minpoly.aeval L h₀_ell
    have hsum_mp : ∑ k : Fin (d + 1), (mp.coeff k.val).val * h₀_ell ^ k.val = 0 := by
      rw [Polynomial.aeval_eq_sum_range' (n := d + 1) (by omega)] at hroot
      rw [← Fin.sum_univ_eq_sum_range] at hroot
      exact hroot
    calc ∑ k : Fin (d + 1), Polynomial.aeval f_ell (A_mp k) * h₀_ell ^ k.val
        = ∑ k : Fin (d + 1), Polynomial.aeval f_ell D_mp * ((mp.coeff k.val).val * h₀_ell ^ k.val) := by
            refine Finset.sum_congr rfl fun k _ => ?_; rw [hA_mp_rel k, mul_assoc]
      _ = Polynomial.aeval f_ell D_mp * ∑ k : Fin (d + 1), (mp.coeff k.val).val * h₀_ell ^ k.val := by
            rw [← Finset.mul_sum]
      _ = 0 := by rw [hsum_mp, mul_zero]
  let pb := IntermediateField.adjoin.powerBasis hint_h₀
  have hpb_dim : pb.dim = d := hmp_deg
  have hS₀_expr : ∀ s ∈ S₀, ∃ (D_s : Polynomial ℂ) (R_s : Fin d → Polynomial ℂ),
      D_s ≠ 0 ∧ Polynomial.aeval f_ell D_s * evalFF P (A.left.germToFunctionField U s) =
        ∑ k : Fin d, Polynomial.aeval f_ell (R_s k) * h₀_ell ^ k.val := by
    intro s _
    have hmemF : evalFF P (A.left.germToFunctionField U s) ∈
        (L⟮h₀_ell⟯ : IntermediateField L (EllipticFn P.periods)) := by
      rw [hF_top]; trivial
    let xF : (L⟮h₀_ell⟯ : IntermediateField L (EllipticFn P.periods)) :=
      ⟨evalFF P (A.left.germToFunctionField U s), hmemF⟩
    let c_s : Fin d → L := fun k => pb.basis.repr xF (Fin.cast hpb_dim.symm k)
    have hxF_eq : evalFF P (A.left.germToFunctionField U s) =
        ∑ k : Fin d, (c_s k).val * h₀_ell ^ k.val := by
      have hsum := pb.basis.sum_repr xF
      have hval := congrArg Subtype.val hsum
      simp only [AddSubmonoidClass.coe_finsetSum] at hval
      change xF.val = _
      rw [← hval]
      refine Finset.sum_equiv (finCongr hpb_dim) (fun _ => by simp) fun k _ => ?_
      have hbk : (pb.basis k : EllipticFn P.periods) = h₀_ell ^ k.val := by
        rw [PowerBasis.coe_basis]
        change (pb.gen.val) ^ k.val = h₀_ell ^ k.val
        rw [IntermediateField.adjoin.powerBasis_gen]; rfl
      change (pb.basis.repr xF k).val * (pb.basis k : EllipticFn P.periods) = _
      rw [hbk]; simp [c_s]
    have hc_rat : ∀ k : Fin d, ∃ p q : Polynomial ℂ, q ≠ 0 ∧
        (c_s k).val = Polynomial.aeval f_ell p / Polynomial.aeval f_ell q :=
      fun k => mem_adjoin_simple_iff_poly_div f_ell hf_nc (c_s k).val (c_s k).2
    choose P_s Q_s hQ_s_ne hcs_eq using hc_rat
    let D_s : Polynomial ℂ := ∏ k : Fin d, Q_s k
    have hD_s_ne : D_s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ_s_ne k
    let R_s : Fin d → Polynomial ℂ := fun k => P_s k * ∏ j ∈ Finset.univ.erase k, Q_s j
    refine ⟨D_s, R_s, hD_s_ne, ?_⟩
    rw [hxF_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hprod : D_s = Q_s k * ∏ j ∈ Finset.univ.erase k, Q_s j :=
      (Finset.mul_prod_erase Finset.univ Q_s (Finset.mem_univ k)).symm
    have hQ_ne : Polynomial.aeval f_ell (Q_s k) ≠ 0 :=
      fun h0 => f_ell.not_algebraic_of_nonconst hf_nc ⟨Q_s k, hQ_s_ne k, h0⟩
    rw [hcs_eq k, hprod]
    dsimp only [R_s]
    rw [map_mul, map_mul]; field_simp [hQ_ne]
  choose D_s R_s hD_s_ne hS₀_rel using hS₀_expr
  let badPoly : Polynomial ℂ := D_mp * ∏ s : S₀, D_s s.1 s.2
  have hbad_ne : badPoly ≠ 0 :=
    mul_ne_zero hD_mp_ne (Finset.prod_ne_zero_iff.mpr fun s _ => hD_s_ne s.1 s.2)
  refine ⟨badPoly, hbad_ne, fun c hc_bad => ?_⟩
  have hD_mp_c : D_mp.eval c ≠ 0 := fun h0 => hc_bad (by simp [badPoly, h0])
  have hD_s_c : ∀ s (hs : s ∈ S₀), (D_s s hs).eval c ≠ 0 := fun s hs h0 => hc_bad (by
    simp only [badPoly, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨s, hs⟩) h0, mul_zero])
  -- Helper: lift any ComplexPoint x with support in U to z ∈ omegaSet P U
  have hlift : ∀ x : ComplexPoint K A, pointSupport x ∈ U →
      ∃ z : ℂ, z ∈ omegaSet P U ∧ P.uniformize (fun _ => z) = x := by
    intro x hx
    obtain ⟨v, hv⟩ := P.surjective x
    have hveq : (fun _ : Fin 1 => v 0) = v := by ext i; fin_cases i; rfl
    refine ⟨v 0, ?_, by rw [hveq, hv]⟩
    change pointSupport (P.uniformize (fun _ => v 0)) ∈ U
    rwa [hveq, hv]
  constructor
  · intro x₁ x₂ hx₁ hx₂ hf₁ hf₂ hh₀_eq
    obtain ⟨z₁, hz₁U, hz₁_eq⟩ := hlift x₁ hx₁
    obtain ⟨z₂, hz₂U, hz₂_eq⟩ := hlift x₂ hx₂
    have hgen_eq : ∀ s ∈ S₀, sectionValue x₁ U s = sectionValue x₂ U s := by
      intro s hs
      have hev : ∀ (x : ComplexPoint K A) (z : ℂ) (hzU : z ∈ omegaSet P U),
          P.uniformize (fun _ => z) = x → sectionValue x U f_sec = c →
          (D_s s hs).eval c * sectionValue x U s =
            ∑ k : Fin d, (R_s s hs k).eval c * (sectionValue x U h₀) ^ k.val := by
        intro x z hzU hzx hfx
        have hf_ana := evalFF_apply_eq_evalSec P hU f_sec hzU
        have hh₀_ana := evalFF_apply_eq_evalSec P hU h₀ hzU
        have hs_ana := evalFF_apply_eq_evalSec P hU s hzU
        have hfz : f_ell.toFun z = c := by rw [hf_ana.2]; change sectionValue (P.uniformize _) U f_sec = c; rw [hzx, hfx]
        have hh₀z : h₀_ell.toFun z = sectionValue x U h₀ := by rw [hh₀_ana.2]; change sectionValue (P.uniformize _) U h₀ = _; rw [hzx]
        have hsz : evalSec P U s z = sectionValue x U s := by change sectionValue (P.uniformize _) U s = _; rw [hzx]
        have hLHS := (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hf_ana.1 (D_s s hs)).1 hs_ana.1).2
        have hterm : ∀ k ∈ (Finset.univ : Finset (Fin d)),
            AnalyticAt ℂ (Polynomial.aeval f_ell (R_s s hs k) * h₀_ell ^ k.val).toFun z :=
          fun k _ => (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hf_ana.1 (R_s s hs k)).1
            (h₀_ell.pow_analyticAt hh₀_ana.1 k.val).1).1
        have hRHS := (EllipticFn.sum_analyticAt Finset.univ
          (fun k : Fin d => Polynomial.aeval f_ell (R_s s hs k) * h₀_ell ^ k.val) hterm).2
        have hrel_z := congrArg (fun g : EllipticFn P.periods => g.toFun z) (hS₀_rel s hs)
        rw [hLHS, (f_ell.aeval_analyticAt hf_ana.1 (D_s s hs)).2, hfz, hs_ana.2, hsz, hRHS] at hrel_z
        rw [hrel_z]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hm := (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hf_ana.1 (R_s s hs k)).1
          (h₀_ell.pow_analyticAt hh₀_ana.1 k.val).1).2
        rw [hm, (f_ell.aeval_analyticAt hf_ana.1 (R_s s hs k)).2,
          (h₀_ell.pow_analyticAt hh₀_ana.1 k.val).2, hfz, hh₀z]
      apply mul_left_cancel₀ (hD_s_c s hs)
      rw [hev x₁ z₁ hz₁U hz₁_eq hf₁, hev x₂ z₂ hz₂U hz₂_eq hf₂, hh₀_eq]
    have hall_eq : ∀ s : Γ(A.left, U), sectionValue x₁ U s = sectionValue x₂ U s := by
      let φ₁ : Γ(A.left, U) →ₐ[K] ℂ :=
        { toRingHom := (sectionValueHom x₁ U hx₁).hom
          commutes' := fun k => by
            change sectionValueHom x₁ U hx₁ (toSectionRing A U k) = _
            rw [← sectionValue_eq_hom _ U hx₁]; exact sectionValue_toSectionRing _ hU hx₁ k }
      let φ₂ : Γ(A.left, U) →ₐ[K] ℂ :=
        { toRingHom := (sectionValueHom x₂ U hx₂).hom
          commutes' := fun k => by
            change sectionValueHom x₂ U hx₂ (toSectionRing A U k) = _
            rw [← sectionValue_eq_hom _ U hx₂]; exact sectionValue_toSectionRing _ hU hx₂ k }
      have heq_hom : φ₁ = φ₂ := by
        apply AlgHom.ext
        have hmem_eq : ∀ s ∈ Algebra.adjoin K (S₀ : Set Γ(A.left, U)), φ₁ s = φ₂ s := by
          intro s hs
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hs
          · intro y hy
            change sectionValueHom x₁ U hx₁ y = sectionValueHom x₂ U hx₂ y
            rw [← sectionValue_eq_hom _ U hx₁, ← sectionValue_eq_hom _ U hx₂]
            exact hgen_eq y hy
          · intro k; rw [φ₁.commutes, φ₂.commutes]
          · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
          · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]
        intro s; exact hmem_eq s (by rw [hS₀]; trivial)
      intro s
      rw [sectionValue_eq_hom _ U hx₁, sectionValue_eq_hom _ U hx₂]
      exact congrArg (fun f : Γ(A.left, U) →ₐ[K] ℂ => f s) heq_hom
    exact eq_of_sectionValue_eq hU hx₁ hx₂ hall_eq
  · let q_c : Polynomial ℂ := ∑ k : Fin (d + 1), Polynomial.C ((A_mp k).eval c) * Polynomial.X ^ k.val
    have hqc_ne : q_c ≠ 0 := by
      intro h0
      have hcd := congrArg (fun p : Polynomial ℂ => p.coeff d) h0
      simp only [q_c, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcd
      rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩] at hcd
      · simp only [ite_true, hA_mp_lead] at hcd
        exact hD_mp_c hcd
      · intro k _ hne
        have : k.val ≠ d := fun heq => hne (Fin.ext heq)
        simp [this.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hqc_deg : q_c.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      calc (Polynomial.C ((A_mp k).eval c) * Polynomial.X ^ k.val).natDegree
          ≤ (Polynomial.C ((A_mp k).eval c)).natDegree + (Polynomial.X ^ k.val).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 0 + k.val := by simp
        _ ≤ d := by omega
    refine ⟨q_c, hqc_ne, hqc_deg, fun x hxU hfx => ?_⟩
    obtain ⟨z, hzU, hzx⟩ := hlift x hxU
    have hf_ana := evalFF_apply_eq_evalSec P hU f_sec hzU
    have hh₀_ana := evalFF_apply_eq_evalSec P hU h₀ hzU
    have hfz : f_ell.toFun z = c := by rw [hf_ana.2]; change sectionValue (P.uniformize _) U f_sec = c; rw [hzx, hfx]
    have hh₀z : h₀_ell.toFun z = sectionValue x U h₀ := by rw [hh₀_ana.2]; change sectionValue (P.uniformize _) U h₀ = _; rw [hzx]
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))),
        AnalyticAt ℂ (Polynomial.aeval f_ell (A_mp k) * h₀_ell ^ k.val).toFun z :=
      fun k _ => (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hf_ana.1 (A_mp k)).1
        (h₀_ell.pow_analyticAt hh₀_ana.1 k.val).1).1
    have hsum_eval := (EllipticFn.sum_analyticAt Finset.univ
      (fun k : Fin (d + 1) => Polynomial.aeval f_ell (A_mp k) * h₀_ell ^ k.val) hterm).2
    have h0_eval : ∑ k : Fin (d + 1), (A_mp k).eval c * (sectionValue x U h₀) ^ k.val = 0 := by
      have hLHS : (∑ k : Fin (d + 1), Polynomial.aeval f_ell (A_mp k) * h₀_ell ^ k.val).toFun z = 0 := by
        rw [hmp_sum]; rfl
      rw [hsum_eval] at hLHS
      rw [← hLHS]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hm := (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hf_ana.1 (A_mp k)).1
        (h₀_ell.pow_analyticAt hh₀_ana.1 k.val).1).2
      rw [hm, (f_ell.aeval_analyticAt hf_ana.1 (A_mp k)).2,
        (h₀_ell.pow_analyticAt hh₀_ana.1 k.val).2, hfz, hh₀z]
    simpa [q_c, Polynomial.eval_finsetSum] using h0_eval

private lemma uniformize_npow {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (n : ℕ) (z : ℂ) :
    P.uniformize (fun _ => (n : ℂ) * z) = P.uniformize (fun _ => z) ^ n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact P.map_zero
  | succ n ih =>
    rw [pow_succ, ← ih]
    have hadd : (fun _ : Fin 1 => ((n + 1 : ℕ) : ℂ) * z) =
        (fun _ : Fin 1 => (n : ℂ) * z) + (fun _ : Fin 1 => z) := by
      ext _; simp only [Pi.add_apply]; push_cast; ring
    rw [hadd, P.map_add]

private lemma uniformize_inv {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (z : ℂ) :
    P.uniformize (fun _ => -z) = (P.uniformize (fun _ => z))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have hadd : (fun _ : Fin 1 => -z) + (fun _ : Fin 1 => z) = (0 : Fin 1 → ℂ) := by
    ext _; simp
  rw [← P.map_add, hadd, P.map_zero]

private lemma uniformize_zpow {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (k : ℤ) (z : ℂ) :
    P.uniformize (fun _ => (k : ℂ) * z) = P.uniformize (fun _ => z) ^ k := by
  cases k with
  | ofNat n => simpa using uniformize_npow P n z
  | negSucc n =>
    simp only [Int.cast_negSucc, zpow_negSucc]
    have hneg : (-((n + 1 : ℕ) : ℂ)) * z = -(((n + 1 : ℕ) : ℂ) * z) := by ring
    rw [hneg, uniformize_inv, uniformize_npow]

private lemma local_linear_of_local_hom {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1)
    (φ : ComplexPoint K A → ComplexPoint K A)
    (hφ_mul : ∀ x y, φ (x * y) = φ x * φ y)
    (hφ_one : φ 1 = 1)
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {loc : ℂ → ℂ} (hloc_cont : ContinuousOn loc (Metric.ball z₀ r))
    (hloc_diff : DifferentiableAt ℂ loc z₀)
    (hloc_eq : ∀ z ∈ Metric.ball z₀ r, φ (P.uniformize (fun _ => z)) = P.uniformize (fun _ => loc z)) :
    ∀ z : ℂ, φ (P.uniformize (fun _ => z)) = P.uniformize (fun _ => deriv loc z₀ * z) := by
  have hφ_inv : ∀ x, φ x⁻¹ = (φ x)⁻¹ := fun x =>
    eq_inv_of_mul_eq_one_left (by rw [← hφ_mul, inv_mul_cancel, hφ_one])
  have hφ_npow : ∀ (n : ℕ) (x : ComplexPoint K A), φ (x ^ n) = (φ x) ^ n := by
    intro n x
    induction n with
    | zero => simpa using hφ_one
    | succ n ih => rw [pow_succ, pow_succ, hφ_mul, ih]
  let g : ℂ → ℂ := fun u => loc (z₀ + u) - loc z₀
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cont : ContinuousOn g (Metric.ball 0 r) := by
    have h1 : ContinuousOn (fun u => loc (z₀ + u)) (Metric.ball 0 r) :=
      hloc_cont.comp (continuous_const.add continuous_id).continuousOn fun u hu => by
        rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
        simpa using hu
    exact h1.sub continuousOn_const
  have hg_eq : ∀ u ∈ Metric.ball (0 : ℂ) r, φ (P.uniformize (fun _ => u)) = P.uniformize (fun _ => g u) := by
    intro u hu
    have hzu : z₀ + u ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢; simpa using hu
    have hadd : (fun _ : Fin 1 => z₀ + u) = (fun _ : Fin 1 => z₀) + (fun _ : Fin 1 => u) := rfl
    have h1 := hloc_eq (z₀ + u) hzu
    have h0 := hloc_eq z₀ (Metric.mem_ball_self hr)
    rw [hadd, P.map_add, hφ_mul, h0] at h1
    have h2 : φ (P.uniformize (fun _ => u)) =
        (P.uniformize (fun _ => loc z₀))⁻¹ * P.uniformize (fun _ => loc (z₀ + u)) :=
      eq_inv_mul_of_mul_eq h1
    rw [h2, ← uniformize_inv, ← P.map_add]
    congr 1; ext _; simp [g, sub_eq_add_neg, add_comm]
  have hg_diff : HasDerivAt g (deriv loc z₀) 0 := by
    have h1 : HasDerivAt (fun u : ℂ => z₀ + u) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add z₀
    have h2 : HasDerivAt loc (deriv loc z₀) (z₀ + 0) := by simpa using hloc_diff.hasDerivAt
    have h3 : HasDerivAt (fun u : ℂ => loc (z₀ + u)) (deriv loc z₀ * 1) 0 := h2.comp 0 h1
    simpa [g] using h3.sub_const (loc z₀)
  -- Show g is additive on Metric.ball 0 (r / 2)
  have hg_add : ∀ u ∈ Metric.ball (0 : ℂ) (r / 2), ∀ v ∈ Metric.ball (0 : ℂ) (r / 2),
      g (u + v) = g u + g v := by
    intro u hu
    let h : ℂ → ℂ := fun v => g (u + v) - g u - g v
    have hcont : ContinuousOn h (Metric.ball 0 (r / 2)) := by
      have h1 : ContinuousOn (fun v => g (u + v)) (Metric.ball 0 (r / 2)) :=
        hg_cont.comp (continuous_const.add continuous_id).continuousOn fun v hv => by
          rw [Metric.mem_ball, dist_zero_right] at hu hv ⊢
          calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
            _ < r / 2 + r / 2 := add_lt_add hu hv
            _ = r := add_halves r
      have h2 : ContinuousOn g (Metric.ball 0 (r / 2)) :=
        hg_cont.mono (Metric.ball_subset_ball (by linarith))
      exact (h1.sub continuousOn_const).sub h2
    have h0 : h 0 = 0 := by simp [h, hg0]
    have hlat : ∀ v ∈ Metric.ball (0 : ℂ) (r / 2), ∃ m : Fin 2 → ℤ, h v = latticePt P.periods m := by
      intro v hv
      have huv : u + v ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right] at hu hv ⊢
        calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
          _ < r / 2 + r / 2 := add_lt_add hu hv
          _ = r := add_halves r
      have hu_r : u ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball (by linarith) hu
      have hv_r : v ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball (by linarith) hv
      have huni : P.uniformize (fun _ => h v) = 1 := by
        have heq1 : P.uniformize (fun _ => g (u + v)) =
            P.uniformize (fun _ => g u) * P.uniformize (fun _ => g v) := by
          rw [← hg_eq (u + v) huv, ← hg_eq u hu_r, ← hg_eq v hv_r, ← hφ_mul]
          congr 1
          have : (fun _ : Fin 1 => u + v) = (fun _ : Fin 1 => u) + (fun _ : Fin 1 => v) := rfl
          rw [this, P.map_add]
        have hdecomp : (fun _ : Fin 1 => h v) =
            (fun _ : Fin 1 => g (u + v)) + (fun _ : Fin 1 => -(g u + g v)) := by
          ext _; simp [h]; ring
        have hsum_uv : P.uniformize (fun _ => g u + g v) = P.uniformize (fun _ => g (u + v)) := by
          have : (fun _ : Fin 1 => g u + g v) = (fun _ : Fin 1 => g u) + (fun _ : Fin 1 => g v) := rfl
          rw [this, P.map_add, ← heq1]
        rw [hdecomp, P.map_add, uniformize_inv, hsum_uv, mul_inv_cancel]
      rw [P.kernel_iff] at huni
      obtain ⟨m, hm⟩ := huni
      refine ⟨m, ?_⟩
      have h0 := congrArg (fun x => x 0) hm
      rw [← latticePt_eq_periods] at h0
      exact h0.symm
    intro v hv
    have hz := continuous_ball_eq_zero_of_lattice P.periods (by positivity) hcont h0 hlat v hv
    dsimp only [h] at hz
    linear_combination hz
  -- Deduce g u = deriv loc z₀ * u for all u ∈ Metric.ball 0 (r / 2)
  have hg_lin : ∀ u ∈ Metric.ball (0 : ℂ) (r / 2), g u = deriv loc z₀ * u := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp [hg0]
    · have hg_div : ∀ n : ℕ, 0 < n → g u = (n : ℂ) * g (u / (n : ℂ)) := by
        intro n hn
        have hstep : ∀ k : ℕ, k ≤ n → g ((k : ℂ) * (u / (n : ℂ))) = (k : ℂ) * g (u / (n : ℂ)) := by
          intro k hk
          induction k with
          | zero => simp [hg0]
          | succ k ih =>
            have hk_le : k ≤ n := Nat.le_of_succ_le hk
            have hnorm_u : ‖u‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu
            have hku_mem : (k : ℂ) * (u / (n : ℂ)) ∈ Metric.ball (0 : ℂ) (r / 2) := by
              rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
              have hkn : (k : ℝ) / (n : ℝ) ≤ 1 := by
                rw [div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast hk_le
              calc (k : ℝ) * (‖u‖ / (n : ℝ)) = ((k : ℝ) / (n : ℝ)) * ‖u‖ := by ring
                _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hkn (norm_nonneg u)
                _ < r / 2 := by linarith
            have hun_mem : u / (n : ℂ) ∈ Metric.ball (0 : ℂ) (r / 2) := by
              rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_natCast]
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              calc ‖u‖ / (n : ℝ) ≤ ‖u‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg u) zero_lt_one hn1
                _ < r / 2 := by linarith
            have hadd_eq : ((k + 1 : ℕ) : ℂ) * (u / (n : ℂ)) =
                (k : ℂ) * (u / (n : ℂ)) + u / (n : ℂ) := by push_cast; ring
            rw [hadd_eq, hg_add _ hku_mem _ hun_mem, ih hk_le]
            push_cast; ring
        have hnn := hstep n le_rfl
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        rw [mul_div_cancel₀ _ hn_ne] at hnn
        exact hnn
      -- Let n → ∞ in g (u / (n + 1)) / (u / (n + 1)) = g u / u
      have htend_u : Filter.Tendsto (fun n : ℕ => u / ((n + 1 : ℕ) : ℂ)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n =>
          div_ne_zero hu0 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))⟩
        have h1 : Filter.Tendsto (fun n : ℕ => ‖u‖ / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := ‖u‖)).div_atTop
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
        rw [tendsto_zero_iff_norm_tendsto_zero]
        convert h1 using 1
        ext n; rw [norm_div, Complex.norm_natCast]
      have hslope : Filter.Tendsto (fun z : ℂ => z⁻¹ • (g (0 + z) - g 0)) (nhdsWithin 0 {0}ᶜ)
          (nhds (deriv loc z₀)) :=
        hasDerivAt_iff_tendsto_slope_zero.mp hg_diff
      have hcomp : Filter.Tendsto (fun n : ℕ =>
          (u / ((n + 1 : ℕ) : ℂ))⁻¹ • (g (0 + u / ((n + 1 : ℕ) : ℂ)) - g 0))
          Filter.atTop (nhds (deriv loc z₀)) := hslope.comp htend_u
      have hconst : (fun n : ℕ => ((u / ((n + 1 : ℕ) : ℂ))⁻¹ • (g (0 + u / ((n + 1 : ℕ) : ℂ)) - g 0))) =
          fun _ => g u / u := by
        funext n
        have hn_pos : 0 < n + 1 := Nat.succ_pos n
        have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hgn := hg_div (n + 1) hn_pos
        simp only [zero_add, hg0, sub_zero, smul_eq_mul]
        field_simp [hu0, hn_ne]
        linear_combination -hgn
      rw [hconst] at hcomp
      have hdiv_eq : g u / u = deriv loc z₀ := tendsto_nhds_unique tendsto_const_nhds hcomp
      exact (div_eq_iff hu0).mp hdiv_eq
  -- Extend globally via z = n * (z / n)
  intro z
  let n : ℕ := Nat.floor (2 * ‖z‖ / r) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hzn_mem : z / (n : ℂ) ∈ Metric.ball (0 : ℂ) (r / 2) := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_natCast]
    have hlt : 2 * ‖z‖ / r < (n : ℝ) := by
      dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [div_lt_iff₀ hn_rpos]
    have hmul : 2 * ‖z‖ < (n : ℝ) * r := (div_lt_iff₀ hr).mp hlt
    linarith
  have hz_eq : z = (n : ℂ) * (z / (n : ℂ)) := (mul_div_cancel₀ z hn_ne).symm
  calc φ (P.uniformize (fun _ => z))
      = φ (P.uniformize (fun _ => (n : ℂ) * (z / (n : ℂ)))) := by rw [← hz_eq]
    _ = φ (P.uniformize (fun _ => z / (n : ℂ)) ^ n) := by rw [uniformize_npow]
    _ = (φ (P.uniformize (fun _ => z / (n : ℂ)))) ^ n := hφ_npow n _
    _ = (P.uniformize (fun _ => g (z / (n : ℂ)))) ^ n := by
          rw [hg_eq _ (Metric.ball_subset_ball (by linarith) hzn_mem)]
    _ = (P.uniformize (fun _ => deriv loc z₀ * (z / (n : ℂ)))) ^ n := by
          rw [hg_lin _ hzn_mem]
    _ = P.uniformize (fun _ => (n : ℂ) * (deriv loc z₀ * (z / (n : ℂ)))) :=
          (uniformize_npow P n _).symm
    _ = P.uniformize (fun _ => deriv loc z₀ * z) := by
          congr 1; ext _; field_simp [hn_ne]

set_option maxHeartbeats 600000 in
private lemma rigidity_of_conjugated_cm
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (P : PeriodPresentation K A 1)
    {U : A.left.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (f_sec h₀ : Γ(A.left, U))
    (hf_nc : ∀ c : ℂ, evalFF P (A.left.germToFunctionField U f_sec) ≠ EllipticFn.const c)
    (hF_top : (ℂ⟮evalFF P (A.left.germToFunctionField U f_sec)⟯⟮evalFF P (A.left.germToFunctionField U h₀)⟯ :
      IntermediateField ℂ⟮evalFF P (A.left.germToFunctionField U f_sec)⟯ (EllipticFn P.periods)) = ⊤)
    (hrank : Module.finrank (ℂ⟮evalFF P (A.left.germToFunctionField U f_sec)⟯ :
      IntermediateField ℂ (EllipticFn P.periods)) (EllipticFn P.periods) =
      (evalFF P (A.left.germToFunctionField U f_sec)).poleDeg)
    (α : ℂ) (hα : α ≠ 0)
    (hα_lat : ∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, α * latticePt P.periods m = latticePt P.periods m')
    (D_exp : ℕ) (hD_pos : 0 < D_exp)
    (hα_ker : ∀ z : ℂ, P.uniformize (fun _ => α * z) = 1 → P.uniformize (fun _ => (D_exp : ℂ) * z) = 1)
    (φ_CM : ComplexPoint K A → ComplexPoint K A)
    (hφ_def : ∀ z : ℂ, φ_CM (P.uniformize (fun _ => z)) = P.uniformize (fun _ => α * z))
    (a_f a_h : Fin (evalFF P (A.left.germToFunctionField U f_sec)).poleDeg → RatFunc ℂ)
    (ha_f : (evalFF P (A.left.germToFunctionField U f_sec)).pullback α hα hα_lat =
      ∑ j : Fin (evalFF P (A.left.germToFunctionField U f_sec)).poleDeg,
        ((EllipticFn.ratFuncEquiv _ hf_nc).symm (a_f j)).val *
          (evalFF P (A.left.germToFunctionField U h₀)) ^ j.val)
    (ha_h : (evalFF P (A.left.germToFunctionField U h₀)).pullback α hα hα_lat =
      ∑ j : Fin (evalFF P (A.left.germToFunctionField U f_sec)).poleDeg,
        ((EllipticFn.ratFuncEquiv _ hf_nc).symm (a_h j)).val *
          (evalFF P (A.left.germToFunctionField U h₀)) ^ j.val)
    (σ : ℂ ≃ₐ[K] ℂ) :
    let f_ell := evalFF P (A.left.germToFunctionField U f_sec)
    let h₀_ell := evalFF P (A.left.germToFunctionField U h₀)
    let eRat := EllipticFn.ratFuncEquiv f_ell hf_nc
    let F_σ : EllipticFn P.periods := ∑ j, (eRat.symm (ratMap σ (a_f j))).val * h₀_ell ^ j.val
    let H_σ : EllipticFn P.periods := ∑ j, (eRat.symm (ratMap σ (a_h j))).val * h₀_ell ^ j.val
    ∃ (β : ℂ) (hβ : β ≠ 0)
      (hβ_lat : ∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, β * latticePt P.periods m = latticePt P.periods m'),
      (∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ,
        (D_exp : ℂ) * β⁻¹ * latticePt P.periods m = latticePt P.periods m') ∧
      (∀ z : ℂ, actOnPoint σ (φ_CM (actOnPoint σ.symm (P.uniformize (fun _ => z)))) =
        P.uniformize (fun _ => β * z)) ∧
      f_ell.pullback β hβ hβ_lat = F_σ ∧
      h₀_ell.pullback β hβ hβ_lat = H_σ := by
  classical
  let f_ell : EllipticFn P.periods := evalFF P (A.left.germToFunctionField U f_sec)
  let h₀_ell : EllipticFn P.periods := evalFF P (A.left.germToFunctionField U h₀)
  let d : ℕ := f_ell.poleDeg
  let eRat := EllipticFn.ratFuncEquiv f_ell hf_nc
  let F_σ : EllipticFn P.periods := ∑ j : Fin d, (eRat.symm (ratMap σ (a_f j))).val * h₀_ell ^ j.val
  let H_σ : EllipticFn P.periods := ∑ j : Fin d, (eRat.symm (ratMap σ (a_h j))).val * h₀_ell ^ j.val
  let φ_σ : ComplexPoint K A → ComplexPoint K A := fun x => actOnPoint σ (φ_CM (actOnPoint σ.symm x))
  have hφ_CM_mul : ∀ x y, φ_CM (x * y) = φ_CM x * φ_CM y := by
    intro x y
    obtain ⟨vx, rfl⟩ := P.surjective x
    obtain ⟨vy, rfl⟩ := P.surjective y
    have hvx : vx = fun _ => vx 0 := by ext i; fin_cases i; rfl
    have hvy : vy = fun _ => vy 0 := by ext i; fin_cases i; rfl
    rw [hvx, hvy, ← P.map_add]
    have hsum : (fun _ : Fin 1 => vx 0) + (fun _ : Fin 1 => vy 0) = fun _ => vx 0 + vy 0 := rfl
    rw [hsum, hφ_def, hφ_def, hφ_def, mul_add]
    have hsum2 : (fun _ : Fin 1 => α * vx 0 + α * vy 0) =
        (fun _ : Fin 1 => α * vx 0) + (fun _ : Fin 1 => α * vy 0) := rfl
    rw [hsum2, P.map_add]
  have hφ_CM_one : φ_CM 1 = 1 := by
    rw [← P.map_zero]
    have h0 : (0 : Fin 1 → ℂ) = fun _ => 0 := rfl
    rw [h0, hφ_def, mul_zero, ← h0, P.map_zero]
  have hφ_σ_mul : ∀ x y, φ_σ (x * y) = φ_σ x * φ_σ y := fun x y => by
    simp only [φ_σ, actOnPoint_mul, hφ_CM_mul]
  have hφ_σ_one : φ_σ 1 = 1 := by simp only [φ_σ, actOnPoint_one, hφ_CM_one]
  have hφ_σ_surj : Function.Surjective φ_σ := by
    intro y
    obtain ⟨v, hv⟩ := P.surjective (actOnPoint σ.symm y)
    refine ⟨actOnPoint σ (P.uniformize (fun _ => α⁻¹ * v 0)), ?_⟩
    simp only [φ_σ, actOnPoint_apply_symm, hφ_def, mul_inv_cancel_left₀ hα]
    have hveq : (fun _ : Fin 1 => v 0) = v := by ext i; fin_cases i; rfl
    rw [hveq, hv, actOnPoint_symm_apply]
  -- Kernel of φ_σ has exponent D_exp, and hence is finite (every fiber of φ_σ is finite!)
  have hφ_σ_ker_pow : ∀ x : ComplexPoint K A, φ_σ x = 1 → x ^ D_exp = 1 := by
    intro x hx
    obtain ⟨v, hv⟩ := P.surjective (actOnPoint σ.symm x)
    have hveq : (fun _ : Fin 1 => v 0) = v := by ext i; fin_cases i; rfl
    have h1 : P.uniformize (fun _ => α * v 0) = 1 := by
      have hact := congrArg (actOnPoint σ.symm) hx
      simp only [φ_σ, actOnPoint_apply_symm, actOnPoint_one] at hact
      rw [← hv, ← hveq, hφ_def] at hact
      exact hact
    have hD := hα_ker (v 0) h1
    rw [uniformize_npow, hveq, hv] at hD
    have hact_pow : ∀ (n : ℕ) (y : ComplexPoint K A), actOnPoint σ (y ^ n) = (actOnPoint σ y) ^ n := by
      intro n y; induction n with
      | zero => simpa using actOnPoint_one σ
      | succ n ih => rw [pow_succ, pow_succ, actOnPoint_mul, ih]
    have h2 := congrArg (actOnPoint σ) hD
    rw [hact_pow, actOnPoint_symm_apply, actOnPoint_one] at h2
    exact h2
  have hker_fin : {x : ComplexPoint K A | φ_σ x = 1}.Finite := by
    let S_tor : Finset (Fin 2 → Fin D_exp) := Finset.univ
    let emb : (Fin 2 → Fin D_exp) → ComplexPoint K A := fun r =>
      P.uniformize (fun _ => latticePt P.periods (fun i => (r i).val) / (D_exp : ℂ))
    refine (S_tor.image emb).finite_toSet.subset ?_
    intro x hx
    have hpow := hφ_σ_ker_pow x hx
    obtain ⟨v, hv⟩ := P.surjective x
    have hveq : (fun _ : Fin 1 => v 0) = v := by ext i; fin_cases i; rfl
    rw [← hv, ← hveq, ← uniformize_npow, P.kernel_iff] at hpow
    obtain ⟨m, hm⟩ := hpow
    have hD_ne : (D_exp : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hv0 : v 0 = latticePt P.periods m / (D_exp : ℂ) := by
      have h0 : P.periods (fun i => (m i : ℝ)) 0 = (D_exp : ℂ) * v 0 := congrArg (fun u => u 0) hm
      rw [← latticePt_eq_periods] at h0
      exact eq_div_of_mul_eq hD_ne (by linear_combination -h0)
    let r : Fin 2 → Fin D_exp := fun i => ⟨(m i % (D_exp : ℤ)).toNat, by
      have hmod_nn : 0 ≤ m i % (D_exp : ℤ) := Int.emod_nonneg (m i) (Int.natCast_ne_zero.mpr hD_pos.ne')
      have hmod_lt : m i % (D_exp : ℤ) < (D_exp : ℤ) := Int.emod_lt_of_pos (m i) (Int.natCast_pos.mpr hD_pos)
      omega⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨r, Finset.mem_univ r, ?_⟩
    rw [← hv, ← hveq, hv0]
    let q : Fin 2 → ℤ := fun i => m i / (D_exp : ℤ)
    have hlat_diff : latticePt P.periods m / (D_exp : ℂ) =
        latticePt P.periods (fun i => (r i).val) / (D_exp : ℂ) + latticePt P.periods q := by
      have hm_eq : ∀ i : Fin 2, (m i : ℂ) = ((r i).val : ℂ) + (D_exp : ℂ) * (q i : ℂ) := by
        intro i
        have hdiv := Int.mul_ediv_add_emod (m i) (D_exp : ℤ)
        have hmod_nn : 0 ≤ m i % (D_exp : ℤ) := Int.emod_nonneg (m i) (Int.natCast_ne_zero.mpr hD_pos.ne')
        have hr_int : ((r i).val : ℤ) = m i % (D_exp : ℤ) := Int.toNat_of_nonneg hmod_nn
        have hint : m i = ((r i).val : ℤ) + (D_exp : ℤ) * q i := by dsimp only [q]; omega
        exact_mod_cast hint
      simp only [latticePt, Int.cast_natCast, hm_eq]
      field_simp [hD_ne]; ring
    rw [hlat_diff, uniformize_add_latticePt]
  -- Clear denominators of a_f and a_h
  let D_f : Polynomial ℂ := ∏ j : Fin d, (a_f j).denom
  let N_f : Fin d → Polynomial ℂ := fun j => (a_f j).num * ∏ i ∈ Finset.univ.erase j, (a_f i).denom
  let D_h : Polynomial ℂ := ∏ j : Fin d, (a_h j).denom
  let N_h : Fin d → Polynomial ℂ := fun j => (a_h j).num * ∏ i ∈ Finset.univ.erase j, (a_h i).denom
  have hD_f_ne : D_f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero (a_f j)
  have hD_h_ne : D_h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero (a_h j)
  have hD_f_σ_ne : D_f.map σ.toRingHom ≠ 0 := Polynomial.map_ne_zero hD_f_ne
  have hD_h_σ_ne : D_h.map σ.toRingHom ≠ 0 := Polynomial.map_ne_zero hD_h_ne
  have hrel_f : Polynomial.aeval f_ell D_f * f_ell.pullback α hα hα_lat =
      ∑ j : Fin d, Polynomial.aeval f_ell (N_f j) * h₀_ell ^ j.val := by
    rw [ha_f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod : D_f = (a_f j).denom * ∏ i ∈ Finset.univ.erase j, (a_f i).denom :=
      (Finset.mul_prod_erase Finset.univ (fun i => (a_f i).denom) (Finset.mem_univ j)).symm
    have hden_ne : Polynomial.aeval f_ell (a_f j).denom ≠ 0 :=
      fun h0 => f_ell.not_algebraic_of_nonconst hf_nc ⟨(a_f j).denom, RatFunc.denom_ne_zero _, h0⟩
    rw [EllipticFn.ratFuncEquiv_symm_apply f_ell hf_nc (a_f j), hprod]
    dsimp only [N_f]; rw [map_mul, map_mul]; field_simp [hden_ne]; ring
  have hrel_h : Polynomial.aeval f_ell D_h * h₀_ell.pullback α hα hα_lat =
      ∑ j : Fin d, Polynomial.aeval f_ell (N_h j) * h₀_ell ^ j.val := by
    rw [ha_h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod : D_h = (a_h j).denom * ∏ i ∈ Finset.univ.erase j, (a_h i).denom :=
      (Finset.mul_prod_erase Finset.univ (fun i => (a_h i).denom) (Finset.mem_univ j)).symm
    have hden_ne : Polynomial.aeval f_ell (a_h j).denom ≠ 0 :=
      fun h0 => f_ell.not_algebraic_of_nonconst hf_nc ⟨(a_h j).denom, RatFunc.denom_ne_zero _, h0⟩
    rw [EllipticFn.ratFuncEquiv_symm_apply f_ell hf_nc (a_h j), hprod]
    dsimp only [N_h]; rw [map_mul, map_mul]; field_simp [hden_ne]; ring
  have hrel_Fσ : Polynomial.aeval f_ell (D_f.map σ.toRingHom) * F_σ =
      ∑ j : Fin d, Polynomial.aeval f_ell ((N_f j).map σ.toRingHom) * h₀_ell ^ j.val := by
    dsimp only [F_σ]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod : D_f.map σ.toRingHom =
        (a_f j).denom.map σ.toRingHom * (∏ i ∈ Finset.univ.erase j, (a_f i).denom).map σ.toRingHom := by
      rw [← Polynomial.map_mul]; congr 1
      exact (Finset.mul_prod_erase Finset.univ (fun i => (a_f i).denom) (Finset.mem_univ j)).symm
    have hdn := ratMap_denom_and_num σ (a_f j)
    have hden_ne : Polynomial.aeval f_ell ((a_f j).denom.map σ.toRingHom) ≠ 0 :=
      fun h0 => f_ell.not_algebraic_of_nonconst hf_nc
        ⟨(a_f j).denom.map σ.toRingHom, Polynomial.map_ne_zero (RatFunc.denom_ne_zero _), h0⟩
    rw [EllipticFn.ratFuncEquiv_symm_apply f_ell hf_nc (ratMap σ (a_f j)), hdn.1, hdn.2, hprod]
    dsimp only [N_f]; rw [Polynomial.map_mul, map_mul, map_mul]; field_simp [hden_ne]
  have hrel_Hσ : Polynomial.aeval f_ell (D_h.map σ.toRingHom) * H_σ =
      ∑ j : Fin d, Polynomial.aeval f_ell ((N_h j).map σ.toRingHom) * h₀_ell ^ j.val := by
    dsimp only [H_σ]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod : D_h.map σ.toRingHom =
        (a_h j).denom.map σ.toRingHom * (∏ i ∈ Finset.univ.erase j, (a_h i).denom).map σ.toRingHom := by
      rw [← Polynomial.map_mul]; congr 1
      exact (Finset.mul_prod_erase Finset.univ (fun i => (a_h i).denom) (Finset.mem_univ j)).symm
    have hdn := ratMap_denom_and_num σ (a_h j)
    have hden_ne : Polynomial.aeval f_ell ((a_h j).denom.map σ.toRingHom) ≠ 0 :=
      fun h0 => f_ell.not_algebraic_of_nonconst hf_nc
        ⟨(a_h j).denom.map σ.toRingHom, Polynomial.map_ne_zero (RatFunc.denom_ne_zero _), h0⟩
    rw [EllipticFn.ratFuncEquiv_symm_apply f_ell hf_nc (ratMap σ (a_h j)), hdn.1, hdn.2, hprod]
    dsimp only [N_h]; rw [Polynomial.map_mul, map_mul, map_mul]; field_simp [hden_ne]
  -- Define open codiscrete good set G_good where z ∈ omegaSet P U and (D_f.map σ * D_h.map σ)(f_ell z) ≠ 0
  let D_σ : Polynomial ℂ := D_f.map σ.toRingHom * D_h.map σ.toRingHom
  have hD_σ_ne : D_σ ≠ 0 := mul_ne_zero hD_f_σ_ne hD_h_σ_ne
  let G_good : Set ℂ := {z : ℂ | z ∈ omegaSet P U ∧ D_σ.eval (f_ell.toFun z) ≠ 0}
  have hG_open : IsOpen G_good := by
    have hcont : ContinuousOn (fun z => D_σ.eval (f_ell.toFun z)) (omegaSet P U) := by
      have hf_cont : ContinuousOn f_ell.toFun (omegaSet P U) := fun z hz =>
        (evalFF_apply_eq_evalSec P hU f_sec hz).1.continuousAt.continuousWithinAt
      exact D_σ.continuous.comp_continuousOn hf_cont
    have h1 := hcont.isOpen_inter_preimage (omegaSet_isOpen P hU) (isOpen_ne (x := (0 : ℂ)))
    have heq : G_good = omegaSet P U ∩ (fun z => D_σ.eval (f_ell.toFun z)) ⁻¹' {y : ℂ | y ≠ 0} := by
      ext z; rfl
    rw [heq]; exact h1
  have hG_ne : ∀ z₀ : ℂ, G_good ∈ nhdsWithin z₀ {z₀}ᶜ := by
    intro z₀
    have haeval_ne0 : Polynomial.aeval f_ell D_σ ≠ 0 :=
      fun h0 => f_ell.not_algebraic_of_nonconst hf_nc ⟨D_σ, hD_σ_ne, h0⟩
    have hord_ne : ∀ u ∈ (Set.univ : Set ℂ), meromorphicOrderAt (Polynomial.aeval f_ell D_σ).toFun u ≠ ⊤ :=
      fun u _ => meromorphicNFOn_order_ne_top_or_zero (Polynomial.aeval f_ell D_σ).nf
        (fun h => haeval_ne0 (EllipticFn.ext h)) u
    have hcod_ne := (Polynomial.aeval f_ell D_σ).nf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero hord_ne
    have hne_z0 : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, (Polynomial.aeval f_ell D_σ).toFun z ≠ 0 := by
      have h1 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hcod_ne z₀ (Set.mem_univ _)
      simp only [Set.compl_univ, Set.union_empty] at h1; exact h1
    filter_upwards [omegaSet_mem_nhdsNE P U z₀, hne_z0] with z hzU hdz
    refine ⟨hzU, ?_⟩
    have hf_ana := (evalFF_apply_eq_evalSec P hU f_sec hzU).1
    rwa [(f_ell.aeval_analyticAt hf_ana D_σ).2] at hdz
  -- Key evaluation identity on G_good when pointSupport (φ_σ (P.uniformize z)) ∈ U
  have hgood_eval : ∀ z ∈ G_good,
      AnalyticAt ℂ F_σ.toFun z ∧ AnalyticAt ℂ H_σ.toFun z ∧
      (pointSupport (φ_σ (P.uniformize (fun _ => z))) ∈ U →
        sectionValue (φ_σ (P.uniformize (fun _ => z))) U f_sec = F_σ.toFun z ∧
        sectionValue (φ_σ (P.uniformize (fun _ => z))) U h₀ = H_σ.toFun z) := by
    intro z ⟨hzU, hD_nz⟩
    have hDf_nz : (D_f.map σ.toRingHom).eval (f_ell.toFun z) ≠ 0 := by
      intro h0; apply hD_nz
      change (D_f.map σ.toRingHom * D_h.map σ.toRingHom).eval (f_ell.toFun z) = 0
      rw [Polynomial.eval_mul, h0, zero_mul]
    have hDh_nz : (D_h.map σ.toRingHom).eval (f_ell.toFun z) ≠ 0 := by
      intro h0; apply hD_nz
      change (D_f.map σ.toRingHom * D_h.map σ.toRingHom).eval (f_ell.toFun z) = 0
      rw [Polynomial.eval_mul, h0, mul_zero]
    have hf_ana := evalFF_apply_eq_evalSec P hU f_sec hzU
    have hh₀_ana := evalFF_apply_eq_evalSec P hU h₀ hzU
    -- Analyticity and formula for F_σ and H_σ at z
    have hFσ_ana_val : AnalyticAt ℂ F_σ.toFun z ∧
        (D_f.map σ.toRingHom).eval (f_ell.toFun z) * F_σ.toFun z =
          ∑ j : Fin d, ((N_f j).map σ.toRingHom).eval (f_ell.toFun z) * (h₀_ell.toFun z) ^ j.val := by
      have hterm_ana : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          AnalyticAt ℂ (Polynomial.aeval f_ell ((N_f j).map σ.toRingHom) * h₀_ell ^ j.val).toFun z :=
        fun j _ => (EllipticFn.mul_analyticAt _ _
          (f_ell.aeval_analyticAt hf_ana.1 _).1 (h₀_ell.pow_analyticAt hh₀_ana.1 j.val).1).1
      have hRHS_ana := EllipticFn.sum_analyticAt Finset.univ
        (fun j : Fin d => Polynomial.aeval f_ell ((N_f j).map σ.toRingHom) * h₀_ell ^ j.val) hterm_ana
      have hD_ana := f_ell.aeval_analyticAt hf_ana.1 (D_f.map σ.toRingHom)
      have hD_nz' : (Polynomial.aeval f_ell (D_f.map σ.toRingHom)).toFun z ≠ 0 := by
        rw [hD_ana.2]; exact hDf_nz
      have hquot_ana : AnalyticAt ℂ (fun y =>
          (∑ j : Fin d, Polynomial.aeval f_ell ((N_f j).map σ.toRingHom) * h₀_ell ^ j.val).toFun y /
            (Polynomial.aeval f_ell (D_f.map σ.toRingHom)).toFun y) z :=
        hRHS_ana.1.div hD_ana.1 hD_nz'
      have hcod_eq : F_σ.toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun y =>
          (∑ j : Fin d, Polynomial.aeval f_ell ((N_f j).map σ.toRingHom) * h₀_ell ^ j.val).toFun y /
            (Polynomial.aeval f_ell (D_f.map σ.toRingHom)).toFun y := by
        have hD_cod_ne : ∀ᶠ y in Filter.codiscreteWithin Set.univ,
            (Polynomial.aeval f_ell (D_f.map σ.toRingHom)).toFun y ≠ 0 :=
          (Polynomial.aeval f_ell (D_f.map σ.toRingHom)).nf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
            (fun u _ => meromorphicNFOn_order_ne_top_or_zero
              (Polynomial.aeval f_ell (D_f.map σ.toRingHom)).nf
              (fun h => f_ell.not_algebraic_of_nonconst hf_nc ⟨_, hD_f_σ_ne, EllipticFn.ext h⟩) u)
        filter_upwards [(Polynomial.aeval f_ell (D_f.map σ.toRingHom)).mul_codiscrete F_σ, hD_cod_ne] with y hm hne
        rw [← hrel_Fσ, hm, mul_div_cancel_left₀ _ hne]
      have hF := EllipticFn.eval_eq_of_codiscrete_and_analytic F_σ hcod_eq hquot_ana
      refine ⟨hF.1, ?_⟩
      rw [hF.2, ← hD_ana.2, mul_div_cancel₀ _ hD_nz', hRHS_ana.2]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm := (EllipticFn.mul_analyticAt
        (Polynomial.aeval f_ell ((N_f j).map σ.toRingHom)) (h₀_ell ^ j.val)
        (f_ell.aeval_analyticAt hf_ana.1 ((N_f j).map σ.toRingHom)).1
        (h₀_ell.pow_analyticAt hh₀_ana.1 j.val).1).2
      rw [hm, (f_ell.aeval_analyticAt hf_ana.1 ((N_f j).map σ.toRingHom)).2,
        (h₀_ell.pow_analyticAt hh₀_ana.1 j.val).2]
    have hHσ_ana_val : AnalyticAt ℂ H_σ.toFun z ∧
        (D_h.map σ.toRingHom).eval (f_ell.toFun z) * H_σ.toFun z =
          ∑ j : Fin d, ((N_h j).map σ.toRingHom).eval (f_ell.toFun z) * (h₀_ell.toFun z) ^ j.val := by
      have hterm_ana : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          AnalyticAt ℂ (Polynomial.aeval f_ell ((N_h j).map σ.toRingHom) * h₀_ell ^ j.val).toFun z :=
        fun j _ => (EllipticFn.mul_analyticAt _ _
          (f_ell.aeval_analyticAt hf_ana.1 _).1 (h₀_ell.pow_analyticAt hh₀_ana.1 j.val).1).1
      have hRHS_ana := EllipticFn.sum_analyticAt Finset.univ
        (fun j : Fin d => Polynomial.aeval f_ell ((N_h j).map σ.toRingHom) * h₀_ell ^ j.val) hterm_ana
      have hD_ana := f_ell.aeval_analyticAt hf_ana.1 (D_h.map σ.toRingHom)
      have hD_nz' : (Polynomial.aeval f_ell (D_h.map σ.toRingHom)).toFun z ≠ 0 := by
        rw [hD_ana.2]; exact hDh_nz
      have hquot_ana : AnalyticAt ℂ (fun y =>
          (∑ j : Fin d, Polynomial.aeval f_ell ((N_h j).map σ.toRingHom) * h₀_ell ^ j.val).toFun y /
            (Polynomial.aeval f_ell (D_h.map σ.toRingHom)).toFun y) z :=
        hRHS_ana.1.div hD_ana.1 hD_nz'
      have hcod_eq : H_σ.toFun =ᶠ[Filter.codiscreteWithin Set.univ] fun y =>
          (∑ j : Fin d, Polynomial.aeval f_ell ((N_h j).map σ.toRingHom) * h₀_ell ^ j.val).toFun y /
            (Polynomial.aeval f_ell (D_h.map σ.toRingHom)).toFun y := by
        have hD_cod_ne : ∀ᶠ y in Filter.codiscreteWithin Set.univ,
            (Polynomial.aeval f_ell (D_h.map σ.toRingHom)).toFun y ≠ 0 :=
          (Polynomial.aeval f_ell (D_h.map σ.toRingHom)).nf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
            (fun u _ => meromorphicNFOn_order_ne_top_or_zero
              (Polynomial.aeval f_ell (D_h.map σ.toRingHom)).nf
              (fun h => f_ell.not_algebraic_of_nonconst hf_nc ⟨_, hD_h_σ_ne, EllipticFn.ext h⟩) u)
        filter_upwards [(Polynomial.aeval f_ell (D_h.map σ.toRingHom)).mul_codiscrete H_σ, hD_cod_ne] with y hm hne
        rw [← hrel_Hσ, hm, mul_div_cancel_left₀ _ hne]
      have hH := EllipticFn.eval_eq_of_codiscrete_and_analytic H_σ hcod_eq hquot_ana
      refine ⟨hH.1, ?_⟩
      rw [hH.2, ← hD_ana.2, mul_div_cancel₀ _ hD_nz', hRHS_ana.2]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm := (EllipticFn.mul_analyticAt
        (Polynomial.aeval f_ell ((N_h j).map σ.toRingHom)) (h₀_ell ^ j.val)
        (f_ell.aeval_analyticAt hf_ana.1 ((N_h j).map σ.toRingHom)).1
        (h₀_ell.pow_analyticAt hh₀_ana.1 j.val).1).2
      rw [hm, (f_ell.aeval_analyticAt hf_ana.1 ((N_h j).map σ.toRingHom)).2,
        (h₀_ell.pow_analyticAt hh₀_ana.1 j.val).2]
    refine ⟨hFσ_ana_val.1, hHσ_ana_val.1, fun hφ_inU => ?_⟩
    -- Lift actOnPoint σ.symm (P.uniformize z) to ζ ∈ omegaSet P U
    obtain ⟨vζ, hvζ⟩ := P.surjective (actOnPoint σ.symm (P.uniformize (fun _ => z)))
    let ζ : ℂ := vζ 0
    have hζ_uni : P.uniformize (fun _ => ζ) = actOnPoint σ.symm (P.uniformize (fun _ => z)) := by
      have : (fun _ : Fin 1 => ζ) = vζ := by ext i; fin_cases i; rfl
      rw [this, hvζ]
    have hζU : ζ ∈ omegaSet P U := by
      change pointSupport (P.uniformize (fun _ => ζ)) ∈ U
      rw [hζ_uni, pointSupport_actOnPoint]; exact hzU
    have hαζU : α * ζ ∈ omegaSet P U := by
      change pointSupport (P.uniformize (fun _ => α * ζ)) ∈ U
      rw [← hφ_def, hζ_uni]
      have hps := pointSupport_actOnPoint σ (φ_CM (actOnPoint σ.symm (P.uniformize (fun _ => z))))
      exact hps ▸ hφ_inU
    have hfζ_ana := evalFF_apply_eq_evalSec P hU f_sec hζU
    have hh₀ζ_ana := evalFF_apply_eq_evalSec P hU h₀ hζU
    have hfαζ_ana := evalFF_apply_eq_evalSec P hU f_sec hαζU
    have hh₀αζ_ana := evalFF_apply_eq_evalSec P hU h₀ hαζU
    have hfpull_ζ := f_ell.pullback_eq_of_analyticAt α hα hα_lat hfαζ_ana.1
    have hhpull_ζ := h₀_ell.pullback_eq_of_analyticAt α hα hα_lat hh₀αζ_ana.1
    have hσ_fζ : σ (f_ell.toFun ζ) = f_ell.toFun z := by
      rw [hfζ_ana.2, evalSec, hζ_uni, sectionValue_actOnPoint, σ.apply_symm_apply]
      exact hf_ana.2.symm
    have hσ_hζ : σ (h₀_ell.toFun ζ) = h₀_ell.toFun z := by
      rw [hh₀ζ_ana.2, evalSec, hζ_uni, sectionValue_actOnPoint, σ.apply_symm_apply]
      exact hh₀_ana.2.symm
    have hσ_fαζ : σ (f_ell.toFun (α * ζ)) = sectionValue (φ_σ (P.uniformize (fun _ => z))) U f_sec := by
      rw [hfαζ_ana.2, evalSec, ← hφ_def, hζ_uni, ← sectionValue_actOnPoint]
    have hσ_hαζ : σ (h₀_ell.toFun (α * ζ)) = sectionValue (φ_σ (P.uniformize (fun _ => z))) U h₀ := by
      rw [hh₀αζ_ana.2, evalSec, ← hφ_def, hζ_uni, ← sectionValue_actOnPoint]
    constructor
    · apply mul_left_cancel₀ hDf_nz
      rw [hFσ_ana_val.2, ← hσ_fαζ]
      have hLHS_ζ := (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hfζ_ana.1 D_f).1 hfpull_ζ.1).2
      have hterm_ζ : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          AnalyticAt ℂ (Polynomial.aeval f_ell (N_f j) * h₀_ell ^ j.val).toFun ζ :=
        fun j _ => (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hfζ_ana.1 _).1
          (h₀_ell.pow_analyticAt hh₀ζ_ana.1 j.val).1).1
      have hRHS_ζ := (EllipticFn.sum_analyticAt Finset.univ
        (fun j : Fin d => Polynomial.aeval f_ell (N_f j) * h₀_ell ^ j.val) hterm_ζ).2
      have heq_ζ := congrArg (fun g : EllipticFn P.periods => g.toFun ζ) hrel_f
      rw [hLHS_ζ, (f_ell.aeval_analyticAt hfζ_ana.1 D_f).2, hfpull_ζ.2, hRHS_ζ] at heq_ζ
      have hσ_eq := congrArg σ.toRingHom heq_ζ
      rw [map_mul, map_sum, ← Polynomial.eval_map_apply] at hσ_eq
      change (D_f.map σ.toRingHom).eval (σ (f_ell.toFun ζ)) * σ (f_ell.toFun (α * ζ)) =
        ∑ j : Fin d, σ (((Polynomial.aeval f_ell (N_f j) * h₀_ell ^ j.val).toFun) ζ) at hσ_eq
      rw [hσ_fζ] at hσ_eq
      rw [hσ_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm := (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hfζ_ana.1 (N_f j)).1
        (h₀_ell.pow_analyticAt hh₀ζ_ana.1 j.val).1).2
      rw [hm, (f_ell.aeval_analyticAt hfζ_ana.1 (N_f j)).2, (h₀_ell.pow_analyticAt hh₀ζ_ana.1 j.val).2,
        map_mul, map_pow]
      change σ.toRingHom ((N_f j).eval (f_ell.toFun ζ)) * (σ (h₀_ell.toFun ζ)) ^ j.val = _
      rw [← Polynomial.eval_map_apply]
      change ((N_f j).map σ.toRingHom).eval (σ (f_ell.toFun ζ)) * (σ (h₀_ell.toFun ζ)) ^ j.val = _
      rw [hσ_fζ, hσ_hζ]
    · apply mul_left_cancel₀ hDh_nz
      rw [hHσ_ana_val.2, ← hσ_hαζ]
      have hLHS_ζ := (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hfζ_ana.1 D_h).1 hhpull_ζ.1).2
      have hterm_ζ : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          AnalyticAt ℂ (Polynomial.aeval f_ell (N_h j) * h₀_ell ^ j.val).toFun ζ :=
        fun j _ => (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hfζ_ana.1 _).1
          (h₀_ell.pow_analyticAt hh₀ζ_ana.1 j.val).1).1
      have hRHS_ζ := (EllipticFn.sum_analyticAt Finset.univ
        (fun j : Fin d => Polynomial.aeval f_ell (N_h j) * h₀_ell ^ j.val) hterm_ζ).2
      have heq_ζ := congrArg (fun g : EllipticFn P.periods => g.toFun ζ) hrel_h
      rw [hLHS_ζ, (f_ell.aeval_analyticAt hfζ_ana.1 D_h).2, hhpull_ζ.2, hRHS_ζ] at heq_ζ
      have hσ_eq := congrArg σ.toRingHom heq_ζ
      rw [map_mul, map_sum, ← Polynomial.eval_map_apply] at hσ_eq
      change (D_h.map σ.toRingHom).eval (σ (f_ell.toFun ζ)) * σ (h₀_ell.toFun (α * ζ)) =
        ∑ j : Fin d, σ (((Polynomial.aeval f_ell (N_h j) * h₀_ell ^ j.val).toFun) ζ) at hσ_eq
      rw [hσ_fζ] at hσ_eq
      rw [hσ_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm := (EllipticFn.mul_analyticAt _ _ (f_ell.aeval_analyticAt hfζ_ana.1 (N_h j)).1
        (h₀_ell.pow_analyticAt hh₀ζ_ana.1 j.val).1).2
      rw [hm, (f_ell.aeval_analyticAt hfζ_ana.1 (N_h j)).2, (h₀_ell.pow_analyticAt hh₀ζ_ana.1 j.val).2,
        map_mul, map_pow]
      change σ.toRingHom ((N_h j).eval (f_ell.toFun ζ)) * (σ (h₀_ell.toFun ζ)) ^ j.val = _
      rw [← Polynomial.eval_map_apply]
      change ((N_h j).map σ.toRingHom).eval (σ (f_ell.toFun ζ)) * (σ (h₀_ell.toFun ζ)) ^ j.val = _
      rw [hσ_fζ, hσ_hζ]
  -- Now choose a huge simple value c₀ avoiding badPoly and all values of f_ell on φ_σ '' Bad_good
  obtain ⟨badPoly, hbad_ne, hbad_prop⟩ := fiber_separation_and_bound P hU f_sec h₀ hf_nc hF_top hrank
  obtain ⟨R₀, hR₀⟩ := f_ell.exists_many_preimages_large hf_nc (omegaSet P U)
    (fun p _ => omegaSet_mem_nhdsNE P U p)
  have hfin_badG : (fundParaHalf P.periods \ G_good).Finite :=
    finite_fundParaHalf_compl_of_open_nhdsNE P.periods hG_open hG_ne
  let Bad_vals : Set ℂ :=
    (fun z => sectionValue (φ_σ (P.uniformize (fun _ => z))) U f_sec) '' (fundParaHalf P.periods \ G_good)
  have hfin_badVals : Bad_vals.Finite := hfin_badG.image _
  let badFin : Finset ℂ := badPoly.roots.toFinset ∪ hfin_badVals.toFinset
  let cBound : ℝ :=
    if hne : badFin.Nonempty then badFin.sup' hne (fun r => ‖r‖) else 0
  have hcBound_nn : 0 ≤ cBound := by
    dsimp only [cBound]; split_ifs with hne
    · obtain ⟨r0, hr0⟩ := hne; exact (norm_nonneg r0).trans (Finset.le_sup' (fun r => ‖r‖) hr0)
    · exact le_rfl
  let c₀ : ℂ := ((max R₀ cBound + 1 : ℝ) : ℂ)
  have hc₀_gt_R₀ : R₀ < ‖c₀‖ := by
    have hpos : 0 ≤ max R₀ cBound + 1 := by linarith [le_max_right R₀ cBound]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos]; linarith [le_max_left R₀ cBound]
  have hc₀_not_badFin : c₀ ∉ badFin := by
    intro hmem
    have hle : ‖c₀‖ ≤ cBound := by
      dsimp only [cBound]; rw [dif_pos ⟨c₀, hmem⟩]; exact Finset.le_sup' (fun r => ‖r‖) hmem
    have hpos : 0 ≤ max R₀ cBound + 1 := by linarith [le_max_right R₀ cBound]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos] at hle
    linarith [le_max_right R₀ cBound]
  have hc₀_badPoly : badPoly.eval c₀ ≠ 0 := fun h0 =>
    hc₀_not_badFin (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbad_ne).mpr h0)))
  have hc₀_not_badVals : c₀ ∉ Bad_vals := fun hmem =>
    hc₀_not_badFin (Finset.mem_union_right _ (hfin_badVals.mem_toFinset.mpr hmem))
  -- Get d distinct preimages w_0, ..., w_{d-1} ∈ omegaSet P U of c₀ with deriv f_ell ≠ 0
  obtain ⟨S, hS_card, hS_prop, hS_modΛ⟩ := hR₀ c₀ hc₀_gt_R₀
  have hd_pos : 0 < d := f_ell.poleDeg_pos_of_nonconst hf_nc
  let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card, d])).symm
  let w : Fin d → ℂ := fun i => (eS i).1
  have hw_mem : ∀ i : Fin d, w i ∈ S := fun i => (eS i).2
  have hw_inj : Function.Injective w := fun i j hij => eS.injective (Subtype.ext hij)
  -- The h₀_ell values at w i are pairwise distinct!
  have hh₀_distinct : ∀ i j : Fin d, i ≠ j → h₀_ell.toFun (w i) ≠ h₀_ell.toFun (w j) := by
    intro i j hij heq
    have hi := hS_prop (w i) (hw_mem i)
    have hj := hS_prop (w j) (hw_mem j)
    have hf_i : sectionValue (P.uniformize (fun _ => w i)) U f_sec = c₀ := by
      change evalSec P U f_sec (w i) = c₀
      rw [← (evalFF_apply_eq_evalSec P hU f_sec hi.1).2]; exact hi.2.1
    have hf_j : sectionValue (P.uniformize (fun _ => w j)) U f_sec = c₀ := by
      change evalSec P U f_sec (w j) = c₀
      rw [← (evalFF_apply_eq_evalSec P hU f_sec hj.1).2]; exact hj.2.1
    have hh_eq : sectionValue (P.uniformize (fun _ => w i)) U h₀ =
        sectionValue (P.uniformize (fun _ => w j)) U h₀ := by
      change evalSec P U h₀ (w i) = evalSec P U h₀ (w j)
      rw [← (evalFF_apply_eq_evalSec P hU h₀ hi.1).2, ← (evalFF_apply_eq_evalSec P hU h₀ hj.1).2]
      exact heq
    have huni := (hbad_prop c₀ hc₀_badPoly).1 _ _ hi.1 hj.1 hf_i hf_j hh_eq
    have hdiff : P.uniformize (fun _ => w i - w j) = 1 := by
      have hadd : (fun _ : Fin 1 => w i) = (fun _ : Fin 1 => w j) + (fun _ : Fin 1 => w i - w j) := by ext _; simp
      rw [hadd, P.map_add] at huni
      exact mul_left_cancel (a := P.uniformize (fun _ => w j)) (by simpa [mul_one] using huni)
    rw [P.kernel_iff] at hdiff
    obtain ⟨mv, hmv⟩ := hdiff
    have hlat : w i = w j + latticePt P.periods mv := by
      have h0 := congrArg (fun u => u 0) hmv; rw [← latticePt_eq_periods] at h0; linear_combination -h0
    exact hij (hw_inj (hS_modΛ (w i) (hw_mem i) (w j) (hw_mem j) mv hlat))
  -- Build local inverses loc i near w i for each i : Fin d
  have hsd_w : ∀ i : Fin d, HasStrictDerivAt f_ell.toFun (deriv f_ell.toFun (w i)) (w i) :=
    fun i => (hS_prop (w i) (hw_mem i)).2.2.1.contDiffAt.hasStrictDerivAt one_ne_zero
  let loc : Fin d → ℂ → ℂ := fun i =>
    (hsd_w i).localInverse f_ell.toFun (deriv f_ell.toFun (w i)) (w i) (hS_prop (w i) (hw_mem i)).2.2.2
  have hloc_sd : ∀ i : Fin d, HasStrictDerivAt (loc i) (deriv f_ell.toFun (w i))⁻¹ c₀ := fun i => by
    have h := (hsd_w i).to_localInverse (f' := deriv f_ell.toFun (w i)) (hf' := (hS_prop (w i) (hw_mem i)).2.2.2)
    have hval : f_ell.toFun (w i) = c₀ := (hS_prop (w i) (hw_mem i)).2.1
    exact hval ▸ h
  have hloc_c₀ : ∀ i : Fin d, loc i c₀ = w i := fun i => by
    have h := (hsd_w i).eventually_left_inverse (f' := deriv f_ell.toFun (w i))
      (hf' := (hS_prop (w i) (hw_mem i)).2.2.2)
    have hval : f_ell.toFun (w i) = c₀ := (hS_prop (w i) (hw_mem i)).2.1
    simpa [loc, hval] using h.self_of_nhds
  have hloc_right : ∀ i : Fin d, ∀ᶠ c in nhds c₀, f_ell.toFun (loc i c) = c := fun i => by
    have h := (hsd_w i).eventually_right_inverse (f' := deriv f_ell.toFun (w i))
      (hf' := (hS_prop (w i) (hw_mem i)).2.2.2)
    have hval : f_ell.toFun (w i) = c₀ := (hS_prop (w i) (hw_mem i)).2.1
    exact hval ▸ h
  -- ContinuousOn for loc i0 on a neighborhood of c₀ via toOpenPartialHomeomorph
  let i0 : Fin d := ⟨0, hd_pos⟩
  have hloc0_open : ∃ V₀ : Set ℂ, IsOpen V₀ ∧ c₀ ∈ V₀ ∧ ContinuousOn (loc i0) V₀ := by
    let hfe := (hsd_w i0).hasStrictFDerivAt_equiv (hS_prop (w i0) (hw_mem i0)).2.2.2
    let oph := hfe.toOpenPartialHomeomorph f_ell.toFun
    have hc₀_mem : c₀ ∈ oph.target := by
      have h1 := hfe.image_mem_toOpenPartialHomeomorph_target
      have hval : f_ell.toFun (w i0) = c₀ := (hS_prop (w i0) (hw_mem i0)).2.1
      exact hval ▸ h1
    exact ⟨oph.target, oph.open_target, hc₀_mem, oph.continuousOn_invFun⟩
  obtain ⟨V₀, hV₀_open, hc₀_V₀, hloc0_contV⟩ := hloc0_open
  -- Choose sepRad > 0 separating h₀_ell (w i) pairwise, and ε₁ > 0 around c₀
  have hex_sep : ∃ sepRad > 0, ∀ i j : Fin d, i ≠ j → 2 * sepRad < dist (h₀_ell.toFun (w i)) (h₀_ell.toFun (w j)) := by
    let pairs : Finset (Fin d × Fin d) := (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 ≠ ij.2
    rcases pairs.eq_empty_or_nonempty with hemp | hne_p
    · refine ⟨1, zero_lt_one, fun i j hij => ?_⟩
      exfalso; have : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    · obtain ⟨ij0, hij0_mem, hij0_min⟩ := pairs.exists_min_image
        (fun ij => dist (h₀_ell.toFun (w ij.1)) (h₀_ell.toFun (w ij.2))) hne_p
      have hne0 : ij0.1 ≠ ij0.2 := (Finset.mem_filter.mp hij0_mem).2
      have hpos0 : 0 < dist (h₀_ell.toFun (w ij0.1)) (h₀_ell.toFun (w ij0.2)) :=
        dist_pos.mpr (hh₀_distinct ij0.1 ij0.2 hne0)
      refine ⟨dist (h₀_ell.toFun (w ij0.1)) (h₀_ell.toFun (w ij0.2)) / 3, by positivity, fun i j hij => ?_⟩
      have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
      have hle := hij0_min (i, j) hmem
      linarith
  obtain ⟨sepRad, hη_pos, hη_sep⟩ := hex_sep
  have hev_c : ∀ᶠ c in nhds c₀,
      c ∈ V₀ ∧ badPoly.eval c ≠ 0 ∧
      ∀ i : Fin d, loc i c ∈ omegaSet P U ∧ f_ell.toFun (loc i c) = c ∧
        dist (h₀_ell.toFun (loc i c)) (h₀_ell.toFun (w i)) < sepRad := by
    have h1 : ∀ᶠ c in nhds c₀, c ∈ V₀ := hV₀_open.mem_nhds hc₀_V₀
    have h2 : ∀ᶠ c in nhds c₀, badPoly.eval c ≠ 0 := badPoly.continuous.continuousAt.eventually_ne hc₀_badPoly
    have h3 : ∀ i : Fin d, ∀ᶠ c in nhds c₀,
        loc i c ∈ omegaSet P U ∧ f_ell.toFun (loc i c) = c ∧
          dist (h₀_ell.toFun (loc i c)) (h₀_ell.toFun (w i)) < sepRad := by
      intro i
      have hcont_i : ContinuousAt (loc i) c₀ := (hloc_sd i).hasDerivAt.continuousAt
      have hΩ_ev : ∀ᶠ c in nhds c₀, loc i c ∈ omegaSet P U := by
        have hmem : omegaSet P U ∈ nhds (loc i c₀) := by
          rw [hloc_c₀ i]; exact (omegaSet_isOpen P hU).mem_nhds (hS_prop (w i) (hw_mem i)).1
        exact hcont_i.eventually hmem
      have hh₀_cont : ContinuousAt (fun c => h₀_ell.toFun (loc i c)) c₀ := by
        have hh₀_at : ContinuousAt h₀_ell.toFun (loc i c₀) := by
          rw [hloc_c₀ i]; exact (evalFF_apply_eq_evalSec P hU h₀ (hS_prop (w i) (hw_mem i)).1).1.continuousAt
        exact hh₀_at.comp hcont_i
      have hh₀_ev : ∀ᶠ c in nhds c₀, dist (h₀_ell.toFun (loc i c)) (h₀_ell.toFun (w i)) < sepRad := by
        have hmem : Metric.ball (h₀_ell.toFun (w i)) sepRad ∈ nhds (h₀_ell.toFun (loc i c₀)) := by
          rw [hloc_c₀ i]; exact Metric.ball_mem_nhds _ hη_pos
        filter_upwards [hh₀_cont.eventually hmem] with c hc
        exact Metric.mem_ball.mp hc
      filter_upwards [hΩ_ev, hloc_right i, hh₀_ev] with c ha hb hd
      exact ⟨ha, hb, hd⟩
    filter_upwards [h1, h2, Filter.eventually_all.mpr h3] with c ha hb hd
    exact ⟨ha, hb, hd⟩
  obtain ⟨ε₁, hε₁_pos, hε₁_prop⟩ := Metric.eventually_nhds_iff.mp hev_c
  -- Fiber selection: any y with support ∈ U, f_sec(y) = c ∈ ball c₀ ε₁, h₀(y) ∈ ball (h₀(w i0)) sepRad MUST be P.uniformize (loc i0 c)!
  have hselect : ∀ c ∈ Metric.ball c₀ ε₁, ∀ y : ComplexPoint K A,
      pointSupport y ∈ U → sectionValue y U f_sec = c →
      dist (sectionValue y U h₀) (h₀_ell.toFun (w i0)) < sepRad →
      y = P.uniformize (fun _ => loc i0 c) := by
    intro c hc y hyU hfy hhy
    obtain ⟨_, hbad_c, hall_i⟩ := hε₁_prop (Metric.mem_ball.mp hc)
    obtain ⟨hsep_c, ⟨q, hq_ne, hq_deg, hq_roots⟩⟩ := hbad_prop c hbad_c
    -- The d values h₀_ell.toFun (loc i c) are pairwise distinct roots of q!
    let vals : Fin d → ℂ := fun i => h₀_ell.toFun (loc i c)
    have hvals_inj : Function.Injective vals := by
      intro i j hij
      by_contra hne
      have hi := (hall_i i).2.2
      have hj := (hall_i j).2.2
      have hsep := hη_sep i j hne
      have hdj : dist (vals i) (h₀_ell.toFun (w j)) < sepRad := by rw [hij]; exact hj
      have htri := dist_triangle (h₀_ell.toFun (w i)) (vals i) (h₀_ell.toFun (w j))
      rw [dist_comm (h₀_ell.toFun (w i)) (vals i)] at htri
      linarith
    have hvals_sub : Finset.univ.image vals ⊆ q.roots.toFinset := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have hi := hall_i i
      have hf_i : sectionValue (P.uniformize (fun _ => loc i c)) U f_sec = c := by
        change evalSec P U f_sec (loc i c) = c
        rw [← (evalFF_apply_eq_evalSec P hU f_sec hi.1).2]; exact hi.2.1
      have hh_i : sectionValue (P.uniformize (fun _ => loc i c)) U h₀ = vals i :=
        (evalFF_apply_eq_evalSec P hU h₀ hi.1).2.symm
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, ← hh_i]
      exact hq_roots (P.uniformize (fun _ => loc i c)) hi.1 hf_i
    have hcard_ge : q.roots.toFinset.card ≤ (Finset.univ.image vals).card := by
      rw [Finset.card_image_of_injective _ hvals_inj, Finset.card_fin]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans hq_deg)
    have heq_sets : Finset.univ.image vals = q.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hvals_sub hcard_ge
    have hy_root : sectionValue y U h₀ ∈ q.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (hq_roots y hyU hfy))
    rw [← heq_sets, Finset.mem_image] at hy_root
    obtain ⟨j, _, hj_eq⟩ := hy_root
    have hj0 : j = i0 := by
      by_contra hne
      have hj_dist := (hall_i j).2.2
      have hsep := hη_sep j i0 hne
      have hdi0 : dist (vals j) (h₀_ell.toFun (w i0)) < sepRad := by rw [hj_eq]; exact hhy
      have htri := dist_triangle (h₀_ell.toFun (w j)) (vals j) (h₀_ell.toFun (w i0))
      rw [dist_comm (h₀_ell.toFun (w j)) (vals j)] at htri
      linarith
    subst hj0
    have hi0 := hall_i i0
    have hf_0 : sectionValue (P.uniformize (fun _ => loc i0 c)) U f_sec = c := by
      change evalSec P U f_sec (loc i0 c) = c
      rw [← (evalFF_apply_eq_evalSec P hU f_sec hi0.1).2]; exact hi0.2.1
    have hh_0 : sectionValue (P.uniformize (fun _ => loc i0 c)) U h₀ = sectionValue y U h₀ := by
      change evalSec P U h₀ (loc i0 c) = sectionValue y U h₀
      rw [← (evalFF_apply_eq_evalSec P hU h₀ hi0.1).2]; exact hj_eq
    exact hsep_c y (P.uniformize (fun _ => loc i0 c)) hyU hi0.1 hfy hf_0 hh_0.symm
  -- Pick z₀ ∈ fundParaHalf with φ_σ (P.uniformize z₀) = P.uniformize (w i0); automatically z₀ ∈ G_good!
  obtain ⟨x₀, hx₀⟩ := hφ_σ_surj (P.uniformize (fun _ => w i0))
  obtain ⟨vx₀, hvx₀⟩ := P.surjective x₀
  obtain ⟨z₀, hz₀_fund, mz₀, hmz₀⟩ := exists_fundParaHalf_rep P.periods (vx₀ 0)
  have hz₀_uni : P.uniformize (fun _ => z₀) = x₀ := by
    have hveq : (fun _ : Fin 1 => vx₀ 0) = vx₀ := by ext i; fin_cases i; rfl
    rw [← hvx₀, ← hveq, hmz₀, uniformize_add_latticePt]
  have hz₀_φ : φ_σ (P.uniformize (fun _ => z₀)) = P.uniformize (fun _ => w i0) := by
    rw [hz₀_uni, hx₀]
  have hz₀_good : z₀ ∈ G_good := by
    by_contra hnot
    apply hc₀_not_badVals
    refine ⟨z₀, ⟨hz₀_fund, hnot⟩, ?_⟩
    dsimp only
    rw [hz₀_φ]
    have hi0 := hS_prop (w i0) (hw_mem i0)
    change evalSec P U f_sec (w i0) = c₀
    rw [← (evalFF_apply_eq_evalSec P hU f_sec hi0.1).2]; exact hi0.2.1
  have hz₀_eval := hgood_eval z₀ hz₀_good
  have hz₀_φU : pointSupport (φ_σ (P.uniformize (fun _ => z₀))) ∈ U := by
    rw [hz₀_φ]; exact (hS_prop (w i0) (hw_mem i0)).1
  have hFσ_z₀ : F_σ.toFun z₀ = c₀ := by
    rw [← (hz₀_eval.2.2 hz₀_φU).1, hz₀_φ]
    have hi0 := hS_prop (w i0) (hw_mem i0)
    change evalSec P U f_sec (w i0) = c₀
    rw [← (evalFF_apply_eq_evalSec P hU f_sec hi0.1).2]; exact hi0.2.1
  have hHσ_z₀ : H_σ.toFun z₀ = h₀_ell.toFun (w i0) := by
    rw [← (hz₀_eval.2.2 hz₀_φU).2, hz₀_φ]
    have hi0 := hS_prop (w i0) (hw_mem i0)
    exact (evalFF_apply_eq_evalSec P hU h₀ hi0.1).2.symm
  -- Also φ_σ⁻¹({x | pointSupport x ∉ U}) is finite, so pointSupport (φ_σ (P.uniformize z)) ∈ U near z₀!
  have hBadU_fin : {x : ComplexPoint K A | pointSupport x ∉ U}.Finite := by
    have hfin := finite_fundParaHalf_compl_of_open_nhdsNE P.periods (omegaSet_isOpen P hU)
      (omegaSet_mem_nhdsNE P U)
    refine (hfin.image (fun z => P.uniformize (fun _ => z))).subset ?_
    intro x hx
    obtain ⟨v, rfl⟩ := P.surjective x
    obtain ⟨z, hz_f, m, hm⟩ := exists_fundParaHalf_rep P.periods (v 0)
    have hveq : P.uniformize v = P.uniformize (fun _ => z) := by
      have : v = fun _ => v 0 := by ext i; fin_cases i; rfl
      rw [this, hm, uniformize_add_latticePt]
    refine ⟨z, ⟨hz_f, ?_⟩, hveq.symm⟩
    intro hzU; apply hx; change pointSupport (P.uniformize v) ∈ U; rwa [hveq]
  have hpreBad_fin : {x : ComplexPoint K A | pointSupport (φ_σ x) ∉ U}.Finite := by
    have hfiber_fin : ∀ y : ComplexPoint K A, {x : ComplexPoint K A | φ_σ x = y}.Finite := by
      intro y
      obtain ⟨x_y, hx_y⟩ := hφ_σ_surj y
      refine (hker_fin.image (fun k => x_y * k)).subset ?_
      intro x hx
      refine ⟨x_y⁻¹ * x, ?_, by simp [mul_assoc]⟩
      change φ_σ (x_y⁻¹ * x) = 1
      have hinv : φ_σ x_y⁻¹ = (φ_σ x_y)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← hφ_σ_mul, inv_mul_cancel, hφ_σ_one])
      rw [hφ_σ_mul, hinv, hx_y, hx, inv_mul_cancel]
    have hsub : {x : ComplexPoint K A | pointSupport (φ_σ x) ∉ U} ⊆
        ⋃ y ∈ {y : ComplexPoint K A | pointSupport y ∉ U}, {x : ComplexPoint K A | φ_σ x = y} :=
      fun x hx => Set.mem_biUnion hx rfl
    exact (hBadU_fin.biUnion fun y _ => hfiber_fin y).subset hsub
  have hφ_inU_nhds : ∀ᶠ z in nhds z₀, pointSupport (φ_σ (P.uniformize (fun _ => z))) ∈ U := by
    -- Pick radius around z₀ excluding all finitely many preimages in fundParaHalf + nearby translates
    let badPts : Set (ComplexPoint K A) := {x | pointSupport (φ_σ x) ∉ U}
    have hz₀_not_bad : P.uniformize (fun _ => z₀) ∉ badPts := fun h => h hz₀_φU
    -- Each x ∈ badPts is P.uniformize (fun _ => u_x), and z₀ - u_x ∉ Λ, so Metric.ball z₀ r_x misses u_x + Λ!
    let toFin1 : ℂ ≃ₗ[ℝ] (Fin 1 → ℂ) :=
      { toFun := fun z _ => z, invFun := fun v => v 0, left_inv := fun _ => rfl,
        right_inv := fun v => by ext i; fin_cases i; rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let pinv : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) := toFin1.trans P.periods.symm
    have hpinv_lat : ∀ m : Fin 2 → ℤ, pinv (latticePt P.periods m) = fun i => (m i : ℝ) := by
      intro m; change P.periods.symm (fun _ => latticePt P.periods m) = _
      have : (fun _ : Fin 1 => latticePt P.periods m) = P.periods (fun i => (m i : ℝ)) := by
        ext i; fin_cases i; exact latticePt_eq_periods P.periods m
      rw [this, P.periods.symm_apply_apply]
    have hpinv_cont : Continuous pinv := LinearMap.continuous_of_finiteDimensional pinv.toLinearMap
    have hmiss_one : ∀ x : ComplexPoint K A, x ≠ P.uniformize (fun _ => z₀) →
        ∀ᶠ z in nhds z₀, P.uniformize (fun _ => z) ≠ x := by
      intro x hx_ne
      obtain ⟨vx, rfl⟩ := P.surjective x
      have hveq : (fun _ : Fin 1 => vx 0) = vx := by ext i; fin_cases i; rfl
      have hnot_lat : ∀ m : Fin 2 → ℤ, z₀ - vx 0 ≠ latticePt P.periods m := by
        intro m heq
        apply hx_ne
        have hz_eq : z₀ = vx 0 + latticePt P.periods m := by linear_combination heq
        rw [hz_eq, uniformize_add_latticePt, hveq]
      -- Find index i where pinv (z₀ - vx 0) i ∉ ℤ!
      have hex_i : ∃ i : Fin 2, ∀ k : ℤ, pinv (z₀ - vx 0) i ≠ (k : ℝ) := by
        by_contra hall
        push Not at hall
        choose m hm using hall
        apply hnot_lat m
        apply pinv.injective
        rw [hpinv_lat]; ext i; exact hm i
      obtain ⟨i, hi⟩ := hex_i
      let v₀ : ℝ := pinv (z₀ - vx 0) i
      let k₀ : ℤ := ⌊v₀⌋
      have hlt1 : (k₀ : ℝ) < v₀ := lt_of_le_of_ne (Int.floor_le v₀) (Ne.symm (hi k₀))
      have hlt2 : v₀ < (k₀ : ℝ) + 1 := Int.lt_floor_add_one v₀
      let I_open : Set ℝ := Set.Ioo (k₀ : ℝ) ((k₀ : ℝ) + 1)
      have hcont_i : Continuous (fun z : ℂ => pinv (z - vx 0) i) :=
        (continuous_apply i).comp (hpinv_cont.comp (continuous_id.sub continuous_const))
      have hmem : ∀ᶠ z in nhds z₀, pinv (z - vx 0) i ∈ I_open :=
        hcont_i.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨hlt1, hlt2⟩)
      filter_upwards [hmem] with z ⟨hz1, hz2⟩ heq
      have hdiff : P.uniformize (fun _ => z - vx 0) = 1 := by
        have hadd : (fun _ : Fin 1 => z) = (fun _ : Fin 1 => vx 0) + (fun _ : Fin 1 => z - vx 0) := by ext _; simp
        rw [hadd, P.map_add, hveq] at heq
        exact mul_left_cancel (a := P.uniformize vx) (by simpa [mul_one] using heq)
      rw [P.kernel_iff] at hdiff
      obtain ⟨m, hm⟩ := hdiff
      have hm_eq : pinv (z - vx 0) i = (m i : ℝ) := by
        have h0 := congrArg (fun u => u 0) hm
        rw [← latticePt_eq_periods] at h0
        have := congrArg (fun c => pinv c i) h0
        rw [hpinv_lat] at this
        exact this.symm
      rw [hm_eq] at hz1 hz2
      have h1 : k₀ < m i := by exact_mod_cast hz1
      have h2 : m i < k₀ + 1 := by exact_mod_cast hz2
      omega
    have hall_miss : ∀ᶠ z in nhds z₀, ∀ x ∈ hpreBad_fin.toFinset, P.uniformize (fun _ => z) ≠ x := by
      rw [Filter.eventually_all_finset]
      intro x hx
      have hx_ne : x ≠ P.uniformize (fun _ => z₀) := fun heq =>
        hz₀_not_bad (heq ▸ hpreBad_fin.mem_toFinset.mp hx)
      exact hmiss_one x hx_ne
    filter_upwards [hall_miss] with z hz
    by_contra hnot
    exact hz (P.uniformize (fun _ => z)) (hpreBad_fin.mem_toFinset.mpr hnot) rfl
  -- Combine all neighborhood conditions around z₀ into Metric.ball z₀ r!
  have hev_z₀ : ∀ᶠ z in nhds z₀,
      z ∈ G_good ∧ pointSupport (φ_σ (P.uniformize (fun _ => z))) ∈ U ∧
      F_σ.toFun z ∈ Metric.ball c₀ ε₁ ∧
      dist (H_σ.toFun z) (h₀_ell.toFun (w i0)) < sepRad := by
    have hF_ball : ∀ᶠ z in nhds z₀, F_σ.toFun z ∈ Metric.ball c₀ ε₁ := by
      have : Metric.ball c₀ ε₁ ∈ nhds (F_σ.toFun z₀) := by rw [hFσ_z₀]; exact Metric.ball_mem_nhds c₀ hε₁_pos
      exact hz₀_eval.1.continuousAt.eventually this
    have hH_ball : ∀ᶠ z in nhds z₀, dist (H_σ.toFun z) (h₀_ell.toFun (w i0)) < sepRad := by
      have : Metric.ball (h₀_ell.toFun (w i0)) sepRad ∈ nhds (H_σ.toFun z₀) := by
        rw [hHσ_z₀]; exact Metric.ball_mem_nhds _ hη_pos
      filter_upwards [hz₀_eval.2.1.continuousAt.eventually this] with z hz
      exact Metric.mem_ball.mp hz
    filter_upwards [hG_open.mem_nhds hz₀_good, hφ_inU_nhds, hF_ball, hH_ball] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r, hr_pos, hr_prop⟩ := Metric.eventually_nhds_iff.mp hev_z₀
  -- Apply local_linear_of_local_hom with loc_map z = loc i0 (F_σ.toFun z)!
  let loc_map : ℂ → ℂ := fun z => loc i0 (F_σ.toFun z)
  have hloc_map_cont : ContinuousOn loc_map (Metric.ball z₀ r) := by
    have hF_cont : ContinuousOn F_σ.toFun (Metric.ball z₀ r) := fun z hz =>
      (hgood_eval z (hr_prop (Metric.mem_ball.mp hz)).1).1.continuousAt.continuousWithinAt
    refine hloc0_contV.comp hF_cont fun z hz => ?_
    exact (hε₁_prop (Metric.mem_ball.mp (hr_prop (Metric.mem_ball.mp hz)).2.2.1)).1
  have hloc_map_diff : DifferentiableAt ℂ loc_map z₀ := by
    have h1 : DifferentiableAt ℂ (loc i0) (F_σ.toFun z₀) := by
      rw [hFσ_z₀]; exact (hloc_sd i0).hasDerivAt.differentiableAt
    exact h1.comp z₀ hz₀_eval.1.differentiableAt
  have hloc_map_eq : ∀ z ∈ Metric.ball z₀ r,
      φ_σ (P.uniformize (fun _ => z)) = P.uniformize (fun _ => loc_map z) := by
    intro z hz
    obtain ⟨hzG, hφU, hFball, hHdist⟩ := hr_prop (Metric.mem_ball.mp hz)
    have hev := (hgood_eval z hzG).2.2 hφU
    exact hselect (F_σ.toFun z) hFball (φ_σ (P.uniformize (fun _ => z))) hφU hev.1 (by rwa [hev.2])
  let β : ℂ := deriv loc_map z₀
  have hφ_σ_lin : ∀ z : ℂ, φ_σ (P.uniformize (fun _ => z)) = P.uniformize (fun _ => β * z) :=
    local_linear_of_local_hom P φ_σ hφ_σ_mul hφ_σ_one hr_pos hloc_map_cont hloc_map_diff hloc_map_eq
  -- Verify β ≠ 0, β * Λ ⊆ Λ, D_exp * β⁻¹ * Λ ⊆ Λ, and pullbacks equal F_σ, H_σ!
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    -- If β = 0 then φ_σ is identically 1, contradicting surjectivity since P.uniformize is nonconstant!
    obtain ⟨f_nc_sec, hf_nc_sec⟩ := exists_nonconst_section P hU
    have h1_all : ∀ x : ComplexPoint K A, x = 1 := by
      intro x
      obtain ⟨y, rfl⟩ := hφ_σ_surj x
      obtain ⟨v, rfl⟩ := P.surjective y
      have hveq : v = fun _ => v 0 := by ext i; fin_cases i; rfl
      rw [hveq, hφ_σ_lin, hβ0, zero_mul]
      exact P.map_zero
    have hconst : evalFF P (A.left.germToFunctionField U f_nc_sec) = EllipticFn.const (sectionValue 1 U f_nc_sec) := by
      apply EllipticFn.ext_codiscrete
      rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
      intro z _; simp only [Set.compl_univ, Set.union_empty]
      filter_upwards [omegaSet_mem_nhdsNE P U z] with y hyU
      rw [(evalFF_apply_eq_evalSec P hU f_nc_sec hyU).2]
      simp only [evalSec, h1_all (P.uniformize (fun _ => y))]; rfl
    exact hf_nc_sec _ hconst
  have hβ_lat : ∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, β * latticePt P.periods m = latticePt P.periods m' := by
    intro m
    have h1 : P.uniformize (fun _ => β * latticePt P.periods m) = 1 := by
      rw [← hφ_σ_lin]
      have hlat : P.uniformize (fun _ => latticePt P.periods m) = 1 := by
        rw [P.kernel_iff]; refine ⟨m, ?_⟩; ext a; fin_cases a; exact (latticePt_eq_periods P.periods m).symm
      rw [hlat, hφ_σ_one]
    rw [P.kernel_iff] at h1
    obtain ⟨m', hm'⟩ := h1
    exact ⟨m', by have := congrArg (fun u => u 0) hm'; rw [← latticePt_eq_periods] at this; exact this.symm⟩
  have hβ_inv_lat : ∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ,
      (D_exp : ℂ) * β⁻¹ * latticePt P.periods m = latticePt P.periods m' := by
    intro m
    let z : ℂ := β⁻¹ * latticePt P.periods m
    have hker_z : φ_σ (P.uniformize (fun _ => z)) = 1 := by
      rw [hφ_σ_lin]
      have hmul : β * z = latticePt P.periods m := mul_inv_cancel_left₀ hβ_ne _
      rw [hmul, P.kernel_iff]
      refine ⟨m, ?_⟩; ext a; fin_cases a; exact (latticePt_eq_periods P.periods m).symm
    have hpow := hφ_σ_ker_pow _ hker_z
    rw [← uniformize_npow, P.kernel_iff] at hpow
    obtain ⟨m', hm'⟩ := hpow
    refine ⟨m', ?_⟩
    have h0 := congrArg (fun u => u 0) hm'
    rw [← latticePt_eq_periods] at h0
    dsimp only [z] at h0
    linear_combination -h0
  -- Identify pullbacks with F_σ and H_σ on codiscrete set!
  have hpull_f : f_ell.pullback β hβ_ne hβ_lat = F_σ := by
    apply EllipticFn.ext_codiscrete
    rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro z₁ _
    simp only [Set.compl_univ, Set.union_empty]
    have hβ_mem : ∀ᶠ z in nhdsWithin z₁ {z₁}ᶜ, β * z ∈ omegaSet P U := by
      have hcont : Filter.Tendsto (fun z : ℂ => β * z) (nhdsWithin z₁ {z₁}ᶜ) (nhdsWithin (β * z₁) {β * z₁}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z hz heq
        exact hz (mul_left_cancel₀ hβ_ne heq)
      exact hcont.eventually (omegaSet_mem_nhdsNE P U (β * z₁))
    filter_upwards [hG_ne z₁, hβ_mem] with z hzG hβzU
    have hφU : pointSupport (φ_σ (P.uniformize (fun _ => z))) ∈ U := by
      rw [hφ_σ_lin]; exact hβzU
    have hfβ_ana := evalFF_apply_eq_evalSec P hU f_sec hβzU
    rw [(f_ell.pullback_eq_of_analyticAt β hβ_ne hβ_lat hfβ_ana.1).2, hfβ_ana.2]
    change sectionValue (P.uniformize (fun _ => β * z)) U f_sec = F_σ.toFun z
    rw [← hφ_σ_lin]
    exact (hgood_eval z hzG).2.2 hφU |>.1
  have hpull_h : h₀_ell.pullback β hβ_ne hβ_lat = H_σ := by
    apply EllipticFn.ext_codiscrete
    rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro z₁ _
    simp only [Set.compl_univ, Set.union_empty]
    have hβ_mem : ∀ᶠ z in nhdsWithin z₁ {z₁}ᶜ, β * z ∈ omegaSet P U := by
      have hcont : Filter.Tendsto (fun z : ℂ => β * z) (nhdsWithin z₁ {z₁}ᶜ) (nhdsWithin (β * z₁) {β * z₁}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z hz heq
        exact hz (mul_left_cancel₀ hβ_ne heq)
      exact hcont.eventually (omegaSet_mem_nhdsNE P U (β * z₁))
    filter_upwards [hG_ne z₁, hβ_mem] with z hzG hβzU
    have hφU : pointSupport (φ_σ (P.uniformize (fun _ => z))) ∈ U := by
      rw [hφ_σ_lin]; exact hβzU
    have hhβ_ana := evalFF_apply_eq_evalSec P hU h₀ hβzU
    rw [(h₀_ell.pullback_eq_of_analyticAt β hβ_ne hβ_lat hhβ_ana.1).2, hhβ_ana.2]
    change sectionValue (P.uniformize (fun _ => β * z)) U h₀ = H_σ.toFun z
    rw [← hφ_σ_lin]
    exact (hgood_eval z hzG).2.2 hφU |>.2
  exact ⟨β, hβ_ne, hβ_lat, hβ_inv_lat, hφ_σ_lin, hpull_f, hpull_h⟩

private def divPtInt {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (ℓ m : ℕ) (v : Fin 2 → ℤ) : ComplexPoint K A :=
  P.uniformize (fun _ => latticePt P.periods v / (ℓ : ℂ) ^ m)

private lemma divPtInt_eq_divisionPoint {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (ℓ m : ℕ) (a : Fin 2 → ℕ) :
    divisionPoint P.periods P.uniformize ℓ m a = divPtInt P ℓ m (fun i => (a i : ℤ)) := by
  unfold divisionPoint divPtInt
  congr 1; ext j; fin_cases j
  change P.periods (fun i => (a i : ℝ)) 0 / (ℓ : ℂ) ^ m =
    latticePt P.periods (fun i => (a i : ℤ)) / (ℓ : ℂ) ^ m
  rw [latticePt_eq_periods]
  simp

private lemma divPtInt_add {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (ℓ m : ℕ) (v w : Fin 2 → ℤ) :
    divPtInt P ℓ m (v + w) = divPtInt P ℓ m v * divPtInt P ℓ m w := by
  unfold divPtInt
  rw [← P.map_add]
  congr 1; ext j
  simp [latticePt_add, add_div]

private lemma divPtInt_smul {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (ℓ m : ℕ) (k : ℤ) (v : Fin 2 → ℤ) :
    divPtInt P ℓ m (k • v) = (divPtInt P ℓ m v) ^ k := by
  unfold divPtInt
  rw [← uniformize_zpow]
  congr 1; ext j
  have hlat : latticePt P.periods (k • v) = (k : ℂ) * latticePt P.periods v := by
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring
  rw [hlat, mul_div_assoc]

private lemma divPtInt_eq_iff_zmod {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (ℓ m : ℕ) (hℓ : 0 < ℓ) (v w : Fin 2 → ℤ) :
    divPtInt P ℓ m v = divPtInt P ℓ m w ↔
      ∀ i : Fin 2, (v i : ZMod (ℓ ^ m)) = (w i : ZMod (ℓ ^ m)) := by
  have hℓm_ne : ((ℓ : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hℓ.ne')
  have hsub : divPtInt P ℓ m v = divPtInt P ℓ m w ↔ divPtInt P ℓ m (v - w) = 1 := by
    constructor
    · intro h
      have hv : v = w + (v - w) := by ext i; simp
      rw [hv, divPtInt_add] at h
      exact mul_left_cancel (a := divPtInt P ℓ m w) (by simpa [mul_one] using h)
    · intro h
      have hv : v = w + (v - w) := by ext i; simp
      rw [hv, divPtInt_add, h, mul_one]
  rw [hsub]
  unfold divPtInt
  rw [P.kernel_iff]
  constructor
  · rintro ⟨r, hr⟩ i
    have h0 := congrArg (fun u => u 0) hr
    rw [← latticePt_eq_periods] at h0
    have hmul : latticePt P.periods (v - w) = latticePt P.periods (fun j => ((ℓ : ℤ) ^ m) * r j) := by
      have h1 : latticePt P.periods (v - w) = ((ℓ : ℂ) ^ m) * latticePt P.periods r :=
        ((div_eq_iff hℓm_ne).mp h0.symm).trans (mul_comm _ _)
      rw [h1]
      simp only [latticePt, Int.cast_mul, Int.cast_pow, Int.cast_natCast]; ring
    have hper : P.periods (fun j => ((v j - w j : ℤ) : ℝ)) =
        P.periods (fun j => ((((ℓ : ℤ) ^ m) * r j : ℤ) : ℝ)) := by
      ext a; fin_cases a
      change P.periods (fun j => ((v j - w j : ℤ) : ℝ)) 0 =
        P.periods (fun j => ((((ℓ : ℤ) ^ m) * r j : ℤ) : ℝ)) 0
      rw [← latticePt_eq_periods, ← latticePt_eq_periods]
      exact hmul
    have hcoord := congrArg (fun u => u i) (P.periods.injective hper)
    have hint : v i - w i = ((ℓ ^ m : ℕ) : ℤ) * r i := by
      have hcast : ((v i - w i : ℤ) : ℝ) = ((((ℓ ^ m : ℕ) : ℤ) * r i : ℤ) : ℝ) := by
        simpa using hcoord
      exact Int.cast_injective hcast
    have hz : ((v i - w i : ℤ) : ZMod (ℓ ^ m)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (v i - w i) (ℓ ^ m)).mpr ⟨r i, hint⟩
    rw [Int.cast_sub] at hz
    exact sub_eq_zero.mp hz
  · intro hz
    have hdvd : ∀ i : Fin 2, ((ℓ ^ m : ℕ) : ℤ) ∣ (v i - w i) := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd (v i - w i) (ℓ ^ m)).mp (by rw [Int.cast_sub, hz i, sub_self])
    choose r hr using hdvd
    refine ⟨r, ?_⟩
    ext a; fin_cases a
    change P.periods (fun i => (r i : ℝ)) 0 = latticePt P.periods (v - w) / (ℓ : ℂ) ^ m
    rw [← latticePt_eq_periods]
    apply eq_div_of_mul_eq hℓm_ne
    have hvw : ∀ i : Fin 2, ((v - w) i : ℂ) = (ℓ : ℂ) ^ m * (r i : ℂ) := fun i => by
      rw [Pi.sub_apply, hr i]; push_cast; rfl
    simp only [latticePt, hvw]
    ring

private lemma padic_commute_of_cm_commute {K : Type} [Field K] [Algebra K ℂ]
    {A : Over (Spec (.of K))} [GrpObj A]
    (P : PeriodPresentation K A 1) (ℓ : ℕ) [Fact ℓ.Prime]
    (α : ℂ) (NJ_int : Matrix (Fin 2) (Fin 2) ℤ)
    (hα_mat : ∀ v : Fin 2 → ℤ, α * latticePt P.periods v = latticePt P.periods (NJ_int.mulVec v))
    (φ_CM : ComplexPoint K A → ComplexPoint K A)
    (hφ_def : ∀ z : ℂ, φ_CM (P.uniformize (fun _ => z)) = P.uniformize (fun _ => α * z))
    (σ : ℂ ≃ₐ[K] ℂ)
    (hcomm : ∀ x : ComplexPoint K A, actOnPoint σ (φ_CM x) = φ_CM (actOnPoint σ x))
    (M_Z : Matrix.GeneralLinearGroup (Fin (2 * 1)) ℤ_[ℓ])
    (hdesc : describesTorsionAction P.periods P.uniformize (actOnPoint σ) ℓ M_Z) :
    M_Z.val * NJ_int.map (Int.cast : ℤ → ℤ_[ℓ]) =
      NJ_int.map (Int.cast : ℤ → ℤ_[ℓ]) * M_Z.val := by
  have hℓ_pos : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  haveI : ∀ m : ℕ, NeZero (ℓ ^ m) := fun m => ⟨pow_ne_zero m hℓ_pos.ne'⟩
  have hact_zpow : ∀ (k : ℤ) (x : ComplexPoint K A), actOnPoint σ (x ^ k) = (actOnPoint σ x) ^ k := by
    intro k x
    cases k with
    | ofNat n =>
      induction n with
      | zero => simpa using actOnPoint_one σ
      | succ n ih =>
        simp only [Int.ofNat_eq_coe, zpow_natCast] at ih ⊢
        rw [pow_succ, pow_succ, actOnPoint_mul, ih]
    | negSucc n =>
      simp only [zpow_negSucc, actOnPoint_inv]
      congr 1
      induction n + 1 with
      | zero => simpa using actOnPoint_one σ
      | succ k ih => rw [pow_succ, pow_succ, actOnPoint_mul, ih]
  ext i j
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  let M_int : Matrix (Fin 2) (Fin 2) ℤ := fun r c => ((PadicInt.toZModPow m (M_Z.val r c)).val : ℤ)
  have hact_div : ∀ v : Fin 2 → ℤ,
      actOnPoint σ (divPtInt P ℓ m v) = divPtInt P ℓ m (M_int.mulVec v) := by
    intro v
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      ext r; fin_cases r <;> simp
    have hbasis : ∀ c : Fin 2, actOnPoint σ (divPtInt P ℓ m (Pi.single c 1)) =
        divPtInt P ℓ m (fun r => M_int r c) := by
      intro c
      have hd := hdesc m c
      rw [divPtInt_eq_divisionPoint, divPtInt_eq_divisionPoint] at hd
      have hsing : (fun r : Fin 2 => ((Pi.single c 1 : Fin 2 → ℕ) r : ℤ)) = Pi.single c 1 := by
        ext r; by_cases hr : r = c <;> simp [hr]
      rw [hsing] at hd
      exact hd
    conv_lhs => rw [hv]
    rw [divPtInt_add, divPtInt_smul, divPtInt_smul, actOnPoint_mul, hact_zpow, hact_zpow,
      hbasis 0, hbasis 1, ← divPtInt_smul, ← divPtInt_smul, ← divPtInt_add]
    congr 1; ext r
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hφ_div : ∀ v : Fin 2 → ℤ, φ_CM (divPtInt P ℓ m v) = divPtInt P ℓ m (NJ_int.mulVec v) := by
    intro v
    unfold divPtInt
    rw [hφ_def, ← mul_div_assoc, hα_mat v]
  have hcomm_j := hcomm (divPtInt P ℓ m (Pi.single j 1))
  rw [hφ_div, hact_div, hact_div, hφ_div] at hcomm_j
  have hzmod := (divPtInt_eq_iff_zmod P ℓ m hℓ_pos _ _).mp hcomm_j i
  have hLHS_vec : (M_int.mulVec (NJ_int.mulVec (Pi.single j 1))) i = (M_int * NJ_int) i j := by
    rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases j <;> simp
  have hRHS_vec : (NJ_int.mulVec (M_int.mulVec (Pi.single j 1))) i = (NJ_int * M_int) i j := by
    rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases j <;> simp
  rw [hLHS_vec, hRHS_vec] at hzmod
  have hM_cast : ∀ r c : Fin 2, (M_int r c : ZMod (ℓ ^ m)) = PadicInt.toZModPow m (M_Z.val r c) := by
    intro r c; simp only [M_int, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hJ_cast : ∀ r c : Fin 2, (NJ_int r c : ZMod (ℓ ^ m)) =
      PadicInt.toZModPow m ((NJ_int.map (Int.cast : ℤ → ℤ_[ℓ])) r c) := by
    intro r c; simp only [Matrix.map_apply, map_intCast]
  simp only [Matrix.mul_apply, map_sum, map_mul, Int.cast_sum, Int.cast_mul, hM_cast, hJ_cast] at hzmod ⊢
  exact hzmod

set_option maxHeartbeats 600000 in
private lemma cm_isMTPoint
    (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1)
    (hCM : (∃ qt : ℚ, (qt : ℝ) = periodT P.periods) ∧
      (∃ qd : ℚ, (qd : ℝ) = periodD P.periods))
    (M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]))
    (hM : inPotentialClosure ℓ (2 * 1)
      (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M) :
    isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M := by
  classical
  obtain ⟨⟨qt, hqt⟩, ⟨qd, hqd⟩⟩ := hCM
  let N : ℕ := qt.den * qd.den
  have hN_pos : 0 < N := Nat.mul_pos qt.pos qd.pos
  let Nt : ℤ := qt.num * (qd.den : ℤ)
  let Nd : ℤ := qd.num * (qt.den : ℤ)
  have hNt_eq : (Nt : ℝ) = (N : ℝ) * periodT P.periods := by
    rw [← hqt]
    have hqt_mul : (qt.num : ℝ) = (qt : ℝ) * (qt.den : ℝ) := by
      have h1 : (qt : ℚ) * (qt.den : ℚ) = (qt.num : ℚ) := Rat.mul_den_eq_num qt
      exact_mod_cast h1.symm
    dsimp only [Nt, N]; push_cast; rw [hqt_mul]; ring
  have hNd_eq : (Nd : ℝ) = (N : ℝ) * periodD P.periods := by
    rw [← hqd]
    have hqd_mul : (qd.num : ℝ) = (qd : ℝ) * (qd.den : ℝ) := by
      have h1 : (qd : ℚ) * (qd.den : ℚ) = (qd.num : ℚ) := Rat.mul_den_eq_num qd
      exact_mod_cast h1.symm
    dsimp only [Nd, N]; push_cast; rw [hqd_mul]; ring
  have hNd_pos : 0 < Nd := by
    have hreal : (0 : ℝ) < (Nd : ℝ) := by
      rw [hNd_eq]; exact mul_pos (Nat.cast_pos.mpr hN_pos) (periodD_pos P.periods)
    exact_mod_cast hreal
  let D_exp : ℕ := N * Nd.toNat
  have hD_exp_pos : 0 < D_exp := Nat.mul_pos hN_pos (Int.pos_iff_toNat_pos.mp hNd_pos)
  have hD_exp_int : (D_exp : ℤ) = (N : ℤ) * Nd := by
    dsimp only [D_exp]; push_cast; rw [Int.toNat_of_nonneg hNd_pos.le]
  let τ : ℂ := periodTau P.periods
  let α : ℂ := (N : ℂ) * τ
  have hα_ne : α ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr hN_pos.ne') ?_
    intro hτ0; apply periodTau_im_ne_zero P.periods; simp [τ, hτ0]
  let NJ_int : Matrix (Fin 2) (Fin 2) ℤ := !![0, -Nd; (N : ℤ), Nt]
  have hα_mat : ∀ v : Fin 2 → ℤ, α * latticePt P.periods v = latticePt P.periods (NJ_int.mulVec v) := by
    intro v
    have h1 : period1 P.periods = τ * period0 P.periods :=
      (div_mul_cancel₀ _ (period0_ne_zero P.periods)).symm
    have hsq : τ ^ 2 = (periodT P.periods : ℂ) * τ - (periodD P.periods : ℂ) := by
      have := periodTau_sq P.periods; linear_combination this
    have hNt_C : (Nt : ℂ) = (N : ℂ) * (periodT P.periods : ℂ) := by exact_mod_cast hNt_eq
    have hNd_C : (Nd : ℂ) = (N : ℂ) * (periodD P.periods : ℂ) := by exact_mod_cast hNd_eq
    simp only [latticePt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, NJ_int,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero,
      Int.cast_natCast, zero_mul, zero_add]
    rw [h1, hNt_C, hNd_C]
    dsimp only [α]
    linear_combination (v 1 : ℂ) * (N : ℂ) * period0 P.periods * hsq
  have hα_lat : ∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, α * latticePt P.periods m = latticePt P.periods m' :=
    fun m => ⟨NJ_int.mulVec m, hα_mat m⟩
  -- Define φ_CM : ComplexPoint K A → ComplexPoint K A
  have hφ_CM_well : ∀ z₁ z₂ : ℂ, P.uniformize (fun _ => z₁) = P.uniformize (fun _ => z₂) →
      P.uniformize (fun _ => α * z₁) = P.uniformize (fun _ => α * z₂) := by
    intro z₁ z₂ heq
    have hdiff : P.uniformize (fun _ => z₁ - z₂) = 1 := by
      have hadd : (fun _ : Fin 1 => z₁) = (fun _ : Fin 1 => z₂) + (fun _ : Fin 1 => z₁ - z₂) := by ext _; simp
      rw [hadd, P.map_add] at heq
      exact mul_left_cancel (a := P.uniformize (fun _ => z₂)) (by simpa [mul_one] using heq)
    rw [P.kernel_iff] at hdiff
    obtain ⟨m, hm⟩ := hdiff
    have hz_eq : z₁ = z₂ + latticePt P.periods m := by
      have h0 := congrArg (fun u => u 0) hm; rw [← latticePt_eq_periods] at h0; linear_combination -h0
    obtain ⟨m', hm'⟩ := hα_lat m
    rw [hz_eq, mul_add, hm', uniformize_add_latticePt]
  let φ_CM : ComplexPoint K A → ComplexPoint K A := fun x =>
    P.uniformize (fun _ => α * (P.surjective x).choose 0)
  have hφ_def : ∀ z : ℂ, φ_CM (P.uniformize (fun _ => z)) = P.uniformize (fun _ => α * z) := by
    intro z
    dsimp only [φ_CM]
    apply hφ_CM_well
    have hch := (P.surjective (P.uniformize (fun _ => z))).choose_spec
    have hveq : (fun _ : Fin 1 => (P.surjective (P.uniformize (fun _ => z))).choose 0) =
        (P.surjective (P.uniformize (fun _ => z))).choose := by ext i; fin_cases i; rfl
    rw [hveq, hch]
  have hα_ker : ∀ z : ℂ, P.uniformize (fun _ => α * z) = 1 →
      P.uniformize (fun _ => (D_exp : ℂ) * z) = 1 := by
    intro z hz
    rw [P.kernel_iff] at hz ⊢
    obtain ⟨m, hm⟩ := hz
    have hαz : α * z = latticePt P.periods m := by
      have h0 := congrArg (fun u => u 0) hm
      rw [← latticePt_eq_periods] at h0
      exact h0.symm
    have hD_rel : (D_exp : ℂ) = ((Nt : ℂ) - α) * α := by
      have hsq : τ ^ 2 = (periodT P.periods : ℂ) * τ - (periodD P.periods : ℂ) := by
        have := periodTau_sq P.periods; linear_combination this
      have hNt_C : (Nt : ℂ) = (N : ℂ) * (periodT P.periods : ℂ) := by exact_mod_cast hNt_eq
      have hNd_C : (Nd : ℂ) = (N : ℂ) * (periodD P.periods : ℂ) := by exact_mod_cast hNd_eq
      have hD_C : (D_exp : ℂ) = (N : ℂ) * (Nd : ℂ) := by exact_mod_cast hD_exp_int
      rw [hD_C, hNd_C, hNt_C]; dsimp only [α]
      linear_combination (N : ℂ) ^ 2 * hsq
    let m' : Fin 2 → ℤ := Nt • m - NJ_int.mulVec m
    refine ⟨m', ?_⟩
    ext a; fin_cases a
    change P.periods (fun i => (m' i : ℝ)) 0 = (D_exp : ℂ) * z
    rw [← latticePt_eq_periods, hD_rel, mul_assoc, hαz, sub_mul, hα_mat m]
    simp only [m', latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]
    ring
  -- Get primitive generator (f_sec, h₀) of EllipticFn P.periods
  obtain ⟨U, hU, hneU, f_sec, h₀, hf_nc, hF_top, hrank⟩ := exists_primitive_generator_elliptic P
  let f_ell : EllipticFn P.periods := evalFF P (A.left.germToFunctionField U f_sec)
  let h₀_ell : EllipticFn P.periods := evalFF P (A.left.germToFunctionField U h₀)
  let L := (ℂ⟮f_ell⟯ : IntermediateField ℂ (EllipticFn P.periods))
  let d : ℕ := f_ell.poleDeg
  let eRat := EllipticFn.ratFuncEquiv f_ell hf_nc
  haveI : Module.Finite L (EllipticFn P.periods) := (f_ell.finrank_over_adjoin_le hf_nc).1
  haveI : Algebra.IsAlgebraic L (EllipticFn P.periods) := Algebra.IsAlgebraic.of_finite L _
  have hint_h₀ : IsIntegral L h₀_ell := Algebra.IsIntegral.isIntegral h₀_ell
  let eTop : (L⟮h₀_ell⟯ : IntermediateField L (EllipticFn P.periods)) ≃ₐ[L] EllipticFn P.periods :=
    (IntermediateField.equivOfEq hF_top).trans IntermediateField.topEquiv
  let pb := (IntermediateField.adjoin.powerBasis hint_h₀).map eTop
  have hpb_dim : pb.dim = d := by
    have h1 : pb.dim = (minpoly L h₀_ell).natDegree := rfl
    have h2 : (minpoly L h₀_ell).natDegree =
        Module.finrank L (L⟮h₀_ell⟯ : IntermediateField L (EllipticFn P.periods)) :=
      (IntermediateField.adjoin.finrank hint_h₀).symm
    have h3 : Module.finrank L (L⟮h₀_ell⟯ : IntermediateField L (EllipticFn P.periods)) =
        Module.finrank L (EllipticFn P.periods) := eTop.toLinearEquiv.finrank_eq
    exact h1.trans (h2.trans (h3.trans hrank))
  -- Basis representation of any EllipticFn in {1, h₀_ell, ..., h₀_ell^(d-1)} over RatFunc ℂ
  let coord : EllipticFn P.periods → Fin d → RatFunc ℂ := fun g j =>
    eRat (pb.basis.repr g (Fin.cast hpb_dim.symm j))
  have hcoord_eq : ∀ g : EllipticFn P.periods,
      g = ∑ j : Fin d, (eRat.symm (coord g j)).val * h₀_ell ^ j.val := by
    intro g
    have hsum := pb.basis.sum_repr g
    conv_lhs => rw [← hsum]
    refine Finset.sum_equiv (finCongr hpb_dim) (fun _ => by simp) fun j _ => ?_
    have hbj : pb.basis j = h₀_ell ^ j.val := by
      rw [pb.basis_eq_pow]
      change (eTop (IntermediateField.adjoin.powerBasis hint_h₀).gen) ^ j.val = h₀_ell ^ j.val
      rw [IntermediateField.adjoin.powerBasis_gen]; rfl
    change (pb.basis.repr g j).val * pb.basis j = _
    rw [hbj]
    simp only [coord, eRat.symm_apply_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast]
  have hcoord_unique : ∀ (g : EllipticFn P.periods) (c : Fin d → RatFunc ℂ),
      g = ∑ j : Fin d, (eRat.symm (c j)).val * h₀_ell ^ j.val → c = coord g := by
    intro g c hc
    have hlin : ∑ j : Fin pb.dim, (eRat.symm (c (Fin.cast hpb_dim j))) • pb.basis j = g := by
      rw [hc]
      refine Finset.sum_equiv (finCongr hpb_dim) (fun _ => by simp) fun j _ => ?_
      have hbj : pb.basis j = h₀_ell ^ j.val := by
        rw [pb.basis_eq_pow]
        change (eTop (IntermediateField.adjoin.powerBasis hint_h₀).gen) ^ j.val = h₀_ell ^ j.val
        rw [IntermediateField.adjoin.powerBasis_gen]; rfl
      change (eRat.symm (c (Fin.cast hpb_dim j))).val * pb.basis j = _
      rw [hbj]; rfl
    have hrepr := congrArg pb.basis.repr hlin
    rw [map_sum] at hrepr
    funext j
    have hj := congrArg (fun v => v (Fin.cast hpb_dim.symm j)) hrepr
    simp only [Finsupp.finset_sum_apply, map_smul, Finsupp.smul_apply, pb.basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hj
    rw [Finset.sum_eq_single (Fin.cast hpb_dim.symm j)] at hj
    · simp only [ite_true, Fin.cast_cast, Fin.cast_eq_self] at hj
      dsimp only [coord]
      rw [← hj, eRat.apply_symm_apply]
    · intro k _ hne; simp [hne, hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let a_f : Fin d → RatFunc ℂ := coord (f_ell.pullback α hα_ne hα_lat)
  let a_h : Fin d → RatFunc ℂ := coord (h₀_ell.pullback α hα_ne hα_lat)
  -- Collect all finitely many complex coefficients of (a_f j).num, (a_f j).denom, (a_h j).num, (a_h j).denom
  let polyCoeffs (p : Polynomial ℂ) : Finset ℂ :=
    (Finset.range (p.natDegree + 1)).image p.coeff
  let S_coeff : Finset ℂ :=
    Finset.univ.biUnion fun j : Fin d =>
      polyCoeffs (a_f j).num ∪ polyCoeffs (a_f j).denom ∪
      polyCoeffs (a_h j).num ∪ polyCoeffs (a_h j).denom
  -- Every c ∈ S_coeff has FINITE Aut(ℂ/K)-orbit, hence is algebraic (integral) over K!
  let MultSet : Set ℂ := {β : ℂ | β ≠ 0 ∧
    (∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, β * latticePt P.periods m = latticePt P.periods m') ∧
    (∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, (D_exp : ℂ) * β⁻¹ * latticePt P.periods m = latticePt P.periods m')}
  have hMult_fin : MultSet.Finite := finite_cm_multipliers P.periods D_exp hD_exp_pos
  have hS_alg : ∀ c ∈ S_coeff, IsIntegral K c := by
    intro c hc
    have hcoeff_fin : ∀ (p_fn : ℂ → Polynomial ℂ) (k : ℕ),
        (∀ σ : ℂ ≃ₐ[K] ℂ, ∃ β ∈ MultSet, σ c = (p_fn β).coeff k) →
        IsIntegral K c := by
      intro p_fn k horb
      have hfin : (Set.range fun σ : ℂ ≃ₐ[K] ℂ => σ c).Finite := by
        refine (hMult_fin.image (fun β => (p_fn β).coeff k)).subset ?_
        rintro _ ⟨σ, rfl⟩
        obtain ⟨β, hβ, hσ⟩ := horb σ
        exact ⟨β, hβ, hσ.symm⟩
      exact (isAlgebraic_of_finite_orbit K hfin).isIntegral
    have hrig : ∀ σ : ℂ ≃ₐ[K] ℂ, ∃ (β : ℂ) (hβ : β ≠ 0)
        (hβ_lat : ∀ m : Fin 2 → ℤ, ∃ m' : Fin 2 → ℤ, β * latticePt P.periods m = latticePt P.periods m'),
        β ∈ MultSet ∧
        (∀ j : Fin d, ratMap σ (a_f j) = coord (f_ell.pullback β hβ hβ_lat) j) ∧
        (∀ j : Fin d, ratMap σ (a_h j) = coord (h₀_ell.pullback β hβ hβ_lat) j) := by
      intro σ
      obtain ⟨β, hβ, hβ_lat, hβ_inv, _, hpf, hph⟩ :=
        rigidity_of_conjugated_cm P hU f_sec h₀ hf_nc hF_top hrank α hα_ne hα_lat D_exp hD_exp_pos
          hα_ker φ_CM hφ_def a_f a_h (hcoord_eq _) (hcoord_eq _) σ
      have hcf := hcoord_unique (f_ell.pullback β hβ hβ_lat) (fun j => ratMap σ (a_f j)) hpf
      have hch := hcoord_unique (h₀_ell.pullback β hβ hβ_lat) (fun j => ratMap σ (a_h j)) hph
      exact ⟨β, hβ, hβ_lat, ⟨hβ, hβ_lat, hβ_inv⟩, fun j => congrFun hcf j, fun j => congrFun hch j⟩
    -- Unpack membership of c in S_coeff
    simp only [S_coeff, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union] at hc
    obtain ⟨j, hcj⟩ := hc
    -- Define a canonical pullback-coord polynomial for each β ∈ MultSet
    let pf_num : ℂ → Polynomial ℂ := fun β =>
      if h : β ∈ MultSet then (coord (f_ell.pullback β h.1 h.2.1) j).num else 0
    let pf_den : ℂ → Polynomial ℂ := fun β =>
      if h : β ∈ MultSet then (coord (f_ell.pullback β h.1 h.2.1) j).denom else 0
    let ph_num : ℂ → Polynomial ℂ := fun β =>
      if h : β ∈ MultSet then (coord (h₀_ell.pullback β h.1 h.2.1) j).num else 0
    let ph_den : ℂ → Polynomial ℂ := fun β =>
      if h : β ∈ MultSet then (coord (h₀_ell.pullback β h.1 h.2.1) j).denom else 0
    rcases hcj with ((h1 | h2) | h3) | h4
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      refine hcoeff_fin pf_num k fun σ => ?_
      obtain ⟨β, hβ, hβ_lat, hβM, hrf, _⟩ := hrig σ
      refine ⟨β, hβM, ?_⟩
      simp only [pf_num, dif_pos hβM]
      rw [← hrf j, (ratMap_denom_and_num σ (a_f j)).2, Polynomial.coeff_map]; rfl
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
      refine hcoeff_fin pf_den k fun σ => ?_
      obtain ⟨β, hβ, hβ_lat, hβM, hrf, _⟩ := hrig σ
      refine ⟨β, hβM, ?_⟩
      simp only [pf_den, dif_pos hβM]
      rw [← hrf j, (ratMap_denom_and_num σ (a_f j)).1, Polynomial.coeff_map]; rfl
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h3
      refine hcoeff_fin ph_num k fun σ => ?_
      obtain ⟨β, hβ, hβ_lat, hβM, _, hrh⟩ := hrig σ
      refine ⟨β, hβM, ?_⟩
      simp only [ph_num, dif_pos hβM]
      rw [← hrh j, (ratMap_denom_and_num σ (a_h j)).2, Polynomial.coeff_map]; rfl
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h4
      refine hcoeff_fin ph_den k fun σ => ?_
      obtain ⟨β, hβ, hβ_lat, hβM, _, hrh⟩ := hrig σ
      refine ⟨β, hβM, ?_⟩
      simp only [ph_den, dif_pos hβM]
      rw [← hrh j, (ratMap_denom_and_num σ (a_h j)).1, Polynomial.coeff_map]; rfl
  -- Adjoin S_coeff to K to get finite extension E!
  let E : IntermediateField K ℂ := IntermediateField.adjoin K (S_coeff : Set ℂ)
  have hE_fin : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun c hc => hS_alg c hc)
  -- Every σ fixing E satisfies actOnPoint σ (φ_CM x) = φ_CM (actOnPoint σ x)!
  obtain ⟨badPoly, hbad_ne, hbad_prop⟩ := fiber_separation_and_bound P hU f_sec h₀ hf_nc hF_top hrank
  have hcomm_E : ∀ σ : ℂ ≃ₐ[K] ℂ, (∀ a : E, σ (a : ℂ) = (a : ℂ)) →
      ∀ x : ComplexPoint K A, actOnPoint σ (φ_CM x) = φ_CM (actOnPoint σ x) := by
    intro σ hσE
    have hfix_poly : ∀ p : Polynomial ℂ, (∀ c ∈ polyCoeffs p, σ c = c) → p.map σ.toRingHom = p := by
      intro p hp
      ext k
      rw [Polynomial.coeff_map]
      by_cases hk : k ≤ p.natDegree
      · exact hp (p.coeff k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk), map_zero]
    have hfix_af : ∀ j : Fin d, ratMap σ (a_f j) = a_f j := by
      intro j
      have hnum : (a_f j).num.map σ.toRingHom = (a_f j).num := hfix_poly _ fun c hc =>
        hσE ⟨c, IntermediateField.subset_adjoin K (S_coeff : Set ℂ)
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc))⟩)⟩
      have hden : (a_f j).denom.map σ.toRingHom = (a_f j).denom := hfix_poly _ fun c hc =>
        hσE ⟨c, IntermediateField.subset_adjoin K (S_coeff : Set ℂ)
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hc))⟩)⟩
      dsimp only [ratMap]; rw [hnum, hden, RatFunc.num_div_denom]
    have hfix_ah : ∀ j : Fin d, ratMap σ (a_h j) = a_h j := by
      intro j
      have hnum : (a_h j).num.map σ.toRingHom = (a_h j).num := hfix_poly _ fun c hc =>
        hσE ⟨c, IntermediateField.subset_adjoin K (S_coeff : Set ℂ)
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ (Finset.mem_union_right _ hc)⟩)⟩
      have hden : (a_h j).denom.map σ.toRingHom = (a_h j).denom := hfix_poly _ fun c hc =>
        hσE ⟨c, IntermediateField.subset_adjoin K (S_coeff : Set ℂ)
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ hc⟩)⟩
      dsimp only [ratMap]; rw [hnum, hden, RatFunc.num_div_denom]
    obtain ⟨β, hβ_ne, hβ_lat, _, hφ_lin, hpf, hph⟩ :=
      rigidity_of_conjugated_cm P hU f_sec h₀ hf_nc hF_top hrank α hα_ne hα_lat D_exp hD_exp_pos
        hα_ker φ_CM hφ_def a_f a_h (hcoord_eq _) (hcoord_eq _) σ
    have hpf_eq : f_ell.pullback β hβ_ne hβ_lat = f_ell.pullback α hα_ne hα_lat := by
      rw [hpf]
      conv_rhs => rw [hcoord_eq (f_ell.pullback α hα_ne hα_lat)]
      refine Finset.sum_congr rfl fun j _ => by rw [hfix_af j]
    have hph_eq : h₀_ell.pullback β hβ_ne hβ_lat = h₀_ell.pullback α hα_ne hα_lat := by
      rw [hph]
      conv_rhs => rw [hcoord_eq (h₀_ell.pullback α hα_ne hα_lat)]
      refine Finset.sum_congr rfl fun j _ => by rw [hfix_ah j]
    -- Show β = α!
    have hβα : β = α := by
      let O : Set ℂ := {z : ℂ | α * z ∈ omegaSet P U ∧ β * z ∈ omegaSet P U ∧
        badPoly.eval (f_ell.toFun (α * z)) ≠ 0}
      have hO_open : IsOpen O := by
        have h1 : IsOpen {z : ℂ | α * z ∈ omegaSet P U} :=
          (omegaSet_isOpen P hU).preimage (continuous_const.mul continuous_id)
        have h2 : IsOpen {z : ℂ | β * z ∈ omegaSet P U} :=
          (omegaSet_isOpen P hU).preimage (continuous_const.mul continuous_id)
        have hcont : ContinuousOn (fun z => badPoly.eval (f_ell.toFun (α * z))) {z | α * z ∈ omegaSet P U} := by
          have hf_c : ContinuousOn (fun z => f_ell.toFun (α * z)) {z | α * z ∈ omegaSet P U} := fun z hz =>
            ((evalFF_apply_eq_evalSec P hU f_sec hz).1.continuousAt.comp
              (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
          exact badPoly.continuous.comp_continuousOn hf_c
        have h3 := hcont.isOpen_inter_preimage h1 (isOpen_ne (x := (0 : ℂ)))
        have hO_eq : O = ({z | α * z ∈ omegaSet P U} ∩ (fun z => badPoly.eval (f_ell.toFun (α * z))) ⁻¹' {y : ℂ | y ≠ 0}) ∩
            {z | β * z ∈ omegaSet P U} := by ext z; simp [O]; tauto
        rw [hO_eq]; exact h3.inter h2
      have hO_nhds : O ∈ nhdsWithin (0 : ℂ) {0}ᶜ := by
        have hmul_tend : ∀ scale : ℂ, scale ≠ 0 →
            Filter.Tendsto (fun z : ℂ => scale * z) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhdsWithin (0 : ℂ) {0}ᶜ) := by
          intro scale hscale
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hcont : Continuous (fun z : ℂ => scale * z) := continuous_const.mul continuous_id
            simpa [mul_zero] using (hcont.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            exact mul_ne_zero hscale hz
        have hbad_ne0 : Polynomial.aeval f_ell badPoly ≠ 0 :=
          fun h0 => f_ell.not_algebraic_of_nonconst hf_nc ⟨badPoly, hbad_ne, h0⟩
        have hbad_cod := (Polynomial.aeval f_ell badPoly).nf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
          (fun u _ => meromorphicNFOn_order_ne_top_or_zero (Polynomial.aeval f_ell badPoly).nf
            (fun h => hbad_ne0 (EllipticFn.ext h)) u)
        have hbad_nhds : ∀ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ, (Polynomial.aeval f_ell badPoly).toFun w ≠ 0 := by
          have h1 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hbad_cod 0 (Set.mem_univ _)
          simp only [Set.compl_univ, Set.union_empty] at h1; exact h1
        filter_upwards [(hmul_tend α hα_ne).eventually (omegaSet_mem_nhdsNE P U 0),
          (hmul_tend β hβ_ne).eventually (omegaSet_mem_nhdsNE P U 0),
          (hmul_tend α hα_ne).eventually hbad_nhds] with z h1 h2 h3
        refine ⟨h1, h2, ?_⟩
        rwa [(f_ell.aeval_analyticAt (evalFF_apply_eq_evalSec P hU f_sec h1).1 badPoly).2] at h3
      obtain ⟨z_s, hz_s⟩ := Filter.nonempty_of_mem (f := nhdsWithin (0 : ℂ) {0}ᶜ) hO_nhds
      obtain ⟨r_s, hr_s_pos, hball_O⟩ := Metric.isOpen_iff.mp hO_open z_s hz_s
      have hlat_ball : ∀ z ∈ Metric.ball z_s r_s, ∃ m : Fin 2 → ℤ, (β - α) * z = latticePt P.periods m := by
        intro z hz
        obtain ⟨hαU, hβU, hbad_z⟩ := hball_O hz
        have hfα := evalFF_apply_eq_evalSec P hU f_sec hαU
        have hfβ := evalFF_apply_eq_evalSec P hU f_sec hβU
        have hhα := evalFF_apply_eq_evalSec P hU h₀ hαU
        have hhβ := evalFF_apply_eq_evalSec P hU h₀ hβU
        have hfeq : sectionValue (P.uniformize (fun _ => β * z)) U f_sec =
            sectionValue (P.uniformize (fun _ => α * z)) U f_sec := by
          change evalSec P U f_sec (β * z) = evalSec P U f_sec (α * z)
          rw [← hfβ.2, ← hfα.2, ← (f_ell.pullback_eq_of_analyticAt β hβ_ne hβ_lat hfβ.1).2,
            ← (f_ell.pullback_eq_of_analyticAt α hα_ne hα_lat hfα.1).2, hpf_eq]
        have hheq : sectionValue (P.uniformize (fun _ => β * z)) U h₀ =
            sectionValue (P.uniformize (fun _ => α * z)) U h₀ := by
          change evalSec P U h₀ (β * z) = evalSec P U h₀ (α * z)
          rw [← hhβ.2, ← hhα.2, ← (h₀_ell.pullback_eq_of_analyticAt β hβ_ne hβ_lat hhβ.1).2,
            ← (h₀_ell.pullback_eq_of_analyticAt α hα_ne hα_lat hhα.1).2, hph_eq]
        have hbad_z' : badPoly.eval (sectionValue (P.uniformize (fun _ => α * z)) U f_sec) ≠ 0 := by
          change badPoly.eval (evalSec P U f_sec (α * z)) ≠ 0
          rwa [← hfα.2]
        have huni := (hbad_prop _ hbad_z').1 _ _ hβU hαU hfeq rfl hheq
        have hdiff : P.uniformize (fun _ => (β - α) * z) = 1 := by
          have hadd : (fun _ : Fin 1 => β * z) = (fun _ : Fin 1 => α * z) + (fun _ : Fin 1 => (β - α) * z) := by
            ext _; simp; ring
          rw [hadd, P.map_add] at huni
          exact mul_left_cancel (a := P.uniformize (fun _ => α * z)) (by simpa [mul_one] using huni)
        rw [P.kernel_iff] at hdiff
        obtain ⟨m, hm⟩ := hdiff
        exact ⟨m, by have := congrArg (fun u => u 0) hm; rw [← latticePt_eq_periods] at this; exact this.symm⟩
      by_contra hne_βα
      have hsub_ne : β - α ≠ 0 := sub_ne_zero.mpr hne_βα
      let toFin1 : ℂ ≃ₗ[ℝ] (Fin 1 → ℂ) :=
        { toFun := fun z _ => z, invFun := fun v => v 0, left_inv := fun _ => rfl,
          right_inv := fun v => by ext i; fin_cases i; rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let pinv : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) := toFin1.trans P.periods.symm
      have hpinv_lat : ∀ m : Fin 2 → ℤ, pinv (latticePt P.periods m) = fun i => (m i : ℝ) := by
        intro m; change P.periods.symm (fun _ => latticePt P.periods m) = _
        have : (fun _ : Fin 1 => latticePt P.periods m) = P.periods (fun i => (m i : ℝ)) := by
          ext i; fin_cases i; exact latticePt_eq_periods P.periods m
        rw [this, P.periods.symm_apply_apply]
      have hex_i : ∃ i : Fin 2, pinv (β - α) i ≠ 0 := by
        by_contra h0; push Not at h0
        exact hsub_ne (pinv.injective (by rw [map_zero]; ext i; exact h0 i))
      obtain ⟨i, hi⟩ := hex_i
      let t : ℝ := min (r_s / 2) (1 / (2 * |pinv (β - α) i|))
      have ht_pos : 0 < t := lt_min (by positivity) (div_pos one_pos (by positivity))
      have ht_lt : t < r_s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hz_t : z_s + (t : ℂ) ∈ Metric.ball z_s r_s := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]
        exact ht_lt
      obtain ⟨m1, hm1⟩ := hlat_ball z_s (Metric.mem_ball_self hr_s_pos)
      obtain ⟨m2, hm2⟩ := hlat_ball (z_s + (t : ℂ)) hz_t
      have hlat_t : (β - α) * (t : ℂ) = latticePt P.periods (m2 - m1) := by
        have hsub : (β - α) * (z_s + (t : ℂ)) - (β - α) * z_s = (β - α) * (t : ℂ) := by ring
        rw [← hsub, hm2, hm1]
        simp only [latticePt, Pi.sub_apply, Int.cast_sub]; ring
      have hcoord : t * pinv (β - α) i = ((m2 i - m1 i : ℤ) : ℝ) := by
        have hsmul : (β - α) * (t : ℂ) = t • (β - α) := by rw [Complex.real_smul, mul_comm]
        have h1 := congrArg (fun c => pinv c i) hlat_t
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, hpinv_lat] at h1
        simpa using h1
      have hlt1 : |t * pinv (β - α) i| < 1 := by
        rw [abs_mul, abs_of_pos ht_pos]
        have ht_le : t ≤ 1 / (2 * |pinv (β - α) i|) := min_le_right _ _
        have hpos_i : 0 < |pinv (β - α) i| := abs_pos.mpr hi
        calc t * |pinv (β - α) i|
            ≤ (1 / (2 * |pinv (β - α) i|)) * |pinv (β - α) i| :=
                mul_le_mul_of_nonneg_right ht_le hpos_i.le
          _ = 1 / 2 := by field_simp [hpos_i.ne']
          _ < 1 := by norm_num
      have hpos_prod : 0 < |t * pinv (β - α) i| := abs_pos.mpr (mul_ne_zero ht_pos.ne' hi)
      rw [hcoord] at hlt1 hpos_prod
      have h1 : (0 : ℤ) < |m2 i - m1 i| := by exact_mod_cast hpos_prod
      have h2 : |m2 i - m1 i| < (1 : ℤ) := by exact_mod_cast hlt1
      omega
    -- Deduce actOnPoint σ (φ_CM x) = φ_CM (actOnPoint σ x) for all x
    intro x
    obtain ⟨v, hv⟩ := P.surjective (actOnPoint σ x)
    have hveq : (fun _ : Fin 1 => v 0) = v := by ext i; fin_cases i; rfl
    have hx_eq : P.uniformize (fun _ => v 0) = actOnPoint σ x := by rw [hveq, hv]
    have h2 := hφ_lin (v 0)
    rw [hβα, ← hφ_def, hx_eq, actOnPoint_apply_symm] at h2
    exact h2
  -- Now extract the two linear equations f₁, f₂ vanishing on S_E ∈ torsionImages!
  let S_E : Set (Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ_[ℓ]) :=
    {B | ∃ σ : ℂ ≃ₐ[K] ℂ, (∀ a : E, σ (a : ℂ) = (a : ℂ)) ∧
      ∃ M_Z : Matrix.GeneralLinearGroup (Fin (2 * 1)) ℤ_[ℓ],
        B = M_Z.val.map (fun x => (x : ℚ_[ℓ])) ∧
        describesTorsionAction P.periods P.uniformize (actOnPoint σ) ℓ M_Z}
  have hS_E_mem : S_E ∈ torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ :=
    ⟨E, hE_fin, rfl⟩
  let f₁ : EntryPolynomial (2 * 1) ℚ_[ℓ] :=
    MvPolynomial.X (0, 1) + MvPolynomial.C (qd : ℚ_[ℓ]) * MvPolynomial.X (1, 0)
  let f₂ : EntryPolynomial (2 * 1) ℚ_[ℓ] :=
    MvPolynomial.X (1, 1) - MvPolynomial.X (0, 0) - MvPolynomial.C (qt : ℚ_[ℓ]) * MvPolynomial.X (1, 0)
  have hvan : ∀ B ∈ S_E, zeroAtMatrix f₁ B ∧ zeroAtMatrix f₂ B := by
    rintro B ⟨σ, hσE, M_Z, rfl, hdesc⟩
    have hcomm_Z := padic_commute_of_cm_commute P ℓ α NJ_int hα_mat φ_CM hφ_def σ (hcomm_E σ hσE) M_Z hdesc
    let MZ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] := M_Z.val
    have hcomm_Z' : MZ * NJ_int.map (Int.cast : ℤ → ℤ_[ℓ]) =
        NJ_int.map (Int.cast : ℤ → ℤ_[ℓ]) * MZ := hcomm_Z
    have h00_Z := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => (X 0 0 : ℚ_[ℓ])) hcomm_Z'
    have h10_Z := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => (X 1 0 : ℚ_[ℓ])) hcomm_Z'
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, NJ_int,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_zero, Int.cast_neg, Int.cast_natCast,
      mul_zero, zero_mul, zero_add, add_zero] at h00_Z h10_Z
    push_cast at h00_Z h10_Z
    have hN_ne : (N : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hNt_Q : (Nt : ℚ_[ℓ]) = (N : ℚ_[ℓ]) * (qt : ℚ_[ℓ]) := by
      have h1 : (Nt : ℚ) = (N : ℚ) * qt := by
        have hmul := Rat.mul_den_eq_num qt
        dsimp only [Nt, N]; push_cast; linear_combination -hmul * (qd.den : ℚ)
      exact_mod_cast h1
    have hNd_Q : (Nd : ℚ_[ℓ]) = (N : ℚ_[ℓ]) * (qd : ℚ_[ℓ]) := by
      have h1 : (Nd : ℚ) = (N : ℚ) * qd := by
        have hmul := Rat.mul_den_eq_num qd
        dsimp only [Nd, N]; push_cast; linear_combination -hmul * (qt.den : ℚ)
      exact_mod_cast h1
    have h00_eq : ((M_Z.val 0 1 : ℤ_[ℓ]) : ℚ_[ℓ]) * (N : ℚ_[ℓ]) =
        -((N : ℚ_[ℓ]) * (qd : ℚ_[ℓ])) * ((M_Z.val 1 0 : ℤ_[ℓ]) : ℚ_[ℓ]) := by
      rw [← hNd_Q]; exact h00_Z
    have h10_eq : ((M_Z.val 1 1 : ℤ_[ℓ]) : ℚ_[ℓ]) * (N : ℚ_[ℓ]) =
        (N : ℚ_[ℓ]) * ((M_Z.val 0 0 : ℤ_[ℓ]) : ℚ_[ℓ]) +
        ((N : ℚ_[ℓ]) * (qt : ℚ_[ℓ])) * ((M_Z.val 1 0 : ℤ_[ℓ]) : ℚ_[ℓ]) := by
      rw [← hNt_Q]; exact h10_Z
    constructor
    · simp only [zeroAtMatrix, f₁, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        map_ratCast, Matrix.map_apply]
      apply mul_left_cancel₀ hN_ne
      linear_combination h00_eq
    · simp only [zeroAtMatrix, f₂, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        map_ratCast, Matrix.map_apply]
      apply mul_left_cancel₀ hN_ne
      linear_combination h10_eq
  have hM_f₁ : zeroAtMatrix f₁ (M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ])) :=
    hM f₁ ⟨S_E, hS_E_mem, fun B hB => (hvan B hB).1⟩
  have hM_f₂ : zeroAtMatrix f₂ (M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ])) :=
    hM f₂ ⟨S_E, hS_E_mem, fun B hB => (hvan B hB).2⟩
  -- Deduce M.val = !![u, -qd * v; v, u + qt * v]!
  let u : AlgebraicClosure ℚ_[ℓ] := M.val 0 0
  let v : AlgebraicClosure ℚ_[ℓ] := M.val 1 0
  have hM01 : M.val 0 1 = -(qd : AlgebraicClosure ℚ_[ℓ]) * v := by
    simp only [zeroAtMatrix, f₁, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at hM_f₁
    have hq : algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) (qd : ℚ_[ℓ]) = (qd : AlgebraicClosure ℚ_[ℓ]) :=
      map_ratCast _ qd
    rw [hq] at hM_f₁
    linear_combination hM_f₁
  have hM11 : M.val 1 1 = u + (qt : AlgebraicClosure ℚ_[ℓ]) * v := by
    simp only [zeroAtMatrix, f₂, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at hM_f₂
    have hq : algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) (qt : ℚ_[ℓ]) = (qt : AlgebraicClosure ℚ_[ℓ]) :=
      map_ratCast _ qt
    rw [hq] at hM_f₂
    linear_combination hM_f₂
  -- Prove isMTPoint: every rational equation vanishing on hodgeMatrix vanishes identically on !![X₀, -qd*X₁; X₁, X₀ + qt*X₁]!
  intro equations _ hhod f hf
  let substQ : Fin (2 * 1) × Fin (2 * 1) → MvPolynomial (Fin 2) ℚ := fun ij =>
    match ij with
    | (0, 0) => MvPolynomial.X 0
    | (0, 1) => -MvPolynomial.C qd * MvPolynomial.X 1
    | (1, 0) => MvPolynomial.X 1
    | (1, 1) => MvPolynomial.X 0 + MvPolynomial.C qt * MvPolynomial.X 1
  let pQ : MvPolynomial (Fin 2) ℚ := MvPolynomial.aeval substQ f
  have hpQ_zero : pQ = 0 := by
    let pC : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (algebraMap ℚ ℂ) pQ
    have hpC_zero : pC = 0 := by
      apply poly_two_zero_of_real_nonzero
      intro x y hxy
      let z : ℂ := (x : ℂ) + (y : ℂ) * periodTau P.periods
      have hz_ne : z ≠ 0 := by
        intro h0
        have him : z.im = 0 := by rw [h0]; rfl
        have him_eq : z.im = y * (periodTau P.periods).im := by simp [z]
        rw [him_eq] at him
        have hy0 : y = 0 := (mul_eq_zero.mp him).resolve_right (periodTau_im_ne_zero P.periods)
        have hre : z.re = 0 := by rw [h0]; rfl
        have hre_eq : z.re = x + y * (periodTau P.periods).re := by simp [z]
        rw [hre_eq, hy0, zero_mul, add_zero] at hre
        exact hxy.elim (fun hx => hx hre) (fun hy => hy hy0)
      have hf_hod : zeroAtMatrix f (hodgeMatrix P.periods z) := (hhod z hz_ne).2 f hf
      have hmat : hodgeMatrix (g := 1) P.periods z =
          !![x, -(qd : ℝ) * y; y, x + (qt : ℝ) * y] := by
        rw [hodgeMatrix_real_linear P.periods x y]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [periodJ, hqt, hqd] <;> ring
      have heval_eq : MvPolynomial.eval ![(x : ℂ), (y : ℂ)] pC =
          ((MvPolynomial.aeval (fun ij : Fin (2 * 1) × Fin (2 * 1) =>
            hodgeMatrix P.periods z ij.1 ij.2) f : ℝ) : ℂ) := by
        dsimp only [pC, pQ]
        rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
        have hcomp : ∀ g : EntryPolynomial (2 * 1) ℚ,
            MvPolynomial.aeval ![(x : ℂ), (y : ℂ)] (MvPolynomial.aeval substQ g) =
              ((MvPolynomial.aeval (fun ij : Fin (2 * 1) × Fin (2 * 1) =>
                hodgeMatrix P.periods z ij.1 ij.2) g : ℝ) : ℂ) := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C a =>
            simp only [MvPolynomial.aeval_C, AlgHom.commutes]
            exact RingHom.congr_fun
              (Subsingleton.elim (algebraMap ℚ ℂ) (Complex.ofRealHom.comp (algebraMap ℚ ℝ))) a
          | add g₁ g₂ ih₁ ih₂ =>
            simp only [map_add, Complex.ofReal_add, ih₁, ih₂]
          | mul_X g₁ ij ih =>
            simp only [map_mul, Complex.ofReal_mul, ih, MvPolynomial.aeval_X]
            congr 1
            rcases ij with ⟨i, j⟩
            fin_cases i <;> fin_cases j <;>
              simp [substQ, hmat, Complex.ofReal_ratCast]
        exact hcomp f
      rw [heval_eq, hf_hod, Complex.ofReal_zero]
    exact MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by simpa [pC] using hpC_zero)
  -- Evaluate pQ = 0 at ![u, v] in AlgebraicClosure ℚ_[ℓ]!
  have hcomp_M : ∀ g : EntryPolynomial (2 * 1) ℚ,
      MvPolynomial.aeval (fun ij : Fin (2 * 1) × Fin (2 * 1) =>
        (M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ])) ij.1 ij.2) g =
      MvPolynomial.aeval ![u, v] (MvPolynomial.aeval substQ g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add g₁ g₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X g₁ ij ih =>
      simp only [map_mul, ih, MvPolynomial.aeval_X]
      congr 1
      rcases ij with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [substQ, u, v, hM01, hM11]
  change MvPolynomial.aeval (fun ij => (M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ])) ij.1 ij.2) f = 0
  rw [hcomp_M f]
  change MvPolynomial.aeval ![u, v] pQ = 0
  rw [hpQ_zero, map_zero]

end

end OMA.Proof_wpc_mumford_tate_conjecture_R1_H1_R1_H1

theorem OMA.solution : OMA.R_wpc_mumford_tate_conjecture_R1_H1_R1.H1 := by
  intro K _ _ _ A _ _ _ _ ℓ _ P _ _ M hM
  by_cases hCM : (∃ qt : ℚ, (qt : ℝ) = OMA.Proof_wpc_mumford_tate_conjecture_R1_H1_R1_H1.periodT P.periods) ∧
      (∃ qd : ℚ, (qd : ℝ) = OMA.Proof_wpc_mumford_tate_conjecture_R1_H1_R1_H1.periodD P.periods)
  · exact OMA.Proof_wpc_mumford_tate_conjecture_R1_H1_R1_H1.cm_isMTPoint K A ℓ P hCM M hM
  · have hnot : ¬ (∃ qt : ℚ, (qt : ℝ) = OMA.Proof_wpc_mumford_tate_conjecture_R1_H1_R1_H1.periodT P.periods) ∨
        ¬ (∃ qd : ℚ, (qd : ℝ) = OMA.Proof_wpc_mumford_tate_conjecture_R1_H1_R1_H1.periodD P.periods) := not_and_or.mp hCM
    exact OMA.Proof_wpc_mumford_tate_conjecture_R1_H1_R1_H1.nonCM_isMTPoint P.periods ℓ hnot M
