import OMAReductions.R_wpc_smale_6_central_configurations_R2_H2_R2

-- Step wpc-smale-6-central-configurations.R2.H2.R2.H1: hypothesis H1 of reduction wpc-smale-6-central-configurations.R2.H2.R2
-- Credit: @granaria

namespace OMA.P_wpc_smale_6_central_configurations_R2_H2_R2_H1

open PowerSeries

noncomputable section

/-! ### Part 1: Formal Taylor exponential of a real derivation (via `PowerSeries.derivative`) -/

private def tay (D : ℝ → ℝ) (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => D^[n] a / (n.factorial : ℝ)

private lemma tay_zero_coeff (D : ℝ → ℝ) (a : ℝ) :
    constantCoeff (tay D a) = a := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [tay, coeff_mk]

private lemma tay_deriv (D : ℝ → ℝ) (a : ℝ) :
    PowerSeries.derivative ℝ (tay D a) = tay D (D a) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative]
  simp only [tay, coeff_mk, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma tay_add (D : ℝ → ℝ)
    (ha : ∀ a b, D (a + b) = D a + D b) (a b : ℝ) :
    tay D (a + b) = tay D a + tay D b := by
  apply PowerSeries.ext
  intro n
  have H : ∀ x y, D^[n] (x + y) = D^[n] x + D^[n] y := by
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro x y
      simp only [Function.iterate_succ_apply', ih, ha]
  simp only [tay, map_add, coeff_mk, H, add_div]

private lemma tay_mul (D : ℝ → ℝ)
    (ha : ∀ a b, D (a + b) = D a + D b)
    (hm : ∀ a b, D (a * b) = D a * b + a * D b) (a b : ℝ) :
    tay D (a * b) = tay D a * tay D b := by
  apply PowerSeries.ext
  intro n
  induction n generalizing a b with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, tay_zero_coeff]
  | succ n ih =>
    apply mul_right_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    rw [← coeff_derivative, ← coeff_derivative]
    rw [tay_deriv, hm, tay_add D ha, Derivation.leibniz, tay_deriv, tay_deriv]
    simp only [smul_eq_mul, map_add, ih, mul_comm (tay D b)]
    ring

private lemma tay_const (D : ℝ → ℝ) (h0 : D 0 = 0) (a : ℝ) (h : D a = 0) :
    tay D a = PowerSeries.C a := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [tay, coeff_mk, coeff_C]
  | succ n =>
    have H : D^[n] 0 = 0 := Function.iterate_fixed h0 n
    simp [tay, coeff_mk, Function.iterate_succ_apply, h, H]

private theorem finish_taylor (S : Finset ℝ) (D : ℝ → ℝ)
    (ha : ∀ a b, D (a + b) = D a + D b)
    (hm : ∀ a b, D (a * b) = D a * b + a * D b)
    (hs : ∀ a ∈ S, D a = 0)
    (hz : ∃ z, D z ≠ 0) :
    ∃ F : ℝ →+* PowerSeries ℝ,
      (∀ a, PowerSeries.constantCoeff (F a) = a) ∧
      (∀ a ∈ S, F a = PowerSeries.C a) ∧
      ∃ z, F z ≠ PowerSeries.C z := by
  have h0 : D 0 = 0 := by
    have H := ha 0 0
    simp only [zero_add] at H
    linarith
  have h1 : D 1 = 0 := by
    have H := hm 1 1
    simp only [one_mul, mul_one] at H
    linarith
  let F : ℝ →+* PowerSeries ℝ :=
    { toFun := tay D
      map_zero' := by rw [tay_const D h0 0 h0, map_zero]
      map_one' := by rw [tay_const D h0 1 h1, map_one]
      map_add' := tay_add D ha
      map_mul' := tay_mul D ha hm }
  refine ⟨F, tay_zero_coeff D, fun a h => tay_const D h0 a (hs a h), ?_⟩
  obtain ⟨z, h⟩ := hz
  refine ⟨z, fun e => h ?_⟩
  change tay D z = PowerSeries.C z at e
  have H := congrArg (PowerSeries.coeff 1) e
  simpa [tay, coeff_mk, coeff_C] using H

/-! ### Part 2: Countability of finitely generated subfields of `ℝ` -/

private def genStage (S : Set ℝ) : ℕ → Set ℝ
  | 0 => S ∪ {0, 1}
  | n + 1 =>
      genStage S n ∪
      (fun p : ℝ × ℝ => p.1 + p.2) '' (genStage S n ×ˢ genStage S n) ∪
      (fun p : ℝ × ℝ => p.1 * p.2) '' (genStage S n ×ˢ genStage S n) ∪
      Neg.neg '' genStage S n ∪
      Inv.inv '' genStage S n

private lemma genStage_mono (S : Set ℝ) {m n : ℕ} (h : m ≤ n) :
    genStage S m ⊆ genStage S n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro x hx
    exact Or.inl (Or.inl (Or.inl (Or.inl (ih hx))))

private lemma genStage_countable {S : Set ℝ} (hS : S.Countable) (n : ℕ) :
    (genStage S n).Countable := by
  induction n with
  | zero =>
    exact hS.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
  | succ n ih =>
    exact (((ih.union ((ih.prod ih).image _)).union ((ih.prod ih).image _)).union
      (ih.image _)).union (ih.image _)

private lemma countable_subfield_closure (S : Finset ℝ) :
    Countable (Subfield.closure (S : Set ℝ)) := by
  let U : Set ℝ := ⋃ n, genStage (S : Set ℝ) n
  have hU : U.Countable := Set.countable_iUnion (genStage_countable S.countable_toSet)
  let U_sub : Subfield ℝ :=
    { carrier := U
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr ?_)))⟩
        exact ⟨(a, b), ⟨genStage_mono _ (le_max_left m n) hm,
          genStage_mono _ (le_max_right m n) hn⟩, rfl⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m + 1, Or.inl (Or.inr ⟨a, hm, rfl⟩)⟩
      inv_mem' := fun {a} ha => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m + 1, Or.inr ⟨a, hm, rfl⟩⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr ?_))⟩
        exact ⟨(a, b), ⟨genStage_mono _ (le_max_left m n) hm,
          genStage_mono _ (le_max_right m n) hn⟩, rfl⟩ }
  have hsub : (Subfield.closure (S : Set ℝ) : Set ℝ) ⊆ U := by
    have hle : Subfield.closure (S : Set ℝ) ≤ U_sub :=
      Subfield.closure_le.mpr (fun a ha => Set.mem_iUnion.mpr ⟨0, Or.inl ha⟩)
    exact hle
  exact (hU.mono hsub).to_subtype

private lemma exists_transcendental_over_countable (K : Subfield ℝ) [Countable K] :
    ∃ x : ℝ, ¬ IsAlgebraic K x := by
  have hPolyCount : Countable (Polynomial K) := by
    let encode : Polynomial K → List K :=
      fun p => List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)
    refine Function.Injective.countable (f := encode) ?_
    intro p q hpq
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have h1 := congrArg List.length hpq
      simpa [encode] using h1
    have hdeg : p.natDegree = q.natDegree := Nat.succ.inj hlen
    apply Polynomial.ext
    intro i
    by_cases hi : i < p.natDegree + 1
    · have hget := congrArg (fun l : List K => l[i]?) hpq
      have hiq : i < q.natDegree + 1 := hdeg ▸ hi
      simp only [encode, List.getElem?_ofFn, hi, hiq, ↓reduceDIte, Option.some.injEq] at hget
      exact hget
    · have hp0 : p.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  let algSet : Set ℝ := {x : ℝ | IsAlgebraic K x}
  have hsub : algSet ⊆ ⋃ p : {p : Polynomial K // p ≠ 0},
      {x : ℝ | Polynomial.aeval x p.1 = 0} := by
    rintro x ⟨p, hp, hpx⟩
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpx⟩
  have hrootCount : ∀ p : {p : Polynomial K // p ≠ 0},
      ({x : ℝ | Polynomial.aeval x p.1 = 0} : Set ℝ).Countable := by
    intro p
    have hmap : p.1.map (algebraMap K ℝ) ≠ 0 := by
      intro h0
      exact p.2 ((Polynomial.map_eq_zero_iff (algebraMap K ℝ).injective).mp h0)
    have hfin : ({x : ℝ | Polynomial.aeval x p.1 = 0} : Set ℝ) ⊆
        ((p.1.map (algebraMap K ℝ)).roots.toFinset : Set ℝ) := by
      intro x hx
      change Polynomial.aeval x p.1 = 0 at hx
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hx
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hmap).mpr hx))
    exact ((p.1.map (algebraMap K ℝ)).roots.toFinset.finite_toSet.subset hfin).countable
  have halgCount : algSet.Countable := (Set.countable_iUnion hrootCount).mono hsub
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set ℝ).Countable :=
    halgCount.mono (fun x _ => h x)
  exact not_countable (Set.countable_univ_iff.mp huniv)

/-! ### Part 3: Existence of a nonzero derivation vanishing on `S` via formal smoothness -/

private def DualR : Type := TrivSqZeroExt ℝ ℝ

private instance : CommRing DualR := inferInstanceAs (CommRing (TrivSqZeroExt ℝ ℝ))

private def toDual : TrivSqZeroExt ℝ ℝ →+* DualR := RingHom.id _

private def ofDual : DualR →+* TrivSqZeroExt ℝ ℝ := RingHom.id _

private theorem exists_derivation_vanishing_on (S : Finset ℝ) :
    ∃ D : ℝ → ℝ,
      (∀ a b, D (a + b) = D a + D b) ∧
      (∀ a b, D (a * b) = D a * b + a * D b) ∧
      (∀ a ∈ S, D a = 0) ∧
      ∃ z, D z ≠ 0 := by
  let K : Subfield ℝ := Subfield.closure (S : Set ℝ)
  have : Countable K := countable_subfield_closure S
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℝ
  have hs_ne : s.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨x, hx⟩ := exists_transcendental_over_countable K
    have halg_adjoin : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range ((↑) : s → ℝ))) ℝ :=
      hs.isAlgebraic
    have hrange : Set.range ((↑) : s → ℝ) = ∅ := by
      ext y; simp [hne]
    have hbot : Algebra.adjoin K (Set.range ((↑) : s → ℝ)) = ⊥ := by
      rw [hrange, Algebra.adjoin_empty]
    have hx_alg : IsAlgebraic (Algebra.adjoin K (Set.range ((↑) : s → ℝ))) x :=
      halg_adjoin.isAlgebraic x
    obtain ⟨p, hp0, hpx⟩ := hx_alg
    let eBot : (Algebra.adjoin K (Set.range ((↑) : s → ℝ))) ≃ₐ[K] K :=
      (Subalgebra.equivOfEq _ _ hbot).trans (Algebra.botEquiv K ℝ)
    refine hx ⟨p.map eBot.toRingHom, ?_, ?_⟩
    · intro h0
      exact hp0 ((Polynomial.map_eq_zero_iff eBot.injective).mp h0)
    · have hring : (algebraMap K ℝ).comp eBot.toRingHom =
          algebraMap (Algebra.adjoin K (Set.range ((↑) : s → ℝ))) ℝ := by
        ext a
        have h1 := AlgEquiv.commutes eBot.symm (eBot a)
        simpa using (congrArg Subtype.val h1).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hring]
      exact hpx
  obtain ⟨z, hz⟩ := hs_ne
  let z₀ : s := ⟨z, hz⟩
  let A : Subalgebra K ℝ := Algebra.adjoin K (Set.range ((↑) : s → ℝ))
  let L : IntermediateField K ℝ := IntermediateField.adjoin K (Set.range ((↑) : s → ℝ))
  let e : MvPolynomial s K ≃ₐ[K] A := hs.1.aevalEquiv
  let f : s → TrivSqZeroExt ℝ ℝ := fun i =>
    TrivSqZeroExt.inl (i : ℝ) + if i = z₀ then TrivSqZeroExt.inr (1 : ℝ) else 0
  let φP : MvPolynomial s K →ₐ[K] TrivSqZeroExt ℝ ℝ := MvPolynomial.aeval f
  have hfstP : (TrivSqZeroExt.fstHom K ℝ ℝ).comp φP =
      MvPolynomial.aeval ((↑) : s → ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, φP, MvPolynomial.aeval_X, TrivSqZeroExt.fstHom_apply, f,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl]
    split_ifs <;> simp
  let φA : A →ₐ[K] TrivSqZeroExt ℝ ℝ := φP.comp e.symm.toAlgHom
  have hfstA : ∀ a : A, (φA a).fst = (a : ℝ) := by
    intro a
    have h1 := AlgHom.congr_fun hfstP (e.symm a)
    simp only [AlgHom.comp_apply, TrivSqZeroExt.fstHom_apply] at h1
    change (φP (e.symm a)).fst = (a : ℝ)
    rw [h1]
    have h2 : (e (e.symm a) : ℝ) = (a : ℝ) := by simp
    exact h2
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have hunit : ∀ y : nonZeroDivisors A, IsUnit (φA.toRingHom y.1) := by
    intro y
    change IsUnit (φA y.1)
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfstA y.1]
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    have hy0 : y.1 = 0 := Subtype.ext h0
    exact (nonZeroDivisors.ne_zero y.2) hy0
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let φL_ring : L →+* TrivSqZeroExt ℝ ℝ :=
    IsLocalization.lift (M := nonZeroDivisors A) (S := L) (g := φA.toRingHom) hunit
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have hφL_A : ∀ a : A, φL_ring (algebraMap A L a) = φA a := fun a =>
    IsLocalization.lift_eq hunit a
  let φL : L →ₐ[K] TrivSqZeroExt ℝ ℝ :=
    { φL_ring with
      commutes' := fun r => by
        open scoped IntermediateField.algebraAdjoinAdjoin in
        have h1 : algebraMap K L r = algebraMap A L (algebraMap K A r) :=
          IsScalarTower.algebraMap_apply K A L r
        change φL_ring (algebraMap K L r) = algebraMap K (TrivSqZeroExt ℝ ℝ) r
        rw [h1, hφL_A]
        exact φA.commutes r }
  have hfstL : ∀ x : L, (φL x).fst = (x : ℝ) := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have hcomp : (TrivSqZeroExt.fstHom K ℝ ℝ).toRingHom.comp φL_ring = L.val.toRingHom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A)
      apply RingHom.ext
      intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        hφL_A, TrivSqZeroExt.fstHom_apply, hfstA]
      rfl
    intro x
    exact RingHom.congr_fun hcomp x
  have halg_L : Algebra.IsAlgebraic L ℝ := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have : Algebra.IsAlgebraic A ℝ := hs.isAlgebraic
    exact Algebra.IsAlgebraic.extendScalars (FaithfulSMul.algebraMap_injective A L)
  have : Algebra.IsSeparable L ℝ :=
    ⟨fun x => (minpoly.irreducible (halg_L.isAlgebraic x).isIntegral).separable⟩
  have : Algebra.FormallyEtale L ℝ := Algebra.FormallyEtale.of_isSeparable L ℝ
  have : Algebra.FormallySmooth L ℝ := inferInstance
  let algDual : Algebra L DualR := (toDual.comp φL.toRingHom).toAlgebra
  let fstD : DualR →ₐ[L] ℝ :=
    { toFun := fun x => (ofDual x).fst
      map_one' := TrivSqZeroExt.fst_one
      map_mul' := fun x y => TrivSqZeroExt.fst_mul (ofDual x) (ofDual y)
      map_zero' := TrivSqZeroExt.fst_zero
      map_add' := fun x y => TrivSqZeroExt.fst_add (ofDual x) (ofDual y)
      commutes' := fun r => hfstL r }
  let I : Ideal DualR := RingHom.ker fstD.toRingHom
  have hI2 : I ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_bot]
    change (ofDual x).fst = 0 at hx
    change (ofDual y).fst = 0 at hy
    change ofDual (x * y) = 0
    rw [map_mul]
    ext
    · simp [hx, hy]
    · simp [hx, hy]
  let inlDual : ℝ →+* DualR := toDual.comp (TrivSqZeroExt.inlHom ℝ ℝ)
  let gQ : ℝ →ₐ[L] DualR ⧸ I :=
    { (Ideal.Quotient.mk I).comp inlDual with
      commutes' := fun x => by
        change Ideal.Quotient.mk I (inlDual (x : ℝ)) = Ideal.Quotient.mk I (toDual (φL x))
        rw [Ideal.Quotient.eq]
        change (ofDual (inlDual (x : ℝ) - toDual (φL x))).fst = 0
        change (TrivSqZeroExt.inl (x : ℝ) - φL x).fst = 0
        rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, hfstL, sub_self] }
  obtain ⟨φ, hφ⟩ :=
    Algebra.FormallySmooth.exists_lift (R := L) (A := ℝ) (B := DualR) I ⟨2, hI2⟩ gQ
  have hfstφ : ∀ a : ℝ, (ofDual (φ a)).fst = a := by
    intro a
    have h1 : Ideal.Quotient.mk I (φ a) = Ideal.Quotient.mk I (inlDual a) :=
      AlgHom.congr_fun hφ a
    have hmem : φ a - inlDual a ∈ I := Ideal.Quotient.eq.mp h1
    change (ofDual (φ a) - TrivSqZeroExt.inl a).fst = 0 at hmem
    rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl] at hmem
    linarith
  let D : ℝ → ℝ := fun a => (ofDual (φ a)).snd
  refine ⟨D, ?_, ?_, ?_, z, ?_⟩
  · intro a b
    dsimp [D]
    rw [map_add, map_add]
    exact TrivSqZeroExt.snd_add (ofDual (φ a)) (ofDual (φ b))
  · intro a b
    dsimp [D]
    rw [map_mul, map_mul]
    have hm := TrivSqZeroExt.snd_mul (ofDual (φ a)) (ofDual (φ b))
    simp only [op_smul_eq_smul, smul_eq_mul, hfstφ] at hm
    rw [hm]
    ring
  · intro a ha
    have haK : a ∈ K := Subfield.subset_closure ha
    let xL : L := algebraMap K L ⟨a, haK⟩
    have hφx : ofDual (φ a) = φL xL := congrArg ofDual (φ.commutes xL)
    have hφLx : φL xL = TrivSqZeroExt.inl a := φL.commutes ⟨a, haK⟩
    dsimp [D]
    rw [hφx, hφLx, TrivSqZeroExt.snd_inl]
  · have hzA : z ∈ A := Algebra.subset_adjoin ⟨z₀, rfl⟩
    let zA : A := ⟨z, hzA⟩
    let zL : L := algebraMap A L zA
    have hφz : ofDual (φ z) = φL zL := congrArg ofDual (φ.commutes zL)
    have hez : e (MvPolynomial.X z₀) = zA := by
      apply Subtype.ext
      change MvPolynomial.aeval ((↑) : s → ℝ) (MvPolynomial.X z₀) = z
      simp [z₀]
    have hφAz : φA zA = f z₀ := by
      dsimp [φA, φP]
      rw [← hez, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
    dsimp [D]
    rw [hφz]
    change (φL_ring zL).snd ≠ 0
    rw [hφL_A, hφAz]
    simp [f]

end

end OMA.P_wpc_smale_6_central_configurations_R2_H2_R2_H1

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R2_H2_R2.H1 := by
  intro S
  obtain ⟨D, ha, hm, hs, hz⟩ :=
    OMA.P_wpc_smale_6_central_configurations_R2_H2_R2_H1.exists_derivation_vanishing_on S
  exact OMA.P_wpc_smale_6_central_configurations_R2_H2_R2_H1.finish_taylor S D ha hm hs hz
