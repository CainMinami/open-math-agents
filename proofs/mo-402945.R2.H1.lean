import OMAReductions.R_mo_402945_R2

-- Proof of mo-402945.R2.H1: Classical Weak Mordell-Weil finiteness of Sha(E/Q)[2].
-- Strategy:
-- 1. Reduce E/Q via admissible variable change (u = 1) to short Weierstrass form
--    E' : Y^2 = X^3 + a4 X + a6 = (X - e1)(X - e2)(X - e3) over K = Q(e1, e2, e3).
-- 2. Prove 2-divisibility of E'(Qbar) so every class in Sha(E'/Q)[2] is represented
--    by a locally constant 1-cocycle c' : G_Q -> E'[2].
-- 3. Restrict to G_K = fixingSubgroup K (finite kernel via Gal(K/Q)) and extract
--    Kummer square classes alpha_1, alpha_2, alpha_3 in K^x / (K^x)^2.
-- 4. Use local triviality at every good finite place w of K via the adic completion
--    K_w -> Q_p^bar and the explicit 2-descent identity X - e_j = w_j(R)^2 to show
--    v_w(alpha_j) is even for all w outside a finite bad set S.
-- 5. Deduce finiteness of K(S, 2) from Mathlib's finite ClassGroup and Dirichlet
--    unit theorem, hence finiteness of Sha(E'/Q)[2], yielding a finite spanning family.

namespace OMA.P_mo_402945_R2_H1

open OMA.S_mo_402945 WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical TensorProduct nonZeroDivisors

-- ============================================================================
-- Section 1: Basic Galois cohomology & admissible variable change (u = 1)
-- ============================================================================

private abbrev Cochain (E : WeierstrassCurve ℚ) := Galois → GeometricPoints E ℚ

private theorem point_map_mul (E : WeierstrassCurve ℚ) (g h : Galois)
    (P : GeometricPoints E ℚ) :
    Point.map (W' := E.toAffine) (g * h).toAlgHom P =
      Point.map (W' := E.toAffine) g.toAlgHom (Point.map (W' := E.toAffine) h.toAlgHom P) := by
  rw [Point.map_map]
  rfl

private theorem point_map_one (E : WeierstrassCurve ℚ) (P : GeometricPoints E ℚ) :
    Point.map (W' := E.toAffine) (1 : Galois).toAlgHom P = P := by
  cases P <;> rfl

private theorem algebraicClosure_rat_isAlgebraic :
    Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨p, hp0, hp⟩ := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
  refine ⟨p, hp0, ?_⟩
  have hmap : algebraMap ℚ (AlgebraicClosure ℚ) =
      @algebraMap ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) :=
    RingHom.ext_rat _ _
  rw [Polynomial.aeval_def, hmap]
  exact hp

private theorem isLocallyConstant_orbit (E : WeierstrassCurve ℚ) (P : GeometricPoints E ℚ) :
    IsLocallyConstant (fun g : Galois ↦ Point.map (W' := E.toAffine) g.toAlgHom P) := by
  cases P with
  | zero => exact IsLocallyConstant.const 0
  | some x y hxy =>
      let F : IntermediateField ℚ (AlgebraicClosure ℚ) :=
        IntermediateField.adjoin ℚ ({x, y} : Set (AlgebraicClosure ℚ))
      have : FiniteDimensional ℚ F :=
        IntermediateField.finiteDimensional_adjoin
          (fun z _ ↦ (algebraicClosure_rat_isAlgebraic.isAlgebraic z).isIntegral)
      let U : Set Galois :=
        (F.fixingSubgroup : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
      have hopen : IsOpen U := IntermediateField.fixingSubgroup_isOpen F
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g₀
      have hmem : (fun g : Galois ↦ g₀⁻¹ * g) ⁻¹' U ∈ nhds g₀ := by
        have hcont : Continuous (fun g : Galois ↦ g₀⁻¹ * g) := continuous_const.mul continuous_id
        exact (hopen.preimage hcont).mem_nhds (by
          change (g₀⁻¹ * g₀ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ∈ F.fixingSubgroup
          rw [inv_mul_cancel]
          exact F.fixingSubgroup.one_mem)
      filter_upwards [hmem] with g hg
      have hfix : ∀ z ∈ ({x, y} : Set (AlgebraicClosure ℚ)), (g₀⁻¹ * g).toAlgHom z = z := by
        intro z hz
        have hg' : (g₀⁻¹ * g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ∈ F.fixingSubgroup := hg
        exact (IntermediateField.mem_fixingSubgroup_iff F
          (g₀⁻¹ * g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)).mp hg' z
          (IntermediateField.subset_adjoin ℚ {x, y} hz)
      have hgx : g.toAlgHom x = g₀.toAlgHom x := by
        have h := congrArg g₀.toAlgHom (hfix x (by simp))
        have hcomp : g₀.toAlgHom ((g₀⁻¹ * g).toAlgHom x) = g.toAlgHom x := by
          change (g₀ * (g₀⁻¹ * g)).toAlgHom x = g.toAlgHom x
          rw [mul_inv_cancel_left]
        rw [hcomp] at h
        exact h
      have hgy : g.toAlgHom y = g₀.toAlgHom y := by
        have h := congrArg g₀.toAlgHom (hfix y (by simp))
        have hcomp : g₀.toAlgHom ((g₀⁻¹ * g).toAlgHom y) = g.toAlgHom y := by
          change (g₀ * (g₀⁻¹ * g)).toAlgHom y = g.toAlgHom y
          rw [mul_inv_cancel_left]
        rw [hcomp] at h
        exact h
      change Point.some _ _ _ = Point.some _ _ _
      simp [hgx, hgy]

private theorem isCoboundary_isCocycle {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : isCoboundary E c) : isCocycle E c := by
  obtain ⟨P, hP⟩ := h
  have hc : c = fun g ↦ Point.map (W' := E.toAffine) g.toAlgHom P - P := funext hP
  refine ⟨?_, fun g h' ↦ ?_⟩
  · rw [hc]
    exact (isLocallyConstant_orbit E P).comp₂ (IsLocallyConstant.const P) (· - ·)
  · rw [hP (g * h'), hP g, hP h', point_map_mul, map_sub]
    abel

private theorem isCocycle_sub {E : WeierstrassCurve ℚ} {c₁ c₂ : Cochain E}
    (h₁ : isCocycle E c₁) (h₂ : isCocycle E c₂) :
    isCocycle E (fun g ↦ c₁ g - c₂ g) := by
  refine ⟨h₁.1.comp₂ h₂.1 (· - ·), fun g h ↦ ?_⟩
  dsimp only
  rw [h₁.2 g h, h₂.2 g h, map_sub]
  abel

private theorem isCocycle_one {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : isCocycle E c) : c 1 = 0 := by
  have h1 := h.2 1 1
  rw [mul_one, point_map_one] at h1
  exact add_left_cancel (by rw [add_zero]; exact h1.symm)

private theorem isCocycle_inv {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : isCocycle E c) (σ : Galois) :
    Point.map (W' := E.toAffine) σ.toAlgHom (c σ⁻¹) = -c σ := by
  have h1 := h.2 σ σ⁻¹
  rw [mul_inv_cancel, isCocycle_one h] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

private theorem isCoboundary_sub {E : WeierstrassCurve ℚ} {c₁ c₂ : Cochain E}
    (h₁ : isCoboundary E c₁) (h₂ : isCoboundary E c₂) :
    isCoboundary E (fun g ↦ c₁ g - c₂ g) := by
  obtain ⟨P₁, hP₁⟩ := h₁
  obtain ⟨P₂, hP₂⟩ := h₂
  refine ⟨P₁ - P₂, fun g ↦ ?_⟩
  dsimp only
  rw [hP₁ g, hP₂ g, map_sub]
  abel

private theorem algHom_range_eq {K : Type} [Field K] [CharZero K]
    (i₁ i₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    ∃ σ : Galois, ∀ x, i₂ x = i₁ (σ.toAlgHom x) := by
  have hmem : ∀ (j₁ j₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) (x : AlgebraicClosure ℚ),
      ∃ r : AlgebraicClosure ℚ, j₁ r = j₂ x := by
    intro j₁ j₂ x
    have hint : IsIntegral ℚ x := (algebraicClosure_rat_isAlgebraic.isAlgebraic x).isIntegral
    set p : Polynomial ℚ := minpoly ℚ x
    have hsplit : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
    have hrootK : Polynomial.aeval (j₂ x) p = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hroot_map : (p.map (algebraMap ℚ (AlgebraicClosure K))).IsRoot (j₂ x) := by
      rw [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact hrootK
    have hcomp : algebraMap ℚ (AlgebraicClosure K) =
        j₁.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)) := by
      ext q
      exact (j₁.commutes q).symm
    have hprod := hsplit.eq_prod_roots_of_monic ((minpoly.monic hint).map _)
    have hmap_eq : p.map (algebraMap ℚ (AlgebraicClosure K)) =
        ((p.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.map
          (fun r ↦ Polynomial.X - Polynomial.C (j₁ r))).prod := by
      rw [hcomp, ← Polynomial.map_map]
      conv_lhs => rw [hprod]
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      apply congrArg Multiset.prod
      apply Multiset.map_congr rfl
      intro r _
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [Polynomial.IsRoot, hmap_eq] at hroot_map
    have hprod0 : (((p.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.map
        (fun r ↦ Polynomial.X - Polynomial.C (j₁ r))).prod).eval (j₂ x) = 0 := hroot_map
    rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
    obtain ⟨f, hf_mem, hq0⟩ := hprod0
    rw [Multiset.mem_map] at hf_mem
    obtain ⟨r, _, rfl⟩ := hf_mem
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact ⟨r, hq0.symm⟩
  let toFun : AlgebraicClosure ℚ → AlgebraicClosure ℚ :=
    fun x ↦ Classical.choose (hmem i₁ i₂ x)
  have hspec : ∀ x, i₁ (toFun x) = i₂ x := fun x ↦ Classical.choose_spec (hmem i₁ i₂ x)
  let φ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ :=
    { toFun := toFun
      map_one' := i₁.injective (by change i₁ (toFun 1) = i₁ 1; rw [hspec, map_one, map_one])
      map_mul' := fun a b ↦ i₁.injective (by
        change i₁ (toFun (a * b)) = i₁ (toFun a * toFun b)
        rw [hspec, map_mul, map_mul, hspec, hspec])
      map_zero' := i₁.injective (by change i₁ (toFun 0) = i₁ 0; rw [hspec, map_zero, map_zero])
      map_add' := fun a b ↦ i₁.injective (by
        change i₁ (toFun (a + b)) = i₁ (toFun a + toFun b)
        rw [hspec, map_add, map_add, hspec, hspec])
      commutes' := fun q ↦ i₁.injective (by
        change i₁ (toFun (algebraMap ℚ (AlgebraicClosure ℚ) q)) =
          i₁ (algebraMap ℚ (AlgebraicClosure ℚ) q)
        rw [hspec, i₁.commutes, i₂.commutes]) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ i₂.injective (by
      change i₂ a = i₂ b
      rw [← hspec a, ← hspec b]
      exact congrArg i₁ hab), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hmem i₂ i₁ y
    exact ⟨x, i₁.injective (by change i₁ (toFun x) = i₁ y; rw [hspec x, hx])⟩
  refine ⟨AlgEquiv.ofBijective φ hbij, fun x ↦ (hspec x).symm⟩

private theorem locallyTrivial_with_emb {E : WeierstrassCurve ℚ} {c : Cochain E}
    (hc : isCocycle E c) {K : Type} [Field K] [CharZero K]
    (hloc : locallyTrivial E c K)
    (i₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    ∃ P₂ : GeometricPoints E K,
      ∀ (g : Field.absoluteGaloisGroup K) (h : Galois),
        (∀ x, g.toAlgHom (i₂ x) = i₂ (h.toAlgHom x)) →
        Point.map (W' := E.toAffine) i₂ (c h) =
          Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) P₂ - P₂ := by
  obtain ⟨i₁, P₁, hP₁⟩ := hloc
  obtain ⟨σ, hσ⟩ := algHom_range_eq i₁ i₂
  have hi₂_eq : i₂ = i₁.comp σ.toAlgHom := by ext x; exact hσ x
  refine ⟨P₁ + Point.map (W' := E.toAffine) i₁ (c σ), fun g h hgh ↦ ?_⟩
  have hcompat : ∀ x, g.toAlgHom (i₁ x) = i₁ ((σ * h * σ⁻¹).toAlgHom x) := by
    intro x
    have h1 := hgh (σ⁻¹.toAlgHom x)
    rw [hσ (σ⁻¹.toAlgHom x), hσ (h.toAlgHom (σ⁻¹.toAlgHom x))] at h1
    have hleft : σ.toAlgHom (σ⁻¹.toAlgHom x) = x := by
      change (σ * σ⁻¹).toAlgHom x = x; rw [mul_inv_cancel]; rfl
    have hright : σ.toAlgHom (h.toAlgHom (σ⁻¹.toAlgHom x)) = (σ * h * σ⁻¹).toAlgHom x := rfl
    rw [hleft, hright] at h1
    exact h1
  have hbase := hP₁ g (σ * h * σ⁻¹) hcompat
  have hcoc : c (σ * h * σ⁻¹) =
      Point.map (W' := E.toAffine) σ.toAlgHom (c h) + c σ -
        Point.map (W' := E.toAffine) (σ * h * σ⁻¹).toAlgHom (c σ) := by
    have h1 := hc.2 (σ * h) σ⁻¹
    have h2 := hc.2 σ h
    rw [h2] at h1
    have h3 : Point.map (W' := E.toAffine) (σ * h).toAlgHom (c σ⁻¹) =
        -Point.map (W' := E.toAffine) (σ * h * σ⁻¹).toAlgHom (c σ) := by
      rw [← map_neg, ← isCocycle_inv hc σ, ← point_map_mul]
      have hmul : σ * h * σ⁻¹ * σ = σ * h := by group
      rw [hmul]
    rw [h3] at h1
    rw [h1]
    abel
  have hcomm_map :
      Point.map (W' := E.toAffine) i₁
        (Point.map (W' := E.toAffine) (σ * h * σ⁻¹).toAlgHom (c σ)) =
      Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ)
        (Point.map (W' := E.toAffine) i₁ (c σ)) := by
    have h1 : Point.map (W' := E.toAffine) i₁
          (Point.map (W' := E.toAffine) (σ * h * σ⁻¹).toAlgHom (c σ)) =
        Point.map (W' := E.toAffine) (i₁.comp (σ * h * σ⁻¹).toAlgHom) (c σ) :=
      Point.map_map _ _ (c σ)
    have h2 : Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ)
          (Point.map (W' := E.toAffine) i₁ (c σ)) =
        Point.map (W' := E.toAffine) ((g.toAlgHom.restrictScalars ℚ).comp i₁) (c σ) :=
      Point.map_map _ _ (c σ)
    rw [h1, h2]
    have hhom : i₁.comp (σ * h * σ⁻¹).toAlgHom = (g.toAlgHom.restrictScalars ℚ).comp i₁ := by
      ext x; exact (hcompat x).symm
    exact congrArg (fun f ↦ Point.map (W' := E.toAffine) f (c σ)) hhom
  have hstep := congrArg (Point.map (W' := E.toAffine) i₁) hcoc
  rw [map_sub, map_add, hcomm_map, hbase] at hstep
  have hmap_ch : Point.map (W' := E.toAffine) i₂ (c h) =
      Point.map (W' := E.toAffine) i₁ (Point.map (W' := E.toAffine) σ.toAlgHom (c h)) := by
    rw [hi₂_eq]
    exact (Point.map_map _ _ (c h)).symm
  rw [hmap_ch, map_add]
  have hcancel : Point.map (W' := E.toAffine) i₁ (Point.map (W' := E.toAffine) σ.toAlgHom (c h)) =
      (Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) P₁ - P₁) +
      (Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ)
        (Point.map (W' := E.toAffine) i₁ (c σ)) - Point.map (W' := E.toAffine) i₁ (c σ)) := by
    have hs := eq_sub_of_add_eq (add_eq_of_eq_sub hstep.symm)
    rw [← hs]
    abel
  rw [hcancel]
  abel

private theorem locallyTrivial_sub_coboundary {E : WeierstrassCurve ℚ} {c : Cochain E}
    (P : GeometricPoints E ℚ) {K : Type} [Field K] [CharZero K]
    (hloc : locallyTrivial E c K) :
    locallyTrivial E (fun g ↦ c g - (Point.map (W' := E.toAffine) g.toAlgHom P - P)) K := by
  obtain ⟨i, Q, hQ⟩ := hloc
  refine ⟨i, Q - Point.map (W' := E.toAffine) i P, fun g h hgh ↦ ?_⟩
  dsimp only
  have hcomm : Point.map (W' := E.toAffine) i (Point.map (W' := E.toAffine) h.toAlgHom P) =
      Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ)
        (Point.map (W' := E.toAffine) i P) := by
    have h1 : Point.map (W' := E.toAffine) i (Point.map (W' := E.toAffine) h.toAlgHom P) =
        Point.map (W' := E.toAffine) (i.comp h.toAlgHom) P := Point.map_map _ _ P
    have h2 : Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ)
          (Point.map (W' := E.toAffine) i P) =
        Point.map (W' := E.toAffine) ((g.toAlgHom.restrictScalars ℚ).comp i) P :=
      Point.map_map _ _ P
    rw [h1, h2]
    have hhom : i.comp h.toAlgHom = (g.toAlgHom.restrictScalars ℚ).comp i := by
      ext x; exact (hgh x).symm
    exact congrArg (fun f ↦ Point.map (W' := E.toAffine) f P) hhom
  rw [map_sub, map_sub, hQ g h hgh, hcomm, map_sub]
  abel

-- Admissible variable change with u = 1 induces a Galois-equivariant AddEquiv on points.

section VariableChangePoints

variable {F : Type*} [Field F]

private lemma varChange_equation_iff (W : WeierstrassCurve F)
    (C : VariableChange F) (hu : C.u = 1) (x y : F) :
    (C • W).toAffine.Equation x y ↔ W.toAffine.Equation (x + C.r) (y + C.s * x + C.t) := by
  simp only [Affine.equation_iff, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, hu, inv_one, Units.val_one, one_pow, one_mul]
  constructor <;> intro h <;> linear_combination h

private lemma varChange_nonsingular_iff (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) (hu : C.u = 1) (x y : F) :
    (C • W).toAffine.Nonsingular x y ↔ W.toAffine.Nonsingular (x + C.r) (y + C.s * x + C.t) := by
  haveI : (C • W).IsElliptic := inferInstance
  rw [← (C • W).toAffine.equation_iff_nonsingular, ← W.toAffine.equation_iff_nonsingular]
  exact varChange_equation_iff W C hu x y

private lemma varChange_negY (W : WeierstrassCurve F)
    (C : VariableChange F) (hu : C.u = 1) (x y : F) :
    (C • W).toAffine.negY x y + C.s * x + C.t =
      W.toAffine.negY (x + C.r) (y + C.s * x + C.t) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, hu, inv_one, Units.val_one,
    one_pow, one_mul]
  ring

private lemma varChange_slope (W : WeierstrassCurve F)
    (C : VariableChange F) (hu : C.u = 1) (x₁ x₂ y₁ y₂ : F)
    (heq₁ : (C • W).toAffine.Equation x₁ y₁) (heq₂ : (C • W).toAffine.Equation x₂ y₂)
    (h : ¬ (x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s =
      W.toAffine.slope (x₁ + C.r) (x₂ + C.r) (y₁ + C.s * x₁ + C.t) (y₂ + C.s * x₂ + C.t) := by
  unfold Affine.slope
  by_cases h12 : x₁ = x₂
  · subst h12
    have hny : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun heq ↦ h ⟨rfl, heq⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne heq₁ heq₂ rfl hny
    subst hy12
    have hny' : y₁ + C.s * x₁ + C.t ≠ W.toAffine.negY (x₁ + C.r) (y₁ + C.s * x₁ + C.t) := by
      intro heq
      apply hny
      rw [← varChange_negY W C hu x₁ y₁] at heq
      linear_combination heq
    simp only [↓reduceIte, hny, hny']
    have hden1 : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hny
    have hden2 : y₁ + C.s * x₁ + C.t - W.toAffine.negY (x₁ + C.r) (y₁ + C.s * x₁ + C.t) ≠ 0 :=
      sub_ne_zero.mpr hny'
    rw [div_add' _ _ _ hden1, div_eq_div_iff hden1 hden2]
    simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, hu, inv_one, Units.val_one, one_pow, one_mul]
    ring
  · have h12' : x₁ + C.r ≠ x₂ + C.r := fun heq ↦ h12 (add_right_cancel heq)
    simp only [h12, h12', ↓reduceIte]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h12
    have hsub' : (x₁ + C.r) - (x₂ + C.r) ≠ 0 := by convert hsub using 1; ring
    rw [div_add' _ _ _ hsub, div_eq_div_iff hsub hsub']
    ring

private lemma varChange_addX (W : WeierstrassCurve F)
    (C : VariableChange F) (hu : C.u = 1) (x₁ x₂ L : F) :
    (C • W).toAffine.addX x₁ x₂ L + C.r =
      W.toAffine.addX (x₁ + C.r) (x₂ + C.r) (L + C.s) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, hu, inv_one, Units.val_one,
    one_pow, one_mul]
  ring

private lemma varChange_addY (W : WeierstrassCurve F)
    (C : VariableChange F) (hu : C.u = 1) (x₁ x₂ y₁ L : F) :
    (C • W).toAffine.addY x₁ x₂ y₁ L + C.s * (C • W).toAffine.addX x₁ x₂ L + C.t =
      W.toAffine.addY (x₁ + C.r) (x₂ + C.r) (y₁ + C.s * x₁ + C.t) (L + C.s) := by
  simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, hu, inv_one, Units.val_one, one_pow, one_mul]
  ring

private noncomputable def varChangePointHom (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) (hu : C.u = 1) : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (x + C.r) (y + C.s * x + C.t)
        ((varChange_nonsingular_iff W C hu x y).mp h)
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero =>
      change (match (0 : (C • W).toAffine.Point) + Q with
        | .zero => .zero
        | .some x y h => .some (x + C.r) (y + C.s * x + C.t) _) =
        (0 : W.toAffine.Point) + (match Q with
        | .zero => .zero
        | .some x y h => .some (x + C.r) (y + C.s * x + C.t) _)
      rw [zero_add, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [show Point.some x₁ y₁ h₁ + Point.zero = Point.some x₁ y₁ h₁ from add_zero _]
        exact (add_zero _).symm
      | some x₂ y₂ h₂ =>
        by_cases hvert : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
        · rcases hvert with ⟨hx, hy⟩
          have hx' : x₁ + C.r = x₂ + C.r := by rw [hx]
          have hy' : y₁ + C.s * x₁ + C.t = W.toAffine.negY (x₂ + C.r) (y₂ + C.s * x₂ + C.t) := by
            rw [hx, hy, varChange_negY W C hu x₂ y₂]
          change (match Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ with
            | .zero => .zero
            | .some x y h => .some (x + C.r) (y + C.s * x + C.t) _) =
            Point.some (x₁ + C.r) (y₁ + C.s * x₁ + C.t) _ +
            Point.some (x₂ + C.r) (y₂ + C.s * x₂ + C.t) _
          rw [Point.add_of_Y_eq hx hy, Point.add_of_Y_eq hx' hy']
          rfl
        · have hvert' : ¬ (x₁ + C.r = x₂ + C.r ∧
              y₁ + C.s * x₁ + C.t = W.toAffine.negY (x₂ + C.r) (y₂ + C.s * x₂ + C.t)) := by
            rintro ⟨hx', hy'⟩
            have hx : x₁ = x₂ := add_right_cancel hx'
            rw [hx, ← varChange_negY W C hu x₂ y₂] at hy'
            exact hvert ⟨hx, by linear_combination hy'⟩
          change (match Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ with
            | .zero => .zero
            | .some x y h => .some (x + C.r) (y + C.s * x + C.t) _) =
            Point.some (x₁ + C.r) (y₁ + C.s * x₁ + C.t) _ +
            Point.some (x₂ + C.r) (y₂ + C.s * x₂ + C.t) _
          rw [Point.add_some hvert, Point.add_some hvert']
          simp only [Point.some.injEq]
          rw [← varChange_slope W C hu x₁ x₂ y₁ y₂ h₁.1 h₂.1 hvert]
          exact ⟨varChange_addX W C hu x₁ x₂ _, varChange_addY W C hu x₁ x₂ y₁ _⟩

private noncomputable def pointCastEquiv {W₁ W₂ : WeierstrassCurve F} (heq : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst heq
  exact AddEquiv.refl _

private lemma pointCastEquiv_some {W₁ W₂ : WeierstrassCurve F} (heq : W₁ = W₂)
    (x y : F) (h : W₁.toAffine.Nonsingular x y) :
    pointCastEquiv heq (Point.some x y h) = Point.some x y (heq ▸ h) := by
  subst heq
  rfl

private noncomputable def varChangePointEquiv (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) (hu : C.u = 1) : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  let huinv : C⁻¹.u = 1 := by
    change C.u⁻¹ = 1; rw [hu, inv_one]
  let fwd := varChangePointHom W C hu
  let bwd : W.toAffine.Point →+ (C • W).toAffine.Point :=
    (varChangePointHom (C • W) C⁻¹ huinv).comp
      (pointCastEquiv (by rw [inv_smul_smul])).toAddMonoidHom
  { toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add
    left_inv := by
      intro P
      cases P with
      | zero =>
        change bwd (fwd 0) = 0
        rw [map_zero, map_zero]
      | some x y h =>
        simp only [fwd, bwd, AddMonoidHom.comp_apply, varChangePointHom,
          AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [pointCastEquiv_some]
        simp only [Point.some.injEq]
        have hinvr : C⁻¹.r = -C.r := by simp [VariableChange.inv_def, hu]
        have hinvs : C⁻¹.s = -C.s := by simp [VariableChange.inv_def, hu]
        have hinvt : C⁻¹.t = (C.r * C.s - C.t) := by simp [VariableChange.inv_def, hu]
        rw [hinvr, hinvs, hinvt]
        exact ⟨by ring, by ring⟩
    right_inv := by
      intro P
      cases P with
      | zero =>
        change fwd (bwd 0) = 0
        rw [map_zero, map_zero]
      | some x y h =>
        simp only [fwd, bwd, AddMonoidHom.comp_apply, varChangePointHom,
          AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [pointCastEquiv_some]
        simp only [Point.some.injEq]
        have hinvr : C⁻¹.r = -C.r := by simp [VariableChange.inv_def, hu]
        have hinvs : C⁻¹.s = -C.s := by simp [VariableChange.inv_def, hu]
        have hinvt : C⁻¹.t = (C.r * C.s - C.t) := by simp [VariableChange.inv_def, hu]
        rw [hinvr, hinvs, hinvt]
        exact ⟨by ring, by ring⟩ }

private lemma baseChange_isElliptic (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (L : Type*) [CommRing L] [Algebra ℚ L] : (E.baseChange L).IsElliptic := by
  change (E.map (algebraMap ℚ L)).IsElliptic
  infer_instance

private lemma varChange_baseChange_eq (E : WeierstrassCurve ℚ) (C : VariableChange ℚ)
    (L : Type*) [CommRing L] [Algebra ℚ L] :
    (C • E).baseChange L = C.baseChange L • (E.baseChange L) := by
  exact (WeierstrassCurve.map_variableChange E C (algebraMap ℚ L)).symm

private noncomputable def varChangeGeomEquiv (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) (hu : C.u = 1) (K : Type) [Field K] [CharZero K] :
    GeometricPoints (C • E) K ≃+ GeometricPoints E K :=
  letI : (E.baseChange (AlgebraicClosure K)).IsElliptic := baseChange_isElliptic E (AlgebraicClosure K)
  (pointCastEquiv (varChange_baseChange_eq E C (AlgebraicClosure K))).trans
    (varChangePointEquiv (E.baseChange (AlgebraicClosure K)) (C.baseChange (AlgebraicClosure K)) (by
      change Units.map (algebraMap ℚ (AlgebraicClosure K)).toMonoidHom C.u = 1
      rw [hu, map_one]))

private lemma varChangeGeomEquiv_comm (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) (hu : C.u = 1)
    {K₁ K₂ : Type} [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    (f : AlgebraicClosure K₁ →ₐ[ℚ] AlgebraicClosure K₂) (P : GeometricPoints (C • E) K₁) :
    Point.map (W' := E.toAffine) f (varChangeGeomEquiv E C hu K₁ P) =
      varChangeGeomEquiv E C hu K₂ (Point.map (W' := (C • E).toAffine) f P) := by
  cases P with
  | zero =>
    change Point.map (W' := E.toAffine) f (varChangeGeomEquiv E C hu K₁ 0) =
      varChangeGeomEquiv E C hu K₂ (Point.map (W' := (C • E).toAffine) f 0)
    simp [map_zero]
  | some x y h =>
    simp only [varChangeGeomEquiv, AddEquiv.trans_apply, Point.map_some]
    rw [pointCastEquiv_some (varChange_baseChange_eq E C (AlgebraicClosure K₁)),
      pointCastEquiv_some (varChange_baseChange_eq E C (AlgebraicClosure K₂))]
    simp only [varChangePointEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, varChangePointHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.map_some, Point.some.injEq]
    change f (x + algebraMap ℚ (AlgebraicClosure K₁) C.r) =
        f x + algebraMap ℚ (AlgebraicClosure K₂) C.r ∧
      f (y + algebraMap ℚ (AlgebraicClosure K₁) C.s * x +
          algebraMap ℚ (AlgebraicClosure K₁) C.t) =
        f y + algebraMap ℚ (AlgebraicClosure K₂) C.s * f x +
          algebraMap ℚ (AlgebraicClosure K₂) C.t
    simp [map_add, map_mul]

private lemma inShaTwo_iff_of_equiv {E₁ E₂ : WeierstrassCurve ℚ}
    (e : ∀ (K : Type) [Field K] [CharZero K], GeometricPoints E₁ K ≃+ GeometricPoints E₂ K)
    (he_comm : ∀ {K₁ K₂ : Type} [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
      (f : AlgebraicClosure K₁ →ₐ[ℚ] AlgebraicClosure K₂) (P : GeometricPoints E₁ K₁),
      Point.map (W' := E₂.toAffine) f (e K₁ P) = e K₂ (Point.map (W' := E₁.toAffine) f P))
    (c : Cochain E₁) :
    inShaTwo E₁ c ↔ inShaTwo E₂ (fun g ↦ e ℚ (c g)) := by
  have heQ_comm : ∀ (g : Galois) (P : GeometricPoints E₁ ℚ),
      Point.map (W' := E₂.toAffine) g.toAlgHom (e ℚ P) =
        e ℚ (Point.map (W' := E₁.toAffine) g.toAlgHom P) :=
    fun g P ↦ he_comm g.toAlgHom P
  have hcoc : isCocycle E₁ c ↔ isCocycle E₂ (fun g ↦ e ℚ (c g)) := by
    constructor
    · rintro ⟨hlc, hmul⟩
      refine ⟨hlc.comp (e ℚ), fun g h ↦ ?_⟩
      dsimp only
      rw [hmul g h, map_add, heQ_comm]
    · rintro ⟨hlc, hmul⟩
      refine ⟨?_, fun g h ↦ (e ℚ).injective ?_⟩
      · have h1 := hlc.comp (e ℚ).symm
        have heq : (⇑(e ℚ).symm ∘ fun g ↦ e ℚ (c g)) = c := by
          ext g; exact (e ℚ).symm_apply_apply (c g)
        rwa [heq] at h1
      · have h1 := hmul g h
        dsimp only at h1
        rw [h1, map_add, heQ_comm]
  have hcob : ∀ d : Cochain E₁,
      isCoboundary E₁ d ↔ isCoboundary E₂ (fun g ↦ e ℚ (d g)) := by
    intro d
    constructor
    · rintro ⟨P, hP⟩
      refine ⟨e ℚ P, fun g ↦ ?_⟩
      dsimp only
      rw [hP g, map_sub, heQ_comm]
    · rintro ⟨Q, hQ⟩
      refine ⟨(e ℚ).symm Q, fun g ↦ (e ℚ).injective ?_⟩
      have h1 := hQ g
      dsimp only at h1
      rw [h1, map_sub, ← heQ_comm, (e ℚ).apply_symm_apply]
  have hloc : ∀ (K : Type) [Field K] [CharZero K],
      locallyTrivial E₁ c K ↔ locallyTrivial E₂ (fun g ↦ e ℚ (c g)) K := by
    intro K _ _
    constructor
    · rintro ⟨i, P, hP⟩
      refine ⟨i, e K P, fun g h hgh ↦ ?_⟩
      dsimp only
      rw [he_comm i (c h), hP g h hgh, map_sub, he_comm (g.toAlgHom.restrictScalars ℚ) P]
    · rintro ⟨i, Q, hQ⟩
      refine ⟨i, (e K).symm Q, fun g h hgh ↦ (e K).injective ?_⟩
      have h1 := hQ g h hgh
      dsimp only at h1
      rw [← he_comm i (c h), h1, map_sub,
        ← he_comm (g.toAlgHom.restrictScalars ℚ) ((e K).symm Q), (e K).apply_symm_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hcoc.mp h1, (hloc ℝ).mp h2, fun p _ ↦ (hloc (Padic p)).mp (h3 p), ?_⟩
    have h4' := (hcob (fun g ↦ c g + c g)).mp h4
    simpa [map_add] using h4'
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hcoc.mpr h1, (hloc ℝ).mpr h2, fun p _ ↦ (hloc (Padic p)).mpr (h3 p), ?_⟩
    apply (hcob (fun g ↦ c g + c g)).mpr
    simpa [map_add] using h4

private lemma varChange_inShaTwo_iff (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) (hu : C.u = 1) (c : Cochain (C • E)) :
    inShaTwo (C • E) c ↔ inShaTwo E (fun g ↦ varChangeGeomEquiv E C hu ℚ (c g)) :=
  inShaTwo_iff_of_equiv (fun K _ _ ↦ varChangeGeomEquiv E C hu K)
    (fun f P ↦ varChangeGeomEquiv_comm E C hu f P) c

lemma H1_of_shortNF (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hshort : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] [E'.IsShortNF],
      ∃ (m : ℕ) (b : Fin m → Cochain E'),
        (∀ j, inShaTwo E' (b j)) ∧
        ∀ c, inShaTwo E' c → ∃ S : Finset (Fin m),
          isCoboundary E' (fun g ↦ c g - ∑ j ∈ S, b j g)) :
    ∃ (m : ℕ) (b : Fin m → Cochain E),
      (∀ j, inShaTwo E (b j)) ∧
      ∀ c, inShaTwo E c → ∃ S : Finset (Fin m),
        isCoboundary E (fun g ↦ c g - ∑ j ∈ S, b j g) := by
  let C : VariableChange ℚ := E.toShortNF
  have hu : C.u = 1 := by
    simp [C, WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF, VariableChange.mul_def]
  let E' := C • E
  haveI : E'.IsElliptic := inferInstance
  haveI : E'.IsShortNF := E.toShortNF_spec
  obtain ⟨m, b', hb', hspan'⟩ := hshort E'
  let e := varChangeGeomEquiv E C hu ℚ
  refine ⟨m, fun j g ↦ e (b' j g), fun j ↦ (varChange_inShaTwo_iff E C hu (b' j)).mp (hb' j), ?_⟩
  intro c hc
  let c' : Cochain E' := fun g ↦ e.symm (c g)
  have hc' : inShaTwo E' c' := by
    rw [varChange_inShaTwo_iff E C hu c']
    have heq : (fun g ↦ e (c' g)) = c := by ext g; exact e.apply_symm_apply (c g)
    change inShaTwo E (fun g ↦ e (c' g))
    rw [heq]
    exact hc
  obtain ⟨S, P', hP'⟩ := hspan' c' hc'
  refine ⟨S, e P', fun g ↦ ?_⟩
  dsimp only
  have h1 := congrArg e (hP' g)
  dsimp only [c'] at h1
  simp only [map_sub, map_sum, e.apply_symm_apply] at h1
  rw [h1]
  congr 1
  exact (varChangeGeomEquiv_comm E C hu g.toAlgHom P').symm

end VariableChangePoints

-- ============================================================================
-- Section 2: Short Weierstrass geometry (roots, 2-torsion, 2-divisibility,
--            and explicit 2-descent identities)
-- ============================================================================

section ShortWeierstrass

variable {L : Type*} [Field L] [CharZero L]

private lemma shortNF_baseChange_isShortNF (E : WeierstrassCurve ℚ) [E.IsShortNF]
    (L : Type*) [CommRing L] [Algebra ℚ L] :
    (E.baseChange L).IsShortNF :=
  ⟨by simp [WeierstrassCurve.baseChange, E.a₁_of_isShortNF],
   by simp [WeierstrassCurve.baseChange, E.a₂_of_isShortNF],
   by simp [WeierstrassCurve.baseChange, E.a₃_of_isShortNF]⟩

private lemma shortNF_equation_iff (W : WeierstrassCurve L) [W.IsShortNF] (x y : L) :
    W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
  simp only [Affine.equation_iff, W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF]
  constructor <;> intro h <;> linear_combination h

private lemma shortNF_negY (W : WeierstrassCurve L) [W.IsShortNF] (x y : L) :
    W.toAffine.negY x y = -y := by
  simp [Affine.negY, W.a₁_of_isShortNF, W.a₃_of_isShortNF]

private lemma shortNF_Δ_ne_zero (W : WeierstrassCurve L) [W.IsElliptic] [W.IsShortNF] :
    4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
  intro h
  have hΔ : W.Δ ≠ 0 := W.Δ'.ne_zero
  apply hΔ
  rw [WeierstrassCurve.Δ_of_isShortNF]
  linear_combination -16 * h

private lemma shortNF_cubic_roots (W : WeierstrassCurve L) [W.IsElliptic] [W.IsShortNF]
    [IsAlgClosed L] :
    ∃ e₁ e₂ e₃ : L,
      e₁ + e₂ + e₃ = 0 ∧
      e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
      ∀ x : L, x ^ 3 + W.a₄ * x + W.a₆ = (x - e₁) * (x - e₂) * (x - e₃) := by
  let f : Polynomial L := Polynomial.X ^ 3 + Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆
  have hmon : f.Monic := by
    have hdeg1 : (Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆).degree <
        (Polynomial.X ^ 3 : Polynomial L).degree := by
      compute_degree!
    rw [show f = Polynomial.X ^ 3 + (Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆) by ring]
    exact (Polynomial.monic_X_pow 3).add_of_left hdeg1
  have hdeg : f.natDegree = 3 := by
    have hdeg1 : (Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆).natDegree < 3 := by
      compute_degree!
    rw [show f = Polynomial.X ^ 3 + (Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆) by ring]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hdeg1)]
    simp
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = 3 := by
    rw [← hdeg]
    exact Polynomial.Splits.natDegree_eq_card_roots hsplit |>.symm
  obtain ⟨e₁, e₂, e₃, hroots⟩ : ∃ a b c : L, f.roots = {a, b, c} := by
    rcases Multiset.card_eq_three.mp hcard with ⟨a, b, c, h⟩
    exact ⟨a, b, c, h⟩
  have hprod : f = (Polynomial.X - Polynomial.C e₁) *
      (Polynomial.X - Polynomial.C e₂) * (Polynomial.X - Polynomial.C e₃) := by
    have h := hsplit.eq_prod_roots_of_monic hmon
    rw [hroots] at h
    simpa [mul_assoc] using h
  have heval : ∀ x : L, x ^ 3 + W.a₄ * x + W.a₆ = (x - e₁) * (x - e₂) * (x - e₃) := by
    intro x
    have := congrArg (Polynomial.eval x) hprod
    simpa [f] using this
  have hsum : e₁ + e₂ + e₃ = 0 := by
    have h1 := heval 1
    have hm1 := heval (-1)
    have h0 := heval 0
    linear_combination (h1 + hm1 - 2 * h0) / 2
  have ha4 : W.a₄ = e₁ * e₂ + e₂ * e₃ + e₁ * e₃ := by
    have h1 := heval 1
    have hm1 := heval (-1)
    linear_combination (h1 - hm1) / 2
  have ha6 : W.a₆ = -(e₁ * e₂ * e₃) := by
    have h0 := heval 0
    linear_combination h0
  have hdisc : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := shortNF_Δ_ne_zero W
  have he₃ : e₃ = -(e₁ + e₂) := by linear_combination hsum
  have hprod_ne : (e₁ - e₂) * (e₂ - e₃) * (e₁ - e₃) ≠ 0 := by
    intro h0
    apply hdisc
    rw [ha4, ha6, he₃]
    rw [he₃] at h0
    have hid : 4 * (e₁ * e₂ + e₂ * -(e₁ + e₂) + e₁ * -(e₁ + e₂)) ^ 3 +
        27 * (-(e₁ * e₂ * -(e₁ + e₂))) ^ 2 =
        -((e₁ - e₂) * (e₂ - -(e₁ + e₂)) * (e₁ - -(e₁ + e₂))) ^ 2 := by ring
    rw [hid, h0]
    ring
  refine ⟨e₁, e₂, e₃, hsum, ?_, ?_, ?_, heval⟩
  · exact fun h ↦ hprod_ne (by simp [h])
  · exact fun h ↦ hprod_ne (by simp [h])
  · exact fun h ↦ hprod_ne (by simp [h])

private lemma shortNF_two_torsion_iff (W : WeierstrassCurve L) [W.IsElliptic] [W.IsShortNF]
    (P : W.toAffine.Point) :
    P + P = 0 ↔ P = 0 ∨ ∃ x h, P = Point.some x 0 h := by
  cases P with
  | zero =>
    change (0 : W.toAffine.Point) + 0 = 0 ↔ (0 : W.toAffine.Point) = 0 ∨ _
    simp
  | some x y h =>
    constructor
    · intro h2
      right
      by_cases hy : y = 0
      · subst hy; exact ⟨x, h, rfl⟩
      · exfalso
        have hny : y ≠ W.toAffine.negY x y := by
          rw [shortNF_negY]; intro heq; apply hy; linear_combination heq / 2
        have hne : ¬ (x = x ∧ y = W.toAffine.negY x y) := fun ⟨_, hh⟩ ↦ hny hh
        rw [Point.add_some hne] at h2
        cases h2
    · rintro (h0 | ⟨x', h', heq⟩)
      · cases h0
      · rcases Point.some.injEq _ _ _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩
        exact Point.add_of_Y_eq rfl (by rw [shortNF_negY, neg_zero])

private lemma shortNF_double_formula (W : WeierstrassCurve L) [W.IsElliptic] [W.IsShortNF]
    (x y : L) (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ h2, Point.some x y h + Point.some x y h =
      Point.some ((3 * x ^ 2 + W.a₄) ^ 2 / (4 * y ^ 2) - 2 * x)
        (-(((3 * x ^ 2 + W.a₄) / (2 * y)) *
          (((3 * x ^ 2 + W.a₄) ^ 2 / (4 * y ^ 2) - 2 * x) - x) + y)) h2 := by
  have hny : y ≠ W.toAffine.negY x y := by
    rw [shortNF_negY]; intro heq; apply hy; linear_combination heq / 2
  have hne : ¬ (x = x ∧ y = W.toAffine.negY x y) := fun ⟨_, hh⟩ ↦ hny hh
  rw [Point.add_some hne]
  have hsl : W.toAffine.slope x x y y = (3 * x ^ 2 + W.a₄) / (2 * y) := by
    have hny' : y ≠ -y := by rwa [shortNF_negY] at hny
    unfold Affine.slope
    simp only [↓reduceIte, hny', shortNF_negY, W.a₁_of_isShortNF, W.a₂_of_isShortNF]
    have h2y : (2 : L) * y ≠ 0 := mul_ne_zero two_ne_zero hy
    have hden : y - -y ≠ 0 := by convert h2y using 1; ring
    rw [div_eq_div_iff hden h2y]
    ring
  have hx : W.toAffine.addX x x (W.toAffine.slope x x y y) =
      (3 * x ^ 2 + W.a₄) ^ 2 / (4 * y ^ 2) - 2 * x := by
    rw [hsl]
    simp only [Affine.addX, W.a₁_of_isShortNF, W.a₂_of_isShortNF]
    have h2y : (2 : L) * y ≠ 0 := mul_ne_zero two_ne_zero hy
    field_simp [h2y]
    ring
  have hy' : W.toAffine.addY x x y (W.toAffine.slope x x y y) =
      -(((3 * x ^ 2 + W.a₄) / (2 * y)) *
        (((3 * x ^ 2 + W.a₄) ^ 2 / (4 * y ^ 2) - 2 * x) - x) + y) := by
    simp only [Affine.addY, Affine.negAddY, shortNF_negY]
    rw [hx, hsl]
  have hns2 : W.toAffine.Nonsingular ((3 * x ^ 2 + W.a₄) ^ 2 / (4 * y ^ 2) - 2 * x)
      (-(((3 * x ^ 2 + W.a₄) / (2 * y)) *
        (((3 * x ^ 2 + W.a₄) ^ 2 / (4 * y ^ 2) - 2 * x) - x) + y)) := by
    rw [← hy', ← hx]
    exact Affine.nonsingular_add h h hne
  refine ⟨hns2, ?_⟩
  simp only [Point.some.injEq]
  exact ⟨hx, hy'⟩

private lemma shortNF_two_divisible (W : WeierstrassCurve L) [W.IsElliptic] [W.IsShortNF]
    [IsAlgClosed L] (Q : W.toAffine.Point) :
    ∃ R : W.toAffine.Point, R + R = Q := by
  cases Q with
  | zero => exact ⟨0, by change (0 : W.toAffine.Point) + 0 = 0; simp⟩
  | some x₀ y₀ h₀ =>
    let g : Polynomial L :=
      Polynomial.X ^ 4 - Polynomial.C (4 * x₀) * Polynomial.X ^ 3 -
      Polynomial.C (2 * W.a₄) * Polynomial.X ^ 2 -
      Polynomial.C (4 * W.a₄ * x₀ + 8 * W.a₆) * Polynomial.X +
      Polynomial.C (W.a₄ ^ 2 - 4 * W.a₆ * x₀)
    have hdeg_lt : (-Polynomial.C (4 * x₀) * Polynomial.X ^ 3 -
        Polynomial.C (2 * W.a₄) * Polynomial.X ^ 2 -
        Polynomial.C (4 * W.a₄ * x₀ + 8 * W.a₆) * Polynomial.X +
        Polynomial.C (W.a₄ ^ 2 - 4 * W.a₆ * x₀)).degree < (Polynomial.X ^ 4 : Polynomial L).degree := by
      compute_degree!
    have hdeg : g.degree = 4 := by
      have hg : g = Polynomial.X ^ 4 + (-Polynomial.C (4 * x₀) * Polynomial.X ^ 3 -
          Polynomial.C (2 * W.a₄) * Polynomial.X ^ 2 -
          Polynomial.C (4 * W.a₄ * x₀ + 8 * W.a₆) * Polynomial.X +
          Polynomial.C (W.a₄ ^ 2 - 4 * W.a₆ * x₀)) := by ring
      rw [hg, Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt]
      simp
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g (by rw [hdeg]; decide)
    have hg_eval : (3 * x ^ 2 + W.a₄) ^ 2 - 4 * (x₀ + 2 * x) * (x ^ 3 + W.a₄ * x + W.a₆) = 0 := by
      have h1 : g.eval x = 0 := hx
      simp only [g, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h1
      linear_combination h1
    have hfx_ne : x ^ 3 + W.a₄ * x + W.a₆ ≠ 0 := by
      intro hfx0
      have hder0 : 3 * x ^ 2 + W.a₄ = 0 := by
        have hsq : (3 * x ^ 2 + W.a₄) ^ 2 = 0 := by rw [hfx0] at hg_eval; linear_combination hg_eval
        exact sq_eq_zero_iff.mp hsq
      have ha4_eq : W.a₄ = -(3 * x ^ 2) := by linear_combination hder0
      have ha6_eq : W.a₆ = 2 * x ^ 3 := by linear_combination hfx0 - x * hder0
      apply shortNF_Δ_ne_zero W
      rw [ha4_eq, ha6_eq]
      ring
    obtain ⟨y, hy2⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + W.a₄ * x + W.a₆) (by norm_num : 0 < 2)
    have hy_ne : y ≠ 0 := by
      intro hy0; rw [hy0] at hy2; simp at hy2; exact hfx_ne hy2.symm
    have hns : W.toAffine.Nonsingular x y := by
      rw [← W.toAffine.equation_iff_nonsingular, shortNF_equation_iff]
      exact hy2
    obtain ⟨h2, hdbl⟩ := shortNF_double_formula W x y hns hy_ne
    have hx_eq : (3 * x ^ 2 + W.a₄) ^ 2 / (4 * y ^ 2) - 2 * x = x₀ := by
      have h4y : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy_ne)
      rw [sub_eq_iff_eq_add, div_eq_iff h4y, hy2]
      linear_combination hg_eval
    have heq2 : W.toAffine.Equation x₀ (-(((3 * x ^ 2 + W.a₄) / (2 * y)) *
        (((3 * x ^ 2 + W.a₄) ^ 2 / (4 * y ^ 2) - 2 * x) - x) + y)) := by
      rw [← hx_eq]
      exact h2.1
    rcases Affine.Y_eq_of_X_eq heq2 h₀.1 rfl with hy_pos | hy_neg
    · refine ⟨Point.some x y hns, ?_⟩
      rw [hdbl]
      simp only [Point.some.injEq]
      exact ⟨hx_eq, hy_pos⟩
    · refine ⟨-Point.some x y hns, ?_⟩
      rw [← neg_add, hdbl, Point.neg_some]
      simp only [Point.some.injEq]
      rw [shortNF_negY] at hy_neg ⊢
      exact ⟨hx_eq, by linear_combination -hy_neg⟩

-- Explicit 2-descent rational function w_1(x, y) = ((x - e_1)^2 - (e_1 - e_2)(e_1 - e_3)) / (2 y)
private noncomputable def descentW (e₁ e₂ e₃ x y : L) : L :=
  ((x - e₁) ^ 2 - (e₁ - e₂) * (e₁ - e₃)) / (2 * y)

private lemma descentW_sq (W : WeierstrassCurve L) [W.IsShortNF]
    {e₁ e₂ e₃ : L} (hsum : e₁ + e₂ + e₃ = 0)
    (hfac : ∀ z : L, z ^ 3 + W.a₄ * z + W.a₆ = (z - e₁) * (z - e₂) * (z - e₃))
    {x y : L} (heq : W.toAffine.Equation x y) (hy : y ≠ 0) :
    (descentW e₁ e₂ e₃ x y) ^ 2 = ((3 * x ^ 2 + W.a₄) ^ 2 / (4 * y ^ 2) - 2 * x) - e₁ := by
  have hy2 : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
    rw [shortNF_equation_iff] at heq; rw [heq, hfac]
  have ha4 : W.a₄ = e₁ * e₂ + e₂ * e₃ + e₁ * e₃ := by
    have h1 := hfac 1; have hm1 := hfac (-1)
    linear_combination (h1 - hm1) / 2
  have h2y : (2 : L) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have h4y2 : (4 : L) * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
  unfold descentW
  field_simp [h2y, h4y2]
  rw [hy2, ha4]
  have he₃ : e₃ = -(e₁ + e₂) := by linear_combination hsum
  rw [he₃]
  ring

private lemma shortNF_add_twoTorsion (W : WeierstrassCurve L) [W.IsElliptic] [W.IsShortNF]
    {e₁ e₂ e₃ : L} (hsum : e₁ + e₂ + e₃ = 0)
    (hfac : ∀ z : L, z ^ 3 + W.a₄ * z + W.a₆ = (z - e₁) * (z - e₂) * (z - e₃))
    {x y : L} (hR : W.toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hT : W.toAffine.Nonsingular e₁ 0) :
    ∃ h', Point.some x y hR + Point.some e₁ 0 hT =
      Point.some (e₁ + (e₁ - e₂) * (e₁ - e₃) / (x - e₁))
        (-y * ((e₁ - e₂) * (e₁ - e₃)) / (x - e₁) ^ 2) h' := by
  have hy2 : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
    have heq := hR.1; rw [shortNF_equation_iff] at heq; rw [heq, hfac]
  have hxe1 : x - e₁ ≠ 0 := by
    intro h0
    apply pow_ne_zero 2 hy
    rw [hy2, h0, zero_mul, zero_mul]
  have hne_x : x ≠ e₁ := sub_ne_zero.mp hxe1
  have hne : ¬ (x = e₁ ∧ y = W.toAffine.negY e₁ 0) := fun ⟨hx, _⟩ ↦ hne_x hx
  rw [Point.add_some hne]
  have hsl : W.toAffine.slope x e₁ y 0 = y / (x - e₁) := by
    unfold Affine.slope
    simp [hne_x]
  have hx : W.toAffine.addX x e₁ (W.toAffine.slope x e₁ y 0) =
      e₁ + (e₁ - e₂) * (e₁ - e₃) / (x - e₁) := by
    rw [hsl]
    simp only [Affine.addX, W.a₁_of_isShortNF, W.a₂_of_isShortNF]
    field_simp [hxe1]
    have he₃ : e₃ = -(e₁ + e₂) := by linear_combination hsum
    have hring : y * (y + (x - e₁) * 0) = y ^ 2 := by ring
    rw [hring, hy2, he₃]
    ring
  have hy' : W.toAffine.addY x e₁ y (W.toAffine.slope x e₁ y 0) =
      -y * ((e₁ - e₂) * (e₁ - e₃)) / (x - e₁) ^ 2 := by
    simp only [Affine.addY, Affine.negAddY, shortNF_negY]
    rw [hx, hsl]
    field_simp [hxe1]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hx, ← hy']
    exact Affine.nonsingular_add hR hT hne
  · simp only [Point.some.injEq]
    exact ⟨hx, hy'⟩

private lemma descentW_add_same (e₁ e₂ e₃ x y : L) (hxe1 : x - e₁ ≠ 0) (hy : y ≠ 0)
    (hd12 : e₁ - e₂ ≠ 0) (hd13 : e₁ - e₃ ≠ 0) :
    descentW e₁ e₂ e₃ (e₁ + (e₁ - e₂) * (e₁ - e₃) / (x - e₁))
      (-y * ((e₁ - e₂) * (e₁ - e₃)) / (x - e₁) ^ 2) =
    descentW e₁ e₂ e₃ x y := by
  unfold descentW
  have hprod : (e₁ - e₂) * (e₁ - e₃) ≠ 0 := mul_ne_zero hd12 hd13
  have h2y : (2 : L) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have hden : 2 * (-y * ((e₁ - e₂) * (e₁ - e₃)) / (x - e₁) ^ 2) ≠ 0 := by
    apply mul_ne_zero two_ne_zero
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy) hprod) (pow_ne_zero 2 hxe1)
  field_simp [hxe1, h2y, hden, hprod]
  ring

private lemma descentW_add_other (e₁ e₂ e₃ x y : L) (hxe2 : x - e₂ ≠ 0) (hy : y ≠ 0)
    (hd21 : e₂ - e₁ ≠ 0) (hd23 : e₂ - e₃ ≠ 0) :
    descentW e₁ e₂ e₃ (e₂ + (e₂ - e₁) * (e₂ - e₃) / (x - e₂))
      (-y * ((e₂ - e₁) * (e₂ - e₃)) / (x - e₂) ^ 2) =
    -descentW e₁ e₂ e₃ x y := by
  unfold descentW
  have hprod : (e₂ - e₁) * (e₂ - e₃) ≠ 0 := mul_ne_zero hd21 hd23
  have h2y : (2 : L) * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have hden : 2 * (-y * ((e₂ - e₁) * (e₂ - e₃)) / (x - e₂) ^ 2) ≠ 0 := by
    apply mul_ne_zero two_ne_zero
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy) hprod) (pow_ne_zero 2 hxe2)
  field_simp [hxe2, h2y, hden, hprod]
  ring

end ShortWeierstrass

-- ============================================================================
-- Section 3: Splitting field K = Q(e1, e2, e3), restriction, and Kummer map
-- ============================================================================

section KummerAndRestriction

private lemma subgroup_isOpen_of_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {U H : Subgroup G} (hU : IsOpen (U : Set G)) (hle : U ≤ H) : IsOpen (H : Set G) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hopen_coset : IsOpen ((fun x ↦ g⁻¹ * x) ⁻¹' (U : Set G)) :=
    hU.preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (hopen_coset.mem_nhds ?_) ?_
  · change g⁻¹ * g ∈ U; rw [inv_mul_cancel]; exact U.one_mem
  · intro x hx
    have hx' : g⁻¹ * x ∈ H := hle hx
    have hgx : g * (g⁻¹ * x) ∈ H := H.mul_mem hg hx'
    rwa [mul_inv_cancel_left] at hgx

private lemma subgroup_isClosed_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} (hH : IsOpen (H : Set G)) : IsClosed (H : Set G) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  have hopen_coset : IsOpen ((fun x ↦ g⁻¹ * x) ⁻¹' (H : Set G)) :=
    hH.preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (hopen_coset.mem_nhds ?_) ?_
  · change g⁻¹ * g ∈ H; rw [inv_mul_cancel]; exact H.one_mem
  · intro x hx hxH
    have hgH : x * (g⁻¹ * x)⁻¹ ∈ H := H.mul_mem hxH (H.inv_mem hx)
    have heq : x * (g⁻¹ * x)⁻¹ = g := by group
    rw [heq] at hgH
    exact hg hgH

private lemma isGalois_algebraicClosure (F : Type*) [Field F] [CharZero F] :
    IsGalois F (AlgebraicClosure F) := by
  have : Algebra.IsAlgebraic F (AlgebraicClosure F) := AlgebraicClosure.isAlgebraic F
  have : Algebra.IsIntegral F (AlgebraicClosure F) :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩
  have : Normal F (AlgebraicClosure F) := ⟨fun _ ↦ IsAlgClosed.splits _⟩
  exact ⟨⟩

private lemma kummer_extract_sqrt
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K]
    (χ : K.fixingSubgroup →* ℤˣ)
    (hlc : ∃ M : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ M ∧ K ≤ M ∧ ∀ g : K.fixingSubgroup, g.1 ∈ M.fixingSubgroup → χ g = 1) :
    ∃ γ : AlgebraicClosure ℚ, γ ≠ 0 ∧ γ ^ 2 ∈ K ∧
      ∀ g : K.fixingSubgroup, g.1.toAlgHom γ = ((χ g : ℤ) : AlgebraicClosure ℚ) * γ := by
  by_cases htriv : ∀ g : K.fixingSubgroup, χ g = 1
  · refine ⟨1, one_ne_zero, by simp, fun g ↦ ?_⟩
    rw [htriv g]; simp
  push Not at htriv
  obtain ⟨g₀, hg₀⟩ := htriv
  have hg₀_neg : χ g₀ = -1 := by
    rcases Int.units_eq_one_or (χ g₀) with h1 | hm1
    · exact absurd h1 hg₀
    · exact hm1
  obtain ⟨M, hMfin, hKM, hMker⟩ := hlc
  let N : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.normalClosure ℚ M (AlgebraicClosure ℚ)
  have : FiniteDimensional ℚ M := hMfin
  have : FiniteDimensional ℚ N := normalClosure.is_finiteDimensional ℚ M (AlgebraicClosure ℚ)
  have hMN : M ≤ N := IntermediateField.le_normalClosure M
  let H : Subgroup Gal(AlgebraicClosure ℚ/ℚ) :=
    { carrier := { g : Gal(AlgebraicClosure ℚ/ℚ) | ∃ hg : g ∈ K.fixingSubgroup, χ ⟨g, hg⟩ = 1 }
      mul_mem' := by
        rintro a b ⟨ha, hca⟩ ⟨hb, hcb⟩
        refine ⟨K.fixingSubgroup.mul_mem ha hb, ?_⟩
        change χ (⟨a, ha⟩ * ⟨b, hb⟩) = 1
        rw [map_mul, hca, hcb, mul_one]
      one_mem' := ⟨K.fixingSubgroup.one_mem, map_one χ⟩
      inv_mem' := by
        rintro a ⟨ha, hca⟩
        refine ⟨K.fixingSubgroup.inv_mem ha, ?_⟩
        change χ (⟨a, ha⟩⁻¹) = 1
        rw [map_inv, hca, inv_one] }
  have hNH : N.fixingSubgroup ≤ H := by
    intro g hg
    have hgM : g ∈ M.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hMN hg
    have hgK : g ∈ K.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hKM hgM
    exact ⟨hgK, hMker ⟨g, hgK⟩ hgM⟩
  have hHK : H ≤ K.fixingSubgroup := fun _ ⟨hg, _⟩ ↦ hg
  have hHopen : IsOpen (H : Set Gal(AlgebraicClosure ℚ/ℚ)) :=
    subgroup_isOpen_of_le (IntermediateField.fixingSubgroup_isOpen N) hNH
  have hHclosed : IsClosed (H : Set Gal(AlgebraicClosure ℚ/ℚ)) :=
    subgroup_isClosed_of_isOpen hHopen
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.fixedField H
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algebraicClosure ℚ
  have hKL : K ≤ L := by
    have h1 : IntermediateField.fixedField K.fixingSubgroup ≤ IntermediateField.fixedField H :=
      IntermediateField.fixedField_antitone hHK
    rwa [InfiniteGalois.fixedField_fixingSubgroup K] at h1
  have hneKL : K ≠ L := by
    intro heq
    have hfix : L.fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHclosed⟩
    rw [← heq] at hfix
    have hg0H : g₀.1 ∈ H := hfix ▸ g₀.2
    rcases hg0H with ⟨_, hc⟩
    exact hg₀ hc
  have hex : ∃ β : AlgebraicClosure ℚ, β ∈ L ∧ β ∉ K := by
    by_contra h
    push Not at h
    apply hneKL
    exact le_antisymm hKL (fun x hx ↦ h x hx)
  obtain ⟨β, hβL, hβK⟩ := hex
  let γ : AlgebraicClosure ℚ := β - g₀.1.toAlgHom β
  have hHfix : ∀ g : K.fixingSubgroup, χ g = 1 → g.1.toAlgHom β = β := by
    intro g hg
    exact (IntermediateField.mem_fixedField_iff H β).mp hβL g.1 ⟨g.2, hg⟩
  have hHnorm : ∀ g : K.fixingSubgroup, χ g = 1 → χ (g₀⁻¹ * g * g₀) = 1 := by
    intro g hg
    rw [map_mul, map_mul, map_inv, hg, mul_one, inv_mul_cancel]
  have hact : ∀ g : K.fixingSubgroup, g.1.toAlgHom γ = ((χ g : ℤ) : AlgebraicClosure ℚ) * γ := by
    intro g
    rcases Int.units_eq_one_or (χ g) with hg1 | hgm1
    · rw [hg1]
      have h1 : g.1.toAlgHom β = β := hHfix g hg1
      have h2 : g.1.toAlgHom (g₀.1.toAlgHom β) = g₀.1.toAlgHom β := by
        have hconj : (g₀⁻¹ * g * g₀).1.toAlgHom β = β := hHfix (g₀⁻¹ * g * g₀) (hHnorm g hg1)
        have hmul : g.1.toAlgHom (g₀.1.toAlgHom β) =
            g₀.1.toAlgHom ((g₀⁻¹ * g * g₀).1.toAlgHom β) := by
          change (g.1 * g₀.1).toAlgHom β = (g₀.1 * (g₀.1⁻¹ * g.1 * g₀.1)).toAlgHom β
          congr 1; group
        rw [hmul, hconj]
      simp only [γ, map_sub, h1, h2, Units.val_one, Int.cast_one, one_mul]
    · rw [hgm1]
      have hprod1 : χ (g₀⁻¹ * g) = 1 := by
        rw [map_mul, map_inv, hg₀_neg, hgm1]; decide
      have hgb : g.1.toAlgHom β = g₀.1.toAlgHom β := by
        have h1 : (g₀⁻¹ * g).1.toAlgHom β = β := hHfix (g₀⁻¹ * g) hprod1
        have h2 : g.1.toAlgHom β = g₀.1.toAlgHom ((g₀⁻¹ * g).1.toAlgHom β) := by
          change g.1.toAlgHom β = (g₀.1 * (g₀.1⁻¹ * g.1)).toAlgHom β
          congr 1; group
        rw [h2, h1]
      have hgg0b : g.1.toAlgHom (g₀.1.toAlgHom β) = β := by
        have h1 : χ (g * g₀) = 1 := by rw [map_mul, hgm1, hg₀_neg]; decide
        exact hHfix (g * g₀) h1
      simp only [γ, map_sub, hgb, hgg0b, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      ring
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hg0b : g₀.1.toAlgHom β = β := (sub_eq_zero.mp h0).symm
    have hall : ∀ g : K.fixingSubgroup, g.1.toAlgHom β = β := by
      intro g
      rcases Int.units_eq_one_or (χ g) with hg1 | hgm1
      · exact hHfix g hg1
      · have hprod1 : χ (g₀⁻¹ * g) = 1 := by rw [map_mul, map_inv, hg₀_neg, hgm1]; decide
        have h1 : (g₀⁻¹ * g).1.toAlgHom β = β := hHfix (g₀⁻¹ * g) hprod1
        have h2 : g.1.toAlgHom β = g₀.1.toAlgHom ((g₀⁻¹ * g).1.toAlgHom β) := by
          change g.1.toAlgHom β = (g₀.1 * (g₀.1⁻¹ * g.1)).toAlgHom β
          congr 1; group
        rw [h2, h1, hg0b]
    have hmem : β ∈ IntermediateField.fixedField K.fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g hg
      exact hall ⟨g, hg⟩
    rw [InfiniteGalois.fixedField_fixingSubgroup K] at hmem
    exact hβK hmem
  have hγ2K : γ ^ 2 ∈ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro g hg
    change g.toAlgHom (γ ^ 2) = γ ^ 2
    rw [map_pow, hact ⟨g, hg⟩, mul_pow]
    rcases Int.units_eq_one_or (χ ⟨g, hg⟩) with h | h <;> simp [h]
  exact ⟨γ, hγ_ne, hγ2K, hact⟩

private lemma finite_quotient_fixingSubgroup
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] :
    Finite (Galois ⧸ K.fixingSubgroup) := by
  let φ : Galois ⧸ K.fixingSubgroup → (K →ₐ[ℚ] AlgebraicClosure ℚ) :=
    Quotient.lift (fun g : Galois ↦ g.toAlgHom.comp K.val) (by
      intro g₁ g₂ hrel
      have hmem : g₁⁻¹ * g₂ ∈ K.fixingSubgroup := (QuotientGroup.leftRel_apply).mp hrel
      ext x
      have hx : (g₁⁻¹ * g₂).toAlgHom (x : AlgebraicClosure ℚ) = x :=
        (IntermediateField.mem_fixingSubgroup_iff K (g₁⁻¹ * g₂)).mp hmem x x.2
      have h1 := congrArg g₁.toAlgHom hx
      have hcomp : g₁.toAlgHom ((g₁⁻¹ * g₂).toAlgHom (x : AlgebraicClosure ℚ)) = g₂.toAlgHom x := by
        change (g₁ * (g₁⁻¹ * g₂)).toAlgHom (x : AlgebraicClosure ℚ) = g₂.toAlgHom x
        rw [mul_inv_cancel_left]
      exact (hcomp ▸ h1).symm)
  have hinj : Function.Injective φ := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ hq ↦ ?_) hq
    rw [QuotientGroup.eq]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h1 : g₁.toAlgHom x = g₂.toAlgHom x := AlgHom.congr_fun hq ⟨x, hx⟩
    change (g₁⁻¹ * g₂).toAlgHom x = x
    apply g₁.injective
    have hcomp : g₁ ((g₁⁻¹ * g₂).toAlgHom x) = g₂.toAlgHom x := by
      change (g₁ * (g₁⁻¹ * g₂)).toAlgHom x = g₂.toAlgHom x
      rw [mul_inv_cancel_left]
    rw [hcomp, ← h1]
    rfl
  have : Finite (K →ₐ[ℚ] AlgebraicClosure ℚ) := Finite.of_fintype _
  exact Finite.of_injective φ hinj

end KummerAndRestriction

-- ============================================================================
-- Section 4: Local unramified parity at all good places w of K via K_w -> Q_p^bar
-- ============================================================================

section LocalParity

open IsDedekindDomain HeightOneSpectrum NumberField

private lemma ultrametric_sub_even_log {F : Type*} [Field F]
    (v : Valuation F (WithZero (Multiplicative ℤ)))
    {e₁ e₂ e₃ x y : F}
    (heq : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃))
    (he₁ : v e₁ ≤ 1) (he₂ : v e₂ ≤ 1) (he₃ : v e₃ ≤ 1)
    (hd12 : v (e₁ - e₂) = 1) (hd13 : v (e₁ - e₃) = 1) (hd23 : v (e₂ - e₃) = 1)
    (hxe₁ : x ≠ e₁) :
    Even (WithZero.log (v (x - e₁))) := by
  have h1_ne : v (x - e₁) ≠ 0 := by simp [sub_ne_zero.mpr hxe₁]
  by_cases hxe₂ : x = e₂
  · rw [hxe₂]
    have hv : v (e₂ - e₁) = 1 := by rw [← Valuation.map_neg, neg_sub]; exact hd12
    rw [hv]; simp
  by_cases hxe₃ : x = e₃
  · rw [hxe₃]
    have hv : v (e₃ - e₁) = 1 := by rw [← Valuation.map_neg, neg_sub]; exact hd13
    rw [hv]; simp
  have h2_ne : v (x - e₂) ≠ 0 := by simp [sub_ne_zero.mpr hxe₂]
  have h3_ne : v (x - e₃) ≠ 0 := by simp [sub_ne_zero.mpr hxe₃]
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h0 : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by rw [← heq, hy0]; simp
    rcases mul_eq_zero.mp h0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hxe₁ (sub_eq_zero.mp h1)
      · exact hxe₂ (sub_eq_zero.mp h2)
    · exact hxe₃ (sub_eq_zero.mp h3)
  have hsum_even : Even (WithZero.log (v (x - e₁)) + WithZero.log (v (x - e₂)) +
      WithZero.log (v (x - e₃))) := by
    have hv_eq : v (y ^ 2) = v (x - e₁) * v (x - e₂) * v (x - e₃) := by
      rw [heq, map_mul, map_mul]
    rw [map_pow] at hv_eq
    have hlog := congrArg WithZero.log hv_eq
    rw [WithZero.log_pow, WithZero.log_mul (mul_ne_zero h1_ne h2_ne) h3_ne,
      WithZero.log_mul h1_ne h2_ne] at hlog
    rw [← hlog]
    exact ⟨WithZero.log (v y), by ring⟩
  by_cases hgt : 1 < v x
  · have hve1 : v (x - e₁) = v x := by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_left (lt_of_le_of_lt (by simpa using he₁) hgt)]
    have hve2 : v (x - e₂) = v x := by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_left (lt_of_le_of_lt (by simpa using he₂) hgt)]
    have hve3 : v (x - e₃) = v x := by
      rw [sub_eq_add_neg, v.map_add_eq_of_lt_left (lt_of_le_of_lt (by simpa using he₃) hgt)]
    rw [hve1, hve2, hve3] at hsum_even
    rw [hve1]
    rcases hsum_even with ⟨k, hk⟩
    exact ⟨k - WithZero.log (v x), by omega⟩
  · have hvx : v x ≤ 1 := not_lt.mp hgt
    have hle1 : v (x - e₁) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (v.map_add x (-e₁)).trans (max_le hvx (by simpa using he₁))
    by_cases hlt1 : v (x - e₁) < 1
    · have hve2 : v (x - e₂) = 1 := by
        have hdiff : x - e₂ = (x - e₁) + (e₁ - e₂) := by ring
        rw [hdiff, v.map_add_eq_of_lt_right (by rw [hd12]; exact hlt1), hd12]
      have hve3 : v (x - e₃) = 1 := by
        have hdiff : x - e₃ = (x - e₁) + (e₁ - e₃) := by ring
        rw [hdiff, v.map_add_eq_of_lt_right (by rw [hd13]; exact hlt1), hd13]
      rw [hve2, hve3] at hsum_even
      simpa using hsum_even
    · have hve1 : v (x - e₁) = 1 := le_antisymm hle1 (not_lt.mp hlt1)
      rw [hve1]; simp

private lemma exists_completion_embedding
    (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (p : ℕ) (_ : Fact p.Prime)
      (j : w.adicCompletion K →ₐ[ℚ] AlgebraicClosure (Padic p)),
      ∀ (x : AlgebraicClosure (Padic p)),
        (∀ g : Field.absoluteGaloisGroup (Padic p),
          (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) → g.toAlgHom x = x) →
        x ∈ Set.range j := by
  let I₀ : Ideal ℤ := Ideal.comap (algebraMap ℤ (𝓞 K)) w.asIdeal
  have hI0_prime : I₀.IsPrime := Ideal.IsPrime.comap (algebraMap ℤ (𝓞 K))
  have hI0_ne_bot : I₀ ≠ ⊥ := by
    haveI hfin : Finite (𝓞 K ⧸ w.asIdeal) :=
      Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
    have hchar : ∃ n : ℕ, 0 < n ∧ (n : 𝓞 K) ∈ w.asIdeal := by
      let c := ringChar (𝓞 K ⧸ w.asIdeal)
      have hc : c ≠ 0 := by
        intro hc0
        haveI : CharP (𝓞 K ⧸ w.asIdeal) 0 := hc0 ▸ ringChar.charP _
        haveI : CharZero (𝓞 K ⧸ w.asIdeal) := CharP.charP_to_charZero _
        exact not_finite (𝓞 K ⧸ w.asIdeal)
      refine ⟨c, Nat.pos_of_ne_zero hc, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.Nat.cast_ringChar]
    obtain ⟨n, hn, hmem⟩ := hchar
    intro hbot
    have hmem0 : (n : ℤ) ∈ I₀ := by
      change algebraMap ℤ (𝓞 K) (n : ℤ) ∈ w.asIdeal
      simpa using hmem
    rw [hbot, Ideal.mem_bot] at hmem0
    exact (Nat.cast_ne_zero.mpr (ne_of_gt hn)) hmem0
  let v₀ : HeightOneSpectrum ℤ := ⟨I₀, hI0_prime, hI0_ne_bot⟩
  haveI : w.asIdeal.LiesOver v₀.asIdeal := ⟨rfl⟩
  let p_pr : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v₀
  letI hp_fact : Fact p_pr.1.Prime := ⟨p_pr.2⟩
  have huc : UniformContinuous
      (algebraMap (WithVal (v₀.valuation ℚ)) (WithVal (w.valuation K))) :=
    IsDedekindDomain.HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ K v₀ w
  let φ_comp : (v₀.valuation ℚ).Completion →+* (w.valuation K).Completion :=
    UniformSpace.Completion.mapRingHom (algebraMap (WithVal (v₀.valuation ℚ)) (WithVal (w.valuation K)))
      huc.continuous
  let φ_ac : v₀.adicCompletion ℚ →+* w.adicCompletion K :=
    ((HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp φ_comp).comp
      (HeightOneSpectrum.adicCompletion.equiv ℚ v₀).toRingHom
  letI alg_ac : Algebra (v₀.adicCompletion ℚ) (w.adicCompletion K) := φ_ac.toAlgebra
  have hcont_φ : Continuous φ_ac := by
    have hc1 : Continuous (HeightOneSpectrum.adicCompletion.equiv ℚ v₀) :=
      (HeightOneSpectrum.adicCompletion.uniformEquiv ℚ v₀).continuous
    have hc2 : Continuous φ_comp := UniformSpace.Completion.continuous_map
    have hc3 : Continuous (HeightOneSpectrum.adicCompletion.equiv K w).symm :=
      (HeightOneSpectrum.adicCompletion.uniformEquiv K w).symm.continuous
    exact hc3.comp (hc2.comp hc1)
  haveI : ContinuousSMul (v₀.adicCompletion ℚ) (w.adicCompletion K) :=
    ⟨(hcont_φ.comp continuous_fst).mul continuous_snd⟩
  haveI : IsScalarTower ℚ (v₀.adicCompletion ℚ) (w.adicCompletion K) := by
    refine IsScalarTower.of_algebraMap_eq fun q ↦ ?_
    change algebraMap ℚ (w.adicCompletion K) q = φ_ac (algebraMap ℚ (v₀.adicCompletion ℚ) q)
    simp only [φ_ac, φ_comp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    have h1 : (HeightOneSpectrum.adicCompletion.equiv ℚ v₀) (algebraMap ℚ (v₀.adicCompletion ℚ) q) =
        ((WithVal.equiv (v₀.valuation ℚ)).symm q : (v₀.valuation ℚ).Completion) := rfl
    rw [h1, UniformSpace.Completion.mapRingHom_coe huc.continuous]
    rfl
  let e_padic := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v₀
  let ψ : Padic (Rat.HeightOneSpectrum.primesEquiv v₀) →+* w.adicCompletion K :=
    φ_ac.comp e_padic.symm.toRingHom
  letI alg_p : Algebra (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) (w.adicCompletion K) :=
    ψ.toAlgebra
  have hcont_ψ : Continuous ψ := hcont_φ.comp e_padic.symm.continuous
  have : ContinuousSMul (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) (w.adicCompletion K) :=
    ⟨(hcont_ψ.comp continuous_fst).mul continuous_snd⟩
  have hψ_rat : ∀ q : ℚ, algebraMap ℚ (w.adicCompletion K) q =
      ψ (algebraMap ℚ (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) q) := by
    intro q
    calc algebraMap ℚ (w.adicCompletion K) q
        = φ_ac (algebraMap ℚ (v₀.adicCompletion ℚ) q) :=
            (IsScalarTower.algebraMap_apply ℚ (v₀.adicCompletion ℚ) (w.adicCompletion K) q)
      _ = φ_ac (e_padic.symm (algebraMap ℚ (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) q)) :=
            congrArg φ_ac (e_padic.symm.commutes q).symm
      _ = ψ (algebraMap ℚ (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) q) := rfl
  have : IsScalarTower ℚ (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) (w.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq hψ_rat
  have hfin_p : Module.Finite (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) (w.adicCompletion K) := by
    let Φ : (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) ⊗[ℚ] K →ₗ[Padic (Rat.HeightOneSpectrum.primesEquiv v₀)]
        w.adicCompletion K :=
      (Algebra.TensorProduct.lift
        (Algebra.algHom (Padic (Rat.HeightOneSpectrum.primesEquiv v₀))
          (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) (w.adicCompletion K))
        (Algebra.algHom ℚ K (w.adicCompletion K)) (fun _ _ ↦ mul_comm ..)).toLinearMap
    have h_dense : DenseRange Φ := by
      apply (w.denseRange_algebraMap K).mono
      rintro _ ⟨k, rfl⟩
      exact ⟨1 ⊗ₜ k, by simp [Φ, Algebra.algHom]⟩
    exact Module.Finite.of_surjective Φ (by
      have hcl : IsClosed (Φ.range : Set (w.adicCompletion K)) :=
        Φ.range.closed_of_finiteDimensional
      rw [← Set.range_eq_univ, ← LinearMap.coe_range, ← hcl.closure_eq]
      exact h_dense.closure_range)
  have halg_p : Algebra.IsAlgebraic (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) (w.adicCompletion K) :=
    Algebra.IsAlgebraic.of_finite (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) (w.adicCompletion K)
  let j_p : w.adicCompletion K →ₐ[Padic (Rat.HeightOneSpectrum.primesEquiv v₀)]
      AlgebraicClosure (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) :=
    IsAlgClosed.lift
  let j : w.adicCompletion K →ₐ[ℚ]
      AlgebraicClosure (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) :=
    { toRingHom := j_p.toRingHom
      commutes' := fun q ↦ by
        rw [hψ_rat q]
        change j_p (algebraMap (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) (w.adicCompletion K)
          (algebraMap ℚ (Padic (Rat.HeightOneSpectrum.primesEquiv v₀)) q)) = _
        rw [j_p.commutes]
        exact (IsScalarTower.algebraMap_apply ℚ (Padic (Rat.HeightOneSpectrum.primesEquiv v₀))
          (AlgebraicClosure (Padic (Rat.HeightOneSpectrum.primesEquiv v₀))) q).symm }
  refine ⟨(Rat.HeightOneSpectrum.primesEquiv v₀ : ℕ), hp_fact, j, ?_⟩
  let F_img : IntermediateField (Padic (Rat.HeightOneSpectrum.primesEquiv v₀))
      (AlgebraicClosure (Padic (Rat.HeightOneSpectrum.primesEquiv v₀))) := j_p.fieldRange
  have : IsGalois (Padic (Rat.HeightOneSpectrum.primesEquiv v₀))
      (AlgebraicClosure (Padic (Rat.HeightOneSpectrum.primesEquiv v₀))) :=
    isGalois_algebraicClosure (Padic (Rat.HeightOneSpectrum.primesEquiv v₀))
  intro x hx
  have hmem : x ∈ IntermediateField.fixedField F_img.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    apply hx g
    intro z
    exact (IntermediateField.mem_fixingSubgroup_iff F_img g).mp hg (j_p z) ⟨z, rfl⟩
  rw [InfiniteGalois.fixedField_fixingSubgroup F_img] at hmem
  rcases hmem with ⟨z, hz⟩
  exact ⟨z, hz⟩

private lemma finite_places_valuation_ne_one (K : Type) [Field K] [NumberField K]
    (x : K) (hx : x ≠ 0) :
    { w : HeightOneSpectrum (𝓞 K) | w.valuation K x ≠ 1 }.Finite := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have ha : a ≠ 0 := by
    intro h0; apply hx; rw [← hab, h0, map_zero, zero_div]
  have hfin_int : ∀ r : 𝓞 K, r ≠ 0 →
      { w : HeightOneSpectrum (𝓞 K) | w.valuation K (algebraMap (𝓞 K) K r) ≠ 1 }.Finite := by
    intro r hr
    have hfac : { w : HeightOneSpectrum (𝓞 K) | w.asIdeal ∣ Ideal.span {r} }.Finite :=
      Ideal.finite_factors (by simp [hr])
    refine hfac.subset (fun w hw ↦ ?_)
    simp only [Set.mem_setOf_eq] at hw ⊢
    rw [HeightOneSpectrum.valuation_of_algebraMap] at hw
    by_contra hndvd
    apply hw
    rw [HeightOneSpectrum.intValuation_eq_one_iff]
    intro hmem
    exact hndvd (Ideal.dvd_span_singleton.mpr hmem)
  refine ((hfin_int a ha).union (hfin_int b (nonZeroDivisors.ne_zero hb))).subset (fun w hw ↦ ?_)
  simp only [Set.mem_setOf_eq, Set.mem_union] at hw ⊢
  by_contra hboth
  push Not at hboth
  apply hw
  rw [← hab, map_div₀, hboth.1, hboth.2, div_one]

end LocalParity

-- ============================================================================
-- Section 5: Finiteness of K(S, 2) via ClassGroup and Dirichlet Unit Theorem
-- ============================================================================

section FinitenessKS2

open IsDedekindDomain HeightOneSpectrum NumberField

private lemma finite_units_mod_sq (K : Type) [Field K] [NumberField K] :
    ∃ (N : ℕ) (rep : Fin N → (𝓞 K)ˣ),
      ∀ u : (𝓞 K)ˣ, ∃ i : Fin N, ∃ v : (𝓞 K)ˣ, u = rep i * v ^ 2 := by
  let r := NumberField.Units.rank K
  let T := NumberField.Units.torsion K
  haveI : Finite T := inferInstance
  let idx := T × (Fin r → Bool)
  haveI : Finite idx := inferInstance
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin idx
  let f : idx → (𝓞 K)ˣ := fun ⟨ζ, bits⟩ ↦
    (ζ : (𝓞 K)ˣ) * ∏ j : Fin r, (NumberField.Units.fundSystem K j) ^ (if bits j then (1 : ℤ) else 0)
  refine ⟨N, fun i ↦ f (e.symm i), fun u ↦ ?_⟩
  obtain ⟨⟨ζ, exp⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  let bits : Fin r → Bool := fun j ↦ decide (exp j % 2 ≠ 0)
  let q : Fin r → ℤ := fun j ↦ exp j / 2
  refine ⟨e (ζ, bits), ∏ j : Fin r, (NumberField.Units.fundSystem K j) ^ (q j), ?_⟩
  simp only [Equiv.symm_apply_apply, f]
  rw [hu, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  have hmod : exp j % 2 = 0 ∨ exp j % 2 = 1 := Int.emod_two_eq_zero_or_one (exp j)
  rcases hmod with h0 | h1
  · simp only [bits, h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_ofNat, q]
    omega
  · simp only [bits, h1, ne_eq, one_ne_zero, not_false_eq_true, decide_true, ↓reduceIte,
      Nat.cast_ofNat, q]
    omega

private lemma finite_KS2 (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let Good (α : Kˣ) : Prop :=
      ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → Even (WithZero.log (w.valuation K (α : K)))
    ∃ (M : ℕ) (rep : Fin M → Kˣ),
      ∀ α : Kˣ, Good α → ∃ i : Fin M, ∃ u : Kˣ, α = rep i * u ^ 2 := by
  intro Good
  let SqSetoid : Setoid { α : Kˣ // Good α } :=
    { r := fun a b ↦ ∃ u : Kˣ, a.1 = b.1 * u ^ 2
      iseqv :=
        ⟨fun a ↦ ⟨1, by simp⟩,
         fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [hu, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]⟩,
         fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨v * u, by rw [hu, hv, mul_assoc, mul_pow]⟩⟩ }
  suffices hfin : Finite (Quotient SqSetoid) by
    obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient SqSetoid)
    refine ⟨M, fun i ↦ (e.symm i).out.1, fun α hα ↦ ?_⟩
    let q : Quotient SqSetoid := Quotient.mk SqSetoid ⟨α, hα⟩
    refine ⟨e q, ?_⟩
    have hrel : SqSetoid.r ⟨α, hα⟩ (e.symm (e q)).out := by
      rw [Equiv.symm_apply_apply]
      exact Quotient.exact (Quotient.out_eq q).symm
    exact hrel
  let parityMap : Quotient SqSetoid → (S → Bool) :=
    Quotient.lift (fun a w ↦ decide (WithZero.log (w.1.valuation K (a.1 : K)) % 2 ≠ 0)) (by
      rintro ⟨α, _⟩ ⟨β, _⟩ ⟨u, hu⟩
      have hu' : α = β * u ^ 2 := hu
      ext ⟨w, _⟩
      have hβ0 : w.valuation K (β : K) ≠ 0 := by simp [Units.ne_zero]
      have hu0 : w.valuation K (u : K) ≠ 0 := by simp [Units.ne_zero]
      have hlog : WithZero.log (w.valuation K (α : K)) =
          WithZero.log (w.valuation K (β : K)) + 2 * WithZero.log (w.valuation K (u : K)) := by
        have hv : w.valuation K (α : K) = w.valuation K (β : K) * (w.valuation K (u : K)) ^ 2 := by
          rw [hu', Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
        rw [hv, WithZero.log_mul hβ0 (pow_ne_zero 2 hu0), WithZero.log_pow]
        ring
      dsimp only
      rw [hlog]
      have hmod : (WithZero.log (w.valuation K (β : K)) +
          2 * WithZero.log (w.valuation K (u : K))) % 2 =
          WithZero.log (w.valuation K (β : K)) % 2 := by omega
      rw [hmod])
  haveI : Finite (S → Bool) := inferInstance
  suffices hfib : ∀ v : S → Bool, Finite { q : Quotient SqSetoid // parityMap q = v } by
    have hbij : Quotient SqSetoid ≃ Σ v : S → Bool, { q : Quotient SqSetoid // parityMap q = v } :=
      (Equiv.sigmaFiberEquiv parityMap).symm
    exact Finite.of_equiv _ hbij.symm
  intro v
  by_cases hne : Nonempty { q : Quotient SqSetoid // parityMap q = v }
  swap
  · have : IsEmpty { q : Quotient SqSetoid // parityMap q = v } := not_nonempty_iff.mp hne
    exact Finite.of_injective (β := Fin 0) isEmptyElim (fun a ↦ isEmptyElim a)
  obtain ⟨⟨q₀, hq₀⟩⟩ := hne
  let α₀ : Kˣ := q₀.out.1
  have hα₀_good : Good α₀ := q₀.out.2
  have hα₀_par : ∀ w : S, decide (WithZero.log (w.1.valuation K (α₀ : K)) % 2 ≠ 0) = v w := by
    intro w
    have h1 := congrFun hq₀ w
    have h2 : parityMap (Quotient.mk SqSetoid q₀.out) w = v w := by
      rwa [Quotient.out_eq]
    exact h2
  let AllEven (β : Kˣ) : Prop :=
    ∀ w : HeightOneSpectrum (𝓞 K), Even (WithZero.log (w.valuation K (β : K)))
  have hquot_even : ∀ q : { q : Quotient SqSetoid // parityMap q = v },
      AllEven (q.1.out.1 * α₀⁻¹) := by
    intro ⟨q, hq⟩ w
    have hq_good : Good q.out.1 := q.out.2
    have h1_ne : w.valuation K (q.out.1 : K) ≠ 0 := by simp [Units.ne_zero]
    have h2_ne : w.valuation K (α₀ : K) ≠ 0 := by simp [Units.ne_zero]
    have hlog : WithZero.log (w.valuation K ((q.out.1 * α₀⁻¹ : Kˣ) : K)) =
        WithZero.log (w.valuation K (q.out.1 : K)) - WithZero.log (w.valuation K (α₀ : K)) := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
        WithZero.log_mul h1_ne (inv_ne_zero h2_ne), WithZero.log_inv]
      ring
    rw [hlog]
    by_cases hwS : w ∈ S
    · have hp1 : decide (WithZero.log (w.valuation K (q.out.1 : K)) % 2 ≠ 0) = v ⟨w, hwS⟩ := by
        have := congrFun hq ⟨w, hwS⟩
        rwa [← Quotient.out_eq q] at this
      have hp2 := hα₀_par ⟨w, hwS⟩
      rw [← hp2] at hp1
      have hmod1 := Int.emod_two_eq_zero_or_one (WithZero.log (w.valuation K (q.out.1 : K)))
      have hmod2 := Int.emod_two_eq_zero_or_one (WithZero.log (w.valuation K (α₀ : K)))
      rcases hmod1 with hm1 | hm1 <;> rcases hmod2 with hm2 | hm2
      · exact ⟨(WithZero.log (w.valuation K (q.out.1 : K)) - WithZero.log (w.valuation K (α₀ : K))) / 2, by omega⟩
      · simp [hm1, hm2] at hp1
      · simp [hm1, hm2] at hp1
      · exact ⟨(WithZero.log (w.valuation K (q.out.1 : K)) - WithZero.log (w.valuation K (α₀ : K))) / 2, by omega⟩
    · rcases hq_good w hwS with ⟨a, ha⟩
      rcases hα₀_good w hwS with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
  have hextract : ∀ β : Kˣ, AllEven β →
      ∃ (c : 𝓞 K) (_ : c ≠ 0) (I : (Ideal (𝓞 K))⁰) (d : Kˣ),
        (I : Ideal (𝓞 K)) ^ 2 = Ideal.span {c} ∧ (β : K) = (algebraMap (𝓞 K) K c) * (d : K) ^ 2 := by
    intro β hβ
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (β : K)
    have hb0_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb0_ne
    have ha0 : a ≠ 0 := by
      intro ha; apply β.ne_zero; rw [← hab, ha, map_zero, zero_div]
    let c : 𝓞 K := a * b
    have hc : c ≠ 0 := mul_ne_zero ha0 hb0_ne
    let d : Kˣ := (Units.mk0 (algebraMap (𝓞 K) K b) hbK)⁻¹
    have hβc : (β : K) = (algebraMap (𝓞 K) K c) * (d : K) ^ 2 := by
      rw [← hab]
      simp only [c, d, map_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp [hbK]
    have hmult_even : ∀ w : HeightOneSpectrum (𝓞 K),
        Even (multiplicity w.asIdeal (Ideal.span {c})) := by
      intro w
      have hval_c : w.valuation K (algebraMap (𝓞 K) K c) =
          WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {c}) : ℤ)) := by
        rw [HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity w hc]
      have hval_eq : w.valuation K (algebraMap (𝓞 K) K c) =
          w.valuation K (β : K) * (w.valuation K (algebraMap (𝓞 K) K b)) ^ 2 := by
        have hcb : algebraMap (𝓞 K) K c = (β : K) * (algebraMap (𝓞 K) K b) ^ 2 := by
          rw [hβc]
          simp only [d, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp [hbK]
        rw [hcb, map_mul, map_pow]
      have hlog_c : WithZero.log (w.valuation K (algebraMap (𝓞 K) K c)) =
          -(multiplicity w.asIdeal (Ideal.span {c}) : ℤ) := by
        rw [hval_c, WithZero.log_exp]
      have hβ0 : w.valuation K (β : K) ≠ 0 := by simp [Units.ne_zero]
      have hb0 : w.valuation K (algebraMap (𝓞 K) K b) ≠ 0 := by simp [hbK]
      have hlog_eq : -(multiplicity w.asIdeal (Ideal.span {c}) : ℤ) =
          WithZero.log (w.valuation K (β : K)) + 2 * WithZero.log (w.valuation K (algebraMap (𝓞 K) K b)) := by
        rw [← hlog_c, hval_eq, WithZero.log_mul hβ0 (pow_ne_zero 2 hb0), WithZero.log_pow]
        ring
      rcases hβ w with ⟨k, hk⟩
      rw [Nat.even_iff]
      omega
    let f_pow : HeightOneSpectrum (𝓞 K) → Ideal (𝓞 K) :=
      fun w ↦ w.asIdeal ^ (multiplicity w.asIdeal (Ideal.span {c}) / 2)
    have hsupp : f_pow.HasFiniteMulSupport := by
      have hfin : { w : HeightOneSpectrum (𝓞 K) | w.asIdeal ∣ Ideal.span {c} }.Finite :=
        Ideal.finite_factors (by simp [hc])
      refine hfin.subset (fun w hw ↦ ?_)
      simp only [Function.mem_mulSupport, f_pow] at hw
      have hne0 : multiplicity w.asIdeal (Ideal.span {c}) / 2 ≠ 0 := by
        intro h0; apply hw; rw [h0, pow_zero]
      exact dvd_of_multiplicity_pos (by omega)
    let I_ideal : Ideal (𝓞 K) := ∏ᶠ w : HeightOneSpectrum (𝓞 K), f_pow w
    have hI2 : I_ideal ^ 2 = Ideal.span {c} := by
      have h1 : I_ideal ^ 2 = ∏ᶠ w : HeightOneSpectrum (𝓞 K), (f_pow w) ^ 2 :=
        finprod_pow hsupp 2
      rw [h1]
      have h2 : (fun w : HeightOneSpectrum (𝓞 K) ↦ (f_pow w) ^ 2) =
          fun w ↦ w.asIdeal ^ multiplicity w.asIdeal (Ideal.span {c}) := by
        ext w
        simp only [f_pow, ← pow_mul]
        rcases hmult_even w with ⟨k, hk⟩
        have hexp : multiplicity w.asIdeal (Ideal.span {c}) / 2 * 2 =
            multiplicity w.asIdeal (Ideal.span {c}) := by
          rw [hk]
          omega
        rw [hexp]
      rw [h2]
      exact Ideal.finprod_heightOneSpectrum_pow_multiplicity (by simp [hc])
    have hI_ne_bot : I_ideal ≠ ⊥ := by
      intro hbot
      have : Ideal.span {c} = ⊥ := by rw [← hI2, hbot]; simp
      exact hc (Ideal.span_singleton_eq_bot.mp this)
    exact ⟨c, hc, ⟨I_ideal, mem_nonZeroDivisors_of_ne_zero hI_ne_bot⟩, d, hI2, hβc⟩
  obtain ⟨Nu, repU, hrepU⟩ := finite_units_mod_sq K
  haveI : Finite (ClassGroup (𝓞 K)) := inferInstance
  let clMap : { q : Quotient SqSetoid // parityMap q = v } → ClassGroup (𝓞 K) :=
    fun q ↦ ClassGroup.mk0 (hextract (q.1.out.1 * α₀⁻¹) (hquot_even q)).choose_spec.choose_spec.choose
  suffices hcl_fib : ∀ cl : ClassGroup (𝓞 K),
      Finite { q : { q : Quotient SqSetoid // parityMap q = v } // clMap q = cl } by
    have hbij := (Equiv.sigmaFiberEquiv clMap).symm
    exact Finite.of_equiv _ hbij.symm
  intro cl
  by_cases hne_cl : Nonempty { q : { q : Quotient SqSetoid // parityMap q = v } // clMap q = cl }
  swap
  · have : IsEmpty { q : { q : Quotient SqSetoid // parityMap q = v } // clMap q = cl } :=
      not_nonempty_iff.mp hne_cl
    exact Finite.of_injective (β := Fin 0) isEmptyElim (fun a ↦ isEmptyElim a)
  obtain ⟨⟨q₁, hq₁⟩⟩ := hne_cl
  have hunit_ratio : ∀ q : { q : { q : Quotient SqSetoid // parityMap q = v } // clMap q = cl },
      ∃ i : Fin Nu, ∃ w : Kˣ, q.1.1.out.1 = q₁.1.out.1 * (Units.map (algebraMap (𝓞 K) K).toMonoidHom (repU i)) * w ^ 2 := by
    intro ⟨q, hq⟩
    let ex1 := hextract (q₁.1.out.1 * α₀⁻¹) (hquot_even q₁)
    let ex2 := hextract (q.1.out.1 * α₀⁻¹) (hquot_even q)
    let c₁ := ex1.choose
    let I₁ := ex1.choose_spec.choose_spec.choose
    let d₁ := ex1.choose_spec.choose_spec.choose_spec.choose
    have hI₁ : (I₁ : Ideal (𝓞 K)) ^ 2 = Ideal.span {c₁} :=
      ex1.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hβ₁ : ((q₁.1.out.1 * α₀⁻¹ : Kˣ) : K) = algebraMap (𝓞 K) K c₁ * (d₁ : K) ^ 2 :=
      ex1.choose_spec.choose_spec.choose_spec.choose_spec.2
    let c₂ := ex2.choose
    let I₂ := ex2.choose_spec.choose_spec.choose
    let d₂ := ex2.choose_spec.choose_spec.choose_spec.choose
    have hI₂ : (I₂ : Ideal (𝓞 K)) ^ 2 = Ideal.span {c₂} :=
      ex2.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hβ₂ : ((q.1.out.1 * α₀⁻¹ : Kˣ) : K) = algebraMap (𝓞 K) K c₂ * (d₂ : K) ^ 2 :=
      ex2.choose_spec.choose_spec.choose_spec.choose_spec.2
    have hcl_eq : ClassGroup.mk0 I₂ = ClassGroup.mk0 I₁ := hq.trans hq₁.symm
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hcl_eq
    have hsq_ideal : Ideal.span {x ^ 2 * c₂} = Ideal.span {y ^ 2 * c₁} := by
      have h1 : Ideal.span {x} ^ 2 * (I₂ : Ideal (𝓞 K)) ^ 2 =
          Ideal.span {y} ^ 2 * (I₁ : Ideal (𝓞 K)) ^ 2 := by
        rw [← mul_pow, ← mul_pow, hxy]
      rw [hI₁, hI₂, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton] at h1
      exact h1
    rw [Ideal.span_singleton_eq_span_singleton] at hsq_ideal
    obtain ⟨u_unit, hu_eq⟩ := hsq_ideal
    obtain ⟨i, vu, hvu⟩ := hrepU u_unit⁻¹
    have hxK : algebraMap (𝓞 K) K x ≠ 0 := by simpa using hx
    have hyK : algebraMap (𝓞 K) K y ≠ 0 := by simpa using hy
    let w_elem : K := algebraMap (𝓞 K) K y / algebraMap (𝓞 K) K x *
      algebraMap (𝓞 K) K (vu : 𝓞 K) * (d₂ : K) / (d₁ : K)
    have hw_ne : w_elem ≠ 0 := by
      have hvuK : algebraMap (𝓞 K) K (vu : 𝓞 K) ≠ 0 := by simpa using vu.ne_zero
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hyK hxK) hvuK) d₂.ne_zero) d₁.ne_zero
    refine ⟨i, Units.mk0 w_elem hw_ne, ?_⟩
    apply Units.ext
    have hu_map := congrArg (algebraMap (𝓞 K) K) hu_eq
    simp only [map_mul, map_pow] at hu_map
    have hvu_map := congrArg (fun z : (𝓞 K)ˣ ↦ algebraMap (𝓞 K) K (z : 𝓞 K)) hvu
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow] at hvu_map
    have hu_inv : algebraMap (𝓞 K) K (u_unit : 𝓞 K) *
        algebraMap (𝓞 K) K ((u_unit⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
      rw [← map_mul]; change algebraMap (𝓞 K) K ((u_unit * u_unit⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1
      simp
    have hc₂_eq : algebraMap (𝓞 K) K c₂ =
        algebraMap (𝓞 K) K c₁ * algebraMap (𝓞 K) K (repU i : 𝓞 K) *
        (algebraMap (𝓞 K) K y / algebraMap (𝓞 K) K x * algebraMap (𝓞 K) K (vu : 𝓞 K)) ^ 2 := by
      have hmul := congrArg (· * algebraMap (𝓞 K) K ((u_unit⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) hu_map
      have hsimp : algebraMap (𝓞 K) K x ^ 2 * algebraMap (𝓞 K) K c₂ *
          algebraMap (𝓞 K) K (u_unit : 𝓞 K) *
          algebraMap (𝓞 K) K ((u_unit⁻¹ : (𝓞 K)ˣ) : 𝓞 K) =
          algebraMap (𝓞 K) K x ^ 2 * algebraMap (𝓞 K) K c₂ := by
        rw [mul_assoc, mul_assoc, hu_inv, mul_one]
      rw [hsimp, hvu_map] at hmul
      field_simp [hxK]
      linear_combination hmul
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, RingHom.coe_monoidHom_mk,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mk0, w_elem]
    have hq_val : (q.1.out.1 : K) = algebraMap (𝓞 K) K c₂ * (d₂ : K) ^ 2 * (α₀ : K) := by
      have h := congrArg (· * (α₀ : K)) hβ₂
      simpa [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, inv_mul_cancel₀ α₀.ne_zero] using h
    have hq₁_val : (q₁.1.out.1 : K) = algebraMap (𝓞 K) K c₁ * (d₁ : K) ^ 2 * (α₀ : K) := by
      have h := congrArg (· * (α₀ : K)) hβ₁
      simpa [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, inv_mul_cancel₀ α₀.ne_zero] using h
    rw [hq_val, hq₁_val, hc₂_eq]
    field_simp [hxK, d₁.ne_zero]
  let toIdx : { q : { q : Quotient SqSetoid // parityMap q = v } // clMap q = cl } → Fin Nu :=
    fun q ↦ (hunit_ratio q).choose
  have hinj : Function.Injective toIdx := by
    intro a b hab
    obtain ⟨wa, hwa⟩ := (hunit_ratio a).choose_spec
    obtain ⟨wb, hwb⟩ := (hunit_ratio b).choose_spec
    change (hunit_ratio a).choose = (hunit_ratio b).choose at hab
    rw [← hab] at hwb
    have heq_out : SqSetoid.r a.1.1.out b.1.1.out := by
      refine ⟨wb⁻¹ * wa, ?_⟩
      rw [hwa, hwb]
      apply Units.ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      field_simp [wb.ne_zero]
    have hqeq : a.1.1 = b.1.1 := by
      rw [← Quotient.out_eq a.1.1, ← Quotient.out_eq b.1.1]
      exact Quotient.sound heq_out
    exact Subtype.ext (Subtype.ext hqeq)
  exact Finite.of_injective toIdx hinj

end FinitenessKS2

-- ============================================================================
-- Section 6: Modularized local parity at a good place & main Weak Mordell-Weil
-- ============================================================================

section MainProof

open IsDedekindDomain HeightOneSpectrum NumberField

private lemma adicCompletion_val_algebraMap (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (w.adicCompletion K) x) = w.valuation K x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) x

private lemma kummer_parity_from_local_u
    (E : WeierstrassCurve ℚ)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K))
    (p : ℕ) [Fact p.Prime]
    (j : w.adicCompletion K →ₐ[ℚ] AlgebraicClosure (Padic p))
    (hj_fixed : ∀ x : AlgebraicClosure (Padic p),
      (∀ g : Field.absoluteGaloisGroup (Padic p),
        (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) → g.toAlgHom x = x) →
      x ∈ Set.range j)
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Padic p))
    (hi_on_K : ∀ x : K, i (x : AlgebraicClosure ℚ) = j (algebraMap K (w.adicCompletion K) x))
    (hrestrict : ∀ g : Field.absoluteGaloisGroup (Padic p),
      (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) →
      ∃ h : K.fixingSubgroup, ∀ x : AlgebraicClosure ℚ, g.toAlgHom (i x) = i (h.1.toAlgHom x))
    (c' : Cochain E)
    (γ : AlgebraicClosure ℚ) (hγ_ne : γ ≠ 0) (hγK : γ ^ 2 ∈ K)
    (χ : GeometricPoints E ℚ → ℤˣ)
    (hγ_act : ∀ h : K.fixingSubgroup, h.1.toAlgHom γ = ((χ (c' h.1) : ℤ) : AlgebraicClosure ℚ) * γ)
    (u : AlgebraicClosure (Padic p)) (hu_ne : u ≠ 0)
    (hu_act : ∀ (g : Field.absoluteGaloisGroup (Padic p)) (h : K.fixingSubgroup),
      (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) →
      (∀ x : AlgebraicClosure ℚ, g.toAlgHom (i x) = i (h.1.toAlgHom x)) →
      g.toAlgHom u = ((χ (c' h.1) : ℤ) : AlgebraicClosure (Padic p)) * u)
    (x_kw : w.adicCompletion K) (hx_eq : u ^ 2 = j x_kw)
    (heven_x : Even (WithZero.log (Valued.v x_kw))) :
    Even (WithZero.log (w.valuation K ⟨γ ^ 2, hγK⟩)) := by
  have hiγ_ne : i γ ≠ 0 := by simp [hγ_ne]
  have hrat_fix : ∀ g : Field.absoluteGaloisGroup (Padic p),
      (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) →
      g.toAlgHom (u / i γ) = u / i γ := by
    intro g hg
    obtain ⟨h, hh⟩ := hrestrict g hg
    rw [map_div₀, hu_act g h hg hh, hh γ, hγ_act h, map_mul]
    have hcast : i (((χ (c' h.1) : ℤ) : AlgebraicClosure ℚ)) =
        ((χ (c' h.1) : ℤ) : AlgebraicClosure (Padic p)) := by simp
    rw [hcast]
    have hchi_ne : ((χ (c' h.1) : ℤ) : AlgebraicClosure (Padic p)) ≠ 0 := by
      rcases Int.units_eq_one_or (χ (c' h.1)) with h | h <;> simp [h]
    exact mul_div_mul_left u (i γ) hchi_ne
  obtain ⟨r_kw, hr_kw⟩ := hj_fixed (u / i γ) hrat_fix
  have hr_ne : r_kw ≠ 0 := by
    intro hr0; rw [hr0, map_zero] at hr_kw
    exact div_ne_zero hu_ne hiγ_ne hr_kw.symm
  have hsq_kw : x_kw = algebraMap K (w.adicCompletion K) ⟨γ ^ 2, hγK⟩ * r_kw ^ 2 := by
    apply j.toRingHom.injective
    change j x_kw = j (algebraMap K (w.adicCompletion K) ⟨γ ^ 2, hγK⟩ * r_kw ^ 2)
    rw [map_mul, map_pow, hr_kw, ← hi_on_K ⟨γ ^ 2, hγK⟩]
    change j x_kw = i (γ ^ 2) * (u / i γ) ^ 2
    rw [map_pow, ← hx_eq]
    field_simp [hiγ_ne]
  have hval_α : Valued.v (algebraMap K (w.adicCompletion K) ⟨γ ^ 2, hγK⟩) =
      w.valuation K ⟨γ ^ 2, hγK⟩ :=
    adicCompletion_val_algebraMap K w ⟨γ ^ 2, hγK⟩
  have hα_ne : w.valuation K ⟨γ ^ 2, hγK⟩ ≠ 0 := by
    have hne0 : (⟨γ ^ 2, hγK⟩ : K) ≠ 0 :=
      fun h0 ↦ pow_ne_zero 2 hγ_ne (congrArg Subtype.val h0)
    simp [hne0]
  have hr_v_ne : Valued.v r_kw ≠ 0 := by simp [hr_ne]
  have hval_eq : Valued.v x_kw = w.valuation K ⟨γ ^ 2, hγK⟩ * (Valued.v r_kw) ^ 2 := by
    rw [hsq_kw, map_mul, map_pow, hval_α]
  have hlog : WithZero.log (Valued.v x_kw) =
      WithZero.log (w.valuation K ⟨γ ^ 2, hγK⟩) + 2 * WithZero.log (Valued.v r_kw) := by
    rw [hval_eq, WithZero.log_mul hα_ne (pow_ne_zero 2 hr_v_ne), WithZero.log_pow]
    ring
  rcases heven_x with ⟨k, hk⟩
  exact ⟨k - WithZero.log (Valued.v r_kw), by omega⟩

private lemma kummer_descent_even_at_place
    (E : WeierstrassCurve ℚ) [E.IsElliptic] [E.IsShortNF]
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K))
    (p : ℕ) [Fact p.Prime]
    (j : w.adicCompletion K →ₐ[ℚ] AlgebraicClosure (Padic p))
    (hj_fixed : ∀ x : AlgebraicClosure (Padic p),
      (∀ g : Field.absoluteGaloisGroup (Padic p),
        (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) → g.toAlgHom x = x) →
      x ∈ Set.range j)
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Padic p))
    (hi_on_K : ∀ x : K, i (x : AlgebraicClosure ℚ) = j (algebraMap K (w.adicCompletion K) x))
    (hrestrict : ∀ g : Field.absoluteGaloisGroup (Padic p),
      (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) →
      ∃ h : K.fixingSubgroup, ∀ x : AlgebraicClosure ℚ, g.toAlgHom (i x) = i (h.1.toAlgHom x))
    (c' : Cochain E) (h2' : ∀ g, c' g + c' g = 0)
    (R : GeometricPoints E (Padic p))
    (hR : ∀ (g : Field.absoluteGaloisGroup (Padic p)) (h : Galois),
      (∀ x : AlgebraicClosure ℚ, g.toAlgHom (i x) = i (h.toAlgHom x)) →
      Point.map (W' := E.toAffine) i (c' h) =
        Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) R - R)
    (X : AlgebraicClosure (Padic p))
    (X_kw Y_kw : w.adicCompletion K) (hX_kw : j X_kw = X)
    (xR yR : AlgebraicClosure (Padic p))
    (hRns : (E.baseChange (AlgebraicClosure (Padic p))).toAffine.Nonsingular xR yR)
    (hReq : R = Point.some xR yR hRns) (hyR_ne : yR ≠ 0)
    (hX_dbl : X = (3 * xR ^ 2 + (E.baseChange (AlgebraicClosure (Padic p))).a₄) ^ 2 / (4 * yR ^ 2) - 2 * xR)
    (a b c : K) (γ : AlgebraicClosure ℚ) (hγ_ne : γ ≠ 0) (hγK : γ ^ 2 ∈ K)
    (χ : GeometricPoints E ℚ → ℤˣ)
    (hγ_act : ∀ h : K.fixingSubgroup, h.1.toAlgHom γ = ((χ (c' h.1) : ℤ) : AlgebraicClosure ℚ) * γ)
    (hperm_sum : i (a : AlgebraicClosure ℚ) + i (b : AlgebraicClosure ℚ) + i (c : AlgebraicClosure ℚ) = 0)
    (hperm_fac : ∀ z : AlgebraicClosure (Padic p),
      z ^ 3 + (E.baseChange (AlgebraicClosure (Padic p))).a₄ * z +
        (E.baseChange (AlgebraicClosure (Padic p))).a₆ =
        (z - i (a : AlgebraicClosure ℚ)) * (z - i (b : AlgebraicClosure ℚ)) *
        (z - i (c : AlgebraicClosure ℚ)))
    (hperm_eq_kw : Y_kw ^ 2 =
      (X_kw - algebraMap K (w.adicCompletion K) a) *
      (X_kw - algebraMap K (w.adicCompletion K) b) *
      (X_kw - algebraMap K (w.adicCompletion K) c))
    (hva : Valued.v (algebraMap K (w.adicCompletion K) a) ≤ 1)
    (hvb : Valued.v (algebraMap K (w.adicCompletion K) b) ≤ 1)
    (hvc : Valued.v (algebraMap K (w.adicCompletion K) c) ≤ 1)
    (hvab : Valued.v (algebraMap K (w.adicCompletion K) a - algebraMap K (w.adicCompletion K) b) = 1)
    (hvac : Valued.v (algebraMap K (w.adicCompletion K) a - algebraMap K (w.adicCompletion K) c) = 1)
    (hvbc : Valued.v (algebraMap K (w.adicCompletion K) b - algebraMap K (w.adicCompletion K) c) = 1)
    (hchi_spec : ∀ P : GeometricPoints E ℚ, P + P = 0 →
      (P = 0 → χ P = 1) ∧
      (∀ hns : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular (a : AlgebraicClosure ℚ) 0,
        P = Point.some (a : AlgebraicClosure ℚ) 0 hns → χ P = 1) ∧
      (∀ hns : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular (b : AlgebraicClosure ℚ) 0,
        P = Point.some (b : AlgebraicClosure ℚ) 0 hns → χ P = -1) ∧
      (∀ hns : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular (c : AlgebraicClosure ℚ) 0,
        P = Point.some (c : AlgebraicClosure ℚ) 0 hns → χ P = -1))
    (hXa : X_kw ≠ algebraMap K (w.adicCompletion K) a) :
    Even (WithZero.log (w.valuation K ⟨γ ^ 2, hγK⟩)) := by
  let WΩ := E.baseChange (AlgebraicClosure ℚ)
  let Wp := E.baseChange (AlgebraicClosure (Padic p))
  have : WΩ.IsElliptic := baseChange_isElliptic E (AlgebraicClosure ℚ)
  have : WΩ.IsShortNF := shortNF_baseChange_isShortNF E (AlgebraicClosure ℚ)
  have : Wp.IsElliptic := baseChange_isElliptic E (AlgebraicClosure (Padic p))
  have : Wp.IsShortNF := shortNF_baseChange_isShortNF E (AlgebraicClosure (Padic p))
  have hj_inj : Function.Injective j := j.toRingHom.injective
  let u := descentW (i (a : AlgebraicClosure ℚ)) (i (b : AlgebraicClosure ℚ))
    (i (c : AlgebraicClosure ℚ)) xR yR
  have hu_sq : u ^ 2 = j (X_kw - algebraMap K (w.adicCompletion K) a) := by
    rw [map_sub, hX_kw, ← hi_on_K a, hX_dbl]
    exact descentW_sq Wp hperm_sum hperm_fac hRns.1 hyR_ne
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, zero_pow two_ne_zero] at hu_sq
    exact hXa (sub_eq_zero.mp (hj_inj (by rw [← hu_sq, map_zero])))
  have hne_ab : i (a : AlgebraicClosure ℚ) - i (b : AlgebraicClosure ℚ) ≠ 0 := by
    intro h0; apply one_ne_zero (α := WithZero (Multiplicative ℤ))
    rw [← hvab]
    have : algebraMap K (w.adicCompletion K) a - algebraMap K (w.adicCompletion K) b = 0 :=
      hj_inj (by rw [map_sub, map_zero, ← hi_on_K a, ← hi_on_K b]; exact h0)
    rw [this, map_zero]
  have hne_ac : i (a : AlgebraicClosure ℚ) - i (c : AlgebraicClosure ℚ) ≠ 0 := by
    intro h0; apply one_ne_zero (α := WithZero (Multiplicative ℤ))
    rw [← hvac]
    have : algebraMap K (w.adicCompletion K) a - algebraMap K (w.adicCompletion K) c = 0 :=
      hj_inj (by rw [map_sub, map_zero, ← hi_on_K a, ← hi_on_K c]; exact h0)
    rw [this, map_zero]
  have hne_bc : i (b : AlgebraicClosure ℚ) - i (c : AlgebraicClosure ℚ) ≠ 0 := by
    intro h0; apply one_ne_zero (α := WithZero (Multiplicative ℤ))
    rw [← hvbc]
    have : algebraMap K (w.adicCompletion K) b - algebraMap K (w.adicCompletion K) c = 0 :=
      hj_inj (by rw [map_sub, map_zero, ← hi_on_K b, ← hi_on_K c]; exact h0)
    rw [this, map_zero]
  have hu_act : ∀ (g : Field.absoluteGaloisGroup (Padic p)) (h : K.fixingSubgroup),
      (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) →
      (∀ x : AlgebraicClosure ℚ, g.toAlgHom (i x) = i (h.1.toAlgHom x)) →
      g.toAlgHom u = ((χ (c' h.1) : ℤ) : AlgebraicClosure (Padic p)) * u := by
    intro g h hg hh
    have hga : g.toAlgHom (i (a : AlgebraicClosure ℚ)) = i (a : AlgebraicClosure ℚ) := by
      rw [hi_on_K a]; exact hg _
    have hgb : g.toAlgHom (i (b : AlgebraicClosure ℚ)) = i (b : AlgebraicClosure ℚ) := by
      rw [hi_on_K b]; exact hg _
    have hgc : g.toAlgHom (i (c : AlgebraicClosure ℚ)) = i (c : AlgebraicClosure ℚ) := by
      rw [hi_on_K c]; exact hg _
    have hgu_form : g.toAlgHom u =
        descentW (i (a : AlgebraicClosure ℚ)) (i (b : AlgebraicClosure ℚ))
          (i (c : AlgebraicClosure ℚ)) (g.toAlgHom xR) (g.toAlgHom yR) := by
      simp only [u, descentW, map_div₀, map_sub, map_mul, map_pow, map_ofNat, hga, hgb, hgc]
    rw [hgu_form]
    have hactR : Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) R =
        R + Point.map (W' := E.toAffine) i (c' h.1) := by
      have h1 := hR g h.1 hh
      exact eq_add_of_sub_eq' h1.symm
    have hyR2 : yR ^ 2 = (xR - i (a : AlgebraicClosure ℚ)) *
        (xR - i (b : AlgebraicClosure ℚ)) * (xR - i (c : AlgebraicClosure ℚ)) := by
      have heq := hRns.1; rw [shortNF_equation_iff, hperm_fac] at heq; exact heq
    have hxa : xR - i (a : AlgebraicClosure ℚ) ≠ 0 := fun h0 ↦
      pow_ne_zero 2 hyR_ne (by rw [hyR2, h0, zero_mul, zero_mul])
    have hxb : xR - i (b : AlgebraicClosure ℚ) ≠ 0 := fun h0 ↦
      pow_ne_zero 2 hyR_ne (by rw [hyR2, h0, mul_zero, zero_mul])
    have hxc : xR - i (c : AlgebraicClosure ℚ) ≠ 0 := fun h0 ↦
      pow_ne_zero 2 hyR_ne (by rw [hyR2, h0, mul_zero])
    have hch2 := h2' h.1
    have hch_class : c' h.1 = 0 ∨
        (∃ hns : WΩ.toAffine.Nonsingular (a : AlgebraicClosure ℚ) 0,
          c' h.1 = Point.some (a : AlgebraicClosure ℚ) 0 hns) ∨
        (∃ hns : WΩ.toAffine.Nonsingular (b : AlgebraicClosure ℚ) 0,
          c' h.1 = Point.some (b : AlgebraicClosure ℚ) 0 hns) ∨
        (∃ hns : WΩ.toAffine.Nonsingular (c : AlgebraicClosure ℚ) 0,
          c' h.1 = Point.some (c : AlgebraicClosure ℚ) 0 hns) := by
      rcases (shortNF_two_torsion_iff WΩ (c' h.1)).mp hch2 with h0 | ⟨x, hns, hxeq⟩
      · exact Or.inl h0
      · have heq := hns.1
        rw [shortNF_equation_iff] at heq
        have hfac_Ω : x ^ 3 + WΩ.a₄ * x + WΩ.a₆ =
            (x - (a : AlgebraicClosure ℚ)) * (x - (b : AlgebraicClosure ℚ)) *
            (x - (c : AlgebraicClosure ℚ)) := by
          apply i.injective
          have := hperm_fac (i x)
          simpa [Wp, WΩ, WeierstrassCurve.baseChange, i.commutes] using this
        rw [hfac_Ω] at heq
        have h0 : (x - (a : AlgebraicClosure ℚ)) * (x - (b : AlgebraicClosure ℚ)) *
            (x - (c : AlgebraicClosure ℚ)) = 0 := by linear_combination -heq
        rcases mul_eq_zero.mp h0 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · right; left; have hx := sub_eq_zero.mp h1; subst hx; exact ⟨hns, hxeq⟩
          · right; right; left; have hx := sub_eq_zero.mp h2; subst hx; exact ⟨hns, hxeq⟩
        · right; right; right; have hx := sub_eq_zero.mp h3; subst hx; exact ⟨hns, hxeq⟩
    rcases hch_class with h0 | ⟨hns, hch⟩ | ⟨hns, hch⟩ | ⟨hns, hch⟩
    · rw [h0, map_zero, add_zero, hReq, Point.map_some] at hactR
      rcases Point.some.injEq _ _ _ _ _ _ |>.mp hactR with ⟨hx_eq, hy_eq⟩
      change g.toAlgHom xR = xR at hx_eq
      change g.toAlgHom yR = yR at hy_eq
      rw [(hchi_spec _ hch2).1 h0, hx_eq, hy_eq]
      simp [u]
    · rw [hch, Point.map_some, hReq, Point.map_some] at hactR
      simp only [map_zero] at hactR
      have hTns : Wp.toAffine.Nonsingular (i (a : AlgebraicClosure ℚ)) 0 := by
        rw [← Wp.toAffine.equation_iff_nonsingular, shortNF_equation_iff, hperm_fac]; ring
      obtain ⟨h', hadd⟩ := shortNF_add_twoTorsion Wp hperm_sum hperm_fac hRns hyR_ne hTns
      rw [hadd] at hactR
      rcases Point.some.injEq _ _ _ _ _ _ |>.mp hactR with ⟨hx_eq, hy_eq⟩
      change g.toAlgHom xR = _ at hx_eq
      change g.toAlgHom yR = _ at hy_eq
      rw [(hchi_spec _ hch2).2.1 hns hch, hx_eq, hy_eq]
      simp only [Units.val_one, Int.cast_one, one_mul]
      exact descentW_add_same (i (a : AlgebraicClosure ℚ)) (i (b : AlgebraicClosure ℚ))
        (i (c : AlgebraicClosure ℚ)) xR yR hxa hyR_ne hne_ab hne_ac
    · rw [hch, Point.map_some, hReq, Point.map_some] at hactR
      simp only [map_zero] at hactR
      have hTns : Wp.toAffine.Nonsingular (i (b : AlgebraicClosure ℚ)) 0 := by
        rw [← Wp.toAffine.equation_iff_nonsingular, shortNF_equation_iff, hperm_fac]; ring
      have hperm_sum' : i (b : AlgebraicClosure ℚ) + i (a : AlgebraicClosure ℚ) +
          i (c : AlgebraicClosure ℚ) = 0 := by linear_combination hperm_sum
      have hperm_fac' : ∀ z, z ^ 3 + Wp.a₄ * z + Wp.a₆ =
          (z - i (b : AlgebraicClosure ℚ)) * (z - i (a : AlgebraicClosure ℚ)) *
          (z - i (c : AlgebraicClosure ℚ)) := fun z ↦ by rw [hperm_fac z]; ring
      obtain ⟨h', hadd⟩ := shortNF_add_twoTorsion Wp hperm_sum' hperm_fac' hRns hyR_ne hTns
      rw [hadd] at hactR
      rcases Point.some.injEq _ _ _ _ _ _ |>.mp hactR with ⟨hx_eq, hy_eq⟩
      change g.toAlgHom xR = _ at hx_eq
      change g.toAlgHom yR = _ at hy_eq
      rw [(hchi_spec _ hch2).2.2.1 hns hch, hx_eq, hy_eq]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      rw [neg_one_mul]
      exact descentW_add_other (i (a : AlgebraicClosure ℚ)) (i (b : AlgebraicClosure ℚ))
        (i (c : AlgebraicClosure ℚ)) xR yR hxb hyR_ne
        (by intro h0; exact hne_ab (by linear_combination -h0)) hne_bc
    · rw [hch, Point.map_some, hReq, Point.map_some] at hactR
      simp only [map_zero] at hactR
      have hTns : Wp.toAffine.Nonsingular (i (c : AlgebraicClosure ℚ)) 0 := by
        rw [← Wp.toAffine.equation_iff_nonsingular, shortNF_equation_iff, hperm_fac]; ring
      have hperm_sum' : i (c : AlgebraicClosure ℚ) + i (a : AlgebraicClosure ℚ) +
          i (b : AlgebraicClosure ℚ) = 0 := by linear_combination hperm_sum
      have hperm_fac' : ∀ z, z ^ 3 + Wp.a₄ * z + Wp.a₆ =
          (z - i (c : AlgebraicClosure ℚ)) * (z - i (a : AlgebraicClosure ℚ)) *
          (z - i (b : AlgebraicClosure ℚ)) := fun z ↦ by rw [hperm_fac z]; ring
      obtain ⟨h', hadd⟩ := shortNF_add_twoTorsion Wp hperm_sum' hperm_fac' hRns hyR_ne hTns
      rw [hadd] at hactR
      rcases Point.some.injEq _ _ _ _ _ _ |>.mp hactR with ⟨hx_eq, hy_eq⟩
      change g.toAlgHom xR = _ at hx_eq
      change g.toAlgHom yR = _ at hy_eq
      rw [(hchi_spec _ hch2).2.2.2 hns hch, hx_eq, hy_eq]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      rw [neg_one_mul]
      have hsym : descentW (i (a : AlgebraicClosure ℚ)) (i (b : AlgebraicClosure ℚ))
          (i (c : AlgebraicClosure ℚ))
          (i (c : AlgebraicClosure ℚ) +
            (i (c : AlgebraicClosure ℚ) - i (a : AlgebraicClosure ℚ)) *
            (i (c : AlgebraicClosure ℚ) - i (b : AlgebraicClosure ℚ)) /
            (xR - i (c : AlgebraicClosure ℚ)))
          (-yR * ((i (c : AlgebraicClosure ℚ) - i (a : AlgebraicClosure ℚ)) *
            (i (c : AlgebraicClosure ℚ) - i (b : AlgebraicClosure ℚ))) /
            (xR - i (c : AlgebraicClosure ℚ)) ^ 2) =
          descentW (i (a : AlgebraicClosure ℚ)) (i (c : AlgebraicClosure ℚ))
          (i (b : AlgebraicClosure ℚ))
          (i (c : AlgebraicClosure ℚ) +
            (i (c : AlgebraicClosure ℚ) - i (a : AlgebraicClosure ℚ)) *
            (i (c : AlgebraicClosure ℚ) - i (b : AlgebraicClosure ℚ)) /
            (xR - i (c : AlgebraicClosure ℚ)))
          (-yR * ((i (c : AlgebraicClosure ℚ) - i (a : AlgebraicClosure ℚ)) *
            (i (c : AlgebraicClosure ℚ) - i (b : AlgebraicClosure ℚ))) /
            (xR - i (c : AlgebraicClosure ℚ)) ^ 2) := by
        unfold descentW; ring
      rw [hsym]
      have hres := descentW_add_other (i (a : AlgebraicClosure ℚ)) (i (c : AlgebraicClosure ℚ))
        (i (b : AlgebraicClosure ℚ)) xR yR hxc hyR_ne
        (by intro h0; exact hne_ac (by linear_combination -h0))
        (by intro h0; exact hne_bc (by linear_combination -h0))
      rw [hres]
      unfold u descentW
      ring
  exact kummer_parity_from_local_u E K w p j hj_fixed i hi_on_K hrestrict c'
    γ hγ_ne hγK χ hγ_act u hu_ne hu_act
    (X_kw - algebraMap K (w.adicCompletion K) a) hu_sq
    (ultrametric_sub_even_log Valued.v hperm_eq_kw hva hvb hvc hvab hvac hvbc hXa)

-- Single-place parity theorem: at a good finite place w of K = Q(e1, e2, e3),
-- the Kummer square classes gamma1^2, gamma2^2 have even w-adic valuation.
private lemma kummer_local_parity_at_place
    (E : WeierstrassCurve ℚ) [E.IsElliptic] [E.IsShortNF]
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] [NumberField K]
    (e₁' e₂' e₃' : K)
    (hsum : (e₁' : AlgebraicClosure ℚ) + (e₂' : AlgebraicClosure ℚ) + (e₃' : AlgebraicClosure ℚ) = 0)
    (hne12 : (e₁' : AlgebraicClosure ℚ) ≠ (e₂' : AlgebraicClosure ℚ))
    (hne23 : (e₂' : AlgebraicClosure ℚ) ≠ (e₃' : AlgebraicClosure ℚ))
    (hne13 : (e₁' : AlgebraicClosure ℚ) ≠ (e₃' : AlgebraicClosure ℚ))
    (hfac : ∀ x : AlgebraicClosure ℚ,
      x ^ 3 + (E.baseChange (AlgebraicClosure ℚ)).a₄ * x + (E.baseChange (AlgebraicClosure ℚ)).a₆ =
        (x - (e₁' : AlgebraicClosure ℚ)) * (x - (e₂' : AlgebraicClosure ℚ)) * (x - (e₃' : AlgebraicClosure ℚ)))
    (coord1 coord2 coord3 : GeometricPoints E ℚ → ℤˣ)
    (hcoord_spec : ∀ P : GeometricPoints E ℚ, P + P = 0 →
      (P = 0 → coord1 P = 1 ∧ coord2 P = 1 ∧ coord3 P = 1) ∧
      (∀ hns : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular (e₁' : AlgebraicClosure ℚ) 0,
        P = Point.some (e₁' : AlgebraicClosure ℚ) 0 hns → coord1 P = 1 ∧ coord2 P = -1 ∧ coord3 P = -1) ∧
      (∀ hns : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular (e₂' : AlgebraicClosure ℚ) 0,
        P = Point.some (e₂' : AlgebraicClosure ℚ) 0 hns → coord1 P = -1 ∧ coord2 P = 1 ∧ coord3 P = -1) ∧
      (∀ hns : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular (e₃' : AlgebraicClosure ℚ) 0,
        P = Point.some (e₃' : AlgebraicClosure ℚ) 0 hns → coord1 P = -1 ∧ coord2 P = -1 ∧ coord3 P = 1))
    (c' : Cochain E) (hc' : inShaTwo E c') (h2' : ∀ g, c' g + c' g = 0)
    (γ₁ γ₂ γ₃ : AlgebraicClosure ℚ) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₃ : γ₃ ≠ 0)
    (hγ₁K : γ₁ ^ 2 ∈ K) (hγ₂K : γ₂ ^ 2 ∈ K) (hγ₃K : γ₃ ^ 2 ∈ K)
    (hprodK : γ₁ * γ₂ * γ₃ ∈ K)
    (hγ₁_act : ∀ h : K.fixingSubgroup, h.1.toAlgHom γ₁ = ((coord1 (c' h.1) : ℤ) : AlgebraicClosure ℚ) * γ₁)
    (hγ₂_act : ∀ h : K.fixingSubgroup, h.1.toAlgHom γ₂ = ((coord2 (c' h.1) : ℤ) : AlgebraicClosure ℚ) * γ₂)
    (hγ₃_act : ∀ h : K.fixingSubgroup, h.1.toAlgHom γ₃ = ((coord3 (c' h.1) : ℤ) : AlgebraicClosure ℚ) * γ₃)
    (w : HeightOneSpectrum (𝓞 K))
    (hve1 : w.valuation K e₁' ≤ 1) (hve2 : w.valuation K e₂' ≤ 1) (hve3 : w.valuation K e₃' ≤ 1)
    (hvd12 : w.valuation K (e₁' - e₂') = 1) (hvd13 : w.valuation K (e₁' - e₃') = 1)
    (hvd23 : w.valuation K (e₂' - e₃') = 1) :
    Even (WithZero.log (w.valuation K ⟨γ₁ ^ 2, hγ₁K⟩)) ∧
    Even (WithZero.log (w.valuation K ⟨γ₂ ^ 2, hγ₂K⟩)) := by
  obtain ⟨p, hp_fact, j, hj_fixed⟩ := exists_completion_embedding K w
  -- Extend embK : K -> K_w -> Q_p^bar to i : Qbar -> Q_p^bar using IsAlgClosed.lift
  let embK : K →ₐ[ℚ] AlgebraicClosure (Padic p) :=
    j.comp (IsScalarTower.toAlgHom ℚ K (w.adicCompletion K))
  letI algK_Qp : Algebra K (AlgebraicClosure (Padic p)) := embK.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := algebraicClosure_rat_isAlgebraic
  have : Algebra.IsAlgebraic K (AlgebraicClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (L := K) (A := AlgebraicClosure ℚ)
  let iK : AlgebraicClosure ℚ →ₐ[K] AlgebraicClosure (Padic p) := IsAlgClosed.lift
  let i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (Padic p) :=
    { toRingHom := iK.toRingHom
      commutes' := fun q ↦ by
        have h1 : algebraMap ℚ (AlgebraicClosure ℚ) q =
            algebraMap K (AlgebraicClosure ℚ) (algebraMap ℚ K q) := rfl
        rw [h1]
        change iK (algebraMap K (AlgebraicClosure ℚ) (algebraMap ℚ K q)) = _
        rw [iK.commutes]
        exact embK.commutes q }
  have hi_on_K : ∀ x : K, i (x : AlgebraicClosure ℚ) = j (algebraMap K (w.adicCompletion K) x) :=
    fun x ↦ iK.commutes x
  obtain ⟨R, hR⟩ := locallyTrivial_with_emb hc'.1 (hc'.2.2.1 p) i
  have hrestrict : ∀ g : Field.absoluteGaloisGroup (Padic p),
      (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) →
      ∃ h : K.fixingSubgroup, ∀ x : AlgebraicClosure ℚ, g.toAlgHom (i x) = i (h.1.toAlgHom x) := by
    intro g hg
    obtain ⟨σ, hσ⟩ := algHom_range_eq i ((g.toAlgHom.restrictScalars ℚ).comp i)
    let σ' : Gal(AlgebraicClosure ℚ/ℚ) := σ
    have hσK : σ' ∈ K.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply i.toRingHom.injective
      change i (σ.toAlgHom x) = i x
      rw [← hσ x]
      change g.toAlgHom (i (⟨x, hx⟩ : K)) = i (⟨x, hx⟩ : K)
      rw [hi_on_K]
      exact hg _
    exact ⟨⟨σ', hσK⟩, fun x ↦ hσ x⟩
  let WΩ := E.baseChange (AlgebraicClosure ℚ)
  let Wp := E.baseChange (AlgebraicClosure (Padic p))
  have : WΩ.IsElliptic := baseChange_isElliptic E (AlgebraicClosure ℚ)
  have : WΩ.IsShortNF := shortNF_baseChange_isShortNF E (AlgebraicClosure ℚ)
  have : Wp.IsElliptic := baseChange_isElliptic E (AlgebraicClosure (Padic p))
  have : Wp.IsShortNF := shortNF_baseChange_isShortNF E (AlgebraicClosure (Padic p))
  have h2R_fix : ∀ g : Field.absoluteGaloisGroup (Padic p),
      (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) →
      Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) (R + R) = R + R := by
    intro g hg
    obtain ⟨h, hh⟩ := hrestrict g hg
    have h1 := hR g h.1 hh
    have h2 : Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) (R + R) - (R + R) = 0 := by
      have hstep : Point.map (W' := E.toAffine) i (c' h.1 + c' h.1) =
          Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) (R + R) - (R + R) := by
        rw [map_add, map_add, h1]; abel
      rw [← hstep, h2' h.1, map_zero]
    exact sub_eq_zero.mp h2
  have hfac_p : ∀ z : AlgebraicClosure (Padic p),
      z ^ 3 + Wp.a₄ * z + Wp.a₆ =
        (z - i (e₁' : AlgebraicClosure ℚ)) * (z - i (e₂' : AlgebraicClosure ℚ)) *
        (z - i (e₃' : AlgebraicClosure ℚ)) := by
    intro z
    have hpoly : (Polynomial.X ^ 3 + Polynomial.C WΩ.a₄ * Polynomial.X + Polynomial.C WΩ.a₆) =
        (Polynomial.X - Polynomial.C (e₁' : AlgebraicClosure ℚ)) *
        (Polynomial.X - Polynomial.C (e₂' : AlgebraicClosure ℚ)) *
        (Polynomial.X - Polynomial.C (e₃' : AlgebraicClosure ℚ)) := by
      apply Polynomial.funext; intro t
      simpa [WΩ] using hfac t
    have hmap := congrArg (Polynomial.eval z ∘ Polynomial.map i.toRingHom) hpoly
    simpa [Wp, WΩ, WeierstrassCurve.baseChange, i.commutes] using hmap
  have hparity_from_u := kummer_parity_from_local_u E K w p j hj_fixed i hi_on_K hrestrict c'
  have hj_inj : Function.Injective j := j.toRingHom.injective
  cases h2R : R + R with
  | zero =>
    have hR_fix : ∀ (g : Field.absoluteGaloisGroup (Padic p)),
        (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) →
        Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) R = R := by
      intro g hg
      rcases (shortNF_two_torsion_iff Wp R).mp h2R with rfl | ⟨xR, hnsR, rfl⟩
      · exact Point.map_zero _
      · have heq := hnsR.1
        rw [shortNF_equation_iff, hfac_p] at heq
        have h0 : (xR - i (e₁' : AlgebraicClosure ℚ)) * (xR - i (e₂' : AlgebraicClosure ℚ)) *
            (xR - i (e₃' : AlgebraicClosure ℚ)) = 0 := by linear_combination -heq
        have hgx : g.toAlgHom xR = xR := by
          rcases mul_eq_zero.mp h0 with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · have hx := sub_eq_zero.mp h1; rw [hx, hi_on_K e₁']; exact hg _
            · have hx := sub_eq_zero.mp h2; rw [hx, hi_on_K e₂']; exact hg _
          · have hx := sub_eq_zero.mp h3; rw [hx, hi_on_K e₃']; exact hg _
        change Point.some (g.toAlgHom xR) (g.toAlgHom 0) _ = Point.some xR 0 _
        simp [hgx]
    have hc'_zero : ∀ (g : Field.absoluteGaloisGroup (Padic p)) (h : K.fixingSubgroup),
        (∀ z : w.adicCompletion K, g.toAlgHom (j z) = j z) →
        (∀ x : AlgebraicClosure ℚ, g.toAlgHom (i x) = i (h.1.toAlgHom x)) → c' h.1 = 0 := by
      intro g h hg hh
      have h1 := hR g h.1 hh
      rw [hR_fix g hg, sub_self] at h1
      cases hch : c' h.1 with
      | zero => rfl
      | some x y hns => rw [hch, Point.map_some] at h1; cases h1
    constructor
    · exact hparity_from_u γ₁ hγ₁ hγ₁K coord1 hγ₁_act 1 one_ne_zero
        (fun g h hg hh ↦ by rw [(hcoord_spec (c' h.1) (h2' h.1)).1 (hc'_zero g h hg hh) |>.1]; simp)
        1 (by simp) (by simp)
    · exact hparity_from_u γ₂ hγ₂ hγ₂K coord2 hγ₂_act 1 one_ne_zero
        (fun g h hg hh ↦ by rw [(hcoord_spec (c' h.1) (h2' h.1)).1 (hc'_zero g h hg hh) |>.2.1]; simp)
        1 (by simp) (by simp)
  | some X Y hXY =>
    have hX_mem : X ∈ Set.range j := by
      apply hj_fixed
      intro g hg
      have hf := h2R_fix g hg
      rw [h2R] at hf
      exact (Point.some.injEq _ _ _ _ _ _ |>.mp hf).1
    have hY_mem : Y ∈ Set.range j := by
      apply hj_fixed
      intro g hg
      have hf := h2R_fix g hg
      rw [h2R] at hf
      exact (Point.some.injEq _ _ _ _ _ _ |>.mp hf).2
    obtain ⟨X_kw, hX_kw⟩ := hX_mem
    obtain ⟨Y_kw, hY_kw⟩ := hY_mem
    have hR_some : ∃ xR yR hRns, R = Point.some xR yR hRns ∧ yR ≠ 0 := by
      cases hReq : R with
      | zero =>
        have : (0 : Wp.toAffine.Point) + 0 = 0 := by simp
        rw [hReq] at h2R; change (0 : Wp.toAffine.Point) + 0 = Point.some X Y hXY at h2R
        rw [zero_add] at h2R; cases h2R
      | some xR yR hRns =>
        refine ⟨xR, yR, hRns, rfl, ?_⟩
        intro hy0; subst hy0
        have h0 : Point.some xR 0 hRns + Point.some xR 0 hRns = 0 :=
          (shortNF_two_torsion_iff Wp _).mpr (Or.inr ⟨xR, hRns, rfl⟩)
        rw [hReq, h0] at h2R; cases h2R
    obtain ⟨xR, yR, hRns, hReq, hyR_ne⟩ := hR_some
    have hsum_p : i (e₁' : AlgebraicClosure ℚ) + i (e₂' : AlgebraicClosure ℚ) +
        i (e₃' : AlgebraicClosure ℚ) = 0 := by
      rw [← map_add, ← map_add, hsum, map_zero]
    let e₁_kw : w.adicCompletion K := algebraMap K (w.adicCompletion K) e₁'
    let e₂_kw : w.adicCompletion K := algebraMap K (w.adicCompletion K) e₂'
    let e₃_kw : w.adicCompletion K := algebraMap K (w.adicCompletion K) e₃'
    have heq_kw : Y_kw ^ 2 = (X_kw - e₁_kw) * (X_kw - e₂_kw) * (X_kw - e₃_kw) := by
      apply hj_inj
      simp only [map_pow, map_mul, map_sub, hX_kw, hY_kw, e₁_kw, e₂_kw, e₃_kw, ← hi_on_K]
      have hXYeq := hXY.1
      rw [shortNF_equation_iff, hfac_p] at hXYeq
      exact hXYeq
    have hve1_kw : Valued.v e₁_kw ≤ 1 := by
      rwa [adicCompletion_val_algebraMap K w e₁']
    have hve2_kw : Valued.v e₂_kw ≤ 1 := by
      rwa [adicCompletion_val_algebraMap K w e₂']
    have hve3_kw : Valued.v e₃_kw ≤ 1 := by
      rwa [adicCompletion_val_algebraMap K w e₃']
    have hvd12_kw : Valued.v (e₁_kw - e₂_kw) = 1 := by
      rw [← map_sub, adicCompletion_val_algebraMap K w (e₁' - e₂')]; exact hvd12
    have hvd13_kw : Valued.v (e₁_kw - e₃_kw) = 1 := by
      rw [← map_sub, adicCompletion_val_algebraMap K w (e₁' - e₃')]; exact hvd13
    have hvd23_kw : Valued.v (e₂_kw - e₃_kw) = 1 := by
      rw [← map_sub, adicCompletion_val_algebraMap K w (e₂' - e₃')]; exact hvd23
    have hX_dbl : X = (3 * xR ^ 2 + Wp.a₄) ^ 2 / (4 * yR ^ 2) - 2 * xR := by
      obtain ⟨h2, hdbl⟩ := shortNF_double_formula Wp xR yR hRns hyR_ne
      rw [hReq, hdbl] at h2R
      exact (Point.some.injEq _ _ _ _ _ _ |>.mp h2R).1.symm
    have hdescent_even := kummer_descent_even_at_place E K w p j hj_fixed i hi_on_K hrestrict c' h2'
      R hR X X_kw Y_kw hX_kw xR yR hRns hReq hyR_ne hX_dbl
    have hev1_of_ne : X_kw ≠ e₁_kw → Even (WithZero.log (w.valuation K ⟨γ₁ ^ 2, hγ₁K⟩)) :=
      hdescent_even e₁' e₂' e₃' γ₁ hγ₁ hγ₁K coord1 hγ₁_act hsum_p hfac_p heq_kw
        hve1_kw hve2_kw hve3_kw hvd12_kw hvd13_kw hvd23_kw
        (fun P hP ↦ ⟨fun h0 ↦ ((hcoord_spec P hP).1 h0).1,
          fun hns h1 ↦ ((hcoord_spec P hP).2.1 hns h1).1,
          fun hns h2 ↦ ((hcoord_spec P hP).2.2.1 hns h2).1,
          fun hns h3 ↦ ((hcoord_spec P hP).2.2.2 hns h3).1⟩)
    have hev2_of_ne : X_kw ≠ e₂_kw → Even (WithZero.log (w.valuation K ⟨γ₂ ^ 2, hγ₂K⟩)) :=
      hdescent_even e₂' e₁' e₃' γ₂ hγ₂ hγ₂K coord2 hγ₂_act
        (by linear_combination hsum_p)
        (fun z ↦ by rw [hfac_p z]; ring)
        (by rw [heq_kw]; ring)
        hve2_kw hve1_kw hve3_kw
        (by rw [← Valuation.map_neg, neg_sub]; exact hvd12_kw) hvd23_kw hvd13_kw
        (fun P hP ↦ ⟨fun h0 ↦ ((hcoord_spec P hP).1 h0).2.1,
          fun hns h2 ↦ ((hcoord_spec P hP).2.2.1 hns h2).2.1,
          fun hns h1 ↦ ((hcoord_spec P hP).2.1 hns h1).2.1,
          fun hns h3 ↦ ((hcoord_spec P hP).2.2.2 hns h3).2.1⟩)
    have hev3_of_ne : X_kw ≠ e₃_kw → Even (WithZero.log (w.valuation K ⟨γ₃ ^ 2, hγ₃K⟩)) :=
      hdescent_even e₃' e₁' e₂' γ₃ hγ₃ hγ₃K coord3 hγ₃_act
        (by linear_combination hsum_p)
        (fun z ↦ by rw [hfac_p z]; ring)
        (by rw [heq_kw]; ring)
        hve3_kw hve1_kw hve2_kw
        (by rw [← Valuation.map_neg, neg_sub]; exact hvd13_kw)
        (by rw [← Valuation.map_neg, neg_sub]; exact hvd23_kw)
        hvd12_kw
        (fun P hP ↦ ⟨fun h0 ↦ ((hcoord_spec P hP).1 h0).2.2,
          fun hns h3 ↦ ((hcoord_spec P hP).2.2.2 hns h3).2.2,
          fun hns h1 ↦ ((hcoord_spec P hP).2.1 hns h1).2.2,
          fun hns h2 ↦ ((hcoord_spec P hP).2.2.1 hns h2).2.2⟩)
    have hsum_logs_even : Even (WithZero.log (w.valuation K ⟨γ₁ ^ 2, hγ₁K⟩) +
        WithZero.log (w.valuation K ⟨γ₂ ^ 2, hγ₂K⟩) +
        WithZero.log (w.valuation K ⟨γ₃ ^ 2, hγ₃K⟩)) := by
      let gprod : K := ⟨γ₁ * γ₂ * γ₃, hprodK⟩
      have hmul_eq : (⟨γ₁ ^ 2, hγ₁K⟩ : K) * ⟨γ₂ ^ 2, hγ₂K⟩ * ⟨γ₃ ^ 2, hγ₃K⟩ = gprod ^ 2 := by
        apply Subtype.ext; change γ₁ ^ 2 * γ₂ ^ 2 * γ₃ ^ 2 = (γ₁ * γ₂ * γ₃) ^ 2; ring
      have h1ne : w.valuation K ⟨γ₁ ^ 2, hγ₁K⟩ ≠ 0 := by
        simp [show (⟨γ₁ ^ 2, hγ₁K⟩ : K) ≠ 0 from fun h ↦ pow_ne_zero 2 hγ₁ (congrArg Subtype.val h)]
      have h2ne : w.valuation K ⟨γ₂ ^ 2, hγ₂K⟩ ≠ 0 := by
        simp [show (⟨γ₂ ^ 2, hγ₂K⟩ : K) ≠ 0 from fun h ↦ pow_ne_zero 2 hγ₂ (congrArg Subtype.val h)]
      have h3ne : w.valuation K ⟨γ₃ ^ 2, hγ₃K⟩ ≠ 0 := by
        simp [show (⟨γ₃ ^ 2, hγ₃K⟩ : K) ≠ 0 from fun h ↦ pow_ne_zero 2 hγ₃ (congrArg Subtype.val h)]
      have hv := congrArg (WithZero.log ∘ w.valuation K) hmul_eq
      simp only [Function.comp_apply, map_mul, map_pow] at hv
      rw [WithZero.log_mul (mul_ne_zero h1ne h2ne) h3ne, WithZero.log_mul h1ne h2ne,
        WithZero.log_pow] at hv
      rw [hv]
      exact ⟨WithZero.log (w.valuation K gprod), by ring⟩
    have hne12' : e₁' - e₂' ≠ 0 := fun h ↦ hne12 (sub_eq_zero.mp (congrArg Subtype.val h))
    have hne13' : e₁' - e₃' ≠ 0 := fun h ↦ hne13 (sub_eq_zero.mp (congrArg Subtype.val h))
    have hne23' : e₂' - e₃' ≠ 0 := fun h ↦ hne23 (sub_eq_zero.mp (congrArg Subtype.val h))
    have he12_kw : e₁_kw ≠ e₂_kw := fun h ↦ hne12' (by
      have h0 : algebraMap K (w.adicCompletion K) (e₁' - e₂') = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr h
      exact (map_eq_zero_iff _ (algebraMap K (w.adicCompletion K)).injective).mp h0)
    have he13_kw : e₁_kw ≠ e₃_kw := fun h ↦ hne13' (by
      have h0 : algebraMap K (w.adicCompletion K) (e₁' - e₃') = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr h
      exact (map_eq_zero_iff _ (algebraMap K (w.adicCompletion K)).injective).mp h0)
    have he23_kw : e₂_kw ≠ e₃_kw := fun h ↦ hne23' (by
      have h0 : algebraMap K (w.adicCompletion K) (e₂' - e₃') = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr h
      exact (map_eq_zero_iff _ (algebraMap K (w.adicCompletion K)).injective).mp h0)
    by_cases hX1 : X_kw = e₁_kw
    · have hev2 := hev2_of_ne (by rw [hX1]; exact he12_kw)
      have hev3 := hev3_of_ne (by rw [hX1]; exact he13_kw)
      rcases hsum_logs_even with ⟨k, hk⟩
      rcases hev2 with ⟨k2, hk2⟩
      rcases hev3 with ⟨k3, hk3⟩
      exact ⟨⟨k - k2 - k3, by omega⟩, ⟨k2, hk2⟩⟩
    · by_cases hX2 : X_kw = e₂_kw
      · have hev1 := hev1_of_ne hX1
        have hev3 := hev3_of_ne (by rw [hX2]; exact he23_kw)
        rcases hsum_logs_even with ⟨k, hk⟩
        rcases hev1 with ⟨k1, hk1⟩
        rcases hev3 with ⟨k3, hk3⟩
        exact ⟨⟨k1, hk1⟩, ⟨k - k1 - k3, by omega⟩⟩
      · exact ⟨hev1_of_ne hX1, hev2_of_ne hX2⟩

private lemma shortNF_twoTorsion_coords
    (E : WeierstrassCurve ℚ) [E.IsElliptic] [E.IsShortNF]
    (e₁ e₂ e₃ : AlgebraicClosure ℚ)
    (hsum : e₁ + e₂ + e₃ = 0)
    (hne12 : e₁ ≠ e₂) (hne23 : e₂ ≠ e₃) (hne13 : e₁ ≠ e₃)
    (hfac : ∀ x : AlgebraicClosure ℚ,
      x ^ 3 + (E.baseChange (AlgebraicClosure ℚ)).a₄ * x +
        (E.baseChange (AlgebraicClosure ℚ)).a₆ =
        (x - e₁) * (x - e₂) * (x - e₃)) :
    ∃ (T₁ T₂ T₃ : GeometricPoints E ℚ) (coord1 coord2 coord3 : GeometricPoints E ℚ → ℤˣ),
      (∃ hns1, T₁ = Point.some e₁ 0 hns1) ∧
      (∃ hns2, T₂ = Point.some e₂ 0 hns2) ∧
      (∃ hns3, T₃ = Point.some e₃ 0 hns3) ∧
      (∀ P : GeometricPoints E ℚ, P + P = 0 → P = 0 ∨ P = T₁ ∨ P = T₂ ∨ P = T₃) ∧
      (T₁ + T₁ = 0 ∧ T₂ + T₂ = 0 ∧ T₃ + T₃ = 0) ∧
      (∀ P Q : GeometricPoints E ℚ, P + P = 0 → Q + Q = 0 →
        coord1 (P + Q) = coord1 P * coord1 Q) ∧
      (∀ P Q : GeometricPoints E ℚ, P + P = 0 → Q + Q = 0 →
        coord2 (P + Q) = coord2 P * coord2 Q) ∧
      (∀ P Q : GeometricPoints E ℚ, P + P = 0 → Q + Q = 0 →
        coord3 (P + Q) = coord3 P * coord3 Q) ∧
      (∀ P : GeometricPoints E ℚ, P + P = 0 → coord1 P * coord2 P * coord3 P = 1) ∧
      (∀ P Q : GeometricPoints E ℚ, P + P = 0 → Q + Q = 0 →
        coord1 P = coord1 Q → coord2 P = coord2 Q → P = Q) ∧
      (∀ P : GeometricPoints E ℚ, P + P = 0 →
        (P = 0 → coord1 P = 1 ∧ coord2 P = 1 ∧ coord3 P = 1) ∧
        (∀ hns : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular e₁ 0,
          P = Point.some e₁ 0 hns → coord1 P = 1 ∧ coord2 P = -1 ∧ coord3 P = -1) ∧
        (∀ hns : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular e₂ 0,
          P = Point.some e₂ 0 hns → coord1 P = -1 ∧ coord2 P = 1 ∧ coord3 P = -1) ∧
        (∀ hns : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular e₃ 0,
          P = Point.some e₃ 0 hns → coord1 P = -1 ∧ coord2 P = -1 ∧ coord3 P = 1)) := by
  let WΩ : WeierstrassCurve (AlgebraicClosure ℚ) := E.baseChange (AlgebraicClosure ℚ)
  have : WΩ.IsElliptic := baseChange_isElliptic E (AlgebraicClosure ℚ)
  have : WΩ.IsShortNF := shortNF_baseChange_isShortNF E (AlgebraicClosure ℚ)
  have hns1 : WΩ.toAffine.Nonsingular e₁ 0 := by
    rw [← WΩ.toAffine.equation_iff_nonsingular, shortNF_equation_iff, hfac]; ring
  have hns2 : WΩ.toAffine.Nonsingular e₂ 0 := by
    rw [← WΩ.toAffine.equation_iff_nonsingular, shortNF_equation_iff, hfac]; ring
  have hns3 : WΩ.toAffine.Nonsingular e₃ 0 := by
    rw [← WΩ.toAffine.equation_iff_nonsingular, shortNF_equation_iff, hfac]; ring
  let T₁ : GeometricPoints E ℚ := Point.some e₁ 0 hns1
  let T₂ : GeometricPoints E ℚ := Point.some e₂ 0 hns2
  let T₃ : GeometricPoints E ℚ := Point.some e₃ 0 hns3
  have hT_class : ∀ P : GeometricPoints E ℚ, P + P = 0 → P = 0 ∨ P = T₁ ∨ P = T₂ ∨ P = T₃ := by
    intro P hP
    rcases (shortNF_two_torsion_iff WΩ P).mp hP with rfl | ⟨x, hns, rfl⟩
    · exact Or.inl rfl
    · have heq := hns.1
      rw [shortNF_equation_iff, hfac] at heq
      have h0 : (x - e₁) * (x - e₂) * (x - e₃) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp h0 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · right; left; have hx := sub_eq_zero.mp h1; subst hx; rfl
        · right; right; left; have hx := sub_eq_zero.mp h2; subst hx; rfl
      · right; right; right; have hx := sub_eq_zero.mp h3; subst hx; rfl
  have hT12 : T₁ + T₂ = T₃ := by
    have hne : ¬ (e₁ = e₂ ∧ (0 : AlgebraicClosure ℚ) = WΩ.toAffine.negY e₂ 0) := fun ⟨hx, _⟩ ↦ hne12 hx
    change Point.some e₁ 0 hns1 + Point.some e₂ 0 hns2 = Point.some e₃ 0 hns3
    rw [Point.add_some hne]
    have hsl : WΩ.toAffine.slope e₁ e₂ 0 0 = 0 := by unfold Affine.slope; simp [hne12]
    have hx : WΩ.toAffine.addX e₁ e₂ 0 = e₃ := by
      simp only [Affine.addX, WΩ.a₁_of_isShortNF, WΩ.a₂_of_isShortNF]
      linear_combination -hsum
    have hy : WΩ.toAffine.addY e₁ e₂ 0 0 = 0 := by
      simp [Affine.addY, Affine.negAddY]
    simp only [hsl, hx, hy]
  have hT1_2 : T₁ + T₁ = 0 := (shortNF_two_torsion_iff WΩ T₁).mpr (Or.inr ⟨e₁, hns1, rfl⟩)
  have hT2_2 : T₂ + T₂ = 0 := (shortNF_two_torsion_iff WΩ T₂).mpr (Or.inr ⟨e₂, hns2, rfl⟩)
  have hT3_2 : T₃ + T₃ = 0 := (shortNF_two_torsion_iff WΩ T₃).mpr (Or.inr ⟨e₃, hns3, rfl⟩)
  let coord1 (P : GeometricPoints E ℚ) : ℤˣ := if P = 0 ∨ P = T₁ then 1 else -1
  let coord2 (P : GeometricPoints E ℚ) : ℤˣ := if P = 0 ∨ P = T₂ then 1 else -1
  let coord3 (P : GeometricPoints E ℚ) : ℤˣ := if P = 0 ∨ P = T₃ then 1 else -1
  have hT_ne : T₁ ≠ 0 ∧ T₂ ≠ 0 ∧ T₃ ≠ 0 ∧ T₁ ≠ T₂ ∧ T₂ ≠ T₃ ∧ T₁ ≠ T₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; change Point.some e₁ 0 hns1 = Point.zero at h; cases h
    · intro h; change Point.some e₂ 0 hns2 = Point.zero at h; cases h
    · intro h; change Point.some e₃ 0 hns3 = Point.zero at h; cases h
    · intro h; exact hne12 (Point.some.injEq _ _ _ _ _ _ |>.mp h).1
    · intro h; exact hne23 (Point.some.injEq _ _ _ _ _ _ |>.mp h).1
    · intro h; exact hne13 (Point.some.injEq _ _ _ _ _ _ |>.mp h).1
  have hT21 : T₂ + T₁ = T₃ := by rw [add_comm, hT12]
  have hT13 : T₁ + T₃ = T₂ := by rw [← hT12, ← add_assoc, hT1_2, zero_add]
  have hT31 : T₃ + T₁ = T₂ := by rw [add_comm, hT13]
  have hT23 : T₂ + T₃ = T₁ := by rw [← hT12, add_comm T₁ T₂, ← add_assoc, hT2_2, zero_add]
  have hT32 : T₃ + T₂ = T₁ := by rw [add_comm, hT23]
  refine ⟨T₁, T₂, T₃, coord1, coord2, coord3, ⟨hns1, rfl⟩, ⟨hns2, rfl⟩, ⟨hns3, rfl⟩,
    hT_class, ⟨hT1_2, hT2_2, hT3_2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q hP hQ
    rcases hT_class P hP with rfl | rfl | rfl | rfl <;>
    rcases hT_class Q hQ with rfl | rfl | rfl | rfl <;>
    simp [coord1, hT1_2, hT2_2, hT3_2, hT12, hT21, hT13, hT31, hT23, hT32,
      hT_ne.1, hT_ne.2.1, hT_ne.2.2.1, hT_ne.2.2.2.1, hT_ne.2.2.2.2.1, hT_ne.2.2.2.2.2,
      hT_ne.2.2.2.1.symm, hT_ne.2.2.2.2.1.symm, hT_ne.2.2.2.2.2.symm]
  · intro P Q hP hQ
    rcases hT_class P hP with rfl | rfl | rfl | rfl <;>
    rcases hT_class Q hQ with rfl | rfl | rfl | rfl <;>
    simp [coord2, hT1_2, hT2_2, hT3_2, hT12, hT21, hT13, hT31, hT23, hT32,
      hT_ne.1, hT_ne.2.1, hT_ne.2.2.1, hT_ne.2.2.2.1, hT_ne.2.2.2.2.1, hT_ne.2.2.2.2.2,
      hT_ne.2.2.2.1.symm, hT_ne.2.2.2.2.1.symm, hT_ne.2.2.2.2.2.symm]
  · intro P Q hP hQ
    rcases hT_class P hP with rfl | rfl | rfl | rfl <;>
    rcases hT_class Q hQ with rfl | rfl | rfl | rfl <;>
    simp [coord3, hT1_2, hT2_2, hT3_2, hT12, hT21, hT13, hT31, hT23, hT32,
      hT_ne.1, hT_ne.2.1, hT_ne.2.2.1, hT_ne.2.2.2.1, hT_ne.2.2.2.2.1, hT_ne.2.2.2.2.2,
      hT_ne.2.2.2.1.symm, hT_ne.2.2.2.2.1.symm, hT_ne.2.2.2.2.2.symm]
  · intro P hP
    rcases hT_class P hP with rfl | rfl | rfl | rfl <;>
    simp [coord1, coord2, coord3, hT_ne.1, hT_ne.2.1, hT_ne.2.2.1,
      hT_ne.2.2.2.1, hT_ne.2.2.2.2.1, hT_ne.2.2.2.2.2,
      hT_ne.2.2.2.1.symm, hT_ne.2.2.2.2.1.symm, hT_ne.2.2.2.2.2.symm]
  · intro P Q hP hQ h1 h2
    rcases hT_class P hP with rfl | rfl | rfl | rfl <;>
    rcases hT_class Q hQ with rfl | rfl | rfl | rfl <;>
    simp [coord1, coord2, hT_ne.1, hT_ne.2.1, hT_ne.2.2.1,
      hT_ne.2.2.2.1, hT_ne.2.2.2.2.1, hT_ne.2.2.2.2.2,
      hT_ne.2.2.2.1.symm, hT_ne.2.2.2.2.1.symm, hT_ne.2.2.2.2.2.symm] at h1 h2 ⊢ <;>
    first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · intro P _
    refine ⟨fun h0 ↦ by simp [coord1, coord2, coord3, h0],
      fun _ h1 ↦ by simp [coord1, coord2, coord3, h1, T₁, T₂, T₃, hne12, hne13],
      fun _ h2 ↦ by simp [coord1, coord2, coord3, h2, T₁, T₂, T₃, hne12.symm, hne23],
      fun _ h3 ↦ by simp [coord1, coord2, coord3, h3, T₁, T₂, T₃, hne13.symm, hne23.symm]⟩

lemma H1_shortNF (E : WeierstrassCurve ℚ) [E.IsElliptic] [E.IsShortNF] :
    ∃ (m : ℕ) (b : Fin m → Cochain E),
      (∀ j, inShaTwo E (b j)) ∧
      ∀ c, inShaTwo E c → ∃ S : Finset (Fin m),
        isCoboundary E (fun g ↦ c g - ∑ j ∈ S, b j g) := by
  let WΩ : WeierstrassCurve (AlgebraicClosure ℚ) := E.baseChange (AlgebraicClosure ℚ)
  have : WΩ.IsElliptic := baseChange_isElliptic E (AlgebraicClosure ℚ)
  have : WΩ.IsShortNF := shortNF_baseChange_isShortNF E (AlgebraicClosure ℚ)
  obtain ⟨e₁, e₂, e₃, hsum, hne12, hne23, hne13, hfac⟩ := shortNF_cubic_roots WΩ
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ ({e₁, e₂, e₃} : Set (AlgebraicClosure ℚ))
  haveI : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin
      (fun z _ ↦ (algebraicClosure_rat_isAlgebraic.isAlgebraic z).isIntegral)
  haveI : NumberField K := ⟨⟩
  have he₁K : e₁ ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have he₂K : e₂ ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have he₃K : e₃ ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  let e₁' : K := ⟨e₁, he₁K⟩
  let e₂' : K := ⟨e₂, he₂K⟩
  let e₃' : K := ⟨e₃, he₃K⟩
  have hfin_nonint : ∀ x : K, { w : HeightOneSpectrum (𝓞 K) | 1 < w.valuation K x }.Finite := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact (finite_places_valuation_ne_one K x hx).subset (fun w hw ↦ ne_of_gt hw)
  have hne12' : e₁' - e₂' ≠ 0 := fun h ↦ hne12 (sub_eq_zero.mp (congrArg Subtype.val h))
  have hne13' : e₁' - e₃' ≠ 0 := fun h ↦ hne13 (sub_eq_zero.mp (congrArg Subtype.val h))
  have hne23' : e₂' - e₃' ≠ 0 := fun h ↦ hne23 (sub_eq_zero.mp (congrArg Subtype.val h))
  let badSet : Set (HeightOneSpectrum (𝓞 K)) :=
    { w | 1 < w.valuation K e₁' } ∪ { w | 1 < w.valuation K e₂' } ∪
    { w | 1 < w.valuation K e₃' } ∪ { w | w.valuation K (e₁' - e₂') ≠ 1 } ∪
    { w | w.valuation K (e₁' - e₃') ≠ 1 } ∪ { w | w.valuation K (e₂' - e₃') ≠ 1 }
  have hbad_fin : badSet.Finite :=
    (((((hfin_nonint e₁').union (hfin_nonint e₂')).union (hfin_nonint e₃')).union
      (finite_places_valuation_ne_one K (e₁' - e₂') hne12')).union
      (finite_places_valuation_ne_one K (e₁' - e₃') hne13')).union
      (finite_places_valuation_ne_one K (e₂' - e₃') hne23')
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hbad_fin.toFinset
  obtain ⟨T₁, T₂, T₃, coord1, coord2, coord3, ⟨hns1, hT1_eq⟩, ⟨hns2, hT2_eq⟩, ⟨hns3, hT3_eq⟩,
    hT_class, ⟨hT1_2, hT2_2, hT3_2⟩, hcoord1_add, hcoord2_add, hcoord3_add,
    hcoord_prod, hcoord_inj, hcoord_spec⟩ :=
    shortNF_twoTorsion_coords E e₁ e₂ e₃ hsum hne12 hne23 hne13 hfac
  let ShaSetoid : Setoid { c : Cochain E // inShaTwo E c } :=
    { r := fun c₁ c₂ ↦ isCoboundary E (fun g ↦ c₁.1 g - c₂.1 g)
      iseqv :=
        ⟨fun c ↦ ⟨0, fun g ↦ by dsimp only; simp [Point.map_zero]⟩,
         fun {c₁ c₂} ⟨P, hP⟩ ↦ ⟨-P, fun g ↦ by
           dsimp only
           have h1 : c₂.1 g - c₁.1 g = -(c₁.1 g - c₂.1 g) := by abel
           have h2 := hP g; dsimp only at h2
           rw [h1, h2, map_neg]; abel⟩,
         fun {c₁ c₂ c₃} ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ ↦ ⟨P₁ + P₂, fun g ↦ by
           dsimp only
           have h1 := hP₁ g; dsimp only at h1
           have h2 := hP₂ g; dsimp only at h2
           rw [map_add]
           have h3 : (c₁.1 g - c₂.1 g) + (c₂.1 g - c₃.1 g) = c₁.1 g - c₃.1 g := by abel
           rw [← h3, h1, h2]; abel⟩⟩ }
  suffices hShaFin : Finite (Quotient ShaSetoid) by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient ShaSetoid)
    refine ⟨m, fun j ↦ (e.symm j).out.1, fun j ↦ (e.symm j).out.2, fun c hc ↦ ?_⟩
    let q : Quotient ShaSetoid := Quotient.mk ShaSetoid ⟨c, hc⟩
    refine ⟨{e q}, ?_⟩
    have hrel : isCoboundary E (fun g ↦ c g - (e.symm (e q)).out.1 g) := by
      have h : ShaSetoid.r ⟨c, hc⟩ (e.symm (e q)).out := by
        rw [Equiv.symm_apply_apply]
        exact Quotient.exact (Quotient.out_eq q).symm
      exact h
    simpa [Finset.sum_singleton] using hrel
  have hex_2tor : ∀ c : { c : Cochain E // inShaTwo E c },
      ∃ c' : Cochain E, inShaTwo E c' ∧ isCoboundary E (fun g ↦ c.1 g - c' g) ∧
        ∀ g : Galois, c' g + c' g = 0 := by
    intro ⟨c, hc⟩
    obtain ⟨Q, hQ⟩ := hc.2.2.2
    obtain ⟨P, hP⟩ := shortNF_two_divisible WΩ Q
    let c' : Cochain E := fun g ↦ c g - (Point.map (W' := E.toAffine) g.toAlgHom P - P)
    have h2 : ∀ g, c' g + c' g = 0 := by
      intro g
      have h1 : c' g + c' g =
          (c g + c g) - (Point.map (W' := E.toAffine) g.toAlgHom (P + P) - (P + P)) := by
        simp only [c', map_add]; abel
      have hQg := hQ g; dsimp only at hQg
      rw [h1, hP, hQg, sub_self]
    have hc'_coc : isCocycle E c' :=
      isCocycle_sub hc.1 (isCoboundary_isCocycle ⟨P, fun _ ↦ rfl⟩)
    have hc'_sha : inShaTwo E c' :=
      ⟨hc'_coc,
       locallyTrivial_sub_coboundary P hc.2.1,
       fun p _ ↦ locallyTrivial_sub_coboundary P (hc.2.2.1 p),
       ⟨0, fun g ↦ by dsimp only; rw [h2 g]; simp [Point.map_zero]⟩⟩
    refine ⟨c', hc'_sha, ⟨P, fun g ↦ ?_⟩, h2⟩
    dsimp only [c']; abel
  obtain ⟨M, repKS2, hrepKS2⟩ := finite_KS2 K S
  have hkummer_in_KS2 : ∀ (c' : Cochain E), inShaTwo E c' → (∀ g, c' g + c' g = 0) →
      ∃ (γ₁ γ₂ : AlgebraicClosure ℚ) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
        (hγ₁K : γ₁ ^ 2 ∈ K) (hγ₂K : γ₂ ^ 2 ∈ K),
        (∀ g : K.fixingSubgroup,
          g.1.toAlgHom γ₁ = ((coord1 (c' g.1) : ℤ) : AlgebraicClosure ℚ) * γ₁ ∧
          g.1.toAlgHom γ₂ = ((coord2 (c' g.1) : ℤ) : AlgebraicClosure ℚ) * γ₂) ∧
        (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
          Even (WithZero.log (w.valuation K ⟨γ₁ ^ 2, hγ₁K⟩)) ∧
          Even (WithZero.log (w.valuation K ⟨γ₂ ^ 2, hγ₂K⟩))) := by
    intro c' hc' h2'
    have hGK_fix : ∀ (g : K.fixingSubgroup) (P : GeometricPoints E ℚ),
        P + P = 0 → Point.map (W' := E.toAffine) g.1.toAlgHom P = P := by
      intro g P hP
      have hfix : ∀ z ∈ K, g.1.toAlgHom z = z :=
        (IntermediateField.mem_fixingSubgroup_iff K g.1).mp g.2
      rcases hT_class P hP with rfl | rfl | rfl | rfl
      · exact Point.map_zero _
      · rw [hT1_eq]
        change Point.some (g.1.toAlgHom e₁) (g.1.toAlgHom 0) _ = Point.some e₁ 0 _
        simp [hfix e₁ he₁K]
      · rw [hT2_eq]
        change Point.some (g.1.toAlgHom e₂) (g.1.toAlgHom 0) _ = Point.some e₂ 0 _
        simp [hfix e₂ he₂K]
      · rw [hT3_eq]
        change Point.some (g.1.toAlgHom e₃) (g.1.toAlgHom 0) _ = Point.some e₃ 0 _
        simp [hfix e₃ he₃K]
    have hc'_hom : ∀ g h : K.fixingSubgroup, c' (g.1 * h.1) = c' g.1 + c' h.1 := by
      intro g h
      have hcoc : c' (g.1 * h.1) = c' g.1 + Point.map (W' := E.toAffine) g.1.toAlgHom (c' h.1) :=
        hc'.1.2 g.1 h.1
      rw [hcoc, hGK_fix g (c' h.1) (h2' h.1)]
    have hcoord0 := (hcoord_spec 0 (by simp)).1 rfl
    let χ₁ : K.fixingSubgroup →* ℤˣ :=
      { toFun := fun g ↦ coord1 (c' g.1)
        map_one' := by change coord1 (c' 1) = 1; rw [isCocycle_one hc'.1]; exact hcoord0.1
        map_mul' := fun g h ↦ by
          change coord1 (c' (g.1 * h.1)) = coord1 (c' g.1) * coord1 (c' h.1)
          rw [hc'_hom g h, hcoord1_add _ _ (h2' g.1) (h2' h.1)] }
    let χ₂ : K.fixingSubgroup →* ℤˣ :=
      { toFun := fun g ↦ coord2 (c' g.1)
        map_one' := by change coord2 (c' 1) = 1; rw [isCocycle_one hc'.1]; exact hcoord0.2.1
        map_mul' := fun g h ↦ by
          change coord2 (c' (g.1 * h.1)) = coord2 (c' g.1) * coord2 (c' h.1)
          rw [hc'_hom g h, hcoord2_add _ _ (h2' g.1) (h2' h.1)] }
    let χ₃ : K.fixingSubgroup →* ℤˣ :=
      { toFun := fun g ↦ coord3 (c' g.1)
        map_one' := by change coord3 (c' 1) = 1; rw [isCocycle_one hc'.1]; exact hcoord0.2.2
        map_mul' := fun g h ↦ by
          change coord3 (c' (g.1 * h.1)) = coord3 (c' g.1) * coord3 (c' h.1)
          rw [hc'_hom g h, hcoord3_add _ _ (h2' g.1) (h2' h.1)] }
    have hM_exists : ∃ M : IntermediateField ℚ (AlgebraicClosure ℚ),
        FiniteDimensional ℚ M ∧ K ≤ M ∧ ∀ g : Galois, g ∈ M.fixingSubgroup → c' g = 0 := by
      have hnhds : { g : Gal(AlgebraicClosure ℚ/ℚ) | c' g = c' 1 } ∈
          nhds (1 : Gal(AlgebraicClosure ℚ/ℚ)) :=
        (IsLocallyConstant.iff_eventually_eq c').mp hc'.1.1 1
      rw [krullTopology_mem_nhds_one_iff ℚ (AlgebraicClosure ℚ)] at hnhds
      obtain ⟨M₀, hM₀fin, hM₀sub⟩ := hnhds
      let M : IntermediateField ℚ (AlgebraicClosure ℚ) := K ⊔ M₀
      haveI : FiniteDimensional ℚ M₀ := hM₀fin
      haveI : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup K M₀
      refine ⟨M, inferInstance, le_sup_left, fun g hg ↦ ?_⟩
      have hg0 : g ∈ M₀.fixingSubgroup := IntermediateField.fixingSubgroup_antitone le_sup_right hg
      have h1 : c' g = c' 1 := hM₀sub hg0
      rw [h1, isCocycle_one hc'.1]
    obtain ⟨M, hMfin, hKM, hM0⟩ := hM_exists
    have hlc_chi : ∀ (χ : K.fixingSubgroup →* ℤˣ),
        (∀ g : K.fixingSubgroup, c' g.1 = 0 → χ g = 1) →
        ∃ M : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ M ∧ K ≤ M ∧
          ∀ g : K.fixingSubgroup, g.1 ∈ M.fixingSubgroup → χ g = 1 :=
      fun χ hχ ↦ ⟨M, hMfin, hKM, fun g hg ↦ hχ g (hM0 g.1 hg)⟩
    obtain ⟨γ₁, hγ₁_ne, hγ₁K, hγ₁_act⟩ :=
      kummer_extract_sqrt K χ₁ (hlc_chi χ₁ fun g hg ↦ by change coord1 (c' g.1) = 1; rw [hg]; exact hcoord0.1)
    obtain ⟨γ₂, hγ₂_ne, hγ₂K, hγ₂_act⟩ :=
      kummer_extract_sqrt K χ₂ (hlc_chi χ₂ fun g hg ↦ by change coord2 (c' g.1) = 1; rw [hg]; exact hcoord0.2.1)
    obtain ⟨γ₃, hγ₃_ne, hγ₃K, hγ₃_act⟩ :=
      kummer_extract_sqrt K χ₃ (hlc_chi χ₃ fun g hg ↦ by change coord3 (c' g.1) = 1; rw [hg]; exact hcoord0.2.2)
    have hprod_K : γ₁ * γ₂ * γ₃ ∈ K := by
      have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algebraicClosure ℚ
      rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
      intro g hg
      change g.toAlgHom (γ₁ * γ₂ * γ₃) = γ₁ * γ₂ * γ₃
      rw [map_mul, map_mul, hγ₁_act ⟨g, hg⟩, hγ₂_act ⟨g, hg⟩, hγ₃_act ⟨g, hg⟩]
      have h1 : (((coord1 (c' g) * coord2 (c' g) * coord3 (c' g) : ℤˣ) : ℤ) : AlgebraicClosure ℚ) = 1 := by
        rw [hcoord_prod (c' g) (h2' g)]; simp
      have h2 : ((coord1 (c' g) : ℤ) : AlgebraicClosure ℚ) *
          ((coord2 (c' g) : ℤ) : AlgebraicClosure ℚ) *
          ((coord3 (c' g) : ℤ) : AlgebraicClosure ℚ) = 1 := by
        have h1' : ((coord1 (c' g) : ℤ) * (coord2 (c' g) : ℤ) * (coord3 (c' g) : ℤ) : ℤ) = (1 : ℤ) := by
          have := congrArg (fun u : ℤˣ ↦ (u : ℤ)) (hcoord_prod (c' g) (h2' g))
          simpa [Units.val_mul] using this
        exact_mod_cast h1'
      calc ((coord1 (c' g) : ℤ) : AlgebraicClosure ℚ) * γ₁ *
              (((coord2 (c' g) : ℤ) : AlgebraicClosure ℚ) * γ₂) *
              (((coord3 (c' g) : ℤ) : AlgebraicClosure ℚ) * γ₃)
          = (((coord1 (c' g) : ℤ) : AlgebraicClosure ℚ) *
              ((coord2 (c' g) : ℤ) : AlgebraicClosure ℚ) *
              ((coord3 (c' g) : ℤ) : AlgebraicClosure ℚ)) * (γ₁ * γ₂ * γ₃) := by ring
        _ = γ₁ * γ₂ * γ₃ := by rw [h2, one_mul]
    refine ⟨γ₁, γ₂, hγ₁_ne, hγ₂_ne, hγ₁K, hγ₂K, fun g ↦ ⟨hγ₁_act g, hγ₂_act g⟩, ?_⟩
    intro w hwS
    have hnotbad : w ∉ badSet := fun hb ↦ hwS (hbad_fin.mem_toFinset.mpr hb)
    have hve1 : w.valuation K e₁' ≤ 1 :=
      not_lt.mp (fun h ↦ hnotbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    have hve2 : w.valuation K e₂' ≤ 1 :=
      not_lt.mp (fun h ↦ hnotbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    have hve3 : w.valuation K e₃' ≤ 1 :=
      not_lt.mp (fun h ↦ hnotbad (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    have hvd12 : w.valuation K (e₁' - e₂') = 1 :=
      not_ne_iff.mp (fun h ↦ hnotbad (Or.inl (Or.inl (Or.inr h))))
    have hvd13 : w.valuation K (e₁' - e₃') = 1 :=
      not_ne_iff.mp (fun h ↦ hnotbad (Or.inl (Or.inr h)))
    have hvd23 : w.valuation K (e₂' - e₃') = 1 :=
      not_ne_iff.mp (fun h ↦ hnotbad (Or.inr h))
    exact kummer_local_parity_at_place E K e₁' e₂' e₃' hsum hne12 hne23 hne13 hfac
      coord1 coord2 coord3 hcoord_spec c' hc' h2' γ₁ γ₂ γ₃ hγ₁_ne hγ₂_ne hγ₃_ne
      hγ₁K hγ₂K hγ₃K hprod_K hγ₁_act hγ₂_act hγ₃_act w hve1 hve2 hve3 hvd12 hvd13 hvd23
  let pickRep (q : Quotient ShaSetoid) : Cochain E := (hex_2tor q.out).choose
  have hpick_sha (q : Quotient ShaSetoid) : inShaTwo E (pickRep q) := (hex_2tor q.out).choose_spec.1
  have hpick_cob (q : Quotient ShaSetoid) : isCoboundary E (fun g ↦ q.out.1 g - pickRep q g) :=
    (hex_2tor q.out).choose_spec.2.1
  have hpick_2 (q : Quotient ShaSetoid) : ∀ g, pickRep q g + pickRep q g = 0 :=
    (hex_2tor q.out).choose_spec.2.2
  have hpair_idx : ∀ q : Quotient ShaSetoid,
      ∃ (i₁ i₂ : Fin M) (γ₁ γ₂ : AlgebraicClosure ℚ)
        (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hγ₁K : γ₁ ^ 2 ∈ K) (hγ₂K : γ₂ ^ 2 ∈ K),
        (∀ g : K.fixingSubgroup,
          g.1.toAlgHom γ₁ = ((coord1 (pickRep q g.1) : ℤ) : AlgebraicClosure ℚ) * γ₁ ∧
          g.1.toAlgHom γ₂ = ((coord2 (pickRep q g.1) : ℤ) : AlgebraicClosure ℚ) * γ₂) ∧
        (∃ u₁ : Kˣ, Units.mk0 (⟨γ₁ ^ 2, hγ₁K⟩ : K)
          (fun h ↦ pow_ne_zero 2 hγ₁ (congrArg Subtype.val h)) = repKS2 i₁ * u₁ ^ 2) ∧
        (∃ u₂ : Kˣ, Units.mk0 (⟨γ₂ ^ 2, hγ₂K⟩ : K)
          (fun h ↦ pow_ne_zero 2 hγ₂ (congrArg Subtype.val h)) = repKS2 i₂ * u₂ ^ 2) := by
    intro q
    obtain ⟨γ₁, γ₂, hγ₁, hγ₂, hγ₁K, hγ₂K, hact, hgood⟩ :=
      hkummer_in_KS2 (pickRep q) (hpick_sha q) (hpick_2 q)
    let α₁ : Kˣ := Units.mk0 ⟨γ₁ ^ 2, hγ₁K⟩ (fun h ↦ pow_ne_zero 2 hγ₁ (congrArg Subtype.val h))
    let α₂ : Kˣ := Units.mk0 ⟨γ₂ ^ 2, hγ₂K⟩ (fun h ↦ pow_ne_zero 2 hγ₂ (congrArg Subtype.val h))
    obtain ⟨i₁, u₁, hu₁⟩ := hrepKS2 α₁ (fun w hw ↦ (hgood w hw).1)
    obtain ⟨i₂, u₂, hu₂⟩ := hrepKS2 α₂ (fun w hw ↦ (hgood w hw).2)
    exact ⟨i₁, i₂, γ₁, γ₂, hγ₁, hγ₂, hγ₁K, hγ₂K, hact, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
  let toPair : Quotient ShaSetoid → Fin M × Fin M :=
    fun q ↦ ((hpair_idx q).choose, (hpair_idx q).choose_spec.choose)
  suffices hfib_fin : ∀ p : Fin M × Fin M, Finite { q : Quotient ShaSetoid // toPair q = p } by
    exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv toPair)
  intro p
  by_cases hne : Nonempty { q : Quotient ShaSetoid // toPair q = p }
  swap
  · have : IsEmpty { q : Quotient ShaSetoid // toPair q = p } := not_nonempty_iff.mp hne
    exact Finite.of_injective (β := Fin 0) isEmptyElim (fun a ↦ isEmptyElim a)
  obtain ⟨⟨q₀, hq₀⟩⟩ := hne
  have hagree : ∀ q : { q : Quotient ShaSetoid // toPair q = p },
      ∀ g : K.fixingSubgroup, pickRep q.1 g.1 = pickRep q₀ g.1 := by
    intro ⟨q, hq⟩ g
    have hspec_q := (hpair_idx q).choose_spec.choose_spec
    have hspec_0 := (hpair_idx q₀).choose_spec.choose_spec
    obtain ⟨γ₁, γ₂, hγ₁, hγ₂, hγ₁K, hγ₂K, hact_q, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := hspec_q
    obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hδ₁K, hδ₂K, hact_0, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ := hspec_0
    have hi1 : (hpair_idx q).choose = (hpair_idx q₀).choose :=
      congrArg Prod.fst (hq.trans hq₀.symm)
    have hi2 : (hpair_idx q).choose_spec.choose = (hpair_idx q₀).choose_spec.choose :=
      congrArg Prod.snd (hq.trans hq₀.symm)
    have hsame_coord : ∀ (γ δ : AlgebraicClosure ℚ) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
        (a b : ℤˣ) (hgγ : g.1.toAlgHom γ = ((a : ℤ) : AlgebraicClosure ℚ) * γ)
        (hgδ : g.1.toAlgHom δ = ((b : ℤ) : AlgebraicClosure ℚ) * δ)
        (w : Kˣ) (hw : γ ^ 2 = δ ^ 2 * ((w : K) : AlgebraicClosure ℚ) ^ 2), a = b := by
      intro γ δ _ hδ a b hgγ hgδ w hw
      have hw0 : ((w : K) : AlgebraicClosure ℚ) ≠ 0 := fun h0 ↦ w.ne_zero (Subtype.ext h0)
      have hsq : (γ / (δ * ((w : K) : AlgebraicClosure ℚ))) ^ 2 = 1 := by
        field_simp [hδ, hw0]
        linear_combination hw
      have hpm : γ / (δ * ((w : K) : AlgebraicClosure ℚ)) = 1 ∨
          γ / (δ * ((w : K) : AlgebraicClosure ℚ)) = -1 := sq_eq_one_iff.mp hsq
      have hgw : g.1.toAlgHom ((w : K) : AlgebraicClosure ℚ) = ((w : K) : AlgebraicClosure ℚ) :=
        (IntermediateField.mem_fixingSubgroup_iff K g.1).mp g.2 (w : K) (w : K).2
      have hfix_ratio : g.1.toAlgHom (γ / (δ * ((w : K) : AlgebraicClosure ℚ))) =
          γ / (δ * ((w : K) : AlgebraicClosure ℚ)) := by
        rcases hpm with h | h <;> simp [h]
      rw [map_div₀, map_mul, hgγ, hgδ, hgw] at hfix_ratio
      have hne_rat : γ / (δ * ((w : K) : AlgebraicClosure ℚ)) ≠ 0 := by
        rcases hpm with h | h <;> simp [h]
      have hb0 : ((b : ℤ) : AlgebraicClosure ℚ) ≠ 0 := by
        rcases Int.units_eq_one_or b with h | h <;> simp [h]
      have hab_eq : ((a : ℤ) : AlgebraicClosure ℚ) / ((b : ℤ) : AlgebraicClosure ℚ) = 1 := by
        have h1 : (((a : ℤ) : AlgebraicClosure ℚ) / ((b : ℤ) : AlgebraicClosure ℚ)) *
            (γ / (δ * ((w : K) : AlgebraicClosure ℚ))) =
            1 * (γ / (δ * ((w : K) : AlgebraicClosure ℚ))) := by
          calc (((a : ℤ) : AlgebraicClosure ℚ) / ((b : ℤ) : AlgebraicClosure ℚ)) *
                  (γ / (δ * ((w : K) : AlgebraicClosure ℚ)))
              = (((a : ℤ) : AlgebraicClosure ℚ) * γ) /
                  (((b : ℤ) : AlgebraicClosure ℚ) * δ * ((w : K) : AlgebraicClosure ℚ)) := by ring
            _ = γ / (δ * ((w : K) : AlgebraicClosure ℚ)) := hfix_ratio
            _ = 1 * (γ / (δ * ((w : K) : AlgebraicClosure ℚ))) := (one_mul _).symm
        exact mul_right_cancel₀ hne_rat h1
      have hab_Ω : ((a : ℤ) : AlgebraicClosure ℚ) = ((b : ℤ) : AlgebraicClosure ℚ) :=
        (div_eq_one_iff_eq hb0).mp hab_eq
      exact Units.ext (Int.cast_injective hab_Ω)
    have hunit_ratio_sq : ∀ {α β r u v : Kˣ},
        α = r * u ^ 2 → β = r * v ^ 2 → α = β * (u * v⁻¹) ^ 2 := by
      intro α β r u v hα hβ
      rw [hα, hβ]
      apply Units.ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      field_simp [v.ne_zero]
    have h1eq : coord1 (pickRep q g.1) = coord1 (pickRep q₀ g.1) := by
      refine hsame_coord γ₁ δ₁ hγ₁ hδ₁ _ _ (hact_q g).1 (hact_0 g).1 (u₁ * v₁⁻¹) ?_
      rw [hi1] at hu₁
      have hrat := hunit_ratio_sq hu₁ hv₁
      have hval := congrArg (fun z : Kˣ ↦ ((z : K) : AlgebraicClosure ℚ)) hrat
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hval
    have h2eq : coord2 (pickRep q g.1) = coord2 (pickRep q₀ g.1) := by
      refine hsame_coord γ₂ δ₂ hγ₂ hδ₂ _ _ (hact_q g).2 (hact_0 g).2 (u₂ * v₂⁻¹) ?_
      rw [hi2] at hu₂
      have hrat := hunit_ratio_sq hu₂ hv₂
      have hval := congrArg (fun z : Kˣ ↦ ((z : K) : AlgebraicClosure ℚ)) hrat
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hval
    exact hcoord_inj _ _ (hpick_2 q g.1) (hpick_2 q₀ g.1) h1eq h2eq
  haveI : Finite (Galois ⧸ K.fixingSubgroup) := finite_quotient_fixingSubgroup K
  let E2_sub := { P : GeometricPoints E ℚ // P + P = 0 }
  haveI : Finite E2_sub := by
    let f : Fin 4 → E2_sub := ![⟨0, by simp⟩, ⟨T₁, hT1_2⟩, ⟨T₂, hT2_2⟩, ⟨T₃, hT3_2⟩]
    have hsurj : Function.Surjective f := by
      rintro ⟨P, hP⟩
      rcases hT_class P hP with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    exact Finite.of_surjective f hsurj
  let diffMap : { q : Quotient ShaSetoid // toPair q = p } →
      (Galois ⧸ K.fixingSubgroup → E2_sub) := fun q coset ↦
    Quotient.lift (fun g : Galois ↦
      ⟨pickRep q.1 g - pickRep q₀ g, by
        have h1 := hpick_2 q.1 g; have h2 := hpick_2 q₀ g
        calc (pickRep q.1 g - pickRep q₀ g) + (pickRep q.1 g - pickRep q₀ g)
            = (pickRep q.1 g + pickRep q.1 g) - (pickRep q₀ g + pickRep q₀ g) := by abel
          _ = 0 := by rw [h1, h2, sub_self]⟩) (by
      intro g₁ g₂ hrel
      have hmem : g₁⁻¹ * g₂ ∈ K.fixingSubgroup := (QuotientGroup.leftRel_apply).mp hrel
      apply Subtype.ext
      have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [hg2]
      have hcoc_d := isCocycle_sub (hpick_sha q.1).1 (hpick_sha q₀).1
      have hstep := hcoc_d.2 g₁ (g₁⁻¹ * g₂)
      dsimp only at hstep
      have hzero : pickRep q.1 (g₁⁻¹ * g₂) - pickRep q₀ (g₁⁻¹ * g₂) = 0 :=
        sub_eq_zero.mpr (hagree q ⟨g₁⁻¹ * g₂, hmem⟩)
      rw [hzero, map_zero, add_zero] at hstep
      exact hstep.symm) coset
  have hdiff_inj : Function.Injective diffMap := by
    intro a b hab
    have hpt : ∀ g : Galois, pickRep a.1 g = pickRep b.1 g := by
      intro g
      have h1 := congrArg Subtype.val (congrFun hab (QuotientGroup.mk g))
      change pickRep a.1 g - pickRep q₀ g = pickRep b.1 g - pickRep q₀ g at h1
      exact sub_left_inj.mp h1
    have hcob_ab : isCoboundary E (fun g ↦ a.1.out.1 g - b.1.out.1 g) := by
      have hsub := isCoboundary_sub (hpick_cob a.1) (hpick_cob b.1)
      convert hsub using 1
      ext g
      rw [hpt g]; abel
    have hq_eq : a.1 = b.1 := by
      rw [← Quotient.out_eq a.1, ← Quotient.out_eq b.1]
      exact Quotient.sound hcob_ab
    exact Subtype.ext hq_eq
  exact Finite.of_injective diffMap hdiff_inj

end MainProof

end OMA.P_mo_402945_R2_H1

theorem OMA.solution : OMA.R_mo_402945_R2.H1 := by
  intro E _
  exact OMA.P_mo_402945_R2_H1.H1_of_shortNF E (fun E' _ _ ↦ OMA.P_mo_402945_R2_H1.H1_shortNF E')
