import OMAStatements.S_mo_402945

-- Reduction mo-402945.R2 of Is the order of 2-torsion of Shafarevich-Tate group of E/Q always a square?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Cassels-Tate and 2-divisible parity reduction for Sha(E/Q)[2]

We reduce `OMA.S_mo_402945.main` (Mazur-Rubin ShaT_2(Q), MathOverflow 402945) via the
classical Cassels-Tate pairing and 2-divisible decomposition, without assuming finiteness
of the full Shafarevich-Tate group:

1. Unconditionally proved here (Part 1 — Galois cohomology group structure):
   - Every coboundary is locally constant in the Krull topology and locally trivial at `ℝ`
     and every `ℚ_p`.
   - `locallyTrivial E c K` is independent of the choice of embedding
     `AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K` (by Galois cocycle conjugation).
   - Consequently, 2-power-torsion locally trivial cocycles modulo coboundaries form an
     abelian 2-primary torsion group `Sha2Inf E`, whose 2-torsion subgroup `TwoTorsion (Sha2Inf E)`
     is an `𝔽_2`-vector space representing `Sha(E/ℚ)[2]`.
2. Unconditionally proved here (Part 2 — Cofinitely generated 2-primary decomposition):
   - For any 2-primary torsion group `A` with finite 2-torsion `A[2]`, every `A[2^n]` is finite,
     the 2-divisible subgroup `D := ⋂_k 2^k A` is 2-divisible (via finite-fiber compactness),
     the quotient `T := A ⧸ D` is a finite abelian 2-group, and
     `0 → D[2] → A[2] → T[2] → 0` is a short exact sequence of `ZMod 2`-vector spaces.
3. Unconditionally proved here (Part 3 — Symplectic hyperbolic decomposition):
   - For any finite abelian 2-group `T` equipped with a non-degenerate alternating bi-additive
     pairing `T × T → ℚ/ℤ`, `T` splits inductively as `H ⊕ H^⊥` with `H ≅ (ℤ/2^e ℤ)²`,
     proving `Even (Module.finrank (ZMod 2) T[2])`.
4. Unconditionally proved here (Part 4 — Basis extraction):
   - `Even (Module.finrank (ZMod 2) Sha(E/ℚ)[2])` yields the explicit `Fin (2 * t)` cocycle basis
     required by `OMA.S_mo_402945.main`.

This splits `OMA.S_mo_402945.main` without over-strengthening into three independent hypotheses:
- `H1` (classical Weak Mordell-Weil): finiteness of `Sha(E/ℚ)[2]`.
- `H2` (classical Cassels 1962): alternating Cassels-Tate pairing on `Sha(E/ℚ)[2^∞]` into `ℚ/ℤ`
  with left kernel equal to the 2-divisible subgroup.
- `H3` (exact open 2-parity core, equivalent to `main` under `H1 ∧ H2`): even `𝔽_2`-dimension
  of the 2-divisible part of `Sha(E/ℚ)[2]`.
-/

namespace OMA.R_mo_402945_R2

open OMA.S_mo_402945 WeierstrassCurve.Affine
open scoped Classical

-- ============================================================================
-- Part 1: Galois cohomology group structure for Sha(E/Q)[2^inf]
-- ============================================================================

private abbrev QModZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

private abbrev Cochain (E : WeierstrassCurve ℚ) := Galois → GeometricPoints E ℚ

private def InSha2Inf (E : WeierstrassCurve ℚ) (c : Cochain E) : Prop :=
  isCocycle E c ∧ locallyTrivial E c ℝ ∧
    (∀ (p : ℕ) [Fact p.Prime], locallyTrivial E c (Padic p)) ∧
    ∃ n : ℕ, isCoboundary E (fun g ↦ (2 ^ n) • c g)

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
  | zero =>
      exact IsLocallyConstant.const 0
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

private theorem isLocallyConstant_add {α β : Type*} [TopologicalSpace α] [Add β]
    {f₁ f₂ : α → β} (h₁ : IsLocallyConstant f₁) (h₂ : IsLocallyConstant f₂) :
    IsLocallyConstant (fun a ↦ f₁ a + f₂ a) :=
  h₁.comp₂ h₂ (· + ·)

private theorem isLocallyConstant_neg {α β : Type*} [TopologicalSpace α] [Neg β]
    {f : α → β} (h : IsLocallyConstant f) :
    IsLocallyConstant (fun a ↦ -f a) :=
  h.comp (fun x ↦ -x)

private theorem isLocallyConstant_sub {α β : Type*} [TopologicalSpace α] [Sub β]
    {f₁ f₂ : α → β} (h₁ : IsLocallyConstant f₁) (h₂ : IsLocallyConstant f₂) :
    IsLocallyConstant (fun a ↦ f₁ a - f₂ a) :=
  h₁.comp₂ h₂ (· - ·)

private theorem isCocycle_zero (E : WeierstrassCurve ℚ) :
    isCocycle E (0 : Cochain E) := by
  refine ⟨IsLocallyConstant.const 0, fun g h ↦ ?_⟩
  simp [Point.map_zero]

private theorem isCocycle_add {E : WeierstrassCurve ℚ} {c₁ c₂ : Cochain E}
    (h₁ : isCocycle E c₁) (h₂ : isCocycle E c₂) :
    isCocycle E (c₁ + c₂) := by
  refine ⟨isLocallyConstant_add h₁.1 h₂.1, fun g h ↦ ?_⟩
  change c₁ (g * h) + c₂ (g * h) =
    (c₁ g + c₂ g) + Point.map (W' := E.toAffine) g.toAlgHom (c₁ h + c₂ h)
  rw [h₁.2 g h, h₂.2 g h, map_add]
  abel

private theorem isCocycle_neg {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : isCocycle E c) : isCocycle E (-c) := by
  refine ⟨isLocallyConstant_neg h.1, fun g h' ↦ ?_⟩
  change -c (g * h') = -c g + Point.map (W' := E.toAffine) g.toAlgHom (-c h')
  rw [h.2 g h', map_neg]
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

private theorem isCoboundary_zero (E : WeierstrassCurve ℚ) :
    isCoboundary E (0 : Cochain E) :=
  ⟨0, fun g ↦ by simp [Point.map_zero]⟩

private theorem isCoboundary_add {E : WeierstrassCurve ℚ} {c₁ c₂ : Cochain E}
    (h₁ : isCoboundary E c₁) (h₂ : isCoboundary E c₂) :
    isCoboundary E (c₁ + c₂) := by
  obtain ⟨P₁, hP₁⟩ := h₁
  obtain ⟨P₂, hP₂⟩ := h₂
  refine ⟨P₁ + P₂, fun g ↦ ?_⟩
  change c₁ g + c₂ g = Point.map (W' := E.toAffine) g.toAlgHom (P₁ + P₂) - (P₁ + P₂)
  rw [hP₁ g, hP₂ g, map_add]
  abel

private theorem isCoboundary_neg {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : isCoboundary E c) : isCoboundary E (-c) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨-P, fun g ↦ ?_⟩
  change -c g = Point.map (W' := E.toAffine) g.toAlgHom (-P) - (-P)
  rw [hP g, map_neg]
  abel

private theorem isCoboundary_sub {E : WeierstrassCurve ℚ} {c₁ c₂ : Cochain E}
    (h₁ : isCoboundary E c₁) (h₂ : isCoboundary E c₂) :
    isCoboundary E (fun g ↦ c₁ g - c₂ g) := by
  convert isCoboundary_add h₁ (isCoboundary_neg h₂) using 1
  ext g
  exact sub_eq_add_neg (c₁ g) (c₂ g)

private theorem isCoboundary_nsmul {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : isCoboundary E c) (n : ℕ) :
    isCoboundary E (fun g ↦ n • c g) := by
  induction n with
  | zero =>
      convert isCoboundary_zero E using 1
      ext g
      simp
  | succ m ih =>
      convert isCoboundary_add ih h using 1
      ext g
      exact succ_nsmul (c g) m

private theorem isCoboundary_isCocycle {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : isCoboundary E c) : isCocycle E c := by
  obtain ⟨P, hP⟩ := h
  have hc : c = fun g ↦ Point.map (W' := E.toAffine) g.toAlgHom P - P := funext hP
  refine ⟨?_, fun g h' ↦ ?_⟩
  · rw [hc]
    exact isLocallyConstant_sub (isLocallyConstant_orbit E P) (IsLocallyConstant.const P)
  · rw [hP (g * h'), hP g, hP h', point_map_mul, map_sub]
    abel

private theorem algHom_range_eq {K : Type} [Field K] [CharZero K]
    (i₁ i₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    ∃ σ : Galois, ∀ x, i₂ x = i₁ (σ.toAlgHom x) := by
  have hmem : ∀ (j₁ j₂ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) (x : AlgebraicClosure ℚ),
      ∃ r : AlgebraicClosure ℚ, j₁ r = j₂ x := by
    intro j₁ j₂ x
    have hint : IsIntegral ℚ x := (algebraicClosure_rat_isAlgebraic.isAlgebraic x).isIntegral
    set p : Polynomial ℚ := minpoly ℚ x
    have hsplit : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
      IsAlgClosed.splits _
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
  have hi₂_eq : i₂ = i₁.comp σ.toAlgHom := by
    ext x
    exact hσ x
  refine ⟨P₁ + Point.map (W' := E.toAffine) i₁ (c σ), fun g h hgh ↦ ?_⟩
  have hcompat : ∀ x, g.toAlgHom (i₁ x) = i₁ ((σ * h * σ⁻¹).toAlgHom x) := by
    intro x
    have h1 := hgh (σ⁻¹.toAlgHom x)
    rw [hσ (σ⁻¹.toAlgHom x), hσ (h.toAlgHom (σ⁻¹.toAlgHom x))] at h1
    have hleft : σ.toAlgHom (σ⁻¹.toAlgHom x) = x := by
      change (σ * σ⁻¹).toAlgHom x = x
      rw [mul_inv_cancel]
      rfl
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
      ext x
      exact (hcompat x).symm
    exact congrArg (fun f ↦ Point.map (W' := E.toAffine) f (c σ)) hhom
  have hstep := congrArg (Point.map (W' := E.toAffine) i₁) hcoc
  rw [map_sub, map_add, hcomm_map, hbase] at hstep
  have hmap_ch : Point.map (W' := E.toAffine) i₂ (c h) =
      Point.map (W' := E.toAffine) i₁ (Point.map (W' := E.toAffine) σ.toAlgHom (c h)) := by
    rw [hi₂_eq]
    exact (Point.map_map _ _ (c h)).symm
  rw [hmap_ch, map_add]
  have hfinal :
      Point.map (W' := E.toAffine) i₁ (Point.map (W' := E.toAffine) σ.toAlgHom (c h)) =
        Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) P₁ - P₁ +
          Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ)
            (Point.map (W' := E.toAffine) i₁ (c σ)) -
          Point.map (W' := E.toAffine) i₁ (c σ) :=
    eq_sub_of_add_eq (eq_add_of_sub_eq hstep.symm)
  rw [hfinal]
  abel

private theorem exists_algHom_closure (K : Type) [Field K] [CharZero K] :
    Nonempty (AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) := by
  have := algebraicClosure_rat_isAlgebraic
  exact ⟨IsAlgClosed.lift⟩

private theorem locallyTrivial_zero (E : WeierstrassCurve ℚ)
    (K : Type) [Field K] [CharZero K] :
    locallyTrivial E (0 : Cochain E) K := by
  obtain ⟨i⟩ := exists_algHom_closure K
  exact ⟨i, 0, fun g h _ ↦ by simp [Point.map_zero]⟩

private theorem locallyTrivial_add {E : WeierstrassCurve ℚ} {c₁ c₂ : Cochain E}
    (hc₁ : isCocycle E c₁) (hc₂ : isCocycle E c₂)
    {K : Type} [Field K] [CharZero K]
    (h₁ : locallyTrivial E c₁ K) (h₂ : locallyTrivial E c₂ K) :
    locallyTrivial E (c₁ + c₂) K := by
  obtain ⟨i⟩ := exists_algHom_closure K
  obtain ⟨P₁, hP₁⟩ := locallyTrivial_with_emb hc₁ h₁ i
  obtain ⟨P₂, hP₂⟩ := locallyTrivial_with_emb hc₂ h₂ i
  refine ⟨i, P₁ + P₂, fun g h hgh ↦ ?_⟩
  change Point.map (W' := E.toAffine) i (c₁ h + c₂ h) =
    Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) (P₁ + P₂) - (P₁ + P₂)
  rw [map_add, hP₁ g h hgh, hP₂ g h hgh, map_add]
  abel

private theorem locallyTrivial_neg {E : WeierstrassCurve ℚ} {c : Cochain E}
    {K : Type} [Field K] [CharZero K] (h : locallyTrivial E c K) :
    locallyTrivial E (-c) K := by
  obtain ⟨i, P, hP⟩ := h
  refine ⟨i, -P, fun g h' hgh ↦ ?_⟩
  change Point.map (W' := E.toAffine) i (-c h') =
    Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ) (-P) - (-P)
  rw [map_neg, hP g h' hgh, map_neg]
  abel

private theorem locallyTrivial_of_coboundary {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : isCoboundary E c) (K : Type) [Field K] [CharZero K] :
    locallyTrivial E c K := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨i⟩ := exists_algHom_closure K
  refine ⟨i, Point.map (W' := E.toAffine) i P, fun g h' hgh ↦ ?_⟩
  have h1 : Point.map (W' := E.toAffine) i (Point.map (W' := E.toAffine) h'.toAlgHom P) =
      Point.map (W' := E.toAffine) (i.comp h'.toAlgHom) P := Point.map_map _ _ P
  have h2 : Point.map (W' := E.toAffine) (g.toAlgHom.restrictScalars ℚ)
        (Point.map (W' := E.toAffine) i P) =
      Point.map (W' := E.toAffine) ((g.toAlgHom.restrictScalars ℚ).comp i) P :=
    Point.map_map _ _ P
  rw [hP h', map_sub, h1, h2]
  have hhom : i.comp h'.toAlgHom = (g.toAlgHom.restrictScalars ℚ).comp i := by
    ext x
    exact (hgh x).symm
  exact congrArg (fun f ↦ Point.map (W' := E.toAffine) f P - Point.map (W' := E.toAffine) i P) hhom

private theorem inSha2Inf_zero (E : WeierstrassCurve ℚ) :
    InSha2Inf E (0 : Cochain E) :=
  ⟨isCocycle_zero E, locallyTrivial_zero E ℝ, fun p _ ↦ locallyTrivial_zero E (Padic p),
    0, by
      convert isCoboundary_zero E using 1
      ext g
      simp⟩

private theorem inSha2Inf_add {E : WeierstrassCurve ℚ} {c₁ c₂ : Cochain E}
    (h₁ : InSha2Inf E c₁) (h₂ : InSha2Inf E c₂) :
    InSha2Inf E (c₁ + c₂) := by
  obtain ⟨hc₁, hr₁, hp₁, n₁, hn₁⟩ := h₁
  obtain ⟨hc₂, hr₂, hp₂, n₂, hn₂⟩ := h₂
  refine ⟨isCocycle_add hc₁ hc₂, locallyTrivial_add hc₁ hc₂ hr₁ hr₂,
    fun p _ ↦ locallyTrivial_add hc₁ hc₂ (hp₁ p) (hp₂ p), n₁ + n₂, ?_⟩
  have ha : isCoboundary E (fun g ↦ (2 ^ (n₁ + n₂)) • c₁ g) := by
    convert isCoboundary_nsmul hn₁ (2 ^ n₂) using 1
    ext g
    rw [pow_add, Nat.mul_comm (2 ^ n₁), mul_smul]
  have hb : isCoboundary E (fun g ↦ (2 ^ (n₁ + n₂)) • c₂ g) := by
    convert isCoboundary_nsmul hn₂ (2 ^ n₁) using 1
    ext g
    rw [pow_add, mul_smul]
  convert isCoboundary_add ha hb using 1
  ext g
  exact smul_add (2 ^ (n₁ + n₂)) (c₁ g) (c₂ g)

private theorem inSha2Inf_neg {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : InSha2Inf E c) : InSha2Inf E (-c) := by
  obtain ⟨hc, hr, hp, n, hn⟩ := h
  refine ⟨isCocycle_neg hc, locallyTrivial_neg hr, fun p _ ↦ locallyTrivial_neg (hp p), n, ?_⟩
  convert isCoboundary_neg hn using 1
  ext g
  exact smul_neg (2 ^ n) (c g)

private theorem inSha2Inf_of_coboundary {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : isCoboundary E c) : InSha2Inf E c :=
  ⟨isCoboundary_isCocycle h, locallyTrivial_of_coboundary h ℝ,
    fun p _ ↦ locallyTrivial_of_coboundary h (Padic p), 0, by
      convert h using 1
      ext g
      simp⟩

private theorem inSha2Inf_of_inShaTwo {E : WeierstrassCurve ℚ} {c : Cochain E}
    (h : inShaTwo E c) : InSha2Inf E c :=
  ⟨h.1, h.2.1, h.2.2.1, 1, by
    convert h.2.2.2 using 1
    ext g
    simp [two_smul]⟩

private noncomputable def Z1Sha2Inf (E : WeierstrassCurve ℚ) : AddSubgroup (Cochain E) where
  carrier := {c | InSha2Inf E c}
  zero_mem' := inSha2Inf_zero E
  add_mem' := fun h₁ h₂ ↦ inSha2Inf_add h₁ h₂
  neg_mem' := fun h ↦ inSha2Inf_neg h

private noncomputable def B1InZ1 (E : WeierstrassCurve ℚ) : AddSubgroup (Z1Sha2Inf E) where
  carrier := {c | isCoboundary E c.1}
  zero_mem' := isCoboundary_zero E
  add_mem' := fun h₁ h₂ ↦ isCoboundary_add h₁ h₂
  neg_mem' := fun h ↦ isCoboundary_neg h

private noncomputable abbrev Sha2Inf (E : WeierstrassCurve ℚ) := Z1Sha2Inf E ⧸ B1InZ1 E

private theorem sha2Inf_mk_eq_iff {E : WeierstrassCurve ℚ} (c₁ c₂ : Z1Sha2Inf E) :
    (QuotientAddGroup.mk c₁ : Sha2Inf E) = QuotientAddGroup.mk c₂ ↔
      isCoboundary E (fun g ↦ c₁.1 g - c₂.1 g) := by
  rw [QuotientAddGroup.eq]
  change isCoboundary E (fun g ↦ -c₁.1 g + c₂.1 g) ↔ isCoboundary E (fun g ↦ c₁.1 g - c₂.1 g)
  constructor
  · intro h
    convert isCoboundary_neg h using 1
    ext g
    change c₁.1 g - c₂.1 g = -(-c₁.1 g + c₂.1 g)
    abel
  · intro h
    convert isCoboundary_neg h using 1
    ext g
    change -c₁.1 g + c₂.1 g = -(c₁.1 g - c₂.1 g)
    abel

private theorem sha2Inf_isTwoPrimary (E : WeierstrassCurve ℚ) (x : Sha2Inf E) :
    ∃ n : ℕ, (2 ^ n) • x = 0 := by
  refine QuotientAddGroup.induction_on x (fun c ↦ ?_)
  obtain ⟨n, hn⟩ := c.2.2.2.2
  refine ⟨n, ?_⟩
  change QuotientAddGroup.mk ((2 ^ n) • c) = (0 : Sha2Inf E)
  rw [QuotientAddGroup.eq_zero_iff]
  exact hn

-- ============================================================================
-- Part 2: 2-torsion as ZMod 2-vector space & 2-divisible decomposition
-- ============================================================================

private def TwoTorsion (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x : A | x + x = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    change (a + b) + (a + b) = 0
    calc (a + b) + (a + b) = (a + a) + (b + b) := by abel
      _ = 0 := by rw [ha, hb, add_zero]
  neg_mem' := fun {a} ha ↦ by
    change (-a) + (-a) = 0
    have : (-a) + (-a) = -(a + a) := by abel
    rw [this, ha, neg_zero]

private noncomputable abbrev twoTorsionSMul {A : Type*} [AddCommGroup A]
    (c : ZMod 2) (x : TwoTorsion A) : TwoTorsion A :=
  if c = 0 then 0 else x

private noncomputable abbrev twoTorsionModule (A : Type*) [AddCommGroup A] :
    Module (ZMod 2) (TwoTorsion A) where
  smul := twoTorsionSMul
  one_smul x := by
    change twoTorsionSMul 1 x = x
    simp [twoTorsionSMul]
  mul_smul c₁ c₂ x := by
    change twoTorsionSMul (c₁ * c₂) x = twoTorsionSMul c₁ (twoTorsionSMul c₂ x)
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c ↦ by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz2 c₁ with rfl | rfl <;> rcases hz2 c₂ with rfl | rfl <;> simp [twoTorsionSMul]
  smul_zero c := by
    change twoTorsionSMul c 0 = 0
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c ↦ by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz2 c with rfl | rfl <;> simp [twoTorsionSMul]
  smul_add c x y := by
    change twoTorsionSMul c (x + y) = twoTorsionSMul c x + twoTorsionSMul c y
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c ↦ by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz2 c with rfl | rfl <;> simp [twoTorsionSMul]
  add_smul c₁ c₂ x := by
    change twoTorsionSMul (c₁ + c₂) x = twoTorsionSMul c₁ x + twoTorsionSMul c₂ x
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c ↦ by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hz2 c₁ with rfl | rfl <;> rcases hz2 c₂ with rfl | rfl
    · simp [twoTorsionSMul]
    · simp [twoTorsionSMul]
    · simp [twoTorsionSMul]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [twoTorsionSMul, h11, ↓reduceIte, h10]
      have hx : x.1 + x.1 = 0 := x.2
      exact Subtype.ext hx.symm
  zero_smul x := by
    change twoTorsionSMul 0 x = 0
    simp [twoTorsionSMul]

private def Pow2Torsion (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {x : A | (2 ^ n) • x = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    change (2 ^ n) • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha ↦ by
    change (2 ^ n) • (-a) = 0
    rw [smul_neg, ha, neg_zero]

private theorem finite_pow2Torsion {A : Type*} [AddCommGroup A]
    (hfin2 : Finite (TwoTorsion A)) : ∀ n : ℕ, Finite (Pow2Torsion A n) := by
  intro n
  induction n with
  | zero =>
      have _ : Subsingleton (Pow2Torsion A 0) :=
        ⟨fun a b ↦ Subtype.ext (by
          have ha : (2 ^ 0) • a.1 = 0 := a.2
          have hb : (2 ^ 0) • b.1 = 0 := b.2
          simp only [pow_zero, one_smul] at ha hb
          exact ha.trans hb.symm)⟩
      exact Finite.of_subsingleton
  | succ m ih =>
      let φ : Pow2Torsion A (m + 1) →+ Pow2Torsion A m :=
        { toFun := fun x ↦ ⟨2 • x.1, by
            change (2 ^ m) • (2 • x.1) = 0
            rw [← mul_smul, ← pow_succ]
            exact x.2⟩
          map_zero' := Subtype.ext (by simp)
          map_add' := fun a b ↦ Subtype.ext (by simp [smul_add]) }
      have hker : Finite φ.ker := by
        let ψ : φ.ker → TwoTorsion A := fun x ↦
          ⟨x.1.1, by
            have h := congrArg Subtype.val x.2
            change 2 • x.1.1 = 0 at h
            change x.1.1 + x.1.1 = 0
            simpa [two_smul] using h⟩
        have hinj : Function.Injective ψ := fun a b hab ↦ by
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun t : TwoTorsion A ↦ t.1) hab
        exact Finite.of_injective ψ hinj
      let _ : Fintype φ.ker := Fintype.ofFinite φ.ker
      have hfib : ∀ y : Pow2Torsion A m, Set.Finite {x : Pow2Torsion A (m + 1) | φ x = y} := by
        intro y
        by_cases hne : ∃ x₀, φ x₀ = y
        · obtain ⟨x₀, hx₀⟩ := hne
          refine Set.Finite.of_surjOn (fun k : φ.ker ↦ x₀ + k.1) ?_ Set.finite_univ
          intro x hx
          refine ⟨⟨x - x₀, ?_⟩, Set.mem_univ _, add_sub_cancel x₀ x⟩
          change φ (x - x₀) = 0
          rw [map_sub, hx, hx₀, sub_self]
        · have hempty : {x : Pow2Torsion A (m + 1) | φ x = y} = ∅ := by
            ext x
            simpa using fun hx ↦ hne ⟨x, hx⟩
          rw [hempty]
          exact Set.finite_empty
      have huniv : (Set.univ : Set (Pow2Torsion A (m + 1))).Finite := by
        have heq : (Set.univ : Set (Pow2Torsion A (m + 1))) =
            ⋃ y : Pow2Torsion A m, {x : Pow2Torsion A (m + 1) | φ x = y} := by
          ext x
          simp
        rw [heq]
        exact Set.finite_iUnion hfib
      exact Set.finite_univ_iff.mp huniv

private def Div2Sub (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x : A | ∀ k : ℕ, ∃ y : A, (2 ^ k) • y = x}
  zero_mem' := fun k ↦ ⟨0, by simp⟩
  add_mem' := fun {a b} ha hb k ↦ by
    obtain ⟨ya, hya⟩ := ha k
    obtain ⟨yb, hyb⟩ := hb k
    exact ⟨ya + yb, by rw [smul_add, hya, hyb]⟩
  neg_mem' := fun {a} ha k ↦ by
    obtain ⟨ya, hya⟩ := ha k
    exact ⟨-ya, by rw [smul_neg, hya]⟩

private theorem div2Sub_isDivisible {A : Type*} [AddCommGroup A]
    (h2 : ∀ x : A, ∃ n : ℕ, (2 ^ n) • x = 0) (hfin2 : Finite (TwoTorsion A))
    {x : A} (hx : x ∈ Div2Sub A) : ∃ u ∈ Div2Sub A, 2 • u = x := by
  obtain ⟨n, hn⟩ := h2 x
  have hfin : Finite (Pow2Torsion A (n + 1)) := finite_pow2Torsion hfin2 (n + 1)
  have _ : Fintype (Pow2Torsion A (n + 1)) := Fintype.ofFinite _
  let S : ℕ → Finset (Pow2Torsion A (n + 1)) := fun m ↦
    Finset.univ.filter (fun u ↦ 2 • u.1 = x ∧ ∃ w : A, (2 ^ m) • w = u.1)
  have hanti : ∀ m, S (m + 1) ⊆ S m := by
    intro m u hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨h2u, w, hw⟩ := hu
    exact ⟨h2u, 2 • w, by rw [← mul_smul, ← pow_succ]; exact hw⟩
  have hne : ∀ m, (S m).Nonempty := by
    intro m
    obtain ⟨w, hw⟩ := hx (m + 1)
    let u0 : A := (2 ^ m) • w
    have h2u0 : 2 • u0 = x := by
      dsimp only [u0]
      rw [← mul_smul, ← pow_succ']
      exact hw
    have hu0_tor : (2 ^ (n + 1)) • u0 = 0 := by
      rw [pow_succ, mul_smul, h2u0, hn]
    exact ⟨⟨u0, hu0_tor⟩, by simp [S, h2u0]; exact ⟨w, rfl⟩⟩
  have hmin : ∃ m₀, ∀ m ≥ m₀, (S m).card = (S m₀).card := by
    let P : ℕ → Prop := fun c ↦ ∃ m, (S m).card = c
    have hP : ∃ c, P c := ⟨(S 0).card, 0, rfl⟩
    let c₀ := Nat.find hP
    obtain ⟨m₀, hm₀⟩ := Nat.find_spec hP
    refine ⟨m₀, fun m hm ↦ ?_⟩
    have hsub : S m ⊆ S m₀ := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction d with
      | zero => exact Finset.Subset.refl _
      | succ d ih => exact Finset.Subset.trans (hanti (m₀ + d)) ih
    have hle : (S m).card ≤ (S m₀).card := Finset.card_le_card hsub
    have hge : c₀ ≤ (S m).card := Nat.find_min' hP ⟨m, rfl⟩
    omega
  obtain ⟨m₀, hm₀⟩ := hmin
  obtain ⟨u, hu⟩ := hne m₀
  have hall : ∀ m, u ∈ S m := by
    intro m
    by_cases hle : m ≤ m₀
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hsub : S m₀ ⊆ S m := by
        rw [hd]
        clear hle hd
        induction d with
        | zero => exact Finset.Subset.refl _
        | succ d ih => exact Finset.Subset.trans (hanti (m + d)) ih
      exact hsub hu
    · have hge : m₀ ≤ m := Nat.le_of_not_ge hle
      have hsub : S m ⊆ S m₀ := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
        clear hle hge
        induction d with
        | zero => exact Finset.Subset.refl _
        | succ d ih => exact Finset.Subset.trans (hanti (m₀ + d)) ih
      have heq : S m = S m₀ := Finset.eq_of_subset_of_card_le hsub (le_of_eq (hm₀ m hge).symm)
      rw [heq]
      exact hu
  refine ⟨u.1, fun m ↦ ?_, ?_⟩
  · have h := hall m
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.2
  · have h := hall 0
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1

private theorem div2Sub_pow_divisible {A : Type*} [AddCommGroup A]
    (h2 : ∀ x : A, ∃ n : ℕ, (2 ^ n) • x = 0) (hfin2 : Finite (TwoTorsion A))
    {x : A} (hx : x ∈ Div2Sub A) (k : ℕ) : ∃ u ∈ Div2Sub A, (2 ^ k) • u = x := by
  induction k generalizing x with
  | zero => exact ⟨x, hx, by simp⟩
  | succ m ih =>
      obtain ⟨v, hv, h2v⟩ := div2Sub_isDivisible h2 hfin2 hx
      obtain ⟨u, hu, hmu⟩ := ih hv
      exact ⟨u, hu, by rw [pow_succ', mul_smul, hmu, h2v]⟩

private theorem finite_quotient_div2Sub {A : Type*} [AddCommGroup A]
    (h2 : ∀ x : A, ∃ n : ℕ, (2 ^ n) • x = 0) (hfin2 : Finite (TwoTorsion A)) :
    Finite (A ⧸ Div2Sub A) := by
  have _ : Fintype (TwoTorsion A) := Fintype.ofFinite _
  let F : ℕ → Finset (TwoTorsion A) := fun k ↦
    Finset.univ.filter (fun x ↦ ∃ y : A, (2 ^ k) • y = x.1)
  have hanti : ∀ k, F (k + 1) ⊆ F k := by
    intro k x hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    exact ⟨2 • y, by rw [← mul_smul, ← pow_succ]; exact hy⟩
  have hstab : ∃ k₀, ∀ k ≥ k₀, F k = F k₀ := by
    let P : ℕ → Prop := fun c ↦ ∃ k, (F k).card = c
    have hP : ∃ c, P c := ⟨(F 0).card, 0, rfl⟩
    let c₀ := Nat.find hP
    obtain ⟨k₀, hk₀⟩ := Nat.find_spec hP
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hsub : F k ⊆ F k₀ := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => exact Finset.Subset.refl _
      | succ d ih => exact Finset.Subset.trans (hanti (k₀ + d)) ih
    have hge : c₀ ≤ (F k).card := Nat.find_min' hP ⟨k, rfl⟩
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨k₀, hk₀⟩ := hstab
  have hF_in_D : ∀ x : TwoTorsion A, x ∈ F k₀ → x.1 ∈ Div2Sub A := by
    intro x hx k
    by_cases hle : k ≤ k₀
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hsub : F k₀ ⊆ F k := by
        rw [hd]
        clear hle hd
        induction d with
        | zero => exact Finset.Subset.refl _
        | succ d ih => exact Finset.Subset.trans (hanti (k + d)) ih
      have hxk := hsub hx
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hxk
      exact hxk
    · have hge : k₀ ≤ k := Nat.le_of_not_ge hle
      have hxk : x ∈ F k := by rw [hk₀ k hge]; exact hx
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hxk
      exact hxk
  have hexp : ∀ n : ℕ, ∀ z : A, (2 ^ n) • z = 0 → (2 ^ k₀) • z ∈ Div2Sub A := by
    intro n
    induction n with
    | zero =>
        intro z hz
        simp only [pow_zero, one_smul] at hz
        rw [hz, smul_zero]
        exact (Div2Sub A).zero_mem
    | succ m ih =>
        intro z hz
        have h2z : (2 ^ m) • (2 • z) = 0 := by
          rw [← mul_smul, ← pow_succ]
          exact hz
        have h2zD : 2 • ((2 ^ k₀) • z) ∈ Div2Sub A := by
          have := ih (2 • z) h2z
          simpa [smul_comm (2 ^ k₀) 2 z] using this
        obtain ⟨d, hdD, h2d⟩ := div2Sub_isDivisible h2 hfin2 h2zD
        obtain ⟨d₀, hd₀D, hkd₀⟩ := div2Sub_pow_divisible h2 hfin2 hdD k₀
        let w : A := (2 ^ k₀) • (z - d₀)
        have hw2 : w + w = 0 := by
          change (2 ^ k₀) • (z - d₀) + (2 ^ k₀) • (z - d₀) = 0
          rw [← two_smul ℕ, smul_sub, hkd₀, smul_sub, h2d, sub_self]
        have hwF : (⟨w, hw2⟩ : TwoTorsion A) ∈ F k₀ := by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨z - d₀, rfl⟩
        have hwD : w ∈ Div2Sub A := hF_in_D ⟨w, hw2⟩ hwF
        have hsum : (2 ^ k₀) • z = w + d := by
          dsimp only [w]
          rw [smul_sub, hkd₀, sub_add_cancel]
        rw [hsum]
        exact (Div2Sub A).add_mem hwD hdD
  have hfin_k₀ : Finite (Pow2Torsion A k₀) := finite_pow2Torsion hfin2 k₀
  let π : Pow2Torsion A k₀ → A ⧸ Div2Sub A := fun x ↦ QuotientAddGroup.mk x.1
  have hsurj : Function.Surjective π := by
    intro q
    refine QuotientAddGroup.induction_on q (fun z ↦ ?_)
    obtain ⟨n, hn⟩ := h2 z
    have hzD : (2 ^ k₀) • z ∈ Div2Sub A := hexp n z hn
    obtain ⟨d, hdD, hkd⟩ := div2Sub_pow_divisible h2 hfin2 hzD k₀
    refine ⟨⟨z - d, by change (2 ^ k₀) • (z - d) = 0; rw [smul_sub, hkd, sub_self]⟩, ?_⟩
    change QuotientAddGroup.mk (z - d) = QuotientAddGroup.mk z
    rw [QuotientAddGroup.eq]
    have hneg : -(z - d) + z = d := by abel
    rw [hneg]
    exact hdD
  exact Finite.of_surjective π hsurj

private theorem finrank_twoTorsion_eq_add {A : Type*} [AddCommGroup A]
    (h2 : ∀ x : A, ∃ n : ℕ, (2 ^ n) • x = 0) (hfin2 : Finite (TwoTorsion A)) :
    let _ : Module (ZMod 2) (TwoTorsion A) := twoTorsionModule A
    let _ : Module (ZMod 2) (TwoTorsion (Div2Sub A)) := twoTorsionModule (Div2Sub A)
    let _ : Module (ZMod 2) (TwoTorsion (A ⧸ Div2Sub A)) := twoTorsionModule (A ⧸ Div2Sub A)
    Module.finrank (ZMod 2) (TwoTorsion A) =
      Module.finrank (ZMod 2) (TwoTorsion (Div2Sub A)) +
        Module.finrank (ZMod 2) (TwoTorsion (A ⧸ Div2Sub A)) := by
  let _ : Module (ZMod 2) (TwoTorsion A) := twoTorsionModule A
  let _ : Module (ZMod 2) (TwoTorsion (Div2Sub A)) := twoTorsionModule (Div2Sub A)
  let _ : Module (ZMod 2) (TwoTorsion (A ⧸ Div2Sub A)) := twoTorsionModule (A ⧸ Div2Sub A)
  let f : TwoTorsion A →ₗ[ZMod 2] TwoTorsion (A ⧸ Div2Sub A) :=
    { toFun := fun x ↦ ⟨QuotientAddGroup.mk x.1, by
        change QuotientAddGroup.mk (x.1 + x.1) = 0
        rw [x.2]; rfl⟩
      map_add' := fun a b ↦ Subtype.ext rfl
      map_smul' := fun c x ↦ by
        fin_cases c <;> (apply Subtype.ext; rfl) }
  have hsurj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    refine QuotientAddGroup.induction_on q (fun z hz ↦ ?_) hq
    have h2zD : 2 • z ∈ Div2Sub A := by
      rw [two_smul]
      exact (QuotientAddGroup.eq_zero_iff (z + z)).mp hz
    obtain ⟨d, hdD, h2d⟩ := div2Sub_isDivisible h2 hfin2 h2zD
    refine ⟨⟨z - d, by
      change (z - d) + (z - d) = 0
      have : (z - d) + (z - d) = 2 • z - 2 • d := by
        rw [two_smul, two_smul]; abel
      rw [this, h2d, sub_self]⟩, ?_⟩
    apply Subtype.ext
    change QuotientAddGroup.mk (z - d) = QuotientAddGroup.mk z
    rw [QuotientAddGroup.eq]
    have hneg : -(z - d) + z = d := by abel
    rw [hneg]
    exact hdD
  have hker_equiv : LinearMap.ker f ≃ₗ[ZMod 2] TwoTorsion (Div2Sub A) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, (QuotientAddGroup.eq_zero_iff x.1.1).mp
        (congrArg Subtype.val x.2)⟩, Subtype.ext x.1.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1, congrArg Subtype.val y.2⟩,
        Subtype.ext ((QuotientAddGroup.eq_zero_iff y.1.1).mpr y.1.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        fin_cases c <;> rfl }
  have _ : Module.Finite (ZMod 2) (TwoTorsion A) := Module.Finite.of_finite
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, hker_equiv.finrank_eq] at hrank
  omega

-- ============================================================================
-- Part 3: Symplectic hyperbolic decomposition of finite abelian 2-groups
-- ============================================================================

private theorem qModZ_2pow_cyclic {e : ℕ} (he : 1 ≤ e) {u v : QModZ}
    (hu : (2 ^ e) • u = 0) (hu' : (2 ^ (e - 1)) • u ≠ 0) (hv : (2 ^ e) • v = 0) :
    ∃ a : ℕ, a • u = v := by
  refine QuotientAddGroup.induction_on u (fun r hr hr' ↦ ?_) hu hu'
  refine QuotientAddGroup.induction_on v (fun s hs ↦ ?_) hv
  have hmem : ∀ (q : ℚ), (2 ^ e) • (QuotientAddGroup.mk q : QModZ) = 0 →
      ∃ m : ℤ, (2 ^ e : ℚ) * q = m := by
    intro q hq
    have h1 : ((2 ^ e : ℕ) • q) ∈ AddSubgroup.zmultiples (1 : ℚ) :=
      (QuotientAddGroup.eq_zero_iff _).mp hq
    obtain ⟨m, hm⟩ := h1
    refine ⟨m, ?_⟩
    simpa [nsmul_eq_mul, zsmul_eq_mul] using hm.symm
  obtain ⟨m, hm⟩ := hmem r hr
  obtain ⟨n, hn⟩ := hmem s hs
  have hodd : ¬ (2 : ℤ) ∣ m := by
    intro hdiv
    obtain ⟨k, rfl⟩ := hdiv
    apply hr'
    change (QuotientAddGroup.mk ((2 ^ (e - 1) : ℕ) • r) : QModZ) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨k, ?_⟩
    have hpow : (2 : ℚ) ^ e = 2 * (2 : ℚ) ^ (e - 1) := by
      cases e with
      | zero => omega
      | succ d => simp [pow_succ']
    have hmul : (2 : ℚ) * ((2 : ℚ) ^ (e - 1) * r) = 2 * (k : ℚ) := by
      calc (2 : ℚ) * ((2 : ℚ) ^ (e - 1) * r) = (2 : ℚ) ^ e * r := by rw [hpow]; ring
        _ = ((2 * k : ℤ) : ℚ) := hm
        _ = 2 * (k : ℚ) := by push_cast; ring
    have heq : (2 : ℚ) ^ (e - 1) * r = (k : ℚ) := mul_left_cancel₀ (by norm_num) hmul
    simpa [zsmul_eq_mul, nsmul_eq_mul] using heq.symm
  have hcop : IsCoprime m ((2 : ℤ) ^ e) := by
    have hcop2 : IsCoprime m (2 : ℤ) := by
      rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact False.elim (hodd ⟨k, by omega⟩)
      · exact ⟨1, -k, by omega⟩
    exact hcop2.pow_right
  obtain ⟨x, y, hxy⟩ := hcop
  let aInt : ℤ := (x * n) % ((2 : ℤ) ^ e)
  have ha0 : 0 ≤ aInt := Int.emod_nonneg _ (by positivity)
  refine ⟨aInt.toNat, ?_⟩
  change (QuotientAddGroup.mk (aInt.toNat • r) : QModZ) = QuotientAddGroup.mk s
  rw [QuotientAddGroup.eq]
  have hcong : ((2 : ℤ) ^ e) ∣ (aInt * m - n) := by
    have h1 : aInt ≡ x * n [ZMOD ((2 : ℤ) ^ e)] := Int.mod_modEq _ _
    have h2 : aInt * m ≡ x * n * m [ZMOD ((2 : ℤ) ^ e)] := h1.mul_right m
    have h3 : x * n * m = n - y * n * (2 : ℤ) ^ e := by
      have := congrArg (· * n) hxy
      linarith
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at h2
    have hdiv1 : ((2 : ℤ) ^ e) ∣ (aInt * m - x * n * m) := Int.dvd_of_emod_eq_zero h2
    obtain ⟨t, ht⟩ := hdiv1
    refine ⟨t - y * n, ?_⟩
    linarith
  obtain ⟨q, hq⟩ := hcong
  refine ⟨-q, ?_⟩
  have haCast : (aInt.toNat : ℚ) = (aInt : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg ha0
  have hmul : (2 : ℚ) ^ e * (-(aInt.toNat : ℚ) * r + s) = (2 : ℚ) ^ e * (-q : ℚ) := by
    have hqQ : (aInt : ℚ) * (m : ℚ) - (n : ℚ) = (2 : ℚ) ^ e * (q : ℚ) := by
      exact_mod_cast hq
    calc (2 : ℚ) ^ e * (-(aInt.toNat : ℚ) * r + s)
        = -(aInt : ℚ) * ((2 : ℚ) ^ e * r) + (2 : ℚ) ^ e * s := by rw [haCast]; ring
      _ = -(aInt : ℚ) * (m : ℚ) + (n : ℚ) := by rw [hm, hn]
      _ = -((aInt : ℚ) * (m : ℚ) - (n : ℚ)) := by ring
      _ = -((2 : ℚ) ^ e * (q : ℚ)) := by rw [hqQ]
      _ = (2 : ℚ) ^ e * (-q : ℚ) := by ring
  have hres : -(aInt.toNat : ℚ) * r + s = (-q : ℚ) :=
    mul_left_cancel₀ (by positivity) hmul
  simpa [zsmul_eq_mul, nsmul_eq_mul, neg_mul] using hres.symm

private theorem qModZ_2pow_dvd_of_smul_eq_zero {e : ℕ} (he : 1 ≤ e) {u : QModZ}
    (hu : (2 ^ e) • u = 0) (hu' : (2 ^ (e - 1)) • u ≠ 0) {a : ℤ} (ha : a • u = 0) :
    ((2 : ℤ) ^ e) ∣ a := by
  refine QuotientAddGroup.induction_on u (fun r hr hr' hra ↦ ?_) hu hu' ha
  have h1 : ((2 ^ e : ℕ) • r) ∈ AddSubgroup.zmultiples (1 : ℚ) :=
    (QuotientAddGroup.eq_zero_iff _).mp hr
  obtain ⟨m, hm⟩ := h1
  have hm' : (2 : ℚ) ^ e * r = m := by simpa [nsmul_eq_mul, zsmul_eq_mul] using hm.symm
  have hodd : ¬ (2 : ℤ) ∣ m := by
    intro hdiv
    obtain ⟨k, rfl⟩ := hdiv
    apply hr'
    change (QuotientAddGroup.mk ((2 ^ (e - 1) : ℕ) • r) : QModZ) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨k, ?_⟩
    have hpow : (2 : ℚ) ^ e = 2 * (2 : ℚ) ^ (e - 1) := by
      cases e with
      | zero => omega
      | succ d => simp [pow_succ']
    have hmul : (2 : ℚ) * ((2 : ℚ) ^ (e - 1) * r) = 2 * (k : ℚ) := by
      calc (2 : ℚ) * ((2 : ℚ) ^ (e - 1) * r) = (2 : ℚ) ^ e * r := by rw [hpow]; ring
        _ = ((2 * k : ℤ) : ℚ) := hm'
        _ = 2 * (k : ℚ) := by push_cast; ring
    have heq : (2 : ℚ) ^ (e - 1) * r = (k : ℚ) := mul_left_cancel₀ (by norm_num) hmul
    simpa [zsmul_eq_mul, nsmul_eq_mul] using heq.symm
  have h2 : (a • r) ∈ AddSubgroup.zmultiples (1 : ℚ) :=
    (QuotientAddGroup.eq_zero_iff _).mp hra
  obtain ⟨k, hk⟩ := h2
  have hk' : (a : ℚ) * r = k := by simpa [zsmul_eq_mul] using hk.symm
  have heqQ : (a * m : ℚ) = ((2 : ℤ) ^ e * k : ℚ) := by
    calc (a : ℚ) * (m : ℚ) = (a : ℚ) * ((2 : ℚ) ^ e * r) := by rw [hm']
      _ = (2 : ℚ) ^ e * ((a : ℚ) * r) := by ring
      _ = (2 : ℚ) ^ e * (k : ℚ) := by rw [hk']
      _ = ((2 : ℤ) ^ e * k : ℚ) := by push_cast; ring
  have heqZ : a * m = (2 : ℤ) ^ e * k := by exact_mod_cast heqQ
  have hcop : IsCoprime ((2 : ℤ) ^ e) m := by
    have hcop2 : IsCoprime (2 : ℤ) m := by
      rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact False.elim (hodd ⟨t, by omega⟩)
      · exact ⟨-t, 1, by omega⟩
    exact hcop2.pow_left
  exact hcop.dvd_of_dvd_mul_right ⟨k, heqZ⟩

private theorem even_finrank_twoTorsion_of_symplectic :
    ∀ (N : ℕ) (T : Type*) [AddCommGroup T] [Fintype T],
      Fintype.card T ≤ N →
      (∀ x : T, ∃ n : ℕ, (2 ^ n) • x = 0) →
      ∀ (ct : T →+ T →+ QModZ),
        (∀ x, ct x x = 0) →
        (∀ x, (∀ y, ct x y = 0) → x = 0) →
        let _ : Module (ZMod 2) (TwoTorsion T) := twoTorsionModule T
        Even (Module.finrank (ZMod 2) (TwoTorsion T)) := by
  intro N
  induction N with
  | zero =>
      intro T _ _ hcard
      exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le Fintype.card_pos hcard))
  | succ N ih =>
      intro T _ _ hcard h2 ct halt hnondeg
      dsimp only
      let _ : Module (ZMod 2) (TwoTorsion T) := twoTorsionModule T
      by_cases htriv : ∀ x : T, x = 0
      · have hsub : Subsingleton (TwoTorsion T) := ⟨fun a b ↦ Subtype.ext (by rw [htriv a.1, htriv b.1])⟩
        rw [Module.finrank_zero_of_subsingleton]
        exact ⟨0, rfl⟩
      · have hskew : ∀ a b : T, ct b a = -ct a b := by
          intro a b
          have h := halt (a + b)
          simp only [map_add, AddMonoidHom.add_apply, halt, zero_add, add_zero] at h
          exact eq_neg_of_add_eq_zero_left h
        have hex_exp : ∃ e : ℕ, ∀ x : T, (2 ^ e) • x = 0 := by
          let f : T → ℕ := fun x ↦ Classical.choose (h2 x)
          refine ⟨Finset.univ.sup f, fun x ↦ ?_⟩
          have hle : f x ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ x)
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
          rw [hd, add_comm, pow_add, mul_smul]
          dsimp only [f]
          rw [Classical.choose_spec (h2 x), smul_zero]
        let e : ℕ := Nat.find hex_exp
        have he_kill : ∀ x : T, (2 ^ e) • x = 0 := Nat.find_spec hex_exp
        have he1 : 1 ≤ e := by
          by_contra h0
          have he0 : e = 0 := by omega
          apply htriv
          intro x
          have := he_kill x
          simpa [he0] using this
        have hnot_prev : ¬ ∀ x : T, (2 ^ (e - 1)) • x = 0 :=
          Nat.find_min hex_exp (by omega)
        push Not at hnot_prev
        obtain ⟨x, hx⟩ := hnot_prev
        have hny : ¬ ∀ y : T, ct ((2 ^ (e - 1)) • x) y = 0 :=
          fun hall ↦ hx (hnondeg _ hall)
        push Not at hny
        obtain ⟨y, hy⟩ := hny
        have hct_kill : (2 ^ e) • ct x y = 0 := by
          rw [← map_nsmul, he_kill y, map_zero]
        have hct_ne : (2 ^ (e - 1)) • ct x y ≠ 0 := by
          simpa [AddMonoidHom.map_nsmul] using hy
        let H : AddSubgroup T :=
          { carrier := {z : T | ∃ a b : ℤ, z = a • x + b • y}
            zero_mem' := ⟨0, 0, by simp⟩
            add_mem' := by
              rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
              exact ⟨a₁ + a₂, b₁ + b₂, by rw [add_zsmul, add_zsmul]; abel⟩
            neg_mem' := by
              rintro _ ⟨a, b, rfl⟩
              exact ⟨-a, -b, by rw [neg_zsmul, neg_zsmul]; abel⟩ }
        let Hperp : AddSubgroup T :=
          { carrier := {z : T | ct z x = 0 ∧ ct z y = 0}
            zero_mem' := by simp
            add_mem' := fun {u v} hu hv ↦ by
              simp only [Set.mem_ofPred_eq, map_add, AddMonoidHom.add_apply, hu.1, hu.2, hv.1, hv.2,
                add_zero, and_self]
            neg_mem' := fun {u} hu ↦ by
              simp only [Set.mem_ofPred_eq, map_neg, AddMonoidHom.neg_apply, hu.1, hu.2,
                neg_zero, and_self] }
        have hdisj : ∀ z : T, z ∈ H → z ∈ Hperp → z = 0 := by
          rintro z ⟨a, b, rfl⟩ ⟨hzx, hzy⟩
          have ha0 : a • ct x y = 0 := by
            simpa [map_add, map_zsmul, halt y] using hzy
          have hb0 : b • ct x y = 0 := by
            have h1 : b • ct y x = 0 := by simpa [map_add, map_zsmul, halt x] using hzx
            rw [hskew x y, smul_neg, neg_eq_zero] at h1
            exact h1
          obtain ⟨qa, rfl⟩ := qModZ_2pow_dvd_of_smul_eq_zero he1 hct_kill hct_ne ha0
          obtain ⟨qb, rfl⟩ := qModZ_2pow_dvd_of_smul_eq_zero he1 hct_kill hct_ne hb0
          have hkx : ((2 : ℤ) ^ e) • x = 0 := by exact_mod_cast he_kill x
          have hky : ((2 : ℤ) ^ e) • y = 0 := by exact_mod_cast he_kill y
          rw [mul_comm ((2 : ℤ) ^ e) qa, mul_zsmul, hkx, smul_zero,
              mul_comm ((2 : ℤ) ^ e) qb, mul_zsmul, hky, smul_zero, add_zero]
        have hsplit : ∀ z : T, ∃ h ∈ H, ∃ w ∈ Hperp, z = h + w := by
          intro z
          have hzy_kill : (2 ^ e) • ct z y = 0 := by
            rw [← map_nsmul, he_kill y, map_zero]
          have hxz_kill : (2 ^ e) • ct x z = 0 := by
            rw [← map_nsmul, he_kill z, map_zero]
          obtain ⟨a, ha⟩ := qModZ_2pow_cyclic he1 hct_kill hct_ne hzy_kill
          obtain ⟨b, hb⟩ := qModZ_2pow_cyclic he1 hct_kill hct_ne hxz_kill
          let h : T := (a : ℤ) • x + (b : ℤ) • y
          refine ⟨h, ⟨a, b, rfl⟩, z - h, ?_, by abel⟩
          refine ⟨?_, ?_⟩
          · change ct (z - ((a : ℤ) • x + (b : ℤ) • y)) x = 0
            rw [map_sub, AddMonoidHom.sub_apply, map_add, AddMonoidHom.add_apply,
              map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, AddMonoidHom.zsmul_apply,
              halt x, smul_zero, zero_add, hskew x y, smul_neg, sub_neg_eq_add, hskew x z]
            have hbZ : (b : ℤ) • ct x y = ct x z := by exact_mod_cast hb
            rw [hbZ, neg_add_cancel]
          · change ct (z - ((a : ℤ) • x + (b : ℤ) • y)) y = 0
            rw [map_sub, AddMonoidHom.sub_apply, map_add, AddMonoidHom.add_apply,
              map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, AddMonoidHom.zsmul_apply,
              halt y, smul_zero, add_zero]
            have haZ : (a : ℤ) • ct x y = ct z y := by exact_mod_cast ha
            rw [haZ, sub_self]
        let ctP : Hperp →+ Hperp →+ QModZ :=
          { toFun := fun u ↦ (ct u.1).comp Hperp.subtype
            map_zero' := by ext v; simp
            map_add' := fun u₁ u₂ ↦ by ext v; simp }
        have hctP_alt : ∀ u : Hperp, ctP u u = 0 := fun u ↦ halt u.1
        have hctP_nondeg : ∀ u : Hperp, (∀ v : Hperp, ctP u v = 0) → u = 0 := by
          intro u hu
          apply Subtype.ext
          apply hnondeg u.1
          intro z
          obtain ⟨h, ⟨a, b, rfl⟩, w, hw, rfl⟩ := hsplit z
          rw [map_add, map_add, map_zsmul, map_zsmul, u.2.1, u.2.2, smul_zero, smul_zero,
            add_zero, zero_add]
          exact hu ⟨w, hw⟩
        have hcardP : Fintype.card Hperp ≤ N := by
          have hlt : Fintype.card Hperp < Fintype.card T := by
            have hinj : Function.Injective (Hperp.subtype : Hperp → T) := Subtype.val_injective
            have hnsurj : ¬ Function.Surjective (Hperp.subtype : Hperp → T) := by
              intro hsurj
              obtain ⟨⟨u, hu⟩, hux⟩ := hsurj x
              have hxeq : x = 0 := hdisj x ⟨1, 0, by simp⟩ (hux ▸ hu)
              apply hx
              rw [hxeq, smul_zero]
            exact Fintype.card_lt_of_injective_not_surjective _ hinj hnsurj
          omega
        have h2P : ∀ u : Hperp, ∃ n : ℕ, (2 ^ n) • u = 0 := by
          intro u
          obtain ⟨n, hn⟩ := h2 u.1
          exact ⟨n, Subtype.ext hn⟩
        have hevenP := ih Hperp hcardP h2P ctP hctP_alt hctP_nondeg
        let _ : Module (ZMod 2) (TwoTorsion H) := twoTorsionModule H
        let _ : Module (ZMod 2) (TwoTorsion Hperp) := twoTorsionModule Hperp
        have hrankH : Module.finrank (ZMod 2) (TwoTorsion H) = 2 := by
          let x₀ : H := ⟨(2 ^ (e - 1)) • x, ⟨(2 : ℤ) ^ (e - 1), 0, by simp; norm_cast⟩⟩
          let y₀ : H := ⟨(2 ^ (e - 1)) • y, ⟨0, (2 : ℤ) ^ (e - 1), by simp; norm_cast⟩⟩
          have hx₀2 : x₀ + x₀ = 0 := by
            apply Subtype.ext
            change (2 ^ (e - 1)) • x + (2 ^ (e - 1)) • x = 0
            rw [← two_smul ℕ, ← mul_smul, ← pow_succ', Nat.sub_add_cancel he1]
            exact he_kill x
          have hy₀2 : y₀ + y₀ = 0 := by
            apply Subtype.ext
            change (2 ^ (e - 1)) • y + (2 ^ (e - 1)) • y = 0
            rw [← two_smul ℕ, ← mul_smul, ← pow_succ', Nat.sub_add_cancel he1]
            exact he_kill y
          let eH : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] TwoTorsion H :=
            { toFun := fun p ↦ p.1 • (⟨x₀, hx₀2⟩ : TwoTorsion H) + p.2 • (⟨y₀, hy₀2⟩ : TwoTorsion H)
              map_add' := fun p q ↦ by simp [add_smul]; abel
              map_smul' := fun c p ↦ by simp [smul_add, mul_smul] }
          have heH_inj : Function.Injective eH := by
            intro p q hpq
            have hdiff : eH (p - q) = 0 := by rw [map_sub, hpq, sub_self]
            have hval : ((p.1 - q.1) • (⟨x₀, hx₀2⟩ : TwoTorsion H) +
                (p.2 - q.2) • (⟨y₀, hy₀2⟩ : TwoTorsion H)).1.1 = 0 :=
              congrArg (fun t : TwoTorsion H ↦ t.1.1) hdiff
            have hpair : ∀ c₁ c₂ : ZMod 2,
                (c₁ • (⟨x₀, hx₀2⟩ : TwoTorsion H) + c₂ • (⟨y₀, hy₀2⟩ : TwoTorsion H)).1.1 = 0 →
                c₁ = 0 ∧ c₂ = 0 := by
              intro c₁ c₂ h0
              have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c ↦ by
                fin_cases c
                · exact Or.inl rfl
                · exact Or.inr rfl
              rcases hz2 c₁ with rfl | rfl <;> rcases hz2 c₂ with rfl | rfl
              · exact ⟨rfl, rfl⟩
              · exfalso
                have hy0 : (2 ^ (e - 1)) • y = 0 := by simpa [y₀] using h0
                apply hct_ne
                rw [← map_nsmul, hy0, map_zero]
              · exfalso
                have hx0 : (2 ^ (e - 1)) • x = 0 := by simpa [x₀] using h0
                exact hx hx0
              · exfalso
                have hxy0 : (2 ^ (e - 1)) • x + (2 ^ (e - 1)) • y = 0 := by
                  simpa [x₀, y₀] using h0
                have := congrArg (fun t ↦ ct t y) hxy0
                rw [map_add, AddMonoidHom.add_apply, map_nsmul, map_nsmul,
                  AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, halt y, smul_zero,
                  add_zero, map_zero, AddMonoidHom.zero_apply] at this
                exact hct_ne this
            obtain ⟨h1, h2'⟩ := hpair (p.1 - q.1) (p.2 - q.2) hval
            exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2')
          have heH_surj : Function.Surjective eH := by
            rintro ⟨⟨z, ⟨a, b, rfl⟩⟩, hz2⟩
            have hz0 : (2 * a) • x + (2 * b) • y = 0 := by
              have hval := congrArg Subtype.val hz2
              change (a • x + b • y) + (a • x + b • y) = 0 at hval
              calc (2 * a) • x + (2 * b) • y = (a • x + b • y) + (a • x + b • y) := by
                    rw [mul_zsmul, mul_zsmul, two_zsmul, two_zsmul]; abel
                _ = 0 := hval
            have ha2 : (2 * a) • ct x y = 0 := by
              have := congrArg (fun t ↦ ct t y) hz0
              simpa [map_add, map_zsmul, halt y] using this
            have hb2 : (2 * b) • ct x y = 0 := by
              have := congrArg (fun t ↦ ct t x) hz0
              rw [map_add, AddMonoidHom.add_apply, map_zsmul, map_zsmul,
                AddMonoidHom.zsmul_apply, AddMonoidHom.zsmul_apply, halt x, smul_zero, zero_add,
                hskew x y, smul_neg, map_zero, AddMonoidHom.zero_apply, neg_eq_zero] at this
              exact this
            obtain ⟨qa, hqa⟩ := qModZ_2pow_dvd_of_smul_eq_zero he1 hct_kill hct_ne ha2
            obtain ⟨qb, hqb⟩ := qModZ_2pow_dvd_of_smul_eq_zero he1 hct_kill hct_ne hb2
            have hpow : (2 : ℤ) ^ e = 2 * (2 : ℤ) ^ (e - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel he1]
            have ha_eq : a = (2 : ℤ) ^ (e - 1) * qa := by
              rw [hpow] at hqa
              linarith
            have hb_eq : b = (2 : ℤ) ^ (e - 1) * qb := by
              rw [hpow] at hqb
              linarith
            refine ⟨((qa : ZMod 2), (qb : ZMod 2)), ?_⟩
            apply Subtype.ext
            apply Subtype.ext
            have hqa_smul : ((qa : ZMod 2) • (⟨x₀, hx₀2⟩ : TwoTorsion H)).1.1 = a • x := by
              rw [ha_eq, mul_comm, mul_zsmul]
              have h2x0 : (2 : ℤ) • ((2 : ℤ) ^ (e - 1) • x) = 0 := by
                rw [← mul_zsmul, ← hpow]
                exact_mod_cast he_kill x
              rcases Int.even_or_odd qa with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · have h0 : ((k + k : ℤ) : ZMod 2) = 0 := by
                  push_cast
                  have : (1 : ZMod 2) + 1 = 0 := by decide
                  calc (k : ZMod 2) + (k : ZMod 2) = ((1 : ZMod 2) + 1) * (k : ZMod 2) := by ring
                    _ = 0 := by rw [this, zero_mul]
                rw [h0, zero_smul, AddSubgroup.coe_zero, AddSubgroup.coe_zero,
                  ← two_mul, mul_comm (2 : ℤ) k, mul_zsmul, h2x0, smul_zero]
              · have h1 : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
                  push_cast
                  have h2z : (2 : ZMod 2) = 0 := by decide
                  rw [h2z, zero_mul, zero_add]
                rw [h1, one_smul, add_zsmul, one_zsmul, mul_comm (2 : ℤ) k, mul_zsmul, h2x0,
                  smul_zero, zero_add]
                change (2 ^ (e - 1)) • x = ((2 : ℤ) ^ (e - 1)) • x
                norm_cast
            have hqb_smul : ((qb : ZMod 2) • (⟨y₀, hy₀2⟩ : TwoTorsion H)).1.1 = b • y := by
              rw [hb_eq, mul_comm, mul_zsmul]
              have h2y0 : (2 : ℤ) • ((2 : ℤ) ^ (e - 1) • y) = 0 := by
                rw [← mul_zsmul, ← hpow]
                exact_mod_cast he_kill y
              rcases Int.even_or_odd qb with ⟨k, rfl⟩ | ⟨k, rfl⟩
              · have h0 : ((k + k : ℤ) : ZMod 2) = 0 := by
                  push_cast
                  have : (1 : ZMod 2) + 1 = 0 := by decide
                  calc (k : ZMod 2) + (k : ZMod 2) = ((1 : ZMod 2) + 1) * (k : ZMod 2) := by ring
                    _ = 0 := by rw [this, zero_mul]
                rw [h0, zero_smul, AddSubgroup.coe_zero, AddSubgroup.coe_zero,
                  ← two_mul, mul_comm (2 : ℤ) k, mul_zsmul, h2y0, smul_zero]
              · have h1 : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
                  push_cast
                  have h2z : (2 : ZMod 2) = 0 := by decide
                  rw [h2z, zero_mul, zero_add]
                rw [h1, one_smul, add_zsmul, one_zsmul, mul_comm (2 : ℤ) k, mul_zsmul, h2y0,
                  smul_zero, zero_add]
                change (2 ^ (e - 1)) • y = ((2 : ℤ) ^ (e - 1)) • y
                norm_cast
            change ((qa : ZMod 2) • (⟨x₀, hx₀2⟩ : TwoTorsion H)).1.1 +
              ((qb : ZMod 2) • (⟨y₀, hy₀2⟩ : TwoTorsion H)).1.1 = a • x + b • y
            rw [hqa_smul, hqb_smul]
          let equivH := LinearEquiv.ofBijective eH ⟨heH_inj, heH_surj⟩
          rw [← equivH.finrank_eq, Module.finrank_prod, Module.finrank_self]
        let eT : (TwoTorsion H × TwoTorsion Hperp) →ₗ[ZMod 2] TwoTorsion T :=
          { toFun := fun p ↦ ⟨p.1.1.1 + p.2.1.1, by
              have h1 : p.1.1.1 + p.1.1.1 = 0 := congrArg Subtype.val p.1.2
              have h2' : p.2.1.1 + p.2.1.1 = 0 := congrArg Subtype.val p.2.2
              calc (p.1.1.1 + p.2.1.1) + (p.1.1.1 + p.2.1.1)
                  = (p.1.1.1 + p.1.1.1) + (p.2.1.1 + p.2.1.1) := by abel
                _ = 0 := by rw [h1, h2', add_zero]⟩
            map_add' := fun p q ↦ Subtype.ext (by change (p.1.1.1 + q.1.1.1) + (p.2.1.1 + q.2.1.1) =
              (p.1.1.1 + p.2.1.1) + (q.1.1.1 + q.2.1.1); abel)
            map_smul' := fun c p ↦ by
              rcases eq_or_ne c 0 with rfl | hc
              · simp
              · have hc1 : c = 1 := by
                  fin_cases c
                  · exact False.elim (hc rfl)
                  · rfl
                subst hc1
                simp }
        have heT_inj : Function.Injective eT := by
          intro p q hpq
          have hval : p.1.1.1 + p.2.1.1 = q.1.1.1 + q.2.1.1 := congrArg Subtype.val hpq
          have hdiff : p.1.1.1 - q.1.1.1 = q.2.1.1 - p.2.1.1 := by
            calc p.1.1.1 - q.1.1.1 = (p.1.1.1 + p.2.1.1) - q.1.1.1 - p.2.1.1 := by abel
              _ = (q.1.1.1 + q.2.1.1) - q.1.1.1 - p.2.1.1 := by rw [hval]
              _ = q.2.1.1 - p.2.1.1 := by abel
          have hHmem : p.1.1.1 - q.1.1.1 ∈ H := H.sub_mem p.1.1.2 q.1.1.2
          have hPmem : p.1.1.1 - q.1.1.1 ∈ Hperp := by
            rw [hdiff]
            exact Hperp.sub_mem q.2.1.2 p.2.1.2
          have h0 : p.1.1.1 - q.1.1.1 = 0 := hdisj _ hHmem hPmem
          have h1 : p.1 = q.1 := Subtype.ext (Subtype.ext (sub_eq_zero.mp h0))
          have h2' : p.2 = q.2 := Subtype.ext (Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans h0)).symm)
          exact Prod.ext h1 h2'
        have heT_surj : Function.Surjective eT := by
          rintro ⟨z, hz2⟩
          obtain ⟨h, hh, w, hw, rfl⟩ := hsplit z
          have h2h_eq : h + h = -(w + w) := by
            calc h + h = ((h + w) + (h + w)) - (w + w) := by abel
              _ = -(w + w) := by rw [hz2, zero_sub]
          have h2h0 : h + h = 0 := hdisj (h + h) (H.add_mem hh hh)
            (h2h_eq ▸ Hperp.neg_mem (Hperp.add_mem hw hw))
          have h2w0 : w + w = 0 := by
            rw [h2h0] at h2h_eq
            exact neg_eq_zero.mp h2h_eq.symm
          exact ⟨(⟨⟨h, hh⟩, Subtype.ext h2h0⟩, ⟨⟨w, hw⟩, Subtype.ext h2w0⟩), rfl⟩
        let equivT := LinearEquiv.ofBijective eT ⟨heT_inj, heT_surj⟩
        have _ : Module.Finite (ZMod 2) (TwoTorsion H) := Module.Finite.of_finite
        have _ : Module.Finite (ZMod 2) (TwoTorsion Hperp) := Module.Finite.of_finite
        dsimp only at hevenP
        rw [← equivT.finrank_eq, Module.finrank_prod, hrankH]
        obtain ⟨k, hk⟩ := hevenP
        exact ⟨k + 1, by omega⟩

-- ============================================================================
-- Part 4: Basis extraction & ZMod 2 cardinality helper
-- ============================================================================

private theorem exists_basis_of_even_finrank {E : WeierstrassCurve ℚ}
    (hfin : Finite (TwoTorsion (Sha2Inf E)))
    (heven : let _ : Module (ZMod 2) (TwoTorsion (Sha2Inf E)) := twoTorsionModule (Sha2Inf E)
             Even (Module.finrank (ZMod 2) (TwoTorsion (Sha2Inf E)))) :
    ∃ (t : ℕ) (b : Fin (2 * t) → Cochain E),
      (∀ j, inShaTwo E (b j)) ∧
      ∀ c, inShaTwo E c →
        ∃! S : Finset (Fin (2 * t)), isCoboundary E (fun g ↦ c g - ∑ j ∈ S, b j g) := by
  let _ : Module (ZMod 2) (TwoTorsion (Sha2Inf E)) := twoTorsionModule (Sha2Inf E)
  have _ : Module.Finite (ZMod 2) (TwoTorsion (Sha2Inf E)) := Module.Finite.of_finite
  obtain ⟨t, ht⟩ := heven
  have hdim : Module.finrank (ZMod 2) (TwoTorsion (Sha2Inf E)) = 2 * t := by omega
  let B := (Module.finBasis (ZMod 2) (TwoTorsion (Sha2Inf E))).reindex (finCongr hdim)
  have hrep : ∀ j : Fin (2 * t),
      ∃ c : Z1Sha2Inf E, QuotientAddGroup.mk c = (B j).1 :=
    fun j ↦ QuotientAddGroup.mk_surjective (B j).1
  let bZ : Fin (2 * t) → Z1Sha2Inf E := fun j ↦ Classical.choose (hrep j)
  have hbZ_mk : ∀ j, (QuotientAddGroup.mk (bZ j) : Sha2Inf E) = (B j).1 :=
    fun j ↦ Classical.choose_spec (hrep j)
  have hb_shaTwo : ∀ j, inShaTwo E (bZ j).1 := by
    intro j
    have h2 : (QuotientAddGroup.mk (bZ j + bZ j) : Sha2Inf E) = 0 := by
      change (QuotientAddGroup.mk (bZ j) : Sha2Inf E) + QuotientAddGroup.mk (bZ j) = 0
      rw [hbZ_mk j]
      exact (B j).2
    have hcob : isCoboundary E (fun g ↦ (bZ j).1 g + (bZ j).1 g) :=
      (QuotientAddGroup.eq_zero_iff (bZ j + bZ j)).mp h2
    exact ⟨(bZ j).2.1, (bZ j).2.2.1, (bZ j).2.2.2.1, hcob⟩
  refine ⟨t, fun j ↦ (bZ j).1, hb_shaTwo, fun c hc ↦ ?_⟩
  let cZ : Z1Sha2Inf E := ⟨c, inSha2Inf_of_inShaTwo hc⟩
  have hc2 : (QuotientAddGroup.mk cZ : Sha2Inf E) + QuotientAddGroup.mk cZ = 0 :=
    (QuotientAddGroup.eq_zero_iff (cZ + cZ)).mpr hc.2.2.2
  let v : TwoTorsion (Sha2Inf E) := ⟨QuotientAddGroup.mk cZ, hc2⟩
  have hsum_mk : ∀ S : Finset (Fin (2 * t)),
      (QuotientAddGroup.mk (∑ j ∈ S, bZ j) : Sha2Inf E) = (∑ j ∈ S, B j).1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        change (QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (∑ j ∈ s, bZ j) =
          (B a).1 + (∑ j ∈ s, B j).1
        rw [hbZ_mk a, ih]
  have hsum_val : ∀ S : Finset (Fin (2 * t)),
      (∑ j ∈ S, bZ j).1 = fun g ↦ ∑ j ∈ S, (bZ j).1 g := by
    intro S
    ext g
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact congrArg ((bZ a).1 g + ·) ih
  have hiff : ∀ S : Finset (Fin (2 * t)),
      isCoboundary E (fun g ↦ c g - ∑ j ∈ S, (bZ j).1 g) ↔ v = ∑ j ∈ S, B j := by
    intro S
    have heqfun : (fun g ↦ c g - ∑ j ∈ S, (bZ j).1 g) =
        fun g ↦ cZ.1 g - (∑ j ∈ S, bZ j).1 g := by
      ext g
      rw [hsum_val S]
    rw [heqfun, ← sha2Inf_mk_eq_iff cZ (∑ j ∈ S, bZ j), hsum_mk S]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  let S₀ : Finset (Fin (2 * t)) := Finset.univ.filter (fun j ↦ B.repr v j ≠ 0)
  have hrepr_sum : ∀ S : Finset (Fin (2 * t)),
      ∑ j ∈ S, B j = ∑ j : Fin (2 * t), (if j ∈ S then (1 : ZMod 2) else 0) • B j := by
    intro S
    have hite : ∀ j : Fin (2 * t),
        (if j ∈ S then (1 : ZMod 2) else 0) • B j = if j ∈ S then B j else 0 := by
      intro j
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) (fun _ _ ↦ rfl)
  have hv_eq : v = ∑ j ∈ S₀, B j := by
    rw [hrepr_sum S₀]
    conv_lhs => rw [← B.sum_repr v]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    have hcases : B.repr v j = 0 ∨ B.repr v j = 1 := by
      generalize B.repr v j = c
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with h0 | h1
    · simp [S₀, h0]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [S₀, h1, h10]
  refine ⟨S₀, (hiff S₀).mpr hv_eq, fun S hS ↦ ?_⟩
  have hvS : v = ∑ j ∈ S, B j := (hiff S).mp hS
  ext j
  have hcoord : B.repr v j = if j ∈ S then 1 else 0 := by
    rw [hvS, map_sum, Finsupp.finsetSum_apply]
    simp [B.repr_self, Finsupp.single_apply]
  simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, hcoord]
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj]

private theorem finrank_divTwo_even_of_basis {E : WeierstrassCurve ℚ}
    (t : ℕ) (b : Fin (2 * t) → Cochain E)
    (hb : ∀ j, inShaTwo E (b j) ∧
      ∀ k : ℕ, ∃ c', InSha2Inf E c' ∧ isCoboundary E (fun g ↦ (2 ^ k) • c' g - b j g))
    (huniq : ∀ c,
      (inShaTwo E c ∧
        ∀ k : ℕ, ∃ c', InSha2Inf E c' ∧ isCoboundary E (fun g ↦ (2 ^ k) • c' g - c g)) →
      ∃! S : Finset (Fin (2 * t)), isCoboundary E (fun g ↦ c g - ∑ j ∈ S, b j g)) :
    let _ : Module (ZMod 2) (TwoTorsion (Div2Sub (Sha2Inf E))) :=
      twoTorsionModule (Div2Sub (Sha2Inf E))
    Even (Module.finrank (ZMod 2) (TwoTorsion (Div2Sub (Sha2Inf E)))) := by
  let _ : Module (ZMod 2) (TwoTorsion (Div2Sub (Sha2Inf E))) :=
    twoTorsionModule (Div2Sub (Sha2Inf E))
  have hdiv_iff : ∀ c : Z1Sha2Inf E,
      (QuotientAddGroup.mk c : Sha2Inf E) ∈ Div2Sub (Sha2Inf E) ↔
        ∀ k : ℕ, ∃ c', InSha2Inf E c' ∧ isCoboundary E (fun g ↦ (2 ^ k) • c' g - c.1 g) := by
    intro c
    constructor
    · intro h k
      obtain ⟨y, hy⟩ := h k
      obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective y
      refine ⟨c'.1, c'.2, (sha2Inf_mk_eq_iff ((2 ^ k) • c') c).mp hy⟩
    · intro h k
      obtain ⟨c', hc', hcob⟩ := h k
      exact ⟨QuotientAddGroup.mk ⟨c', hc'⟩,
        (sha2Inf_mk_eq_iff ((2 ^ k) • (⟨c', hc'⟩ : Z1Sha2Inf E)) c).mpr hcob⟩
  let bZ : Fin (2 * t) → Z1Sha2Inf E := fun j ↦ ⟨b j, inSha2Inf_of_inShaTwo (hb j).1⟩
  let φ : Finset (Fin (2 * t)) → TwoTorsion (Div2Sub (Sha2Inf E)) := fun S ↦
    ⟨⟨QuotientAddGroup.mk (∑ j ∈ S, bZ j), by
        have hsum_in : ∀ s : Finset (Fin (2 * t)),
            (QuotientAddGroup.mk (∑ j ∈ s, bZ j) : Sha2Inf E) ∈ Div2Sub (Sha2Inf E) := by
          intro s
          induction s using Finset.induction_on with
          | empty => exact (Div2Sub (Sha2Inf E)).zero_mem
          | @insert a s has ih =>
              rw [Finset.sum_insert has]
              exact (Div2Sub (Sha2Inf E)).add_mem ((hdiv_iff (bZ a)).mpr (hb a).2) ih
        exact hsum_in S⟩, by
      apply Subtype.ext
      change (QuotientAddGroup.mk (∑ j ∈ S, bZ j) : Sha2Inf E) +
        QuotientAddGroup.mk (∑ j ∈ S, bZ j) = 0
      induction S using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty, QuotientAddGroup.mk_zero]
          abel
      | @insert a s has ih =>
          rw [Finset.sum_insert has]
          have ha2 : (QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (bZ a) = 0 :=
            (QuotientAddGroup.eq_zero_iff (bZ a + bZ a)).mpr (hb a).1.2.2.2
          change ((QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (∑ j ∈ s, bZ j)) +
            ((QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (∑ j ∈ s, bZ j)) = 0
          calc ((QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (∑ j ∈ s, bZ j)) +
              ((QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (∑ j ∈ s, bZ j))
              = ((QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (bZ a)) +
                ((QuotientAddGroup.mk (∑ j ∈ s, bZ j) : Sha2Inf E) +
                  QuotientAddGroup.mk (∑ j ∈ s, bZ j)) := by abel
            _ = 0 := by rw [ha2, ih]; abel⟩
  have hsum_val : ∀ S : Finset (Fin (2 * t)),
      (∑ j ∈ S, bZ j).1 = fun g ↦ ∑ j ∈ S, b j g := by
    intro S
    ext g
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact congrArg (b a g + ·) ih
  have hbij : Function.Bijective φ := by
    constructor
    · intro S₁ S₂ heq
      have h1 : (QuotientAddGroup.mk (∑ j ∈ S₁, bZ j) : Sha2Inf E) =
          QuotientAddGroup.mk (∑ j ∈ S₂, bZ j) :=
        congrArg (fun x ↦ x.1.1) heq
      have hc_shaTwo : inShaTwo E (∑ j ∈ S₁, bZ j).1 := by
        have h2 := (φ S₁).2
        have h2' : (QuotientAddGroup.mk ((∑ j ∈ S₁, bZ j) + (∑ j ∈ S₁, bZ j)) : Sha2Inf E) = 0 :=
          congrArg Subtype.val h2
        exact ⟨(∑ j ∈ S₁, bZ j).2.1, (∑ j ∈ S₁, bZ j).2.2.1, (∑ j ∈ S₁, bZ j).2.2.2.1,
          (QuotientAddGroup.eq_zero_iff _).mp h2'⟩
      have hc_div : ∀ k : ℕ, ∃ c', InSha2Inf E c' ∧
          isCoboundary E (fun g ↦ (2 ^ k) • c' g - (∑ j ∈ S₁, bZ j).1 g) :=
        (hdiv_iff (∑ j ∈ S₁, bZ j)).mp (φ S₁).1.2
      obtain ⟨S₀, _, hS₀u⟩ := huniq (∑ j ∈ S₁, bZ j).1 ⟨hc_shaTwo, hc_div⟩
      have hS₁ : isCoboundary E (fun g ↦ (∑ j ∈ S₁, bZ j).1 g - ∑ j ∈ S₁, b j g) := by
        have h0 : (fun g ↦ (∑ j ∈ S₁, bZ j).1 g - ∑ j ∈ S₁, b j g) = 0 := by
          ext g
          rw [hsum_val S₁]
          exact sub_self _
        rw [h0]
        exact isCoboundary_zero E
      have hS₂ : isCoboundary E (fun g ↦ (∑ j ∈ S₁, bZ j).1 g - ∑ j ∈ S₂, b j g) := by
        have h2 : (fun g ↦ (∑ j ∈ S₁, bZ j).1 g - ∑ j ∈ S₂, b j g) =
            fun g ↦ (∑ j ∈ S₁, bZ j).1 g - (∑ j ∈ S₂, bZ j).1 g := by
          ext g
          rw [hsum_val S₂]
        rw [h2]
        exact (sha2Inf_mk_eq_iff (∑ j ∈ S₁, bZ j) (∑ j ∈ S₂, bZ j)).mp h1
      exact (hS₀u S₁ hS₁).trans (hS₀u S₂ hS₂).symm
    · rintro ⟨⟨q, hqD⟩, hq2⟩
      obtain ⟨cZ, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hc_shaTwo : inShaTwo E cZ.1 :=
        ⟨cZ.2.1, cZ.2.2.1, cZ.2.2.2.1,
          (QuotientAddGroup.eq_zero_iff (cZ + cZ)).mp (congrArg Subtype.val hq2)⟩
      have hc_div := (hdiv_iff cZ).mp hqD
      obtain ⟨S, hS, _⟩ := huniq cZ.1 ⟨hc_shaTwo, hc_div⟩
      refine ⟨S, Subtype.ext (Subtype.ext ?_)⟩
      change (QuotientAddGroup.mk (∑ j ∈ S, bZ j) : Sha2Inf E) = QuotientAddGroup.mk cZ
      rw [eq_comm, sha2Inf_mk_eq_iff, hsum_val S]
      exact hS
  have _ : Fintype (TwoTorsion (Div2Sub (Sha2Inf E))) :=
    Fintype.ofEquiv (Finset (Fin (2 * t))) (Equiv.ofBijective φ hbij)
  have _ : Module.Finite (ZMod 2) (TwoTorsion (Div2Sub (Sha2Inf E))) := Module.Finite.of_finite
  have hcard1 : Fintype.card (TwoTorsion (Div2Sub (Sha2Inf E))) = 2 ^ (2 * t) := by
    rw [← Fintype.card_congr (Equiv.ofBijective φ hbij), Fintype.card_finset, Fintype.card_fin]
  have hcard2 : Fintype.card (TwoTorsion (Div2Sub (Sha2Inf E))) =
      2 ^ Module.finrank (ZMod 2) (TwoTorsion (Div2Sub (Sha2Inf E))) := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := TwoTorsion (Div2Sub (Sha2Inf E)))
    simpa [ZMod.card] using this
  have hdim : Module.finrank (ZMod 2) (TwoTorsion (Div2Sub (Sha2Inf E))) = 2 * t :=
    Nat.pow_right_injective (by omega : 2 ≤ 2) (hcard2.symm.trans hcard1)
  exact ⟨t, by omega⟩

private theorem finite_twoTorsion_of_span {E : WeierstrassCurve ℚ}
    (m : ℕ) (bm : Fin m → Cochain E) (hbm : ∀ j, inShaTwo E (bm j))
    (hbm_span : ∀ c, inShaTwo E c →
      ∃ S : Finset (Fin m), isCoboundary E (fun g ↦ c g - ∑ j ∈ S, bm j g)) :
    Finite (TwoTorsion (Sha2Inf E)) := by
  let bZ : Fin m → Z1Sha2Inf E := fun j ↦ ⟨bm j, inSha2Inf_of_inShaTwo (hbm j)⟩
  have hsum_val : ∀ S : Finset (Fin m), (∑ j ∈ S, bZ j).1 = fun g ↦ ∑ j ∈ S, bm j g := by
    intro S
    ext g
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact congrArg (bm a g + ·) ih
  let ψ : Finset (Fin m) → TwoTorsion (Sha2Inf E) := fun S ↦
    ⟨QuotientAddGroup.mk (∑ j ∈ S, bZ j), by
      change (QuotientAddGroup.mk (∑ j ∈ S, bZ j) : Sha2Inf E) +
        QuotientAddGroup.mk (∑ j ∈ S, bZ j) = 0
      induction S using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty, QuotientAddGroup.mk_zero]
          abel
      | @insert a s has ih =>
          rw [Finset.sum_insert has]
          have ha2 : (QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (bZ a) = 0 :=
            (QuotientAddGroup.eq_zero_iff (bZ a + bZ a)).mpr (hbm a).2.2.2
          change ((QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (∑ j ∈ s, bZ j)) +
            ((QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (∑ j ∈ s, bZ j)) = 0
          calc ((QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (∑ j ∈ s, bZ j)) +
              ((QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (∑ j ∈ s, bZ j))
              = ((QuotientAddGroup.mk (bZ a) : Sha2Inf E) + QuotientAddGroup.mk (bZ a)) +
                ((QuotientAddGroup.mk (∑ j ∈ s, bZ j) : Sha2Inf E) +
                  QuotientAddGroup.mk (∑ j ∈ s, bZ j)) := by abel
            _ = 0 := by rw [ha2, ih]; abel⟩
  have hsurj : Function.Surjective ψ := by
    rintro ⟨q, hq2⟩
    obtain ⟨cZ, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hc : inShaTwo E cZ.1 :=
      ⟨cZ.2.1, cZ.2.2.1, cZ.2.2.2.1, (QuotientAddGroup.eq_zero_iff (cZ + cZ)).mp hq2⟩
    obtain ⟨S, hS⟩ := hbm_span cZ.1 hc
    refine ⟨S, Subtype.ext ?_⟩
    change (QuotientAddGroup.mk (∑ j ∈ S, bZ j) : Sha2Inf E) = QuotientAddGroup.mk cZ
    rw [eq_comm, sha2Inf_mk_eq_iff, hsum_val S]
    exact hS
  exact Finite.of_surjective ψ hsurj

private theorem exists_ctSha {E : WeierstrassCurve ℚ}
    (ct_raw : Cochain E → Cochain E → QModZ)
    (hct_add : ∀ c₁ c₂ c₃, InSha2Inf E c₁ → InSha2Inf E c₂ → InSha2Inf E c₃ →
      ct_raw (fun g ↦ c₁ g + c₂ g) c₃ = ct_raw c₁ c₃ + ct_raw c₂ c₃ ∧
      ct_raw c₁ (fun g ↦ c₂ g + c₃ g) = ct_raw c₁ c₂ + ct_raw c₁ c₃)
    (hct_cob : ∀ c₁ c₂, InSha2Inf E c₁ → isCoboundary E c₂ →
      ct_raw c₁ c₂ = 0 ∧ ct_raw c₂ c₁ = 0)
    (hct_alt : ∀ c, InSha2Inf E c → ct_raw c c = 0)
    (hct_ker : ∀ c, InSha2Inf E c →
      ((∀ c', InSha2Inf E c' → ct_raw c c' = 0) ↔
        ∀ k : ℕ, ∃ c', InSha2Inf E c' ∧ isCoboundary E (fun g ↦ (2 ^ k) • c' g - c g))) :
    ∃ ctSha : Sha2Inf E →+ Sha2Inf E →+ QModZ,
      (∀ x : Sha2Inf E, ctSha x x = 0) ∧
      (∀ x : Sha2Inf E, (∀ y : Sha2Inf E, ctSha x y = 0) ↔ x ∈ Div2Sub (Sha2Inf E)) := by
  have hct_zero_left : ∀ c, InSha2Inf E c → ct_raw 0 c = 0 :=
    fun c hc ↦ (hct_cob c 0 hc (isCoboundary_zero E)).2
  let ctSha : Sha2Inf E →+ Sha2Inf E →+ QModZ :=
    { toFun := fun x ↦
        { toFun := QuotientAddGroup.lift (B1InZ1 E)
            { toFun := fun c₂ ↦ QuotientAddGroup.lift (B1InZ1 E)
                { toFun := fun c₁ ↦ ct_raw c₁.1 c₂.1
                  map_zero' := hct_zero_left c₂.1 c₂.2
                  map_add' := fun a b ↦ (hct_add a.1 b.1 c₂.1 a.2 b.2 c₂.2).1 }
                (fun a ha ↦ (hct_cob c₂.1 a.1 c₂.2 ha).2) x
              map_zero' := QuotientAddGroup.induction_on x
                (fun c₁ ↦ (hct_cob c₁.1 0 c₁.2 (isCoboundary_zero E)).1)
              map_add' := fun a b ↦ QuotientAddGroup.induction_on x
                (fun c₁ ↦ (hct_add c₁.1 a.1 b.1 c₁.2 a.2 b.2).2) }
            (fun a ha ↦ QuotientAddGroup.induction_on x (fun c₁ ↦ (hct_cob c₁.1 a.1 c₁.2 ha).1))
          map_zero' := by
            change QuotientAddGroup.lift _ _ _ (QuotientAddGroup.mk (0 : Z1Sha2Inf E)) = 0
            simp only [QuotientAddGroup.lift_mk]
            exact QuotientAddGroup.induction_on x
              (fun c₁ ↦ (hct_cob c₁.1 0 c₁.2 (isCoboundary_zero E)).1)
          map_add' := fun y₁ y₂ ↦ by
            refine QuotientAddGroup.induction_on y₁ (fun c₁ ↦ ?_)
            refine QuotientAddGroup.induction_on y₂ (fun c₂ ↦ ?_)
            refine QuotientAddGroup.induction_on x (fun cx ↦ ?_)
            exact (hct_add cx.1 c₁.1 c₂.1 cx.2 c₁.2 c₂.2).2 }
      map_zero' := by
        ext cy
        exact hct_zero_left cy.1 cy.2
      map_add' := fun x₁ x₂ ↦ by
        ext cy
        refine QuotientAddGroup.induction_on x₁ (fun c₁ ↦ ?_)
        refine QuotientAddGroup.induction_on x₂ (fun c₂ ↦ ?_)
        exact (hct_add c₁.1 c₂.1 cy.1 c₁.2 c₂.2 cy.2).1 }
  refine ⟨ctSha, fun x ↦ QuotientAddGroup.induction_on x (fun c ↦ hct_alt c.1 c.2), fun x ↦ ?_⟩
  refine QuotientAddGroup.induction_on x (fun c ↦ ?_)
  have hall : (∀ y : Sha2Inf E, ctSha (QuotientAddGroup.mk c) y = 0) ↔
      (∀ c', InSha2Inf E c' → ct_raw c.1 c' = 0) := by
    constructor
    · intro h c' hc'
      exact h (QuotientAddGroup.mk ⟨c', hc'⟩)
    · intro h y
      exact QuotientAddGroup.induction_on y (fun c' ↦ h c'.1 c'.2)
  rw [hall, hct_ker c.1 c.2]
  constructor
  · intro h k
    obtain ⟨c', hc', hcob⟩ := h k
    exact ⟨QuotientAddGroup.mk ⟨c', hc'⟩,
      (sha2Inf_mk_eq_iff ((2 ^ k) • (⟨c', hc'⟩ : Z1Sha2Inf E)) c).mpr hcob⟩
  · intro h k
    obtain ⟨y, hy⟩ := h k
    obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c'.1, c'.2, (sha2Inf_mk_eq_iff ((2 ^ k) • c') c).mp hy⟩

private theorem exists_ctQuot {A : Type*} [AddCommGroup A]
    (ct : A →+ A →+ QModZ) (halt : ∀ x, ct x x = 0)
    (hker : ∀ x, (∀ y, ct x y = 0) ↔ x ∈ Div2Sub A) :
    ∃ ctQ : (A ⧸ Div2Sub A) →+ (A ⧸ Div2Sub A) →+ QModZ,
      (∀ u, ctQ u u = 0) ∧ (∀ u, (∀ v, ctQ u v = 0) → u = 0) := by
  have hskew : ∀ x y : A, ct y x = -ct x y := by
    intro x y
    have h := halt (x + y)
    simp only [map_add, AddMonoidHom.add_apply, halt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  let ctQ : (A ⧸ Div2Sub A) →+ (A ⧸ Div2Sub A) →+ QModZ :=
    QuotientAddGroup.lift (Div2Sub A)
      { toFun := fun x ↦ QuotientAddGroup.lift (Div2Sub A) (ct x)
          (fun d hd ↦ AddMonoidHom.mem_ker.mpr (by rw [hskew, (hker d).mpr hd x, neg_zero]))
        map_zero' := by ext y; simp
        map_add' := fun a b ↦ by ext y; simp }
      (fun d hd ↦ AddMonoidHom.mem_ker.mpr (by
        ext z
        exact (hker d).mpr hd z))
  refine ⟨ctQ, fun u ↦ QuotientAddGroup.induction_on u (fun x ↦ halt x), fun u hu ↦ ?_⟩
  refine QuotientAddGroup.induction_on u (fun x hx ↦ ?_) hu
  rw [QuotientAddGroup.eq_zero_iff]
  exact (hker x).mp (fun y ↦ hx (QuotientAddGroup.mk y))

-- ============================================================================
-- Reduction hypotheses and main theorem
-- ============================================================================

/-- Classical Weak Mordell-Weil finiteness: `Sha(E/ℚ)[2]` is finitely generated (finite). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (m : ℕ) (b : Fin m → Galois → GeometricPoints E ℚ),
      (∀ j, inShaTwo E (b j)) ∧
      ∀ c, inShaTwo E c → ∃ S : Finset (Fin m), isCoboundary E (fun g ↦ c g - ∑ j ∈ S, b j g)

/-- Classical Cassels-Tate pairing (Cassels 1962): on `Sha(E/ℚ)[2^∞]` there is an alternating
bi-additive pairing into `ℚ/ℤ` whose left kernel is the 2-divisible subgroup. -/
def H2 : Prop :=
  let In2Inf (E : WeierstrassCurve ℚ) (c : Galois → GeometricPoints E ℚ) : Prop :=
    isCocycle E c ∧ locallyTrivial E c ℝ ∧
      (∀ (p : ℕ) [Fact p.Prime], locallyTrivial E c (Padic p)) ∧
      ∃ n : ℕ, isCoboundary E (fun g ↦ (2 ^ n) • c g)
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ ct : (Galois → GeometricPoints E ℚ) → (Galois → GeometricPoints E ℚ) →
      ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ),
      (∀ c₁ c₂ c₃, In2Inf E c₁ → In2Inf E c₂ → In2Inf E c₃ →
        ct (fun g ↦ c₁ g + c₂ g) c₃ = ct c₁ c₃ + ct c₂ c₃ ∧
        ct c₁ (fun g ↦ c₂ g + c₃ g) = ct c₁ c₂ + ct c₁ c₃) ∧
      (∀ c₁ c₂, In2Inf E c₁ → isCoboundary E c₂ → ct c₁ c₂ = 0 ∧ ct c₂ c₁ = 0) ∧
      (∀ c, In2Inf E c → ct c c = 0) ∧
      (∀ c, In2Inf E c →
        ((∀ c', In2Inf E c' → ct c c' = 0) ↔
          ∀ k : ℕ, ∃ c', In2Inf E c' ∧ isCoboundary E (fun g ↦ (2 ^ k) • c' g - c g)))

/-- Exact open 2-parity core (equivalent to `main` under `H1` and `H2`): the 2-divisible
part of `Sha(E/ℚ)[2]` has even `𝔽_2`-dimension. -/
def H3 : Prop :=
  let In2Inf (E : WeierstrassCurve ℚ) (c : Galois → GeometricPoints E ℚ) : Prop :=
    isCocycle E c ∧ locallyTrivial E c ℝ ∧
      (∀ (p : ℕ) [Fact p.Prime], locallyTrivial E c (Padic p)) ∧
      ∃ n : ℕ, isCoboundary E (fun g ↦ (2 ^ n) • c g)
  let InDivTwo (E : WeierstrassCurve ℚ) (c : Galois → GeometricPoints E ℚ) : Prop :=
    inShaTwo E c ∧ ∀ k : ℕ, ∃ c', In2Inf E c' ∧ isCoboundary E (fun g ↦ (2 ^ k) • c' g - c g)
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (t : ℕ) (b : Fin (2 * t) → Galois → GeometricPoints E ℚ),
      (∀ j, InDivTwo E (b j)) ∧
      ∀ c, InDivTwo E c →
        ∃! S : Finset (Fin (2 * t)), isCoboundary E (fun g ↦ c g - ∑ j ∈ S, b j g)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_402945.main := by
  intro h1 h2 h3 E _
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  dsimp only [H3] at h3
  -- Step 1: Finite 2-torsion from H1
  obtain ⟨m, bm, hbm, hbm_span⟩ := h1 E
  have hfin2 : Finite (TwoTorsion (Sha2Inf E)) := finite_twoTorsion_of_span m bm hbm hbm_span
  -- Step 2: Descend Cassels-Tate pairing from H2 to finite quotient T := Sha2Inf E ⧸ Div2Sub
  obtain ⟨ct_raw, hct_add, hct_cob, hct_alt, hct_ker⟩ := h2 E
  obtain ⟨ctSha, hctSha_alt, hctSha_ker⟩ := exists_ctSha ct_raw hct_add hct_cob hct_alt hct_ker
  let T := Sha2Inf E ⧸ Div2Sub (Sha2Inf E)
  have hfinT : Finite T := finite_quotient_div2Sub (sha2Inf_isTwoPrimary E) hfin2
  have _ : Fintype T := Fintype.ofFinite T
  obtain ⟨ctT, hctT_alt, hctT_nondeg⟩ :=
    exists_ctQuot (A := Sha2Inf E) ctSha hctSha_alt hctSha_ker
  have h2T : ∀ u : T, ∃ n : ℕ, (2 ^ n) • u = 0 := by
    intro u
    refine QuotientAddGroup.induction_on u (fun x ↦ ?_)
    obtain ⟨n, hn⟩ := sha2Inf_isTwoPrimary E x
    exact ⟨n, by change QuotientAddGroup.mk ((2 ^ n) • x) = 0; rw [hn]; rfl⟩
  -- Step 3: Even finrank of T[2] by symplectic hyperbolic decomposition
  have hevenT := even_finrank_twoTorsion_of_symplectic (Fintype.card T) T le_rfl h2T ctT hctT_alt hctT_nondeg
  -- Step 4: Even finrank of D[2] from H3
  obtain ⟨tD, bD, hbD, hbD_uniq⟩ := h3 E
  have hevenD := finrank_divTwo_even_of_basis tD bD hbD hbD_uniq
  -- Step 5: Combine via exact sequence 0 -> D[2] -> Sha[2] -> T[2] -> 0 and extract basis
  have hadd_rank := finrank_twoTorsion_eq_add (sha2Inf_isTwoPrimary E) hfin2
  have hevenSha :
      let _ : Module (ZMod 2) (TwoTorsion (Sha2Inf E)) := twoTorsionModule (Sha2Inf E)
      Even (Module.finrank (ZMod 2) (TwoTorsion (Sha2Inf E))) := by
    dsimp only at hevenD hevenT hadd_rank ⊢
    rw [hadd_rank]
    exact hevenD.add hevenT
  exact exists_basis_of_even_finrank hfin2 hevenSha

end OMA.R_mo_402945_R2
